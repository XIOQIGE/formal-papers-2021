module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshan Bi, Zhen-Feng Cai, Kit Ian Kou,
   "Biquaternion Z Transform", arXiv:2108.02975, https://arxiv.org/abs/2108.02975. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Papers.arxiv_2108_02975.Properties

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Biquaternion Z Transforms of Polynomial-Geometric, Binomial, and Exponential Sequences

This module formalizes Examples 3.1 and 3.3 and Table 2 (rows 1–5 and 8–10) of Section 3 of
Wenshan Bi, Zhen-Feng Cai, and Kit Ian Kou, *Biquaternion Z Transform* (`arXiv:2108.02975v1`,
`elsarticle-Z-0130.tex`, lines 548–562 and 640–755) under standard Lean axioms, building on
`Papers.arxiv_2108_02975.Properties`.

## Main declarations

* `Papers.arxiv_2108_02975.hasSum_nat_mul_pow`, `Papers.arxiv_2108_02975.tsum_nat_mul_pow`,
  `Papers.arxiv_2108_02975.hasSum_nat_sq_mul_pow`,
  `Papers.arxiv_2108_02975.tsum_nat_sq_mul_pow`: Banach-algebra power-series sums
  `∑' n, n * y ^ n = y * (1 - y)⁻²` and `∑' n, n² * y ^ n = (y + y²) * (1 - y)⁻³` on
  `‖y‖ < 1` in `ℍ[ℂ]`.
* `Papers.arxiv_2108_02975.example3_1_const_one`,
  `Papers.arxiv_2108_02975.example3_1_nat`,
  `Papers.arxiv_2108_02975.example3_1_nat_sq`,
  `Papers.arxiv_2108_02975.example3_1_pow_complex`,
  `Papers.arxiv_2108_02975.example3_1_nat_mul_pow_counterexample`,
  `Papers.arxiv_2108_02975.example3_1_nat_mul_pow_complex`: Z transforms of `1`, `n`, `n²`, `pⁿ`,
  and `n pⁿ` (Example 3.1, Eqs. (29)–(33), Table 2 rows 1–5), together with the counterexample and
  corrected formula for `𝒳[n pⁿ](x)`.
* `Papers.arxiv_2108_02975.biquatExp`, `Papers.arxiv_2108_02975.biquatExp_def`,
  `Papers.arxiv_2108_02975.biquatExp_zero`, `Papers.arxiv_2108_02975.biquatExp_add_of_commute`,
  `Papers.arxiv_2108_02975.biquatExp_nsmul`, `Papers.arxiv_2108_02975.biquatExp_coe_complex`:
  Banach-algebra exponential on `ℍ[ℂ]`.
* `Papers.arxiv_2108_02975.example3_3_choose_add`,
  `Papers.arxiv_2108_02975.example3_3_choose_general`,
  `Papers.arxiv_2108_02975.example3_3_choose`,
  `Papers.arxiv_2108_02975.example3_3_inv_factorial`,
  `Papers.arxiv_2108_02975.example3_3_pow_div_factorial`: Z transforms of binomial-geometric
  sequences `C(n + m, m) qⁿ` and `C(n, m) qⁿ` and exponential sequences `qⁿ / n!` (Example 3.3,
  Eqs. (39)–(48), Table 2 rows 8–10).

## Source correspondence

* Section 3, Example 3.1 (Eqs. (29)–(33), lines 551–562, and Table 2 `\label{table:p2}` rows 1–5 on
  lines 739–743): `example3_1_const_one`, `example3_1_const_one_complex`, `example3_1_nat`,
  `example3_1_nat_complex`, `example3_1_nat_sq`, `example3_1_nat_sq_complex`,
  `example3_1_pow_complex`, `example3_1_nat_mul_pow_counterexample`,
  `example3_1_nat_mul_pow_complex`.
* Section 3, Example 3.3 (Eqs. (39)–(48), lines 640–730, and Table 2 rows 8–10 on lines 749–751):
  `biquatExp`, `example3_3_choose_add`, `example3_3_choose_add_complex`,
  `example3_3_choose_general`, `example3_3_choose`, `example3_3_choose_complex`,
  `example3_3_inv_factorial`, `example3_3_pow_div_factorial`,
  `example3_3_pow_div_factorial_complex`.

## Formalization Notes

* Section 3, Example 3.1 Eq. (33) (line 559) and Table 2 row 5 (line 743) in `arXiv:2108.02975v1`:
  the printed identity `\mathcal{X}[n\mathbf{p}^n](x) = \mathbf{p}(1 - \mathbf{p}x^{-1})^{-1}`
  omits both the factor `x⁻¹` and the square on `(1 - \mathbf{p}x^{-1})^{-2}`. For `p = 1` and
  `x = 3 : ℂ` (`|x| = 3 > 1 = ‖p‖`), `𝒳[n pⁿ](3) = 3 / 4 ≠ 3 / 2 = p (1 - p x⁻¹)⁻¹`
  (`example3_1_nat_mul_pow_counterexample`). The exact formula is
  `𝒳[n pⁿ](x) = p x⁻¹ (1 - p x⁻¹)⁻²` (`example3_1_nat_mul_pow_complex`).
* Section 3, Example 3.3(II)–(III) (lines 646–648, 715, 721) and Table 2 rows 9–10 (lines 750–751):
  Row 9 / Eq. (40) writes `(x q⁻¹ - 1)⁻ᵐ (1 - q x⁻¹)⁻¹` under `‖x‖ > ‖q‖`, which implicitly
  requires `IsUnit q` (invertibility of `q`, failing at `q = 0` or zero-divisors) and
  `Commute q x`; we prove both the exact formula under `IsUnit q` (`example3_3_choose`,
  `example3_3_choose_complex`) and the inverse-free formula
  `(q x⁻¹)ᵐ (1 - q x⁻¹)⁻⁽ᵐ⁺¹⁾` valid for all `q : ℍ[ℂ]` (`example3_3_choose_general`). Row 10 /
  Eq. (47) writes `‖x‖ > 0` for `𝒳[1 / n!](x) = exp(x⁻¹)`, which implicitly requires `IsUnit x`.
-/

public section

open Filter Topology Finset
open scoped Quaternion

namespace Papers.arxiv_2108_02975

/-! ### 1. Private Commutation, Norm, and Invertibility Helpers -/

private theorem isUnit_coe_complex {z : ℂ} (hz : z ≠ 0) : IsUnit (z : ℍ[ℂ]) := by
  rw [Quaternion.isUnit_iff_normSq_ne_zero, Quaternion.normSq_coe]
  exact pow_ne_zero 2 hz

private theorem norm_natCast_mul_pow_le (m : ℕ) (y : ℍ[ℂ]) (n : ℕ) :
    ‖(m : ℍ[ℂ]) * y ^ n‖ ≤ (m : ℝ) * ‖y‖ ^ n := by
  rw [← Quaternion.coe_natCast, Quaternion.coe_mul_eq_smul, norm_smul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_pow_le y n) (Nat.cast_nonneg m)

private theorem commute_biquatInv_right {a b : ℍ[ℂ]} (h : Commute a b) :
    Commute a (biquatInv b) := by
  by_cases hb : IsUnit b
  · have hmul : a * biquatInv b = biquatInv b * a := by
      calc
        a * biquatInv b = biquatInv b * (b * a) * biquatInv b := by
          rw [← mul_assoc, biquatInv_mul hb, one_mul]
        _ = biquatInv b * (a * b) * biquatInv b := by rw [h.eq]
        _ = biquatInv b * a * (b * biquatInv b) := by simp only [mul_assoc]
        _ = biquatInv b * a := by rw [mul_biquatInv hb, mul_one]
    exact hmul
  · have hinv0 : biquatInv b = 0 := by
      rw [biquatInv_def]
      exact Ring.inverse_non_unit b hb
    rw [hinv0]
    exact Commute.zero_right a

private theorem isUnit_sub_one_of_norm_biquatInv_lt_one {x : ℍ[ℂ]}
    (hx : IsUnit x) (hroc : ‖biquatInv x‖ < 1) : IsUnit (x - 1) := by
  have h1 : IsUnit (1 - biquatInv x) := isUnit_one_sub_of_norm_lt_one hroc
  have heq : x * (1 - biquatInv x) = x - 1 := by
    rw [mul_sub, mul_one, mul_biquatInv hx]
  exact heq ▸ hx.mul h1

private theorem biquatInv_sub_one_eq {x : ℍ[ℂ]}
    (hx : IsUnit x) (hroc : ‖biquatInv x‖ < 1) :
    biquatInv (x - 1) = biquatInv x * biquatInv (1 - biquatInv x) := by
  have h1 : IsUnit (1 - biquatInv x) := isUnit_one_sub_of_norm_lt_one hroc
  have hsub : IsUnit (x - 1) := isUnit_sub_one_of_norm_biquatInv_lt_one hx hroc
  have hmul : (x - 1) * (biquatInv x * biquatInv (1 - biquatInv x)) = 1 := by
    have heq : x - 1 = (1 - biquatInv x) * x := by
      rw [sub_mul, one_mul, biquatInv_mul hx]
    rw [heq, mul_assoc, ← mul_assoc x (biquatInv x), mul_biquatInv hx, one_mul,
      mul_biquatInv h1]
  calc
    biquatInv (x - 1)
        = biquatInv (x - 1) * ((x - 1) * (biquatInv x * biquatInv (1 - biquatInv x))) := by
          rw [hmul, mul_one]
    _ = (biquatInv (x - 1) * (x - 1)) * (biquatInv x * biquatInv (1 - biquatInv x)) := by
          rw [mul_assoc]
    _ = biquatInv x * biquatInv (1 - biquatInv x) := by
          rw [biquatInv_mul hsub, one_mul]

private theorem commute_biquatInv_one_sub_biquatInv (x : ℍ[ℂ]) :
    Commute (biquatInv x) (biquatInv (1 - biquatInv x)) :=
  commute_biquatInv_right ((Commute.one_right (biquatInv x)).sub_right (Commute.refl (biquatInv x)))

private theorem isUnit_mul_biquatInv_sub_one {q x : ℍ[ℂ]}
    (hq : IsUnit q) (hx : IsUnit x) (hroc : ‖q * biquatInv x‖ < 1) :
    IsUnit (x * biquatInv q - 1) := by
  have h1 : IsUnit (1 - q * biquatInv x) := isUnit_one_sub_of_norm_lt_one hroc
  have heq : (x * biquatInv q) * (1 - q * biquatInv x) = x * biquatInv q - 1 := by
    rw [mul_sub, mul_one, mul_assoc x (biquatInv q), ← mul_assoc (biquatInv q) q,
      biquatInv_mul hq, one_mul, mul_biquatInv hx]
  exact heq ▸ (hx.mul (isUnit_biquatInv hq)).mul h1

private theorem biquatInv_mul_biquatInv_sub_one_eq {q x : ℍ[ℂ]}
    (hq : IsUnit q) (hx : IsUnit x) (hroc : ‖q * biquatInv x‖ < 1) :
    biquatInv (x * biquatInv q - 1) =
      (q * biquatInv x) * biquatInv (1 - q * biquatInv x) := by
  have h1 : IsUnit (1 - q * biquatInv x) := isUnit_one_sub_of_norm_lt_one hroc
  have hu : IsUnit (x * biquatInv q - 1) := isUnit_mul_biquatInv_sub_one hq hx hroc
  have hmul :
      (x * biquatInv q - 1) * ((q * biquatInv x) * biquatInv (1 - q * biquatInv x)) = 1 := by
    have hprod : (x * biquatInv q) * (q * biquatInv x) = 1 := by
      rw [mul_assoc x, ← mul_assoc (biquatInv q) q, biquatInv_mul hq, one_mul, mul_biquatInv hx]
    rw [sub_mul, one_mul, ← mul_assoc (x * biquatInv q), hprod, one_mul]
    nth_rw 1 [← one_mul (biquatInv (1 - q * biquatInv x))]
    rw [← sub_mul, mul_biquatInv h1]
  calc
    biquatInv (x * biquatInv q - 1)
        = biquatInv (x * biquatInv q - 1) *
            ((x * biquatInv q - 1) * ((q * biquatInv x) * biquatInv (1 - q * biquatInv x))) := by
          rw [hmul, mul_one]
    _ = (biquatInv (x * biquatInv q - 1) * (x * biquatInv q - 1)) *
          ((q * biquatInv x) * biquatInv (1 - q * biquatInv x)) := by
          rw [← mul_assoc]
    _ = (q * biquatInv x) * biquatInv (1 - q * biquatInv x) := by
          rw [biquatInv_mul hu, one_mul]

private theorem norm_biquatInv_coe_complex_mul_lt_one (q : ℍ[ℂ]) {x : ℂ} (hx : ‖q‖ < ‖x‖) :
    ‖q * biquatInv (x : ℍ[ℂ])‖ < 1 := by
  have hx_pos : 0 < ‖x‖ := (norm_nonneg q).trans_lt hx
  rw [biquatInv_coe_complex, Quaternion.mul_coe_eq_smul, norm_smul, norm_inv,
    inv_mul_lt_iff₀ hx_pos, mul_one]
  exact hx

/-! ### 2. Example 3.1: Polynomial-Geometric Sequences (`1, n, n², pⁿ, n pⁿ`) -/

/-- Example 3.1(1) / Table 2 Row 1 (Eq. (29)): Z transform of the constant sequence `1` on
`IsUnit x` and `‖biquatInv x‖ < 1`. -/
theorem example3_1_const_one {x : ℍ[ℂ]} (hx : IsUnit x) (hroc : ‖biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun _ : ℕ ↦ (1 : ℍ[ℂ])) x ∧
      biquatZTransform (fun _ : ℕ ↦ (1 : ℍ[ℂ])) x = biquatInv (1 - biquatInv x) :=
  biquatZTransform_const_one hx hroc

/-- Complex specialization of Example 3.1(1): for `x : ℂ` with `1 < ‖x‖`,
`𝒳[1](x) = (((1 - x⁻¹)⁻¹ : ℂ) : ℍ[ℂ])`. -/
theorem example3_1_const_one_complex {x : ℂ} (hx : 1 < ‖x‖) :
    BiquatZConvergesAt (fun _ : ℕ ↦ (1 : ℍ[ℂ])) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun _ : ℕ ↦ (1 : ℍ[ℂ])) (x : ℍ[ℂ]) =
        (((1 - x⁻¹)⁻¹ : ℂ) : ℍ[ℂ]) := by
  simpa using biquatZTransform_classical_geom (1 : ℂ) (by rwa [norm_one])

/-- Banach-algebra derivative power series `∑' n : ℕ, (n : ℍ[ℂ]) * y ^ n = y * (1 - y)⁻²` on
`‖y‖ < 1` in `ℍ[ℂ]`. -/
theorem hasSum_nat_mul_pow {y : ℍ[ℂ]} (hy : ‖y‖ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℍ[ℂ]) * y ^ n) (y * biquatInv (1 - y) ^ 2) := by
  have hy1 : IsUnit (1 - y) := isUnit_one_sub_of_norm_lt_one hy
  have hbase : Summable fun n : ℕ ↦ (n : ℝ) * ‖y‖ ^ n := by
    simpa using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (show ‖‖y‖‖ < 1 by simpa using hy)
  have hsum_norm : Summable fun n : ℕ ↦ ‖(n : ℍ[ℂ]) * y ^ n‖ :=
    hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_natCast_mul_pow_le n y n)
  have hsumm : Summable fun n : ℕ ↦ (n : ℍ[ℂ]) * y ^ n := hsum_norm.of_norm
  have hshift :
      HasSum (fun n : ℕ ↦ (n : ℍ[ℂ]) * y ^ (n + 1)) ((∑' n : ℕ, (n : ℍ[ℂ]) * y ^ n) * y) := by
    have hm := hsumm.hasSum.mul_right y
    refine hm.congr_fun fun n ↦ ?_
    rw [mul_assoc, ← pow_succ]
  have hsub := hsumm.hasSum.sub hshift
  have hstep :
      (fun n : ℕ ↦ (n : ℍ[ℂ]) * y ^ n - (n : ℍ[ℂ]) * y ^ (n + 1)) =
        fun n : ℕ ↦ ((n : ℍ[ℂ]) * y ^ n - ((n + 1 : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) + y ^ (n + 1) := by
    funext n
    push_cast
    noncomm_ring
  have hgeom1 : HasSum (fun n : ℕ ↦ y ^ (n + 1)) (y * biquatInv (1 - y)) := by
    have hm := (hasSum_geometric_biquat hy).mul_left y
    refine hm.congr_fun fun n ↦ ?_
    rw [← pow_succ']
  have htel :
      HasSum (fun n : ℕ ↦ (n : ℍ[ℂ]) * y ^ n - ((n + 1 : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) 0 := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart :
          ∀ N : ℕ,
            (∑ n ∈ Finset.range N,
              ((n : ℍ[ℂ]) * y ^ n - ((n + 1 : ℕ) : ℍ[ℂ]) * y ^ (n + 1))) =
              -((N : ℍ[ℂ]) * y ^ N) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          abel
      simp_rw [hpart]
      have hzero :
          Filter.Tendsto (fun n : ℕ ↦ (n : ℍ[ℂ]) * y ^ n) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase.tendsto_atTop_zero
          (fun _ ↦ norm_nonneg _) (fun n ↦ norm_natCast_mul_pow_le n y n)
      simpa using hzero.neg
    · refine (hsum_norm.add ((_root_.summable_nat_add_iff 1).mpr hsum_norm)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le _ _)
  have htot := htel.add hgeom1
  rw [zero_add, ← hstep] at htot
  have heq_mul :
      (∑' n : ℕ, (n : ℍ[ℂ]) * y ^ n) * (1 - y) = y * biquatInv (1 - y) := by
    rw [mul_sub, mul_one]
    exact hsub.unique htot
  have hval : ∑' n : ℕ, (n : ℍ[ℂ]) * y ^ n = y * biquatInv (1 - y) ^ 2 := by
    calc
      ∑' n : ℕ, (n : ℍ[ℂ]) * y ^ n
          = ((∑' n : ℕ, (n : ℍ[ℂ]) * y ^ n) * (1 - y)) * biquatInv (1 - y) := by
              rw [mul_assoc, mul_biquatInv hy1, mul_one]
      _ = (y * biquatInv (1 - y)) * biquatInv (1 - y) := by rw [heq_mul]
      _ = y * biquatInv (1 - y) ^ 2 := by rw [mul_assoc, ← sq]
  exact hval ▸ hsumm.hasSum

/-- Evaluation `∑' n : ℕ, (n : ℍ[ℂ]) * y ^ n = y * biquatInv (1 - y) ^ 2` for `‖y‖ < 1`. -/
theorem tsum_nat_mul_pow {y : ℍ[ℂ]} (hy : ‖y‖ < 1) :
    ∑' n : ℕ, (n : ℍ[ℂ]) * y ^ n = y * biquatInv (1 - y) ^ 2 :=
  (hasSum_nat_mul_pow hy).tsum_eq

/-- Example 3.1(2) / Table 2 Row 2 (Eq. (30)): Z transform of `n` on `IsUnit x` and
`‖biquatInv x‖ < 1`, `𝒳[n](x) = x * (x - 1)⁻²`. -/
theorem example3_1_nat {x : ℍ[ℂ]} (hx : IsUnit x) (hroc : ‖biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ (n : ℍ[ℂ])) x ∧
      biquatZTransform (fun n : ℕ ↦ (n : ℍ[ℂ])) x = x * biquatInv (x - 1) ^ 2 := by
  have hs := hasSum_nat_mul_pow hroc
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, hs.summable⟩, ?_⟩
  rw [biquatZTransform_def, hs.tsum_eq, biquatInv_sub_one_eq hx hroc,
    (commute_biquatInv_one_sub_biquatInv x).mul_pow, ← mul_assoc, sq (biquatInv x),
    ← mul_assoc x (biquatInv x), mul_biquatInv hx, one_mul]

/-- Complex specialization of Example 3.1(2): for `x : ℂ` with `1 < ‖x‖`,
`𝒳[n](x) = (((x * (x - 1)⁻¹ ^ 2 : ℂ)) : ℍ[ℂ])`. -/
theorem example3_1_nat_complex {x : ℂ} (hx : 1 < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ (n : ℍ[ℂ])) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ (n : ℍ[ℂ])) (x : ℍ[ℂ]) =
        (((x * (x - 1)⁻¹ ^ 2 : ℂ)) : ℍ[ℂ]) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hu : IsUnit (x : ℍ[ℂ]) := isUnit_coe_complex hx_ne
  have hroc : ‖biquatInv (x : ℍ[ℂ])‖ < 1 := by
    rw [biquatInv_coe_complex, norm_coe_complex, norm_inv]
    exact inv_lt_one_of_one_lt₀ hx
  obtain ⟨hc, hz⟩ := example3_1_nat hu hroc
  refine ⟨hc, hz.trans ?_⟩
  rw [← Quaternion.coe_one, ← Quaternion.coe_sub, biquatInv_coe_complex, ← Quaternion.coe_pow,
    ← Quaternion.coe_mul]

/-- Banach-algebra second-moment power series
`∑' n : ℕ, ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n = (y + y ^ 2) * biquatInv (1 - y) ^ 3` on `‖y‖ < 1`. -/
theorem hasSum_nat_sq_mul_pow {y : ℍ[ℂ]} (hy : ‖y‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n)
      ((y + y ^ 2) * biquatInv (1 - y) ^ 3) := by
  have hy1 : IsUnit (1 - y) := isUnit_one_sub_of_norm_lt_one hy
  have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖y‖ ^ n := by
    simpa using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (show ‖‖y‖‖ < 1 by simpa using hy)
  have hsum_norm : Summable fun n : ℕ ↦ ‖((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n‖ :=
    hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      have h := norm_natCast_mul_pow_le (n ^ 2) y n
      nth_rw 2 [Nat.cast_pow] at h
      exact h
  have hsumm : Summable fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n := hsum_norm.of_norm
  have hshift :
      HasSum (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ (n + 1))
        ((∑' n : ℕ, ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n) * y) := by
    have hm := hsumm.hasSum.mul_right y
    refine hm.congr_fun fun n ↦ ?_
    rw [mul_assoc, ← pow_succ]
  have hsub := hsumm.hasSum.sub hshift
  have hstep :
      (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n - ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) =
        fun n : ℕ ↦
          (((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n - (((n + 1) ^ 2 : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) +
            (((2 : ℍ[ℂ]) * ((n + 1 : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) - y ^ (n + 1)) := by
    funext n
    push_cast
    noncomm_ring
  have htel :
      HasSum
        (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n - (((n + 1) ^ 2 : ℕ) : ℍ[ℂ]) * y ^ (n + 1))
        0 := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart :
          ∀ N : ℕ,
            (∑ n ∈ Finset.range N,
              (((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n - (((n + 1) ^ 2 : ℕ) : ℍ[ℂ]) * y ^ (n + 1))) =
              -(((N ^ 2 : ℕ) : ℍ[ℂ]) * y ^ N) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          abel
      simp_rw [hpart]
      have hzero :
          Filter.Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase.tendsto_atTop_zero
          (fun _ ↦ norm_nonneg _) fun n ↦ by
            have h := norm_natCast_mul_pow_le (n ^ 2) y n
            nth_rw 2 [Nat.cast_pow] at h
            exact h
      simpa using hzero.neg
    · refine (hsum_norm.add ((_root_.summable_nat_add_iff 1).mpr hsum_norm)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le _ _)
  have hlin1 :
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) (y * biquatInv (1 - y) ^ 2) := by
    have hsplit := (hasSum_nat_mul_pow hy).summable.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add, tsum_nat_mul_pow hy] at hsplit
    rw [← hsplit]
    exact ((_root_.summable_nat_add_iff 1).mpr (hasSum_nat_mul_pow hy).summable).hasSum
  have hgeom1 : HasSum (fun n : ℕ ↦ y ^ (n + 1)) (y * biquatInv (1 - y)) := by
    have hm := (hasSum_geometric_biquat hy).mul_left y
    refine hm.congr_fun fun n ↦ ?_
    rw [← pow_succ']
  have hlin2 :
      HasSum (fun n : ℕ ↦ (2 : ℍ[ℂ]) * ((n + 1 : ℕ) : ℍ[ℂ]) * y ^ (n + 1))
        ((2 : ℍ[ℂ]) * (y * biquatInv (1 - y) ^ 2)) := by
    have hm := hlin1.mul_left (2 : ℍ[ℂ])
    refine hm.congr_fun fun n ↦ ?_
    rw [mul_assoc]
  have htot := htel.add (hlin2.sub hgeom1)
  rw [zero_add, ← hstep] at htot
  have heq_mul :
      (∑' n : ℕ, ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n) * (1 - y) =
        (2 : ℍ[ℂ]) * (y * biquatInv (1 - y) ^ 2) - y * biquatInv (1 - y) := by
    rw [mul_sub, mul_one]
    exact hsub.unique htot
  have hval :
      ∑' n : ℕ, ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n = (y + y ^ 2) * biquatInv (1 - y) ^ 3 := by
    calc
      ∑' n : ℕ, ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n
          = ((∑' n : ℕ, ((n ^ 2 : ℕ) : ℍ[ℂ]) * y ^ n) * (1 - y)) * biquatInv (1 - y) := by
              rw [mul_assoc, mul_biquatInv hy1, mul_one]
      _ = ((2 : ℍ[ℂ]) * (y * biquatInv (1 - y) ^ 2) - y * biquatInv (1 - y)) *
            biquatInv (1 - y) := by rw [heq_mul]
      _ = (2 : ℍ[ℂ]) * (y * biquatInv (1 - y) ^ 3) -
            (y - y ^ 2) * biquatInv (1 - y) ^ 3 := by
              rw [sub_mul]
              congr 1
              · rw [mul_assoc (2 : ℍ[ℂ]), mul_assoc y, ← pow_succ]
              · calc
                  y * biquatInv (1 - y) * biquatInv (1 - y)
                      = (y * ((1 - y) * biquatInv (1 - y))) *
                          (biquatInv (1 - y) * biquatInv (1 - y)) := by
                        rw [mul_biquatInv hy1, mul_one, mul_assoc]
                  _ = (y * (1 - y)) * (biquatInv (1 - y) * biquatInv (1 - y) ^ 2) := by
                        rw [sq (biquatInv (1 - y))]
                        simp only [mul_assoc]
                  _ = (y - y ^ 2) * biquatInv (1 - y) ^ 3 := by
                        rw [mul_sub, mul_one, ← sq, ← pow_succ']
      _ = (y + y ^ 2) * biquatInv (1 - y) ^ 3 := by
              rw [← mul_assoc (2 : ℍ[ℂ]), ← sub_mul]
              congr 1
              rw [show (2 : ℍ[ℂ]) = 1 + 1 by norm_num]
              noncomm_ring
  exact hval ▸ hsumm.hasSum

/-- Example 3.1(3) / Table 2 Row 3 (Eq. (31)): Z transform of `n²` on `IsUnit x` and
`‖biquatInv x‖ < 1`, `𝒳[n²](x) = (x² + x) * (x - 1)⁻³`. -/
theorem example3_1_nat_sq {x : ℍ[ℂ]} (hx : IsUnit x) (hroc : ‖biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ])) x ∧
      biquatZTransform (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ])) x =
        (x ^ 2 + x) * biquatInv (x - 1) ^ 3 := by
  have hs := hasSum_nat_sq_mul_pow hroc
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, hs.summable⟩, ?_⟩
  rw [biquatZTransform_def, hs.tsum_eq, biquatInv_sub_one_eq hx hroc,
    (commute_biquatInv_one_sub_biquatInv x).mul_pow, ← mul_assoc]
  congr 1
  have hx2 : x ^ 2 * biquatInv x ^ 3 = biquatInv x := by
    calc
      x ^ 2 * biquatInv x ^ 3
          = (x * x) * (biquatInv x * (biquatInv x * biquatInv x)) := by
              rw [sq x, pow_succ', sq (biquatInv x)]
      _ = (x * (x * biquatInv x)) * (biquatInv x * biquatInv x) := by simp only [mul_assoc]
      _ = biquatInv x := by
              rw [mul_biquatInv hx, mul_one, ← mul_assoc, mul_biquatInv hx, one_mul]
  have hx1 : x * biquatInv x ^ 3 = biquatInv x ^ 2 := by
    rw [pow_succ', ← mul_assoc, mul_biquatInv hx, one_mul]
  rw [add_mul, hx2, hx1, sq (biquatInv x), add_comm]

/-- Complex specialization of Example 3.1(3): for `x : ℂ` with `1 < ‖x‖`,
`𝒳[n²](x) = ((((x ^ 2 + x) * (x - 1)⁻¹ ^ 3 : ℂ)) : ℍ[ℂ])`. -/
theorem example3_1_nat_sq_complex {x : ℂ} (hx : 1 < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ])) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ])) (x : ℍ[ℂ]) =
        ((((x ^ 2 + x) * (x - 1)⁻¹ ^ 3 : ℂ)) : ℍ[ℂ]) := by
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hu : IsUnit (x : ℍ[ℂ]) := isUnit_coe_complex hx_ne
  have hroc : ‖biquatInv (x : ℍ[ℂ])‖ < 1 := by
    rw [biquatInv_coe_complex, norm_coe_complex, norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  obtain ⟨hc, hz⟩ := example3_1_nat_sq hu hroc
  refine ⟨hc, hz.trans ?_⟩
  rw [← Quaternion.coe_one, ← Quaternion.coe_sub, biquatInv_coe_complex, ← Quaternion.coe_pow,
    ← Quaternion.coe_pow, ← Quaternion.coe_add, ← Quaternion.coe_mul]

/-- Example 3.1(4) / Table 2 Row 4 (Eq. (32)): Z transform of `pⁿ` at `x : ℂ` with `‖p‖ < ‖x‖`. -/
theorem example3_1_pow_complex (p : ℍ[ℂ]) {x : ℂ} (hx : ‖p‖ < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ p ^ n) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ p ^ n) (x : ℍ[ℂ]) =
        biquatInv (1 - p * ((x⁻¹ : ℂ) : ℍ[ℂ])) :=
  biquatZTransform_geom_complex p hx

/-- Exact Example 3.1(5) / Table 2 Row 5 formula: for `p : ℍ[ℂ]` and `x : ℂ` with `‖p‖ < ‖x‖`,
`𝒳[n pⁿ](x) = p * x⁻¹ * (1 - p x⁻¹)⁻²`. -/
theorem example3_1_nat_mul_pow_complex (p : ℍ[ℂ]) {x : ℂ} (hx : ‖p‖ < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ (n : ℍ[ℂ]) * p ^ n) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ (n : ℍ[ℂ]) * p ^ n) (x : ℍ[ℂ]) =
        p * ((x⁻¹ : ℂ) : ℍ[ℂ]) * biquatInv (1 - p * ((x⁻¹ : ℂ) : ℍ[ℂ])) ^ 2 := by
  have hx_pos : 0 < ‖x‖ := (norm_nonneg p).trans_lt hx
  have hu : IsUnit (x : ℍ[ℂ]) := isUnit_coe_complex (norm_pos_iff.mp hx_pos)
  let y : ℍ[ℂ] := p * ((x⁻¹ : ℂ) : ℍ[ℂ])
  have hy : ‖y‖ < 1 := by
    rw [show y = p * biquatInv (x : ℍ[ℂ]) by rw [biquatInv_coe_complex]]
    exact norm_biquatInv_coe_complex_mul_lt_one p hx
  have hterm (n : ℕ) : ((n : ℍ[ℂ]) * p ^ n) * biquatInv (x : ℍ[ℂ]) ^ n = (n : ℍ[ℂ]) * y ^ n := by
    rw [mul_assoc, biquatInv_coe_complex, ← ((commute_coe_complex x⁻¹ p).symm).mul_pow]
  have hs := hasSum_nat_mul_pow hy
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hu, hs.summable.congr fun n ↦ (hterm n).symm⟩, ?_⟩
  simp_rw [biquatZTransform_def, hterm]
  exact hs.tsum_eq

/-- Counterexample to Eq. (33) (line 559) and Table 2 row 5 (line 743): for `p = 1 : ℍ[ℂ]` and
`x = 3 : ℂ` (`‖p‖ = 1 < 3 = ‖x‖`), the true Z transform is `𝒳[n pⁿ](3) = 3 / 4`, whereas the
printed expression `p (1 - p x⁻¹)⁻¹` evaluates to `3 / 2 ≠ 3 / 4`. -/
theorem example3_1_nat_mul_pow_counterexample :
    let p : ℍ[ℂ] := 1
    let x : ℂ := 3
    ‖p‖ < ‖x‖ ∧
      biquatZTransform (fun n : ℕ ↦ (n : ℍ[ℂ]) * p ^ n) (x : ℍ[ℂ]) = (((3 / 4 : ℂ)) : ℍ[ℂ]) ∧
      p * biquatInv (1 - p * ((x⁻¹ : ℂ) : ℍ[ℂ])) = (((3 / 2 : ℂ)) : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ (n : ℍ[ℂ]) * p ^ n) (x : ℍ[ℂ]) ≠
        p * biquatInv (1 - p * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  dsimp only
  have hlt : ‖(1 : ℍ[ℂ])‖ < ‖(3 : ℂ)‖ := by
    rw [norm_one, Complex.norm_ofNat]; norm_num
  have htrue :
      biquatZTransform (fun n : ℕ ↦ (n : ℍ[ℂ]) * (1 : ℍ[ℂ]) ^ n) ((3 : ℂ) : ℍ[ℂ]) =
        (((3 / 4 : ℂ)) : ℍ[ℂ]) := by
    rw [(example3_1_nat_mul_pow_complex 1 hlt).2, one_mul, ← Quaternion.coe_one,
      ← Quaternion.coe_sub, biquatInv_coe_complex, ← Quaternion.coe_pow, ← Quaternion.coe_mul]
    congr 1; norm_num
  have hprinted :
      (1 : ℍ[ℂ]) * biquatInv (1 - (1 : ℍ[ℂ]) * (((3 : ℂ)⁻¹ : ℂ) : ℍ[ℂ])) =
        (((3 / 2 : ℂ)) : ℍ[ℂ]) := by
    rw [one_mul, ← Quaternion.coe_one, ← Quaternion.coe_mul, ← Quaternion.coe_sub,
      biquatInv_coe_complex]
    congr 1; norm_num
  refine ⟨hlt, htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  intro h
  have hre := congrArg QuaternionAlgebra.re h
  simp at hre
  norm_num at hre

/-! ### 3. Banach-Algebra Exponential and Example 3.3 -/

/-- Banach-algebra exponential `exp(q) = ∑' n : ℕ, (n!⁻¹ : ℂ) • q ^ n` on `ℍ[ℂ]`. -/
noncomputable def biquatExp (q : ℍ[ℂ]) : ℍ[ℂ] :=
  NormedSpace.exp q

/-- Defining series formula for `biquatExp`. -/
theorem biquatExp_def (q : ℍ[ℂ]) :
    biquatExp q = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ : ℂ) • q ^ n := by
  rw [biquatExp, NormedSpace.exp_eq_tsum ℂ]

/-- `biquatExp 0 = 1`. -/
@[simp, grind =] theorem biquatExp_zero : biquatExp 0 = 1 :=
  NormedSpace.exp_zero

/-- Exponential of commuting biquaternions factors as
`biquatExp (p + q) = biquatExp p * biquatExp q`. -/
theorem biquatExp_add_of_commute {p q : ℍ[ℂ]} (h : Commute p q) :
    biquatExp (p + q) = biquatExp p * biquatExp q :=
  NormedSpace.exp_add_of_commute h

/-- Natural-number multiple law `biquatExp (n • q) = biquatExp q ^ n`. -/
theorem biquatExp_nsmul (n : ℕ) (q : ℍ[ℂ]) :
    biquatExp (n • q) = biquatExp q ^ n :=
  NormedSpace.exp_nsmul n q

/-- Exponential of a complex scalar `(z : ℍ[ℂ])` coincides with `((Complex.exp z : ℂ) : ℍ[ℂ])`. -/
theorem biquatExp_coe_complex (z : ℂ) :
    biquatExp (z : ℍ[ℂ]) = ((Complex.exp z : ℂ) : ℍ[ℂ]) := by
  rw [biquatExp, Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.map_exp (algebraMap ℂ ℍ[ℂ]) (continuous_algebraMap ℂ ℍ[ℂ]) z).symm

private theorem summable_biquatExp_terms (a : ℍ[ℂ]) :
    Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ : ℂ) • a ^ n := by
  simpa [inv_natCast_smul_eq ℂ ℚ] using (NormedSpace.expSeries_summable' a)

/-- Example 3.3(I) / Table 2 Row 8 (Eq. (39)): for `IsUnit x`, `Commute q x`, and
`‖q * biquatInv x‖ < 1`, `𝒳[C(n + m, m) qⁿ](x) = (1 - x⁻¹ q)⁻ᵐ (1 - q x⁻¹)⁻¹`. -/
theorem example3_3_choose_add (m : ℕ) (q : ℍ[ℂ]) {x : ℍ[ℂ]}
    (hx : IsUnit x) (hcomm : Commute q x) (hroc : ‖q * biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * q ^ n) x ∧
      biquatZTransform (fun n : ℕ ↦ ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * q ^ n) x =
        biquatInv (1 - biquatInv x * q) ^ m * biquatInv (1 - q * biquatInv x) := by
  have hcomm_inv : Commute q (biquatInv x) := commute_biquatInv_right hcomm
  let y : ℍ[ℂ] := q * biquatInv x
  have hy_eq : biquatInv x * q = y := hcomm_inv.symm.eq
  have hy1 : IsUnit (1 - y) := isUnit_one_sub_of_norm_lt_one hroc
  have hterm (k n : ℕ) :
      (((Nat.choose (n + k) k : ℕ) : ℍ[ℂ]) * q ^ n) * biquatInv x ^ n =
        ((Nat.choose (n + k) k : ℕ) : ℍ[ℂ]) * y ^ n := by
    rw [mul_assoc, ← hcomm_inv.mul_pow]
  induction m with
  | zero =>
    have hfn :
        (fun n : ℕ ↦ ((Nat.choose (n + 0) 0 : ℕ) : ℍ[ℂ]) * q ^ n) = fun n : ℕ ↦ q ^ n := by
      funext n; simp
    rw [hfn, pow_zero, one_mul]
    refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, (summable_geometric_biquat hroc).congr fun n ↦ ?_⟩, ?_⟩
    · rw [← hcomm_inv.mul_pow]
    · simp_rw [biquatZTransform_def, ← hcomm_inv.mul_pow]
      exact tsum_geometric_biquat hroc
  | succ m ih =>
    obtain ⟨hconv_m, hz_m⟩ := ih
    have hsum_m : Summable fun n : ℕ ↦ ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ n := by
      refine hconv_m.summable.congr fun n ↦ hterm m n
    have hsum_succ :
        Summable fun n : ℕ ↦ ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n := by
      by_cases hy0 : ‖y‖ = 0
      · have hy_zero : y = 0 := norm_eq_zero.mp hy0
        refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
        rw [hy_zero, zero_pow hn0, mul_zero]
      · have hbase : Summable fun k : ℕ ↦ (k : ℝ) ^ (m + 1) * ‖y‖ ^ k := by
          simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (m + 1)
            (show ‖‖y‖‖ < 1 by simpa using hroc)
        have hsplit :
            Summable fun n : ℕ ↦ ((n + (m + 1) : ℕ) : ℝ) ^ (m + 1) * ‖y‖ ^ (n + (m + 1)) :=
          (_root_.summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (m + 1) * ‖y‖ ^ k) (m + 1)).mpr
            hbase
        have hdom : Summable fun n : ℕ ↦ ((n + (m + 1) : ℕ) : ℝ) ^ (m + 1) * ‖y‖ ^ n := by
          refine (hsplit.mul_right ((‖y‖ ^ (m + 1))⁻¹)).congr fun n ↦ ?_
          rw [pow_add ‖y‖ n (m + 1), mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0),
            mul_one]
        refine Summable.of_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
        refine (norm_natCast_mul_pow_le _ y n).trans ?_
        have hle1 :
            (Nat.choose (n + (m + 1)) (m + 1) : ℝ) ≤ ((n + (m + 1) : ℕ) : ℝ) ^ (m + 1) := by
          exact_mod_cast Nat.choose_le_pow (n + (m + 1)) (m + 1)
        exact mul_le_mul_of_nonneg_right hle1 (pow_nonneg (norm_nonneg y) _)
    have hshift :
        HasSum
          (fun n : ℕ ↦ ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1))
          (y * ∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n) := by
      have hm := hsum_succ.hasSum.mul_left y
      refine hm.congr_fun fun n ↦ ?_
      rw [pow_succ', ← mul_assoc,
        (Nat.cast_commute (Nat.choose (n + (m + 1)) (m + 1)) y).eq, mul_assoc]
    have htail_eq :
        ∀ n : ℕ,
          ((Nat.choose ((n + 1) + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1) -
            ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1) =
          ((Nat.choose ((n + 1) + m) m : ℕ) : ℍ[ℂ]) * y ^ (n + 1) := by
      intro n
      rw [← sub_mul]
      congr 1
      have hc : Nat.choose ((n + 1) + (m + 1)) (m + 1) =
          Nat.choose ((n + 1) + m) m + Nat.choose (n + (m + 1)) (m + 1) := by
        rw [show (n + 1) + (m + 1) = (n + m + 1) + 1 by omega,
          show (n + 1) + m = n + m + 1 by omega,
          show n + (m + 1) = n + m + 1 by omega]
        exact Nat.choose_succ_succ (n + m + 1) m
      rw [hc, Nat.cast_add, add_sub_cancel_right]
    have hsplit_m := hsum_m.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero]
      at hsplit_m
    have hsplit_succ := hsum_succ.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero]
      at hsplit_succ
    have hsucc_shift :
        Summable fun n : ℕ ↦ ((Nat.choose ((n + 1) + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1) :=
      (_root_.summable_nat_add_iff
        (f := fun k : ℕ ↦ ((Nat.choose (k + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ k) 1).mpr
        hsum_succ
    have hstep_rel :
        (1 - y) * (∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n) =
          ∑' n : ℕ, ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ n := by
      calc
        (1 - y) * (∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n)
            = (∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n) -
                y * ∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n := by
              rw [sub_mul, one_mul]
        _ = (1 + ∑' n : ℕ,
                ((Nat.choose ((n + 1) + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) -
              ∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1) := by
              rw [← hshift.tsum_eq, ← hsplit_succ]
        _ = 1 +
              ((∑' n : ℕ, ((Nat.choose ((n + 1) + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) -
                ∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) := by
              rw [add_sub_assoc]
        _ = 1 +
              ∑' n : ℕ,
                (((Nat.choose ((n + 1) + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1) -
                  ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ (n + 1)) := by
              rw [← hsucc_shift.tsum_sub hshift.summable]
        _ = 1 + ∑' n : ℕ, ((Nat.choose ((n + 1) + m) m : ℕ) : ℍ[ℂ]) * y ^ (n + 1) := by
              rw [tsum_congr htail_eq]
        _ = ∑' n : ℕ, ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ n := hsplit_m
    have hval_succ :
        (∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n) =
          biquatInv (1 - y) ^ (m + 1) * biquatInv (1 - y) := by
      have hm_val :
          (∑' n : ℕ, ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ n) =
            biquatInv (1 - y) ^ m * biquatInv (1 - y) := by
        simpa only [biquatZTransform_def, hterm m, hy_eq] using hz_m
      calc
        ∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n
            = biquatInv (1 - y) *
                ((1 - y) *
                  ∑' n : ℕ, ((Nat.choose (n + (m + 1)) (m + 1) : ℕ) : ℍ[ℂ]) * y ^ n) := by
              rw [← mul_assoc, biquatInv_mul hy1, one_mul]
        _ = biquatInv (1 - y) * (biquatInv (1 - y) ^ m * biquatInv (1 - y)) := by
              rw [hstep_rel, hm_val]
        _ = biquatInv (1 - y) ^ (m + 1) * biquatInv (1 - y) := by
              rw [← mul_assoc, ← pow_succ']
    refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, hsum_succ.congr fun n ↦ (hterm (m + 1) n).symm⟩, ?_⟩
    simp_rw [biquatZTransform_def, hterm (m + 1), hy_eq]
    exact hval_succ

/-- Complex specialization of Example 3.3(I) / Table 2 Row 8: for `q : ℍ[ℂ]` and `x : ℂ` with
`‖q‖ < ‖x‖`, `𝒳[C(n + m, m) qⁿ](x) = (1 - x⁻¹ q)⁻ᵐ (1 - q x⁻¹)⁻¹`. -/
theorem example3_3_choose_add_complex (m : ℕ) (q : ℍ[ℂ]) {x : ℂ} (hx : ‖q‖ < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * q ^ n) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * q ^ n) (x : ℍ[ℂ]) =
        biquatInv (1 - biquatInv (x : ℍ[ℂ]) * q) ^ m *
          biquatInv (1 - q * biquatInv (x : ℍ[ℂ])) :=
  example3_3_choose_add m q (isUnit_coe_complex (norm_pos_iff.mp ((norm_nonneg q).trans_lt hx)))
    (commute_coe_complex x q).symm (norm_biquatInv_coe_complex_mul_lt_one q hx)

/-- Inverse-free Example 3.3(II) formula valid for all `q : ℍ[ℂ]` (including non-invertible `q`):
for `IsUnit x`, `Commute q x`, and `‖q * biquatInv x‖ < 1`,
`𝒳[C(n, m) qⁿ](x) = (q x⁻¹)ᵐ (1 - q x⁻¹)⁻⁽ᵐ⁺¹⁾`. -/
theorem example3_3_choose_general (m : ℕ) (q : ℍ[ℂ]) {x : ℍ[ℂ]}
    (hx : IsUnit x) (hcomm : Commute q x) (hroc : ‖q * biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ ((Nat.choose n m : ℕ) : ℍ[ℂ]) * q ^ n) x ∧
      biquatZTransform (fun n : ℕ ↦ ((Nat.choose n m : ℕ) : ℍ[ℂ]) * q ^ n) x =
        (q * biquatInv x) ^ m * biquatInv (1 - q * biquatInv x) ^ (m + 1) := by
  have hcomm_inv : Commute q (biquatInv x) := commute_biquatInv_right hcomm
  let y : ℍ[ℂ] := q * biquatInv x
  have hshift_eq :
      (fun n : ℕ ↦ ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ (n + m)) =
        fun n : ℕ ↦ y ^ m * (((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ n) := by
    funext n
    rw [pow_add, (Commute.pow_pow_self y n m).eq, ← mul_assoc,
      (Nat.cast_commute (Nat.choose (n + m) m) (y ^ m)).eq, mul_assoc]
  obtain ⟨hconv_add, hz_add⟩ := example3_3_choose_add m q hx hcomm hroc
  have hsum_add : Summable fun n : ℕ ↦ ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ n :=
    hconv_add.summable.congr fun n ↦ by rw [mul_assoc, ← hcomm_inv.mul_pow]
  have hsum_shift : Summable fun n : ℕ ↦ ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ (n + m) := by
    rw [hshift_eq]
    exact hsum_add.mul_left (y ^ m)
  have hsum_choose : Summable fun n : ℕ ↦ ((Nat.choose n m : ℕ) : ℍ[ℂ]) * y ^ n := by
    rw [← _root_.summable_nat_add_iff m]
    exact hsum_shift
  have hsplit := hsum_choose.sum_add_tsum_nat_add m
  have hinit :
      (∑ n ∈ Finset.range m, ((Nat.choose n m : ℕ) : ℍ[ℂ]) * y ^ n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn), Nat.cast_zero, zero_mul]
  rw [hinit, zero_add, hshift_eq, (hsum_add.hasSum.mul_left (y ^ m)).tsum_eq] at hsplit
  have hadd_val :
      (∑' n : ℕ, ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ n) =
        biquatInv (1 - y) ^ (m + 1) := by
    have h0 :
        (∑' n : ℕ, ((Nat.choose (n + m) m : ℕ) : ℍ[ℂ]) * y ^ n) =
          biquatInv (1 - y) ^ m * biquatInv (1 - y) := by
      simpa only [biquatZTransform_def, mul_assoc, ← hcomm_inv.mul_pow, hcomm_inv.symm.eq]
        using hz_add
    rw [h0, ← pow_succ]
  rw [hadd_val] at hsplit
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, hsum_choose.congr fun n ↦ by
    rw [mul_assoc, ← hcomm_inv.mul_pow]⟩, ?_⟩
  simp_rw [biquatZTransform_def, mul_assoc, ← hcomm_inv.mul_pow]
  exact hsplit.symm

/-- Example 3.3(II) / Table 2 Row 9 (Eq. (40)): when `IsUnit q`, `IsUnit x`, `Commute q x`, and
`‖q * biquatInv x‖ < 1`, `𝒳[C(n, m) qⁿ](x) = (x q⁻¹ - 1)⁻ᵐ (1 - q x⁻¹)⁻¹`. -/
theorem example3_3_choose (m : ℕ) {q x : ℍ[ℂ]}
    (hq : IsUnit q) (hx : IsUnit x) (hcomm : Commute q x) (hroc : ‖q * biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ ((Nat.choose n m : ℕ) : ℍ[ℂ]) * q ^ n) x ∧
      biquatZTransform (fun n : ℕ ↦ ((Nat.choose n m : ℕ) : ℍ[ℂ]) * q ^ n) x =
        biquatInv (x * biquatInv q - 1) ^ m * biquatInv (1 - q * biquatInv x) := by
  obtain ⟨hc, hz⟩ := example3_3_choose_general m q hx hcomm hroc
  refine ⟨hc, hz.trans ?_⟩
  have hcomm_y : Commute (q * biquatInv x) (biquatInv (1 - q * biquatInv x)) :=
    commute_biquatInv_right ((Commute.one_right _).sub_right (Commute.refl _))
  rw [biquatInv_mul_biquatInv_sub_one_eq hq hx hroc, hcomm_y.mul_pow, pow_succ, mul_assoc]

/-- Complex specialization of Example 3.3(II) / Table 2 Row 9: for `q : ℍ[ℂ]` with `IsUnit q` and
`x : ℂ` with `‖q‖ < ‖x‖`, `𝒳[C(n, m) qⁿ](x) = (x q⁻¹ - 1)⁻ᵐ (1 - q x⁻¹)⁻¹`. -/
theorem example3_3_choose_complex (m : ℕ) {q : ℍ[ℂ]} (hq : IsUnit q) {x : ℂ} (hx : ‖q‖ < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ ((Nat.choose n m : ℕ) : ℍ[ℂ]) * q ^ n) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ ((Nat.choose n m : ℕ) : ℍ[ℂ]) * q ^ n) (x : ℍ[ℂ]) =
        biquatInv ((x : ℍ[ℂ]) * biquatInv q - 1) ^ m *
          biquatInv (1 - q * biquatInv (x : ℍ[ℂ])) :=
  example3_3_choose m hq (isUnit_coe_complex (norm_pos_iff.mp ((norm_nonneg q).trans_lt hx)))
    (commute_coe_complex x q).symm (norm_biquatInv_coe_complex_mul_lt_one q hx)

/-- Example 3.3(III), Eq. (47): for any invertible `x : ℍ[ℂ]`,
`𝒳[(n!)⁻¹](x) = biquatExp (biquatInv x)`. -/
theorem example3_3_inv_factorial {x : ℍ[ℂ]} (hx : IsUnit x) :
    BiquatZConvergesAt (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ : ℂ) : ℍ[ℂ])) x ∧
      biquatZTransform (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ : ℂ) : ℍ[ℂ])) x =
        biquatExp (biquatInv x) := by
  have hterm (n : ℕ) :
      (((n.factorial : ℂ)⁻¹ : ℂ) : ℍ[ℂ]) * biquatInv x ^ n =
        ((n.factorial : ℂ)⁻¹ : ℂ) • biquatInv x ^ n :=
    Quaternion.coe_mul_eq_smul _ _
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, (summable_biquatExp_terms (biquatInv x)).congr
    fun n ↦ (hterm n).symm⟩, ?_⟩
  simp_rw [biquatZTransform_def, hterm]
  exact (biquatExp_def (biquatInv x)).symm

/-- Example 3.3(III) / Table 2 Row 10 (Eqs. (41), (48)): for `IsUnit x` and `Commute q x`,
`𝒳[(n!)⁻¹ qⁿ](x) = biquatExp (q * biquatInv x)`. -/
theorem example3_3_pow_div_factorial (q : ℍ[ℂ]) {x : ℍ[ℂ]}
    (hx : IsUnit x) (hcomm : Commute q x) :
    BiquatZConvergesAt (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ : ℂ) : ℍ[ℂ]) * q ^ n) x ∧
      biquatZTransform (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ : ℂ) : ℍ[ℂ]) * q ^ n) x =
        biquatExp (q * biquatInv x) := by
  have hcomm_inv : Commute q (biquatInv x) := commute_biquatInv_right hcomm
  have hterm (n : ℕ) :
      ((((n.factorial : ℂ)⁻¹ : ℂ) : ℍ[ℂ]) * q ^ n) * biquatInv x ^ n =
        ((n.factorial : ℂ)⁻¹ : ℂ) • (q * biquatInv x) ^ n := by
    rw [mul_assoc, ← hcomm_inv.mul_pow, Quaternion.coe_mul_eq_smul]
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, (summable_biquatExp_terms (q * biquatInv x)).congr
    fun n ↦ (hterm n).symm⟩, ?_⟩
  simp_rw [biquatZTransform_def, hterm]
  exact (biquatExp_def (q * biquatInv x)).symm

/-- Complex specialization of Example 3.3(III) / Table 2 Row 10: for all `q : ℍ[ℂ]` and all
nonzero `x : ℂ`, `𝒳[(n!)⁻¹ qⁿ](x) = biquatExp (q * x⁻¹)`. -/
theorem example3_3_pow_div_factorial_complex (q : ℍ[ℂ]) {x : ℂ} (hx : x ≠ 0) :
    BiquatZConvergesAt (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ : ℂ) : ℍ[ℂ]) * q ^ n) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ : ℂ) : ℍ[ℂ]) * q ^ n) (x : ℍ[ℂ]) =
        biquatExp (q * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  obtain ⟨hc, hz⟩ := example3_3_pow_div_factorial q (isUnit_coe_complex hx)
    (commute_coe_complex x q).symm
  refine ⟨hc, ?_⟩
  rwa [biquatInv_coe_complex] at hz

end Papers.arxiv_2108_02975
