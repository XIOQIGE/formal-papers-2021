module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Caldararu, Yunfan He, Shengyuan Huang, "Moonshine at Landau-Ginzburg points",
arXiv:2107.12405v1, https://arxiv.org/abs/2107.12405 (DOI: https://doi.org/10.1090/proc/16667).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2107_12405.Foundations

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Power Series Expansions, Rational Inversion, and `E₂` Generating Series

This module proves the algebraic power-series results in `ℚ⟦X⟧` and the Section 2 elliptic curve
divisor-sum identity for Caldararu–He–Huang (`arXiv:2107.12405v1`):

1. **Formal power series and integrality**: `gHexSeries`, `hHexSeries`, `gSqSeries`, `hSqSeries`,
   `wHexSeries`, `wSqSeries`, `hesseJSeries`, `quarticJSeries`, and integer-coefficient proofs
   `exists_int_hesseJSeries_coeff` and `exists_int_quarticJSeries_coeff`.
2. **Exact displayed Taylor coefficients**: `hesseJSeries_coeffs`
   (`13824 t³ - 46656 t⁶ + 99144 t⁹ - 171315 t¹² + 263169 t¹⁵`) and `quarticJSeries_coeffs`
   (`1728 + 20736 t² + 147456 t⁴ + 851968 t⁶ + 4456448 t⁸`), plus complex derivative bridges
   `iteratedDeriv_hesseJ_zero_div_factorial` and `iteratedDeriv_quarticJ_zero_div_factorial`.
3. **Unique rational elliptic-expansion coefficients**: `hexElliptic_coeffs_unique`
   (`0, 13824, -39744, 1920024/35, -1736613/35`) and `sqElliptic_coeffs_unique`
   (`1728, 20736, 105984, 1594112/5, 3398656/5`).
4. **Section 2 `E₂` generating series**: `divisor_sum_eq_sigma_one` and
   `neg_inv_24_mul_E2_eq_tsum`.

## Main declarations

- `Papers.arxiv_2107_12405.gHexSeries`, `hHexSeries`, `gSqSeries`, `hSqSeries`,
  `wHexSeries`, `wSqSeries`, `hesseJSeries`, `quarticJSeries`
- `Papers.arxiv_2107_12405.exists_int_hesseJSeries_coeff`,
  `Papers.arxiv_2107_12405.exists_int_quarticJSeries_coeff`,
  `Papers.arxiv_2107_12405.hesseJSeries_coeffs`,
  `Papers.arxiv_2107_12405.quarticJSeries_coeffs`
- `Papers.arxiv_2107_12405.iteratedDeriv_hesseJ_zero_div_factorial`,
  `Papers.arxiv_2107_12405.iteratedDeriv_quarticJ_zero_div_factorial`,
  `Papers.arxiv_2107_12405.hexElliptic_coeffs_unique`,
  `Papers.arxiv_2107_12405.sqElliptic_coeffs_unique`
- `Papers.arxiv_2107_12405.divisor_sum_eq_sigma_one`,
  `Papers.arxiv_2107_12405.neg_inv_24_mul_E2_eq_tsum`

## Source correspondence

- `main.tex` (`arXiv:2107.12405v1`):
  - Elliptic expansion coefficients (`\label{subsec:rescale}`, lines 116–120):
    `hexElliptic_coeffs_unique`, `sqElliptic_coeffs_unique`.
  - Conjecture 1(a)–(b) series and coefficient integrality (`\label{conj:main}`, lines 155–172):
    `hesseJSeries`, `quarticJSeries`, `exists_int_hesseJSeries_coeff`,
    `exists_int_quarticJSeries_coeff`, `hesseJSeries_coeffs`, `quarticJSeries_coeffs`,
    `iteratedDeriv_hesseJ_zero_div_factorial`, `iteratedDeriv_quarticJ_zero_div_factorial`.
  - Section 2 divisor-sum and `E₂` generating series (lines 231–235):
    `divisor_sum_eq_sigma_one`, `neg_inv_24_mul_E2_eq_tsum`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_12405

open Complex EisensteinSeries Filter ModularForm PowerSeries Topology UpperHalfPlane
open scoped ArithmeticFunction.sigma ModularForm

/-! ### 4. Formal Power Series over `ℚ`, Integrality, and Displayed Coefficients -/

section FormalPowerSeries

/-- Formal power series `g_hex(t) = ∑ gHexCoeff n * t^(3n)` in `ℚ⟦X⟧`. -/
def gHexSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if 3 ∣ k then gHexCoeff (k / 3) else 0
/-- Definitional unfolding of `gHexSeries`. -/
theorem gHexSeries_def :
    gHexSeries = PowerSeries.mk fun k ↦ if 3 ∣ k then gHexCoeff (k / 3) else 0 := by rfl

/-- Formal power series `h_hex(t) = ∑ hHexCoeff n * t^(3n + 1)` in `ℚ⟦X⟧`. -/
def hHexSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if k % 3 = 1 then hHexCoeff (k / 3) else 0
/-- Definitional unfolding of `hHexSeries`. -/
theorem hHexSeries_def :
    hHexSeries = PowerSeries.mk fun k ↦ if k % 3 = 1 then hHexCoeff (k / 3) else 0 := by rfl

/-- Formal power series `g_sq(t) = ∑ gSqCoeff n * t^(2n)` in `ℚ⟦X⟧`. -/
def gSqSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if 2 ∣ k then gSqCoeff (k / 2) else 0
/-- Definitional unfolding of `gSqSeries`. -/
theorem gSqSeries_def :
    gSqSeries = PowerSeries.mk fun k ↦ if 2 ∣ k then gSqCoeff (k / 2) else 0 := by rfl

/-- Formal power series `h_sq(t) = ∑ hSqCoeff n * t^(2n + 1)` in `ℚ⟦X⟧`. -/
def hSqSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if k % 2 = 1 then hSqCoeff (k / 2) else 0
/-- Definitional unfolding of `hSqSeries`. -/
theorem hSqSeries_def :
    hSqSeries = PowerSeries.mk fun k ↦ if k % 2 = 1 then hSqCoeff (k / 2) else 0 := by rfl

/-- Formal ratio `w_hex(t) = h_hex(t) / g_hex(t)` in `ℚ⟦X⟧`. -/
def wHexSeries : PowerSeries ℚ := hHexSeries * PowerSeries.invOfUnit gHexSeries 1
/-- Definitional unfolding of `wHexSeries`. -/
theorem wHexSeries_def : wHexSeries = hHexSeries * PowerSeries.invOfUnit gHexSeries 1 := by rfl

/-- Formal ratio `w_sq(t) = h_sq(t) / g_sq(t)` in `ℚ⟦X⟧`. -/
def wSqSeries : PowerSeries ℚ := hSqSeries * PowerSeries.invOfUnit gSqSeries 1
/-- Definitional unfolding of `wSqSeries`. -/
theorem wSqSeries_def : wSqSeries = hSqSeries * PowerSeries.invOfUnit gSqSeries 1 := by rfl

/-- Formal power series `27 X³ ((8 - X³) / (1 + X³))³` in `ℚ⟦X⟧` for Conjecture 1(a). -/
def hesseJSeries : PowerSeries ℚ :=
  27 * X ^ 3 * ((8 - X ^ 3) * PowerSeries.invOfUnit (1 + X ^ 3) 1) ^ 3
/-- Definitional unfolding of `hesseJSeries`. -/
theorem hesseJSeries_def :
    hesseJSeries = 27 * X ^ 3 * ((8 - X ^ 3) * PowerSeries.invOfUnit (1 + X ^ 3) 1) ^ 3 := by rfl

/-- Formal power series `(192 + 256 X²) ((3 + 4 X²) / (1 - 4 X²))²` in `ℚ⟦X⟧` for Conjecture 1(b).
-/
def quarticJSeries : PowerSeries ℚ :=
  (192 + 256 * X ^ 2) * ((3 + 4 * X ^ 2) * PowerSeries.invOfUnit (1 - 4 * X ^ 2) 1) ^ 2
/-- Definitional unfolding of `quarticJSeries`. -/
theorem quarticJSeries_def :
    quarticJSeries =
      (192 + 256 * X ^ 2) * ((3 + 4 * X ^ 2) * PowerSeries.invOfUnit (1 - 4 * X ^ 2) 1) ^ 2 := by
  rfl

private def geomAltSeries : PowerSeries ℚ := PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k
private def geomFourSeries : PowerSeries ℚ := PowerSeries.mk fun k ↦ (4 : ℚ) ^ k
private def hesseBaseSeries : PowerSeries ℚ := 27 * X * ((8 - X) * geomAltSeries) ^ 3
private def quarticBaseSeries : PowerSeries ℚ :=
  (192 + 256 * X) * ((3 + 4 * X) * geomFourSeries) ^ 2

private lemma invOfUnit_eq_of_mul_eq_one {a b : PowerSeries ℚ}
    (ha : PowerSeries.constantCoeff a = (1 : ℚˣ)) (hab : a * b = 1) :
    PowerSeries.invOfUnit a 1 = b := by
  calc PowerSeries.invOfUnit a 1 = PowerSeries.invOfUnit a 1 * (a * b) := by rw [hab, mul_one]
    _ = (PowerSeries.invOfUnit a 1 * a) * b := by ring
    _ = b := by rw [PowerSeries.invOfUnit_mul a 1 ha, one_mul]

private lemma hesseJSeries_eq_expand :
    hesseJSeries = PowerSeries.expand 3 (by norm_num) hesseBaseSeries := by
  have h0 : (1 + X : PowerSeries ℚ) * geomAltSeries = 1 := by
    ext n; rw [add_mul, one_mul, map_add]
    cases n with
    | zero => simp [geomAltSeries]
    | succ n => rw [PowerSeries.coeff_succ_X_mul]; simp [geomAltSeries, pow_succ]
  have hinv : PowerSeries.invOfUnit (1 + X ^ 3 : PowerSeries ℚ) 1 =
      PowerSeries.expand 3 (by norm_num) geomAltSeries := by
    refine invOfUnit_eq_of_mul_eq_one (by simp) ?_
    rw [← show PowerSeries.expand 3 (by norm_num) (1 + X : PowerSeries ℚ) = 1 + X ^ 3 by
      simp [map_add, map_one, PowerSeries.expand_X], ← map_mul, h0, map_one]
  rw [hesseJSeries_def, hinv, hesseBaseSeries]
  simp [map_mul, map_pow, map_sub, map_ofNat, PowerSeries.expand_X]

private lemma quarticJSeries_eq_expand :
    quarticJSeries = PowerSeries.expand 2 (by norm_num) quarticBaseSeries := by
  have h0 : (1 - 4 * X : PowerSeries ℚ) * geomFourSeries = 1 := by
    ext n; rw [sub_mul, one_mul, mul_assoc, map_sub]
    cases n with
    | zero => simp [geomFourSeries]
    | succ n =>
      rw [show (4 : PowerSeries ℚ) * (X * geomFourSeries) = PowerSeries.C 4 * (X * geomFourSeries)
        from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [geomFourSeries, pow_succ']
  have hinv : PowerSeries.invOfUnit (1 - 4 * X ^ 2 : PowerSeries ℚ) 1 =
      PowerSeries.expand 2 (by norm_num) geomFourSeries := by
    refine invOfUnit_eq_of_mul_eq_one (by simp) ?_
    rw [← show PowerSeries.expand 2 (by norm_num) (1 - 4 * X : PowerSeries ℚ) = 1 - 4 * X ^ 2 by
      simp [map_sub, map_one, map_mul, map_ofNat, PowerSeries.expand_X], ← map_mul, h0, map_one]
  rw [quarticJSeries_def, hinv, quarticBaseSeries]
  simp [map_mul, map_pow, map_add, map_ofNat, PowerSeries.expand_X]

private lemma coeff_map_expand_int {m : ℕ} (hm : m ≠ 0) (f : PowerSeries ℤ) (k : ℕ) :
    (PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.expand m hm f)).coeff k =
      (PowerSeries.expand m hm (PowerSeries.map (Int.castRingHom ℚ) f)).coeff k := by
  by_cases hd : m ∣ k
  · rcases hd with ⟨j, rfl⟩
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd m hm _ hd,
      PowerSeries.coeff_expand_of_not_dvd m hm _ hd, map_zero]

/-- Every power-series coefficient of `hesseJSeries` is an integer (`main.tex` line 171). -/
theorem exists_int_hesseJSeries_coeff (n : ℕ) : ∃ m : ℤ, hesseJSeries.coeff n = m := by
  let gZ : PowerSeries ℤ := PowerSeries.mk fun k ↦ (-1 : ℤ) ^ k
  let hZ : PowerSeries ℤ := PowerSeries.expand 3 (by norm_num) (27 * X * ((8 - X) * gZ) ^ 3)
  refine ⟨hZ.coeff n, ?_⟩
  rw [← show (PowerSeries.map (Int.castRingHom ℚ) hZ).coeff n = (hZ.coeff n : ℚ) from
    PowerSeries.coeff_map _ _ _, coeff_map_expand_int, hesseJSeries_eq_expand, hesseBaseSeries]
  have hg : PowerSeries.map (Int.castRingHom ℚ) gZ = geomAltSeries := by
    ext k; simp [gZ, geomAltSeries, PowerSeries.coeff_map]
  simp only [map_mul, map_pow, map_sub, map_ofNat, PowerSeries.map_X, hg]

/-- Every power-series coefficient of `quarticJSeries` is an integer (`main.tex` line 171). -/
theorem exists_int_quarticJSeries_coeff (n : ℕ) : ∃ m : ℤ, quarticJSeries.coeff n = m := by
  let gZ : PowerSeries ℤ := PowerSeries.mk fun k ↦ (4 : ℤ) ^ k
  let qZ : PowerSeries ℤ := PowerSeries.expand 2 (by norm_num)
    ((192 + 256 * X) * ((3 + 4 * X) * gZ) ^ 2)
  refine ⟨qZ.coeff n, ?_⟩
  rw [← show (PowerSeries.map (Int.castRingHom ℚ) qZ).coeff n = (qZ.coeff n : ℚ) from
    PowerSeries.coeff_map _ _ _, coeff_map_expand_int, quarticJSeries_eq_expand, quarticBaseSeries]
  have hg : PowerSeries.map (Int.castRingHom ℚ) gZ = geomFourSeries := by
    ext k; simp [gZ, geomFourSeries, PowerSeries.coeff_map]
  simp only [map_mul, map_pow, map_add, map_ofNat, PowerSeries.map_X, hg]

/-- Exact coefficients of Conjecture 1(a)'s Hesse series (`main.tex` line 156):
`13824 t³ - 46656 t⁶ + 99144 t⁹ - 171315 t¹² + 263169 t¹⁵ - ⋯`. -/
theorem hesseJSeries_coeffs :
    hesseJSeries.coeff 0 = 0 ∧
    hesseJSeries.coeff 3 = 13824 ∧
    hesseJSeries.coeff 6 = -46656 ∧
    hesseJSeries.coeff 9 = 99144 ∧
    hesseJSeries.coeff 12 = -171315 ∧
    hesseJSeries.coeff 15 = 263169 := by
  have hmul : hesseBaseSeries * (1 + X) ^ 3 = 27 * X * (8 - X) ^ 3 := by
    have h0 : geomAltSeries * (1 + X) = 1 := by
      ext n; rw [mul_add, mul_one, map_add]
      cases n with
      | zero => simp [geomAltSeries]
      | succ n => rw [mul_comm, PowerSeries.coeff_succ_X_mul]; simp [geomAltSeries, pow_succ]
    calc hesseBaseSeries * (1 + X) ^ 3 = 27 * X * (8 - X) ^ 3 * (geomAltSeries * (1 + X)) ^ 3 := by
          rw [hesseBaseSeries]; ring
      _ = 27 * X * (8 - X) ^ 3 := by rw [h0, one_pow, mul_one]
  have hpoly : (1 + X : PowerSeries ℚ) ^ 3 = 1 + PowerSeries.C 3 * X + PowerSeries.C 3 * X ^ 2 +
      X ^ 3 := by simp only [map_ofNat]; ring
  have hrhs : (27 * X * (8 - X) ^ 3 : PowerSeries ℚ) = PowerSeries.C 13824 * X -
      PowerSeries.C 5184 * X ^ 2 + PowerSeries.C 648 * X ^ 3 - PowerSeries.C 27 * X ^ 4 := by
    simp only [map_ofNat]; ring
  have hstep (k : ℕ) :
      hesseBaseSeries.coeff k + (if 1 ≤ k then 3 * hesseBaseSeries.coeff (k - 1) else 0) +
        (if 2 ≤ k then 3 * hesseBaseSeries.coeff (k - 2) else 0) +
        (if 3 ≤ k then hesseBaseSeries.coeff (k - 3) else 0) =
      (if k = 1 then 13824 else 0) - (if k = 2 then 5184 else 0) +
        (if k = 3 then 648 else 0) - (if k = 4 then 27 else 0) := by
    have hc := congrArg (fun s : PowerSeries ℚ ↦ s.coeff k) hmul
    rw [hpoly, hrhs, mul_add, mul_add, mul_add, mul_one, map_add, map_add, map_add,
      map_sub, map_add, map_sub, mul_comm _ (PowerSeries.C 3 * X), mul_assoc,
      mul_comm _ (PowerSeries.C 3 * X ^ 2), mul_assoc, mul_comm _ (X ^ 3),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      show (X : PowerSeries ℚ) * hesseBaseSeries = X ^ 1 * hesseBaseSeries by rw [pow_one],
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow] at hc
    simpa [mul_ite] using hc
  have h0 : hesseBaseSeries.coeff 0 = 0 := by simpa using hstep 0
  have h1 : hesseBaseSeries.coeff 1 = 13824 := by have := hstep 1; simp [h0] at this; linarith
  have h2 : hesseBaseSeries.coeff 2 = -46656 := by have := hstep 2; simp [h0, h1] at this; linarith
  have h3 : hesseBaseSeries.coeff 3 = 99144 := by
    have := hstep 3; simp [h0, h1, h2] at this; linarith
  have h4 : hesseBaseSeries.coeff 4 = -171315 := by
    have := hstep 4; simp [h1, h2, h3] at this; linarith
  have h5 : hesseBaseSeries.coeff 5 = 263169 := by
    have := hstep 5; simp [h2, h3, h4] at this; linarith
  have hbase (m : ℕ) : hesseJSeries.coeff (3 * m) = hesseBaseSeries.coeff m := by
    rw [hesseJSeries_eq_expand, PowerSeries.coeff_expand_mul]
  exact ⟨by simpa [h0] using hbase 0, by simpa [h1] using hbase 1, by simpa [h2] using hbase 2,
    by simpa [h3] using hbase 3, by simpa [h4] using hbase 4, by simpa [h5] using hbase 5⟩

/-- Exact coefficients of Conjecture 1(b)'s quartic series (`main.tex` line 165):
`1728 + 20736 t² + 147456 t⁴ + 851968 t⁶ + 4456448 t⁸ + ⋯`. -/
theorem quarticJSeries_coeffs :
    quarticJSeries.coeff 0 = 1728 ∧
    quarticJSeries.coeff 2 = 20736 ∧
    quarticJSeries.coeff 4 = 147456 ∧
    quarticJSeries.coeff 6 = 851968 ∧
    quarticJSeries.coeff 8 = 4456448 := by
  have hmul : quarticBaseSeries * (1 - 4 * X) ^ 2 = (192 + 256 * X) * (3 + 4 * X) ^ 2 := by
    have h0 : geomFourSeries * (1 - 4 * X) = 1 := by
      ext n; rw [mul_sub, mul_one, map_sub]
      cases n with
      | zero => simp [geomFourSeries]
      | succ n =>
        rw [show geomFourSeries * (4 * X) = PowerSeries.C 4 * (X * geomFourSeries) by
          simp only [map_ofNat]; ring, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
        simp [geomFourSeries, pow_succ']
    calc quarticBaseSeries * (1 - 4 * X) ^ 2 =
          (192 + 256 * X) * (3 + 4 * X) ^ 2 * (geomFourSeries * (1 - 4 * X)) ^ 2 := by
          rw [quarticBaseSeries]; ring
      _ = (192 + 256 * X) * (3 + 4 * X) ^ 2 := by rw [h0, one_pow, mul_one]
  have hpoly : (1 - 4 * X : PowerSeries ℚ) ^ 2 =
      1 - PowerSeries.C 8 * X + PowerSeries.C 16 * X ^ 2 := by simp only [map_ofNat]; ring
  have hrhs : ((192 + 256 * X) * (3 + 4 * X) ^ 2 : PowerSeries ℚ) =
      PowerSeries.C 1728 + PowerSeries.C 6912 * X + PowerSeries.C 9216 * X ^ 2 +
        PowerSeries.C 4096 * X ^ 3 := by simp only [map_ofNat]; ring
  have hstep (k : ℕ) :
      quarticBaseSeries.coeff k - (if 1 ≤ k then 8 * quarticBaseSeries.coeff (k - 1) else 0) +
        (if 2 ≤ k then 16 * quarticBaseSeries.coeff (k - 2) else 0) =
      (if k = 0 then 1728 else 0) + (if k = 1 then 6912 else 0) +
        (if k = 2 then 9216 else 0) + (if k = 3 then 4096 else 0) := by
    have hc := congrArg (fun s : PowerSeries ℚ ↦ s.coeff k) hmul
    rw [hpoly, hrhs, mul_add, mul_sub, mul_one, map_add, map_sub, map_add, map_add, map_add,
      mul_comm _ (PowerSeries.C 8 * X), mul_assoc, mul_comm _ (PowerSeries.C 16 * X ^ 2),
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      show (X : PowerSeries ℚ) * quarticBaseSeries = X ^ 1 * quarticBaseSeries by rw [pow_one],
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow] at hc
    simpa [mul_ite] using hc
  have h0 : quarticBaseSeries.coeff 0 = 1728 := by simpa using hstep 0
  have h1 : quarticBaseSeries.coeff 1 = 20736 := by have := hstep 1; simp [h0] at this; linarith
  have h2 : quarticBaseSeries.coeff 2 = 147456 := by
    have := hstep 2; simp [h0, h1] at this; linarith
  have h3 : quarticBaseSeries.coeff 3 = 851968 := by
    have := hstep 3; simp [h1, h2] at this; linarith
  have h4 : quarticBaseSeries.coeff 4 = 4456448 := by
    have := hstep 4; simp [h2, h3] at this; linarith
  have hbase (m : ℕ) : quarticJSeries.coeff (2 * m) = quarticBaseSeries.coeff m := by
    rw [quarticJSeries_eq_expand, PowerSeries.coeff_expand_mul]
  exact ⟨by simpa [h0] using hbase 0, by simpa [h1] using hbase 1, by simpa [h2] using hbase 2,
    by simpa [h3] using hbase 3, by simpa [h4] using hbase 4⟩

private lemma taylor_series_eq_of_mul_poly {f p q : ℂ → ℂ} {P Q : PowerSeries ℚ}
    (hf : AnalyticAt ℂ f 0) (hp : AnalyticAt ℂ p 0) (hp0 : p 0 ≠ 0)
    (heq : (fun t ↦ f t * p t) =ᶠ[𝓝 (0 : ℂ)] q)
    (hP : ∀ n, iteratedDeriv n p 0 / (n.factorial : ℂ) = (P.coeff n : ℂ))
    (hQ : ∀ n, iteratedDeriv n q 0 / (n.factorial : ℂ) = (Q.coeff n : ℂ))
    {R : PowerSeries ℚ} (hRP : R * P = Q) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = (R.coeff n : ℂ) := by
  let F : PowerSeries ℂ := PowerSeries.mk fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)
  have hFP : F * PowerSeries.map (Rat.castHom ℂ) P = PowerSeries.map (Rat.castHom ℂ) Q := by
    ext k
    have hmul := iteratedDeriv_mul (n := k) (x := (0 : ℂ))
      (hf.contDiffAt.of_le le_top) (hp.contDiffAt.of_le le_top)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ F.coeff i * (PowerSeries.map (Rat.castHom ℂ) P).coeff j)]
    change _ = (Q.coeff k : ℂ)
    rw [← hQ k, ← heq.iteratedDeriv_eq]
    change _ = (iteratedDeriv k (f * p) 0) / (k.factorial : ℂ)
    rw [hmul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_map]
    change _ * (P.coeff (k - i) : ℂ) = _
    rw [← hP (k - i)]
    have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
        (k.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    field_simp [Nat.cast_ne_zero.mpr i.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero, Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    linear_combination iteratedDeriv i f 0 * iteratedDeriv (k - i) p 0 * hch.symm
  have hP0 : PowerSeries.constantCoeff (PowerSeries.map (Rat.castHom ℂ) P) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    change (P.coeff 0 : ℂ) ≠ 0; rw [← hP 0]; simpa using hp0
  have hFR : F = PowerSeries.map (Rat.castHom ℂ) R := by
    have hdiff : (F - PowerSeries.map (Rat.castHom ℂ) R) * PowerSeries.map (Rat.castHom ℂ) P = 0 :=
      by rw [sub_mul, hFP, ← map_mul, hRP, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right fun h ↦ hP0 (by rw [h, map_zero]))
  simpa [F, PowerSeries.coeff_map] using congrArg (fun s : PowerSeries ℂ ↦ s.coeff n) hFR

private lemma iteratedDeriv_poly4 (c0 c1 c2 c3 : ℚ) (e0 e1 e2 e3 n : ℕ) :
    iteratedDeriv n (fun t : ℂ ↦ (c0 : ℂ) * t ^ e0 + (c1 : ℂ) * t ^ e1 +
        (c2 : ℂ) * t ^ e2 + (c3 : ℂ) * t ^ e3) 0 / (n.factorial : ℂ) =
      ((PowerSeries.C c0 * X ^ e0 + PowerSeries.C c1 * X ^ e1 +
        PowerSeries.C c2 * X ^ e2 + PowerSeries.C c3 * X ^ e3).coeff n : ℂ) := by
  have hpow : ∀ m k : ℕ,
      iteratedDeriv k (fun t : ℂ ↦ t ^ m) 0 / (k.factorial : ℂ) = if k = m then 1 else 0 := by
    intro m k
    have h : iteratedDeriv k (fun t : ℂ ↦ t ^ m) 0 = if k = m then (m.factorial : ℂ) else 0 := by
      induction k generalizing m with
      | zero => cases m <;> simp
      | succ k ih =>
        rw [iteratedDeriv_succ']
        cases m with
        | zero => simp
        | succ m =>
          rw [show deriv (fun t : ℂ ↦ t ^ (m + 1)) = fun t : ℂ ↦ ((m + 1 : ℕ) : ℂ) * t ^ m by
            ext t; simp, iteratedDeriv_const_mul_field, ih m]
          split_ifs with h1 h2
          · cases h1; rw [Nat.factorial_succ, Nat.cast_mul]
          · omega
          · omega
          · simp
    rw [h]; split_ifs with hkm
    · subst hkm; exact div_self (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    · simp
  have hcd (c : ℂ) (e : ℕ) : ContDiffAt ℂ n (fun t : ℂ ↦ c * t ^ e) 0 :=
    (contDiff_const.mul (contDiff_id.pow e)).contDiffAt
  have h1 := iteratedDeriv_fun_add ((hcd c0 e0).add (hcd c1 e1) |>.add (hcd c2 e2)) (hcd c3 e3)
  have h2 := iteratedDeriv_fun_add ((hcd c0 e0).add (hcd c1 e1)) (hcd c2 e2)
  have h3 := iteratedDeriv_fun_add (hcd c0 e0) (hcd c1 e1)
  rw [h1, h2, h3, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, add_div, add_div, add_div,
    mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc, hpow, hpow, hpow, hpow]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Rat.cast_add, Rat.cast_mul]
  split_ifs <;> simp

/-- Bridge between formal coefficients of `hesseJSeries` and complex Taylor coefficients of
`hesseJ` at `0`. -/
theorem iteratedDeriv_hesseJ_zero_div_factorial (n : ℕ) :
    iteratedDeriv n hesseJ 0 / (n.factorial : ℂ) = (hesseJSeries.coeff n : ℂ) := by
  let p : ℂ → ℂ := fun t ↦ (1 + t ^ 3) ^ 3
  let q : ℂ → ℂ := fun t ↦ 27 * t ^ 3 * (8 - t ^ 3) ^ 3
  let P : PowerSeries ℚ := (1 + X ^ 3) ^ 3
  let Q : PowerSeries ℚ := 27 * X ^ 3 * (8 - X ^ 3) ^ 3
  have hf_an : AnalyticAt ℂ hesseJ 0 := by
    rw [show hesseJ = fun t ↦ 27 * t ^ 3 * ((8 - t ^ 3) / (1 + t ^ 3)) ^ 3 from funext hesseJ_def]
    fun_prop (disch := norm_num)
  have heq : (fun t ↦ hesseJ t * p t) =ᶠ[𝓝 (0 : ℂ)] q := by
    filter_upwards [(continuousAt_const.add (continuousAt_id.pow 3)).eventually_ne
      (by norm_num : (1 : ℂ) + 0 ^ 3 ≠ 0)] with t ht
    have ht' : (1 : ℂ) + t ^ 3 ≠ 0 := ht
    rw [hesseJ_def]; dsimp only [p, q]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 ht')]
  have hp_eq : p = fun t : ℂ ↦ ((1 : ℚ) : ℂ) * t ^ 0 + ((3 : ℚ) : ℂ) * t ^ 3 +
      ((3 : ℚ) : ℂ) * t ^ 6 + ((1 : ℚ) : ℂ) * t ^ 9 := by ext t; dsimp only [p]; push_cast; ring
  have hP_eq : P = PowerSeries.C 1 * X ^ 0 + PowerSeries.C 3 * X ^ 3 + PowerSeries.C 3 * X ^ 6 +
      PowerSeries.C 1 * X ^ 9 := by dsimp only [P]; simp only [map_one, map_ofNat]; ring
  have hq_eq : q = fun t : ℂ ↦ ((13824 : ℚ) : ℂ) * t ^ 3 + ((-5184 : ℚ) : ℂ) * t ^ 6 +
      ((648 : ℚ) : ℂ) * t ^ 9 + ((-27 : ℚ) : ℂ) * t ^ 12 := by
    ext t; dsimp only [q]; push_cast; ring
  have hQ_eq : Q = PowerSeries.C 13824 * X ^ 3 + PowerSeries.C (-5184) * X ^ 6 +
      PowerSeries.C 648 * X ^ 9 + PowerSeries.C (-27) * X ^ 12 := by
    dsimp only [Q]; simp only [map_neg, map_ofNat]; ring
  have hRP : hesseJSeries * P = Q := by
    rw [hesseJSeries_def]; dsimp only [P, Q]
    have hinv : PowerSeries.invOfUnit (1 + X ^ 3 : PowerSeries ℚ) 1 * (1 + X ^ 3) = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp)
    calc ((27 : PowerSeries ℚ) * X ^ 3 * ((8 - X ^ 3) * PowerSeries.invOfUnit (1 + X ^ 3) 1) ^ 3) *
          (1 + X ^ 3) ^ 3
        = 27 * X ^ 3 * (8 - X ^ 3) ^ 3 *
            (PowerSeries.invOfUnit (1 + X ^ 3) 1 * (1 + X ^ 3)) ^ 3 := by ring
      _ = 27 * X ^ 3 * (8 - X ^ 3) ^ 3 := by rw [hinv, one_pow, mul_one]
  exact taylor_series_eq_of_mul_poly hf_an (by dsimp only [p]; fun_prop) (by simp [p]) heq
    (fun k ↦ by rw [hp_eq, hP_eq]; exact iteratedDeriv_poly4 1 3 3 1 0 3 6 9 k)
    (fun k ↦ by rw [hq_eq, hQ_eq]; exact iteratedDeriv_poly4 13824 (-5184) 648 (-27) 3 6 9 12 k)
    hRP n

/-- Bridge between formal coefficients of `quarticJSeries` and complex Taylor coefficients of
`quarticJ` at `0`. -/
theorem iteratedDeriv_quarticJ_zero_div_factorial (n : ℕ) :
    iteratedDeriv n quarticJ 0 / (n.factorial : ℂ) = (quarticJSeries.coeff n : ℂ) := by
  let p : ℂ → ℂ := fun t ↦ (1 - 4 * t ^ 2) ^ 2
  let q : ℂ → ℂ := fun t ↦ (192 + 256 * t ^ 2) * (3 + 4 * t ^ 2) ^ 2
  let P : PowerSeries ℚ := (1 - 4 * X ^ 2) ^ 2
  let Q : PowerSeries ℚ := (192 + 256 * X ^ 2) * (3 + 4 * X ^ 2) ^ 2
  have hf_an : AnalyticAt ℂ quarticJ 0 := by
    rw [show quarticJ = fun t ↦ (192 + 256 * t ^ 2) * ((3 + 4 * t ^ 2) / (1 - 4 * t ^ 2)) ^ 2
      from funext quarticJ_def]
    fun_prop (disch := norm_num)
  have heq : (fun t ↦ quarticJ t * p t) =ᶠ[𝓝 (0 : ℂ)] q := by
    filter_upwards [(continuousAt_const.sub (continuousAt_const.mul
      (continuousAt_id.pow 2))).eventually_ne (by norm_num : (1 : ℂ) - 4 * 0 ^ 2 ≠ 0)] with t ht
    have ht' : (1 : ℂ) - 4 * t ^ 2 ≠ 0 := ht
    rw [quarticJ_def]; dsimp only [p, q]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 ht')]
  have hp_eq : p = fun t : ℂ ↦ ((1 : ℚ) : ℂ) * t ^ 0 + ((-8 : ℚ) : ℂ) * t ^ 2 +
      ((16 : ℚ) : ℂ) * t ^ 4 + ((0 : ℚ) : ℂ) * t ^ 0 := by ext t; dsimp only [p]; push_cast; ring
  have hP_eq : P = PowerSeries.C 1 * X ^ 0 + PowerSeries.C (-8) * X ^ 2 +
      PowerSeries.C 16 * X ^ 4 + PowerSeries.C 0 * X ^ 0 := by
    dsimp only [P]; simp only [map_neg, map_ofNat, map_one, map_zero]; ring
  have hq_eq : q = fun t : ℂ ↦ ((1728 : ℚ) : ℂ) * t ^ 0 + ((6912 : ℚ) : ℂ) * t ^ 2 +
      ((9216 : ℚ) : ℂ) * t ^ 4 + ((4096 : ℚ) : ℂ) * t ^ 6 := by
    ext t; dsimp only [q]; push_cast; ring
  have hQ_eq : Q = PowerSeries.C 1728 * X ^ 0 + PowerSeries.C 6912 * X ^ 2 +
      PowerSeries.C 9216 * X ^ 4 + PowerSeries.C 4096 * X ^ 6 := by
    dsimp only [Q]; simp only [map_ofNat]; ring
  have hRP : quarticJSeries * P = Q := by
    rw [quarticJSeries_def]; dsimp only [P, Q]
    have hinv : PowerSeries.invOfUnit (1 - 4 * X ^ 2 : PowerSeries ℚ) 1 * (1 - 4 * X ^ 2) = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp)
    calc (((192 : PowerSeries ℚ) + 256 * X ^ 2) *
          ((3 + 4 * X ^ 2) * PowerSeries.invOfUnit (1 - 4 * X ^ 2) 1) ^ 2) * (1 - 4 * X ^ 2) ^ 2
        = (192 + 256 * X ^ 2) * (3 + 4 * X ^ 2) ^ 2 *
            (PowerSeries.invOfUnit (1 - 4 * X ^ 2) 1 * (1 - 4 * X ^ 2)) ^ 2 := by ring
      _ = (192 + 256 * X ^ 2) * (3 + 4 * X ^ 2) ^ 2 := by rw [hinv, one_pow, mul_one]
  exact taylor_series_eq_of_mul_poly hf_an (by dsimp only [p]; fun_prop) (by simp [p]) heq
    (fun k ↦ by rw [hp_eq, hP_eq]; exact iteratedDeriv_poly4 1 (-8) 16 0 0 2 4 0 k)
    (fun k ↦ by rw [hq_eq, hQ_eq]; exact iteratedDeriv_poly4 1728 6912 9216 4096 0 2 4 6 k) hRP n

/-! #### Unique Elliptic Expansion Coefficients of `j(s⁻¹(w))` (`main.tex` lines 115–120) -/

private lemma coeff_mul_le3 {a b : PowerSeries ℚ} :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 ∧
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 ∧
    (a * b).coeff 2 = a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1 + a.coeff 2 * b.coeff 0 ∧
    (a * b).coeff 3 = a.coeff 0 * b.coeff 3 + a.coeff 1 * b.coeff 2 +
      a.coeff 2 * b.coeff 1 + a.coeff 3 * b.coeff 0 := by
  refine ⟨by simp [PowerSeries.coeff_mul], ?_, ?_, ?_⟩ <;>
    (rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ a.coeff i * b.coeff j)]; simp [Finset.sum_range_succ])

private lemma coeff_quot_le3 {gc hc : ℕ → ℚ} (g1 g2 g3 h1 h2 h3 : ℚ)
    (hg0 : gc 0 = 1) (hg1 : gc 1 = g1) (hg2 : gc 2 = g2) (hg3 : gc 3 = g3)
    (hh0 : hc 0 = 1) (hh1 : hc 1 = h1) (hh2 : hc 2 = h2) (hh3 : hc 3 = h3) :
    let r := PowerSeries.mk hc * PowerSeries.invOfUnit (PowerSeries.mk gc) 1
    r.coeff 0 = 1 ∧
    r.coeff 1 = h1 - g1 ∧
    r.coeff 2 = h2 - g2 - g1 * h1 + g1 ^ 2 ∧
    r.coeff 3 = h3 - g3 + 2 * g1 * g2 - g1 ^ 3 + h1 * (g1 ^ 2 - g2) - h2 * g1 := by
  intro r
  let g : PowerSeries ℚ := PowerSeries.mk gc
  let ig : PowerSeries ℚ := PowerSeries.invOfUnit g 1
  have hmul : ig * g = 1 := PowerSeries.invOfUnit_mul g 1
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [g, hg0])
  obtain ⟨u0, u1, u2, u3⟩ := coeff_mul_le3 (a := ig) (b := g)
  have hc0 : (ig * g).coeff 0 = 1 := by rw [hmul]; simp
  have hc1 : (ig * g).coeff 1 = 0 := by rw [hmul]; simp
  have hc2 : (ig * g).coeff 2 = 0 := by rw [hmul]; simp
  have hc3 : (ig * g).coeff 3 = 0 := by rw [hmul]; simp
  simp only [g, PowerSeries.coeff_mk, hg0, hg1, hg2, hg3] at u0 u1 u2 u3
  have hi0 : ig.coeff 0 = 1 := by rw [hc0, mul_one] at u0; exact u0.symm
  have hi1 : ig.coeff 1 = -g1 := by rw [hc1, hi0] at u1; linarith
  have hi2 : ig.coeff 2 = g1 ^ 2 - g2 := by rw [hc2, hi0, hi1] at u2; linarith
  have hi3 : ig.coeff 3 = -g3 + 2 * g1 * g2 - g1 ^ 3 := by rw [hc3, hi0, hi1, hi2] at u3; linarith
  obtain ⟨m0, m1, m2, m3⟩ := coeff_mul_le3 (a := PowerSeries.mk hc) (b := ig)
  simp only [PowerSeries.coeff_mk, hh0, hh1, hh2, hh3, hi0, hi1, hi2, hi3] at m0 m1 m2 m3
  exact ⟨by rw [m0]; ring, by rw [m1]; ring, by rw [m2]; ring, by rw [m3]; ring⟩

private lemma wSeries_expand_form {m : ℕ} (hm : 0 < m) {gc hc : ℕ → ℚ} (hgc0 : gc 0 = 1)
    {gS hS : PowerSeries ℚ}
    (hgS : gS = PowerSeries.mk fun k ↦ if m ∣ k then gc (k / m) else 0)
    (hhS : hS = PowerSeries.mk fun k ↦ if k % m = 1 then hc (k / m) else 0) (hm2 : 2 ≤ m) :
    hS * PowerSeries.invOfUnit gS 1 =
      X * PowerSeries.expand m hm.ne'
        (PowerSeries.mk hc * PowerSeries.invOfUnit (PowerSeries.mk gc) 1) := by
  let gB : PowerSeries ℚ := PowerSeries.mk gc
  let hB : PowerSeries ℚ := PowerSeries.mk hc
  have hg_exp : gS = PowerSeries.expand m hm.ne' gB := by
    ext k; rw [hgS, PowerSeries.coeff_mk, PowerSeries.coeff_expand]; simp [gB]
  have hh_exp : hS = X * PowerSeries.expand m hm.ne' hB := by
    ext k; rw [hhS, PowerSeries.coeff_mk]
    cases k with
    | zero => simp [Nat.zero_mod]
    | succ j =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
      have hiff : (j + 1) % m = 1 ↔ m ∣ j := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have hlt : j % m < m := Nat.mod_lt j hm
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
        constructor
        · intro h; by_cases hlt1 : j % m + 1 < m
          · rw [Nat.mod_eq_of_lt hlt1] at h; omega
          · rw [show j % m + 1 = m by omega, Nat.mod_self] at h; omega
        · intro h; rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
      by_cases hmd : m ∣ j
      · rw [ite_eq_left (hiff.mpr hmd), ite_eq_left hmd]
        simp only [hB, PowerSeries.coeff_mk]; congr 1
        rcases hmd with ⟨q, rfl⟩
        rw [Nat.mul_div_cancel_left _ hm, Nat.add_div hm, Nat.mul_div_cancel_left _ hm,
          Nat.div_eq_of_lt (by omega : 1 < m)]
        simp [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.not_le_of_lt (by omega : 1 < m)]
      · rw [ite_eq_right (mt hiff.mp hmd), ite_eq_right hmd]
  have hcc : PowerSeries.constantCoeff gS = (1 : ℚˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgS]; simp [hgc0]
  have hinv_exp : PowerSeries.invOfUnit gS 1 =
      PowerSeries.expand m hm.ne' (PowerSeries.invOfUnit gB 1) := by
    refine invOfUnit_eq_of_mul_eq_one hcc ?_
    rw [hg_exp, ← map_mul, PowerSeries.mul_invOfUnit gB 1 (by simp [gB, hgc0]), map_one]
  rw [hh_exp, hinv_exp, mul_assoc, ← map_mul]

private lemma solve_subst_deg4 {m : ℕ} (hm : 0 < m) {J r S : PowerSeries ℚ}
    (hr0 : r.coeff 0 = 1) (hS0 : ∀ k, ¬ m ∣ k → S.coeff k = 0)
    (hJ : J.subst (X * PowerSeries.expand m hm.ne' r) = S) {b1 b2 b3 : ℚ}
    (hb : (r ^ m).coeff 0 = 1 ∧ (r ^ m).coeff 1 = b1 ∧
      (r ^ m).coeff 2 = b2 ∧ (r ^ m).coeff 3 = b3) :
    J.coeff 0 = S.coeff 0 ∧
    J.coeff m = S.coeff m ∧
    J.coeff m * b1 + J.coeff (2 * m) = S.coeff (2 * m) ∧
    J.coeff m * b2 + J.coeff (2 * m) * (2 * b1) + J.coeff (3 * m) = S.coeff (3 * m) ∧
    J.coeff m * b3 + J.coeff (2 * m) * (2 * b2 + b1 ^ 2) + J.coeff (3 * m) * (3 * b1) +
      J.coeff (4 * m) = S.coeff (4 * m) := by
  let w : PowerSeries ℚ := X * PowerSeries.expand m hm.ne' r
  have hw0 : w.coeff 0 = 0 := by simp [w]
  have hw1 : w.coeff 1 = 1 := by
    simp [w, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand, hr0]
  have hlt0 : ∀ {d e : ℕ}, e < d → (w ^ d).coeff e = 0 := by
    intro d; induction d with
    | zero => intro e he; omega
    | succ d ih =>
      intro e he
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (w ^ d).coeff i * w.coeff j)]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases eq_or_ne (e - i) 0 with h0 | h0
      · rw [h0, hw0, mul_zero]
      · rw [ih (by omega), zero_mul]
  have hsub_sum : ∀ e : ℕ, PowerSeries.coeff e (J.subst w) =
      ∑ d ∈ Finset.range (e + 1), J.coeff d * (w ^ d).coeff e := fun e ↦ by
    have hsub : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero'
      (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply])
    rw [PowerSeries.coeff_subst' hsub J e,
      finsum_eq_sum_of_support_subset (s := Finset.range (e + 1))]
    · refine Finset.sum_congr rfl fun d _ ↦ by simp
    · intro d hd; simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
      refine Finset.mem_range.mpr ?_; by_contra! hge
      exact hd (by rw [hlt0 (Nat.lt_of_succ_le hge), mul_zero])
  have hdiag : ∀ d : ℕ, (w ^ d).coeff d = 1 := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (w ^ d).coeff i * w.coeff j), Finset.sum_range_succ, Finset.sum_range_succ]
      have hlow : ∑ i ∈ Finset.range d, (w ^ d).coeff i * w.coeff (d + 1 - i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hlt0 (Finset.mem_range.mp hi), zero_mul]
      rw [hlow, zero_add, Nat.sub_self, hw0, mul_zero, add_zero, Nat.add_sub_cancel_left, ih, hw1,
        mul_one]
  have hJ0 : ∀ k, ¬ m ∣ k → J.coeff k = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have heq : PowerSeries.coeff k (J.subst w) = 0 := by rw [hJ]; exact hS0 k hk
      rw [hsub_sum, Finset.sum_range_succ, hdiag k, mul_one] at heq
      have hlow : ∑ d ∈ Finset.range k, J.coeff d * (w ^ d).coeff k = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by
          by_cases hmd : m ∣ d
          · have hwd : w ^ d = X ^ d * PowerSeries.expand m hm.ne' (r ^ d) := by
              dsimp only [w]; rw [mul_pow, map_pow]
            rw [hwd, PowerSeries.coeff_X_pow_mul']
            split_ifs with hdk
            · rw [PowerSeries.coeff_expand_of_not_dvd m hm.ne', mul_zero]
              rintro ⟨b, hb'⟩; rcases hmd with ⟨a, rfl⟩; exact hk ⟨a + b, by rw [mul_add]; omega⟩
            · rw [mul_zero]
          · rw [ih d (Finset.mem_range.mp hd) hmd, zero_mul]
      rw [hlow, zero_add] at heq; exact heq
  have hrel (k : ℕ) :
      ∑ j ∈ Finset.range (k + 1), J.coeff (m * j) * (X ^ j * r ^ (m * j)).coeff k =
        S.coeff (m * k) := by
    have h1 : PowerSeries.coeff (m * k) (J.subst w) = S.coeff (m * k) := by rw [hJ]
    rw [hsub_sum] at h1
    have himg : (Finset.range (k + 1)).image (fun j ↦ m * j) ⊆ Finset.range (m * k + 1) := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (by nlinarith [Finset.mem_range.mp hj])
    rw [← Finset.sum_subset himg, Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hm.ne' hab)]
      at h1
    · rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ by
        have hwd : w ^ (m * j) = PowerSeries.expand m hm.ne' (X ^ j * r ^ (m * j)) := by
          dsimp only [w]; rw [mul_pow, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, map_pow]
        rw [hwd, PowerSeries.coeff_expand_mul]
    · intro d hd hnot; by_cases hmd : m ∣ d
      · rcases hmd with ⟨j, rfl⟩; exfalso; apply hnot
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by nlinarith [Finset.mem_range.mp hd]),
          rfl⟩
      · rw [hJ0 d hmd, zero_mul]
  obtain ⟨c0, c1, c2, _⟩ := coeff_mul_le3 (a := r ^ m) (b := r ^ m)
  rw [← pow_add, show m + m = 2 * m by ring] at c0 c1 c2
  simp only [hb.1, hb.2.1, hb.2.2.1] at c0 c1 c2
  obtain ⟨d0, d1, _, _⟩ := coeff_mul_le3 (a := r ^ (2 * m)) (b := r ^ m)
  rw [← pow_add, show 2 * m + m = 3 * m by ring] at d0 d1
  simp only [c0, c1, hb.1, hb.2.1] at d0 d1
  obtain ⟨e0, _, _, _⟩ := coeff_mul_le3 (a := r ^ (2 * m)) (b := r ^ (2 * m))
  rw [← pow_add, show 2 * m + 2 * m = 4 * m by ring, c0] at e0
  have hr0' := hrel 0; have hr1' := hrel 1; have hr2' := hrel 2
  have hr3' := hrel 3; have hr4' := hrel 4
  have h1c (k : ℕ) (hk : k ≠ 0) : (1 : PowerSeries ℚ).coeff k = 0 := by simp [hk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
    pow_zero, PowerSeries.coeff_X_pow_mul', Nat.le_refl, tsub_self, ite_true, ite_self,
    show m * 2 = 2 * m by ring, show m * 3 = 3 * m by ring, show m * 4 = 4 * m by ring,
    h1c 1 (by omega), h1c 2 (by omega), h1c 3 (by omega), h1c 4 (by omega),
    show (1 : ℕ) ≤ 2 by omega, show (1 : ℕ) ≤ 3 by omega, show (2 : ℕ) ≤ 3 by omega,
    show (1 : ℕ) ≤ 4 by omega, show (2 : ℕ) ≤ 4 by omega, show (3 : ℕ) ≤ 4 by omega,
    show (2 : ℕ) - 1 = 1 by rfl, show (3 : ℕ) - 1 = 2 by rfl, show (4 : ℕ) - 1 = 3 by rfl,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, c0, c1, c2, d0, d1, e0] at hr0' hr1' hr2' hr3' hr4'
  exact ⟨by simpa using hr0', by linarith, by linarith, by linarith, by linarith⟩

/-- **Unique rational elliptic-expansion coefficients around the hexagonal point**
(`main.tex` lines 116–117): any `J ∈ ℚ⟦w⟧` satisfying `J(wHexSeries) = hesseJSeries` has exact
coefficients `0, 13824, -39744, 1920024/35, -1736613/35` at degrees `0, 3, 6, 9, 12`, confirming
non-integer rational denominators (`main.tex` line 172). -/
theorem hexElliptic_coeffs_unique {J : PowerSeries ℚ} (hJ : J.subst wHexSeries = hesseJSeries) :
    J.coeff 0 = 0 ∧
    J.coeff 3 = 13824 ∧
    J.coeff 6 = -39744 ∧
    J.coeff 9 = 1920024 / 35 ∧
    J.coeff 12 = -1736613 / 35 := by
  let r : PowerSeries ℚ :=
    PowerSeries.mk hHexCoeff * PowerSeries.invOfUnit (PowerSeries.mk gHexCoeff) 1
  have hw_eq : wHexSeries = X * PowerSeries.expand 3 (by norm_num) r :=
    wSeries_expand_form (by norm_num) gHexCoeff_zero gHexSeries_def hHexSeries_def (by norm_num)
  obtain ⟨hr0, hr1, hr2, hr3⟩ := coeff_quot_le3 (-1 / 6) (4 / 45) (-49 / 810) (-1 / 3) (25 / 126)
    (-80 / 567) gHexCoeff_zero
    (by rw [gHexCoeff_def, multiFactorial_three_sub_two 1]; simp; norm_num)
    (by rw [gHexCoeff_def, multiFactorial_three_sub_two 2]; simp [Finset.prod_range_succ]; norm_num)
    (by rw [gHexCoeff_def, multiFactorial_three_sub_two 3]; simp [Finset.prod_range_succ]; norm_num)
    hHexCoeff_zero
    (by rw [hHexCoeff_def, multiFactorial_three_sub_one 1]; simp; norm_num)
    (by rw [hHexCoeff_def, multiFactorial_three_sub_one 2]; simp [Finset.prod_range_succ]; norm_num)
    (by rw [hHexCoeff_def, multiFactorial_three_sub_one 3]; simp [Finset.prod_range_succ]; norm_num)
  obtain ⟨h20, h21, h22, h23⟩ := coeff_mul_le3 (a := r) (b := r); rw [← pow_two] at h20 h21 h22 h23
  obtain ⟨h30, h31, h32, h33⟩ := coeff_mul_le3 (a := r ^ 2) (b := r)
  rw [← pow_succ] at h30 h31 h32 h33
  have hS0 : ∀ k, ¬ 3 ∣ k → hesseJSeries.coeff k = 0 := fun k hk ↦ by
    rw [hesseJSeries_eq_expand, PowerSeries.coeff_expand_of_not_dvd 3 (by norm_num) _ hk]
  obtain ⟨e0, e3, e6, e9, e12⟩ := solve_subst_deg4 (m := 3) (by norm_num) hr0 hS0 (hw_eq ▸ hJ)
    ⟨by rw [h30, h20, hr0]; norm_num, by rw [h31, h20, h21, hr0, hr1],
      by rw [h32, h20, h21, h22, hr0, hr1, hr2],
      by rw [h33, h20, h21, h22, h23, hr0, hr1, hr2, hr3]⟩
  obtain ⟨hc0, hc3, hc6, hc9, hc12, _⟩ := hesseJSeries_coeffs
  rw [hc0] at e0; rw [hc3] at e3; rw [hc6] at e6; rw [hc9] at e9; rw [hc12] at e12
  exact ⟨e0, e3, by linarith, by linarith, by linarith⟩

/-- **Unique rational elliptic-expansion coefficients around the square point**
(`main.tex` lines 119–120): any `J ∈ ℚ⟦w⟧` satisfying `J(wSqSeries) = quarticJSeries` has exact
coefficients `1728, 20736, 105984, 1594112/5, 3398656/5` at degrees `0, 2, 4, 6, 8`, confirming
non-integer rational denominators (`main.tex` line 172). -/
theorem sqElliptic_coeffs_unique {J : PowerSeries ℚ} (hJ : J.subst wSqSeries = quarticJSeries) :
    J.coeff 0 = 1728 ∧
    J.coeff 2 = 20736 ∧
    J.coeff 4 = 105984 ∧
    J.coeff 6 = 1594112 / 5 ∧
    J.coeff 8 = 3398656 / 5 := by
  let r : PowerSeries ℚ :=
    PowerSeries.mk hSqCoeff * PowerSeries.invOfUnit (PowerSeries.mk gSqCoeff) 1
  have hw_eq : wSqSeries = X * PowerSeries.expand 2 (by norm_num) r :=
    wSeries_expand_form (by norm_num) gSqCoeff_zero gSqSeries_def hSqSeries_def (by norm_num)
  obtain ⟨hr0, hr1, hr2, hr3⟩ := coeff_quot_le3 (1 / 2) (25 / 24) (45 / 16) (3 / 2) (147 / 40)
    (847 / 80) gSqCoeff_zero
    (by rw [gSqCoeff_def, multiFactorial_four_sub_three 1]; simp)
    (by rw [gSqCoeff_def, multiFactorial_four_sub_three 2]; simp [Finset.prod_range_succ]; norm_num)
    (by rw [gSqCoeff_def, multiFactorial_four_sub_three 3]; simp [Finset.prod_range_succ]; norm_num)
    hSqCoeff_zero
    (by rw [hSqCoeff_def, multiFactorial_four_sub_one 1]; simp; norm_num)
    (by rw [hSqCoeff_def, multiFactorial_four_sub_one 2]; simp [Finset.prod_range_succ]; norm_num)
    (by rw [hSqCoeff_def, multiFactorial_four_sub_one 3]; simp [Finset.prod_range_succ]; norm_num)
  obtain ⟨h20, h21, h22, h23⟩ := coeff_mul_le3 (a := r) (b := r); rw [← pow_two] at h20 h21 h22 h23
  have hS0 : ∀ k, ¬ 2 ∣ k → quarticJSeries.coeff k = 0 := fun k hk ↦ by
    rw [quarticJSeries_eq_expand, PowerSeries.coeff_expand_of_not_dvd 2 (by norm_num) _ hk]
  obtain ⟨e0, e2, e4, e6, e8⟩ := solve_subst_deg4 (m := 2) (by norm_num) hr0 hS0 (hw_eq ▸ hJ)
    ⟨by rw [h20, hr0]; norm_num, by rw [h21, hr0, hr1],
      by rw [h22, hr0, hr1, hr2], by rw [h23, hr0, hr1, hr2, hr3]⟩
  obtain ⟨hc0, hc2, hc4, hc6, hc8⟩ := quarticJSeries_coeffs
  rw [hc0] at e0; rw [hc2] at e2; rw [hc4] at e4; rw [hc6] at e6; rw [hc8] at e8
  exact ⟨e0, e2, by linarith, by linarith, by linarith⟩

end FormalPowerSeries

/-! ### 5. Section 2 Elliptic Curve Divisor-Sum and `E₂` Generating Series -/

section Section2GeneratingSeries

/-- For every `d : ℕ`, the divisor sum `∑ k ∈ d.divisors, k` equals `σ₁(d)` (`main.tex` line 231).
-/
theorem divisor_sum_eq_sigma_one (d : ℕ) :
    ∑ k ∈ d.divisors, k = ArithmeticFunction.sigma 1 d := by
  simp [ArithmeticFunction.sigma_apply]

/-- **Section 2 `E₂` generating series** (`main.tex` lines 233–235): for every `τ ∈ ℍ`,
`-(1 / 24) E₂(τ) = -1/24 + ∑' d : ℕ+, σ₁(d) q^d`, where `q = exp(2π i τ)`. -/
theorem neg_inv_24_mul_E2_eq_tsum (τ : ℍ) :
    -(1 / 24 : ℂ) * EisensteinSeries.E2 τ =
      -(1 / 24 : ℂ) + ∑' d : ℕ+, (ArithmeticFunction.sigma 1 d : ℂ) *
        (Function.Periodic.qParam 1 τ) ^ (d : ℕ) := by
  rw [EisensteinSeries.E2_eq_tsum_cexp]
  have hq : ∀ d : ℕ+, Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (d : ℕ) =
      (Function.Periodic.qParam 1 τ) ^ (d : ℕ) := fun d ↦ by simp [Function.Periodic.qParam]
  simp_rw [hq]; ring

end Section2GeneratingSeries

end Papers.arxiv_2107_12405

end
