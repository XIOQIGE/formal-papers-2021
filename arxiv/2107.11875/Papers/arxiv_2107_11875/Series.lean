module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generalized Mittag–Leffler-Type Series and Analytic Estimates for Scale SDEs

This file formalizes the generalized Mittag–Leffler-type series `E^{(p)}(t, ε, θ)` and auxiliary
analytic estimates used in the Ovsyannikov-type Picard iteration for stochastic differential
equations in a scale of Hilbert spaces.

## Main declarations

- `Papers.«arxiv-2107.11875».ovsyannikovTerm` and `Papers.«arxiv-2107.11875».ovsyannikovSeries`:
  the general term and infinite series `E^{(p)}(t, ε, θ)`.
- `Papers.«arxiv-2107.11875».ovsyannikovSeries_one_zero`: the exponential specialization
  `E^{(1)}(c, ε, 0) = exp c`.
- `Papers.«arxiv-2107.11875».summable_ovsyannikovTerm` and
  `Papers.«arxiv-2107.11875».ovsyannikovSeries_lt_top`: convergence of `E^{(p)}(t, ε, θ)` for
  `0 ≤ θ < 1 / p`.
- `Papers.«arxiv-2107.11875».tendsto_ovsyannikovTerm_zero`: vanishing of the general term.
- `Papers.«arxiv-2107.11875».tendsto_ovsyannikovTail_zero` and
  `Papers.«arxiv-2107.11875».exists_forall_sum_Icc_ovsyannikovTerm_lt`: vanishing of series tails
  and finite Cauchy blocks when `θ = 1 / q` with `p < q`.
- `Papers.«arxiv-2107.11875».picardLipConstExact`, `Papers.«arxiv-2107.11875».picardLipConst`,
  `Papers.«arxiv-2107.11875».picardGrowthFactor`, `Papers.«arxiv-2107.11875».picardGrowthBound`,
  `Papers.«arxiv-2107.11875».picardLipConstExact_le_picardLipConst`, and
  `Papers.«arxiv-2107.11875».picardLipConst_mul_rpow_inv_le_picardGrowthBound`: comparison and
  growth estimates for the Picard Lipschitz constant `L̂(T)`.
- `Papers.«arxiv-2107.11875».one_add_mul_exp_neg_le`,
  `Papers.«arxiv-2107.11875».one_add_mul_exp_neg_le_div`,
  `Papers.«arxiv-2107.11875».one_add_rpow_mul_exp_neg_le_div`,
  `Papers.«arxiv-2107.11875».iteratedIntegral_bound`, and
  `Papers.«arxiv-2107.11875».iteratedIntegral_bound_mul_self`: elementary supremum and
  iterated-integral bounds used across the existence, uniqueness, and example sections.

## Source correspondence

Corresponds to the following equations, lemmas, corollaries, and remarks in `arXiv:2107.11875`:
- Equation `\label{E-func}`: `ovsyannikovTerm`, `ovsyannikovSeries`, `ovsyannikovSeries_one_zero`.
- Lemma `\label{SeriesLemma}`: `summable_ovsyannikovTerm`, `summable_ovsyannikovTerm_of_nonneg`,
  `ovsyannikovSeries_lt_top`.
- Corollary `\label{SequenceLemma}`: `tendsto_ovsyannikovTerm_zero`,
  `tendsto_ovsyannikovTerm_zero_of_nonneg`.
- Corollary `\label{conv}`: `tendsto_ovsyannikovTail_zero`,
  `exists_forall_sum_Icc_ovsyannikovTerm_lt`.
- Remark `\label{Lbound}` (with `\label{2ndIntMapLCondition}`): `picardLipConstExact`,
  `picardLipConst`, `picardGrowthFactor`, `picardGrowthBound`,
  `picardLipConstExact_le_picardLipConst`, `picardLipConst_mul_rpow_inv_le_picardGrowthBound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_11875

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-! ### Generalized Mittag–Leffler-type series -/

/-- The `n`-th term of the generalized Mittag–Leffler-type series `E^{(p)}(t, ε, θ)`:
`(t ^ n / ε ^ (θ * n)) * (n ^ (θ * n) / (n!) ^ (1 / p))`. -/
@[expose] noncomputable def ovsyannikovTerm (p t ε θ : ℝ) (n : ℕ) : ℝ :=
  t ^ n / ε ^ (θ * n) * ((n : ℝ) ^ (θ * n) / ((n.factorial : ℝ)) ^ (1 / p))

/-- The generalized Mittag–Leffler-type series `E^{(p)}(t, ε, θ) = ∑' n, ovsyannikovTerm p t ε θ n`.
At `n = 0`, `ovsyannikovTerm p t ε θ 0 = 1`, matching `1 + ∑_{n ≥ 1} ...`. -/
@[expose] noncomputable def ovsyannikovSeries (p t ε θ : ℝ) : ℝ :=
  ∑' n : ℕ, ovsyannikovTerm p t ε θ n

/-- Unfolding lemma for `ovsyannikovTerm`. -/
theorem ovsyannikovTerm_def (p t ε θ : ℝ) (n : ℕ) :
    ovsyannikovTerm p t ε θ n =
      t ^ n / ε ^ (θ * n) * ((n : ℝ) ^ (θ * n) / ((n.factorial : ℝ)) ^ (1 / p)) :=
  rfl

/-- Unfolding lemma for `ovsyannikovSeries`. -/
theorem ovsyannikovSeries_def (p t ε θ : ℝ) :
    ovsyannikovSeries p t ε θ = ∑' n : ℕ, ovsyannikovTerm p t ε θ n :=
  rfl

@[simp, grind =]
theorem ovsyannikovTerm_zero (p t ε θ : ℝ) : ovsyannikovTerm p t ε θ 0 = 1 := by
  simp [ovsyannikovTerm]

theorem ovsyannikovTerm_nonneg {p t ε θ : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (n : ℕ) :
    0 ≤ ovsyannikovTerm p t ε θ n := by
  rw [ovsyannikovTerm_def]
  have h1 : 0 ≤ t ^ n := pow_nonneg ht n
  have h2 : 0 ≤ ε ^ (θ * n) := Real.rpow_nonneg hε.le _
  have h3 : 0 ≤ (n : ℝ) ^ (θ * n) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h4 : 0 ≤ ((n.factorial : ℝ)) ^ (1 / p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  positivity

theorem ovsyannikovTerm_pos {p t ε θ : ℝ} (ht : 0 < t) (hε : 0 < ε) (n : ℕ) :
    0 < ovsyannikovTerm p t ε θ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ovsyannikovTerm_def]
    have h1 : 0 < t ^ (m + 1) := pow_pos ht (m + 1)
    have h2 : 0 < ε ^ (θ * ((m + 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hε _
    have h3 : 0 < ((m + 1 : ℕ) : ℝ) ^ (θ * ((m + 1 : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) _
    have h4 : 0 < (((m + 1).factorial : ℝ)) ^ (1 / p) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _
    positivity

theorem ovsyannikovSeries_eq_one_add_tsum {p t ε θ : ℝ}
    (hs : Summable (ovsyannikovTerm p t ε θ)) :
    ovsyannikovSeries p t ε θ = 1 + ∑' n : ℕ, ovsyannikovTerm p t ε θ (n + 1) := by
  rw [ovsyannikovSeries_def, hs.tsum_eq_zero_add, ovsyannikovTerm_zero]

/-- For `p = 1` and `θ = 0`, the series `E^{(1)}(c, ε, 0)` reduces to `Real.exp c`. -/
theorem ovsyannikovSeries_one_zero (c ε : ℝ) :
    ovsyannikovSeries 1 c ε 0 = Real.exp c := by
  rw [ovsyannikovSeries_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun n ↦ ?_
  simp [ovsyannikovTerm, div_eq_mul_inv]

/-! ### Convergence of the series and vanishing of its terms and tails -/

private lemma one_add_inv_rpow_mul_le_exp {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ} (hn : 1 ≤ n) :
    (1 + (1 : ℝ) / n) ^ (θ * n) ≤ Real.exp θ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbase : 0 ≤ 1 + (1 : ℝ) / n := by positivity
  have h1 : 1 + (1 : ℝ) / n ≤ Real.exp (1 / n) := by
    simpa [add_comm] using Real.add_one_le_exp ((1 : ℝ) / n)
  calc
    (1 + (1 : ℝ) / n) ^ (θ * n)
        ≤ (Real.exp (1 / n)) ^ (θ * n) :=
          Real.rpow_le_rpow hbase h1 (mul_nonneg hθ hn_pos.le)
    _ = Real.exp (1 / n * (θ * n)) := (Real.exp_mul (1 / n) (θ * n)).symm
    _ = Real.exp θ := by
          congr 1
          field_simp [hn_pos.ne']

private lemma ovsyannikovTerm_succ_div {p t ε θ : ℝ} (ht : 0 < t) (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) :
    ovsyannikovTerm p t ε θ (n + 1) / ovsyannikovTerm p t ε θ n =
      (t / ε ^ θ) * (1 + (1 : ℝ) / n) ^ (θ * n) * ((n + 1 : ℝ)) ^ (θ - 1 / p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hε_pos : 0 < ε ^ (θ * (n : ℝ)) := Real.rpow_pos_of_pos hε _
  have hεθ_pos : 0 < ε ^ θ := Real.rpow_pos_of_pos hε _
  have hε_succ : ε ^ (θ * ((n + 1 : ℕ) : ℝ)) = ε ^ (θ * (n : ℝ)) * ε ^ θ := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add hε]
  have hfac_succ : (((n + 1).factorial : ℝ)) ^ (1 / p) =
      ((n + 1 : ℝ)) ^ (1 / p) * ((n.factorial : ℝ)) ^ (1 / p) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.mul_rpow hn1_pos.le hfac_pos.le]
  have hn_succ : ((n + 1 : ℕ) : ℝ) ^ (θ * ((n + 1 : ℕ) : ℝ)) =
      ((n + 1 : ℝ)) ^ (θ * (n : ℝ)) * ((n + 1 : ℝ)) ^ θ := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add hn1_pos]
  have hratio_n : ((n + 1 : ℝ)) ^ (θ * (n : ℝ)) / (n : ℝ) ^ (θ * (n : ℝ)) =
      (1 + (1 : ℝ) / n) ^ (θ * (n : ℝ)) := by
    rw [← Real.div_rpow hn1_pos.le hn_pos.le]
    congr 1
    field_simp [hn_pos.ne']
  have hsub_n1 : ((n + 1 : ℝ)) ^ θ / ((n + 1 : ℝ)) ^ (1 / p) =
      ((n + 1 : ℝ)) ^ (θ - 1 / p) :=
    (Real.rpow_sub hn1_pos θ (1 / p)).symm
  rw [ovsyannikovTerm_def, ovsyannikovTerm_def, hε_succ, hfac_succ, hn_succ, pow_succ]
  have h1 : (t ^ n * t / (ε ^ (θ * (n : ℝ)) * ε ^ θ) *
      (((n + 1 : ℝ)) ^ (θ * (n : ℝ)) * ((n + 1 : ℝ)) ^ θ /
        (((n + 1 : ℝ)) ^ (1 / p) * ((n.factorial : ℝ)) ^ (1 / p)))) /
      (t ^ n / ε ^ (θ * (n : ℝ)) *
        ((n : ℝ) ^ (θ * (n : ℝ)) / ((n.factorial : ℝ)) ^ (1 / p))) =
      (t / ε ^ θ) * (((n + 1 : ℝ)) ^ (θ * (n : ℝ)) / (n : ℝ) ^ (θ * (n : ℝ))) *
        (((n + 1 : ℝ)) ^ θ / ((n + 1 : ℝ)) ^ (1 / p)) := by
    have ht_ne : t ^ n ≠ 0 := (pow_pos ht n).ne'
    have hεn_ne : ε ^ (θ * (n : ℝ)) ≠ 0 := hε_pos.ne'
    have hεθ_ne : ε ^ θ ≠ 0 := hεθ_pos.ne'
    have hnn_ne : (n : ℝ) ^ (θ * (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hn1p_ne : ((n + 1 : ℝ)) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hn1_pos _).ne'
    have hfp_ne : ((n.factorial : ℝ)) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hfac_pos _).ne'
    field_simp [ht_ne, hεn_ne, hεθ_ne, hnn_ne, hn1p_ne, hfp_ne]
  rw [h1, hratio_n, hsub_n1]

/-- For `t > 0`, `p > 0`, `ε > 0`, and `0 ≤ θ < 1 / p`, the generalized Mittag–Leffler-type
series `E^{(p)}(t, ε, θ)` converges. -/
theorem summable_ovsyannikovTerm {p t ε θ : ℝ} (ht : 0 < t) (hp : 0 < p) (hε : 0 < ε)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / p) :
    Summable (ovsyannikovTerm p t ε θ) := by
  have hθp : θ * p < 1 := (lt_div_iff₀ hp).mp hθ
  have hsub_pos : 0 < 1 / p - θ := by
    rw [div_sub' (by positivity), div_pos_iff_of_pos_right hp]
    linarith
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ (ovsyannikovTerm_pos ht hε n).ne'
  · have hlim_pow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) ^ (θ - 1 / p)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (θ - 1 / p)) atTop (𝓝 0) := by
        have h := tendsto_rpow_neg_atTop hsub_pos
        rwa [neg_sub] at h
      have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact h1.comp h2
    have hlim_upper : Tendsto
        (fun n : ℕ ↦ (t / ε ^ θ * Real.exp θ) * ((n + 1 : ℝ)) ^ (θ - 1 / p)) atTop (𝓝 0) := by
      simpa using hlim_pow.const_mul (t / ε ^ θ * Real.exp θ)
    refine squeeze_zero' ?_ ?_ hlim_upper
    · exact Filter.Eventually.of_forall fun n ↦ by positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos_n : 0 < ovsyannikovTerm p t ε θ n := ovsyannikovTerm_pos ht hε n
      have hpos_succ : 0 < ovsyannikovTerm p t ε θ (n + 1) := ovsyannikovTerm_pos ht hε (n + 1)
      rw [Real.norm_of_nonneg hpos_succ.le, Real.norm_of_nonneg hpos_n.le,
        ovsyannikovTerm_succ_div ht hε hn]
      have hc_nonneg : 0 ≤ t / ε ^ θ := div_nonneg ht.le (Real.rpow_pos_of_pos hε _).le
      have hr_nonneg : 0 ≤ ((n + 1 : ℝ)) ^ (θ - 1 / p) :=
        Real.rpow_nonneg (by positivity) _
      calc
        t / ε ^ θ * (1 + 1 / (n : ℝ)) ^ (θ * (n : ℝ)) * ((n + 1 : ℝ)) ^ (θ - 1 / p)
            ≤ t / ε ^ θ * Real.exp θ * ((n + 1 : ℝ)) ^ (θ - 1 / p) := by
              gcongr
              exact one_add_inv_rpow_mul_le_exp hθ0 hn

/-- Summability of `ovsyannikovTerm p t ε θ` extended to `0 ≤ t`. -/
theorem summable_ovsyannikovTerm_of_nonneg {p t ε θ : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hε : 0 < ε)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / p) :
    Summable (ovsyannikovTerm p t ε θ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    rw [ovsyannikovTerm_def, zero_pow hn0, zero_div, zero_mul]
  · exact summable_ovsyannikovTerm ht_pos hp hε hθ0 hθ

/-- Finiteness of the extended nonnegative sum
`∑' n, ENNReal.ofReal (ovsyannikovTerm p t ε θ n)`. -/
theorem ovsyannikovSeries_lt_top {p t ε θ : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hε : 0 < ε)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / p) :
    (∑' n : ℕ, ENNReal.ofReal (ovsyannikovTerm p t ε θ n)) < ⊤ :=
  (summable_ovsyannikovTerm_of_nonneg ht hp hε hθ0 hθ).tsum_ofReal_lt_top

/-- For `0 ≤ t`, `0 < p`, `0 < ε`, and `0 ≤ θ < 1 / p`, `1 ≤ E^{(p)}(t, ε, θ)`. -/
theorem one_le_ovsyannikovSeries {p t ε θ : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hε : 0 < ε)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / p) :
    1 ≤ ovsyannikovSeries p t ε θ := by
  have hs := summable_ovsyannikovTerm_of_nonneg ht hp hε hθ0 hθ
  rw [ovsyannikovSeries_eq_one_add_tsum hs]
  have htail : 0 ≤ ∑' n : ℕ, ovsyannikovTerm p t ε θ (n + 1) :=
    tsum_nonneg fun n ↦ ovsyannikovTerm_nonneg ht hε (n + 1)
  linarith

/-- For `0 ≤ t`, `0 < p`, `0 < ε`, and `0 ≤ θ < 1 / p`, the series is strictly positive. -/
theorem ovsyannikovSeries_pos {p t ε θ : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hε : 0 < ε)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / p) :
    0 < ovsyannikovSeries p t ε θ :=
  lt_of_lt_of_le zero_lt_one (one_le_ovsyannikovSeries ht hp hε hθ0 hθ)

/-- Every finite block sum of `ovsyannikovTerm` is bounded above by `ovsyannikovSeries`. -/
theorem sum_Icc_ovsyannikovTerm_le_ovsyannikovSeries {p t ε θ : ℝ} (ht : 0 ≤ t) (hp : 0 < p)
    (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : θ < 1 / p) (n m : ℕ) :
    ∑ k ∈ Finset.Icc n m, ovsyannikovTerm p t ε θ k ≤ ovsyannikovSeries p t ε θ := by
  rw [ovsyannikovSeries_def]
  exact (summable_ovsyannikovTerm_of_nonneg ht hp hε hθ0 hθ).sum_le_tsum (Finset.Icc n m)
    fun k _ ↦ ovsyannikovTerm_nonneg ht hε k

/-- For `t > 0`, `p > 0`, `ε > 0`, and `0 ≤ θ < 1 / p`, the general term `ovsyannikovTerm`
converges to `0` as `n → ∞`. -/
theorem tendsto_ovsyannikovTerm_zero {p t ε θ : ℝ} (ht : 0 < t) (hp : 0 < p) (hε : 0 < ε)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / p) :
    Tendsto (ovsyannikovTerm p t ε θ) atTop (𝓝 0) :=
  (summable_ovsyannikovTerm ht hp hε hθ0 hθ).tendsto_atTop_zero

/-- Vanishing of `ovsyannikovTerm` as `n → ∞` extended to `0 ≤ t`. -/
theorem tendsto_ovsyannikovTerm_zero_of_nonneg {p t ε θ : ℝ} (ht : 0 ≤ t) (hp : 0 < p)
    (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : θ < 1 / p) :
    Tendsto (ovsyannikovTerm p t ε θ) atTop (𝓝 0) :=
  (summable_ovsyannikovTerm_of_nonneg ht hp hε hθ0 hθ).tendsto_atTop_zero

/-- For `0 ≤ t`, `0 < p < q`, and `0 < ε`, the tail `∑' k, ovsyannikovTerm p t ε (1 / q) (n + k)`
converges to `0` as `n → ∞`. -/
theorem tendsto_ovsyannikovTail_zero {p q t ε : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hε : 0 < ε)
    (hpq : p < q) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, ovsyannikovTerm p t ε (1 / q) (n + k)) atTop (𝓝 0) := by
  have hq : 0 < q := hp.trans hpq
  have hs : Summable (ovsyannikovTerm p t ε (1 / q)) :=
    summable_ovsyannikovTerm_of_nonneg ht hp hε (one_div_nonneg.mpr hq.le)
      (one_div_lt_one_div_of_lt hp hpq)
  have hrew : (fun n : ℕ ↦ ∑' k : ℕ, ovsyannikovTerm p t ε (1 / q) (n + k)) =
      fun n : ℕ ↦ (∑' k : ℕ, ovsyannikovTerm p t ε (1 / q) k) -
        ∑ j ∈ Finset.range n, ovsyannikovTerm p t ε (1 / q) j := by
    ext n
    have hsum := hs.sum_add_tsum_nat_add n
    simp only [add_comm _ n] at hsum
    linarith
  rw [hrew]
  have hc : Tendsto (fun _ : ℕ ↦ ∑' k : ℕ, ovsyannikovTerm p t ε (1 / q) k) atTop
      (𝓝 (∑' k : ℕ, ovsyannikovTerm p t ε (1 / q) k)) := tendsto_const_nhds
  simpa [sub_self] using hc.sub hs.hasSum.tendsto_sum_nat

/-- For `0 ≤ t`, `0 < p < q`, `0 < ε`, and `δ > 0`, all finite blocks `∑ k ∈ Icc n m, ...`
with `n` sufficiently large are uniformly bounded by `δ`. -/
theorem exists_forall_sum_Icc_ovsyannikovTerm_lt {p q t ε δ : ℝ} (ht : 0 ≤ t) (hp : 0 < p)
    (hε : 0 < ε) (hpq : p < q) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      ∑ k ∈ Finset.Icc n m, ovsyannikovTerm p t ε (1 / q) k < δ := by
  have hq : 0 < q := hp.trans hpq
  have hq0 : 0 ≤ 1 / q := one_div_nonneg.mpr hq.le
  have hθ : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp hpq
  have hs : Summable (ovsyannikovTerm p t ε (1 / q)) :=
    summable_ovsyannikovTerm_of_nonneg ht hp hε hq0 hθ
  have htail := tendsto_ovsyannikovTail_zero ht hp hε hpq
  have hev : ∀ᶠ n : ℕ in atTop, ∑' k : ℕ, ovsyannikovTerm p t ε (1 / q) (n + k) < δ :=
    htail.eventually (gt_mem_nhds hδ)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn m ↦ ?_⟩
  have hshift : Summable (fun k : ℕ ↦ ovsyannikovTerm p t ε (1 / q) (n + k)) := by
    simpa [add_comm] using (summable_nat_add_iff n).mpr hs
  have hblock : ∑ k ∈ Finset.Icc n m, ovsyannikovTerm p t ε (1 / q) k ≤
      ∑' k : ℕ, ovsyannikovTerm p t ε (1 / q) (n + k) := by
    by_cases hnm : n ≤ m
    · have hsum_eq : ∑ k ∈ Finset.Icc n m, ovsyannikovTerm p t ε (1 / q) k =
          ∑ j ∈ Finset.range (m - n + 1), ovsyannikovTerm p t ε (1 / q) (n + j) := by
        symm
        refine Finset.sum_bij (fun j _ ↦ n + j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · intro j₁ _ j₂ _ h
          omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨k - n, ?_, by omega⟩
          rw [Finset.mem_range]
          omega
        · intro j _
          rfl
      rw [hsum_eq]
      exact hshift.sum_le_tsum (Finset.range (m - n + 1)) fun j _ ↦
        ovsyannikovTerm_nonneg ht hε (n + j)
    · have hempty : Finset.Icc n m = ∅ := Finset.Icc_eq_empty hnm
      rw [hempty, Finset.sum_empty]
      exact tsum_nonneg fun k ↦ ovsyannikovTerm_nonneg ht hε (n + k)
  exact lt_of_le_of_lt hblock (hN n hn)

/-! ### Picard Lipschitz constant comparison and growth bound -/

/-- The exact Picard Lipschitz constant from the Burkholder–Davis–Gundy / Itô moment estimate:
`(T ^ (p - 1) + (p * (p - 1) / 2) ^ (p / 2) * T ^ (p / 2 - 1)) * 2 ^ (p - 1) * L ^ p`. -/
@[expose] noncomputable def picardLipConstExact (p L T : ℝ) : ℝ :=
  (T ^ (p - 1) + (p * (p - 1) / 2) ^ (p / 2) * T ^ (p / 2 - 1)) * 2 ^ (p - 1) * L ^ p

/-- The upper Picard Lipschitz constant `L̂(T)`:
`(T ^ (p - 1) + (p * (p - 1) / 2) ^ p * T ^ (p / 2 - 1)) * 2 ^ (p - 1) * L ^ p`. -/
@[expose] noncomputable def picardLipConst (p L T : ℝ) : ℝ :=
  (T ^ (p - 1) + (p * (p - 1) / 2) ^ p * T ^ (p / 2 - 1)) * 2 ^ (p - 1) * L ^ p

/-- The `p`-dependent prefactor `a_p = 2 ^ (p - 1) * ((p / 2) ^ (p / 2) * (p - 1) + 1)`. -/
@[expose] noncomputable def picardGrowthFactor (p : ℝ) : ℝ :=
  2 ^ (p - 1) * ((p / 2) ^ (p / 2) * (p - 1) + 1)

/-- The piecewise growth bound `a(T)` equal to `a_p * L * T` for `1 ≤ T` and
`a_p * L * T ^ (1 / 2)` for `T < 1`. -/
@[expose] noncomputable def picardGrowthBound (p L T : ℝ) : ℝ :=
  if 1 ≤ T then picardGrowthFactor p * L * T
  else picardGrowthFactor p * L * T ^ (1 / 2 : ℝ)

/-- Unfolding lemma for `picardLipConstExact`. -/
theorem picardLipConstExact_def (p L T : ℝ) :
    picardLipConstExact p L T =
      (T ^ (p - 1) + (p * (p - 1) / 2) ^ (p / 2) * T ^ (p / 2 - 1)) * 2 ^ (p - 1) * L ^ p :=
  rfl

/-- Unfolding lemma for `picardLipConst`. -/
theorem picardLipConst_def (p L T : ℝ) :
    picardLipConst p L T =
      (T ^ (p - 1) + (p * (p - 1) / 2) ^ p * T ^ (p / 2 - 1)) * 2 ^ (p - 1) * L ^ p :=
  rfl

/-- Unfolding lemma for `picardGrowthFactor`. -/
theorem picardGrowthFactor_def (p : ℝ) :
    picardGrowthFactor p = 2 ^ (p - 1) * ((p / 2) ^ (p / 2) * (p - 1) + 1) :=
  rfl

/-- Unfolding lemma for `picardGrowthBound`. -/
theorem picardGrowthBound_def (p L T : ℝ) :
    picardGrowthBound p L T =
      if 1 ≤ T then picardGrowthFactor p * L * T
      else picardGrowthFactor p * L * T ^ (1 / 2 : ℝ) :=
  rfl

@[simp, grind =]
theorem picardGrowthBound_of_one_le {p L T : ℝ} (hT : 1 ≤ T) :
    picardGrowthBound p L T = picardGrowthFactor p * L * T := by
  rw [picardGrowthBound_def]
  simp [hT]

@[simp, grind =]
theorem picardGrowthBound_of_lt_one {p L T : ℝ} (hT : T < 1) :
    picardGrowthBound p L T = picardGrowthFactor p * L * T ^ (1 / 2 : ℝ) := by
  rw [picardGrowthBound_def]
  simp [not_le.mpr hT]

/-- For `2 ≤ p`, `0 ≤ L`, and `0 ≤ T`, the exact Picard Lipschitz constant is bounded above by
`picardLipConst p L T`. -/
theorem picardLipConstExact_le_picardLipConst {p L T : ℝ} (hp : 2 ≤ p) (hL : 0 ≤ L)
    (hT : 0 ≤ T) :
    picardLipConstExact p L T ≤ picardLipConst p L T := by
  rw [picardLipConstExact_def, picardLipConst_def]
  have hbase : 1 ≤ p * (p - 1) / 2 := by nlinarith
  have hexp : p / 2 ≤ p := by linarith
  have hrpow : (p * (p - 1) / 2) ^ (p / 2) ≤ (p * (p - 1) / 2) ^ p :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hT_nonneg : 0 ≤ T ^ (p / 2 - 1) := Real.rpow_nonneg hT _
  have h2_nonneg : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg zero_le_two _
  have hL_nonneg : 0 ≤ L ^ p := Real.rpow_nonneg hL _
  gcongr

/-- For `2 ≤ p`, `0 ≤ L`, and `0 ≤ T`, `(L̂(T) * T) ^ (1 / p) ≤ a(T)`. -/
theorem picardLipConst_mul_rpow_inv_le_picardGrowthBound {p L T : ℝ} (hp : 2 ≤ p) (hL : 0 ≤ L)
    (hT : 0 ≤ T) :
    (picardLipConst p L T * T) ^ (1 / p) ≤ picardGrowthBound p L T := by
  have hp_pos : 0 < p := by linarith
  have hinv_nonneg : 0 ≤ 1 / p := by positivity
  have hinv_le_one : 1 / p ≤ 1 := by
    rw [div_le_one hp_pos]
    linarith
  have hcoef_prod_nonneg : 0 ≤ (p / 2) ^ (p / 2) * (p - 1) := by
    have h1 : 0 ≤ (p / 2) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ p - 1 := by linarith
    positivity
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [picardLipConst_def, mul_zero, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
    rw [picardGrowthBound_of_lt_one zero_lt_one, Real.zero_rpow (by norm_num), mul_zero]
  · have hT_p : T ^ (p - 1) * T = T ^ p := by
      conv_lhs => rhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT_pos]
      ring_nf
    have hT_half : T ^ (p / 2 - 1) * T = T ^ (p / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT_pos]
      ring_nf
    have hrewrite : picardLipConst p L T * T =
        (T ^ p + (p * (p - 1) / 2) ^ p * T ^ (p / 2)) * (2 ^ (p - 1) * L ^ p) := by
      rw [picardLipConst_def]
      calc
        (T ^ (p - 1) + (p * (p - 1) / 2) ^ p * T ^ (p / 2 - 1)) * 2 ^ (p - 1) * L ^ p * T
            = (T ^ (p - 1) * T + (p * (p - 1) / 2) ^ p * (T ^ (p / 2 - 1) * T)) *
                (2 ^ (p - 1) * L ^ p) := by ring
        _ = (T ^ p + (p * (p - 1) / 2) ^ p * T ^ (p / 2)) * (2 ^ (p - 1) * L ^ p) := by
              rw [hT_p, hT_half]
    have h2_pow : ((2 : ℝ) ^ (p - 1)) ^ (1 / p) ≤ (2 : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_mul zero_le_two]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hpm1 : 0 ≤ p - 1 := by linarith
      calc
        (p - 1) * (1 / p) ≤ (p - 1) * 1 := by gcongr
        _ = p - 1 := mul_one _
    have hL_pow : (L ^ p) ^ (1 / p) = L := by
      rw [← Real.rpow_mul hL, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hbase_nonneg : 0 ≤ p * (p - 1) / 2 := by nlinarith
    have hTp_nonneg : 0 ≤ T ^ p := Real.rpow_nonneg hT_pos.le _
    have hThalf_nonneg : 0 ≤ T ^ (p / 2) := Real.rpow_nonneg hT_pos.le _
    have hcoef_le : p * (p - 1) / 2 ≤ (p / 2) ^ (p / 2) * (p - 1) := by
      have hp2_ge_one : 1 ≤ p / 2 := by linarith
      have hpow_ge : (p / 2) ^ (1 : ℝ) ≤ (p / 2) ^ (p / 2) :=
        Real.rpow_le_rpow_of_exponent_le hp2_ge_one hp2_ge_one
      rw [Real.rpow_one] at hpow_ge
      have hpm1 : 0 ≤ p - 1 := by linarith
      calc
        p * (p - 1) / 2 = (p / 2) * (p - 1) := by ring
        _ ≤ (p / 2) ^ (p / 2) * (p - 1) := by gcongr
    have hstep1 : (picardLipConst p L T * T) ^ (1 / p) ≤
        ((T ^ p) ^ (1 / p) + ((p * (p - 1) / 2) ^ p * T ^ (p / 2)) ^ (1 / p)) *
          ((2 : ℝ) ^ (p - 1) * L) := by
      rw [hrewrite, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hL _), hL_pow]
      have hsum : (T ^ p + (p * (p - 1) / 2) ^ p * T ^ (p / 2)) ^ (1 / p) ≤
          (T ^ p) ^ (1 / p) + ((p * (p - 1) / 2) ^ p * T ^ (p / 2)) ^ (1 / p) :=
        Real.rpow_add_le_add_rpow hTp_nonneg (by positivity) hinv_nonneg hinv_le_one
      have h2L : ((2 : ℝ) ^ (p - 1)) ^ (1 / p) * L ≤ (2 : ℝ) ^ (p - 1) * L := by gcongr
      exact mul_le_mul hsum h2L (by positivity) (by positivity)
    have hterm1 : (T ^ p) ^ (1 / p) = T := by
      rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hterm2 : ((p * (p - 1) / 2) ^ p * T ^ (p / 2)) ^ (1 / p) =
        (p * (p - 1) / 2) * T ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hbase_nonneg _) hThalf_nonneg,
        ← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hT_pos.le]
      congr 2
      field_simp [hp_pos.ne']
    rw [hterm1, hterm2] at hstep1
    by_cases hT1 : 1 ≤ T
    · rw [picardGrowthBound_of_one_le hT1, picardGrowthFactor_def]
      have hThalf_le : T ^ (1 / 2 : ℝ) ≤ T := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hbracket : T + p * (p - 1) / 2 * T ^ (1 / 2 : ℝ) ≤
          ((p / 2) ^ (p / 2) * (p - 1) + 1) * T := by
        calc
          T + p * (p - 1) / 2 * T ^ (1 / 2 : ℝ)
              ≤ T + (p / 2) ^ (p / 2) * (p - 1) * T := by
                gcongr
          _ = ((p / 2) ^ (p / 2) * (p - 1) + 1) * T := by ring
      calc
        (picardLipConst p L T * T) ^ (1 / p)
            ≤ (T + p * (p - 1) / 2 * T ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ (p - 1) * L) := hstep1
        _ ≤ (((p / 2) ^ (p / 2) * (p - 1) + 1) * T) * ((2 : ℝ) ^ (p - 1) * L) := by
              gcongr
        _ = (2 : ℝ) ^ (p - 1) * ((p / 2) ^ (p / 2) * (p - 1) + 1) * L * T := by ring
    · have hT_lt : T < 1 := lt_of_not_ge hT1
      rw [picardGrowthBound_of_lt_one hT_lt, picardGrowthFactor_def]
      have hT_le_half : T ≤ T ^ (1 / 2 : ℝ) := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hT_pos hT_lt.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hbracket : T + p * (p - 1) / 2 * T ^ (1 / 2 : ℝ) ≤
          ((p / 2) ^ (p / 2) * (p - 1) + 1) * T ^ (1 / 2 : ℝ) := by
        have hThalf_pos : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT_pos.le _
        calc
          T + p * (p - 1) / 2 * T ^ (1 / 2 : ℝ)
              ≤ T ^ (1 / 2 : ℝ) + (p / 2) ^ (p / 2) * (p - 1) * T ^ (1 / 2 : ℝ) := by
                gcongr
          _ = ((p / 2) ^ (p / 2) * (p - 1) + 1) * T ^ (1 / 2 : ℝ) := by ring
      calc
        (picardLipConst p L T * T) ^ (1 / p)
            ≤ (T + p * (p - 1) / 2 * T ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ (p - 1) * L) := hstep1
        _ ≤ (((p / 2) ^ (p / 2) * (p - 1) + 1) * T ^ (1 / 2 : ℝ)) *
              ((2 : ℝ) ^ (p - 1) * L) := by
              gcongr
        _ = (2 : ℝ) ^ (p - 1) * ((p / 2) ^ (p / 2) * (p - 1) + 1) * L * T ^ (1 / 2 : ℝ) := by ring

/-! ### Elementary supremum and iterated-integral bounds -/

/-- For `0 < c` and `0 ≤ s`, `(1 + s) * exp (-c * s) ≤ max 1 (1 / c)`. -/
theorem one_add_mul_exp_neg_le {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    (1 + s) * Real.exp (-c * s) ≤ max 1 (1 / c) := by
  have hexp : 1 + c * s ≤ Real.exp (c * s) := by
    simpa [add_comm] using Real.add_one_le_exp (c * s)
  have hmul : 1 + s ≤ max 1 (1 / c) * (1 + c * s) := by
    have h1 : (1 : ℝ) ≤ max 1 (1 / c) := le_max_left _ _
    have h2 : 1 / c ≤ max 1 (1 / c) := le_max_right _ _
    have hcs : s ≤ max 1 (1 / c) * (c * s) := by
      calc
        s = (1 / c) * (c * s) := by field_simp [hc.ne']
        _ ≤ max 1 (1 / c) * (c * s) := by gcongr
    nlinarith
  have hle : 1 + s ≤ max 1 (1 / c) * Real.exp (c * s) :=
    hmul.trans (mul_le_mul_of_nonneg_left hexp (le_trans zero_le_one (le_max_left _ _)))
  have hneg : Real.exp (-c * s) = (Real.exp (c * s))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hneg]
  calc
    (1 + s) * (Real.exp (c * s))⁻¹
        ≤ (max 1 (1 / c) * Real.exp (c * s)) * (Real.exp (c * s))⁻¹ := by
          gcongr
    _ = max 1 (1 / c) := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- For `0 < c ≤ M` and `0 ≤ s`, `(1 + s) * exp (-c * s) ≤ max M 1 / c`. -/
theorem one_add_mul_exp_neg_le_div {c M s : ℝ} (hc : 0 < c) (hM : c ≤ M) (hs : 0 ≤ s) :
    (1 + s) * Real.exp (-c * s) ≤ max M 1 / c := by
  refine (one_add_mul_exp_neg_le hc hs).trans ?_
  rw [max_le_iff]
  constructor
  · rw [le_div_iff₀ hc, one_mul]
    exact hM.trans (le_max_left _ _)
  · gcongr
    exact le_max_right _ _

/-- For `0 < δ`, `0 < c ≤ M`, and `0 ≤ s`,
`(1 + s) ^ δ * exp (-c * s) ≤ (max (M / δ) 1 * δ) ^ δ / c ^ δ`. -/
theorem one_add_rpow_mul_exp_neg_le_div {δ c M s : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hM : c ≤ M)
    (hs : 0 ≤ s) :
    (1 + s) ^ δ * Real.exp (-c * s) ≤ (max (M / δ) 1 * δ) ^ δ / c ^ δ := by
  have hcδ_pos : 0 < c / δ := div_pos hc hδ
  have hcδ_le : c / δ ≤ M / δ := div_le_div_of_nonneg_right hM hδ.le
  have hbase : (1 + s) * Real.exp (-(c / δ) * s) ≤ max (M / δ) 1 / (c / δ) :=
    one_add_mul_exp_neg_le_div hcδ_pos hcδ_le hs
  have hnonneg : 0 ≤ (1 + s) * Real.exp (-(c / δ) * s) := by positivity
  have hrpow := Real.rpow_le_rpow hnonneg hbase hδ.le
  have hlhs : ((1 + s) * Real.exp (-(c / δ) * s)) ^ δ = (1 + s) ^ δ * Real.exp (-c * s) := by
    rw [Real.mul_rpow (by linarith) (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    field_simp [hδ.ne']
  have hrhs : (max (M / δ) 1 / (c / δ)) ^ δ = (max (M / δ) 1 * δ) ^ δ / c ^ δ := by
    have hfrac : max (M / δ) 1 / (c / δ) = (max (M / δ) 1 * δ) / c := by
      field_simp [hδ.ne', hc.ne']
    rw [hfrac, Real.div_rpow (by positivity) hc.le]
  rwa [hlhs, hrhs] at hrpow

private lemma integral_Icc_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ s in Set.Icc (0 : ℝ) t, s ^ n = t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  norm_cast

/-- Iterated integral bound for a sequence `g : ℕ → ℝ → ℝ` with uniform initial bound `g 0 t ≤ M`
on `[0, T]` and step bound `g (k + 1) t ≤ C * ∫ s in Icc 0 t, g k s`. -/
theorem iteratedIntegral_bound {g : ℕ → ℝ → ℝ} {T M C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ t ∈ Set.Icc 0 T, g 0 t ≤ M)
    (hstep : ∀ k, ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (g k) (Set.Icc 0 t) ∧ g (k + 1) t ≤ C * ∫ s in Set.Icc 0 t, g k s) :
    ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, g n t ≤ M * (C * t) ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using h0 t ht
  | succ n ih =>
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hst := hstep n t ht
    have hint_rhs : IntegrableOn (fun s ↦ M * (C * s) ^ n / (n.factorial : ℝ)) (Set.Icc 0 t) := by
      have hcont : Continuous (fun s : ℝ ↦ M * (C * s) ^ n / (n.factorial : ℝ)) := by
        fun_prop
      exact hcont.integrableOn_Icc
    have hmono : ∫ s in Set.Icc 0 t, g n s ≤
        ∫ s in Set.Icc 0 t, M * (C * s) ^ n / (n.factorial : ℝ) := by
      refine setIntegral_mono_on hst.1 hint_rhs measurableSet_Icc fun s hs ↦ ?_
      exact ih s ⟨hs.1, hs.2.trans ht.2⟩
    have hcalc : ∫ s in Set.Icc 0 t, M * (C * s) ^ n / (n.factorial : ℝ) =
        M * C ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
      have hrew : (fun s : ℝ ↦ M * (C * s) ^ n / (n.factorial : ℝ)) =
          fun s : ℝ ↦ (M * C ^ n / (n.factorial : ℝ)) * s ^ n := by
        ext s
        rw [mul_pow]
        ring
      rw [hrew, integral_const_mul, integral_Icc_pow ht0 n]
    calc
      g (n + 1) t
          ≤ C * ∫ s in Set.Icc 0 t, g n s := hst.2
      _ ≤ C * ∫ s in Set.Icc 0 t, M * (C * s) ^ n / (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hmono hC
      _ = C * (M * C ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
            rw [hcalc]
      _ = M * (C * t) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ C n]
            have hfac_ne : ((n.factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            field_simp [hfac_ne, hn1_ne]

/-- Iterated integral bound for a sequence `g : ℕ → ℝ → ℝ` with linear initial bound
`g 0 t ≤ M * t` on `[0, T]` and step bound `g (k + 1) t ≤ C * ∫ s in Icc 0 t, g k s`. -/
theorem iteratedIntegral_bound_mul_self {g : ℕ → ℝ → ℝ} {T M C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ t ∈ Set.Icc 0 T, g 0 t ≤ M * t)
    (hstep : ∀ k, ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (g k) (Set.Icc 0 t) ∧ g (k + 1) t ≤ C * ∫ s in Set.Icc 0 t, g k s) :
    ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      g n t ≤ M * C ^ n * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using h0 t ht
  | succ n ih =>
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hst := hstep n t ht
    have hint_rhs :
        IntegrableOn (fun s ↦ M * C ^ n * s ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ))
          (Set.Icc 0 t) := by
      have hcont :
          Continuous (fun s : ℝ ↦ M * C ^ n * s ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) := by
        fun_prop
      exact hcont.integrableOn_Icc
    have hmono : ∫ s in Set.Icc 0 t, g n s ≤
        ∫ s in Set.Icc 0 t, M * C ^ n * s ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) := by
      refine setIntegral_mono_on hst.1 hint_rhs measurableSet_Icc fun s hs ↦ ?_
      exact ih s ⟨hs.1, hs.2.trans ht.2⟩
    have hcalc : ∫ s in Set.Icc 0 t, M * C ^ n * s ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) =
        M * C ^ n / (((n + 1).factorial : ℕ) : ℝ) * (t ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) := by
      have hrew : (fun s : ℝ ↦ M * C ^ n * s ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) =
          fun s : ℝ ↦ (M * C ^ n / (((n + 1).factorial : ℕ) : ℝ)) * s ^ (n + 1) := by
        ext s
        ring
      rw [hrew, integral_const_mul, integral_Icc_pow ht0 (n + 1)]
    calc
      g (n + 1) t
          ≤ C * ∫ s in Set.Icc 0 t, g n s := hst.2
      _ ≤ C * ∫ s in Set.Icc 0 t, M * C ^ n * s ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hmono hC
      _ = C * (M * C ^ n / (((n + 1).factorial : ℕ) : ℝ) *
            (t ^ (n + 2) / ((n + 2 : ℕ) : ℝ))) := by
            rw [hcalc]
      _ = M * C ^ (n + 1) * t ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ (n + 1), Nat.cast_mul, pow_succ C n]
            have hfac_ne : (((n + 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
            have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
            field_simp [hfac_ne, hn2_ne]

end Papers.arxiv_2107_11875

end
