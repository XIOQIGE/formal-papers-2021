module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import Papers.arxiv_2109_11786.MetricUpperBound


/-!
# Worked Weighted Shift Tower Example and Intended-Domain Non-Vacuity

This module formalizes the two-level shift tower example on $([0, 1]^2)^{\mathbb{Z}} \to
[0, 1]^{\mathbb{Z}}$ with weights $\mathbf{a} = (1, 1)$, proving that its weighted metric
mean dimension equals `3` (rather than `4`), exhibiting the `n = 1, ε = 1/4` grid-separation
counterexample, and establishing joint intended-domain non-vacuity witnesses for both main
theorems:

1. **Worked two-level shift tower**: constructs `ShiftExampleSpace`, `shiftExampleMetric`,
   `shiftExampleMap`, `shiftExampleFactor`, and `shiftExampleWeight`, proves
   `weightedMetricMeanDim_shiftExample_eq_three` (`= 3`, hence `≠ 4`), and exhibits
   `not_shiftExample_lowerBound_dist_ge` at `n = 1, ε = 1 / 4`.
2. **Joint intended-domain witness**: `exists_thm1_intended_domain_witness` instantiating
   `weightedMeanDim_le_weightedMetricMeanDim` on the infinite-dimensional two-level shift tower.

## Main declarations

- `Papers.arxiv_2109_11786.ShiftExampleSpace`, `Papers.arxiv_2109_11786.shiftExampleMetric`,
  `Papers.arxiv_2109_11786.shiftExampleMap`, `Papers.arxiv_2109_11786.shiftExampleFactor`,
  `Papers.arxiv_2109_11786.shiftExampleWeight`,
  `Papers.arxiv_2109_11786.shiftExample_continuous`,
  `Papers.arxiv_2109_11786.shiftExample_semiconj`,
  `Papers.arxiv_2109_11786.shiftExample_compactSpace`,
  `Papers.arxiv_2109_11786.shiftExample_weight_pos`,
  `Papers.arxiv_2109_11786.shiftExample_hd`.
- `Papers.arxiv_2109_11786.weightedMetricMeanDim_shiftExample_le_three`,
  `Papers.arxiv_2109_11786.three_le_weightedMetricMeanDim_shiftExample`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_shiftExample_eq_three`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_shiftExample_ne_four`,
  `Papers.arxiv_2109_11786.not_shiftExample_lowerBound_dist_ge`.
- `Papers.arxiv_2109_11786.exists_thm1_intended_domain_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 486–508):

- Section `\ref{5}` two-level shift example:
  `Papers.arxiv_2109_11786.ShiftExampleSpace`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_shiftExample_eq_three`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_shiftExample_ne_four`,
  `Papers.arxiv_2109_11786.not_shiftExample_lowerBound_dist_ge`.

## Formalization Notes

- `main.tex` (`arXiv:2109.11786v1`, lines 495–507) computes
  $\mathrm{mdim}_M^{(1,1)}(X_1, d) = 4$ by counting both coordinates up to time $2n$; because
  $T_1$ acts up to time $n$ (controlling $2n$ coordinates) and $T_2$ acts on the first coordinate
  up to time $2n$ (controlling $n$ additional coordinates), the exact value is `3`
  (`weightedMetricMeanDim_shiftExample_eq_three`), and lines 503–505 fail at `n = 1, ε = 1/4`
  (`not_shiftExample_lowerBound_dist_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Set ExpGrowth ENNReal
open scoped Topology NNReal ENNReal

section ShiftGridHelpers

private lemma summable_inv_two_pow_int' :
    Summable (fun m : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ m.natAbs) := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  refine (shiftWeightedDist_summable (fun _ : ℤ ↦ true) (fun _ : ℤ ↦ false)).congr fun m ↦ ?_
  have hd : dist (true : Bool) false = 1 := by
    change (if true = false then (0 : ℝ) else 1) = 1; simp
  rw [hd]

/-- The two-sided dyadic series $\sum_{m \in \mathbb{Z}} 2^{-|m|}$ is at most `3`. -/
theorem tsum_inv_two_pow_int_le_three :
    (∑' m : ℤ, (1 : ℝ) / (2 : ℝ) ^ m.natAbs) ≤ 3 := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hdiam : Metric.diam (Set.univ : Set Bool) ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ by
      change (if a = b then (0 : ℝ) else 1) ≤ 1; split_ifs <;> norm_num
  have hle : shiftWeightedDist (fun _ : ℤ ↦ true) (fun _ : ℤ ↦ false) ≤ 3 :=
    (shiftWeightedDist_le_diam _ _).trans (by linarith)
  refine le_trans (le_of_eq ?_) hle
  rw [shiftWeightedDist_def]
  refine tsum_congr fun m ↦ ?_
  have hd : dist (true : Bool) false = 1 := by
    change (if true = false then (0 : ℝ) else 1) = 1; simp
  rw [hd]

private lemma sum_Icc_inv_two_pow_le' (l : ℕ) :
    (∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), (1 : ℝ) / (2 : ℝ) ^ m.natAbs) ≤ 3 :=
  (summable_inv_two_pow_int'.sum_le_tsum _ fun _ _ ↦ by positivity).trans
    tsum_inv_two_pow_int_le_three

/-- Existence of a dyadic tail horizon `l` with `2 / 2^l < δ` for any `δ > 0`. -/
theorem exists_two_div_two_pow_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : ℕ, 2 / (2 : ℝ) ^ l < δ := by
  have hgeom : Tendsto (fun l : ℕ ↦ (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmul : Tendsto (fun l : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ l) atTop (𝓝 0) := by
    simpa only [mul_zero] using hgeom.const_mul (2 : ℝ)
  have htend : Tendsto (fun l : ℕ ↦ 2 / (2 : ℝ) ^ l) atTop (𝓝 0) :=
    hmul.congr fun l ↦ by rw [one_div, inv_pow]; ring
  exact ((tendsto_order.mp htend).2 δ hδ).exists

/-- The diameter of `[0, 1]` is at most `1`. -/
theorem diam_Icc_zero_one_le : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩

private lemma diam_prod_Icc_zero_one_le :
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ ?_
  rw [Prod.dist_eq]
  refine max_le ?_ ?_ <;>
  · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    first
    | exact ⟨by linarith [a.1.2.1, b.1.2.2], by linarith [a.1.2.2, b.1.2.1]⟩
    | exact ⟨by linarith [a.2.2.1, b.2.2.2], by linarith [a.2.2.2, b.2.2.1]⟩

/-- Window approximation bound for the dyadically weighted shift metric `shiftWeightedDist`. -/
theorem shiftWeightedDist_le_of_coord_le {K : Type*} [PseudoMetricSpace K] [BoundedSpace K]
    (hdiam : Metric.diam (Set.univ : Set K) ≤ 1) {ε : ℝ} (hε : 0 < ε) {l : ℕ}
    (hl : 2 / (2 : ℝ) ^ l < ε / 2) (x y : ℤ → K)
    (hwin : ∀ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), dist (x m) (y m) ≤ ε / 6) :
    shiftWeightedDist x y ≤ ε := by
  have hsplit := shiftWeightedDist_le_sum_Icc_add_tail x y l
  have hsum : (∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
      dist (x m) (y m) / (2 : ℝ) ^ m.natAbs) ≤ (ε / 6) * 3 := by
    calc ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), dist (x m) (y m) / (2 : ℝ) ^ m.natAbs
        ≤ ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), (ε / 6) * ((1 : ℝ) / (2 : ℝ) ^ m.natAbs) :=
          Finset.sum_le_sum fun m hm ↦ by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (hwin m hm) (by positivity)
      _ = (ε / 6) * ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), (1 : ℝ) / (2 : ℝ) ^ m.natAbs := by
          rw [Finset.mul_sum]
      _ ≤ (ε / 6) * 3 := mul_le_mul_of_nonneg_left (sum_Icc_inv_two_pow_le' l) (by positivity)
  have htail : Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ l) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right hdiam (by positivity)).trans (by linarith)
  linarith

private lemma tendsto_const_add_div_neg_log (c a : ℝ) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (c + a / (-Real.log ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal c)) := by
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hreal : Tendsto (fun ε : ℝ ↦ c + a / (-Real.log ε)) (𝓝[>] 0) (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal

/-- Upper exponential-growth bound for `ℕ∞`-valued sequences dominated by `C * K^n`. -/
theorem expGrowthSup_le_ofReal_log_of_pow_bound {f : ℕ → ℕ∞} {C K : ℕ}
    (hK : 0 < K) (hle : ∀ n : ℕ, 1 ≤ n → f n ≤ ((C * K ^ n : ℕ) : ℕ∞)) :
    (expGrowthSup fun n ↦ (f n : ℝ≥0∞)).toENNReal ≤ ENNReal.ofReal (Real.log (K : ℝ)) := by
  have hgr : expGrowthSup (fun n ↦ (f n : ℝ≥0∞)) ≤ ENNReal.log (K : ℝ≥0∞) := by
    have hev : (fun n : ℕ ↦ (f n : ℝ≥0∞)) ≤ᶠ[atTop]
        fun n : ℕ ↦ (C : ℝ≥0∞) * (K : ℝ≥0∞) ^ n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 := ENat.toENNReal_mono (hle n hn)
      rwa [ENat.toENNReal_coe, Nat.cast_mul, Nat.cast_pow] at h1
    exact (expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top C) hev).trans_eq
      expGrowthSup_pow
  have hlog : ENNReal.log (K : ℝ≥0∞) = (Real.log (K : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hK)]
  rw [← EReal.real_coe_toENNReal, ← hlog]
  exact EReal.toENNReal_le_toENNReal hgr

/-- Lower exponential-growth bound for `ℕ∞`-valued sequences minorized by `K^n`. -/
theorem ofReal_log_le_expGrowthSup_of_pow_bound {f : ℕ → ℕ∞} {K : ℕ}
    (hK : 0 < K) (hge : ∀ n : ℕ, 1 ≤ n → ((K ^ n : ℕ) : ℕ∞) ≤ f n) :
    ENNReal.ofReal (Real.log (K : ℝ)) ≤ (expGrowthSup fun n ↦ (f n : ℝ≥0∞)).toENNReal := by
  have hgr : ENNReal.log (K : ℝ≥0∞) ≤ expGrowthSup (fun n ↦ (f n : ℝ≥0∞)) := by
    have hev : (fun n : ℕ ↦ (K : ℝ≥0∞) ^ n) ≤ᶠ[atTop] fun n : ℕ ↦ (f n : ℝ≥0∞) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 := ENat.toENNReal_mono (hge n hn)
      rwa [ENat.toENNReal_coe, Nat.cast_pow] at h1
    exact expGrowthSup_pow.symm.trans_le (expGrowthSup_eventually_monotone hev)
  have hlog : ENNReal.log (K : ℝ≥0∞) = (Real.log (K : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hK)]
  rw [← EReal.real_coe_toENNReal, ← hlog]
  exact EReal.toENNReal_le_toENNReal hgr

/-- Upper `liminf` bound for scale rates bounded by `c * log(⌊6/ε⌋ + 1)` as `ε → 0⁺`. -/
theorem liminf_rate_div_neg_log_le (rate : ℝ → ℝ≥0∞) (c : ℕ)
    (hbound : ∀ ε ∈ Ioo (0 : ℝ) 1,
      rate ε ≤ ENNReal.ofReal ((c : ℝ) * Real.log ((Nat.floor (6 / ε) + 1 : ℕ) : ℝ))) :
    Filter.liminf (fun ε : ℝ ↦ rate ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) ≤
      (c : ℝ≥0∞) := by
  have hlim_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      rate ε / ENNReal.ofReal (-Real.log ε) ≤
        ENNReal.ofReal ((c : ℝ) + (c : ℝ) * Real.log 7 / (-Real.log ε)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    let K : ℕ := Nat.floor (6 / ε) + 1
    have hK_le : (K : ℝ) ≤ 7 / ε := by
      have hfloor : (Nat.floor (6 / ε) : ℝ) ≤ 6 / ε := Nat.floor_le (by positivity)
      have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
      dsimp [K]; push_cast; linarith [show (6 : ℝ) / ε + 1 / ε = 7 / ε by ring]
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log 7 + (-Real.log ε) := by
      calc Real.log (K : ℝ) ≤ Real.log (7 / ε) :=
            Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) hK_le
        _ = Real.log 7 + (-Real.log ε) := by rw [Real.log_div (by norm_num) hε0.ne']; ring
    have hneg_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
    have hdiv_le : (c : ℝ) * Real.log (K : ℝ) / (-Real.log ε) ≤
        (c : ℝ) + (c : ℝ) * Real.log 7 / (-Real.log ε) := by
      calc (c : ℝ) * Real.log (K : ℝ) / (-Real.log ε)
          ≤ (c : ℝ) * (Real.log 7 + (-Real.log ε)) / (-Real.log ε) := by gcongr
        _ = (c : ℝ) + (c : ℝ) * Real.log 7 / (-Real.log ε) := by
            rw [mul_add, add_div, mul_div_cancel_right₀ _ hneg_pos.ne', add_comm]
    calc rate ε / ENNReal.ofReal (-Real.log ε)
        ≤ ENNReal.ofReal ((c : ℝ) * Real.log (K : ℝ)) / ENNReal.ofReal (-Real.log ε) := by
            gcongr; exact hbound ε hε
      _ = ENNReal.ofReal ((c : ℝ) * Real.log (K : ℝ) / (-Real.log ε)) :=
            (ENNReal.ofReal_div_of_pos hneg_pos).symm
      _ ≤ ENNReal.ofReal ((c : ℝ) + (c : ℝ) * Real.log 7 / (-Real.log ε)) :=
            ENNReal.ofReal_le_ofReal hdiv_le
  have htend :
      Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((c : ℝ) + (c : ℝ) * Real.log 7 / (-Real.log ε)))
        (𝓝[>] 0) (𝓝 (c : ℝ≥0∞)) := by
    simpa [ENNReal.ofReal_natCast] using
      tendsto_const_add_div_neg_log (c : ℝ) ((c : ℝ) * Real.log 7)
  exact (Filter.liminf_le_liminf hlim_le).trans_eq htend.liminf_eq

/-- Lower `liminf` bound for scale rates minorized by `c * log(⌊1/(2ε)⌋ + 1)` as `ε → 0⁺`. -/
theorem le_liminf_rate_div_neg_log (rate : ℝ → ℝ≥0∞) (c : ℕ)
    (hbound : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal ((c : ℝ) * Real.log ((Nat.floor (1 / (2 * ε)) + 1 : ℕ) : ℝ)) ≤ rate ε) :
    (c : ℝ≥0∞) ≤
      Filter.liminf (fun ε : ℝ ↦ rate ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) := by
  have hlim_ge : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ENNReal.ofReal ((c : ℝ) - (c : ℝ) * Real.log 2 / (-Real.log ε)) ≤
        rate ε / ENNReal.ofReal (-Real.log ε) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans (by norm_num)
    let Q : ℕ := Nat.floor (1 / (2 * ε))
    have hlt_Q : 1 / (2 * ε) < ((Q + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hlogQ_ge : -Real.log ε - Real.log 2 ≤ Real.log ((Q + 1 : ℕ) : ℝ) := by
      have hlog_div : -Real.log ε - Real.log 2 = Real.log (1 / (2 * ε)) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hε0.ne']; ring
      rw [hlog_div]; exact Real.log_le_log (by positivity) hlt_Q.le
    have hneg_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
    have hdiv_ge : (c : ℝ) - (c : ℝ) * Real.log 2 / (-Real.log ε) ≤
        (c : ℝ) * Real.log ((Q + 1 : ℕ) : ℝ) / (-Real.log ε) := by
      calc (c : ℝ) - (c : ℝ) * Real.log 2 / (-Real.log ε)
          = (c : ℝ) * (-Real.log ε - Real.log 2) / (-Real.log ε) := by
              rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hneg_pos.ne']
        _ ≤ (c : ℝ) * Real.log ((Q + 1 : ℕ) : ℝ) / (-Real.log ε) := by gcongr
    calc ENNReal.ofReal ((c : ℝ) - (c : ℝ) * Real.log 2 / (-Real.log ε))
        ≤ ENNReal.ofReal ((c : ℝ) * Real.log ((Q + 1 : ℕ) : ℝ) / (-Real.log ε)) :=
            ENNReal.ofReal_le_ofReal hdiv_ge
      _ = ENNReal.ofReal ((c : ℝ) * Real.log ((Q + 1 : ℕ) : ℝ)) / ENNReal.ofReal (-Real.log ε) :=
            ENNReal.ofReal_div_of_pos hneg_pos
      _ ≤ rate ε / ENNReal.ofReal (-Real.log ε) := by gcongr; exact hbound ε hε
  have htend :
      Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((c : ℝ) - (c : ℝ) * Real.log 2 / (-Real.log ε)))
        (𝓝[>] 0) (𝓝 (c : ℝ≥0∞)) := by
    simpa [ENNReal.ofReal_natCast, sub_eq_add_neg, neg_div] using
      tendsto_const_add_div_neg_log (c : ℝ) (-((c : ℝ) * Real.log 2))
  exact htend.liminf_eq.symm.trans_le (Filter.liminf_le_liminf hlim_ge)

/-- Uniform `ε / 6`-grid approximation on `[0, 1]`. -/
theorem approx_Icc_grid {ε : ℝ} (hε : 0 < ε) (t : Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin (Nat.floor (6 / ε) + 1),
      |(t : ℝ) - min 1 ((k.1 : ℝ) * (ε / 6))| ≤ ε / 6 := by
  let δ : ℝ := ε / 6
  have hδ : 0 < δ := by positivity
  let k₀ : ℕ := Nat.floor ((t : ℝ) / δ)
  have hk₀_le : k₀ ≤ Nat.floor (6 / ε) := Nat.floor_mono <|
    (div_le_div_of_nonneg_right t.2.2 hδ.le).trans_eq (by dsimp [δ]; ring)
  refine ⟨⟨k₀, Nat.lt_succ_of_le hk₀_le⟩, ?_⟩
  have hk₀_low : (k₀ : ℝ) * (ε / 6) ≤ (t : ℝ) :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg t.2.1 hδ.le))
  have hk₀_high : (t : ℝ) < ((k₀ : ℝ) + 1) * (ε / 6) :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  rw [min_eq_right (hk₀_low.trans t.2.2), abs_of_nonneg (sub_nonneg.mpr hk₀_low)]
  linarith

/-- Minimum `2ε`-separation between distinct `2ε`-grid points. -/
theorem two_mul_eps_le_grid_dist {Q : ℕ} {ε : ℝ} (hε : 0 < ε)
    {a b : Fin (Q + 1)} (hab : a ≠ b) :
    2 * ε ≤ |((a.1 : ℝ) * (2 * ε)) - ((b.1 : ℝ) * (2 * ε))| := by
  have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  have h1 : (1 : ℝ) ≤ |(a.1 : ℝ) - (b.1 : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (b.1 : ℝ) + 1 ≤ (a.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)]
  simpa using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ε)

/-- Membership in `[0, 1]` for `2ε`-grid multiples up to `⌊1 / (2ε)⌋`. -/
theorem grid_mul_mem_Icc {Q : ℕ} {ε : ℝ} (hε : 0 < ε) (hQ : Q = Nat.floor (1 / (2 * ε)))
    (k : Fin (Q + 1)) : (k.1 : ℝ) * (2 * ε) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  have hk_le : (k.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hQ_le : (Q : ℝ) ≤ 1 / (2 * ε) := hQ ▸ Nat.floor_le (by positivity)
  exact (mul_le_mul_of_nonneg_right (hk_le.trans hQ_le) (by positivity)).trans_eq
    (one_div_mul_cancel (by positivity))

end ShiftGridHelpers

section ShiftExample

/-- Two-level state space for the weighted full-shift tower on `([0, 1]^2)^ℤ → [0, 1]^ℤ`:
`ShiftExampleSpace 0 = (ℤ → [0, 1]^2)` and `ShiftExampleSpace 1 = (ℤ → [0, 1])`. -/
abbrev ShiftExampleSpace : Fin 2 → Type
  | ⟨0, _⟩ => ℤ → (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) | ⟨1, _⟩ => ℤ → Set.Icc (0 : ℝ) 1

/-- Product topology on each level of `ShiftExampleSpace`. -/
instance instTopologicalSpaceShiftExampleSpace :
    ∀ i : Fin 2, TopologicalSpace (ShiftExampleSpace i)
  | ⟨0, _⟩ => Pi.topologicalSpace | ⟨1, _⟩ => Pi.topologicalSpace

/-- Dyadically weighted shift metric on each level of `ShiftExampleSpace`, using the max
metric on `[0, 1]^2`. -/
@[instance_reducible]
noncomputable def shiftExampleMetric : ∀ i : Fin 2, MetricSpace (ShiftExampleSpace i)
  | ⟨0, _⟩ => shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)
  | ⟨1, _⟩ => shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1)

/-- Two-sided left shift dynamics at each level of `ShiftExampleSpace`. -/
def shiftExampleMap : ∀ i : Fin 2, ShiftExampleSpace i → ShiftExampleSpace i
  | ⟨0, _⟩ => twoSidedShift (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)
  | ⟨1, _⟩ => twoSidedShift (Set.Icc (0 : ℝ) 1)

/-- Canonical first-coordinate factor projection `([0, 1]^2)^ℤ → [0, 1]^ℤ`. -/
def shiftExampleFactor :
    ∀ i : Fin 1, ShiftExampleSpace i.castSucc → ShiftExampleSpace i.succ
  | ⟨0, _⟩ => fun x m ↦ (x m).1

/-- Equal-weight vector `a = (1, 1)` for `ShiftExampleSpace`. -/
def shiftExampleWeight : Fin 2 → ℝ := ![1, 1]

/-- Continuity of both the level dynamics `shiftExampleMap` and the factor map
`shiftExampleFactor`. -/
theorem shiftExample_continuous :
    (∀ i : Fin 2, Continuous (shiftExampleMap i)) ∧
      (∀ i : Fin 1, Continuous (shiftExampleFactor i)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ by
    obtain rfl := Fin.eq_zero i
    exact continuous_pi fun m ↦ continuous_fst.comp (continuous_apply m)⟩
  rcases i with ⟨_ | _ | _, hi⟩
  · exact (twoSidedShift (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)).continuous
  · exact (twoSidedShift (Set.Icc (0 : ℝ) 1)).continuous
  · omega

/-- Factor semiconjugacy `shiftExampleFactor 0 ∘ shiftExampleMap 0 =
shiftExampleMap 1 ∘ shiftExampleFactor 0`. -/
theorem shiftExample_semiconj :
    ∀ i : Fin 1, Function.Semiconj (shiftExampleFactor i)
      (shiftExampleMap i.castSucc) (shiftExampleMap i.succ) := by
  intro i x; obtain rfl := Fin.eq_zero i; rfl

/-- Compactness of both spaces in `ShiftExampleSpace`. -/
theorem shiftExample_compactSpace : ∀ i : Fin 2, CompactSpace (ShiftExampleSpace i) := by
  intro i; rcases i with ⟨_ | _ | _, hi⟩
  · exact @Pi.compactSpace _ _ (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  · exact @Pi.compactSpace _ _ (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  · omega

/-- Positivity of the weight vector `shiftExampleWeight = ![1, 1]`. -/
theorem shiftExample_weight_pos :
    0 < shiftExampleWeight 0 ∧ ∀ i : Fin 1, 0 ≤ shiftExampleWeight i.succ := by
  refine ⟨by norm_num [shiftExampleWeight], fun i ↦ ?_⟩
  obtain rfl := Fin.eq_zero i; norm_num [shiftExampleWeight]

/-- Topology compatibility of `shiftExampleMetric` with `instTopologicalSpaceShiftExampleSpace`. -/
theorem shiftExample_hd :
    ∀ i : Fin 2, instTopologicalSpaceShiftExampleSpace i =
        (shiftExampleMetric i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  intro i; rcases i with ⟨_ | _ | _, hi⟩ <;> first | rfl | omega

private lemma shiftExample_horizon_zero (n : ℕ) :
    weightedHorizon shiftExampleWeight 0 n = n := by
  rw [weightedHorizon_def, weightPrefixSum_zero]
  change Nat.ceil ((1 : ℝ) * (n : ℝ)) = n; rw [one_mul, Nat.ceil_natCast]

private lemma shiftExample_horizon_one (n : ℕ) :
    weightedHorizon shiftExampleWeight 1 n = 2 * n := by
  rw [weightedHorizon_def]
  have hsum : weightPrefixSum shiftExampleWeight 1 = 2 := by
    have h := weightPrefixSum_succ shiftExampleWeight 0
    rw [Fin.castSucc_zero, weightPrefixSum_zero] at h
    change weightPrefixSum shiftExampleWeight 1 = (1 : ℝ) + 1 at h; linarith
  rw [hsum, show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]

private lemma shiftExample_proj_one (x : ShiftExampleSpace 0) :
    towerProj shiftExampleFactor 1 x = fun m ↦ (x m).1 := by
  have h : towerProj shiftExampleFactor (0 : Fin 1).succ x =
      shiftExampleFactor 0 (towerProj shiftExampleFactor (0 : Fin 1).castSucc x) :=
    towerProj_succ_apply shiftExampleFactor 0 x
  change towerProj shiftExampleFactor 1 x =
    shiftExampleFactor 0 (towerProj shiftExampleFactor 0 x) at h
  rw [towerProj_zero_apply] at h; exact h

private lemma shiftExample_span_card_le {ε : ℝ} (hε : 0 < ε) {l : ℕ}
    (hl : 2 / (2 : ℝ) ^ l < ε / 2) (n : ℕ) :
    weightedSpanMincard shiftExampleMetric shiftExampleMap shiftExampleFactor
        shiftExampleWeight n ε Set.univ ≤
      (((Nat.floor (6 / ε) + 1) ^ (3 * n + 4 * l) : ℕ) : ℕ∞) := by
  classical
  let K : ℕ := Nat.floor (6 / ε) + 1
  let W₁ : Set ℤ := {m : ℤ | -(l : ℤ) ≤ m ∧ m < 2 * (n : ℤ) + (l : ℤ)}
  let W₂ : Set ℤ := {m : ℤ | -(l : ℤ) ≤ m ∧ m < (n : ℤ) + (l : ℤ)}
  have hW₁_fin : W₁.Finite := (Set.finite_Ico (-(l : ℤ)) (2 * (n : ℤ) + l)).subset
    fun _ hm ↦ ⟨hm.1, hm.2⟩
  have hW₂_fin : W₂.Finite := (Set.finite_Ico (-(l : ℤ)) ((n : ℤ) + l)).subset
    fun _ hm ↦ ⟨hm.1, hm.2⟩
  let _ : Fintype W₁ := hW₁_fin.fintype; let _ : Fintype W₂ := hW₂_fin.fintype
  have hW₁_card : Fintype.card W₁ = 2 * n + 2 * l := by
    rw [Fintype.card_of_subtype (Finset.Ico (-(l : ℤ)) (2 * (n : ℤ) + l))
      (fun m ↦ by simp [W₁]), Int.card_Ico]; omega
  have hW₂_card : Fintype.card W₂ = n + 2 * l := by
    rw [Fintype.card_of_subtype (Finset.Ico (-(l : ℤ)) ((n : ℤ) + l))
      (fun m ↦ by simp [W₂]), Int.card_Ico]; omega
  let gridVal : Fin K → Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨min 1 ((k.1 : ℝ) * (ε / 6)), le_min zero_le_one (by positivity), min_le_left _ _⟩
  let build : ((W₁ → Fin K) × (W₂ → Fin K)) → ShiftExampleSpace 0 := fun u m ↦
    (if h1 : m ∈ W₁ then gridVal (u.1 ⟨m, h1⟩) else ⟨0, le_rfl, zero_le_one⟩,
      if h2 : m ∈ W₂ then gridVal (u.2 ⟨m, h2⟩) else ⟨0, le_rfl, zero_le_one⟩)
  let F : Finset (ShiftExampleSpace 0) := Finset.univ.image build
  have hspan : IsWeightedSpanning shiftExampleMetric shiftExampleMap shiftExampleFactor
      shiftExampleWeight n ε Set.univ F := by
    intro x _
    choose f₁ hf₁ using fun m : W₁ ↦ approx_Icc_grid hε (x m.1).1
    choose f₂ hf₂ using fun m : W₂ ↦ approx_Icc_grid hε (x m.1).2
    refine ⟨build (f₁, f₂), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    rw [weightedBowenDist_le_iff _ _ _ hε.le]
    intro i j hj
    rcases i with ⟨_ | _ | _, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, shiftExample_horizon_zero] at hj
      rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, towerProj_zero_apply]
      change shiftWeightedDist ((twoSidedShift _)^[j] x)
        ((twoSidedShift _)^[j] (build (f₁, f₂))) ≤ ε
      refine shiftWeightedDist_le_of_coord_le diam_prod_Icc_zero_one_le hε hl _ _ fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hm1 : m + (j : ℤ) ∈ W₁ := ⟨by omega, by omega⟩
      have hm2 : m + (j : ℤ) ∈ W₂ := ⟨by omega, by omega⟩
      rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, Prod.dist_eq,
        Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (by simpa [build, hm1, gridVal] using hf₁ ⟨m + (j : ℤ), hm1⟩)
        (by simpa [build, hm2, gridVal] using hf₂ ⟨m + (j : ℤ), hm2⟩)
    · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, shiftExample_horizon_one] at hj
      rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, shiftExample_proj_one, shiftExample_proj_one]
      change shiftWeightedDist ((twoSidedShift _)^[j] fun m ↦ (x m).1)
        ((twoSidedShift _)^[j] fun m ↦ (build (f₁, f₂) m).1) ≤ ε
      refine shiftWeightedDist_le_of_coord_le diam_Icc_zero_one_le hε hl _ _ fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm; have hm1 : m + (j : ℤ) ∈ W₁ := ⟨by omega, by omega⟩
      rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, Subtype.dist_eq, Real.dist_eq]
      simpa [build, hm1, gridVal] using hf₁ ⟨m + (j : ℤ), hm1⟩
    · omega
  refine (weightedSpanMincard_le_card hspan).trans (Nat.cast_le.mpr ?_)
  calc F.card ≤ Fintype.card ((W₁ → Fin K) × (W₂ → Fin K)) := Finset.card_image_le.trans (by simp)
    _ = K ^ (3 * n + 4 * l) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          hW₁_card, hW₂_card, ← pow_add]; congr 1; omega

/-- Upper bound `weightedMetricMeanDim ≤ 3` for `ShiftExampleSpace`. -/
theorem weightedMetricMeanDim_shiftExample_le_three :
    weightedMetricMeanDim shiftExampleMetric shiftExampleMap shiftExampleFactor
      shiftExampleWeight ≤ 3 := by
  rw [weightedMetricMeanDim_eq_liminf_span shiftExampleMetric shiftExampleMap shiftExampleFactor
    shiftExample_hd shiftExample_continuous.1 shiftExample_continuous.2 shiftExampleWeight]
  refine liminf_rate_div_neg_log_le _ 3 fun ε hε ↦ ?_
  let K : ℕ := Nat.floor (6 / ε) + 1
  obtain ⟨l, hl⟩ := exists_two_div_two_pow_lt (half_pos hε.1)
  have hcard : ∀ n : ℕ, 1 ≤ n →
      weightedSpanMincard shiftExampleMetric shiftExampleMap shiftExampleFactor
        shiftExampleWeight n ε Set.univ ≤ ((K ^ (4 * l) * (K ^ 3) ^ n : ℕ) : ℕ∞) := fun n _ ↦ by
    have hcard_eq : K ^ (3 * n + 4 * l) = K ^ (4 * l) * (K ^ 3) ^ n := by
      rw [Nat.add_comm (3 * n) (4 * l), pow_add, pow_mul K 3 n]
    exact (shiftExample_span_card_le hε.1 hl n).trans_eq (by rw [hcard_eq])
  rw [weightedSpanRate_def]
  refine (expGrowthSup_le_ofReal_log_of_pow_bound (pow_pos (Nat.succ_pos _) 3) hcard).trans_eq ?_
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

private lemma shiftExample_sep_card_ge {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (((Nat.floor (1 / (2 * ε)) + 1) ^ (3 * n) : ℕ) : ℕ∞) ≤
      weightedSepMaxcard shiftExampleMetric shiftExampleMap shiftExampleFactor
        shiftExampleWeight n ε Set.univ := by
  classical
  let Q : ℕ := Nat.floor (1 / (2 * ε))
  let W := (Fin (2 * n) → Fin (Q + 1)) × (Fin n → Fin (Q + 1))
  let embed : W → ShiftExampleSpace 0 := fun u m ↦
    (if h1 : 0 ≤ m ∧ m < (2 * n : ℤ) then
        ⟨((u.1 ⟨m.toNat, by omega⟩).1 : ℝ) * (2 * ε), grid_mul_mem_Icc hε rfl _⟩
      else ⟨0, le_rfl, zero_le_one⟩,
      if h2 : 0 ≤ m ∧ m < (n : ℤ) then
        ⟨((u.2 ⟨m.toNat, by omega⟩).1 : ℝ) * (2 * ε), grid_mul_mem_Icc hε rfl _⟩
      else ⟨0, le_rfl, zero_le_one⟩)
  have hinj : Function.Injective embed := fun u₁ u₂ heq ↦ by
    ext j
    · have h := congrArg (fun x : ShiftExampleSpace 0 ↦ ((x (j.1 : ℤ)).1 : ℝ)) heq
      have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (2 * n : ℤ) := ⟨by omega, by omega⟩
      simp only [embed, dite_eq_left hcond] at h
      exact_mod_cast mul_right_cancel₀ (by positivity : (2 * ε : ℝ) ≠ 0) h
    · have h := congrArg (fun x : ShiftExampleSpace 0 ↦ ((x (j.1 : ℤ)).2 : ℝ)) heq
      have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
      simp only [embed, dite_eq_left hcond] at h
      exact_mod_cast mul_right_cancel₀ (by positivity : (2 * ε : ℝ) ≠ 0) h
  let E : Finset (ShiftExampleSpace 0) := Finset.univ.image embed
  have hsep : IsWeightedSeparated shiftExampleMetric shiftExampleMap shiftExampleFactor
      shiftExampleWeight n ε Set.univ E := by
    refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨u₂, _, rfl⟩
    have hu : u₁ ≠ u₂ := fun h ↦ hxy (congrArg embed h)
    by_cases h1 : u₁.1 ≠ u₂.1
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h1
      have hj_hor : j.1 < weightedHorizon shiftExampleWeight 1 n := by
        rw [shiftExample_horizon_one]; exact j.2
      have hle := dist_iterate_towerProj_le_weightedBowenDist shiftExampleMetric shiftExampleMap
        shiftExampleFactor (a := shiftExampleWeight) (n := n) (i := 1) (j := j.1) hj_hor
        (embed u₁) (embed u₂)
      rw [shiftExample_proj_one, shiftExample_proj_one] at hle
      have hcoord := div_two_pow_le_shiftWeightedDist
        ((twoSidedShift (Set.Icc (0 : ℝ) 1))^[j.1] fun m ↦ (embed u₁ m).1)
        ((twoSidedShift (Set.Icc (0 : ℝ) 1))^[j.1] fun m ↦ (embed u₂ m).1) 0
      rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, zero_add, Int.natAbs_zero,
        pow_zero, div_one, Subtype.dist_eq, Real.dist_eq] at hcoord
      have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (2 * n : ℤ) := ⟨by omega, by omega⟩
      have hj_fin : (⟨(j.1 : ℤ).toNat, by omega⟩ : Fin (2 * n)) = j :=
        Fin.ext (Int.toNat_natCast j.1)
      simp only [embed, dite_eq_left hcond, hj_fin] at hcoord
      change shiftWeightedDist ((twoSidedShift _)^[j.1] fun m ↦ (embed u₁ m).1)
        ((twoSidedShift _)^[j.1] fun m ↦ (embed u₂ m).1) ≤ _ at hle
      linarith [two_mul_eps_le_grid_dist hε hj]
    · push Not at h1
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h2 ↦ hu (Prod.ext h1 h2))
      have hle := dist_iterate_towerProj_le_weightedBowenDist shiftExampleMetric shiftExampleMap
        shiftExampleFactor (a := shiftExampleWeight) (n := n) (i := 0) (j := j.1)
        (by rw [shiftExample_horizon_zero]; exact j.2) (embed u₁) (embed u₂)
      simp only [towerProj_zero_apply] at hle
      have hcoord := div_two_pow_le_shiftWeightedDist
        ((twoSidedShift (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))^[j.1] (embed u₁))
        ((twoSidedShift (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))^[j.1] (embed u₂)) 0
      rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, zero_add, Int.natAbs_zero,
        pow_zero, div_one, Prod.dist_eq] at hcoord
      have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
      have hj_fin : (⟨(j.1 : ℤ).toNat, by omega⟩ : Fin n) = j := Fin.ext (Int.toNat_natCast j.1)
      have hright : 2 * ε ≤ dist (embed u₁ (j.1 : ℤ)).2 (embed u₂ (j.1 : ℤ)).2 := by
        rw [Subtype.dist_eq, Real.dist_eq]; simp only [embed, dite_eq_left hcond, hj_fin]
        exact two_mul_eps_le_grid_dist hε hj
      change shiftWeightedDist ((twoSidedShift _)^[j.1] (embed u₁))
        ((twoSidedShift _)^[j.1] (embed u₂)) ≤ _ at hle
      linarith [le_max_of_le_right hright |>.trans hcoord]
  calc (((Q + 1) ^ (3 * n) : ℕ) : ℕ∞) = ((E.card : ℕ) : ℕ∞) := by
          congr 1; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin, ← pow_add]; congr 1; omega
    _ ≤ weightedSepMaxcard shiftExampleMetric shiftExampleMap shiftExampleFactor
          shiftExampleWeight n ε Set.univ := hsep.card_le_weightedSepMaxcard

/-- Lower bound `3 ≤ weightedMetricMeanDim` for `ShiftExampleSpace`. -/
theorem three_le_weightedMetricMeanDim_shiftExample :
    3 ≤ weightedMetricMeanDim shiftExampleMetric shiftExampleMap shiftExampleFactor
      shiftExampleWeight := by
  rw [weightedMetricMeanDim_eq_liminf_sep shiftExampleMetric shiftExampleMap shiftExampleFactor
    shiftExample_hd shiftExample_continuous.1 shiftExample_continuous.2 shiftExampleWeight]
  refine le_liminf_rate_div_neg_log _ 3 fun ε hε ↦ ?_
  let Q : ℕ := Nat.floor (1 / (2 * ε))
  have hcard_ge : ∀ n : ℕ, 1 ≤ n →
      ((((Q + 1) ^ 3) ^ n : ℕ) : ℕ∞) ≤
        weightedSepMaxcard shiftExampleMetric shiftExampleMap shiftExampleFactor
          shiftExampleWeight n ε Set.univ := fun n _ ↦ by
    rw [← pow_mul]; exact shiftExample_sep_card_ge hε.1 n
  rw [weightedSepRate_def]
  refine le_trans ?_
    (ofReal_log_le_expGrowthSup_of_pow_bound (pow_pos (Nat.succ_pos _) 3) hcard_ge)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

/-- Exact weighted metric mean dimension of `ShiftExampleSpace`:
`weightedMetricMeanDim = 3`. -/
theorem weightedMetricMeanDim_shiftExample_eq_three :
    weightedMetricMeanDim shiftExampleMetric shiftExampleMap shiftExampleFactor
      shiftExampleWeight = 3 :=
  le_antisymm weightedMetricMeanDim_shiftExample_le_three
    three_le_weightedMetricMeanDim_shiftExample

/-- The weighted metric mean dimension of `ShiftExampleSpace` is not equal to `4`. -/
theorem weightedMetricMeanDim_shiftExample_ne_four :
    weightedMetricMeanDim shiftExampleMetric shiftExampleMap shiftExampleFactor
      shiftExampleWeight ≠ 4 := by
  rw [weightedMetricMeanDim_shiftExample_eq_three]; norm_num

/-- Explicit Bowen-distance counterexample at `n = 1` and `ε = 1 / 4`:
two distinct points in the coordinate grid `{(0, 1/4), (0, 0)}` differing only at `m = 1` in the
second coordinate have weighted Bowen distance `1 / 8 < 1 / 4`. -/
theorem not_shiftExample_lowerBound_dist_ge :
    ∃ x y : ShiftExampleSpace 0,
      x ≠ y ∧
      (∀ m : ℤ, ((x m).1 : ℝ) ∈ ({0, 1 / 4, 2 / 4, 3 / 4, 1} : Set ℝ) ∧
        ((x m).2 : ℝ) ∈ ({0, 1 / 4, 2 / 4, 3 / 4, 1} : Set ℝ)) ∧
      (∀ m : ℤ, ((y m).1 : ℝ) ∈ ({0, 1 / 4, 2 / 4, 3 / 4, 1} : Set ℝ) ∧
        ((y m).2 : ℝ) ∈ ({0, 1 / 4, 2 / 4, 3 / 4, 1} : Set ℝ)) ∧
      weightedBowenDist shiftExampleMetric shiftExampleMap shiftExampleFactor
        shiftExampleWeight 1 x y = 1 / 8 ∧
      ¬ ((1 / 4 : ℝ) ≤ weightedBowenDist shiftExampleMetric shiftExampleMap shiftExampleFactor
        shiftExampleWeight 1 x y) := by
  let zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let qIcc : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let x : ShiftExampleSpace 0 := fun m ↦ if m = 1 then (zeroIcc, qIcc) else (zeroIcc, zeroIcc)
  let y : ShiftExampleSpace 0 := fun _ ↦ (zeroIcc, zeroIcc)
  have hne : x ≠ y := fun h ↦ by
    have h1 := congrArg (fun z : ShiftExampleSpace 0 ↦ ((z 1).2 : ℝ)) h
    simp [x, y, qIcc, zeroIcc] at h1
  have hdist_xy : shiftWeightedDist x y = 1 / 8 := by
    rw [shiftWeightedDist_def]
    have hsingle : (∑' m : ℤ, dist (x m) (y m) / (2 : ℝ) ^ m.natAbs) =
        dist (x 1) (y 1) / (2 : ℝ) ^ (1 : ℤ).natAbs :=
      tsum_eq_single (1 : ℤ) fun m hm ↦ by simp [x, y, hm]
    rw [hsingle, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    simp [x, y, zeroIcc, qIcc]; norm_num
  have hbowen_ge : (1 / 8 : ℝ) ≤ weightedBowenDist shiftExampleMetric shiftExampleMap
      shiftExampleFactor shiftExampleWeight 1 x y := by
    have h0 : 0 < weightedHorizon shiftExampleWeight 0 1 := by
      rw [shiftExample_horizon_zero]; exact Nat.one_pos
    have hle := dist_iterate_towerProj_le_weightedBowenDist shiftExampleMetric shiftExampleMap
      shiftExampleFactor (a := shiftExampleWeight) (n := 1) (i := 0) (j := 0) h0 x y
    rw [Function.iterate_zero_apply, towerProj_zero_apply] at hle
    change shiftWeightedDist x y ≤ _ at hle; linarith
  have hbowen_le : weightedBowenDist shiftExampleMetric shiftExampleMap shiftExampleFactor
      shiftExampleWeight 1 x y ≤ 1 / 8 := by
    rw [weightedBowenDist_le_iff _ _ _ (by norm_num)]
    intro i j hj
    rcases i with ⟨_ | _ | _, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, shiftExample_horizon_zero] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, Function.iterate_zero_apply, towerProj_zero_apply]
      change shiftWeightedDist x y ≤ 1 / 8; linarith
    · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, shiftExample_proj_one, shiftExample_proj_one]
      have hproj_eq : (fun m ↦ (x m).1) = (fun m ↦ (y m).1) := funext fun m ↦ by
        by_cases hm : m = 1 <;> simp [x, y, hm]
      change shiftWeightedDist ((twoSidedShift _)^[j] fun m ↦ (x m).1)
        ((twoSidedShift _)^[j] fun m ↦ (y m).1) ≤ 1 / 8
      rw [hproj_eq, shiftWeightedDist_self]; norm_num
    · omega
  refine ⟨x, y, hne, fun m ↦ ?_, fun _ ↦ ?_, le_antisymm hbowen_le hbowen_ge, by linarith⟩
  · by_cases hm : m = 1 <;> simp [x, hm, zeroIcc, qIcc]
  · simp [y, zeroIcc]

end ShiftExample

section IntendedDomainWitnesses

/-- Joint intended-domain witness for the weighted mean-dimension upper bound: packages the
weighted full-shift tower on `([0, 1]^2)^ℤ → [0, 1]^ℤ`, verifying compactness, metric-topology
compatibility, continuity, semiconjugacy, positive weights, nontrivial factor surjectivity without
injectivity, infinite Lebesgue covering dimension, `weightedMetricMeanDim = 3`, and
`weightedMeanDim ≤ 3` via `weightedMeanDim_le_weightedMetricMeanDim`. -/
theorem exists_thm1_intended_domain_witness :
    ∃ (m : ℕ) (X : Fin (m + 1) → Type) (instTop : ∀ i, TopologicalSpace (X i))
      (d : ∀ i, MetricSpace (X i)) (T : ∀ i, X i → X i)
      (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ),
      1 ≤ m ∧ (∀ i, @CompactSpace (X i) (instTop i)) ∧
      (∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) ∧
      (∀ i, @Continuous _ _ (instTop i) (instTop i) (T i)) ∧
      (∀ i, @Continuous _ _ (instTop i.castSucc) (instTop i.succ) (π i)) ∧
      (∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ)) ∧
      0 < a 0 ∧ (∀ i : Fin m, 0 ≤ a i.succ) ∧
      @Nontrivial (X 0) ∧ @Nontrivial (X (1 : Fin (m + 1))) ∧
      (∃ j : Fin m, Function.Surjective (π j) ∧ ¬ Function.Injective (π j)) ∧
      ¬ @HasFiniteCoveringDim (X 0) (instTop 0) ∧
      @weightedMetricMeanDim m X (instTop 0) d T π a = 3 ∧
      @weightedMeanDim m X instTop T π a ≤ 3 := by
  have hnt0 : Nontrivial (ShiftExampleSpace 0) :=
    ⟨⟨fun _ ↦ (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩),
      fun _ ↦ (⟨1, zero_le_one, le_rfl⟩, ⟨0, le_rfl, zero_le_one⟩), fun h ↦ by
        have h0 := congrArg (fun x : ShiftExampleSpace 0 ↦ ((x 0).1 : ℝ)) h; norm_num at h0⟩⟩
  have hnt1 : Nontrivial (ShiftExampleSpace 1) :=
    ⟨⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩, fun _ ↦ ⟨1, zero_le_one, le_rfl⟩, fun h ↦ by
      have h0 := congrArg (fun x : ShiftExampleSpace 1 ↦ (x 0 : ℝ)) h; norm_num at h0⟩⟩
  have hsurj : Function.Surjective (shiftExampleFactor 0) := fun y ↦
    ⟨fun m ↦ (y m, ⟨0, le_rfl, zero_le_one⟩), rfl⟩
  have hninj : ¬ Function.Injective (shiftExampleFactor 0) := fun hinj ↦ by
    let x₁ : ShiftExampleSpace 0 := fun _ ↦ (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)
    let x₂ : ShiftExampleSpace 0 := fun _ ↦ (⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩)
    have h0 := congrArg (fun x : ShiftExampleSpace 0 ↦ ((x 0).2 : ℝ))
      (hinj (show shiftExampleFactor 0 x₁ = shiftExampleFactor 0 x₂ from rfl))
    norm_num at h0
  have hinfdim : ¬ HasFiniteCoveringDim (ShiftExampleSpace 0) := by
    rintro ⟨k, hk⟩
    let emb : Set.Icc (0 : Fin (k + 1) → ℝ) 1 → ShiftExampleSpace 0 := fun u m ↦
      if hm : 0 ≤ m ∧ m < (k + 1 : ℤ) then
        (⟨u.1 ⟨m.toNat, by omega⟩, u.2.1 _, u.2.2 _⟩, ⟨0, le_rfl, zero_le_one⟩)
      else (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)
    have hemb_cont : Continuous emb := continuous_pi fun m ↦ by
      by_cases hm : 0 ≤ m ∧ m < (k + 1 : ℤ)
      · simp only [emb, dite_eq_left hm]
        exact Continuous.prodMk (((continuous_apply (⟨m.toNat, by omega⟩ : Fin (k + 1))).comp
          continuous_subtype_val).subtype_mk _) continuous_const
      · simp only [emb, dite_eq_right hm]; exact continuous_const
    have hemb_inj : Function.Injective emb := fun u₁ u₂ heq ↦ Subtype.ext <| funext fun j ↦ by
      have h := congrArg (fun x : ShiftExampleSpace 0 ↦ ((x (j.1 : ℤ)).1 : ℝ)) heq
      have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (k + 1 : ℤ) := ⟨by omega, by omega⟩
      have hj_fin : (⟨(j.1 : ℤ).toNat, by omega⟩ : Fin (k + 1)) = j :=
        Fin.ext (Int.toNat_natCast j.1)
      simpa only [emb, dite_eq_left hcond, hj_fin] using h
    have : CompactSpace (Set.Icc (0 : Fin (k + 1) → ℝ) 1) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    have : CompactSpace (ShiftExampleSpace 0) := shiftExample_compactSpace 0
    have : MetricSpace (ShiftExampleSpace 0) :=
      (shiftExampleMetric 0).replaceTopology (shiftExample_hd 0).symm
    exact not_hasCoveringDimLT_unitCube_pi (k + 1)
      ((hemb_cont.isClosedEmbedding hemb_inj).hasCoveringDimLE hk)
  have : ∀ i : Fin 2, CompactSpace (ShiftExampleSpace i) := shiftExample_compactSpace
  have hwmd_le : weightedMeanDim shiftExampleMap shiftExampleFactor shiftExampleWeight ≤ 3 :=
    (weightedMeanDim_le_weightedMetricMeanDim shiftExampleMetric shiftExample_hd
      shiftExample_continuous.1 shiftExample_continuous.2 shiftExample_semiconj
      shiftExample_weight_pos.1 shiftExample_weight_pos.2).trans_eq
      weightedMetricMeanDim_shiftExample_eq_three
  exact ⟨1, ShiftExampleSpace, instTopologicalSpaceShiftExampleSpace, shiftExampleMetric,
    shiftExampleMap, shiftExampleFactor, shiftExampleWeight, le_rfl, shiftExample_compactSpace,
    shiftExample_hd, shiftExample_continuous.1, shiftExample_continuous.2, shiftExample_semiconj,
    shiftExample_weight_pos.1, shiftExample_weight_pos.2, hnt0, hnt1, ⟨0, hsurj, hninj⟩,
    hinfdim, weightedMetricMeanDim_shiftExample_eq_three, hwmd_le⟩

end IntendedDomainWitnesses

end Papers.arxiv_2109_11786
