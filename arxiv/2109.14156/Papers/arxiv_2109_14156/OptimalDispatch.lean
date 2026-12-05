module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Weng, Yang Yu, "Labor-right
   Protecting Dispatch of Meal Delivery Platforms", arXiv:2109.14156 (v1),
   https://arxiv.org/abs/2109.14156. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14156.Defs

import Papers.arxiv_2109_14156.Stationary

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Dispatch without Restaurant Data (`M = ∞`)

Formalizes the optimal constant-rate dispatch algorithm, rider waiting-time monotonicity, and
global optimality over all admissible policies when no restaurant queue data is disclosed
($M = \infty$), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Threshold and utilization functions**: `excessDelay_strictMono_rho`, `excessDelay_strictAnti_d`,
  `excessDelay_algo1Threshold_le`, `algo1Threshold_le_iff`, `algo1Gamma_mem_Ioo`,
  `excessDelay_algo1Gamma_eq`, `le_algo1Gamma_iff`, `strictMono_algo1Gamma`.
- **Monotonicity of optimal rider waiting time**: `constantRateRiderWait_algo1Gamma_strictMono`,
  `algo1_h_strictMono`, `expectedRiderWait_algo1Gamma_strictMono`.
- **Global optimality**: `isDispatchPolicy_optimalDispatch`,
  `optimalDispatch_minimizes_constantRateRiderWait`, `optimalDispatch_const_optimality`,
  `optimalDispatch_spec`.
- **Source-errata witnesses**: `algo1LiteralWrong_infeasible_witness`,
  `optimalDispatch_strict_lt_witness`, `optimalDispatch_infeasible_nonpos`.

## Source correspondence

Corresponds to Section 4.1 (`main.tex:259-275`, Algorithm 1 `` and
Theorem 1 ``) and `appendix.tex:72-105`
(Lemma 4 `` and the proof of Theorem 1) of Weng–Yu (`arXiv:2109.14156v1`).

## Formalization Notes

Recorded in `README.md#formalization-notes` (`algo1LiteralWrong_infeasible_witness`,
`optimalDispatch_strict_lt_witness`, and `optimalDispatch_infeasible_nonpos`).
-/

public section

namespace Papers.arxiv_2109_14156

open scoped BigOperators

/-! ### 1. Properties of `excessDelay`, `algo1Threshold`, `algo1Gamma`, `constantRateRiderWait` -/

lemma excessDelay_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d : ℕ) :
    0 ≤ excessDelay ρ d := by
  rw [excessDelay_apply]
  exact div_nonneg (pow_nonneg hρ0 _) (sub_pos.mpr hρ1).le

lemma excessDelay_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d : ℕ) :
    0 < excessDelay ρ d := by
  rw [excessDelay_apply]
  exact div_pos (pow_pos hρ0 _) (sub_pos.mpr hρ1)

lemma excessDelay_zero_left (d : ℕ) : excessDelay 0 d = 0 := by
  rw [excessDelay_apply, zero_pow (Nat.succ_ne_zero d), zero_div]

lemma excessDelay_zero_right (ρ : ℝ) : excessDelay ρ 0 = ρ / (1 - ρ) := by
  rw [excessDelay_apply, zero_add, pow_one]

lemma excessDelay_inv_left {Λ : ℝ} (hΛ : 1 < Λ) : excessDelay (1 / Λ) 0 = 1 / (Λ - 1) := by
  rw [excessDelay_zero_right]
  have hΛ0 : Λ ≠ 0 := by linarith
  field_simp

lemma excessDelay_strictMono_rho {d : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hr₂ : r₂ < 1) : excessDelay r₁ d < excessDelay r₂ d := by
  rw [excessDelay_apply, excessDelay_apply]
  have hpow : r₁ ^ (d + 1) < r₂ ^ (d + 1) := pow_lt_pow_left₀ hr hr₁ (Nat.succ_ne_zero d)
  have hden2 : 0 < 1 - r₂ := by linarith
  have hden : 1 - r₂ < 1 - r₁ := by linarith
  exact div_lt_div₀ hpow hden.le (pow_pos (lt_of_le_of_lt hr₁ hr) _).le hden2

lemma excessDelay_mono_rho {d : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hr₂ : r₂ < 1) : excessDelay r₁ d ≤ excessDelay r₂ d := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · exact (excessDelay_strictMono_rho hr₁ hlt hr₂).le

lemma excessDelay_succ (ρ : ℝ) (d : ℕ) :
    excessDelay ρ (d + 1) = ρ * excessDelay ρ d := by
  rw [excessDelay_apply, excessDelay_apply, pow_succ', mul_div_assoc']

lemma excessDelay_strictAnti_d {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {d₁ d₂ : ℕ}
    (hd : d₁ < d₂) : excessDelay ρ d₂ < excessDelay ρ d₁ := by
  induction hd with
  | refl =>
    rw [excessDelay_succ]
    exact mul_lt_of_lt_one_left (excessDelay_pos hρ0 hρ1 d₁) hρ1
  | step _ ih =>
    rename_i m _
    calc excessDelay ρ (m + 1) = ρ * excessDelay ρ m := excessDelay_succ ρ m
      _ < 1 * excessDelay ρ m := mul_lt_mul_of_pos_right hρ1 (excessDelay_pos hρ0 hρ1 m)
      _ = excessDelay ρ m := one_mul _
      _ < excessDelay ρ d₁ := ih

lemma excessDelay_anti_d {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) : excessDelay ρ d₂ ≤ excessDelay ρ d₁ := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hρ0 with rfl | hpos
    · simp
    · exact (excessDelay_strictAnti_d hpos hρ1 hlt).le

lemma tendsto_excessDelay_atTop {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (excessDelay ρ) Filter.atTop (nhds 0) := by
  have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (ρ / (1 - ρ))
  rw [mul_zero] at hmul
  exact hmul.congr fun d ↦ by rw [excessDelay_apply, pow_succ']; ring

lemma continuousOn_excessDelay (d : ℕ) :
    ContinuousOn (fun r ↦ excessDelay r d) (Set.Iio 1) := by
  have hsub : ContinuousOn (fun r : ℝ ↦ r ^ (d + 1) / (1 - r)) (Set.Iio 1) :=
    (continuous_pow (d + 1)).continuousOn.div (continuous_const.sub continuous_id).continuousOn
      fun r (hr : r < 1) ↦ sub_ne_zero.mpr (ne_of_gt hr)
  exact hsub.congr fun r _ ↦ (excessDelay_apply r d).symm

lemma exists_lt_excessDelay (d : ℕ) (M : ℝ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, M < excessDelay r d := by
  let K : ℝ := max M 0 + 1
  have hK : 1 ≤ K := by linarith [le_max_right M 0]
  let δ : ℝ := 1 / (2 ^ (d + 2) * K)
  have h2pow : (4 : ℝ) ≤ 2 ^ (d + 2) := by
    have h4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ d + 2)
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hden_ge : 4 ≤ 2 ^ (d + 2) * K := by nlinarith
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden_ge
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, ?_⟩
  have hpow : (1 / 2 : ℝ) ^ (d + 1) < (1 - δ) ^ (d + 1) :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (Nat.succ_ne_zero d)
  have hcalc : M < (1 / 2 : ℝ) ^ (d + 1) / δ := by
    have hK_gt : M < K := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
    have heq : (1 / 2 : ℝ) ^ (d + 1) / δ = 2 * K := by
      dsimp only [δ]; rw [pow_succ (2 : ℝ) (d + 1), one_div_pow]; field_simp
    linarith
  rw [excessDelay_apply, show 1 - (1 - δ) = δ by ring]
  exact lt_of_lt_of_le hcalc (div_le_div_of_nonneg_right hpow.le hδ0.le)

lemma tendsto_excessDelay_nhdsWithin_one (d : ℕ) :
    Filter.Tendsto (fun r ↦ excessDelay r d) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨r₀, ⟨hr₀0, hr₀1⟩, hM⟩ := exists_lt_excessDelay d M
  filter_upwards [Ioo_mem_nhdsLT hr₀1] with r hr
  exact (lt_trans hM (excessDelay_strictMono_rho hr₀0.le hr.1 hr.2)).le

lemma exists_excessDelay_le {Tstar ρ : ℝ} (hT : 0 < Tstar) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ n : ℕ, excessDelay ρ n ≤ Tstar := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_excessDelay_atTop hρ0 hρ1).eventually (gt_mem_nhds hT))
  exact ⟨N, (hN N le_rfl).le⟩

lemma excessDelay_algo1Threshold_le {Tstar ρ : ℝ} (hT : 0 < Tstar) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : excessDelay ρ (algo1Threshold Tstar ρ) ≤ Tstar := by
  classical
  have hex := exists_excessDelay_le hT hρ0 hρ1
  rw [algo1Threshold_def]
  split_ifs
  exact Nat.find_spec hex

lemma lt_excessDelay_of_lt_algo1Threshold {Tstar ρ : ℝ} {k : ℕ}
    (hk : k < algo1Threshold Tstar ρ) : Tstar < excessDelay ρ k := by
  classical
  rw [algo1Threshold_def] at hk
  split_ifs at hk with h
  · exact lt_of_not_ge (Nat.find_min h hk)
  · exact absurd (Nat.not_lt_zero k) (not_not.mpr hk)

lemma algo1Threshold_le_iff {Tstar ρ : ℝ} (hT : 0 < Tstar) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (n : ℕ) : algo1Threshold Tstar ρ ≤ n ↔ excessDelay ρ n ≤ Tstar := by
  constructor
  · intro hn
    exact (excessDelay_anti_d hρ0 hρ1 hn).trans (excessDelay_algo1Threshold_le hT hρ0 hρ1)
  · intro hle
    by_contra hlt
    push Not at hlt
    exact absurd hle (not_le_of_gt (lt_excessDelay_of_lt_algo1Threshold hlt))

lemma algo1Threshold_eq_zero_iff {Tstar ρ : ℝ} (hT : 0 < Tstar) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : algo1Threshold Tstar ρ = 0 ↔ excessDelay ρ 0 ≤ Tstar := by
  rw [← Nat.le_zero, algo1Threshold_le_iff hT hρ0 hρ1 0]

lemma algo1Threshold_mono {Tstar r₁ r₂ : ℝ} (hT : 0 < Tstar) (hr₁ : 0 ≤ r₁)
    (hr : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    algo1Threshold Tstar r₁ ≤ algo1Threshold Tstar r₂ := by
  rw [algo1Threshold_le_iff hT hr₁ (lt_of_le_of_lt hr hr₂)]
  exact (excessDelay_mono_rho hr₁ hr hr₂).trans
    (excessDelay_algo1Threshold_le hT (hr₁.trans hr) hr₂)

private lemma exists_excessDelay_eq {Tstar : ℝ} (hT : 0 < Tstar) (n : ℕ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, excessDelay r n = Tstar := by
  obtain ⟨b, ⟨hb0, hb1⟩, hTb⟩ := exists_lt_excessDelay n Tstar
  have hcont : ContinuousOn (fun r ↦ excessDelay r n) (Set.Icc 0 b) :=
    (continuousOn_excessDelay n).mono fun r hr ↦ lt_of_le_of_lt hr.2 hb1
  have hmem : Tstar ∈ Set.Ioo (excessDelay 0 n) (excessDelay b n) := by
    rw [excessDelay_zero_left]
    exact ⟨hT, hTb⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo hb0.le hcont hmem
  exact ⟨r, ⟨hr_mem.1, hr_mem.2.trans hb1⟩, hr_eq⟩

private lemma algo1Gamma_eq_unique {Tstar rstar : ℝ} (hrstar : rstar ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (heq : excessDelay rstar n = Tstar) : algo1Gamma Tstar n = rstar := by
  have hset : { r : ℝ | r ∈ Set.Ioo 0 1 ∧ excessDelay r n ≤ Tstar } = Set.Ioc 0 rstar := by
    ext r
    constructor
    · rintro ⟨hr, hle⟩
      refine ⟨hr.1, ?_⟩
      by_contra hlt
      push Not at hlt
      have hgt := excessDelay_strictMono_rho (d := n) hrstar.1.le hlt hr.2
      linarith
    · rintro ⟨hr0, hrr⟩
      refine ⟨⟨hr0, lt_of_le_of_lt hrr hrstar.2⟩, ?_⟩
      rw [← heq]
      exact excessDelay_mono_rho hr0.le hrr hrstar.2
  rw [algo1Gamma_def, hset]
  exact csSup_Ioc hrstar.1

lemma algo1Gamma_mem_Ioo {Tstar : ℝ} (hT : 0 < Tstar) (n : ℕ) :
    algo1Gamma Tstar n ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨rstar, hrstar, heq⟩ := exists_excessDelay_eq hT n
  rwa [algo1Gamma_eq_unique hrstar n heq]

lemma excessDelay_algo1Gamma_eq {Tstar : ℝ} (hT : 0 < Tstar) (n : ℕ) :
    excessDelay (algo1Gamma Tstar n) n = Tstar := by
  obtain ⟨rstar, hrstar, heq⟩ := exists_excessDelay_eq hT n
  rwa [algo1Gamma_eq_unique hrstar n heq]

lemma le_algo1Gamma_iff {Tstar : ℝ} (hT : 0 < Tstar) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    excessDelay r n ≤ Tstar ↔ r ≤ algo1Gamma Tstar n := by
  have hγ := algo1Gamma_mem_Ioo hT n
  have heq := excessDelay_algo1Gamma_eq hT n
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hgt := excessDelay_strictMono_rho (d := n) hγ.1.le hlt hr.2
    linarith
  · intro hle
    rw [← heq]
    exact excessDelay_mono_rho hr.1.le hle hγ.2

lemma lt_algo1Gamma_iff {Tstar : ℝ} (hT : 0 < Tstar) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    excessDelay r n < Tstar ↔ r < algo1Gamma Tstar n := by
  have hγ := algo1Gamma_mem_Ioo hT n
  have heq := excessDelay_algo1Gamma_eq hT n
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hge := excessDelay_mono_rho (d := n) hγ.1.le hle hr.2
    linarith
  · intro hlt
    rw [← heq]
    exact excessDelay_strictMono_rho hr.1.le hlt hγ.2

lemma strictMono_algo1Gamma {Tstar : ℝ} (hT : 0 < Tstar) :
    StrictMono (algo1Gamma Tstar) := by
  intro n₁ n₂ hn
  have hγ₁ := algo1Gamma_mem_Ioo hT n₁
  have hlt : excessDelay (algo1Gamma Tstar n₁) n₂ < Tstar := by
    calc excessDelay (algo1Gamma Tstar n₁) n₂
        < excessDelay (algo1Gamma Tstar n₁) n₁ := excessDelay_strictAnti_d hγ₁.1 hγ₁.2 hn
      _ = Tstar := excessDelay_algo1Gamma_eq hT n₁
  exact (lt_algo1Gamma_iff hT n₂ hγ₁).mp hlt

lemma inv_algo1Gamma_gt_one {Tstar : ℝ} (hT : 0 < Tstar) (n : ℕ) :
    1 < 1 / algo1Gamma Tstar n :=
  one_lt_one_div (algo1Gamma_mem_Ioo hT n).1 (algo1Gamma_mem_Ioo hT n).2

lemma inv_algo1Gamma_le_of_le {Tstar ρ : ℝ} (hT : 0 < Tstar)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : algo1Threshold Tstar ρ ≤ n) :
    1 / algo1Gamma Tstar n ≤ 1 / ρ := by
  have hle : excessDelay ρ n ≤ Tstar := (algo1Threshold_le_iff hT hρ.1.le hρ.2 n).mp hn
  exact one_div_le_one_div_of_le hρ.1 ((le_algo1Gamma_iff hT n hρ).mp hle)

private lemma one_sub_mul_geom_sum_succ (ρ : ℝ) (d : ℕ) :
    (1 - ρ) * ∑ k ∈ Finset.range d, ρ ^ (k + 1) = ρ - ρ ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma constantRateRiderWait_eq_sum {ρ : ℝ} (hρ : ρ ≠ 1) (d : ℕ) :
    constantRateRiderWait ρ d = (d : ℝ) - ∑ k ∈ Finset.range d, ρ ^ (k + 1) := by
  rw [constantRateRiderWait_apply]
  have hden : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [← one_sub_mul_geom_sum_succ ρ d, mul_div_cancel_left₀ _ hden]

lemma constantRateRiderWait_zero_right {ρ : ℝ} (hρ : ρ ≠ 1) :
    constantRateRiderWait ρ 0 = 0 := by
  rw [constantRateRiderWait_eq_sum hρ 0]; simp

lemma constantRateRiderWait_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d : ℕ) :
    0 ≤ constantRateRiderWait ρ d := by
  rw [constantRateRiderWait_eq_sum hρ1.ne d]
  have hsum : ∑ k ∈ Finset.range d, ρ ^ (k + 1) ≤ d :=
    (Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hρ0 hρ1.le).trans (by simp)
  linarith

lemma constantRateRiderWait_strictAntiOn {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun r ↦ constantRateRiderWait r d) (Set.Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  rw [constantRateRiderWait_eq_sum hr₁.2.ne d, constantRateRiderWait_eq_sum hr₂.2.ne d]
  have hsum : ∑ k ∈ Finset.range d, r₁ ^ (k + 1) < ∑ k ∈ Finset.range d, r₂ ^ (k + 1) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      fun k _ ↦ pow_lt_pow_left₀ hlt hr₁.1 (Nat.succ_ne_zero k)
  linarith

lemma constantRateRiderWait_antitoneOn (d : ℕ) :
    AntitoneOn (fun r ↦ constantRateRiderWait r d) (Set.Ico 0 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro r₁ hr₁ r₂ hr₂ _
    dsimp only
    rw [constantRateRiderWait_zero_right hr₁.2.ne, constantRateRiderWait_zero_right hr₂.2.ne]
  · exact (constantRateRiderWait_strictAntiOn hd).antitoneOn

/-! ### 2. Monotonicity Lemma (``) -/

private noncomputable def algo1G (Tstar ρ : ℝ) : ℝ :=
  (Real.log Tstar + Real.log (1 - ρ)) / Real.log ρ - ρ / (1 - ρ) - 1

private noncomputable def algo1GDeriv (Tstar ρ : ℝ) : ℝ :=
  -1 / ((1 - ρ) * Real.log ρ) -
    (Real.log Tstar + Real.log (1 - ρ)) / (ρ * (Real.log ρ) ^ 2) - 1 / (1 - ρ) ^ 2

private noncomputable def algo1G1 (ρ : ℝ) : ℝ :=
  -1 / ((1 - ρ) * Real.log ρ) - 1 / (ρ * Real.log ρ) - 1 / (1 - ρ) ^ 2

private noncomputable def algo1G2 (ρ : ℝ) : ℝ := -ρ + ρ * Real.log ρ + 1

private lemma algo1G2_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < algo1G2 ρ := by
  have hlog_cont : ContinuousOn Real.log (Set.Icc ρ 1) :=
    Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le hρ0 ht.1)
  have hcont : ContinuousOn algo1G2 (Set.Icc ρ 1) :=
    ((continuousOn_id.neg).add (continuousOn_id.mul hlog_cont)).add continuousOn_const
  have hderiv : ∀ t ∈ Set.Ioo ρ 1, HasDerivAt algo1G2 (Real.log t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans hρ0 ht.1)
    have hfn : (-id + id * Real.log + fun _ : ℝ ↦ (1 : ℝ)) = algo1G2 :=
      funext fun x ↦ by simp [algo1G2]
    have hfull := ((hasDerivAt_id t).neg.add
      ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0))).add (hasDerivAt_const t 1)
    rw [hfn] at hfull
    convert hfull using 1
    simp [mul_inv_cancel₀ ht0]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope algo1G2 Real.log hρ1 hcont hderiv
  have hlogc : Real.log c < 0 := Real.log_neg (lt_trans hρ0 hc_mem.1) hc_mem.2
  have hG1 : algo1G2 1 = 0 := by simp [algo1G2]
  rw [hG1, zero_sub] at hc_eq
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hneg : -algo1G2 ρ / (1 - ρ) < 0 := hc_eq ▸ hlogc
  have hnum : -algo1G2 ρ < 0 :=
    ((div_neg_iff.mp hneg).resolve_left fun h ↦ absurd h.2 hden.not_gt).1
  linarith

private lemma algo1G1_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < algo1G1 ρ := by
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hsub_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden_pos : 0 < -(1 - ρ) ^ 2 * ρ * Real.log ρ := by
    have h1 : 0 < (1 - ρ) ^ 2 * ρ := mul_pos (sq_pos_of_pos hsub_pos) hρ0
    nlinarith
  have hρ_ne : ρ ≠ 0 := hρ0.ne'
  have hsub_ne : 1 - ρ ≠ 0 := hsub_pos.ne'
  have hlog_ne : Real.log ρ ≠ 0 := hlog_neg.ne
  have hid : algo1G1 ρ = algo1G2 ρ / (-(1 - ρ) ^ 2 * ρ * Real.log ρ) := by
    simp only [algo1G1, algo1G2]; field_simp; ring
  rw [hid]
  exact div_pos (algo1G2_pos hρ0 hρ1) hden_pos

private lemma hasDerivAt_algo1G (Tstar : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (algo1G Tstar) (algo1GDeriv Tstar ρ) ρ := by
  have hsub_ne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have hρ_ne : ρ ≠ 0 := hρ0.ne'
  have hlog_ne : Real.log ρ ≠ 0 := (Real.log_neg hρ0 hρ1).ne
  have h1 : HasDerivAt (fun t ↦ 1 - t) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub 1
  have hlog1 : HasDerivAt (fun t ↦ Real.log Tstar + Real.log (1 - t)) (-1 * (1 - ρ)⁻¹) ρ :=
    (hasDerivAt_const_add_iff (Real.log Tstar)).mpr (h1.log hsub_ne)
  have hq1 : HasDerivAt (fun t ↦ (Real.log Tstar + Real.log (1 - t)) / Real.log t)
      ((-1 * (1 - ρ)⁻¹ * Real.log ρ -
        (Real.log Tstar + Real.log (1 - ρ)) * ρ⁻¹) / (Real.log ρ) ^ 2) ρ :=
    hlog1.div (Real.hasDerivAt_log hρ_ne) hlog_ne
  have hq2 : HasDerivAt (fun t ↦ t / (1 - t)) ((1 * (1 - ρ) - ρ * (-1)) / (1 - ρ) ^ 2) ρ :=
    (hasDerivAt_id ρ).div h1 hsub_ne
  have hfull : HasDerivAt (algo1G Tstar)
      (((-1 * (1 - ρ)⁻¹ * Real.log ρ -
          (Real.log Tstar + Real.log (1 - ρ)) * ρ⁻¹) / (Real.log ρ) ^ 2) -
        ((1 * (1 - ρ) - ρ * (-1)) / (1 - ρ) ^ 2)) ρ :=
    (hasDerivAt_sub_const_iff 1).mpr (hq1.sub hq2)
  convert hfull using 1
  simp only [algo1GDeriv]; field_simp; ring

private lemma algo1GDeriv_pos_of_le {Tstar ρ : ℝ} (hT : 0 < Tstar) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hdelay : Tstar ≤ excessDelay ρ 0) : 0 < algo1GDeriv Tstar ρ := by
  have hsub_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hmul_le : Tstar * (1 - ρ) ≤ ρ := by
    rw [excessDelay_zero_right] at hdelay
    exact (le_div_iff₀ hsub_pos).mp hdelay
  have hlog_le : Real.log Tstar + Real.log (1 - ρ) ≤ Real.log ρ := by
    rw [← Real.log_mul hT.ne' hsub_pos.ne']
    exact Real.log_le_log (mul_pos hT hsub_pos) hmul_le
  have hden_pos : 0 < ρ * (Real.log ρ) ^ 2 :=
    mul_pos hρ0 (sq_pos_of_ne_zero (Real.log_neg hρ0 hρ1).ne)
  have hfrac_le :
      (Real.log Tstar + Real.log (1 - ρ)) / (ρ * (Real.log ρ) ^ 2) ≤ 1 / (ρ * Real.log ρ) := by
    calc (Real.log Tstar + Real.log (1 - ρ)) / (ρ * (Real.log ρ) ^ 2)
        ≤ Real.log ρ / (ρ * (Real.log ρ) ^ 2) := div_le_div_of_nonneg_right hlog_le hden_pos.le
      _ = 1 / (ρ * Real.log ρ) := by
        have hlog_ne : Real.log ρ ≠ 0 := (Real.log_neg hρ0 hρ1).ne
        have hρ_ne : ρ ≠ 0 := hρ0.ne'
        field_simp
  have hG1_le : algo1G1 ρ ≤ algo1GDeriv Tstar ρ := by
    simp only [algo1G1, algo1GDeriv]; linarith
  exact lt_of_lt_of_le (algo1G1_pos hρ0 hρ1) hG1_le

private lemma algo1G_strictMonoOn {Tstar : ℝ} (hT : 0 < Tstar) :
    StrictMonoOn (algo1G Tstar) (Set.Ico (algo1Gamma Tstar 1) 1) := by
  intro x hx y hy hxy
  have hγ1 : algo1Gamma Tstar 1 ∈ Set.Ioo (0 : ℝ) 1 := algo1Gamma_mem_Ioo hT 1
  have hcont : ContinuousOn (algo1G Tstar) (Set.Icc x y) := fun t ht ↦
    (hasDerivAt_algo1G Tstar (lt_of_lt_of_le hγ1.1 (hx.1.trans ht.1))
      (lt_of_le_of_lt ht.2 hy.2)).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (algo1G Tstar) (algo1GDeriv Tstar t) t :=
    fun t ht ↦ hasDerivAt_algo1G Tstar (lt_trans (lt_of_lt_of_le hγ1.1 hx.1) ht.1)
      (lt_trans ht.2 hy.2)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (algo1G Tstar) (algo1GDeriv Tstar)
    hxy hcont hderiv
  have hc0 : 0 < c := lt_trans (lt_of_lt_of_le hγ1.1 hx.1) hc_mem.1
  have hc1 : c < 1 := lt_trans hc_mem.2 hy.2
  have hdelay : Tstar ≤ excessDelay c 0 := by
    have h1 : Tstar = excessDelay (algo1Gamma Tstar 1) 1 := (excessDelay_algo1Gamma_eq hT 1).symm
    have h2 : excessDelay (algo1Gamma Tstar 1) 1 ≤ excessDelay c 1 :=
      excessDelay_mono_rho hγ1.1.le (hx.1.trans hc_mem.1.le) hc1
    have h3 : excessDelay c 1 < excessDelay c 0 :=
      excessDelay_strictAnti_d hc0 hc1 Nat.zero_lt_one
    linarith
  have hslope : 0 < (algo1G Tstar y - algo1G Tstar x) / (y - x) :=
    hc_eq ▸ algo1GDeriv_pos_of_le hT hc0 hc1 hdelay
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hnum : 0 < algo1G Tstar y - algo1G Tstar x :=
    (div_pos_iff.mp hslope).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hyx.not_gt)
  linarith

private lemma constantRateRiderWait_algo1Gamma_eq {Tstar : ℝ} (hT : 0 < Tstar) (d : ℕ) :
    constantRateRiderWait (algo1Gamma Tstar d) d =
      algo1G Tstar (algo1Gamma Tstar d) + Tstar := by
  set γ := algo1Gamma Tstar d
  have hγ := algo1Gamma_mem_Ioo hT d
  have heq : excessDelay γ d = Tstar := excessDelay_algo1Gamma_eq hT d
  have hsub_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hpow_eq : γ ^ (d + 1) = Tstar * (1 - γ) := by
    rw [excessDelay_apply] at heq; exact (div_eq_iff hsub_pos.ne').mp heq
  have hlog_eq : ((d : ℝ) + 1) * Real.log γ = Real.log Tstar + Real.log (1 - γ) := by
    rw [← Real.log_mul hT.ne' hsub_pos.ne', ← hpow_eq, Real.log_pow, Nat.cast_add, Nat.cast_one]
  have hdiv_eq : (Real.log Tstar + Real.log (1 - γ)) / Real.log γ = (d : ℝ) + 1 := by
    rw [← hlog_eq, mul_div_cancel_right₀ _ (Real.log_neg hγ.1 hγ.2).ne]
  rw [constantRateRiderWait_apply, algo1G, hdiv_eq, ← heq, excessDelay_apply]; ring

/-- For any positive patience `Tstar > 0`, the rider waiting time `constantRateRiderWait`
evaluated at `algo1Gamma Tstar d` is strictly increasing in the buffer length `d` for `d ≥ 1`. -/
theorem constantRateRiderWait_algo1Gamma_strictMono {Tstar : ℝ} (hT : 0 < Tstar)
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd : d₁ < d₂) :
    constantRateRiderWait (algo1Gamma Tstar d₁) d₁ <
      constantRateRiderWait (algo1Gamma Tstar d₂) d₂ := by
  have hγ₁ : algo1Gamma Tstar 1 ≤ algo1Gamma Tstar d₁ := (strictMono_algo1Gamma hT).monotone hd₁
  have hmem₁ : algo1Gamma Tstar d₁ ∈ Set.Ico (algo1Gamma Tstar 1) 1 :=
    ⟨hγ₁, (algo1Gamma_mem_Ioo hT d₁).2⟩
  have hmem₂ : algo1Gamma Tstar d₂ ∈ Set.Ico (algo1Gamma Tstar 1) 1 :=
    ⟨hγ₁.trans ((strictMono_algo1Gamma hT hd).le), (algo1Gamma_mem_Ioo hT d₂).2⟩
  have hG := algo1G_strictMonoOn hT hmem₁ hmem₂ (strictMono_algo1Gamma hT hd)
  rw [constantRateRiderWait_algo1Gamma_eq hT d₁, constantRateRiderWait_algo1Gamma_eq hT d₂]
  linarith

/-- For `Tstar > 0`, `constantRateRiderWait (algo1Gamma Tstar d) d` is strictly increasing for all
`d ≥ max 1 (algo1Threshold Tstar (1 / Λ))`. -/
theorem algo1_h_strictMono {Tstar Λ : ℝ} (hT : 0 < Tstar)
    {d₁ d₂ : ℕ} (hd₁ : max 1 (algo1Threshold Tstar (1 / Λ)) ≤ d₁) (hd : d₁ < d₂) :
    constantRateRiderWait (algo1Gamma Tstar d₁) d₁ <
      constantRateRiderWait (algo1Gamma Tstar d₂) d₂ :=
  constantRateRiderWait_algo1Gamma_strictMono hT ((le_max_left 1 _).trans hd₁) hd

/-! ### 3. Closed-Form Optimality of `optimalDispatch` -/

lemma optimalDispatch_fst_eq {Tstar Λ : ℝ} (hT : 0 < Tstar) (hΛ : 1 < Λ) :
    (optimalDispatch Tstar Λ).1 = algo1Threshold Tstar (1 / Λ) := by
  rw [optimalDispatch_def]
  have hρ0 : 0 ≤ 1 / Λ := by positivity
  have hρ1 : 1 / Λ < 1 := (div_lt_one (by linarith)).mpr hΛ
  split_ifs with h
  · symm; rwa [algo1Threshold_eq_zero_iff hT hρ0 hρ1, excessDelay_inv_left hΛ]
  · rfl

lemma optimalDispatch_snd_gt_one {Tstar Λ : ℝ} (hT : 0 < Tstar) (hΛ : 1 < Λ) :
    1 < (optimalDispatch Tstar Λ).2 := by
  rw [optimalDispatch_def]; split_ifs
  · exact hΛ
  · exact inv_algo1Gamma_gt_one hT _

lemma optimalDispatch_snd_le {Tstar Λ : ℝ} (hT : 0 < Tstar) (hΛ : 1 < Λ) :
    (optimalDispatch Tstar Λ).2 ≤ Λ := by
  rw [optimalDispatch_def]; split_ifs
  · exact le_rfl
  · have hρ : 1 / Λ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by linarith)).mpr hΛ⟩
    simpa only [one_div_one_div] using inv_algo1Gamma_le_of_le hT hρ le_rfl

/-- For `1 < μ`, `1 < Λ`, and `0 < Tstar`, the constant-rate policy at `(optimalDispatch Tstar Λ).2`
is an admissible dispatch policy `IsDispatchPolicy μ Λ`. -/
theorem isDispatchPolicy_optimalDispatch {μ Λ Tstar : ℝ} (hμ : 1 < μ) (hΛ : 1 < Λ)
    (hT : 0 < Tstar) :
    IsDispatchPolicy μ Λ (fun _ ↦ (optimalDispatch Tstar Λ).2) := by
  have hgt := optimalDispatch_snd_gt_one hT hΛ
  have hle := optimalDispatch_snd_le hT hΛ
  have hρ0 : 0 ≤ 1 / (optimalDispatch Tstar Λ).2 := by positivity
  have hρ1 : 1 / (optimalDispatch Tstar Λ).2 < 1 := (div_lt_one (by linarith)).mpr hgt
  have hsum : Summable (stationaryTailTerm (fun _ ↦ (optimalDispatch Tstar Λ).2)) := by
    refine ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
      (1 / (optimalDispatch Tstar Λ).2)).congr fun k ↦ ?_
    rw [stationaryTailTerm_def, Finset.prod_const, Nat.card_Icc]
    have hk : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hk, pow_succ']
  rw [isDispatchPolicy_iff, isStableDispatch_iff]
  exact ⟨⟨hμ, hΛ, hgt, fun _ _ ↦ by linarith, hsum⟩, fun _ ↦ hle⟩

/-- The parameters `(d, λ₀) = optimalDispatch Tstar Λ` satisfy the excess-delay bound
`excessDelay (1 / λ₀) d ≤ Tstar`. -/
theorem optimalDispatch_excessDelay_le {Tstar Λ : ℝ} (hT : 0 < Tstar) (hΛ : 1 < Λ) :
    excessDelay (1 / (optimalDispatch Tstar Λ).2) (optimalDispatch Tstar Λ).1 ≤ Tstar := by
  rw [optimalDispatch_def]; split_ifs with h
  · simpa only [excessDelay_inv_left hΛ] using h
  · simp only [one_div_one_div]; exact (excessDelay_algo1Gamma_eq hT _).le

/-- Whenever `Tstar ≤ 1 / (Λ - 1)`, `optimalDispatch Tstar Λ` achieves exact excess delay `Tstar`.
-/
theorem optimalDispatch_excessDelay_eq {Tstar Λ : ℝ} (hT : 0 < Tstar) (hΛ : 1 < Λ)
    (hguard : Tstar ≤ 1 / (Λ - 1)) :
    excessDelay (1 / (optimalDispatch Tstar Λ).2) (optimalDispatch Tstar Λ).1 = Tstar := by
  rw [optimalDispatch_def]; split_ifs with h
  · rw [excessDelay_inv_left hΛ]; exact le_antisymm h hguard
  · simp only [one_div_one_div]; exact excessDelay_algo1Gamma_eq hT _

/-- `optimalDispatch Tstar Λ` achieves exact excess delay `Tstar` if and only if
`Tstar ≤ 1 / (Λ - 1)`. -/
theorem optimalDispatch_excessDelay_eq_iff {Tstar Λ : ℝ} (hT : 0 < Tstar) (hΛ : 1 < Λ) :
    excessDelay (1 / (optimalDispatch Tstar Λ).2) (optimalDispatch Tstar Λ).1 = Tstar ↔
      Tstar ≤ 1 / (Λ - 1) := by
  refine ⟨fun heq ↦ ?_, optimalDispatch_excessDelay_eq hT hΛ⟩
  by_contra hlt; push Not at hlt
  rw [optimalDispatch_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
    excessDelay_inv_left hΛ] at heq
  linarith

/-- Among all constant-rate parameters `1 < lam₀ ≤ Λ` and `d : ℕ` satisfying
`excessDelay (1 / lam₀) d ≤ Tstar`, `optimalDispatch Tstar Λ` minimizes `constantRateRiderWait`. -/
theorem optimalDispatch_minimizes_constantRateRiderWait {Tstar Λ : ℝ} (hT : 0 < Tstar)
    (hΛ : 1 < Λ) {lam₀ : ℝ} {d : ℕ} (hlam_gt : 1 < lam₀) (hlam_le : lam₀ ≤ Λ)
    (hfeas : excessDelay (1 / lam₀) d ≤ Tstar) :
    constantRateRiderWait (1 / (optimalDispatch Tstar Λ).2) (optimalDispatch Tstar Λ).1 ≤
      constantRateRiderWait (1 / lam₀) d := by
  have hρ0 : 0 ≤ 1 / lam₀ := by positivity
  have hρ1 : 1 / lam₀ < 1 := (div_lt_one (by linarith)).mpr hlam_gt
  by_cases hbranch : 1 / (Λ - 1) ≤ Tstar
  · rw [optimalDispatch_def, ite_eq_left_iff.mpr fun h ↦ absurd hbranch h]
    rw [constantRateRiderWait_zero_right ((div_lt_one (by linarith)).mpr hΛ).ne]
    exact constantRateRiderWait_nonneg hρ0 hρ1 d
  · have hguard : Tstar < 1 / (Λ - 1) := lt_of_not_ge hbranch
    have hρΛ : 1 / Λ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by linarith)).mpr hΛ⟩
    set d_opt := algo1Threshold Tstar (1 / Λ)
    have hd_pos : 1 ≤ d_opt := by
      by_contra h0
      have hle0 := (algo1Threshold_eq_zero_iff hT hρΛ.1.le hρΛ.2).mp (by omega)
      rw [excessDelay_inv_left hΛ] at hle0
      linarith
    have hρ_ge : 1 / Λ ≤ 1 / lam₀ := one_div_le_one_div_of_le (by linarith) hlam_le
    have hd_le : d_opt ≤ d := (algo1Threshold_le_iff hT hρΛ.1.le hρΛ.2 d).mpr
      ((excessDelay_mono_rho hρΛ.1.le hρ_ge hρ1).trans hfeas)
    have hγ_ge : 1 / lam₀ ≤ algo1Gamma Tstar d :=
      (le_algo1Gamma_iff hT d ⟨by positivity, hρ1⟩).mp hfeas
    have hγ_mem := algo1Gamma_mem_Ioo hT d
    have hwait_ant := constantRateRiderWait_antitoneOn d ⟨hρ0, hρ1⟩ ⟨hγ_mem.1.le, hγ_mem.2⟩ hγ_ge
    have hopt_eq : (optimalDispatch Tstar Λ).1 = d_opt ∧
        1 / (optimalDispatch Tstar Λ).2 = algo1Gamma Tstar d_opt := by
      rw [optimalDispatch_def, ite_eq_right_iff.mpr fun h ↦ absurd h hbranch]
      exact ⟨rfl, one_div_one_div _⟩
    rw [hopt_eq.1, hopt_eq.2]
    rcases eq_or_lt_of_le hd_le with rfl | hlt
    · exact hwait_ant
    · exact (algo1_h_strictMono hT (max_le hd_pos le_rfl) hlt).le.trans hwait_ant

/-- Combined closed-form admissibility, feasibility, tight-delay regime, and rider-wait optimality
of `optimalDispatch Tstar Λ`. -/
theorem optimalDispatch_const_optimality {μ Λ Tstar : ℝ} (hμ : 1 < μ) (hΛ : 1 < Λ)
    (hT : 0 < Tstar) :
    let opt := optimalDispatch Tstar Λ
    IsDispatchPolicy μ Λ (fun _ ↦ opt.2) ∧
      excessDelay (1 / opt.2) opt.1 ≤ Tstar ∧
      (Tstar ≤ 1 / (Λ - 1) → excessDelay (1 / opt.2) opt.1 = Tstar) ∧
      ∀ (lam₀ : ℝ) (d : ℕ), 1 < lam₀ → lam₀ ≤ Λ → excessDelay (1 / lam₀) d ≤ Tstar →
        constantRateRiderWait (1 / opt.2) opt.1 ≤ constantRateRiderWait (1 / lam₀) d :=
  ⟨isDispatchPolicy_optimalDispatch hμ hΛ hT,
    optimalDispatch_excessDelay_le hT hΛ,
    fun h ↦ optimalDispatch_excessDelay_eq hT hΛ h,
    fun _ _ h1 h2 h3 ↦ optimalDispatch_minimizes_constantRateRiderWait hT hΛ h1 h2 h3⟩

/-! ### 4. Monotonicity on `expectedRiderWait`, Global Optimality, and Errata Witnesses -/

/-- For `M = ∞` and fixed `μ > 1`, `Tstar > 0`, the expected rider waiting time
`expectedRiderWait μ (fun _ ↦ 1 / algo1Gamma Tstar d) ⊤ d` is strictly increasing for
`d ≥ max 1 (algo1Threshold Tstar (1 / Λ))`. -/
theorem expectedRiderWait_algo1Gamma_strictMono {μ Λ Tstar : ℝ} (hμ : 1 < μ)
    (hT : 0 < Tstar) {d₁ d₂ : ℕ} (hd₁ : max 1 (algo1Threshold Tstar (1 / Λ)) ≤ d₁)
    (hlt : d₁ < d₂) :
    expectedRiderWait μ (fun _ ↦ 1 / algo1Gamma Tstar d₁) ⊤ d₁ <
      expectedRiderWait μ (fun _ ↦ 1 / algo1Gamma Tstar d₂) ⊤ d₂ := by
  have h1 := algo1Gamma_mem_Ioo hT d₁
  have h2 := algo1Gamma_mem_Ioo hT d₂
  have hgt₁ : 1 < 1 / algo1Gamma Tstar d₁ := (one_lt_div h1.1).mpr h1.2
  have hgt₂ : 1 < 1 / algo1Gamma Tstar d₂ := (one_lt_div h2.1).mpr h2.2
  rw [expectedRiderWait_top_eq_constantRate hμ hgt₁ d₁,
    expectedRiderWait_top_eq_constantRate hμ hgt₂ d₂, one_div_one_div, one_div_one_div]
  exact algo1_h_strictMono hT hd₁ hlt

/-- For `M = ∞`, `optimalDispatch Tstar Λ` produces an admissible constant-rate policy satisfying
the order waiting-time constraint (with equality whenever `Tstar ≤ 1 / (Λ - 1)`) and minimizing
`expectedRiderWait` over all admissible policies. -/
theorem optimalDispatch_spec {μ Λ Tstar : ℝ} (hμ : 1 < μ) (hΛ : 1 < Λ) (hT : 0 < Tstar) :
    let d_opt := (optimalDispatch Tstar Λ).1
    let lam_opt := (optimalDispatch Tstar Λ).2
    let lam_const : ℕ → ℝ := fun _ ↦ lam_opt
    IsDispatchPolicy μ Λ lam_const ∧
      IsWaitFeasible μ Tstar lam_const ⊤ d_opt ∧
      (Tstar ≤ 1 / (Λ - 1) ↔
        expectedOrderWait μ lam_const ⊤ d_opt = ENNReal.ofReal (1 / (μ - 1) + Tstar)) ∧
      ∀ (d : ℕ) (lam : ℕ → ℝ), IsDispatchPolicy μ Λ lam →
        IsWaitFeasible μ Tstar lam ⊤ d →
        expectedRiderWait μ lam_const ⊤ d_opt ≤ expectedRiderWait μ lam ⊤ d := by
  dsimp only
  have hpol := isDispatchPolicy_optimalDispatch hμ hΛ hT
  have hgt := optimalDispatch_snd_gt_one hT hΛ
  refine ⟨hpol, ?_, ?_, ?_⟩
  · rw [isWaitFeasible_top_iff hμ hgt]
    exact optimalDispatch_excessDelay_le hT hΛ
  · constructor
    · intro hguard
      rw [expectedOrderWait_top_eq_excessDelay hμ hgt, optimalDispatch_excessDelay_eq hT hΛ hguard]
    · intro heq
      rw [expectedOrderWait_top_eq_excessDelay hμ hgt] at heq
      have hμ1 : 0 < 1 / (μ - 1) := one_div_pos.mpr (sub_pos.mpr hμ)
      have hex0 : 0 ≤ excessDelay (1 / (optimalDispatch Tstar Λ).2) (optimalDispatch Tstar Λ).1 :=
        excessDelay_nonneg (by positivity) ((div_lt_one (by linarith)).mpr hgt) _
      have heq_real :
          1 / (μ - 1) + excessDelay (1 / (optimalDispatch Tstar Λ).2) (optimalDispatch Tstar Λ).1 =
            1 / (μ - 1) + Tstar :=
        (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).mp heq
      exact (optimalDispatch_excessDelay_eq_iff hT hΛ).mp (by linarith)
  · intro d lam hlam hfeas
    rw [isDispatchPolicy_iff, isStableDispatch_iff] at hlam
    have hlam0 := hlam.1.2.2.1
    rw [isWaitFeasible_top_iff hμ hlam0] at hfeas
    rw [expectedRiderWait_top_eq_constantRate hμ hgt,
      expectedRiderWait_top_eq_constantRate hμ hlam0]
    exact optimalDispatch_minimizes_constantRateRiderWait hT hΛ hlam0 (hlam.2 0) hfeas

/-- Counterexample witness for `algo1LiteralWrong`: at `μ = 3, Λ = 2, Tstar = 1 / 2`, the constant
policy `fun _ ↦ 2` satisfies `IsDispatchPolicy 3 2`, yet the guard `Λ / (1 - Λ) = -2 ≤ 1 / 2`
triggers and returns `(0, 2)`, violating `IsWaitFeasible`. -/
theorem algo1LiteralWrong_infeasible_witness :
    IsDispatchPolicy 3 2 (fun _ ↦ 2) ∧
      algo1LiteralWrong (1 / 2) 2 = (0, 2) ∧
      expectedOrderWait 3 (fun _ ↦ 2) ⊤ 0 = ENNReal.ofReal (3 / 2) ∧
      ¬ IsWaitFeasible 3 (1 / 2) (fun _ ↦ 2) ⊤ 0 := by
  have hpol : IsDispatchPolicy 3 2 (fun _ ↦ 2) := by
    have h := isDispatchPolicy_optimalDispatch (μ := 3) (Λ := 2) (Tstar := 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hval2 : (optimalDispatch 2 2).2 = 2 := by
      rw [optimalDispatch_def, ite_eq_left_iff.mpr (by norm_num)]
    rwa [hval2] at h
  have hval : algo1LiteralWrong (1 / 2) 2 = (0, 2) := by
    rw [algo1LiteralWrong_def, ite_eq_left_iff.mpr (by norm_num)]
  have hwait : expectedOrderWait 3 (fun _ ↦ 2) ⊤ 0 = ENNReal.ofReal (3 / 2) := by
    rw [expectedOrderWait_top_eq_excessDelay (by norm_num) (by norm_num), excessDelay_zero_right]
    norm_num
  have hinf : ¬ IsWaitFeasible 3 (1 / 2) (fun _ ↦ 2) ⊤ 0 := by
    rw [isWaitFeasible_top_iff (by norm_num) (by norm_num), excessDelay_zero_right]
    norm_num
  exact ⟨hpol, hval, hwait, hinf⟩

/-- Counterexample witness for equality in the order-wait constraint at `Tstar > 1 / (Λ - 1)`: at
`μ = 3, Λ = 2, Tstar = 2`, `optimalDispatch 2 2 = (0, 2)` is admissible and feasible with strict
inequality `expectedOrderWait = 3 / 2 < 5 / 2 = 1 / (μ - 1) + Tstar`. -/
theorem optimalDispatch_strict_lt_witness :
    IsDispatchPolicy 3 2 (fun _ ↦ 2) ∧
      optimalDispatch 2 2 = (0, 2) ∧
      IsWaitFeasible 3 2 (fun _ ↦ 2) ⊤ 0 ∧
      expectedOrderWait 3 (fun _ ↦ 2) ⊤ 0 < ENNReal.ofReal (1 / (3 - 1 : ℝ) + 2) := by
  have hval : optimalDispatch 2 2 = (0, 2) := by
    rw [optimalDispatch_def, ite_eq_left_iff.mpr (by norm_num)]
  have hpol : IsDispatchPolicy 3 2 (fun _ ↦ 2) := by
    have h := isDispatchPolicy_optimalDispatch (μ := 3) (Λ := 2) (Tstar := 2)
      (by norm_num) (by norm_num) (by norm_num)
    rwa [hval] at h
  have hwait : expectedOrderWait 3 (fun _ ↦ 2) ⊤ 0 = ENNReal.ofReal (3 / 2) := by
    rw [expectedOrderWait_top_eq_excessDelay (by norm_num) (by norm_num), excessDelay_zero_right]
    norm_num
  have hlt : expectedOrderWait 3 (fun _ ↦ 2) ⊤ 0 < ENNReal.ofReal (1 / (3 - 1 : ℝ) + 2) := by
    rw [hwait]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hfeas : IsWaitFeasible 3 2 (fun _ ↦ 2) ⊤ 0 := by
    rw [isWaitFeasible_top_iff (by norm_num) (by norm_num), excessDelay_zero_right]
    norm_num
  exact ⟨hpol, hval, hfeas, hlt⟩

/-- For `Tstar ≤ 0` and `M = ∞`, no admissible dispatch policy satisfies `IsWaitFeasible`. -/
theorem optimalDispatch_infeasible_nonpos {μ Λ Tstar : ℝ} (hT : Tstar ≤ 0)
    (lam : ℕ → ℝ) (d : ℕ) (hpol : IsDispatchPolicy μ Λ lam) :
    ¬ IsWaitFeasible μ Tstar lam ⊤ d := by
  rw [isDispatchPolicy_iff, isStableDispatch_iff] at hpol
  have hlam0 := hpol.1.2.2.1
  have hpos := excessDelay_pos (by positivity) ((div_lt_one (by linarith)).mpr hlam0) d
  rw [isWaitFeasible_top_iff hpol.1.1 hlam0]
  linarith

end Papers.arxiv_2109_14156
