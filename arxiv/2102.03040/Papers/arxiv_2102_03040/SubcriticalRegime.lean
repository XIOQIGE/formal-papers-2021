module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03040.IntersectionPgf

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Subcritical Fixed-Infrastructure Isolation Regime

Asymptotic analysis of mobile node isolation under fixed 5G NR gNB infrastructure in the
subcritical scaling regime $\theta < d_r / 4$ (`Section 3.1`, lines 572–574 and 604–621,
`Theorem 3.2` `\label{theo:without2}` of `arXiv:2102.03040v1`):

1. **Level-monotonicity and subcritical PGF peeling**: level-`0` streets minimize
   `streetIsolationProb` across all street levels `H`, and combining the dyadic-threshold
   factorization and `k`-step peeling bounds from `IntersectionPgf` shows that the level-`0`
   street isolation integral converges to `1` as `n → ∞` whenever `θ < d_r / 4`.
2. **Uniform street isolation and vanishing covered fraction (`Theorem 3.2`)**: uniform convergence
   in street level `H` of the street isolation integral to `1`
   (`tendsto_streetIsolationIntegral_one_uniform`), convergence of the expected isolated mobile
   fraction `I_n` to `1` (`tendsto_expectedIsolationProb_one`), and convergence of the covered
   mobile fraction `1 - I_n` to `0` (`tendsto_coveredFraction_zero`).

## Main declarations

- `Papers.«arxiv-2102.03040».streetIsolationProb_ge_zero_level`.
- `Papers.«arxiv-2102.03040».expectedIsolationProb_nonneg`,
  `Papers.«arxiv-2102.03040».expectedIsolationProb_le_one`.
- `Papers.«arxiv-2102.03040».tendsto_streetIsolationIntegral_one_uniform`,
  `Papers.«arxiv-2102.03040».tendsto_streetIsolationIntegral_one`,
  `Papers.«arxiv-2102.03040».tendsto_expectedIsolationProb_one`,
  `Papers.«arxiv-2102.03040».tendsto_coveredFraction_zero`.

## Source correspondence

- `Section 3.1` (`lines 572–574, 604–621`, `Theorem 3.2` `\label{theo:without2}`):
  `streetIsolationProb_ge_zero_level`, `tendsto_streetIsolationIntegral_one_uniform`,
  `tendsto_streetIsolationIntegral_one`, `tendsto_expectedIsolationProb_one`,
  `tendsto_coveredFraction_zero`.

## Formalization notes

- None (`Theorem 3.2` holds unconditionally in full via the sharp repaired generating-functional
  bounds in `IntersectionPgf`).
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-- Level-`0` streets have the smallest street isolation probability among all street levels `H`:
`streetIsolationProb ρ p' 0 x R ≤ streetIsolationProb ρ p' H x R` for `0 ≤ ρ` and `0 ≤ p' ≤ 1`. -/
theorem streetIsolationProb_ge_zero_level {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (H : ℕ) (x R : ℝ) :
    streetIsolationProb ρ p' 0 x R ≤ streetIsolationProb ρ p' H x R := by
  rw [streetIsolationProb_apply, streetIsolationProb_apply, Real.exp_le_exp]
  have hsH := summable_coveredIntersectionsCount_mul_intersectionMean hρ hp'0 hp'1 H x R
  have hs0 := summable_coveredIntersectionsCount_mul_intersectionMean hρ hp'0 hp'1 0 x R
  have hle := hsH.tsum_le_tsum (fun V ↦ mul_le_mul_of_nonneg_left (by
    rw [intersectionMean_apply, intersectionMean_apply, intersectionProb_apply,
      intersectionProb_apply, zero_add, pow_add]
    have hr1 : ((1 - p') / 2) ^ H ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h0_nonneg : 0 ≤ ρ * ((p') ^ 2 * ((1 - p') / 2) ^ V) := by
      have : 0 ≤ (1 - p') / 2 := by linarith
      positivity
    nlinarith) (Nat.cast_nonneg _)) hs0
  linarith

private lemma streetIsolationIntegral_le_one {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (H : ℕ) (R : ℝ) :
    ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R ≤ 1 := by
  simpa [Real.volume_Icc] using setIntegral_mono_on
    (integrableOn_streetIsolationProb hρ hp'0 hp'1 H R)
    (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
    (fun x _ ↦ streetIsolationProb_le_one hρ hp'1 H x R)

private lemma pow_dyadicThreshold_le_rpow_neg_gnbFractalDim_div_four {n : ℕ} (hn : 1 ≤ n)
    {p' : ℝ} (hp'0 : 0 < p') (hp'1 : p' < 1) :
    ((1 - p') / 2) ^ dyadicThreshold n ≤ (n : ℝ) ^ (-gnbFractalDim p' / 4) := by
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hr_eq : (1 - p') / 2 = (2 : ℝ) ^ (-gnbFractalDim p' / 2) := by
    rw [gnbFractalDim_apply, Real.rpow_def_of_pos (by norm_num),
      show Real.log 2 * (-(2 * (Real.log (2 / (1 - p')) / Real.log 2)) / 2) =
        -Real.log (2 / (1 - p')) by field_simp,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hpow_eq : ((1 - p') / 2) ^ dyadicThreshold n =
      ((2 ^ dyadicThreshold n : ℝ)) ^ (-gnbFractalDim p' / 2) := by
    rw [hr_eq, ← Real.rpow_natCast ((2 : ℝ) ^ (-gnbFractalDim p' / 2)),
      ← Real.rpow_mul (by norm_num), mul_comm (-gnbFractalDim p' / 2),
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hdr_pos : 0 < gnbFractalDim p' := by linarith [two_lt_gnbFractalDim hp'0 hp'1]
  calc ((1 - p') / 2) ^ dyadicThreshold n
      = ((2 ^ dyadicThreshold n : ℝ)) ^ (-gnbFractalDim p' / 2) := hpow_eq
    _ ≤ (Real.sqrt n) ^ (-gnbFractalDim p' / 2) :=
        Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
          (sqrt_le_two_pow_dyadicThreshold n) (by linarith)
    _ = (n : ℝ) ^ (-gnbFractalDim p' / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring

private lemma tprod_exp_tail_eq {ρ p' : ℝ} (hp'0 : 0 < p') (hp'1 : p' < 1) (K : ℕ) :
    (∏' m : ℕ, Real.exp (-intersectionMean ρ p' 0 (m + K)) ^ (2 ^ (m + 2))) =
      Real.exp (-4 * ρ * p' * ((1 - p') / 2) ^ K) := by
  have h1m0 : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1.le
  have h1m1 : 1 - p' < 1 := sub_lt_self 1 hp'0
  let g : ℕ → ℝ := fun m ↦ (2 ^ (m + 2) : ℝ) * intersectionMean ρ p' 0 (m + K)
  have hg_eq : g = fun m ↦ (4 * ρ * (p') ^ 2 * ((1 - p') / 2) ^ K) * (1 - p') ^ m := by
    ext m
    dsimp only [g]
    rw [intersectionMean_apply, intersectionProb_apply, zero_add, pow_add ((1 - p') / 2) m K,
      pow_add (2 : ℝ) m 2]
    calc (2 : ℝ) ^ m * (2 : ℝ) ^ 2 * (ρ * ((p') ^ 2 * (((1 - p') / 2) ^ m * ((1 - p') / 2) ^ K)))
        = (4 * ρ * (p') ^ 2 * ((1 - p') / 2) ^ K) * ((2 : ℝ) ^ m * ((1 - p') / 2) ^ m) := by ring
      _ = (4 * ρ * (p') ^ 2 * ((1 - p') / 2) ^ K) * (1 - p') ^ m := by rw [← mul_pow]; ring
  have hg_sum : Summable g := hg_eq ▸ (summable_geometric_of_lt_one h1m0 h1m1).mul_left _
  have hg_tsum : ∑' m : ℕ, g m = 4 * ρ * p' * ((1 - p') / 2) ^ K := by
    rw [hg_eq, tsum_mul_left, tsum_geometric_of_lt_one h1m0 h1m1, show 1 - (1 - p') = p' by ring]
    have hp'_ne : p' ≠ 0 := hp'0.ne'
    field_simp
  have hprod := hg_sum.hasSum.neg.rexp
  have hfun : (Real.exp ∘ fun m : ℕ ↦ -g m) =
      fun m : ℕ ↦ Real.exp (-intersectionMean ρ p' 0 (m + K)) ^ (2 ^ (m + 2)) := by
    ext m
    simp only [comp_apply, g]
    rw [show -((2 ^ (m + 2) : ℝ) * intersectionMean ρ p' 0 (m + K)) =
      ((2 ^ (m + 2) : ℕ) : ℝ) * (-intersectionMean ρ p' 0 (m + K)) by push_cast; ring,
      Real.exp_nat_mul]
  rw [hfun, hg_tsum, show -(4 * ρ * p' * ((1 - p') / 2) ^ K) =
    -4 * ρ * p' * ((1 - p') / 2) ^ K by ring] at hprod
  exact hprod.tprod_eq

private lemma prod_exp_peeling_ge {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' < 1)
    {V k : ℕ} (hk : k ≤ V) :
    Real.exp (-2 * (k : ℝ) * ρ * (p') ^ 2 * (2 / (1 - p')) ^ k * ((1 - p') / 2) ^ V) ≤
      ∏ j ∈ Finset.range k, (Real.exp (-intersectionMean ρ p' 0 (V - 1 - j))) ^ 2 := by
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  have hsq : ∀ j : ℕ, (Real.exp (-intersectionMean ρ p' 0 (V - 1 - j))) ^ 2 =
      Real.exp (-(2 * intersectionMean ρ p' 0 (V - 1 - j))) := fun j ↦ by
    rw [show -(2 * intersectionMean ρ p' 0 (V - 1 - j)) =
      ((2 : ℕ) : ℝ) * (-intersectionMean ρ p' 0 (V - 1 - j)) by push_cast; ring, Real.exp_nat_mul]
  simp_rw [hsq, ← Real.exp_sum, Finset.sum_neg_distrib, Real.exp_le_exp]
  have hsum_le : (∑ j ∈ Finset.range k, 2 * intersectionMean ρ p' 0 (V - 1 - j)) ≤
      2 * (k : ℝ) * ρ * (p') ^ 2 * (2 / (1 - p')) ^ k * ((1 - p') / 2) ^ V := by
    calc (∑ j ∈ Finset.range k, 2 * intersectionMean ρ p' 0 (V - 1 - j))
        ≤ ∑ _j ∈ Finset.range k,
            (2 * ρ * (p') ^ 2 * (2 / (1 - p')) ^ k * ((1 - p') / 2) ^ V) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hsplit : V = (V - 1 - j) + (j + 1) := by omega
          have hmul1 : (2 / (1 - p')) * ((1 - p') / 2) = 1 := by field_simp
          have hpowV : ((1 - p') / 2) ^ (V - 1 - j) =
              (2 / (1 - p')) ^ (j + 1) * ((1 - p') / 2) ^ V := by
            calc ((1 - p') / 2) ^ (V - 1 - j)
                = ((1 - p') / 2) ^ (V - 1 - j) *
                    ((2 / (1 - p')) * ((1 - p') / 2)) ^ (j + 1) := by rw [hmul1, one_pow, mul_one]
              _ = (2 / (1 - p')) ^ (j + 1) *
                    (((1 - p') / 2) ^ (V - 1 - j) * ((1 - p') / 2) ^ (j + 1)) := by
                  rw [mul_pow]; ring
              _ = (2 / (1 - p')) ^ (j + 1) * ((1 - p') / 2) ^ V := by
                  rw [← pow_add, ← hsplit]
          have hpow_le : (2 / (1 - p')) ^ (j + 1) ≤ (2 / (1 - p')) ^ k :=
            pow_le_pow_right₀ (by rw [one_le_div hq']; linarith) (by omega)
          rw [intersectionMean_apply, intersectionProb_apply, zero_add, hpowV]
          have hcoef : 0 ≤ 2 * ρ * (p') ^ 2 * ((1 - p') / 2) ^ V := by positivity
          nlinarith
      _ = 2 * (k : ℝ) * ρ * (p') ^ 2 * (2 / (1 - p')) ^ k * ((1 - p') / 2) ^ V := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  linarith

private lemma tendsto_streetIsolationIntegral_zero_level {p' : ℝ}
    (hp'0 : 0 < p') (hp'1 : p' < 1) {θ : ℝ} (hθ : θ < gnbFractalDim p' / 4) :
    Tendsto
      (fun n : ℕ ↦ ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' 0 x (radioRange n))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1m0 : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1.le
  have h1m1 : 1 - p' < 1 := sub_lt_self 1 hp'0
  have hpow_tend : Tendsto (fun k : ℕ ↦ (4 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (4 : ℝ)
  obtain ⟨k, hk_all⟩ := eventually_atTop.mp
    (hpow_tend.eventually (gt_mem_nhds (lt_min (half_pos hε) zero_lt_one)))
  have hk_div : 4 / (2 ^ k : ℝ) < min (ε / 2) 1 := by
    simpa [one_div, inv_pow, div_eq_mul_inv] using hk_all k le_rfl
  have hk_eps : 4 / (2 ^ k : ℝ) < ε / 2 := lt_of_lt_of_le hk_div (min_le_left _ _)
  have hk_one : 4 / (2 ^ k : ℝ) < 1 := lt_of_lt_of_le hk_div (min_le_right _ _)
  let C : ℝ := 4 * p' + 2 * (k : ℝ) * (p') ^ 2 * (2 / (1 - p')) ^ k
  have hC_nonneg : 0 ≤ C := by have : 0 < 1 - p' := sub_pos.mpr hp'1; dsimp [C]; positivity
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) atTop (𝓝 0) := by
    rw [show θ - gnbFractalDim p' / 4 = -(gnbFractalDim p' / 4 - θ) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop
  have hexp_one : Tendsto
      (fun n : ℕ ↦ Real.exp (-C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) * (1 - 4 / (2 ^ k : ℝ)))
      atTop (𝓝 (1 - 4 / (2 ^ k : ℝ))) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp
      (show Tendsto (fun n : ℕ ↦ -C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) atTop (𝓝 0) by
        simpa only [mul_zero] using hrpow_zero.const_mul (-C))
    rw [Real.exp_zero] at hexp
    simpa only [comp_apply, one_mul] using hexp.mul_const (1 - 4 / (2 ^ k : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hexp_one.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1 - 4 / (2 ^ k : ℝ))))
  refine ⟨max N₀ ((2 ^ k) ^ 2), fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_pow : (2 ^ k) ^ 2 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := (Nat.one_le_pow 2 (2 ^ k) (Nat.one_le_pow k 2 (by norm_num))).trans hn_pow
  have hk_le_V : k ≤ dyadicThreshold n := by
    have hsq_le : (((2 ^ k) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pow
    have hsqrt_le : (2 ^ k : ℝ) ≤ Real.sqrt n :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by simpa using hsq_le))
    have hpow_nat : 2 ^ k ≤ 2 ^ dyadicThreshold n := by
      exact_mod_cast hsqrt_le.trans (sqrt_le_two_pow_dyadicThreshold n)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow_nat
  let ρ_n : ℝ := (n : ℝ) ^ θ
  have hρ_nonneg : 0 ≤ ρ_n := Real.rpow_nonneg (Nat.cast_nonneg n) θ
  let u_n : ℕ → ℝ := fun V ↦ Real.exp (-intersectionMean ρ_n p' 0 V)
  have hu0 : ∀ V, 0 < u_n V := fun _ ↦ Real.exp_pos _
  have hu1 : ∀ V, u_n V ≤ 1 := fun V ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intersectionMean_nonneg hρ_nonneg hp'1.le 0 V))
  have hsum_u : Summable fun V : ℕ ↦ -Real.log (u_n V) * (2 ^ V : ℝ) := by
    have heq : (fun V : ℕ ↦ -Real.log (u_n V) * (2 ^ V : ℝ)) =
        fun V : ℕ ↦ (ρ_n * (p') ^ 2) * (1 - p') ^ V := by
      ext V; dsimp only [u_n]
      rw [Real.log_exp, neg_neg, intersectionMean_apply, intersectionProb_apply, zero_add, div_pow]
      field_simp
    exact heq ▸ (summable_geometric_of_lt_one h1m0 h1m1).mul_left _
  have hdiv_bound : 1 - 4 / (2 ^ k : ℝ) ≤
      1 - (2 ^ (dyadicThreshold n - k + 1) : ℝ) / Real.sqrt n := by
    have hpow_split : (2 ^ (dyadicThreshold n - k + 1) : ℝ) * (2 ^ k : ℝ) =
        2 * (2 ^ dyadicThreshold n : ℝ) := by
      exact_mod_cast (show 2 ^ (dyadicThreshold n - k + 1) * 2 ^ k = 2 * 2 ^ dyadicThreshold n by
        rw [pow_succ', mul_assoc, ← pow_add, Nat.sub_add_cancel hk_le_V])
    have hlt : (2 ^ (dyadicThreshold n - k + 1) : ℝ) / Real.sqrt n < 4 / (2 ^ k : ℝ) := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)) (by positivity), hpow_split]
      linarith [two_pow_dyadicThreshold_lt_two_mul_sqrt hn1]
    linarith
  have htrunc_ge : (∏ j ∈ Finset.range k, (u_n (dyadicThreshold n - 1 - j)) ^ 2) *
        (1 - 4 / (2 ^ k : ℝ)) ≤ pgfIntersectionsTrunc n (dyadicThreshold n) u_n :=
    (mul_le_mul_of_nonneg_left (hdiv_bound.trans
      (pgfIntersectionsTrunc_ge_one_sub_two_pow_succ hn1 (dyadicThreshold n - k)
        (u := u_n) (fun i _ ↦ (hu0 i).le)))
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (pgfIntersectionsTrunc_ge_prod_sq_mul hn1 hk_le_V le_rfl
        (u := u_n) (fun i _ ↦ ⟨(hu0 i).le, hu1 i⟩))
  have hprod_factors : Real.exp (-C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ≤
      (∏' m : ℕ, u_n (m + dyadicThreshold n) ^ (2 ^ (m + 2))) *
        (∏ j ∈ Finset.range k, (u_n (dyadicThreshold n - 1 - j)) ^ 2) := by
    rw [tprod_exp_tail_eq hp'0 hp'1 (dyadicThreshold n)]
    have hrpow_le : ρ_n * ((1 - p') / 2) ^ dyadicThreshold n ≤
        (n : ℝ) ^ (θ - gnbFractalDim p' / 4) := by
      calc ρ_n * ((1 - p') / 2) ^ dyadicThreshold n
          ≤ (n : ℝ) ^ θ * (n : ℝ) ^ (-gnbFractalDim p' / 4) :=
            mul_le_mul_of_nonneg_left
              (pow_dyadicThreshold_le_rpow_neg_gnbFractalDim_div_four hn1 hp'0 hp'1) hρ_nonneg
        _ = (n : ℝ) ^ (θ - gnbFractalDim p' / 4) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hn1)]; congr 1; ring
    have hexp_le : Real.exp (-C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ≤
        Real.exp (-4 * ρ_n * p' * ((1 - p') / 2) ^ dyadicThreshold n) *
          Real.exp (-2 * (k : ℝ) * ρ_n * (p') ^ 2 * (2 / (1 - p')) ^ k *
            ((1 - p') / 2) ^ dyadicThreshold n) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hlin : -4 * ρ_n * p' * ((1 - p') / 2) ^ dyadicThreshold n +
          -2 * (k : ℝ) * ρ_n * (p') ^ 2 * (2 / (1 - p')) ^ k *
            ((1 - p') / 2) ^ dyadicThreshold n =
          -C * (ρ_n * ((1 - p') / 2) ^ dyadicThreshold n) := by dsimp [C]; ring
      nlinarith
    exact hexp_le.trans (mul_le_mul_of_nonneg_left
      (prod_exp_peeling_ge hρ_nonneg hp'0.le hp'1 hk_le_V) (Real.exp_pos _).le)
  have hchain : Real.exp (-C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) * (1 - 4 / (2 ^ k : ℝ)) ≤
      ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ_n p' 0 x (radioRange n) := by
    rw [streetIsolationIntegral_eq_pgfIntersections n hρ_nonneg hp'0.le hp'1.le 0]
    have htail_nonneg : 0 ≤ ∏' m : ℕ, u_n (m + dyadicThreshold n) ^ (2 ^ (m + 2)) := by
      rw [tprod_exp_tail_eq hp'0 hp'1 (dyadicThreshold n)]; exact (Real.exp_pos _).le
    calc Real.exp (-C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) * (1 - 4 / (2 ^ k : ℝ))
        ≤ ((∏' m : ℕ, u_n (m + dyadicThreshold n) ^ (2 ^ (m + 2))) *
            (∏ j ∈ Finset.range k, (u_n (dyadicThreshold n - 1 - j)) ^ 2)) *
            (1 - 4 / (2 ^ k : ℝ)) := mul_le_mul_of_nonneg_right hprod_factors (by linarith)
      _ = (∏' m : ℕ, u_n (m + dyadicThreshold n) ^ (2 ^ (m + 2))) *
            ((∏ j ∈ Finset.range k, (u_n (dyadicThreshold n - 1 - j)) ^ 2) *
              (1 - 4 / (2 ^ k : ℝ))) := mul_assoc _ _ _
      _ ≤ (∏' m : ℕ, u_n (m + dyadicThreshold n) ^ (2 ^ (m + 2))) *
            pgfIntersectionsTrunc n (dyadicThreshold n) u_n :=
          mul_le_mul_of_nonneg_left htrunc_ge htail_nonneg
      _ ≤ pgfIntersections n u_n :=
          pgfIntersections_ge_tprod_mul_pgfIntersectionsTrunc hn1 hu0 hu1 hsum_u
  have hlower : 1 - ε < ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ_n p' 0 x (radioRange n) :=
    lt_of_lt_of_le (hN₀ n hnN₀) hchain
  have hupper := streetIsolationIntegral_le_one hρ_nonneg hp'0.le hp'1.le 0 (radioRange n)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Uniform convergence in street level `H` of the street isolation integral to `1` in the
subcritical regime `θ < gnbFractalDim p' / 4`. -/
theorem tendsto_streetIsolationIntegral_one_uniform {p' : ℝ}
    (hp'0 : 0 < p') (hp'1 : p' < 1) {θ : ℝ} (hθ : θ < gnbFractalDim p' / 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ,
      1 - ε ≤ ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) := by
  filter_upwards [(tendsto_streetIsolationIntegral_zero_level hp'0 hp'1 hθ).eventually
    (Ici_mem_nhds (by linarith : 1 - ε < 1))] with n hn H
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) θ
  exact (mem_Ici.mp hn).trans (setIntegral_mono_on
    (integrableOn_streetIsolationProb hρ hp'0.le hp'1.le 0 (radioRange n))
    (integrableOn_streetIsolationProb hρ hp'0.le hp'1.le H (radioRange n)) measurableSet_Icc
    (fun x _ ↦ streetIsolationProb_ge_zero_level hρ hp'0.le hp'1.le H x (radioRange n)))

/-- Convergence of the street isolation integral to `1` for every street level `H : ℕ` when
`0 < p' < 1` and `θ < gnbFractalDim p' / 4`. -/
theorem tendsto_streetIsolationIntegral_one {p' : ℝ}
    (hp'0 : 0 < p') (hp'1 : p' < 1) {θ : ℝ} (hθ : θ < gnbFractalDim p' / 4) (H : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_streetIsolationIntegral_zero_level hp'0 hp'1 hθ) tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ streetIsolationIntegral_le_one
      (Real.rpow_nonneg (Nat.cast_nonneg n) θ) hp'0.le hp'1.le H (radioRange n))
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) θ
  exact setIntegral_mono_on
    (integrableOn_streetIsolationProb hρ hp'0.le hp'1.le 0 (radioRange n))
    (integrableOn_streetIsolationProb hρ hp'0.le hp'1.le H (radioRange n)) measurableSet_Icc
    (fun x _ ↦ streetIsolationProb_ge_zero_level hρ hp'0.le hp'1.le H x (radioRange n))

private lemma summable_prob_weights {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Summable fun H : ℕ ↦ p * (1 - p) ^ H :=
  (summable_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)).mul_left p

private lemma tsum_prob_weights {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' H : ℕ, p * (1 - p) ^ H) = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0),
    show 1 - (1 - p) = p by ring, mul_inv_cancel₀ hp0.ne']

private lemma summable_expectedIsolationProb_terms (n : ℕ) {p ρ p' : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    Summable fun H : ℕ ↦
      p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x (radioRange n) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine Summable.of_nonneg_of_le
    (fun H ↦ mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      (streetIsolationProb_pos ρ p' H x (radioRange n)).le))
    (fun H ↦ ?_) (summable_prob_weights hp0 hp1)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (streetIsolationIntegral_le_one hρ hp'0 hp'1 H (radioRange n))
    (by positivity : 0 ≤ p * (1 - p) ^ H)

/-- Nonnegativity of `expectedIsolationProb n p ρ p'` for `0 ≤ p ≤ 1`. -/
theorem expectedIsolationProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ p' : ℝ) :
    0 ≤ expectedIsolationProb n p ρ p' := by
  rw [congr_fun (congr_fun (congr_fun (congr_fun expectedIsolationProb_def n) p) ρ) p']
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact tsum_nonneg fun H ↦ mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      (streetIsolationProb_pos ρ p' H x (radioRange n)).le)

/-- Upper bound `expectedIsolationProb n p ρ p' ≤ 1` for `0 < p ≤ 1`, `0 ≤ ρ`, and `0 ≤ p' ≤ 1`. -/
theorem expectedIsolationProb_le_one (n : ℕ) {p ρ p' : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    expectedIsolationProb n p ρ p' ≤ 1 := by
  rw [congr_fun (congr_fun (congr_fun (congr_fun expectedIsolationProb_def n) p) ρ) p']
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine ((summable_expectedIsolationProb_terms n hp0 hp1 hρ hp'0 hp'1).tsum_le_tsum
    (fun H ↦ ?_) (summable_prob_weights hp0 hp1)).trans_eq (tsum_prob_weights hp0 hp1)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (streetIsolationIntegral_le_one hρ hp'0 hp'1 H (radioRange n))
    (by positivity : 0 ≤ p * (1 - p) ^ H)

/-- In the subcritical infrastructure regime `θ < gnbFractalDim p' / 4`, the expected fraction
`I_n = expectedIsolationProb n p (n ^ θ) p'` of isolated mobile users converges to `1` as
`n → ∞`. -/
theorem tendsto_expectedIsolationProb_one {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : θ < gnbFractalDim p' / 4) :
    Tendsto (fun n : ℕ ↦ expectedIsolationProb n p ((n : ℝ) ^ θ) p') atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (tendsto_streetIsolationIntegral_one_uniform hp'0 hp'1 hθ (half_pos hε))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) θ
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hupper := expectedIsolationProb_le_one n hp0 hp1.le hρ hp'0.le hp'1.le
  have hlower : 1 - ε / 2 ≤ expectedIsolationProb n p ((n : ℝ) ^ θ) p' := by
    rw [congr_fun (congr_fun (congr_fun (congr_fun expectedIsolationProb_def n) p)
      ((n : ℝ) ^ θ)) p']
    have hle := ((summable_prob_weights hp0 hp1.le).mul_left (1 - ε / 2)).tsum_le_tsum
      (fun H ↦ by
        have hw : 0 ≤ p * (1 - p) ^ H := by positivity
        calc (1 - ε / 2) * (p * (1 - p) ^ H)
            = p * (1 - p) ^ H * (1 - ε / 2) := mul_comm _ _
          _ ≤ p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1,
                streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) :=
              mul_le_mul_of_nonneg_left (hN₀ n hn H) hw)
      (summable_expectedIsolationProb_terms n hp0 hp1.le hρ hp'0.le hp'1.le)
    rwa [tsum_mul_left, tsum_prob_weights hp0 hp1.le, mul_one] at hle
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- In the subcritical infrastructure regime `θ < gnbFractalDim p' / 4`, the expected fraction
`1 - expectedIsolationProb n p (n ^ θ) p'` of covered mobile users converges to `0` as `n → ∞`. -/
theorem tendsto_coveredFraction_zero {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : θ < gnbFractalDim p' / 4) :
    Tendsto (fun n : ℕ ↦ 1 - expectedIsolationProb n p ((n : ℝ) ^ θ) p') atTop (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_expectedIsolationProb_one hp0 hp1 hp'0 hp'1 hθ)

end Papers.arxiv_2102_03040
