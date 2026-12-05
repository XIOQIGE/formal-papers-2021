module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.CounterexampleProcess

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Multi-Scale Counterexample Modulus: Proof of `(rev.1wqu)`

This module establishes the uniform modulus identity `(rev.1wqu)` on every non-degenerate
subinterval `Δ ⊆ [0, 1]` for the multi-scale counterexample `(P_ce, ceProcess, cePhi)`
constructed in `CounterexampleBase.lean` and `CounterexampleProcess.lean`, together with the
supporting multi-scale decay and normal-tail lower-bound estimates used in `Counterexample.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

/-! ### 1. Multi-Scale Decay and Normal-Tail Helpers -/

private lemma ceWidth_strictAnti : StrictAnti ceWidth := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [ceWidth_eq_two_zpow, ceWidth_eq_two_zpow]
  refine zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_
  have h1 := ceExpB_step_le (k + 1)
  have h2 := ceExpB_ge_two (k + 1)
  omega

private lemma tendsto_ceWidth_zero : Tendsto ceWidth atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    (Filter.Eventually.of_forall fun k ↦ (ceWidth_pos k).le)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [ceWidth_eq_two_zpow, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hk : k ≤ ceExpB (k + 1) := by linarith [ceExpB_ge_two_mul_succ (k + 1)]
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk

private lemma ceWidth_div_ceGamma_le (k : ℕ) : ceWidth k / ceGamma k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [ceWidth_eq_two_zpow, ceGamma_apply, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    div_eq_mul_inv, inv_inv]
  have hB : 4 * (k + 2) ^ 2 ≤ ceExpB (k + 1) := ceExpB_ge_four_mul_sq (by omega)
  have hle : (k + 1) ^ 2 + (k + 1) ≤ ceExpB (k + 1) := by nlinarith
  have hpow : (2 : ℝ) ^ ((k + 1) ^ 2) * (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ ceExpB (k + 1) := by
    rw [← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
  calc ((2 : ℝ) ^ ceExpB (k + 1))⁻¹ * (2 : ℝ) ^ ((k + 1) ^ 2)
      ≤ ((2 : ℝ) ^ ((k + 1) ^ 2) * (2 : ℝ) ^ (k + 1))⁻¹ * (2 : ℝ) ^ ((k + 1) ^ 2) := by
        gcongr
    _ = ((2 : ℝ) ^ (k + 1))⁻¹ := by
        have h1 : (2 : ℝ) ^ ((k + 1) ^ 2) ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        field_simp
    _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow]

private lemma ceWidth_succ_div_ceWidth_ceGamma_le (m : ℕ) :
    ceWidth (m + 1) / (ceWidth m * ceGamma (m + 1)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  rw [ceWidth_eq_two_zpow, ceWidth_eq_two_zpow, ceGamma_apply, zpow_neg, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast, zpow_natCast]
  have hstep := ceExpB_step_le (m + 1)
  have hB := ceExpB_ge_four_mul_sq (k := m + 1) (by omega)
  have hdiff : ceExpB (m + 1) + (m + 2) ^ 2 + (m + 1) ≤ ceExpB (m + 2) := by nlinarith
  have hpow : (2 : ℝ) ^ ceExpB (m + 1) * (2 : ℝ) ^ ((m + 2) ^ 2) * (2 : ℝ) ^ (m + 1) ≤
      (2 : ℝ) ^ ceExpB (m + 2) := by
    rw [← pow_add, ← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hdiff
  have heq : ((2 : ℝ) ^ ceExpB (m + 2))⁻¹ /
        (((2 : ℝ) ^ ceExpB (m + 1))⁻¹ * ((2 : ℝ) ^ ((m + 2) ^ 2))⁻¹) =
      ((2 : ℝ) ^ ceExpB (m + 1) * (2 : ℝ) ^ ((m + 2) ^ 2)) / (2 : ℝ) ^ ceExpB (m + 2) := by
    have h1 : (2 : ℝ) ^ ceExpB (m + 1) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ ((m + 2) ^ 2) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ ceExpB (m + 2) ≠ 0 := by positivity
    field_simp
  rw [heq, div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ ceExpB (m + 1) * (2 : ℝ) ^ ((m + 2) ^ 2)
      = ((2 : ℝ) ^ ceExpB (m + 1) * (2 : ℝ) ^ ((m + 2) ^ 2) * (2 : ℝ) ^ (m + 1)) *
          ((2 : ℝ) ^ (m + 1))⁻¹ := by
        have h2 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        field_simp
    _ ≤ (2 : ℝ) ^ ceExpB (m + 2) * ((2 : ℝ) ^ (m + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ ceExpB (m + 2) := by rw [one_div, inv_pow, mul_comm]

/-- Geometric tail bound `γ_{m+1+j} ≤ γ_m * (1/4)^(m+1) * (1/8)^j`. -/
theorem ceGamma_succ_add_le (m j : ℕ) :
    ceGamma (m + 1 + j) ≤ ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j := by
  rw [ceGamma_apply, ceGamma_apply, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hexp : (m + 1) ^ 2 + 2 * (m + 1) + 3 * j ≤ (m + 1 + j + 1) ^ 2 := by nlinarith
  have hpow : (2 : ℝ) ^ ((m + 1) ^ 2) * (4 : ℝ) ^ (m + 1) * (8 : ℝ) ^ j ≤
      (2 : ℝ) ^ ((m + 1 + j + 1) ^ 2) := by
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * (m + 1)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h8 : (8 : ℝ) ^ j = (2 : ℝ) ^ (3 * j) := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    rw [h4, h8, ← pow_add, ← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp
  have hrhs : ((2 : ℝ) ^ ((m + 1) ^ 2))⁻¹ * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j =
      ((2 : ℝ) ^ ((m + 1) ^ 2) * (4 : ℝ) ^ (m + 1) * (8 : ℝ) ^ j)⁻¹ := by
    simp only [one_div, inv_pow]; ring
  rw [hrhs]
  exact inv_anti₀ (by positivity) hpow

/-- Series expansion of increment `ceProcess u ω - ceProcess v ω` on `ceGoodSet`. -/
theorem ceProcess_sub_eq_tsum {ω : Ω_ce} (hω : ω ∈ ceGoodSet) (u v : ℝ) :
    ceProcess u ω - ceProcess v ω =
      ∑' k : ℕ, ceBeta k * (ceLevelSum k u ω - ceLevelSum k v ω) := by
  have hsu : Summable fun k ↦ ceBeta k * ceLevelSum k u ω :=
    Summable.of_norm_bounded ((mem_ceGoodSet_iff ω).mp hω) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ceBeta_pos k)]
      exact mul_le_mul_of_nonneg_left (ceLevelSum_abs_le_ceMaxCoord k u ω) (ceBeta_pos k).le
  have hsv : Summable fun k ↦ ceBeta k * ceLevelSum k v ω :=
    Summable.of_norm_bounded ((mem_ceGoodSet_iff ω).mp hω) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ceBeta_pos k)]
      exact mul_le_mul_of_nonneg_left (ceLevelSum_abs_le_ceMaxCoord k v ω) (ceBeta_pos k).le
  rw [ceProcess_of_mem hω, ceProcess_of_mem hω, add_sub_add_left_eq_sub, ← hsu.tsum_sub hsv]
  exact tsum_congr fun k ↦ (mul_sub _ _ _).symm

private lemma exists_ceWidth_bracket {m₀ : ℕ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ ceWidth m₀ / 2) :
    ∃ m ≥ m₀, ceWidth (m + 1) / 2 < r ∧ r ≤ ceWidth m / 2 := by
  classical
  have hex : ∃ n : ℕ, ceWidth n / 2 < r := by
    have ht : Tendsto (fun n ↦ ceWidth n / 2) atTop (𝓝 0) := by
      simpa using tendsto_ceWidth_zero.div_const 2
    exact (ht.eventually (Iio_mem_nhds hr0)).exists
  let n := Nat.find hex
  have hn_lt : ceWidth n / 2 < r := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hm0 : ceWidth m₀ / 2 ≤ ceWidth 0 / 2 :=
      div_le_div_of_nonneg_right (ceWidth_strictAnti.antitone (Nat.zero_le m₀)) (by norm_num)
    linarith [hn0 ▸ hn_lt]
  let m := n - 1
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn_pos
  have hm_ge : r ≤ ceWidth m / 2 := not_lt.mp (Nat.find_min hex (by omega : m < n))
  have hm_m0 : m₀ ≤ m := by
    by_contra hlt; push Not at hlt
    have hn_le : n ≤ m₀ := by omega
    have h1 : ceWidth m₀ / 2 ≤ ceWidth n / 2 :=
      div_le_div_of_nonneg_right (ceWidth_strictAnti.antitone hn_le) (by norm_num)
    linarith [hn_lt]
  exact ⟨m, hm_m0, hm_succ ▸ hn_lt, hm_ge⟩

/-! ### 2. Verification of `(rev.1wqu)` on Every Non-Degenerate Subinterval `Δ ⊆ [0, 1]` -/

private lemma ceProcess_rev1wqu_upper :
    ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P_ce, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
        BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
          r = (ceProcess u ω - ceProcess v ω) / cePhi |u - v|} ∧
        realUniformModulusSup cePhi Δ (fun t ↦ ceProcess t ω) h ≤ 1 + ε := by
  have hae_q : ∀ᵐ ω ∂P_ce, ∀ q : ℕ, ∀ᶠ k in atTop,
      ceMaxCoord k ω ≤ (1 + 1 / ((q : ℝ) + 2)) * Real.sqrt (2 * Real.log (ceCount k : ℝ)) :=
    ae_all_iff.mpr fun q ↦ ae_eventually_ceMaxCoord_le_of_gt (lt_add_of_pos_right 1 (by positivity))
  intro Δ hΔ
  filter_upwards [ae_mem_ceGoodSet, hae_q] with ω hω hq ε hε
  obtain ⟨q, hq_lt⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
  have hq_eps : 1 / ((q : ℝ) + 2) < ε / 4 :=
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (q : ℝ) + 1) (by linarith)).trans_lt
      (by simpa [one_div] using hq_lt)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hq q)
  let C_pre : ℝ := ∑ k ∈ Finset.range K₀, ceBeta k * ceMaxCoord k ω / ceWidth k
  have hC_nn : 0 ≤ C_pre := Finset.sum_nonneg fun k _ ↦
    div_nonneg (mul_nonneg (ceBeta_pos k).le (ceMaxCoord_nonneg k ω)) (ceWidth_pos k).le
  obtain ⟨m_pre, hm_pre⟩ := exists_nat_one_div_lt
    (div_pos (by positivity : 0 < ε / 4) (by positivity : 0 < C_pre + 1))
  have hm_pre_pow : (1 / 2 : ℝ) ^ (m_pre + 1) * C_pre < ε / 4 := by
    have hpow_le : (1 / 2 : ℝ) ^ (m_pre + 1) ≤ 1 / ((m_pre : ℝ) + 1) := by
      rw [one_div, inv_pow, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast
        (by linarith [Nat.lt_two_pow_self (n := m_pre + 1)] : m_pre + 1 ≤ 2 ^ (m_pre + 1))
    have hlt_div : 1 / ((m_pre : ℝ) + 1) * C_pre < ε / 4 := by
      have hm1 : 1 / ((m_pre : ℝ) + 1) < (ε / 4) / (C_pre + 1) := by
        simpa [one_div] using hm_pre
      calc 1 / ((m_pre : ℝ) + 1) * C_pre
          ≤ 1 / ((m_pre : ℝ) + 1) * (C_pre + 1) := by gcongr; linarith
        _ < ((ε / 4) / (C_pre + 1)) * (C_pre + 1) := by gcongr
        _ = ε / 4 := div_mul_cancel₀ _ (by linarith)
    exact (mul_le_mul_of_nonneg_right hpow_le hC_nn).trans_lt hlt_div
  let m₀ : ℕ := max K₀ m_pre
  let δ : ℝ := ceWidth m₀ / 2
  have hδ : 0 < δ := half_pos (ceWidth_pos m₀)
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  have hpt : ∀ r ∈ {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
      r = (ceProcess u ω - ceProcess v ω) / cePhi |u - v|}, r ≤ 1 + ε := by
    rintro r ⟨u, _, v, _, huv, rfl⟩
    by_cases heq : u = v
    · subst heq; simp only [sub_self, zero_div]; linarith
    · let d : ℝ := |u - v|
      have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr heq)
      have hd_le : d ≤ ceWidth m₀ / 2 := huv.trans hh.2.le
      obtain ⟨m, hm_ge, _, hm_ub⟩ := exists_ceWidth_bracket hd_pos hd_le
      have hK_le_m : K₀ ≤ m := (le_max_left K₀ m_pre).trans hm_ge
      have hm_pre_le : m_pre ≤ m := (le_max_right K₀ m_pre).trans hm_ge
      have hphi_ge : 4 * d * (ceGamma m / ceWidth m) ≤ cePhi d := by
        have hpos_d : ¬ d ≤ 0 := not_le.mpr hd_pos
        rw [cePhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos_d]
        have hterm := (summable_cePhi_term hd_pos.le).le_tsum m fun k _ ↦
          mul_nonneg (ceGamma_pos k).le (le_min (by norm_num) (div_nonneg (by positivity)
            (ceWidth_pos k).le))
        have hmin : min 2 (4 * d / ceWidth m) = 4 * d / ceWidth m :=
          min_eq_right ((div_le_iff₀ (ceWidth_pos m)).mpr (by linarith))
        rw [hmin] at hterm
        calc 4 * d * (ceGamma m / ceWidth m) = ceGamma m * (4 * d / ceWidth m) := by ring
          _ ≤ _ := hterm
      have hsum_abs : Summable fun k ↦ |ceBeta k * (ceLevelSum k u ω - ceLevelSum k v ω)| := by
        refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
          (((mem_ceGoodSet_iff ω).mp hω).mul_left 2)
        rw [abs_mul, abs_of_pos (ceBeta_pos k)]
        calc ceBeta k * |ceLevelSum k u ω - ceLevelSum k v ω|
            ≤ ceBeta k * (min 2 (4 * d / ceWidth k) * ceMaxCoord k ω) :=
              mul_le_mul_of_nonneg_left (ceLevelSum_sub_abs_le k u v ω) (ceBeta_pos k).le
          _ ≤ ceBeta k * (2 * ceMaxCoord k ω) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _)
                (ceMaxCoord_nonneg k ω)) (ceBeta_pos k).le
          _ = 2 * (ceBeta k * ceMaxCoord k ω) := by ring
      have hsplit : |ceProcess u ω - ceProcess v ω| ≤
          (∑ k ∈ Finset.range K₀, ceBeta k * (4 * d / ceWidth k) * ceMaxCoord k ω) +
            ∑' k : ℕ, (1 + ε / 4) * (ceGamma (k + K₀) * min 2 (4 * d / ceWidth (k + K₀))) := by
        rw [ceProcess_sub_eq_tsum hω u v]
        have hsum_norm : Summable fun k ↦ ‖ceBeta k * (ceLevelSum k u ω - ceLevelSum k v ω)‖ := by
          simpa only [Real.norm_eq_abs] using hsum_abs
        have htri : |∑' k : ℕ, ceBeta k * (ceLevelSum k u ω - ceLevelSum k v ω)| ≤
            ∑' k : ℕ, |ceBeta k * (ceLevelSum k u ω - ceLevelSum k v ω)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
        rw [← hsum_abs.sum_add_tsum_nat_add K₀] at htri
        refine htri.trans (add_le_add ?_ ?_)
        · refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_pos (ceBeta_pos k)]
          calc ceBeta k * |ceLevelSum k u ω - ceLevelSum k v ω|
              ≤ ceBeta k * (min 2 (4 * d / ceWidth k) * ceMaxCoord k ω) :=
                mul_le_mul_of_nonneg_left (ceLevelSum_sub_abs_le k u v ω) (ceBeta_pos k).le
            _ ≤ ceBeta k * ((4 * d / ceWidth k) * ceMaxCoord k ω) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _)
                  (ceMaxCoord_nonneg k ω)) (ceBeta_pos k).le
            _ = ceBeta k * (4 * d / ceWidth k) * ceMaxCoord k ω := by ring
        · have hterm_sum : Summable fun k : ℕ ↦
              (1 + ε / 4) * (ceGamma (k + K₀) * min 2 (4 * d / ceWidth (k + K₀))) :=
            ((summable_cePhi_term hd_pos.le).comp_injective
              (add_left_injective K₀)).mul_left (1 + ε / 4)
          refine (hsum_abs.comp_injective (add_left_injective K₀)).tsum_le_tsum
            (fun k ↦ ?_) hterm_sum
          rw [abs_mul, abs_of_pos (ceBeta_pos (k + K₀))]
          have hk_bd : ceBeta (k + K₀) * ceMaxCoord (k + K₀) ω ≤
              (1 + ε / 4) * ceGamma (k + K₀) := by
            have h1 := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
            have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (ceCount (k + K₀) : ℝ)) :=
              Real.sqrt_pos.mpr (by linarith [log_ceCount_pos (k + K₀)])
            rw [ceBeta_apply]
            calc ceGamma (k + K₀) / Real.sqrt (2 * Real.log (ceCount (k + K₀) : ℝ)) *
                  ceMaxCoord (k + K₀) ω
                ≤ ceGamma (k + K₀) / Real.sqrt (2 * Real.log (ceCount (k + K₀) : ℝ)) *
                    ((1 + 1 / ((q : ℝ) + 2)) *
                      Real.sqrt (2 * Real.log (ceCount (k + K₀) : ℝ))) :=
                  mul_le_mul_of_nonneg_left h1 (div_nonneg (ceGamma_pos _).le hsqrt_pos.le)
              _ = (1 + 1 / ((q : ℝ) + 2)) * ceGamma (k + K₀) := by field_simp
              _ ≤ (1 + ε / 4) * ceGamma (k + K₀) :=
                  mul_le_mul_of_nonneg_right (by linarith) (ceGamma_pos _).le
          calc ceBeta (k + K₀) * |ceLevelSum (k + K₀) u ω - ceLevelSum (k + K₀) v ω|
              ≤ ceBeta (k + K₀) * (min 2 (4 * d / ceWidth (k + K₀)) * ceMaxCoord (k + K₀) ω) :=
                mul_le_mul_of_nonneg_left (ceLevelSum_sub_abs_le _ u v ω) (ceBeta_pos _).le
            _ = (ceBeta (k + K₀) * ceMaxCoord (k + K₀) ω) * min 2 (4 * d / ceWidth (k + K₀)) := by
                ring
            _ ≤ ((1 + ε / 4) * ceGamma (k + K₀)) * min 2 (4 * d / ceWidth (k + K₀)) :=
                mul_le_mul_of_nonneg_right hk_bd
                  (le_min (by norm_num) (div_nonneg (by positivity) (ceWidth_pos _).le))
            _ = (1 + ε / 4) * (ceGamma (k + K₀) * min 2 (4 * d / ceWidth (k + K₀))) := by ring
      have hpre_bound :
          (∑ k ∈ Finset.range K₀, ceBeta k * (4 * d / ceWidth k) * ceMaxCoord k ω) ≤
            (ε / 4) * cePhi d := by
        have hsum_eq :
            ∑ k ∈ Finset.range K₀, ceBeta k * (4 * d / ceWidth k) * ceMaxCoord k ω =
              4 * d * C_pre := by
          dsimp only [C_pre]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hrat : ceWidth m / ceGamma m ≤ (1 / 2 : ℝ) ^ (m_pre + 1) :=
          (ceWidth_div_ceGamma_le m).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        have hC_lt : (ceWidth m / ceGamma m) * C_pre ≤ ε / 4 :=
          ((mul_le_mul_of_nonneg_right hrat hC_nn).trans hm_pre_pow.le)
        rw [hsum_eq]
        calc 4 * d * C_pre
            = (ceWidth m / ceGamma m * C_pre) * (4 * d * (ceGamma m / ceWidth m)) := by
              field_simp [(ceGamma_pos m).ne', (ceWidth_pos m).ne']
          _ ≤ (ε / 4) * cePhi d :=
              mul_le_mul hC_lt hphi_ge
                (mul_nonneg (mul_nonneg (by norm_num) hd_pos.le)
                  (div_nonneg (ceGamma_pos m).le (ceWidth_pos m).le))
                (div_nonneg hε.le (by norm_num))
      have htail_bound :
          ∑' k : ℕ, (1 + ε / 4) * (ceGamma (k + K₀) * min 2 (4 * d / ceWidth (k + K₀))) ≤
            (1 + ε / 4) * cePhi d := by
        rw [tsum_mul_left, cePhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hd_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_phi := summable_cePhi_term hd_pos.le
        have hadd := hsum_phi.sum_add_tsum_nat_add K₀
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K₀, ceGamma k * min 2 (4 * d / ceWidth k) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (ceGamma_pos k).le (le_min (by norm_num)
            (div_nonneg (by positivity) (ceWidth_pos k).le))
        linarith
      have htot : |ceProcess u ω - ceProcess v ω| ≤ (1 + ε / 2) * cePhi d := by linarith
      have hratio : (ceProcess u ω - ceProcess v ω) / cePhi d ≤ 1 + ε / 2 :=
        (div_le_iff₀ (cePhi_pos d)).mpr ((le_abs_self _).trans htot)
      exact hratio.trans (by linarith)
  obtain ⟨u₀, hu₀⟩ := hΔ.nonempty
  have hne : {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
      r = (ceProcess u ω - ceProcess v ω) / cePhi |u - v|}.Nonempty :=
    ⟨0, u₀, hu₀, u₀, hu₀, by simpa using hh.1.le, by simp⟩
  exact ⟨⟨1 + ε, hpt⟩, by rw [realUniformModulusSup_def]; exact csSup_le hne hpt⟩

/-- Polynomial lower bound on standard normal upper tail at `c * √(2 * log N)`. -/
theorem normal_tail_nat_lower {N : ℕ} (hN : 2 ^ 36 ≤ N) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    let δ : ℝ := (1 - c ^ 2) / 2
    let C₀ : ℝ := (Real.sqrt (2 * π))⁻¹ * Real.exp (-(c + 1 / 72)) * Real.sqrt δ
    0 < C₀ ∧
      C₀ * (N : ℝ) ^ (-(c ^ 2 + δ)) ≤
        (gaussianReal 0 1).real (Set.Ioi (c * Real.sqrt (2 * Real.log (N : ℝ)))) := by
  intro δ C₀
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  refine ⟨by positivity, ?_⟩
  have hN_ge : (2 : ℝ) ^ (36 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_ge : 36 * Real.log 2 ≤ Real.log (N : ℝ) := by
    calc 36 * Real.log 2 = Real.log ((2 : ℝ) ^ (36 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_ge
  have hlog2 := Real.log_two_gt_d9
  have h2log : 36 < 2 * Real.log (N : ℝ) := by linarith
  let b : ℝ := Real.sqrt (2 * Real.log (N : ℝ))
  have hb_gt6 : 6 < b := (Real.lt_sqrt (by positivity)).mpr (by linarith)
  have hb_pos : 0 < b := by linarith
  have hbsq : b ^ 2 = 2 * Real.log (N : ℝ) :=
    Real.sq_sqrt (mul_nonneg two_pos.le (Real.log_pos hN_gt1).le)
  have hmills := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (s := c * b) (t := 1 / b) 1 (mul_nonneg hc0.le hb_pos.le)
  have hpdf : (Real.sqrt (2 * π))⁻¹ * Real.exp (-(c + 1 / 72)) * (N : ℝ) ^ (-(c ^ 2)) ≤
      gaussianPDFReal 0 1 (c * b + 1 / b) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.rpow_def_of_pos hN_pos,
      mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hdiv_le : 1 / (2 * b ^ 2) ≤ 1 / 72 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hsq_exp : -((c * b + 1 / b) ^ 2 / 2) =
        -(c ^ 2) * (b ^ 2 / 2) - c - 1 / (2 * b ^ 2) := by
      have hbn := hb_pos.ne'; field_simp [hbn]; ring
    have hpow_eq : -(c ^ 2) * (b ^ 2 / 2) = Real.log (N : ℝ) * -(c ^ 2) := by
      rw [hbsq]; ring
    rw [hsq_exp]; linarith
  have hb_le : b ≤ (N : ℝ) ^ δ / Real.sqrt δ := by
    have hlog_bd : Real.log ((N : ℝ) ^ (2 * δ)) ≤ (N : ℝ) ^ (2 * δ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [Real.log_rpow hN_pos] at hlog_bd
    have hsq_le : b ^ 2 ≤ ((N : ℝ) ^ δ / Real.sqrt δ) ^ 2 := by
      rw [hbsq, div_pow, Real.sq_sqrt hδ.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat, mul_comm δ 2, le_div_iff₀ hδ]
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hinv_b : Real.sqrt δ * (N : ℝ) ^ (-δ) ≤ 1 / b := by
    rw [Real.rpow_neg hN_pos.le, le_div_iff₀ hb_pos]
    calc Real.sqrt δ * ((N : ℝ) ^ δ)⁻¹ * b
        ≤ Real.sqrt δ * ((N : ℝ) ^ δ)⁻¹ * ((N : ℝ) ^ δ / Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hb_le (by positivity)
      _ = 1 := by
          field_simp [(Real.sqrt_pos.mpr hδ).ne', (Real.rpow_pos_of_pos hN_pos δ).ne']
  have hrpow_split : (N : ℝ) ^ (-(c ^ 2 + δ)) = (N : ℝ) ^ (-(c ^ 2)) * (N : ℝ) ^ (-δ) := by
    rw [← Real.rpow_add hN_pos]; ring_nf
  refine le_trans ?_ hmills
  calc C₀ * (N : ℝ) ^ (-(c ^ 2 + δ))
      = (Real.sqrt δ * (N : ℝ) ^ (-δ)) *
          ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(c + 1 / 72)) * (N : ℝ) ^ (-(c ^ 2))) := by
          dsimp [C₀]; rw [hrpow_split]; ring
    _ ≤ (1 / b) * gaussianPDFReal 0 1 (c * b + 1 / b) :=
        mul_le_mul hinv_b hpdf (by positivity) (by positivity)

private lemma cePhi_half_width_le {m : ℕ} (hm : 1 ≤ m) :
    cePhi (ceWidth m / 2) ≤ (2 + 3 * (1 / 2 : ℝ) ^ m) * ceGamma m := by
  have hw2_pos : 0 < ceWidth m / 2 := half_pos (ceWidth_pos m)
  rw [cePhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hw2_pos)]
  let f : ℕ → ℝ := fun k ↦ ceGamma k * min 2 (4 * (ceWidth m / 2) / ceWidth k)
  change ∑' k : ℕ, f k ≤ _
  have hsum : Summable f := summable_cePhi_term hw2_pos.le
  rw [← hsum.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ]
  have hsum_gam : ∑ k ∈ Finset.range m, ceGamma k ≤ 1 := by
    have hts : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      have hpow : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
        funext fun k ↦ by rw [pow_succ']
      rw [hpow, tsum_mul_left, tsum_geometric_two]; norm_num
    calc ∑ k ∈ Finset.range m, ceGamma k
        ≤ ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ ceGamma_le_half_pow k
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
          (summable_geometric_two.comp_injective Nat.succ_injective).sum_le_tsum
            (Finset.range m) fun _ _ ↦ by positivity
      _ = 1 := hts
  have hpre : ∑ k ∈ Finset.range m, f k ≤ 2 * (1 / 2 : ℝ) ^ m * ceGamma m := by
    have hsucc_le : ceWidth m / ceWidth (m - 1) ≤ (1 / 2 : ℝ) ^ m * ceGamma m := by
      have h1 := ceWidth_succ_div_ceWidth_ceGamma_le (m - 1)
      rw [Nat.sub_add_cancel hm] at h1
      rwa [div_mul_eq_div_div, div_le_iff₀ (ceGamma_pos m)] at h1
    have hfk : ∀ k ∈ Finset.range m, f k ≤ ceGamma k * (2 * (1 / 2 : ℝ) ^ m * ceGamma m) := by
      intro k hk
      have hkm : k ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      have hw_le : ceWidth (m - 1) ≤ ceWidth k := ceWidth_strictAnti.antitone hkm
      dsimp only [f]
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (ceGamma_pos k).le
      calc 4 * (ceWidth m / 2) / ceWidth k
          = 2 * (ceWidth m / ceWidth k) := by ring
        _ ≤ 2 * (ceWidth m / ceWidth (m - 1)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (ceWidth_pos m).le (ceWidth_pos (m - 1)) hw_le) zero_le_two
        _ ≤ 2 * ((1 / 2 : ℝ) ^ m * ceGamma m) := mul_le_mul_of_nonneg_left hsucc_le zero_le_two
        _ = 2 * (1 / 2 : ℝ) ^ m * ceGamma m := by ring
    calc ∑ k ∈ Finset.range m, f k
        ≤ ∑ k ∈ Finset.range m, ceGamma k * (2 * (1 / 2 : ℝ) ^ m * ceGamma m) :=
          Finset.sum_le_sum hfk
      _ = (∑ k ∈ Finset.range m, ceGamma k) * (2 * (1 / 2 : ℝ) ^ m * ceGamma m) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (2 * (1 / 2 : ℝ) ^ m * ceGamma m) :=
          mul_le_mul_of_nonneg_right hsum_gam (mul_nonneg (by positivity) (ceGamma_pos m).le)
      _ = 2 * (1 / 2 : ℝ) ^ m * ceGamma m := one_mul _
  have hmid : f m = 2 * ceGamma m := by
    dsimp only [f]
    have heq : 4 * (ceWidth m / 2) / ceWidth m = 2 := by
      field_simp [(ceWidth_pos m).ne']; norm_num
    rw [heq, min_self, mul_comm]
  have htail : ∑' j : ℕ, f (j + (m + 1)) ≤ (1 / 2 : ℝ) ^ m * ceGamma m := by
    have hsum_maj : Summable fun j : ℕ ↦
        2 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left
        (ceGamma m * (1 / 4 : ℝ) ^ (m + 1))).mul_left 2
    have hts : ∑' j : ℕ, 2 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j) =
        2 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1)) * (8 / 7) := by
      simp_rw [← mul_assoc]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hle_j : ∀ j : ℕ, f (j + (m + 1)) ≤
        2 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j) := by
      intro j
      dsimp only [f]
      rw [add_comm j (m + 1), mul_comm (ceGamma (m + 1 + j)) _]
      exact mul_le_mul (min_le_left _ _) (ceGamma_succ_add_le m j) (ceGamma_pos _).le zero_le_two
    have hsum_tail := (hsum.comp_injective (add_left_injective (m + 1))).tsum_le_tsum
      hle_j hsum_maj
    have hpow_le : (1 / 4 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hnum : 2 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1)) * (8 / 7) ≤
        (1 / 2 : ℝ) ^ m * ceGamma m := by
      rw [pow_succ']
      calc 2 * (ceGamma m * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m)) * (8 / 7)
          = (4 / 7 : ℝ) * ((1 / 4 : ℝ) ^ m * ceGamma m) := by ring
        _ ≤ 1 * ((1 / 2 : ℝ) ^ m * ceGamma m) :=
            mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hpow_le (ceGamma_pos m).le)
              (mul_nonneg (pow_nonneg (by norm_num) _) (ceGamma_pos m).le) zero_le_one
        _ = (1 / 2 : ℝ) ^ m * ceGamma m := one_mul _
    exact hsum_tail.trans (hts.symm ▸ hnum)
  linarith

private lemma ceProcess_rev1wqu_lower :
    ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P_ce, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
        1 - ε ≤ realUniformModulusSup cePhi Δ (fun t ↦ ceProcess t ω) h := by
  intro Δ hΔ
  obtain ⟨hΔ_sub, _, _⟩ := (isNondegenerateInterval_iff Δ).mp hΔ
  obtain ⟨d₀, hd₀⟩ := hΔ.nonempty
  obtain ⟨a, b, hab, _, _, hIcc_Δ⟩ := hΔ.exists_closed_subinterval_containing hd₀ zero_lt_one
  have ha0 : 0 ≤ a := (hΔ_sub (hIcc_Δ (Set.left_mem_Icc.mpr hab.le))).1
  have hb1 : b ≤ 1 := (hΔ_sub (hIcc_Δ (Set.right_mem_Icc.mpr hab.le))).2
  let lo : ℕ → ℕ := fun m ↦ Nat.ceil (a * (ceCount m : ℝ))
  let hi : ℕ → ℕ := fun m ↦ Nat.floor (b * (ceCount m : ℝ))
  have hhi_le : ∀ m : ℕ, hi m ≤ ceCount m := fun m ↦
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hb1)
  let S : ∀ m : ℕ, Finset (Fin (ceCount m)) := fun m ↦
    (Finset.Ico (lo m) (hi m)).attach.image fun j ↦
      ⟨j.1, lt_of_lt_of_le (Finset.mem_Ico.mp j.2).2 (hhi_le m)⟩
  have hS_card : ∀ m : ℕ, (S m).card = hi m - lo m := fun m ↦ by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by ext; exact Fin.mk.inj h),
      Finset.card_attach, Nat.card_Ico]
  have hS_pts : ∀ {m : ℕ} {i : Fin (ceCount m)}, i ∈ S m →
      (i : ℝ) * ceSpacing m + ceWidth m / 4 ∈ Δ ∧
        (i : ℝ) * ceSpacing m + 3 * ceWidth m / 4 ∈ Δ := by
    intro m i hi_mem
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_Ico] at hi_mem
    obtain ⟨j, ⟨hj_lo, hj_hi⟩, rfl⟩ := hi_mem
    have hN_pos : (0 : ℝ) < (ceCount m : ℝ) := by exact_mod_cast ceCount_pos m
    have hj_ge : a * (ceCount m : ℝ) ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hj_lo)
    have hj_lt : (j : ℝ) + 1 ≤ (hi m : ℝ) := by exact_mod_cast hj_hi
    have hhi_le_b : (hi m : ℝ) ≤ b * (ceCount m : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hN_pos.le)
    have ha_sp : a ≤ (j : ℝ) * ceSpacing m := by
      rw [ceSpacing_apply, mul_one_div, le_div_iff₀ hN_pos]; exact hj_ge
    have hsp_b : ((j : ℝ) + 1) * ceSpacing m ≤ b := by
      rw [ceSpacing_apply, mul_one_div, div_le_iff₀ hN_pos]; exact hj_lt.trans hhi_le_b
    have hsp_pos : 0 < ceSpacing m := ceSpacing_pos m
    have hw_eq : ceWidth m = ceSpacing m / 4 := ceWidth_eq_spacing_div_four m
    refine ⟨hIcc_Δ ⟨by linarith, by linarith⟩, hIcc_Δ ⟨by linarith, by linarith⟩⟩
  have hS_ev : ∀ᶠ m in atTop, (b - a) / 2 * (ceCount m : ℝ) ≤ ((S m).card : ℝ) := by
    have hex_M : ∃ M : ℕ, 4 ≤ (b - a) * (ceCount M : ℝ) := by
      have ht : Tendsto (fun m : ℕ ↦ (b - a) * (ceCount m : ℝ)) atTop atTop := by
        refine Tendsto.const_mul_atTop (sub_pos.mpr hab) ?_
        refine tendsto_atTop_mono (fun m ↦ show (2 : ℝ) ^ m ≤ (ceCount m : ℝ) from by
          exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : m ≤ m + 1)).trans
            (ceCount_ge_two_pow_succ m)) ?_
        exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact (ht.eventually (Filter.eventually_ge_atTop 4)).exists
    obtain ⟨M₀, hM₀⟩ := hex_M
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    have hm_count : (ceCount M₀ : ℝ) ≤ (ceCount m : ℝ) := by
      have hm_nat : ceCount M₀ ≤ ceCount m := by
        rw [ceCount_apply, ceCount_apply]
        exact Nat.pow_le_pow_right (by norm_num)
          (add_le_add (by rw [ceExpA_succ, ceExpA_succ]; gcongr; exact ceExpB_mono hm)
            (by
              rw [ceExpM_succ, ceExpM_succ]
              exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
                (by rw [ceExpA_succ, ceExpA_succ]; gcongr; exact ceExpB_mono hm)))
      exact_mod_cast hm_nat
    have hba_N : 4 ≤ (b - a) * (ceCount m : ℝ) :=
      hM₀.trans (mul_le_mul_of_nonneg_left hm_count (sub_pos.mpr hab).le)
    have hlo_lt : (lo m : ℝ) < a * (ceCount m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg ha0 (Nat.cast_nonneg _))
    have hhi_gt : b * (ceCount m : ℝ) - 1 < (hi m : ℝ) := by
      linarith [Nat.lt_floor_add_one (b * (ceCount m : ℝ))]
    have hdiff : (b - a) / 2 * (ceCount m : ℝ) ≤ (hi m : ℝ) - (lo m : ℝ) := by linarith
    have hle_lohi : lo m ≤ hi m := by
      have hpos : (0 : ℝ) ≤ (hi m : ℝ) - (lo m : ℝ) :=
        (mul_nonneg (by linarith) (Nat.cast_nonneg _)).trans hdiff
      exact_mod_cast show (lo m : ℝ) ≤ (hi m : ℝ) by linarith
    rw [hS_card m, Nat.cast_sub hle_lohi]
    exact hdiff
  have hae_hit : ∀ q : ℕ, ∀ᵐ ω ∂P_ce, ∀ᶠ m in atTop,
      ∃ i ∈ S m, (1 - 1 / ((q : ℝ) + 3)) * Real.sqrt (2 * Real.log (ceCount m : ℝ)) <
        ω (Sum.inr ⟨m, i⟩) := by
    intro q
    let c : ℝ := 1 - 1 / ((q : ℝ) + 3)
    have hc0 : 0 < c := by
      dsimp only [c]
      have : 1 / ((q : ℝ) + 3) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hc1 : c < 1 := by dsimp only [c]; linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 3) by positivity]
    let δc : ℝ := (1 - c ^ 2) / 2
    have hδc : 0 < δc := by dsimp [δc]; nlinarith
    let C₀ : ℝ := (Real.sqrt (2 * π))⁻¹ * Real.exp (-(c + 1 / 72)) * Real.sqrt δc
    have hC₀ : 0 < C₀ := by positivity
    let B : ℕ → Set Ω_ce := fun m ↦
      {ω : Ω_ce | ∀ i ∈ S m, ω (Sum.inr ⟨m, i⟩) ≤ c * Real.sqrt (2 * Real.log (ceCount m : ℝ))}
    have hB_prob : ∀ m : ℕ, P_ce.real (B m) ≤
        Real.exp (-((S m).card : ℝ) * (C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)))) := by
      intro m
      let t : ℝ := c * Real.sqrt (2 * Real.log (ceCount m : ℝ))
      let S' : Finset CEIdx := (S m).image fun i ↦ Sum.inr ⟨m, i⟩
      have hS'_card : S'.card = (S m).card := Finset.card_image_of_injective _
        fun i₁ i₂ h ↦ by cases h; rfl
      have hB_eq : B m = ⋂ e ∈ S', (fun ω : Ω_ce ↦ ω e) ⁻¹' Set.Iic t := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, S',
          Finset.mem_image]
        exact ⟨fun h _ ⟨i, hi, h_eq⟩ ↦ h_eq ▸ h i hi, fun h i hi ↦ h _ ⟨i, hi, rfl⟩⟩
      have hmeas_B : P_ce (B m) = ∏ e ∈ S', P_ce ((fun ω : Ω_ce ↦ ω e) ⁻¹' Set.Iic t) := by
        rw [hB_eq]
        exact iIndepFun_coord_P_ce.measure_inter_preimage_eq_mul S' fun _ _ ↦ measurableSet_Iic
      let p : ℝ := (gaussianReal 0 1).real (Set.Ioi t)
      have hp_compl : ∀ e : CEIdx, P_ce.real ((fun ω : Ω_ce ↦ ω e) ⁻¹' Set.Iic t) = 1 - p := by
        intro e
        rw [Measure.real, ← Measure.map_apply (measurable_pi_apply e) measurableSet_Iic,
          (hasLaw_coord_P_ce e).map_eq]
        change (gaussianReal 0 1).real (Set.Iic t) = 1 - (gaussianReal 0 1).real (Set.Ioi t)
        rw [show Set.Iic t = (Set.Ioi t)ᶜ from Set.compl_Ioi.symm,
          measureReal_compl measurableSet_Ioi]
        simp [Measure.real]
      have hB_real : P_ce.real (B m) = (1 - p) ^ (S m).card := by
        rw [Measure.real, hmeas_B, ENNReal.toReal_prod]
        simp_rw [← Measure.real_def, hp_compl]
        rw [Finset.prod_const, hS'_card]
      have h1mp_nn : 0 ≤ 1 - p := by
        have hp_le1 : p ≤ 1 := by
          have hm1 : (gaussianReal 0 1).real (Set.Ioi t) ≤ (gaussianReal 0 1).real Set.univ :=
            measureReal_mono (Set.subset_univ _) (measure_ne_top (gaussianReal 0 1) _)
          have hu1 : (gaussianReal 0 1).real Set.univ = 1 := by simp [Measure.real]
          change p ≤ (gaussianReal 0 1).real Set.univ at hm1
          linarith
        linarith
      have hp_low : C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)) ≤ p :=
        (normal_tail_nat_lower (le_trans (by norm_num : 2 ^ 36 ≤ 2 ^ 40)
          (ceCount_ge_two_pow_40 m)) hc0 hc1).2
      have h1mp_exp : 1 - p ≤ Real.exp (-(C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)))) :=
        (by linarith [Real.add_one_le_exp (-p)] : 1 - p ≤ Real.exp (-p)).trans
          (Real.exp_le_exp.mpr (by linarith))
      rw [hB_real]
      calc (1 - p) ^ (S m).card
          ≤ (Real.exp (-(C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc))))) ^ (S m).card :=
            pow_le_pow_left₀ h1mp_nn h1mp_exp _
        _ = Real.exp (-((S m).card : ℝ) * (C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_B_real : Summable fun m : ℕ ↦ P_ce.real (B m) := by
      let K : ℝ := (b - a) / 2 * C₀
      have hK_pos : 0 < K := mul_pos (half_pos (sub_pos.mpr hab)) hC₀
      let r : ℝ := (2 : ℝ) ^ (-δc)
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hS_ev
      rw [← summable_nat_add_iff M]
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
        (((summable_geometric_of_lt_one hr0 hr1).mul_left (K⁻¹ * r)).comp_injective
          (add_right_injective M))
      let m := n + M
      have hmS := hM m (Nat.le_add_left M n)
      have hN_pos : (0 : ℝ) < (ceCount m : ℝ) := by exact_mod_cast ceCount_pos m
      have hexp_ge : K * ((2 : ℝ) ^ δc) ^ (m + 1) ≤
          ((S m).card : ℝ) * (C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc))) := by
        have hrpow1 : (ceCount m : ℝ) * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)) =
            (ceCount m : ℝ) ^ δc := by
          have he : (1 : ℝ) + -(c ^ 2 + δc) = δc := by dsimp [δc]; ring
          calc (ceCount m : ℝ) * (ceCount m : ℝ) ^ (-(c ^ 2 + δc))
              = (ceCount m : ℝ) ^ (1 : ℝ) * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)) := by
                rw [Real.rpow_one]
            _ = (ceCount m : ℝ) ^ δc := by rw [← Real.rpow_add hN_pos, he]
        have h2pow : ((2 : ℝ) ^ δc) ^ (m + 1) ≤ (ceCount m : ℝ) ^ δc := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ δc), ← Real.rpow_mul (by norm_num),
            mul_comm δc _, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast ceCount_ge_two_pow_succ m)
            hδc.le
        calc K * ((2 : ℝ) ^ δc) ^ (m + 1)
            ≤ K * (ceCount m : ℝ) ^ δc := mul_le_mul_of_nonneg_left h2pow hK_pos.le
          _ = ((b - a) / 2 * (ceCount m : ℝ)) * (C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc))) := by
              dsimp only [K]; rw [← hrpow1]; ring
          _ ≤ ((S m).card : ℝ) * (C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc))) :=
              mul_le_mul_of_nonneg_right hmS (mul_nonneg hC₀.le (Real.rpow_nonneg hN_pos.le _))
      let x : ℝ := K * ((2 : ℝ) ^ δc) ^ (m + 1)
      have hx_pos : 0 < x := mul_pos hK_pos (pow_pos (by positivity) _)
      have hexp_inv : Real.exp (-x) ≤ x⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hx_pos (by linarith [Real.add_one_le_exp x])
      have hx_inv_eq : x⁻¹ = K⁻¹ * r * r ^ (n + M) := by
        dsimp only [x, r, m]
        rw [mul_inv, ← inv_pow, ← Real.rpow_neg (by norm_num), pow_succ']
        ring
      exact (hB_prob m).trans ((Real.exp_le_exp.mpr (by linarith)).trans (hexp_inv.trans_eq
        (by dsimp only [Function.comp_def]; rw [hx_inv_eq, add_comm])))
    have hB_enn : (∑' m : ℕ, P_ce (B m)) ≠ ∞ := by
      have heq : (fun m ↦ P_ce (B m)) = fun m ↦ ((P_ce.real (B m)).toNNReal : ℝ≥0∞) := by
        ext m; change P_ce (B m) = ENNReal.ofReal (P_ce.real (B m))
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_ce (B m))]
      rw [heq]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum_B_real.toNNReal
    filter_upwards [ae_eventually_notMem hB_enn] with ω hω
    filter_upwards [hω] with m hm
    by_contra hnot
    push Not at hnot
    exact hm hnot
  have hae_c2 : ∀ᵐ ω ∂P_ce, ∀ᶠ k in atTop,
      ceMaxCoord k ω ≤ 2 * Real.sqrt (2 * Real.log (ceCount k : ℝ)) :=
    ae_eventually_ceMaxCoord_le_of_gt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ae_mem_ceGoodSet, hae_c2, ae_all_iff.mpr hae_hit,
      ceProcess_rev1wqu_upper Δ hΔ] with ω hω h_c2 h_hit h_up ε hε
  obtain ⟨δ_up, hδ_up, h_up_prop⟩ := h_up ε hε
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  obtain ⟨q, hq_lt⟩ := exists_nat_one_div_lt (by positivity : 0 < ε₀ / 4)
  have hq_eps : 1 / ((q : ℝ) + 3) < ε₀ / 4 :=
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (q : ℝ) + 1) (by linarith)).trans_lt
      (by simpa [one_div] using hq_lt)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp h_c2
  let C_pre : ℝ := ∑ k ∈ Finset.range K₁, ceBeta k * ceMaxCoord k ω / ceWidth k
  have hC_nn : 0 ≤ C_pre := Finset.sum_nonneg fun k _ ↦
    div_nonneg (mul_nonneg (ceBeta_pos k).le (ceMaxCoord_nonneg k ω)) (ceWidth_pos k).le
  obtain ⟨M_pow, hM_pow⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually
      (Iio_mem_nhds (div_pos (by positivity : 0 < ε₀ / 4) (by positivity : 0 < C_pre + 6))))
  obtain ⟨M_hit, hM_hit⟩ := Filter.eventually_atTop.mp (h_hit q)
  let M₀ : ℕ := max (max K₁ 1) (max M_pow M_hit)
  let δ : ℝ := min (ceWidth M₀ / 2) δ_up
  have hδ : 0 < δ := lt_min (half_pos (ceWidth_pos M₀)) hδ_up
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  have hbdd := (h_up_prop h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩).1
  obtain ⟨m₁, hm₁_ge, hm₁_lt, _⟩ :=
    exists_ceWidth_bracket hh.1 (hh.2.le.trans (min_le_left _ _))
  let m := m₁ + 1
  have hm_ge_M0 : M₀ ≤ m := hm₁_ge.trans (Nat.le_succ m₁)
  have hK₁_le : K₁ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm_ge_M0)
  have h1_le : 1 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm_ge_M0)
  have hMpow_le : M_pow ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm_ge_M0)
  have hMhit_le : M_hit ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm_ge_M0)
  obtain ⟨i, hi_mem, hi_gt⟩ := hM_hit m hMhit_le
  let u : ℝ := (i : ℝ) * ceSpacing m + ceWidth m / 4
  let v : ℝ := (i : ℝ) * ceSpacing m + 3 * ceWidth m / 4
  have hu_mem : u ∈ Δ := (hS_pts hi_mem).1
  have hv_mem : v ∈ Δ := (hS_pts hi_mem).2
  have huv_abs : |u - v| = ceWidth m / 2 := by
    have heq : u - v = -(ceWidth m / 2) := by dsimp [u, v]; ring
    rw [heq, abs_neg, abs_of_pos (half_pos (ceWidth_pos m))]
  have huv_le : |u - v| ≤ h := huv_abs ▸ hm₁_lt.le
  let T : ℕ → ℝ := fun k ↦ ceBeta k * (ceLevelSum k u ω - ceLevelSum k v ω)
  have hsum_T_abs : Summable fun k ↦ |T k| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (((mem_ceGoodSet_iff ω).mp hω).mul_left 2)
    dsimp only [T]
    rw [abs_mul, abs_of_pos (ceBeta_pos k)]
    calc ceBeta k * |ceLevelSum k u ω - ceLevelSum k v ω|
        ≤ ceBeta k * (min 2 (4 * |u - v| / ceWidth k) * ceMaxCoord k ω) :=
          mul_le_mul_of_nonneg_left (ceLevelSum_sub_abs_le k u v ω) (ceBeta_pos k).le
      _ ≤ ceBeta k * (2 * ceMaxCoord k ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (ceMaxCoord_nonneg k ω)) (ceBeta_pos k).le
      _ = 2 * (ceBeta k * ceMaxCoord k ω) := by ring
  have hsum_T : Summable T := hsum_T_abs.of_abs
  have hsplit : ceProcess u ω - ceProcess v ω =
      (∑ k ∈ Finset.range K₁, T k) + (∑ k ∈ Finset.Ico K₁ m, T k) + T m +
        ∑' j : ℕ, T (j + (m + 1)) := by
    rw [ceProcess_sub_eq_tsum hω u v]
    change ∑' k : ℕ, T k = _
    rw [← hsum_T.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ,
      ← Finset.sum_range_add_sum_Ico T hK₁_le]
  have hTm : 2 * (1 - ε₀ / 4) * ceGamma m < T m := by
    dsimp only [T, u, v]
    rw [ceLevelSum_at_quarter, ceLevelSum_at_three_quarters, sub_neg_eq_add, ← two_mul]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (ceCount m : ℝ)) :=
      Real.sqrt_pos.mpr (by linarith [log_ceCount_pos m])
    have h1 : (1 - 1 / ((q : ℝ) + 3)) * ceGamma m < ceBeta m * ω (Sum.inr ⟨m, i⟩) := by
      rw [ceBeta_apply, div_mul_eq_mul_div]
      calc (1 - 1 / ((q : ℝ) + 3)) * ceGamma m
          = ceGamma m * ((1 - 1 / ((q : ℝ) + 3)) *
              Real.sqrt (2 * Real.log (ceCount m : ℝ))) /
              Real.sqrt (2 * Real.log (ceCount m : ℝ)) := by
            field_simp [hsqrt_pos.ne']
        _ < ceGamma m * ω (Sum.inr ⟨m, i⟩) / Real.sqrt (2 * Real.log (ceCount m : ℝ)) := by
            gcongr; exact ceGamma_pos m
    have h2 : (1 - ε₀ / 4) * ceGamma m ≤ (1 - 1 / ((q : ℝ) + 3)) * ceGamma m := by
      gcongr; exact (ceGamma_pos m).le
    linarith
  have hK₁_bd : |∑ k ∈ Finset.range K₁, T k| ≤ (1 / 2 : ℝ) ^ m * C_pre * ceGamma m := by
    have hpt : ∀ k ∈ Finset.range K₁, |T k| ≤
        2 * ceWidth m * (ceBeta k * ceMaxCoord k ω / ceWidth k) := fun k _ ↦ by
      dsimp only [T]
      rw [abs_mul, abs_of_pos (ceBeta_pos k)]
      calc ceBeta k * |ceLevelSum k u ω - ceLevelSum k v ω|
          ≤ ceBeta k * (min 2 (4 * |u - v| / ceWidth k) * ceMaxCoord k ω) :=
            mul_le_mul_of_nonneg_left (ceLevelSum_sub_abs_le k u v ω) (ceBeta_pos k).le
        _ ≤ ceBeta k * ((4 * (ceWidth m / 2) / ceWidth k) * ceMaxCoord k ω) := by
            rw [huv_abs]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _)
              (ceMaxCoord_nonneg k ω)) (ceBeta_pos k).le
        _ = 2 * ceWidth m * (ceBeta k * ceMaxCoord k ω / ceWidth k) := by ring
    calc |∑ k ∈ Finset.range K₁, T k|
        ≤ ∑ k ∈ Finset.range K₁, |T k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K₁, 2 * ceWidth m * (ceBeta k * ceMaxCoord k ω / ceWidth k) :=
          Finset.sum_le_sum hpt
      _ = 2 * ceWidth m * C_pre := by dsimp only [C_pre]; rw [← Finset.mul_sum]
      _ ≤ 2 * ((1 / 2 : ℝ) ^ (m + 1) * ceGamma m) * C_pre := by
          have hw := (div_le_iff₀ (ceGamma_pos m)).mp (ceWidth_div_ceGamma_le m)
          gcongr
      _ = (1 / 2 : ℝ) ^ m * C_pre * ceGamma m := by rw [pow_succ']; ring
  have hIco_bd : |∑ k ∈ Finset.Ico K₁ m, T k| ≤ 4 * (1 / 2 : ℝ) ^ m * ceGamma m := by
    have hsucc_le : ceWidth m / ceWidth (m - 1) ≤ (1 / 2 : ℝ) ^ m * ceGamma m := by
      have h1 := ceWidth_succ_div_ceWidth_ceGamma_le (m - 1)
      rw [Nat.sub_add_cancel h1_le] at h1
      rwa [div_mul_eq_div_div, div_le_iff₀ (ceGamma_pos m)] at h1
    have hsum_gam : ∑ k ∈ Finset.Ico K₁ m, ceGamma k ≤ 1 := by
      have hsub : ∑ k ∈ Finset.Ico K₁ m, ceGamma k ≤ ∑ k ∈ Finset.range m, ceGamma k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
          (Finset.mem_Ico.mp hk).2) fun k _ _ ↦ (ceGamma_pos k).le
      have hts : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
        have hpow : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
          funext fun k ↦ by rw [pow_succ']
        rw [hpow, tsum_mul_left, tsum_geometric_two]; norm_num
      calc ∑ k ∈ Finset.Ico K₁ m, ceGamma k
          ≤ ∑ k ∈ Finset.range m, ceGamma k := hsub
        _ ≤ ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) :=
            Finset.sum_le_sum fun k _ ↦ ceGamma_le_half_pow k
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
            (summable_geometric_two.comp_injective Nat.succ_injective).sum_le_tsum
              (Finset.range m) fun _ _ ↦ by positivity
        _ = 1 := hts
    have hpt : ∀ k ∈ Finset.Ico K₁ m, |T k| ≤ ceGamma k * (4 * (1 / 2 : ℝ) ^ m * ceGamma m) := by
      intro k hk
      obtain ⟨hk_ge, hk_lt⟩ := Finset.mem_Ico.mp hk
      have hk_beta : ceBeta k * ceMaxCoord k ω ≤ 2 * ceGamma k := by
        have h1 := hK₁ k hk_ge
        have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (ceCount k : ℝ)) :=
          Real.sqrt_pos.mpr (by linarith [log_ceCount_pos k])
        rw [ceBeta_apply]
        calc ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) * ceMaxCoord k ω
            ≤ ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) *
                (2 * Real.sqrt (2 * Real.log (ceCount k : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (ceGamma_pos k).le hsqrt_pos.le)
          _ = 2 * ceGamma k := by field_simp
      have hw_le : ceWidth (m - 1) ≤ ceWidth k := ceWidth_strictAnti.antitone (by omega)
      dsimp only [T]
      rw [abs_mul, abs_of_pos (ceBeta_pos k)]
      calc ceBeta k * |ceLevelSum k u ω - ceLevelSum k v ω|
          ≤ ceBeta k * (min 2 (4 * |u - v| / ceWidth k) * ceMaxCoord k ω) :=
            mul_le_mul_of_nonneg_left (ceLevelSum_sub_abs_le k u v ω) (ceBeta_pos k).le
        _ ≤ (ceBeta k * ceMaxCoord k ω) * (4 * (ceWidth m / 2) / ceWidth k) := by
            rw [huv_abs, mul_comm (min _ _) _, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (min_le_right _ _)
              (mul_nonneg (ceBeta_pos k).le (ceMaxCoord_nonneg k ω))
        _ ≤ (2 * ceGamma k) * (2 * (ceWidth m / ceWidth (m - 1))) := by
            refine mul_le_mul hk_beta ?_
              (div_nonneg (mul_nonneg (by norm_num) (div_nonneg (ceWidth_pos m).le zero_le_two))
                (ceWidth_pos k).le)
              (mul_nonneg zero_le_two (ceGamma_pos k).le)
            calc 4 * (ceWidth m / 2) / ceWidth k = 2 * (ceWidth m / ceWidth k) := by ring
              _ ≤ 2 * (ceWidth m / ceWidth (m - 1)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left (ceWidth_pos m).le (ceWidth_pos (m - 1)) hw_le)
                    zero_le_two
        _ ≤ (2 * ceGamma k) * (2 * ((1 / 2 : ℝ) ^ m * ceGamma m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsucc_le zero_le_two)
              (mul_nonneg zero_le_two (ceGamma_pos k).le)
        _ = ceGamma k * (4 * (1 / 2 : ℝ) ^ m * ceGamma m) := by ring
    calc |∑ k ∈ Finset.Ico K₁ m, T k|
        ≤ ∑ k ∈ Finset.Ico K₁ m, |T k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico K₁ m, ceGamma k * (4 * (1 / 2 : ℝ) ^ m * ceGamma m) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.Ico K₁ m, ceGamma k) * (4 * (1 / 2 : ℝ) ^ m * ceGamma m) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (4 * (1 / 2 : ℝ) ^ m * ceGamma m) :=
          mul_le_mul_of_nonneg_right hsum_gam (mul_nonneg (by positivity) (ceGamma_pos m).le)
      _ = 4 * (1 / 2 : ℝ) ^ m * ceGamma m := one_mul _
  have htail_bd : |∑' j : ℕ, T (j + (m + 1))| ≤ 2 * (1 / 2 : ℝ) ^ m * ceGamma m := by
    have hsum_maj : Summable fun j : ℕ ↦
        4 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left
        (ceGamma m * (1 / 4 : ℝ) ^ (m + 1))).mul_left 4
    have hts : ∑' j : ℕ, 4 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j) =
        4 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1)) * (8 / 7) := by
      simp_rw [← mul_assoc]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hle_j : ∀ j : ℕ, |T (j + (m + 1))| ≤
        4 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j) := by
      intro j
      have hj_K : K₁ ≤ j + (m + 1) := by omega
      have hj_beta : ceBeta (j + (m + 1)) * ceMaxCoord (j + (m + 1)) ω ≤
          2 * ceGamma (j + (m + 1)) := by
        have h1 := hK₁ (j + (m + 1)) hj_K
        have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (ceCount (j + (m + 1)) : ℝ)) :=
          Real.sqrt_pos.mpr (by linarith [log_ceCount_pos (j + (m + 1))])
        rw [ceBeta_apply]
        calc ceGamma (j + (m + 1)) / Real.sqrt (2 * Real.log (ceCount (j + (m + 1)) : ℝ)) *
              ceMaxCoord (j + (m + 1)) ω
            ≤ ceGamma (j + (m + 1)) / Real.sqrt (2 * Real.log (ceCount (j + (m + 1)) : ℝ)) *
                (2 * Real.sqrt (2 * Real.log (ceCount (j + (m + 1)) : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (ceGamma_pos _).le hsqrt_pos.le)
          _ = 2 * ceGamma (j + (m + 1)) := by field_simp
      dsimp only [T]
      rw [abs_mul, abs_of_pos (ceBeta_pos _)]
      calc ceBeta (j + (m + 1)) * |ceLevelSum (j + (m + 1)) u ω - ceLevelSum (j + (m + 1)) v ω|
          ≤ ceBeta (j + (m + 1)) * (2 * ceMaxCoord (j + (m + 1)) ω) := by
            refine mul_le_mul_of_nonneg_left ((ceLevelSum_sub_abs_le _ u v ω).trans ?_)
              (ceBeta_pos _).le
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (ceMaxCoord_nonneg _ ω)
        _ = 2 * (ceBeta (j + (m + 1)) * ceMaxCoord (j + (m + 1)) ω) := by ring
        _ ≤ 2 * (2 * ceGamma (j + (m + 1))) := mul_le_mul_of_nonneg_left hj_beta zero_le_two
        _ = 4 * ceGamma (m + 1 + j) := by rw [add_comm j (m + 1)]; ring
        _ ≤ 4 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left (ceGamma_succ_add_le m j) (by norm_num)
    have htri : |∑' j : ℕ, T (j + (m + 1))| ≤ ∑' j : ℕ, |T (j + (m + 1))| := by
      have hsub : Summable fun j : ℕ ↦ ‖T (j + (m + 1))‖ := by
        simpa only [Real.norm_eq_abs, Function.comp_def] using
          hsum_T_abs.comp_injective (add_left_injective (m + 1))
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub
    have htsum_le := htri.trans
      ((hsum_T_abs.comp_injective (add_left_injective (m + 1))).tsum_le_tsum hle_j hsum_maj)
    have hpow_le : (1 / 4 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hnum : 4 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1)) * (8 / 7) ≤
        2 * (1 / 2 : ℝ) ^ m * ceGamma m := by
      rw [pow_succ']
      calc 4 * (ceGamma m * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m)) * (8 / 7)
          = (8 / 7 : ℝ) * ((1 / 4 : ℝ) ^ m * ceGamma m) := by ring
        _ ≤ 2 * ((1 / 2 : ℝ) ^ m * ceGamma m) :=
            mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hpow_le (ceGamma_pos m).le)
              (mul_nonneg (pow_nonneg (by norm_num) _) (ceGamma_pos m).le) zero_le_two
        _ = 2 * (1 / 2 : ℝ) ^ m * ceGamma m := by ring
    exact htsum_le.trans (hts.symm ▸ hnum)
  have hpow_m : (1 / 2 : ℝ) ^ m < (ε₀ / 4) / (C_pre + 6) := hM_pow m hMpow_le
  have hpow_mul : (C_pre + 6) * (1 / 2 : ℝ) ^ m < ε₀ / 4 :=
    (lt_div_iff₀' (by positivity : 0 < C_pre + 6)).mp hpow_m
  have h3_mul : 3 * (1 / 2 : ℝ) ^ m < ε₀ / 4 := by
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  have hnum_low : (2 - 3 * ε₀ / 4) * ceGamma m ≤ ceProcess u ω - ceProcess v ω := by
    have h1 := neg_le_of_abs_le hK₁_bd
    have h2 := neg_le_of_abs_le hIco_bd
    have h3 := neg_le_of_abs_le htail_bd
    have h4 : (C_pre + 6) * (1 / 2 : ℝ) ^ m * ceGamma m ≤ (ε₀ / 4) * ceGamma m :=
      mul_le_mul_of_nonneg_right hpow_mul.le (ceGamma_pos m).le
    rw [hsplit]
    linarith
  have hden_up : cePhi |u - v| ≤ (2 + ε₀ / 4) * ceGamma m := by
    rw [huv_abs]
    refine (cePhi_half_width_le h1_le).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (ceGamma_pos m).le
  have hratio_low : 1 - ε₀ ≤ (ceProcess u ω - ceProcess v ω) / cePhi |u - v| := by
    rw [le_div_iff₀ (cePhi_pos |u - v|)]
    calc (1 - ε₀) * cePhi |u - v|
        ≤ (1 - ε₀) * ((2 + ε₀ / 4) * ceGamma m) :=
          mul_le_mul_of_nonneg_left hden_up (by linarith [min_le_right ε (1 / 2)])
      _ ≤ (2 - 3 * ε₀ / 4) * ceGamma m := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε₀]) (ceGamma_pos m).le
      _ ≤ ceProcess u ω - ceProcess v ω := hnum_low
  have hle_sup : (ceProcess u ω - ceProcess v ω) / cePhi |u - v| ≤
      realUniformModulusSup cePhi Δ (fun t ↦ ceProcess t ω) h := by
    rw [realUniformModulusSup_def]
    exact le_csSup hbdd ⟨u, hu_mem, v, hv_mem, huv_le, rfl⟩
  linarith [min_le_left ε (1 / 2)]

/-- Verification of `(rev.1wqu)` for `ceProcess` with modulus `cePhi` on every non-degenerate
subinterval `Δ ⊆ [0, 1]`. -/
theorem ceProcess_rev1wqu :
    ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P_ce, Tendsto (realUniformModulusSup cePhi Δ (fun t ↦ ceProcess t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  intro Δ hΔ
  filter_upwards [ceProcess_rev1wqu_upper Δ hΔ, ceProcess_rev1wqu_lower Δ hΔ] with ω hup hlow
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hup (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hlow (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh_pos hh_ball ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_ball
  have hu := (h₁ h ⟨hh_pos, hh_ball.trans_le (min_le_left _ _)⟩).2
  have hl := h₂ h ⟨hh_pos, hh_ball.trans_le (min_le_right _ _)⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2106_00542
