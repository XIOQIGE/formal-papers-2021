/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import Papers.arxiv_2111_11081.DiophantineBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pethő's Main Diophantine Inequality (Theorem 1.1) and Finiteness Corollary (Corollary 1.2)

This module formalizes Section 3 of Attila Pethő, *"Common values of a class of linear
recurrences"*, `arXiv:2111.11081`:

- `petho_main_inequality` (Theorem 1.1, ``): Under `PethoCharacteristicPairHyp`,
  for integer linear recurrences $(a_n), (b_m)$ whose minimal polynomials vanish at the dominant
  roots $\alpha, \beta$, there exists a positive threshold $c_{0,\min} > 0$ such that for every
  $c_0 > c_{0,\min}$ there exists $c_1 > 0$ with
  $$|a_n - b_m| > |a_n|^{1 - (c_0 \log^2 n)/n}$$
  for all $n, m \in \mathbb{N}$ with $\max\{n, m\} > c_1$.
- `finite_common_values_of_pethoCharacteristicPairHyp` (Corollary 1.2, ``): Under
  the same hypotheses, the set of common index pairs $\{(n, m) \in \mathbb{N}^2 : a_n = b_m\}$ is
  finite.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Polynomial Topology NumberField IntermediateField Height

namespace Papers.arxiv_2111_11081

/-! ### 1. Combined Complex Asymptotics (`\eqref{e:komplexkorlat3}`) -/

lemma exists_complex_rec_abs_bounds {B : ℤ[X]} (hB_monic : B.Monic)
    {β : ℂ} (hB_pair : HasSimpleConjugateDominantPair (B.map (algebraMap ℤ ℂ)) β)
    (hβ_gt : 1 < ‖β‖) (hnot_conj : ¬ IsOfFinOrder (starRingEnd ℂ β / β))
    {b : ℕ → ℤ} (hB_sol : (LinearRecurrence.ofMonic B).IsSolution b)
    (hβ_min : ((LinearRecurrence.minCharPoly (fun n ↦ (b n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot β) :
    ∃ (B₁ : ℂ) (δ_b c₅ c₆ c₇ : ℝ) (M_bm : ℕ),
      B₁ ≠ 0 ∧ IsAlgebraic ℚ B₁ ∧
      0 < δ_b ∧ δ_b < 1 ∧ 0 < c₅ ∧ 0 < c₆ ∧ 0 < c₇ ∧ 3 ≤ M_bm ∧
      ∀ m ≥ M_bm,
        ‖(b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
          c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) ∧
        ‖β‖ ^ ((m : ℝ) - c₆ * Real.log m) ≤
          ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ∧
        ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ≤ c₇ * ‖β‖ ^ m ∧
        ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) ≤ |(b m : ℝ)| ∧
        |(b m : ℝ)| ≤ 2 * c₇ * ‖β‖ ^ m := by
  obtain ⟨B₁, δ_b, c₅, M_b, hB₁_ne, hB₁_mem, hδ_b_pos, hδ_b_lt, hc₅_pos, hrem⟩ :=
    exists_complex_dominant_binet_asymptotics hB_monic hB_pair hβ_gt hB_sol hβ_min
  have hβ_alg : IsAlgebraic ℚ β := by
    refine ⟨B.map (algebraMap ℤ ℚ), (hB_monic.map _).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.eval_map]
    exact hB_pair.isRoot.eq_zero
  have hB₁_alg : IsAlgebraic ℚ B₁ := isAlgebraic_of_mem_adjoin_pair hβ_alg hB₁_mem
  obtain ⟨c₆, c₇, M₀, hc₆_pos, hc₇_pos, hbaker⟩ :=
    exists_baker_lower_bound_complex_pair hB₁_ne hB₁_alg hβ_alg hβ_gt hnot_conj
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_gt
  have hlogβ_pos : 0 < Real.log ‖β‖ := Real.log_pos hβ_gt
  have hlim_upper : Tendsto (fun m : ℕ ↦ c₅ * ‖β‖ ^ ((δ_b - 1) * (m : ℝ))) atTop (nhds 0) := by
    have hq_pos : 0 < ‖β‖ ^ (δ_b - 1) := Real.rpow_pos_of_pos hβ_pos _
    have hq_lt : ‖β‖ ^ (δ_b - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hβ_gt (by linarith)
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul c₅
    rw [mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hlim_upper.eventually (gt_mem_nhds hc₇_pos))
  have hlim_log : Tendsto (fun m : ℕ ↦ c₆ * Real.log (m : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc₆_pos (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (hlim_log.eventually (eventually_ge_atTop (Real.log 2 / Real.log ‖β‖)))
  have hlim_sub : Tendsto (fun m : ℕ ↦ c₅ * ‖β‖ ^ ((δ_b - 1) * (m : ℝ) + 2 * c₆ * Real.log m))
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (Real.rpow_pos_of_pos hβ_pos ((δ_b - 1) / 2)).le
            (Real.rpow_lt_one_of_one_lt_of_neg hβ_gt (by linarith))).const_mul c₅)
    have hlim_exp : Tendsto
        (fun m : ℕ ↦ ((δ_b - 1) / 2) * (m : ℝ) + 2 * c₆ * Real.log m) atTop atBot := by
      have hratio : Tendsto (fun m : ℕ ↦ (2 * c₆ * Real.log m) / (m : ℝ)) atTop (nhds 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ (2 * c₆) * (Real.log x ^ 1 / (1 * x + 0)))
            atTop (nhds 0) := by
          simpa only [mul_zero] using
            (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (2 * c₆)
        refine (h0.comp tendsto_natCast_atTop_atTop).congr fun m ↦ ?_
        simp [pow_one, mul_div_assoc]
      obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp
        (hratio.eventually (gt_mem_nhds (by linarith : 0 < (1 - δ_b) / 4)))
      refine tendsto_atBot_mono' atTop ?_
        (Tendsto.const_mul_atTop_of_neg (by linarith : (δ_b - 1) / 4 < 0)
          tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop (max N_r 1)] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h1 := (div_lt_iff₀ hm_pos).mp (hN_r m (le_of_max_le_left hm))
      linarith
    filter_upwards [hlim_exp.eventually (eventually_le_atBot 0)] with m hm
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ_gt.le ?_) hc₅_pos.le
    linarith
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp (hlim_sub.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨B₁, δ_b, c₅, c₆, c₇, max M_b (max M₀ (max M₁ (max M₂ (max M₃ 3)))),
    hB₁_ne, hB₁_alg, hδ_b_pos, hδ_b_lt, hc₅_pos, hc₆_pos, hc₇_pos,
    by omega, fun m hm ↦ ?_⟩
  have hm_b : M_b ≤ m := le_of_max_le_left hm
  have hm_0 : M₀ ≤ m := le_of_max_le_left (le_of_max_le_right hm)
  have hm_1 : M₁ ≤ m := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hm))
  have hm_2 : M₂ ≤ m :=
    le_of_max_le_left (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hm)))
  have hm_3 : M₃ ≤ m :=
    le_of_max_le_left (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right
      (le_of_max_le_right hm))))
  obtain ⟨hb_lo, hb_hi⟩ := hbaker m hm_0
  have hrem_m := hrem m hm_b
  have hbm_hi : |(b m : ℝ)| ≤ 2 * c₇ * ‖β‖ ^ m := by
    have hnorm_bm : |(b m : ℝ)| = ‖(b m : ℂ)‖ := by simp
    have hc5_le : c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) ≤ c₇ * ‖β‖ ^ m := by
      have h1 := (hM₁ m hm_1).le
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hβ_pos.le m)
      calc c₅ * ‖β‖ ^ (δ_b * (m : ℝ))
          = c₅ * ‖β‖ ^ ((δ_b - 1) * (m : ℝ)) * ‖β‖ ^ m := by
            rw [mul_assoc, ← Real.rpow_natCast ‖β‖ m, ← Real.rpow_add hβ_pos]
            ring_nf
        _ ≤ c₇ * ‖β‖ ^ m := h2
    calc |(b m : ℝ)| = ‖(b m : ℂ)‖ := hnorm_bm
      _ ≤ ‖(b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ +
            ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ := by
          have htri := norm_add_le
            ((b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m))
            (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)
          rw [sub_add_cancel] at htri
          exact htri
      _ ≤ c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) + c₇ * ‖β‖ ^ m := add_le_add hrem_m hb_hi
      _ ≤ c₇ * ‖β‖ ^ m + c₇ * ‖β‖ ^ m := add_le_add hc5_le le_rfl
      _ = 2 * c₇ * ‖β‖ ^ m := by ring
  have hbm_lo : ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) ≤ |(b m : ℝ)| := by
    have hnorm_bm : |(b m : ℝ)| = ‖(b m : ℂ)‖ := by simp
    have h2_le : (2 : ℝ) ≤ ‖β‖ ^ (c₆ * Real.log m) := by
      rw [Real.rpow_def_of_pos hβ_pos, ← Real.exp_log two_pos]
      refine Real.exp_le_exp.mpr ?_
      have := (div_le_iff₀ hlogβ_pos).mp (hM₂ m hm_2)
      linarith
    have hc5_sub : c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) ≤
        ‖β‖ ^ ((m : ℝ) - c₆ * Real.log m) - ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) := by
      have hfac : ‖β‖ ^ ((m : ℝ) - c₆ * Real.log m) - ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) =
          ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) * (‖β‖ ^ (c₆ * Real.log m) - 1) := by
        rw [mul_sub, mul_one, ← Real.rpow_add hβ_pos]
        ring_nf
      have h1 : c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) ≤ ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) := by
        have h0 := (hM₃ m hm_3).le
        have hpos_rpow : 0 < ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) :=
          Real.rpow_pos_of_pos hβ_pos _
        calc c₅ * ‖β‖ ^ (δ_b * (m : ℝ))
            = c₅ * ‖β‖ ^ ((δ_b - 1) * (m : ℝ) + 2 * c₆ * Real.log m) *
                ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) := by
              rw [mul_assoc, ← Real.rpow_add hβ_pos]
              ring_nf
          _ ≤ 1 * ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) :=
              mul_le_mul_of_nonneg_right h0 hpos_rpow.le
          _ = ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) := one_mul _
      rw [hfac]
      nlinarith [Real.rpow_pos_of_pos hβ_pos ((m : ℝ) - 2 * c₆ * Real.log m)]
    have htri : ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ -
        ‖(b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
          ‖(b m : ℂ)‖ := by
      have h1 := norm_add_le (b m : ℂ)
        ((B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m) - (b m : ℂ))
      rw [add_sub_cancel, norm_sub_rev] at h1
      linarith
    rw [hnorm_bm]
    linarith
  exact ⟨hrem_m, hb_lo, hb_hi, hbm_lo, hbm_hi⟩

/-! ### 2. Small-`m` Exclusion and Case I / Case II Bounds (`\eqref{e:n-m delta}`) -/

private lemma exists_rpow_an_upper_bound {a : ℕ → ℤ} {α c₃ c₄ : ℝ} (hα_gt : 1 < |α|)
    (hc₃_pos : 0 < c₃) (hc₄_pos : 0 < c₄) {N_a : ℕ}
    (ha_bounds : ∀ n ≥ N_a, c₃ * |α| ^ n ≤ |(a n : ℝ)| ∧ |(a n : ℝ)| ≤ c₄ * |α| ^ n)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) :
    ∃ (C_pow : ℝ) (N_pow : ℕ),
      0 < C_pow ∧ max N_a 3 ≤ N_pow ∧
      ∀ n ≥ N_pow,
        |(a n : ℝ)| ^ ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) ≤
          C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) := by
  have hα_pos : 0 < |α| := zero_lt_one.trans hα_gt
  have hratio : Tendsto (fun n : ℕ ↦ (c₀ * (Real.log (n : ℝ)) ^ 2) / (n : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ c₀ * (Real.log x ^ 2 / (1 * x + 0))) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul c₀
    refine (h0.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, one_mul, add_zero]
    ring
  obtain ⟨N_r, hN_r⟩ :=
    eventually_atTop.mp (hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let C_pow : ℝ := c₄ * max 1 (c₃ ^ (-1 / 2 : ℝ))
  refine ⟨C_pow, max N_a (max N_r 3), by positivity, by omega, fun n hn ↦ ?_⟩
  have hn_a : N_a ≤ n := le_of_max_le_left hn
  have hn_r : N_r ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn_3 : 3 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨ha_lo, ha_hi⟩ := ha_bounds n hn_a
  have hbase_lo_pos : 0 < c₃ * |α| ^ n := mul_pos hc₃_pos (pow_pos hα_pos n)
  have han_pos : 0 < |(a n : ℝ)| := hbase_lo_pos.trans_le ha_lo
  have hfrac_nonneg : 0 ≤ c₀ * (Real.log n) ^ 2 / (n : ℝ) := by positivity
  have hfrac_lt : c₀ * (Real.log n) ^ 2 / (n : ℝ) < 1 / 2 := hN_r n hn_r
  have hneg_le : -c₀ * (Real.log n) ^ 2 / (n : ℝ) ≤ 0 := by
    have h1 : -c₀ * (Real.log n) ^ 2 / (n : ℝ) = -(c₀ * (Real.log n) ^ 2 / (n : ℝ)) := by ring
    linarith
  have hneg_ge : (-1 / 2 : ℝ) ≤ -c₀ * (Real.log n) ^ 2 / (n : ℝ) := by
    have h1 : -c₀ * (Real.log n) ^ 2 / (n : ℝ) = -(c₀ * (Real.log n) ^ 2 / (n : ℝ)) := by ring
    linarith
  have hsplit : |(a n : ℝ)| ^ ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) =
      |(a n : ℝ)| * |(a n : ℝ)| ^ (-c₀ * (Real.log n) ^ 2 / (n : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add han_pos, Real.rpow_one]
    congr 1
    ring
  have hpow_le : |(a n : ℝ)| ^ (-c₀ * (Real.log n) ^ 2 / (n : ℝ)) ≤
      (c₃ * |α| ^ n) ^ (-c₀ * (Real.log n) ^ 2 / (n : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hbase_lo_pos ha_lo hneg_le
  have hc3_le : c₃ ^ (-c₀ * (Real.log n) ^ 2 / (n : ℝ)) ≤ max 1 (c₃ ^ (-1 / 2 : ℝ)) := by
    rcases le_total 1 c₃ with hc3_ge1 | hc3_lt1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hc3_ge1 hneg_le).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hc₃_pos hc3_lt1 hneg_ge).trans
        (le_max_right _ _)
  rw [hsplit]
  calc |(a n : ℝ)| * |(a n : ℝ)| ^ (-c₀ * (Real.log n) ^ 2 / (n : ℝ))
      ≤ (c₄ * |α| ^ n) * (c₃ * |α| ^ n) ^ (-c₀ * (Real.log n) ^ 2 / (n : ℝ)) :=
        mul_le_mul ha_hi hpow_le (Real.rpow_nonneg han_pos.le _) (by positivity)
    _ = c₄ * c₃ ^ (-c₀ * (Real.log n) ^ 2 / (n : ℝ)) *
          (|α| ^ (n : ℝ) * |α| ^ ((n : ℝ) * (-c₀ * (Real.log n) ^ 2 / (n : ℝ)))) := by
        rw [Real.mul_rpow hc₃_pos.le (pow_nonneg hα_pos.le n), ← Real.rpow_natCast |α| n,
          ← Real.rpow_mul hα_pos.le]
        ring
    _ ≤ C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) := by
        have hexp : (n : ℝ) + (n : ℝ) * (-c₀ * (Real.log n) ^ 2 / (n : ℝ)) =
            (n : ℝ) - c₀ * (Real.log n) ^ 2 := by
          field_simp [hn_pos.ne']
          ring
        rw [← Real.rpow_add hα_pos, hexp]
        have h1 : c₄ * c₃ ^ (-c₀ * (Real.log n) ^ 2 / (n : ℝ)) ≤ C_pow :=
          mul_le_mul_of_nonneg_left hc3_le hc₄_pos.le
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hα_pos.le _)

private lemma tendsto_rpow_neg_mul_log2_zero {α c : ℝ} (hα_gt : 1 < |α|) (hc_pos : 0 < c) :
    Tendsto (fun n : ℕ ↦ |α| ^ (-c * (Real.log n) ^ 2)) atTop (nhds 0) := by
  have hα_pos : 0 < |α| := zero_lt_one.trans hα_gt
  have hlogα_pos : 0 < Real.log |α| := Real.log_pos hα_gt
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (Real.log |α| * c) * (Real.log (n : ℝ)) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hlogα_pos hc_pos)
      ((h1.atTop_mul_atTop₀ h1).congr fun n ↦ (sq _).symm)
  have h3 : Tendsto (fun n : ℕ ↦ -((Real.log |α| * c) * (Real.log (n : ℝ)) ^ 2)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp h2
  refine (Real.tendsto_exp_atBot.comp h3).congr fun n ↦ ?_
  simp only [Function.comp_apply, Real.rpow_def_of_pos hα_pos]
  congr 1
  ring

private lemma exists_large_m_of_small_diff {a b : ℕ → ℤ} {α c₃ c₄ : ℝ} (hα_gt : 1 < |α|)
    (hc₃_pos : 0 < c₃) (hc₄_pos : 0 < c₄) {N_a : ℕ}
    (ha_bounds : ∀ n ≥ N_a, c₃ * |α| ^ n ≤ |(a n : ℝ)| ∧ |(a n : ℝ)| ≤ c₄ * |α| ^ n)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) (M_target : ℕ) :
    ∃ N_m : ℕ, max N_a 3 ≤ N_m ∧
      ∀ n ≥ N_m, ∀ m : ℕ,
        |(a n : ℝ) - (b m : ℝ)| ≤ |(a n : ℝ)| ^ ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) →
        M_target ≤ m := by
  let B_fin : ℝ := (Finset.range (M_target + 1)).sup' Finset.nonempty_range_add_one
    (fun k : ℕ ↦ |(b k : ℝ)|)
  have hB_fin_nonneg : 0 ≤ B_fin := by
    have h0 : |(b 0 : ℝ)| ≤ B_fin :=
      Finset.le_sup' (fun k : ℕ ↦ |(b k : ℝ)|) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    exact (abs_nonneg _).trans h0
  have hα_pos : 0 < |α| := zero_lt_one.trans hα_gt
  obtain ⟨C_pow, N_pow, hC_pow_pos, hN_pow_ge, hpow_bound⟩ :=
    exists_rpow_an_upper_bound hα_gt hc₃_pos hc₄_pos ha_bounds hc₀_pos
  have hlim_grow : Tendsto (fun n : ℕ ↦ (c₃ / 2) * |α| ^ n) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hc₃_pos) (tendsto_pow_atTop_atTop_of_one_lt hα_gt)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_grow.eventually (eventually_gt_atTop B_fin))
  have hlim_small : Tendsto
      (fun n : ℕ ↦ C_pow * |α| ^ (-c₀ * (Real.log n) ^ 2)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_mul_log2_zero hα_gt hc₀_pos).const_mul C_pow
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hlim_small.eventually (gt_mem_nhds (half_pos hc₃_pos)))
  refine ⟨max N_pow (max N₁ N₂), by omega, fun n hn m hdiff ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hn_pow : N_pow ≤ n := le_of_max_le_left hn
  have hn_1 : N₁ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn_2 : N₂ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hn_a : N_a ≤ n := (le_max_left N_a 3).trans (hN_pow_ge.trans hn_pow)
  have hbm_le : |(b m : ℝ)| ≤ B_fin :=
    Finset.le_sup' (fun k : ℕ ↦ |(b k : ℝ)|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hlt.le))
  have han_ge : c₃ * |α| ^ n ≤ |(a n : ℝ)| := (ha_bounds n hn_a).1
  have h1 : (c₃ / 2) * |α| ^ n < |(a n : ℝ) - (b m : ℝ)| := by
    have htri : |(a n : ℝ)| - |(b m : ℝ)| ≤ |(a n : ℝ) - (b m : ℝ)| := abs_sub_abs_le_abs_sub _ _
    have hgrow := hN₁ n hn_1
    linarith
  have h2 : C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) < (c₃ / 2) * |α| ^ n := by
    have hsmall := hN₂ n hn_2
    have hmul := mul_lt_mul_of_pos_right hsmall (pow_pos hα_pos n)
    have hrew : C_pow * |α| ^ (-c₀ * (Real.log n) ^ 2) * |α| ^ n =
        C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) := by
      rw [mul_assoc, ← Real.rpow_natCast |α| n, ← Real.rpow_add hα_pos]
      ring_nf
    linarith
  have h3 := hdiff.trans (hpow_bound n hn_pow)
  linarith

private lemma tendsto_const_mul_rpow_neg_lin_add_log2 {α C A c₀ : ℝ}
    (hα_gt : 1 < |α|) (hC_nonneg : 0 ≤ C) (hA_neg : A < 0) :
    Tendsto (fun n : ℕ ↦ C * |α| ^ (A * (n : ℝ) + c₀ * (Real.log n) ^ 2)) atTop (nhds 0) := by
  have hα_pos : 0 < |α| := zero_lt_one.trans hα_gt
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (Real.rpow_pos_of_pos hα_pos (A / 2)).le
          (Real.rpow_lt_one_of_one_lt_of_neg hα_gt (by linarith))).const_mul C)
  have hlim_exp : Tendsto
      (fun n : ℕ ↦ (A / 2) * (n : ℝ) + c₀ * (Real.log n) ^ 2) atTop atBot := by
    have hratio : Tendsto (fun n : ℕ ↦ (c₀ * (Real.log n) ^ 2) / (n : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ c₀ * (Real.log x ^ 2 / (1 * x + 0))) atTop (nhds 0) := by
        simpa only [mul_zero] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul c₀
      refine (h0.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
      simp only [Function.comp_apply, one_mul, add_zero]
      ring
    obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp
      (hratio.eventually (gt_mem_nhds (by linarith : 0 < -A / 4)))
    refine tendsto_atBot_mono' atTop ?_
      (Tendsto.const_mul_atTop_of_neg (by linarith : A / 4 < 0) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (max N_r 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 := (div_lt_iff₀ hn_pos).mp (hN_r n (le_of_max_le_left hn))
    linarith
  filter_upwards [hlim_exp.eventually (eventually_le_atBot 0)] with n hn
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast (|α| ^ (A / 2)) n,
    ← Real.rpow_mul hα_pos.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hα_gt.le ?_) hC_nonneg
  linarith

private lemma exists_case_analysis_bounds {a b : ℕ → ℤ} {A₁ α δ δ_a δ_b c₂ c₃ c₄ c₅ c₆ c₇ : ℝ}
    {B₁ β : ℂ} (hA₁_ne : A₁ ≠ 0) (hα_gt : 1 < |α|) (hβ_gt : 1 < ‖β‖)
    (hδ_pos : 0 < δ) (hδ_eq : Real.log ‖β‖ / Real.log |α| = δ)
    (hδa_pos : 0 < δ_a) (hδa_lt : δ_a < 1) (hδb_pos : 0 < δ_b) (hδb_lt : δ_b < 1)
    (hc₂_pos : 0 < c₂) (hc₃_pos : 0 < c₃) (hc₄_pos : 0 < c₄)
    (hc₅_pos : 0 < c₅) (hc₆_pos : 0 < c₆) (hc₇_pos : 0 < c₇)
    {N_a M_bm : ℕ} (hM_bm_ge3 : 3 ≤ M_bm)
    (ha_bounds : ∀ n ≥ N_a,
      |(a n : ℝ) - A₁ * α ^ n| ≤ c₂ * |α| ^ (δ_a * (n : ℝ)) ∧
      c₃ * |α| ^ n ≤ |(a n : ℝ)| ∧
      |(a n : ℝ)| ≤ c₄ * |α| ^ n)
    (hb_bounds : ∀ m ≥ M_bm,
      ‖(b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
        c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) ∧
      ‖β‖ ^ ((m : ℝ) - c₆ * Real.log m) ≤
        ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ∧
      ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ≤ c₇ * ‖β‖ ^ m ∧
      ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m) ≤ |(b m : ℝ)| ∧
      |(b m : ℝ)| ≤ 2 * c₇ * ‖β‖ ^ m) :
    let c₈ : ℝ := max 1 ((Real.log c₇ - Real.log (|A₁| / 2)) / Real.log |α| + 1)
    let c₉ : ℝ := max 1 (Real.log (3 * |A₁| / 2) / Real.log |α| + 1)
    let c₁₀ : ℝ := c₆ * δ + c₉ + 1
    ∀ {c₀ : ℝ} (_hc₀_pos : 0 < c₀),
      ∃ (C_pow : ℝ) (N_case : ℕ),
        0 < C_pow ∧ max N_a 3 ≤ N_case ∧
        ∀ n ≥ N_case, ∀ m : ℕ,
          |(a n : ℝ) - (b m : ℝ)| ≤ |(a n : ℝ)| ^ ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) →
          M_bm ≤ m ∧
          -c₁₀ * Real.log m < (n : ℝ) - δ * (m : ℝ) ∧
          (n : ℝ) - δ * (m : ℝ) < c₈ ∧
          δ * (m : ℝ) / 2 < (n : ℝ) ∧
          (n : ℝ) < 2 * δ * (m : ℝ) ∧
          ‖(A₁ : ℂ) * (α : ℂ) ^ n - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
            2 * C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) := by
  intro c₈ c₉ c₁₀ c₀ hc₀_pos
  have hα_pos : 0 < |α| := zero_lt_one.trans hα_gt
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_gt
  have hlogα_pos : 0 < Real.log |α| := Real.log_pos hα_gt
  have hlogβ_pos : 0 < Real.log ‖β‖ := Real.log_pos hβ_gt
  have hA₁_pos : 0 < |A₁| := abs_pos.mpr hA₁_ne
  have hc₈_pos : 0 < c₈ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₉_pos : 0 < c₉ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₁₀_pos : 0 < c₁₀ := by dsimp only [c₁₀]; positivity
  have hr_rpow : ∀ m : ℕ, ‖β‖ ^ m = |α| ^ (δ * (m : ℝ)) := by
    intro m
    have hr1 : ‖β‖ = |α| ^ δ := by
      rw [Real.rpow_def_of_pos hα_pos, ← hδ_eq,
        mul_div_cancel₀ _ hlogα_pos.ne', Real.exp_log hβ_pos]
    calc ‖β‖ ^ m = (|α| ^ δ) ^ m := by rw [hr1]
      _ = |α| ^ (δ * (m : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]
  obtain ⟨C_pow, N_pow, hC_pow_pos, hN_pow_ge, hpow_bound⟩ :=
    exists_rpow_an_upper_bound hα_gt hc₃_pos hc₄_pos
      (fun n hn ↦ ⟨(ha_bounds n hn).2.1, (ha_bounds n hn).2.2⟩) hc₀_pos
  -- Case I threshold: 2 * c₂ * |α| ^ ((δ_a - 1) * n + c₀ * log^2 n) < C_pow
  have hlim_case1 := tendsto_const_mul_rpow_neg_lin_add_log2 (c₀ := c₀)
    hα_gt (by positivity : 0 ≤ 2 * c₂) (by linarith : δ_a - 1 < 0)
  obtain ⟨N_c1, hN_c1⟩ := eventually_atTop.mp (hlim_case1.eventually (gt_mem_nhds hC_pow_pos))
  -- Case II thresholds
  let θ : ℝ := (1 + δ_b) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hδb_lt_θ : δ_b < θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  have hlim_exp_m : Tendsto
      (fun m : ℕ ↦ (θ - δ_b) * (m : ℝ) - 2 * θ * c₆ * Real.log m) atTop atTop := by
    have hratio : Tendsto (fun m : ℕ ↦ (2 * θ * c₆ * Real.log m) / (m : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (2 * θ * c₆) * (Real.log x ^ 1 / (1 * x + 0)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (2 * θ * c₆)
      refine (h0.comp tendsto_natCast_atTop_atTop).congr fun m ↦ ?_
      simp [pow_one, mul_div_assoc]
    obtain ⟨M_r, hM_r⟩ := eventually_atTop.mp
      (hratio.eventually (gt_mem_nhds (by linarith : 0 < (θ - δ_b) / 2)))
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (by linarith : 0 < (θ - δ_b) / 2) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (max M_r 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 := (div_lt_iff₀ hm_pos).mp (hM_r m (le_of_max_le_left hm))
    linarith
  obtain ⟨M_c2, hM_c2⟩ := eventually_atTop.mp (hlim_exp_m.eventually (eventually_ge_atTop 0))
  have hlim_case2 := tendsto_const_mul_rpow_neg_lin_add_log2 (c₀ := c₀)
    hα_gt (by positivity : 0 ≤ 2 * c₅ * (2 * c₄) ^ θ) (by linarith : θ - 1 < 0)
  obtain ⟨N_c2, hN_c2⟩ := eventually_atTop.mp (hlim_case2.eventually (gt_mem_nhds hC_pow_pos))
  -- Smallness threshold: 2 * C_pow * |α| ^ (-c₀ * log^2 n) < |A₁| / 2
  have hlim_small : Tendsto
      (fun n : ℕ ↦ 2 * C_pow * |α| ^ (-c₀ * (Real.log n) ^ 2)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_mul_log2_zero hα_gt hc₀_pos).const_mul (2 * C_pow)
  obtain ⟨N_A1, hN_A1⟩ :=
    eventually_atTop.mp (hlim_small.eventually (gt_mem_nhds (half_pos hA₁_pos)))
  -- Ratio threshold M_ratio: c₈ < δ * m / 2 and c₁₀ * log m < δ * m / 2
  have hlim_ratio_m : Tendsto (fun m : ℕ ↦ (c₁₀ * Real.log m) / (m : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ c₁₀ * (Real.log x ^ 1 / (1 * x + 0))) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul c₁₀
    refine (h0.comp tendsto_natCast_atTop_atTop).congr fun m ↦ ?_
    simp [pow_one, mul_div_assoc]
  obtain ⟨M_r1, hM_r1⟩ := eventually_atTop.mp
    (hlim_ratio_m.eventually (gt_mem_nhds (by positivity : 0 < δ / 2)))
  obtain ⟨M_r2, hM_r2⟩ := exists_nat_gt (2 * c₈ / δ)
  let M_target : ℕ := max M_bm (max M_c2 (max M_r1 M_r2))
  obtain ⟨N_m, hN_m_ge, hlarge_m⟩ :=
    exists_large_m_of_small_diff hα_gt hc₃_pos hc₄_pos
      (fun n hn ↦ ⟨(ha_bounds n hn).2.1, (ha_bounds n hn).2.2⟩) hc₀_pos M_target
  refine ⟨C_pow, max N_pow (max N_m (max N_c1 (max N_c2 N_A1))), hC_pow_pos,
    by omega, fun n hn m hdiff ↦ ?_⟩
  have hn_pow : N_pow ≤ n := le_of_max_le_left hn
  have hn_m : N_m ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn_c1 : N_c1 ≤ n := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hn))
  have hn_c2 : N_c2 ≤ n :=
    le_of_max_le_left (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hn)))
  have hn_A1 : N_A1 ≤ n :=
    le_of_max_le_right (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hn)))
  have hn_a : N_a ≤ n := (le_max_left N_a 3).trans (hN_pow_ge.trans hn_pow)
  have hn_3 : 3 ≤ n := (le_max_right N_a 3).trans (hN_pow_ge.trans hn_pow)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_target : M_target ≤ m := hlarge_m n hn_m m hdiff
  have hm_bm : M_bm ≤ m := (le_max_left _ _).trans hm_target
  have hm_c2 : M_c2 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm_target)
  have hm_r1 : M_r1 ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm_target))
  have hm_r2 : M_r2 ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm_target))
  have hm_ge3 : 3 ≤ m := hM_bm_ge3.trans hm_bm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨ha_err, ha_lo, ha_hi⟩ := ha_bounds n hn_a
  obtain ⟨hb_err, hb_main_lo, hb_main_hi, hb_lo, hb_hi⟩ := hb_bounds m hm_bm
  have hrem_sum : c₂ * |α| ^ (δ_a * (n : ℝ)) + c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) ≤
      C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) := by
    rcases le_total (c₅ * ‖β‖ ^ (δ_b * (m : ℝ))) (c₂ * |α| ^ (δ_a * (n : ℝ))) with hcase1 | hcase2
    · have h1 := (hN_c1 n hn_c1).le
      have h2 := mul_le_mul_of_nonneg_right h1
        (Real.rpow_nonneg hα_pos.le ((n : ℝ) - c₀ * (Real.log n) ^ 2))
      have hexp :
          ((δ_a - 1) * (n : ℝ) + c₀ * (Real.log n) ^ 2) + ((n : ℝ) - c₀ * (Real.log n) ^ 2) =
            δ_a * (n : ℝ) := by ring
      rw [mul_assoc, ← Real.rpow_add hα_pos, hexp] at h2
      linarith
    · have han_pos : 0 < |(a n : ℝ)| := (mul_pos hc₃_pos (pow_pos hα_pos n)).trans_le ha_lo
      have han_ge1 : (1 : ℝ) ≤ |(a n : ℝ)| := by
        by_contra hlt1
        push Not at hlt1
        have habs_int : -1 < a n ∧ a n < 1 := abs_lt.mp (by exact_mod_cast hlt1)
        have han0 : a n = 0 := by omega
        simp [han0] at han_pos
      have hrpow_le_an :
          |(a n : ℝ)| ^ ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) ≤ |(a n : ℝ)| := by
        refine Real.rpow_le_self_of_one_le han_ge1 ?_
        have hnn : 0 ≤ c₀ * (Real.log n) ^ 2 / (n : ℝ) := by positivity
        linarith
      have hbm_le_2an : |(b m : ℝ)| ≤ 2 * c₄ * |α| ^ n := by
        have htri : |(b m : ℝ)| - |(a n : ℝ)| ≤ |(a n : ℝ) - (b m : ℝ)| := by
          rw [abs_sub_comm]
          exact abs_sub_abs_le_abs_sub _ _
        linarith [hdiff.trans hrpow_le_an]
      have hβ_rpow_le : ‖β‖ ^ (δ_b * (m : ℝ)) ≤ (2 * c₄ * |α| ^ n) ^ θ := by
        have h1 : δ_b * (m : ℝ) ≤ θ * ((m : ℝ) - 2 * c₆ * Real.log m) := by
          have h0 := hM_c2 m hm_c2
          linarith
        have h2 : ‖β‖ ^ (δ_b * (m : ℝ)) ≤ (‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m)) ^ θ := by
          rw [← Real.rpow_mul hβ_pos.le, mul_comm _ θ]
          exact Real.rpow_le_rpow_of_exponent_le hβ_gt.le h1
        have h3_pow : (‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m)) ^ θ ≤ (2 * c₄ * |α| ^ n) ^ θ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hβ_pos.le _) (hb_lo.trans hbm_le_2an) hθ_pos.le
        exact h2.trans h3_pow
      have h3 := (hN_c2 n hn_c2).le
      have h4 := mul_le_mul_of_nonneg_right h3
        (Real.rpow_nonneg hα_pos.le ((n : ℝ) - c₀ * (Real.log n) ^ 2))
      have hexp : ((θ - 1) * (n : ℝ) + c₀ * (Real.log n) ^ 2) + ((n : ℝ) - c₀ * (Real.log n) ^ 2) =
          θ * (n : ℝ) := by ring
      rw [mul_assoc, ← Real.rpow_add hα_pos, hexp] at h4
      rw [Real.mul_rpow (by positivity) (pow_nonneg hα_pos.le n)] at hβ_rpow_le
      have h5 :
          2 * c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) ≤ C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) := by
        calc 2 * c₅ * ‖β‖ ^ (δ_b * (m : ℝ))
            ≤ 2 * c₅ * ((2 * c₄) ^ θ * (|α| ^ n) ^ θ) :=
              mul_le_mul_of_nonneg_left hβ_rpow_le (by positivity)
          _ = 2 * c₅ * (2 * c₄) ^ θ * |α| ^ (θ * (n : ℝ)) := by
              rw [← Real.rpow_natCast |α| n, ← Real.rpow_mul hα_pos.le, mul_comm (n : ℝ) θ]
              ring
          _ ≤ C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) := h4
      linarith
  have hAnm_bound :
      ‖(A₁ : ℂ) * (α : ℂ) ^ n - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
        2 * C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) := by
    have h1 : ‖(A₁ : ℂ) * (α : ℂ) ^ n - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
        |(a n : ℝ) - (b m : ℝ)| + |(a n : ℝ) - A₁ * α ^ n| +
          ‖(b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ := by
      have hid : (A₁ : ℂ) * (α : ℂ) ^ n - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m) =
          (((a n : ℝ) - (b m : ℝ) : ℝ) : ℂ) - (((a n : ℝ) - A₁ * α ^ n : ℝ) : ℂ) +
            ((b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)) := by
        push_cast
        ring
      rw [hid]
      have htri1 := norm_add_le
        ((((a n : ℝ) - (b m : ℝ) : ℝ) : ℂ) - (((a n : ℝ) - A₁ * α ^ n : ℝ) : ℂ))
        ((b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m))
      have htri2 := norm_sub_le
        (((a n : ℝ) - (b m : ℝ) : ℝ) : ℂ) (((a n : ℝ) - A₁ * α ^ n : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at htri2
      linarith
    have hdiff_pow : |(a n : ℝ) - (b m : ℝ)| ≤ C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) :=
      (hdiff.trans (hpow_bound n hn_pow))
    linarith
  have hmain_sandwich :
      (|A₁| / 2) * |α| ^ n ≤ ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ∧
      ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ≤ (3 * |A₁| / 2) * |α| ^ n := by
    have hA_term : ‖(A₁ : ℂ) * (α : ℂ) ^ n‖ = |A₁| * |α| ^ n := by
      simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hsmall_A : 2 * C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) ≤ (|A₁| / 2) * |α| ^ n := by
      have h1 := (hN_A1 n hn_A1).le
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hα_pos.le n)
      calc 2 * C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2)
          = (2 * C_pow * |α| ^ (-c₀ * (Real.log n) ^ 2)) * |α| ^ n := by
            conv_rhs => rw [← Real.rpow_natCast |α| n, mul_assoc, ← Real.rpow_add hα_pos]
            ring_nf
        _ ≤ (|A₁| / 2) * |α| ^ n := h2
    have htri_lo : ‖(A₁ : ℂ) * (α : ℂ) ^ n‖ -
        ‖(A₁ : ℂ) * (α : ℂ) ^ n - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
          ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ := by
      simpa only [sub_sub_cancel] using norm_sub_norm_le
        ((A₁ : ℂ) * (α : ℂ) ^ n)
        ((A₁ : ℂ) * (α : ℂ) ^ n - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m))
    have htri_hi : ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ -
        ‖(A₁ : ℂ) * (α : ℂ) ^ n‖ ≤
          ‖(A₁ : ℂ) * (α : ℂ) ^ n - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    refine ⟨by linarith, by linarith⟩
  have hnd_hi : (n : ℝ) - δ * (m : ℝ) < c₈ := by
    have h1 : (|A₁| / 2) * |α| ^ n ≤ c₇ * |α| ^ (δ * (m : ℝ)) := by
      rw [← hr_rpow m]
      exact hmain_sandwich.1.trans hb_main_hi
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (half_pos hA₁_pos).ne' (pow_ne_zero n hα_pos.ne'), Real.log_pow,
      Real.log_mul hc₇_pos.ne' (Real.rpow_pos_of_pos hα_pos _).ne',
      Real.log_rpow hα_pos] at hlog
    have hdiv : (n : ℝ) - δ * (m : ℝ) ≤ (Real.log c₇ - Real.log (|A₁| / 2)) / Real.log |α| := by
      rw [le_div_iff₀ hlogα_pos]
      linarith
    have hc8_gt : (Real.log c₇ - Real.log (|A₁| / 2)) / Real.log |α| < c₈ :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    linarith
  have hnd_lo : -c₁₀ * Real.log m < (n : ℝ) - δ * (m : ℝ) := by
    have h1 : ‖β‖ ^ ((m : ℝ) - c₆ * Real.log m) ≤ (3 * |A₁| / 2) * |α| ^ n :=
      hb_main_lo.trans hmain_sandwich.2
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hβ_pos _) h1
    rw [Real.log_rpow hβ_pos, Real.log_mul (by positivity) (pow_ne_zero n hα_pos.ne'),
      Real.log_pow] at hlog
    have hlogβ_eq : Real.log ‖β‖ = δ * Real.log |α| :=
      (div_eq_iff hlogα_pos.ne').mp hδ_eq
    rw [hlogβ_eq] at hlog
    have hdiv : δ * ((m : ℝ) - c₆ * Real.log m) ≤
        Real.log (3 * |A₁| / 2) / Real.log |α| + (n : ℝ) := by
      rw [div_add' _ _ _ hlogα_pos.ne', le_div_iff₀ hlogα_pos]
      linarith
    have hm_ge_e : Real.exp 1 ≤ (m : ℝ) := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
      linarith [Real.exp_one_lt_three]
    have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hm_ge_e
    have hc9_gt : Real.log (3 * |A₁| / 2) / Real.log |α| < c₉ :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hc9_mul : Real.log (3 * |A₁| / 2) / Real.log |α| < c₉ * Real.log m := by
      calc Real.log (3 * |A₁| / 2) / Real.log |α| < c₉ := hc9_gt
        _ = c₉ * 1 := (mul_one _).symm
        _ ≤ c₉ * Real.log m := mul_le_mul_of_nonneg_left hlogm_ge1 hc₉_pos.le
    have hc10_gt : (c₆ * δ + c₉) * Real.log m < c₁₀ * Real.log m := by
      apply mul_lt_mul_of_pos_right _ (by linarith)
      dsimp only [c₁₀]
      linarith
    have h2 : δ * (m : ℝ) - (c₆ * δ) * Real.log m ≤
        Real.log (3 * |A₁| / 2) / Real.log |α| + (n : ℝ) := by linarith
    linarith
  have hratio_bounds : δ * (m : ℝ) / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * δ * (m : ℝ) := by
    have h1 := (div_lt_iff₀ hm_pos).mp (hM_r1 m hm_r1)
    have h2 : 2 * c₈ / δ < (m : ℝ) := hM_r2.trans_le (Nat.cast_le.mpr hm_r2)
    have h3 : c₈ < δ * (m : ℝ) / 2 := by
      have := (div_lt_iff₀ hδ_pos).mp h2
      linarith
    refine ⟨by linarith, by linarith⟩
  exact ⟨hm_bm, hnd_lo, hnd_hi, hratio_bounds.1, hratio_bounds.2, hAnm_bound⟩

/-! ### 3. Main Diophantine Inequality (Theorem 1.1) and Finiteness Corollary (Corollary 1.2) -/

/-- **Theorem 1.1 (``)**:
Let $(a_n), (b_m)$ be integer linear recurrences with monic characteristic polynomials
$A(X), B(X) \in \mathbb{Z}[X]$ such that $A(X)$ has a unique simple dominant real root $\alpha$
($|\alpha| > 1$), $B(X)$ has a simple conjugate dominant pair $(\beta, \bar{\beta})$
($\|\beta\| > 1$), neither $\alpha/\beta$ nor $\bar{\beta}/\beta$ is a root of unity,
$\delta = \log |\alpha| / \log \|\beta\| \in \mathbb{Q}$, and the minimal polynomials of $(a_n)$
and $(b_m)$ vanish at $\alpha$ and $\beta$ respectively. Then there exists an effective threshold
$c_{0,\min} > 0$ such that for every $c_0 > c_{0,\min}$ there exists $c_1 > 0$ with
$$|a_n - b_m| > |a_n|^{1 - (c_0 \log^2 n)/n}$$
for all $n, m \in \mathbb{N}$ satisfying $\max\{n, m\} > c_1$. -/
theorem petho_main_inequality {A B : ℤ[X]} (hA_monic : A.Monic) (hB_monic : B.Monic)
    {α : ℝ} {β : ℂ} (hpair : PethoCharacteristicPairHyp A B α β)
    {a b : ℕ → ℤ}
    (ha_sol : (LinearRecurrence.ofMonic A).IsSolution a)
    (hb_sol : (LinearRecurrence.ofMonic B).IsSolution b)
    (hα_min :
      ((LinearRecurrence.minCharPoly (fun n ↦ (a n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot (α : ℂ))
    (hβ_min : ((LinearRecurrence.minCharPoly (fun n ↦ (b n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot β) :
    ∃ c₀_min : ℝ, 0 < c₀_min ∧
      ∀ {c₀ : ℝ}, c₀_min < c₀ →
        ∃ c₁ : ℝ, 0 < c₁ ∧
          ∀ (n m : ℕ), c₁ < max (n : ℝ) (m : ℝ) →
            |(a n : ℝ)| ^ ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) <
              |(a n : ℝ) - (b m : ℝ)| := by
  obtain ⟨hA_dom, hB_pair, hα_gt, hβ_gt, _, hnot_conj, δ_rat, hδ_rat⟩ := hpair
  have hα_pos : 0 < |α| := zero_lt_one.trans hα_gt
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_gt
  have hlogα_pos : 0 < Real.log |α| := Real.log_pos hα_gt
  have hlogβ_pos : 0 < Real.log ‖β‖ := Real.log_pos hβ_gt
  have hδ_rat_pos : 0 < δ_rat := by
    rw [← Rat.cast_pos (K := ℝ), ← hδ_rat]
    exact div_pos hlogα_pos hlogβ_pos
  let δ : ℚ := δ_rat⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hδ_rat_pos
  have hδ_eq : Real.log ‖β‖ / Real.log |α| = (δ : ℝ) := by
    dsimp only [δ]
    rw [Rat.cast_inv, ← hδ_rat, inv_div]
  let A₁ : ℝ := LinearRecurrence.dominantCoeff (fun n ↦ (a n : ℚ)) α
  obtain ⟨hA₁_ne, hA₁_mem, δ_a, c₂, c₃, c₄, N_a, hδa_pos, hδa_lt, hc₂_pos, hc₃_pos, hc₄_pos,
    ha_bounds⟩ :=
    exists_real_dominant_binet_asymptotics hA_monic hA_dom hα_gt ha_sol hα_min
  obtain ⟨B₁, δ_b, c₅, c₆, c₇, M_bm, hB₁_ne, hB₁_alg, hδb_pos, hδb_lt, hc₅_pos, hc₆_pos, hc₇_pos,
    hM_bm_ge3, hb_bounds⟩ :=
    exists_complex_rec_abs_bounds hB_monic hB_pair hβ_gt hnot_conj hb_sol hβ_min
  have hα_alg : IsAlgebraic ℚ (α : ℂ) := by
    refine ⟨A.map (algebraMap ℤ ℚ), (hA_monic.map _).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.eval_map]
    exact hA_dom.isRoot.eq_zero
  have hβ_alg : IsAlgebraic ℚ β := by
    refine ⟨B.map (algebraMap ℤ ℚ), (hB_monic.map _).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.eval_map]
    exact hB_pair.isRoot.eq_zero
  have hA₁_alg : IsAlgebraic ℚ (A₁ : ℂ) := by
    have hsub : IntermediateField.adjoin ℚ ({(α : ℂ)} : Set ℂ) ≤
        IntermediateField.adjoin ℚ ({(α : ℂ), starRingEnd ℂ (α : ℂ)} : Set ℂ) :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin ℚ _ (by simp)))
    exact isAlgebraic_of_mem_adjoin_pair hα_alg (hsub hA₁_mem)
  let c₈ : ℝ := max 1 ((Real.log c₇ - Real.log (|A₁| / 2)) / Real.log |α| + 1)
  let c₉ : ℝ := max 1 (Real.log (3 * |A₁| / 2) / Real.log |α| + 1)
  let c₁₀ : ℝ := c₆ * (δ : ℝ) + c₉ + 1
  have hc₈_pos : 0 < c₈ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₉_pos : 0 < c₉ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₁₀_pos : 0 < c₁₀ := by dsimp only [c₁₀]; positivity
  obtain ⟨C_bw, M_bw, hC_bw_pos, _, hbaker_unif⟩ :=
    exists_baker_uniform_lower_bound hB₁_ne hα_gt hβ_gt hα_alg hβ_alg hA₁_alg hB₁_alg
      hδ_eq hc₈_pos hc₁₀_pos
  refine ⟨10 * C_bw / Real.log |α|, by positivity, fun {c₀} hc₀_gt ↦ ?_⟩
  have hc₀_pos : 0 < c₀ := lt_trans (by positivity) hc₀_gt
  have hc₀_mul_gt : 10 * C_bw < c₀ * Real.log |α| := (div_lt_iff₀ hlogα_pos).mp hc₀_gt
  obtain ⟨C_pow, N_case, hC_pow_pos, hN_case_ge, hcase⟩ :=
    exists_case_analysis_bounds hA₁_ne hα_gt hβ_gt (Rat.cast_pos.mpr hδ_pos) hδ_eq hδa_pos
      hδa_lt hδb_pos hδb_lt hc₂_pos hc₃_pos hc₄_pos hc₅_pos hc₆_pos hc₇_pos hM_bm_ge3
      ha_bounds hb_bounds hc₀_pos
  obtain ⟨hc₁₂_pos, N_q, _, hquad⟩ :=
    exists_quadratic_root_approx hA₁_ne hB₁_ne hα_gt hβ_gt hnot_conj hδ_eq hC_pow_pos hc₀_pos
  let c₁₂ : ℝ := (2 * C_pow / ‖B₁‖) * |α| ^ c₈
  have hlim_q : Tendsto
      (fun n : ℕ ↦ 2 * Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2)) atTop (nhds 0) := by
    have h0 :=
      (tendsto_rpow_neg_mul_log2_zero hα_gt (half_pos hc₀_pos)).const_mul (2 * Real.sqrt c₁₂)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    congr 2
    ring
  obtain ⟨N_q1, hN_q1⟩ := eventually_atTop.mp (hlim_q.eventually (gt_mem_nhds zero_lt_one))
  let R_const : ℝ := |Real.log (2 * Real.sqrt c₁₂)|
  have hlim_log2_n : Tendsto (fun n : ℕ ↦ C_bw * (Real.log (n : ℝ)) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Tendsto.const_mul_atTop hC_bw_pos ((h1.atTop_mul_atTop₀ h1).congr fun n ↦ (sq _).symm)
  obtain ⟨N_logR, hN_logR⟩ :=
    eventually_atTop.mp (hlim_log2_n.eventually (eventually_ge_atTop R_const))
  obtain ⟨N_m_bw, hN_m_bw⟩ := exists_nat_gt (2 * (δ : ℝ) * (M_bw : ℝ))
  obtain ⟨N_m_sq, hN_m_sq⟩ := exists_nat_gt (2 / (δ : ℝ))
  let N_big : ℕ := max N_case (max N_q (max N_q1 (max N_logR (max N_m_bw (max N_m_sq 3)))))
  obtain ⟨A_cap, hA_cap_ge1, hA_cap_bound⟩ :
      ∃ A_cap : ℝ, 1 ≤ A_cap ∧ ∀ k ≤ N_big, max 1 |(a k : ℝ)| ≤ A_cap := by
    refine ⟨(Finset.range (N_big + 1)).sup' Finset.nonempty_range_add_one
      (fun k : ℕ ↦ max 1 |(a k : ℝ)|), ?_, ?_⟩
    · exact (le_max_left _ _).trans
        (Finset.le_sup' (fun k : ℕ ↦ max 1 |(a k : ℝ)|)
          (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    · intro k hk
      exact Finset.le_sup' (fun k : ℕ ↦ max 1 |(a k : ℝ)|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hlim_bm : Tendsto (fun m : ℕ ↦ ‖β‖ ^ ((m : ℝ) - 2 * c₆ * Real.log m)) atTop atTop := by
    have hratio : Tendsto (fun m : ℕ ↦ (2 * c₆ * Real.log m) / (m : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (2 * c₆) * (Real.log x ^ 1 / (1 * x + 0))) atTop (nhds 0) := by
        simpa only [mul_zero] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (2 * c₆)
      refine (h0.comp tendsto_natCast_atTop_atTop).congr fun m ↦ ?_
      simp [pow_one, mul_div_assoc]
    obtain ⟨M_r, hM_r⟩ := eventually_atTop.mp
      (hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hlim_exp : Tendsto (fun m : ℕ ↦ (m : ℝ) - 2 * c₆ * Real.log m) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop (max M_r 1)] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h1 := (div_lt_iff₀ hm_pos).mp (hM_r m (le_of_max_le_left hm))
      linarith
    have hlim_rpow_half : Tendsto (fun m : ℕ ↦ ‖β‖ ^ ((m : ℝ) / 2)) atTop atTop := by
      have h0 : Tendsto (fun m : ℕ ↦ (‖β‖ ^ (1 / 2 : ℝ)) ^ m) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt
          (Real.one_lt_rpow hβ_gt (by norm_num : (0 : ℝ) < 1 / 2))
      refine h0.congr fun m ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
      ring_nf
    refine tendsto_atTop_mono' atTop ?_ hlim_rpow_half
    filter_upwards [eventually_ge_atTop (max M_r 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 := (div_lt_iff₀ hm_pos).mp (hM_r m (le_of_max_le_left hm))
    exact Real.rpow_le_rpow_of_exponent_le hβ_gt.le (by linarith)
  obtain ⟨M_init, hM_init⟩ :=
    eventually_atTop.mp (hlim_bm.eventually (eventually_gt_atTop (2 * A_cap)))
  let c₁ : ℝ := max (N_big : ℝ) (max (M_init : ℝ) (M_bm : ℝ)) + 1
  refine ⟨c₁, by dsimp only [c₁]; positivity, fun n m hmax ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hn_big : N_big ≤ n := by
    by_contra hn_lt
    push Not at hn_lt
    have hn_le_N : n ≤ N_big := hn_lt.le
    have hm_ge : max M_init M_bm ≤ m := by
      have hmax_gt : (max (N_big : ℝ) (max (M_init : ℝ) (M_bm : ℝ))) < max (n : ℝ) (m : ℝ) := by
        dsimp only [c₁] at hmax
        linarith
      have hm_gt : max (M_init : ℝ) (M_bm : ℝ) < (m : ℝ) := by
        rcases le_total (n : ℝ) (m : ℝ) with hnm | hmn
        · rw [max_eq_right hnm] at hmax_gt
          exact (le_max_right _ _).trans_lt hmax_gt
        · rw [max_eq_left hmn] at hmax_gt
          have : (n : ℝ) ≤ (N_big : ℝ) := Nat.cast_le.mpr hn_le_N
          linarith [le_max_left (N_big : ℝ) (max (M_init : ℝ) (M_bm : ℝ))]
      exact max_le (Nat.cast_le.mp (le_of_max_le_left hm_gt.le))
        (Nat.cast_le.mp (le_of_max_le_right hm_gt.le))
    have hm_init : M_init ≤ m := (le_max_left _ _).trans hm_ge
    have hm_bm : M_bm ≤ m := (le_max_right _ _).trans hm_ge
    have han_le_cap : |(a n : ℝ)| ≤ A_cap :=
      (le_max_right _ _).trans (hA_cap_bound n hn_le_N)
    have hrpow_le_cap :
        |(a n : ℝ)| ^ ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) ≤ A_cap := by
      have h1 : max 1 |(a n : ℝ)| ≤ A_cap := hA_cap_bound n hn_le_N
      have hexp_le1 : (1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ) ≤ 1 := by
        have : 0 ≤ c₀ * (Real.log n) ^ 2 / (n : ℝ) := by positivity
        linarith
      have h2 : |(a n : ℝ)| ^ ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) ≤ max 1 |(a n : ℝ)| := by
        rcases le_total |(a n : ℝ)| 1 with hle1 | hge1
        · rcases eq_or_lt_of_le (abs_nonneg (a n : ℝ)) with h0 | hpos
          · rw [← h0]
            rcases eq_or_ne ((1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)) 0 with he0 | hne0
            · rw [he0, Real.rpow_zero]
              exact le_max_left _ _
            · rw [Real.zero_rpow hne0]
              exact zero_le_one.trans (le_max_left _ _)
          · by_cases hexp0 : 0 ≤ (1 : ℝ) - c₀ * (Real.log n) ^ 2 / (n : ℝ)
            · exact (Real.rpow_le_one hpos.le hle1 hexp0).trans (le_max_left _ _)
            · push Not at hexp0
              have habs_int : |a n| ≤ 1 := by exact_mod_cast hle1
              have habs_pos_int : 0 < |a n| := by exact_mod_cast hpos
              have habs_eq1 : |(a n : ℝ)| = 1 := by exact_mod_cast (by omega : |a n| = 1)
              simp [habs_eq1]
        · exact (Real.rpow_le_self_of_one_le hge1 hexp_le1).trans (le_max_right _ _)
      exact h2.trans h1
    have hbm_gt : 2 * A_cap < |(b m : ℝ)| :=
      (hM_init m hm_init).trans_le (hb_bounds m hm_bm).2.2.2.1
    have htri : |(b m : ℝ)| - |(a n : ℝ)| ≤ |(a n : ℝ) - (b m : ℝ)| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hn_case : N_case ≤ n := le_of_max_le_left hn_big
  have hn_q : N_q ≤ n := le_of_max_le_left (le_of_max_le_right hn_big)
  have hn_logR : N_logR ≤ n :=
    le_of_max_le_left (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hn_big)))
  have hn_mbw : N_m_bw ≤ n :=
    le_of_max_le_left (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right
      (le_of_max_le_right hn_big))))
  have hn_msq : N_m_sq ≤ n :=
    le_of_max_le_left (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right
      (le_of_max_le_right (le_of_max_le_right hn_big)))))
  have hn_3 : 3 ≤ n :=
    le_of_max_le_right (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right
      (le_of_max_le_right (le_of_max_le_right hn_big)))))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hm_bm, hnd_lo, hnd_hi, hratio_lo, hratio_hi, hAnm_bound⟩ := hcase n hn_case m hle
  obtain ⟨lam₁, hroot, hlam₁_lo, hlam₁_hi, hratio_ne, hratio_le⟩ :=
    hquad n hn_q m hnd_hi hAnm_bound
  have hm_ge_bw : M_bw ≤ m := by
    have h1 : 2 * (δ : ℝ) * (M_bw : ℝ) < (n : ℝ) :=
      hN_m_bw.trans_le (Nat.cast_le.mpr hn_mbw)
    have h2 : (M_bw : ℝ) < (m : ℝ) := by
      have hδR_pos : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ_pos
      nlinarith
    exact Nat.cast_le.mp h2.le
  have hbw_log := hbaker_unif n m hm_ge_bw hnd_lo.le hnd_hi.le lam₁ hroot
    hlam₁_lo hlam₁_hi hratio_ne
  have hdiff_pos : 0 < ‖(β / (‖β‖ : ℂ)) ^ m / lam₁ - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hratio_ne)
  have hlog_upper :
      Real.log ‖(β / (‖β‖ : ℂ)) ^ m / lam₁ - 1‖ ≤
        Real.log (2 * Real.sqrt c₁₂) - (c₀ * Real.log |α| / 2) * (Real.log n) ^ 2 := by
    have h1 := Real.log_le_log hdiff_pos hratio_le
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hα_pos _).ne',
      Real.log_rpow hα_pos] at h1
    linarith
  have hm_ge3 : 3 ≤ m := hM_bm_ge3.trans hm_bm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge_e : Real.exp 1 ≤ (m : ℝ) := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
    linarith [Real.exp_one_lt_three]
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hm_ge_e
  have hlogm_sq_le : (Real.log (m : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
    have hn_gt_2δ : 2 / (δ : ℝ) < (n : ℝ) := hN_m_sq.trans_le (Nat.cast_le.mpr hn_msq)
    have hm_lt_nsq : (m : ℝ) < (n : ℝ) ^ 2 := by
      have hm_lt_prod : (m : ℝ) < (2 / (δ : ℝ)) * (n : ℝ) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (Rat.cast_pos.mpr hδ_pos)]
        linarith
      calc (m : ℝ) < (2 / (δ : ℝ)) * (n : ℝ) := hm_lt_prod
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hn_gt_2δ.le hn_pos.le
        _ = (n : ℝ) ^ 2 := (sq _).symm
    have hlogm_le_2logn : Real.log (m : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log (m : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hm_pos hm_lt_nsq.le
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    calc (Real.log (m : ℝ)) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) hlogm_le_2logn
      _ = 4 * (Real.log (n : ℝ)) ^ 2 := by ring
  have hlogR_le : Real.log (2 * Real.sqrt c₁₂) ≤ C_bw * (Real.log (n : ℝ)) ^ 2 :=
    (le_abs_self _).trans (hN_logR n hn_logR)
  have hbw_mul : -4 * C_bw * (Real.log (n : ℝ)) ^ 2 ≤ -C_bw * (Real.log (m : ℝ)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlogm_sq_le hC_bw_pos.le
    linarith
  have hhn_ge_e : Real.exp 1 ≤ (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_3
    linarith [Real.exp_one_lt_three]
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hhn_ge_e
  have hlogn_sq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity
  have hcomb : (c₀ * Real.log |α| / 2) * (Real.log (n : ℝ)) ^ 2 ≤
      5 * C_bw * (Real.log (n : ℝ)) ^ 2 := by linarith
  have hcontra : c₀ * Real.log |α| ≤ 10 * C_bw := by
    have h1 : c₀ * Real.log |α| / 2 ≤ 5 * C_bw :=
      (mul_le_mul_iff_of_pos_right hlogn_sq_pos).mp hcomb
    linarith
  linarith

/-- **Corollary 1.2 (``)**:
Under the hypotheses of `petho_main_inequality`, the set of common value index pairs
`{(n, m) : ℕ × ℕ | a n = b m}` is finite. -/
theorem finite_common_values_of_pethoCharacteristicPairHyp {A B : ℤ[X]}
    (hA_monic : A.Monic) (hB_monic : B.Monic)
    {α : ℝ} {β : ℂ} (hpair : PethoCharacteristicPairHyp A B α β)
    {a b : ℕ → ℤ}
    (ha_sol : (LinearRecurrence.ofMonic A).IsSolution a)
    (hb_sol : (LinearRecurrence.ofMonic B).IsSolution b)
    (hα_min :
      ((LinearRecurrence.minCharPoly (fun n ↦ (a n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot (α : ℂ))
    (hβ_min : ((LinearRecurrence.minCharPoly (fun n ↦ (b n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot β) :
    {p : ℕ × ℕ | a p.1 = b p.2}.Finite := by
  obtain ⟨c₀_min, _, hmain⟩ :=
    petho_main_inequality hA_monic hB_monic hpair ha_sol hb_sol hα_min hβ_min
  obtain ⟨c₁, _, hbound⟩ := hmain (lt_add_one c₀_min)
  let N_bound : ℕ := Nat.ceil c₁ + 1
  refine ((Finset.range N_bound ×ˢ Finset.range N_bound).finite_toSet).subset ?_
  rintro ⟨n, m⟩ heq
  change a n = b m at heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  by_contra hnot
  have hmax_gt : c₁ < max (n : ℝ) (m : ℝ) := by
    have hceil : c₁ ≤ (Nat.ceil c₁ : ℝ) := Nat.le_ceil c₁
    rcases lt_or_ge n N_bound with hn_lt | hn_ge
    · have hm_ge : N_bound ≤ m := by omega
      have : (N_bound : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
      have : (N_bound : ℝ) = (Nat.ceil c₁ : ℝ) + 1 := by simp [N_bound]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · have : (N_bound : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
      have : (N_bound : ℝ) = (Nat.ceil c₁ : ℝ) + 1 := by simp [N_bound]
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlt := hbound n m hmax_gt
  have hnonneg : 0 ≤ |(a n : ℝ)| ^ ((1 : ℝ) - (c₀_min + 1) * (Real.log n) ^ 2 / (n : ℝ)) :=
    Real.rpow_nonneg (abs_nonneg _) _
  have hzero : |(a n : ℝ) - (b m : ℝ)| = 0 := by
    rw [heq, sub_self, abs_zero]
  rw [hzero] at hlt
  linarith

end Papers.arxiv_2111_11081
