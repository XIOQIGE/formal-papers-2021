module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.VertexSpread

/-!
# Two-Scale Balanced-Fiber Pair Merging (`PairMerge`)

This module proves the two-scale conditional pair-merging bound (`exists_pair_merge_bound`) and its
global high-probability union bound (`exists_global_seed_and_merge_whp`), combining compartment
`i`'s fine-scale spread exploration (`τ₁ = τ / 16`) with `vertexSpreadFromState` (`VertexSpread`)
and `agreesOn_bal_no_edge_le_exp` (`ExplorationSymmetry`).
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal
private lemma max_one_ceil_mul_log_le {c x : ℝ} (hc : 0 < c) (hl3 : 3 ≤ Real.log x) :
    ((max 1 (Nat.ceil (c * Real.log x)) : ℕ) : ℝ) ≤ 2 * (c + 1) * Real.log x := by
  push_cast
  refine max_le (by nlinarith only [hc, hl3]) ?_
  have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ c * Real.log x)).le
  nlinarith only [h1, hc, hl3]

private lemma max_one_ceil_rpow_le {α x : ℝ} (hα : 0 ≤ α) (hx1 : 1 ≤ x) :
    ((max 1 (Nat.ceil (x ^ α)) : ℕ) : ℝ) ≤ 2 * x ^ α := by
  have h1 : (1 : ℝ) ≤ x ^ α := Real.one_le_rpow hx1 hα
  push_cast
  refine max_le (by linarith only [h1]) ?_
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h1])

private lemma pair_merge_asymp {m : ℕ → ℕ}
    (hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    {c_att₁ β_step₁ c_grow₁ β_step₂ c_grow₂ δ_exp c_cap μ_D c_merge τ K_exp : ℝ}
    (hc_att₁ : 0 < c_att₁) (hβ₁ : 0 < β_step₁) (hc_grow₁ : 0 < c_grow₁)
    (hβ₂ : 0 < β_step₂) (hc_grow₂ : 0 < c_grow₂) (hδ_pos : 0 < δ_exp)
    (hc_cap : 0 < c_cap) (hμD_pos : 0 < μ_D) (hc_merge : 0 < c_merge)
    (hτ0 : 0 < τ) (hτ6 : τ < 1 / 6) (hK : 0 < K_exp) :
    ∀ᶠ n : ℕ in atTop,
      let xm := (m n : ℝ)
      let τ₁ := τ / 16
      let R_att₁ := max 1 (Nat.ceil (c_att₁ * Real.log xm))
      let T₁₁ := max 1 (Nat.ceil (β_step₁ * Real.log xm))
      let G_grow₁ := max 1 (Nat.ceil (c_grow₁ * Real.log xm))
      let K_seed₁ := 2 * max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - τ₁ / 8)))
      let L_cap₁ := max 1 (Nat.ceil (xm ^ (τ₁ / 8)))
      let K_probe₁ := max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - 3 * τ₁ / 8)))
      let T₁₂ := max 1 (Nat.ceil (β_step₂ * Real.log xm))
      let G_grow₂ := max 1 (Nat.ceil (c_grow₂ * Real.log xm))
      let K_seed₂ := 2 * max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - τ / 8)))
      let L_cap₂ := max 1 (Nat.ceil (xm ^ (τ / 8)))
      let K_probe₂ := max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
      (4 : ℝ) ≤ xm ∧ (2 : ℝ) ≤ xm ^ ((1 : ℝ) / 2) ∧
      xm ^ ((1 : ℝ) / 2) ≤ (1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32) ∧
      ((R_att₁ * (T₁₁ + 1) : ℕ) : ℝ) < xm ^ ((1 : ℝ) / 2) ∧
      ((T₁₂ + 1 : ℕ) : ℝ) < xm ^ ((1 : ℝ) / 2) ∧
      ((R_att₁ * (T₁₁ + 1) + G_grow₁ * K_seed₁ + K_probe₁ * L_cap₁ : ℕ) : ℝ) + 1 + (T₁₂ : ℝ) +
        ((G_grow₂ * K_seed₂ : ℕ) : ℝ) + ((K_probe₂ * L_cap₂ : ℕ) : ℝ) ≤ δ_exp * xm ∧
      ((2 * T₁₂ + 2 * G_grow₂ * K_seed₂ + 2 * K_probe₂ * L_cap₂ : ℕ) : ℝ) ≤
        (1 / 4 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32) ∧
      ((2 * R_att₁ * T₁₁ + 2 * G_grow₁ * K_seed₁ + 2 * K_probe₁ * L_cap₁ +
        2 * T₁₂ + 2 * G_grow₂ * K_seed₂ + 2 * K_probe₂ * L_cap₂ + 2 * K_probe₁ : ℕ) : ℝ) ≤
          c_cap * ((μ_D / 2) * xm) ∧
      Real.exp (-c_merge * xm ^ ((1 : ℝ) / 3 - 17 * τ / 32)) ≤ (1 / 2 : ℝ) * xm ^ (-K_exp) := by
  let γ_merge : ℝ := (1 : ℝ) / 3 - 17 * τ / 32
  have hγ_merge : 0 < γ_merge := by dsimp [γ_merge]; linarith
  let C_fail : ℝ := (2 * (c_att₁ + 1)) * (2 * (β_step₁ + 1) + 1) + (2 * (β_step₂ + 1) + 1) + 1
  have hC_fail : 0 < C_fail := by dsimp [C_fail]; positivity
  let C_s2 : ℝ := 4 * (β_step₂ + 1) + 16 * (c_grow₂ + 1) + 10
  have hC_s2 : 0 < C_s2 := by dsimp [C_s2]; positivity
  let C_tot : ℝ := 2 * C_fail + 16 * (c_grow₁ + 1) + 2 * C_s2 + 24
  have hC_tot : 0 < C_tot := by dsimp [C_tot]; positivity
  let c_lin : ℝ := min δ_exp (c_cap * (μ_D / 2))
  have hc_lin : 0 < c_lin := lt_min hδ_pos (mul_pos hc_cap (half_pos hμD_pos))
  have hl_sm := (log_pow_div_rpow_tendsto_zero_gc 1 (by positivity : 0 < τ / 256)).comp hm_top
  have hl_exp := (log_pow_div_rpow_tendsto_zero_gc 1 hγ_merge).comp hm_top
  filter_upwards [hm_top.eventually_ge_atTop (Real.exp 3),
    hl_sm.eventually (gt_mem_nhds one_pos),
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hm_top).eventually
      (gt_mem_nhds (div_pos one_pos hC_fail)),
    ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) / 6 - τ / 32)).comp hm_top).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    ((tendsto_rpow_neg_atTop (by positivity : 0 < τ / 32)).comp hm_top).eventually
      (gt_mem_nhds (div_pos one_pos (by positivity : 0 < 4 * C_s2))),
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hm_top).eventually
      (gt_mem_nhds (div_pos hc_lin hC_tot)),
    hl_exp.eventually (gt_mem_nhds (div_pos hc_merge (by positivity : 0 < K_exp + 2)))]
    with n hm_e3 hlog_z hr_fail hr_half hr_s2 hr_tot hle_exp
  intro xm τ₁ R_att₁ T₁₁ G_grow₁ K_seed₁ L_cap₁ K_probe₁ T₁₂ G_grow₂ K_seed₂ L_cap₂ K_probe₂
  dsimp only [Function.comp_def] at hlog_z hr_fail hr_half hr_s2 hr_tot hle_exp
  rw [pow_one] at hlog_z hle_exp
  have hx4 : (4 : ℝ) ≤ xm := by
    have := Real.add_one_le_exp (3 : ℝ); dsimp only [xm]; linarith only [hm_e3, this]
  have hx_pos : 0 < xm := by linarith only [hx4]
  have hx1 : (1 : ℝ) ≤ xm := by linarith only [hx4]
  have hl3 : (3 : ℝ) ≤ Real.log xm := by
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hm_e3
  have hx2_half : (2 : ℝ) ≤ xm ^ ((1 : ℝ) / 2) := by
    have hsq : (xm ^ ((1 : ℝ) / 2)) ^ 2 = xm := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hnn : 0 ≤ xm ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hx_pos.le _
    nlinarith only [hx4, hsq, hnn]
  let z := xm ^ (τ / 256)
  have hz1 : 1 ≤ z := Real.one_le_rpow hx1 (by positivity)
  have hlog_le : Real.log xm ≤ z := by
    have := (div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos _)).mp hlog_z; linarith only [this]
  have hR1 : (R_att₁ : ℝ) ≤ 2 * (c_att₁ + 1) * z :=
    (max_one_ceil_mul_log_le hc_att₁ hl3).trans
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hT11 : (T₁₁ : ℝ) + 1 ≤ (2 * (β_step₁ + 1) + 1) * z := by
    have := (max_one_ceil_mul_log_le hβ₁ hl3).trans
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    linarith only [this, hz1]
  have hG1 : (G_grow₁ : ℝ) ≤ 2 * (c_grow₁ + 1) * z :=
    (max_one_ceil_mul_log_le hc_grow₁ hl3).trans
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hT12 : (T₁₂ : ℝ) + 1 ≤ (2 * (β_step₂ + 1) + 1) * z := by
    have := (max_one_ceil_mul_log_le hβ₂ hl3).trans
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    linarith only [this, hz1]
  have hG2 : (G_grow₂ : ℝ) ≤ 2 * (c_grow₂ + 1) * z :=
    (max_one_ceil_mul_log_le hc_grow₂ hl3).trans
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hKs1 : (K_seed₁ : ℝ) ≤ 4 * xm ^ ((2 : ℝ) / 3 - τ₁ / 8) := by
    dsimp only [K_seed₁]; rw [Nat.cast_mul, Nat.cast_ofNat]
    have hb := max_one_ceil_rpow_le (x := xm) (α := (2 : ℝ) / 3 - τ₁ / 8)
      (by dsimp [τ₁]; linarith) hx1
    linarith only [hb]
  have hKp1 : (K_probe₁ : ℝ) ≤ 2 * xm ^ ((2 : ℝ) / 3 - 3 * τ₁ / 8) :=
    max_one_ceil_rpow_le (by dsimp [τ₁]; linarith) hx1
  have hL1 : (L_cap₁ : ℝ) ≤ 2 * xm ^ (τ₁ / 8) :=
    max_one_ceil_rpow_le (by dsimp [τ₁]; positivity) hx1
  have hKs2 : (K_seed₂ : ℝ) ≤ 4 * xm ^ ((2 : ℝ) / 3 - τ / 8) := by
    dsimp only [K_seed₂]; rw [Nat.cast_mul, Nat.cast_ofNat]
    have hb := max_one_ceil_rpow_le (x := xm) (α := (2 : ℝ) / 3 - τ / 8) (by linarith) hx1
    linarith only [hb]
  have hKp2 : (K_probe₂ : ℝ) ≤ 2 * xm ^ ((2 : ℝ) / 3 - 3 * τ / 8) :=
    max_one_ceil_rpow_le (by linarith) hx1
  have hL2 : (L_cap₂ : ℝ) ≤ 2 * xm ^ (τ / 8) := max_one_ceil_rpow_le (by positivity) hx1
  have hfail_lt : (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1) + ((T₁₂ : ℝ) + 1) < xm ^ ((1 : ℝ) / 2) := by
    have hz6 : z ≤ xm ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h13 : xm ^ ((1 : ℝ) / 6) ≤ xm ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h1_le : 1 ≤ xm ^ ((1 : ℝ) / 3) := Real.one_le_rpow hx1 (by norm_num)
    have hprod : (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1) ≤
        (2 * (c_att₁ + 1)) * (2 * (β_step₁ + 1) + 1) * xm ^ ((1 : ℝ) / 3) := by
      calc (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1)
          ≤ (2 * (c_att₁ + 1) * xm ^ ((1 : ℝ) / 6)) *
              ((2 * (β_step₁ + 1) + 1) * xm ^ ((1 : ℝ) / 6)) :=
            mul_le_mul (hR1.trans (mul_le_mul_of_nonneg_left hz6 (by positivity)))
              (hT11.trans (mul_le_mul_of_nonneg_left hz6 (by positivity)))
              (by positivity) (by positivity)
        _ = (2 * (c_att₁ + 1)) * (2 * (β_step₁ + 1) + 1) *
              (xm ^ ((1 : ℝ) / 6) * xm ^ ((1 : ℝ) / 6)) := by ring
        _ = (2 * (c_att₁ + 1)) * (2 * (β_step₁ + 1) + 1) * xm ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hx_pos]; norm_num
    have ht2 : (T₁₂ : ℝ) + 1 ≤ (2 * (β_step₂ + 1) + 1) * xm ^ ((1 : ℝ) / 3) :=
      hT12.trans (mul_le_mul_of_nonneg_left (hz6.trans h13) (by positivity))
    have hlt_cf : (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1) + ((T₁₂ : ℝ) + 1) <
        C_fail * xm ^ ((1 : ℝ) / 3) := by dsimp only [C_fail]; linarith only [hprod, ht2, h1_le]
    have hcf_le : C_fail * xm ^ ((1 : ℝ) / 3) ≤ xm ^ ((1 : ℝ) / 2) := by
      rw [show (1 : ℝ) / 3 = -(1 / 6 : ℝ) + (1 : ℝ) / 2 by ring, Real.rpow_add hx_pos,
        ← mul_assoc]
      have h1 : C_fail * xm ^ (-(1 / 6 : ℝ)) ≤ 1 := by
        have := (lt_div_iff₀ hC_fail).mp hr_fail; linarith only [this]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx_pos.le _) h1
    exact hlt_cf.trans_le hcf_le
  have hs2_bd : 2 * (T₁₂ : ℝ) + 1 + 2 * (G_grow₂ : ℝ) * (K_seed₂ : ℝ) +
      2 * (K_probe₂ : ℝ) * (L_cap₂ : ℝ) ≤ C_s2 * xm ^ ((2 : ℝ) / 3 - τ / 16) := by
    have hz_s2 : z ≤ xm ^ ((2 : ℝ) / 3 - τ / 16) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hgk2 : 2 * (G_grow₂ : ℝ) * (K_seed₂ : ℝ) ≤
        16 * (c_grow₂ + 1) * xm ^ ((2 : ℝ) / 3 - τ / 16) := by
      calc 2 * (G_grow₂ : ℝ) * (K_seed₂ : ℝ)
          = 2 * ((G_grow₂ : ℝ) * (K_seed₂ : ℝ)) := mul_assoc _ _ _
        _ ≤ 2 * ((2 * (c_grow₂ + 1) * z) * (4 * xm ^ ((2 : ℝ) / 3 - τ / 8))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hG2 hKs2 (Nat.cast_nonneg _) (by positivity)) zero_le_two
        _ = 16 * (c_grow₂ + 1) * (z * xm ^ ((2 : ℝ) / 3 - τ / 8)) := by ring
        _ = 16 * (c_grow₂ + 1) * xm ^ ((2 : ℝ) / 3 - τ / 8 + τ / 256) := by
            dsimp only [z]; rw [← Real.rpow_add hx_pos]; congr 2; ring
        _ ≤ 16 * (c_grow₂ + 1) * xm ^ ((2 : ℝ) / 3 - τ / 16) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (by positivity)
    have hkl2 : 2 * (K_probe₂ : ℝ) * (L_cap₂ : ℝ) ≤ 8 * xm ^ ((2 : ℝ) / 3 - τ / 16) := by
      calc 2 * (K_probe₂ : ℝ) * (L_cap₂ : ℝ)
          = 2 * ((K_probe₂ : ℝ) * (L_cap₂ : ℝ)) := mul_assoc _ _ _
        _ ≤ 2 * ((2 * xm ^ ((2 : ℝ) / 3 - 3 * τ / 8)) * (2 * xm ^ (τ / 8))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hKp2 hL2 (Nat.cast_nonneg _) (by positivity)) zero_le_two
        _ = 8 * (xm ^ ((2 : ℝ) / 3 - 3 * τ / 8) * xm ^ (τ / 8)) := by ring
        _ = 8 * xm ^ ((2 : ℝ) / 3 - τ / 4) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
        _ ≤ 8 * xm ^ ((2 : ℝ) / 3 - τ / 16) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (by norm_num)
    have ht2' : 2 * (T₁₂ : ℝ) + 1 ≤ (4 * (β_step₂ + 1) + 2) * xm ^ ((2 : ℝ) / 3 - τ / 16) := by
      have h2 := mul_le_mul_of_nonneg_left hT12 zero_le_two
      have h1 : 2 * (T₁₂ : ℝ) + 1 ≤ (4 * (β_step₂ + 1) + 2) * z := by linarith only [h2]
      exact h1.trans (mul_le_mul_of_nonneg_left hz_s2 (by positivity))
    dsimp only [C_s2]; linarith only [hgk2, hkl2, ht2']
  have htot_bd : 2 * (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1) + 2 * (G_grow₁ : ℝ) * (K_seed₁ : ℝ) +
      2 * (K_probe₁ : ℝ) * (L_cap₁ : ℝ) + 2 * (K_probe₁ : ℝ) +
      (2 * (T₁₂ : ℝ) + 1 + 2 * (G_grow₂ : ℝ) * (K_seed₂ : ℝ) +
        2 * (K_probe₂ : ℝ) * (L_cap₂ : ℝ)) ≤ c_lin * xm := by
    have hz6 : z ≤ xm ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hrt1 : 2 * (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1) ≤ 2 * C_fail * xm ^ ((3 : ℝ) / 4) := by
      have h1 : (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1) ≤ C_fail * xm ^ ((1 : ℝ) / 3) := by
        have hp := mul_le_mul (hR1.trans (mul_le_mul_of_nonneg_left hz6 (by positivity)))
          (hT11.trans (mul_le_mul_of_nonneg_left hz6 (by positivity)))
          (by positivity) (by positivity)
        have h3 : (2 * (c_att₁ + 1) * xm ^ ((1 : ℝ) / 6)) *
            ((2 * (β_step₁ + 1) + 1) * xm ^ ((1 : ℝ) / 6)) =
            (2 * (c_att₁ + 1)) * (2 * (β_step₁ + 1) + 1) * xm ^ ((1 : ℝ) / 3) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hx_pos]; norm_num
        have h1_le : (0 : ℝ) ≤ ((2 * (β_step₂ + 1) + 1) + 1) * xm ^ ((1 : ℝ) / 3) := by positivity
        dsimp only [C_fail]; linarith only [hp, h3, h1_le]
      have h34 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 3 ≤ 3 / 4)) hC_fail.le
      linarith only [h1, h34]
    have hgk1 : 2 * (G_grow₁ : ℝ) * (K_seed₁ : ℝ) ≤
        16 * (c_grow₁ + 1) * xm ^ ((3 : ℝ) / 4) := by
      calc 2 * (G_grow₁ : ℝ) * (K_seed₁ : ℝ)
          = 2 * ((G_grow₁ : ℝ) * (K_seed₁ : ℝ)) := mul_assoc _ _ _
        _ ≤ 2 * ((2 * (c_grow₁ + 1) * z) * (4 * xm ^ ((2 : ℝ) / 3 - τ₁ / 8))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hG1 hKs1 (Nat.cast_nonneg _) (by positivity)) zero_le_two
        _ = 16 * (c_grow₁ + 1) * (z * xm ^ ((2 : ℝ) / 3 - τ₁ / 8)) := by ring
        _ = 16 * (c_grow₁ + 1) * xm ^ ((2 : ℝ) / 3 - τ₁ / 8 + τ / 256) := by
            dsimp only [z]; rw [← Real.rpow_add hx_pos]; congr 2; ring
        _ ≤ 16 * (c_grow₁ + 1) * xm ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [τ₁]; linarith)) (by positivity)
    have hkl1 : 2 * (K_probe₁ : ℝ) * (L_cap₁ : ℝ) ≤ 8 * xm ^ ((3 : ℝ) / 4) := by
      calc 2 * (K_probe₁ : ℝ) * (L_cap₁ : ℝ)
          = 2 * ((K_probe₁ : ℝ) * (L_cap₁ : ℝ)) := mul_assoc _ _ _
        _ ≤ 2 * ((2 * xm ^ ((2 : ℝ) / 3 - 3 * τ₁ / 8)) * (2 * xm ^ (τ₁ / 8))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hKp1 hL1 (Nat.cast_nonneg _) (by positivity)) zero_le_two
        _ = 8 * xm ^ ((2 : ℝ) / 3 - τ₁ / 4) := by
            rw [show 2 * ((2 * xm ^ ((2 : ℝ) / 3 - 3 * τ₁ / 8)) * (2 * xm ^ (τ₁ / 8))) =
              8 * (xm ^ ((2 : ℝ) / 3 - 3 * τ₁ / 8) * xm ^ (τ₁ / 8)) by ring,
              ← Real.rpow_add hx_pos]; congr 2; ring
        _ ≤ 8 * xm ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [τ₁]; linarith)) (by norm_num)
    have hkp1' : 2 * (K_probe₁ : ℝ) ≤ 4 * xm ^ ((3 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hx1
        (show (2 : ℝ) / 3 - 3 * τ₁ / 8 ≤ 3 / 4 by dsimp [τ₁]; linarith)
      linarith only [hKp1, h1]
    have hs2_34 : C_s2 * xm ^ ((2 : ℝ) / 3 - τ / 16) ≤ C_s2 * xm ^ ((3 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hC_s2.le
    have hsum_34 : 2 * (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1) + 2 * (G_grow₁ : ℝ) * (K_seed₁ : ℝ) +
        2 * (K_probe₁ : ℝ) * (L_cap₁ : ℝ) + 2 * (K_probe₁ : ℝ) +
        (2 * (T₁₂ : ℝ) + 1 + 2 * (G_grow₂ : ℝ) * (K_seed₂ : ℝ) +
          2 * (K_probe₂ : ℝ) * (L_cap₂ : ℝ)) ≤ C_tot * xm ^ ((3 : ℝ) / 4) := by
      have hnn : 0 ≤ xm ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hx_pos.le _
      dsimp only [C_tot]; nlinarith only [hrt1, hgk1, hkl1, hkp1', hs2_bd, hs2_34, hC_s2, hnn]
    refine hsum_34.trans ?_
    rw [show (3 : ℝ) / 4 = -(1 / 4 : ℝ) + 1 by ring, Real.rpow_add hx_pos, Real.rpow_one,
      ← mul_assoc]
    have h1 : C_tot * xm ^ (-(1 / 4 : ℝ)) ≤ c_lin := by
      have := (lt_div_iff₀ hC_tot).mp hr_tot; linarith only [this]
    exact mul_le_mul_of_nonneg_right h1 hx_pos.le
  refine ⟨hx4, hx2_half, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nth_rw 1 [show (1 : ℝ) / 2 = -((1 : ℝ) / 6 - τ / 32) + ((2 : ℝ) / 3 - τ / 32) by ring]
    rw [Real.rpow_add hx_pos]
    exact mul_le_mul_of_nonneg_right hr_half.le (Real.rpow_nonneg hx_pos.le _)
  · push_cast; linarith only [hfail_lt, (Nat.cast_nonneg T₁₂ : (0 : ℝ) ≤ T₁₂)]
  · push_cast; linarith only [hfail_lt,
      (by positivity : (0 : ℝ) ≤ (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1))]
  · have hlin : c_lin * xm ≤ δ_exp * xm :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hx_pos.le
    push_cast
    linarith only [htot_bd, hlin, (by positivity : (0 : ℝ) ≤ (R_att₁ : ℝ) * ((T₁₁ : ℝ) + 1)),
      (by positivity : (0 : ℝ) ≤ (G_grow₁ : ℝ) * (K_seed₁ : ℝ)),
      (by positivity : (0 : ℝ) ≤ (K_probe₁ : ℝ) * (L_cap₁ : ℝ)),
      (Nat.cast_nonneg K_probe₁ : (0 : ℝ) ≤ K_probe₁),
      (Nat.cast_nonneg T₁₂ : (0 : ℝ) ≤ T₁₂),
      (by positivity : (0 : ℝ) ≤ (G_grow₂ : ℝ) * (K_seed₂ : ℝ)),
      (by positivity : (0 : ℝ) ≤ (K_probe₂ : ℝ) * (L_cap₂ : ℝ))]
  · push_cast
    refine (by linarith only [hs2_bd] : 2 * (T₁₂ : ℝ) + 2 * (G_grow₂ : ℝ) * (K_seed₂ : ℝ) +
        2 * (K_probe₂ : ℝ) * (L_cap₂ : ℝ) ≤ C_s2 * xm ^ ((2 : ℝ) / 3 - τ / 16)).trans ?_
    rw [show (2 : ℝ) / 3 - τ / 16 = -(τ / 32) + ((2 : ℝ) / 3 - τ / 32) by ring,
      Real.rpow_add hx_pos, ← mul_assoc]
    have h1 : C_s2 * xm ^ (-(τ / 32)) ≤ 1 / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * C_s2)).mp hr_s2
      linarith only [this]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _)
  · have hlin : c_lin * xm ≤ c_cap * ((μ_D / 2) * xm) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hx_pos.le).trans_eq (mul_assoc _ _ _)
    push_cast
    linarith only [htot_bd, hlin, (Nat.cast_nonneg R_att₁ : (0 : ℝ) ≤ R_att₁)]
  · have h1 := (lt_div_iff₀ (by positivity : 0 < K_exp + 2)).mp
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos γ_merge)).mp hle_exp |>.trans_eq
        (div_mul_eq_mul_div _ _ _))
    change Real.log xm * (K_exp + 2) < c_merge * xm ^ γ_merge at h1
    have h1' : Real.log xm * K_exp + 2 * Real.log xm < c_merge * xm ^ γ_merge := by
      rwa [show Real.log xm * (K_exp + 2) = Real.log xm * K_exp + 2 * Real.log xm by ring] at h1
    have hl2 : Real.log 2 ≤ Real.log xm := by
      have h2e : (2 : ℝ) ≤ Real.exp 3 := by
        have := Real.add_one_le_exp (3 : ℝ); linarith only [this]
      exact (Real.log_le_log zero_lt_two h2e).trans (by rwa [Real.log_exp])
    have hl3 : (0 : ℝ) ≤ Real.log xm := by linarith only [hl3]
    have hexp_le : -c_merge * xm ^ γ_merge ≤ -Real.log 2 + Real.log xm * (-K_exp) := by
      rw [mul_neg]; linarith only [h1', hl2, hl3]
    have h2 := Real.exp_le_exp.mpr hexp_le
    rw [Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, ← Real.rpow_def_of_pos hx_pos] at h2
    linarith only [h2]

/-- **Two-scale balanced-fiber pair merging**: for any `τ ∈ (0, 1 / 6)` and `K_exp > 0`, running
compartment `i`'s spread exploration at fine parameter `τ₁ = τ / 16` yields a seed `v_seed i σ ∈
C_i^n` with `#(C_{v_seed i σ} ∩ C_i^n) ≥ (1 / 2) m(n)^{2/3 - τ/32}`, and for every deterministic
vertex `x` in an allowed neighbor compartment (`AreAllowedCompartments i x.1`), running
`vertexSpreadFromState` at coarser parameter `τ₂ = τ` forces `componentFinset σ x =
componentFinset σ (v_seed i σ)` whenever `#(componentFinset σ x) ≥ m(n)^{1/2}`, outside conditional
failure probability `m(n)^{-K_exp}`. -/
theorem exists_pair_merge_bound {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    (τ K_exp : ℝ) (hτ0 : 0 < τ) (hτ6 : τ < 1 / 6) (hK : 0 < K_exp) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ N₁ : ℕ, ∀ (n : ℕ) (_hn : N₁ ≤ n),
      3 ≤ k n ∧ (4 : ℝ) ≤ (m n : ℝ) ∧
      (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 32) ∧
      ∃ (v_seed : CompartmentIdx d (k n) → Equiv.Perm (SimpleGraph.HalfEdge (deg n)) →
          CompartmentVertex d (k n) (m n))
        (GoodSeed : CompartmentIdx d (k n) →
          Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n)))),
        let μ := compartmentModelMeasure (deg n)
        let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ}
        (∀ i : CompartmentIdx d (k n),
          μ.real (E₀ \ GoodSeed i) ≤ (m n : ℝ) ^ (-K_exp) * μ.real E₀ ∧
          ∀ σ ∈ E₀ ∩ GoodSeed i,
            v_seed i σ ∈ compartmentFinset d (k n) (m n) i ∧
            (1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 32) ≤
              (#(componentFinset σ (v_seed i σ) ∩
                compartmentFinset d (k n) (m n) i) : ℝ)) ∧
        ∀ (i : CompartmentIdx d (k n)) (x : CompartmentVertex d (k n) (m n)),
          AreAllowedCompartments i x.1 →
          μ.real (E₀ ∩ GoodSeed i ∩
              {σ | (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) ∧
                componentFinset σ x ≠ componentFinset σ (v_seed i σ)}) ≤
            (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by
  obtain ⟨B_max, ν_sub, hB2, _, hνB, _, hsup, θ, δ_exp, ε_A, ε_coll, q_root, s_step, ρ_step,
    hθ, hδ_pos, _, _, hεc, hq, hs, hρ, hdrift4, hμD_pos, N₀, hprop⟩ :=
    exists_truncated_sizeBiased_offspring hd hconv hmgf hsuper hk_top hm_top
  have hdrift3 : 0 < (1 - ε_coll) * (offspringMean ν_sub - 1) - 3 * ε_coll := by
    linarith [hdrift4, hεc.1]
  let τ₁ : ℝ := τ / 16
  have hτ₁0 : 0 < τ₁ := by dsimp [τ₁]; positivity
  have hτ₁1 : τ₁ < 2 / 3 := by dsimp [τ₁]; linarith
  obtain ⟨c_att₁, hc_att₁, β_step₁, hβ₁, c_grow₁, hc_grow₁, C_dist₁, _, N_sp₁, hsp₁⟩ :=
    exists_local_spread_fiber hd hconv hμD_pos ν_sub hB2 hνB hsup (half_pos hδ_pos)
      hεc hq hs hρ hdrift3 hm_top
      ⟨N₀, fun n hn ↦ let h := hprop n hn
        ⟨h.1, h.2.1, fun c S hS hcard ↦ h.2.2.1 c S hS (hcard.trans
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))),
         fun i A f V h' hf hA hV hh' ↦
          have hV' : ∀ c, (#(V.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ) := fun c ↦
            (hV c).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
          let hp := h.2.2.2 i A f V h' hf hA hV' hh'
          ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩⟩⟩
      τ₁ 1 K_exp hτ₁0 hτ₁1 one_pos hK
  obtain ⟨β_step₂, hβ₂, c_grow₂, hc_grow₂, C_dist₂, _, N_v, hv_sp⟩ :=
    exists_vertexSpreadFromState_fiber hd hconv hμD_pos ν_sub hB2 hνB hsup
      hεc hq hs hρ hdrift3 hm_top
      ⟨N₀, fun n hn ↦ let h := hprop n hn
        ⟨h.1, h.2.1, h.2.2.1, fun i A f V h' hf hA hV hh' ↦
          let hp := h.2.2.2 i A f V h' hf hA hV hh'
          ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩⟩⟩
      τ K_exp hτ0 (by linarith) hK
  let μ_D : ℝ := ∫ r : ℕ, (r : ℝ) ∂D
  obtain ⟨N_deg, hN_deg⟩ := (convergentDegreeSeq_iff.mp hconv).2 (μ_D / 4) (by positivity)
  let c_cap : ℝ := (1 - θ) / (2 * (2 * (d : ℝ) + 1))
  have hc_cap : 0 < c_cap := div_pos (sub_pos.mpr hθ.2) (by positivity)
  let c_merge : ℝ := ((1 - θ) / (4 * (2 * (d : ℝ) + 1))) * (1 / (16 * μ_D))
  have hc_merge : 0 < c_merge := mul_pos (div_pos (sub_pos.mpr hθ.2) (by positivity))
    (div_pos one_pos (mul_pos (by norm_num) hμD_pos))
  let γ_merge : ℝ := (1 : ℝ) / 3 - 17 * τ / 32
  obtain ⟨N_as, hN_as⟩ := Filter.eventually_atTop.mp (pair_merge_asymp hm_top
    hc_att₁ hβ₁ hc_grow₁ hβ₂ hc_grow₂ hδ_pos hc_cap hμD_pos hc_merge hτ0 hτ6 hK)
  refine ⟨θ, hθ, max N₀ (max N_sp₁ (max N_v (max N_deg N_as))), fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_sp1 : N_sp₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_v : N_v ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_deg : N_deg ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_as : N_as ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  obtain ⟨hk3, hm1, _, _⟩ := hprop n hn0
  obtain ⟨hx4, hx2_half, hhalf_seed, hfail1_lt, hfail2_lt, hV_bud_tot, hs2_A_le,
    hA_cap_tot, hexp_m_le⟩ := hN_as n hn_as
  refine ⟨hk3, hx4, hhalf_seed, ?_⟩
  classical
  let xm := (m n : ℝ)
  have hx_pos : 0 < xm := by dsimp [xm]; linarith only [hx4]
  let R_att₁ := max 1 (Nat.ceil (c_att₁ * Real.log xm))
  let T₁₁ := max 1 (Nat.ceil (β_step₁ * Real.log xm))
  let G_grow₁ := max 1 (Nat.ceil (c_grow₁ * Real.log xm))
  let K_seed₁ := 2 * max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - τ₁ / 8)))
  let T_2₁ := max 1 (Nat.ceil ((C_dist₁ * Real.log xm) ^ 2))
  let L_cap₁ := max 1 (Nat.ceil (xm ^ (τ₁ / 8)))
  let K_probe₁ := max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - 3 * τ₁ / 8)))
  let M_unexp₁ := max 1 (Nat.ceil ((1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ₁ / 2)))
  let T₁₂ := max 1 (Nat.ceil (β_step₂ * Real.log xm))
  let G_grow₂ := max 1 (Nat.ceil (c_grow₂ * Real.log xm))
  let K_seed₂ := 2 * max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - τ / 8)))
  let T_2₂ := max 1 (Nat.ceil ((C_dist₂ * Real.log xm) ^ 2))
  let L_cap₂ := max 1 (Nat.ceil (xm ^ (τ / 8)))
  let K_probe₂ := max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
  let M_unexp₂ := max 1 (Nat.ceil ((1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 2)))
  let ν_crit := criticalThinnedLaw ν_sub
  obtain ⟨h2KL₁, hsp₁_n⟩ := hsp₁ n hn_sp1 hk3
  obtain ⟨h2KL₂, hv_sp_n⟩ := hv_sp n hn_v hk3
  let v₀_def : CompartmentVertex d (k n) (m n) := (0, ⟨0, hm1⟩)
  let seed₁ := fun (i : CompartmentIdx d (k n)) σ ↦
    localSeedExplore T₁₁ R_att₁ K_seed₁ G_grow₁ i σ (emptyStubState (deg n))
  let spread₁ := fun (i : CompartmentIdx d (k n)) σ ↦
    localSpreadExplore hk3 θ B_max ν_crit T₁₁ R_att₁ K_seed₁ G_grow₁ T_2₁ L_cap₁ K_probe₁
      i i σ (emptyStubState (deg n))
  let v_seed := fun i σ ↦ ((seed₁ i σ).2).getD v₀_def
  let GoodSeed := fun i ↦ {σ | (seed₁ i σ).2 ≠ none ∧
    K_seed₁ ≤ (seed₁ i σ).1.Q_cur.length ∧ M_unexp₁ ≤ #(spread₁ i σ).2.2}
  let μ := compartmentModelMeasure (deg n)
  let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ}
  have hdeg_bd (c : CompartmentIdx d (k n)) :
      (μ_D / 2) * xm ≤ 2 * halfTotalDeg (deg n) c ∧
        2 * halfTotalDeg (deg n) c ≤ (2 * μ_D) * xm := by
    have herr := abs_lt.mp (hN_deg n hn_deg c)
    have h1 := mul_le_mul_of_nonneg_right (by linarith [herr.1] :
      μ_D / 4 ≤ halfTotalDeg (deg n) c / xm) hx_pos.le
    have h2 := mul_le_mul_of_nonneg_right (by linarith [herr.2, hμD_pos] :
      halfTotalDeg (deg n) c / xm ≤ μ_D) hx_pos.le
    rw [div_mul_cancel₀ _ hx_pos.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  refine ⟨v_seed, GoodSeed, fun i ↦ ⟨?_, fun σ hσ ↦ ?_⟩, fun i x hij ↦ ?_⟩
  · have hsub : E₀ \ GoodSeed i ⊆ E₀ ∩ {σ | (seed₁ i σ).2 = none ∨
        (seed₁ i σ).1.Q_cur.length < K_seed₁ ∨ #(spread₁ i σ).2.2 < M_unexp₁} := by
      intro σ ⟨hE, hnot⟩; refine ⟨hE, ?_⟩
      rw [Set.mem_ofPred_eq]; by_contra! hh; exact hnot ⟨hh.1, hh.2.1, hh.2.2⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hsp₁_n i i ?_)
    simp only [ProbabilityTheory.torusDist_self, Nat.cast_zero, one_mul]
    exact Real.log_nonneg (by linarith only [hx4])
  · obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp hσ.2.1
    have hvs : v_seed i σ = v₀ := by simp [v_seed, hv₀]
    obtain ⟨_, _, _, _, _, _, hsome₁⟩ := localSpreadExplore_spec hk3 θ B_max ν_crit
      T₁₁ R_att₁ K_seed₁ G_grow₁ T_2₁ L_cap₁ K_probe₁ (le_max_left 1 _) i i hσ.1
      (stubInv_emptyStubState (deg n)) (agreesOn_emptyStubState (deg n) σ)
    obtain ⟨hv₀_i, _, _, _, _, _, _, _, hcard_inter⟩ := hsome₁ v₀ hv₀ (h2KL₁.trans hσ.2.2.1)
    rw [hvs]; refine ⟨hv₀_i, ?_⟩
    have hMu : (1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32) ≤ (M_unexp₁ : ℝ) := by
      rw [show τ / 32 = τ₁ / 2 by dsimp [τ₁]; ring]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    exact hMu.trans (by exact_mod_cast hσ.2.2.2.trans hcard_inter)
  · let BadPair := GoodSeed i ∩ {σ | xm ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) ∧
        componentFinset σ x ≠ componentFinset σ (v_seed i σ)}
    have hsp1_b (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)))
        (hb : IsMacroBalancedMatching (deg n) θ σ) :
        StubInv (spread₁ i σ).1 ∧
        (emptyStubState (deg n)).A ⊆ (spread₁ i σ).1.A ∧
        AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f (spread₁ i σ).1.f ∧
        AgreesOn (spread₁ i σ).1.A (spread₁ i σ).1.f σ ∧
        (spread₁ i σ).2.1 = (seed₁ i σ).2 ∧
        (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
          AgreesOn (spread₁ i σ).1.A (spread₁ i σ).1.f σ' → spread₁ i σ' = spread₁ i σ) := by
      obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := localSpreadExplore_spec hk3 θ B_max ν_crit
        T₁₁ R_att₁ K_seed₁ G_grow₁ T_2₁ L_cap₁ K_probe₁ (le_max_left 1 _) i i hb
        (stubInv_emptyStubState (deg n)) (agreesOn_emptyStubState (deg n) σ)
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨I₁, hI₁, hsum₁_tot, hsum₁_bad⟩ := balSet_fiber_measureReal_eq_sum (deg := deg n)
      (θ := θ) (A₀ := (emptyStubState (deg n)).A) (f₀ := (emptyStubState (deg n)).f)
      (fun σ ↦ (spread₁ i σ).1)
      (fun σ hb _ ↦ (hsp1_b σ hb).2.1)
      (fun σ hb _ ↦ (hsp1_b σ hb).2.2.1)
      (fun σ hb _ ↦ (hsp1_b σ hb).2.2.2.1)
      (fun σ hb _ σ' hb' ha' ↦ congrArg Prod.fst ((hsp1_b σ hb).2.2.2.2.2 σ' hb' ha'))
      BadPair
    have hE0_emp : {σ | IsMacroBalancedMatching (deg n) θ σ ∧
        AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ} =
        {σ | IsMacroBalancedMatching (deg n) θ σ} := by
      ext σ; simp
    rw [Set.inter_assoc]
    change μ.real ({σ | IsMacroBalancedMatching (deg n) θ σ} ∩ BadPair) ≤
      xm ^ (-K_exp) * μ.real {σ | IsMacroBalancedMatching (deg n) θ σ}
    rw [← hE0_emp, hsum₁_bad, hsum₁_tot, Finset.mul_sum]
    refine Finset.sum_le_sum fun st₁ hst₁ ↦ ?_
    let E₁ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₁.A st₁.f σ}
    by_cases hne₁ : (E₁ ∩ BadPair).Nonempty
    · obtain ⟨σ₁, hσ₁E, hgs₁, hcard_x₁, hne_comp₁⟩ := hne₁
      have hst₁_eq : (spread₁ i σ₁).1 = st₁ := (hI₁ st₁ hst₁).2.2.2.2 σ₁ hσ₁E.1 hσ₁E.2
      have hdet₁ : ∀ σ ∈ E₁, spread₁ i σ = spread₁ i σ₁ := fun σ hσ ↦
        (hsp1_b σ₁ hσ₁E.1).2.2.2.2.2 σ hσ.1 (hst₁_eq ▸ hσ.2)
      obtain ⟨v_i, hv_i₁⟩ := Option.ne_none_iff_exists'.mp hgs₁.1
      let W₁ := (spread₁ i σ₁).2.2
      have hinv₁ : StubInv st₁ := hst₁_eq ▸ (hsp1_b σ₁ hσ₁E.1).1
      have hseed_vi : ∀ σ ∈ E₁, (seed₁ i σ).2 = some v_i ∧ v_seed i σ = v_i := fun σ hσ ↦ by
        have heq : (seed₁ i σ).2 = some v_i := by
          rw [← (hsp1_b σ hσ.1).2.2.2.2.1, hdet₁ σ hσ, (hsp1_b σ₁ hσ₁E.1).2.2.2.2.1, hv_i₁]
        exact ⟨heq, by simp [v_seed, heq]⟩
      obtain ⟨_, _, _, _, _, _, hsome₁_σ₁⟩ := localSpreadExplore_spec hk3 θ B_max ν_crit
        T₁₁ R_att₁ K_seed₁ G_grow₁ T_2₁ L_cap₁ K_probe₁ (le_max_left 1 _) i i hσ₁E.1
        (stubInv_emptyStubState (deg n)) (agreesOn_emptyStubState (deg n) σ₁)
      obtain ⟨_, hcV₁_raw, _, _, _, hW₁_unexp_raw, _, _, _⟩ :=
        hsome₁_σ₁ v_i hv_i₁ (h2KL₁.trans hgs₁.2.1)
      have hcV₁ : #st₁.V_seen ≤ R_att₁ * (T₁₁ + 1) + G_grow₁ * K_seed₁ + K_probe₁ * L_cap₁ := by
        rwa [hst₁_eq, emptyStubState_V_seen, Finset.sdiff_empty] at hcV₁_raw
      have hW₁_unexp : W₁ ⊆ unexposedComp st₁.A i := by rwa [← hst₁_eq]
      obtain ⟨hcA₁_raw, hcW₁_ub, _⟩ := localSpreadExplore_V_seen_and_A_spec hk3 θ B_max ν_crit
        T₁₁ R_att₁ K_seed₁ G_grow₁ T_2₁ L_cap₁ K_probe₁ (le_max_left 1 _) i i hσ₁E.1 hv_i₁
        (h2KL₁.trans hgs₁.2.1)
      have hcA₁ : #st₁.A ≤ 2 * R_att₁ * T₁₁ + 2 * G_grow₁ * K_seed₁ + 2 * K_probe₁ * L_cap₁ :=
        hst₁_eq ▸ hcA₁_raw
      have hbad_props : ∀ σ ∈ E₁ ∩ BadPair,
          (∀ w ∈ W₁, w.1 ∈ componentFinset σ v_i) ∧
          (∀ z ∈ st₁.V_seen, z ∉ componentFinset σ x) := fun σ ⟨hσE, hgs, hcx, hne_c⟩ ↦ by
        obtain ⟨hseed_σ, hvs_σ⟩ := hseed_vi σ hσE
        rw [hvs_σ] at hne_c
        obtain ⟨_, _, _, _, _, _, hsome_σ⟩ := localSpreadExplore_spec hk3 θ B_max ν_crit
          T₁₁ R_att₁ K_seed₁ G_grow₁ T_2₁ L_cap₁ K_probe₁ (le_max_left 1 _) i i hσE.1
          (stubInv_emptyStubState (deg n)) (agreesOn_emptyStubState (deg n) σ)
        obtain ⟨_, _, _, _, _, _, hw_comp_raw, _, _⟩ := hsome_σ v_i hseed_σ (h2KL₁.trans hgs.2.1)
        obtain ⟨_, _, hz_or_raw⟩ := localSpreadExplore_V_seen_and_A_spec hk3 θ B_max ν_crit
          T₁₁ R_att₁ K_seed₁ G_grow₁ T_2₁ L_cap₁ K_probe₁ (le_max_left 1 _) i i hσE.1 hseed_σ
          (h2KL₁.trans hgs.2.1)
        refine ⟨fun w hw ↦ (hw_comp_raw w ?_).1, fun z hz hzx ↦ ?_⟩
        · change w ∈ (spread₁ i σ).2.2
          rwa [hdet₁ σ hσE]
        · have hcz : componentFinset σ z = componentFinset σ x := componentFinset_eq_of_mem hzx
          have hz_in : z ∈ (spread₁ i σ).1.V_seen := by rwa [hdet₁ σ hσE, hst₁_eq]
          rcases hz_or_raw z hz_in with hzv | hz_sm
          · exact hne_c (hcz.symm.trans (componentFinset_eq_of_mem hzv))
          · have hle : (#(componentFinset σ x) : ℝ) ≤ ((R_att₁ * (T₁₁ + 1) : ℕ) : ℝ) := by
              rw [← hcz]; exact_mod_cast hz_sm
            linarith only [hcx, hle, hfail1_lt]
      have hx_not₁ : x ∉ st₁.V_seen := fun hx_in ↦
        (hbad_props σ₁ ⟨hσ₁E, hgs₁, hcard_x₁, hne_comp₁⟩).2 x hx_in (self_mem_componentFinset σ₁ x)
      have hdeg_x : 1 ≤ deg n x := pos_deg_of_two_le_card_componentFinset (σ := σ₁)
        (by exact_mod_cast hx2_half.trans hcard_x₁)
      let res₂ := fun σ ↦ vertexSpreadFromState hk3 θ B_max ν_crit T₁₂ K_seed₂ G_grow₂
        T_2₂ L_cap₂ K_probe₂ x σ st₁
      have hV_bud₂ : ∀ c, (#(st₁.V_seen.filter (·.1 = c)) : ℝ) + 1 + (T₁₂ : ℝ) +
          ((G_grow₂ * K_seed₂ : ℕ) : ℝ) + ((K_probe₂ * L_cap₂ : ℕ) : ℝ) ≤ δ_exp * xm := fun c ↦ by
        have h1 : (#(st₁.V_seen.filter (·.1 = c)) : ℝ) ≤
            ((R_att₁ * (T₁₁ + 1) + G_grow₁ * K_seed₁ + K_probe₁ * L_cap₁ : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans hcV₁
        linarith only [h1, hV_bud_tot]
      have hb_short : μ.real (E₁ ∩ {σ | (res₂ σ).2.1 = 1 ∨
            ((res₂ σ).2.1 = 2 ∧ #(res₂ σ).2.2 < M_unexp₂)}) ≤
          (1 / 2 : ℝ) * xm ^ (-K_exp) * μ.real E₁ :=
        hv_sp_n x st₁ hinv₁ hx_not₁ hdeg_x hV_bud₂
      let GoodProbe₂ := BadPair ∩ {σ | (res₂ σ).2.1 = 2 ∧ M_unexp₂ ≤ #(res₂ σ).2.2}
      have hb_probe : μ.real (E₁ ∩ GoodProbe₂) ≤
          (1 / 2 : ℝ) * xm ^ (-K_exp) * μ.real E₁ := by
        have hres2_b (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)))
            (hb : IsMacroBalancedMatching (deg n) θ σ) (ha : AgreesOn st₁.A st₁.f σ) :
            StubInv (res₂ σ).1 ∧ st₁.A ⊆ (res₂ σ).1.A ∧
            AgreesOn st₁.A st₁.f (res₂ σ).1.f ∧ AgreesOn (res₂ σ).1.A (res₂ σ).1.f σ ∧
            #((res₂ σ).1.A \ st₁.A) ≤ 2 * T₁₂ + 2 * G_grow₂ * K_seed₂ + 2 * K_probe₂ * L_cap₂ ∧
            (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
              AgreesOn (res₂ σ).1.A (res₂ σ).1.f σ' → res₂ σ' = res₂ σ) := by
          obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := vertexSpreadFromState_spec hk3 θ B_max ν_crit
            T₁₂ K_seed₂ G_grow₂ T_2₂ L_cap₂ K_probe₂ (le_max_left 1 _) h2KL₂ hinv₁ hx_not₁ hb ha
          exact ⟨h1, h2, h3, h4, h5, h6⟩
        obtain ⟨I₂, hI₂, hsum₂_tot, hsum₂_bad⟩ := balSet_fiber_measureReal_eq_sum (deg := deg n)
          (θ := θ) (A₀ := st₁.A) (f₀ := st₁.f) (fun σ ↦ (res₂ σ).1)
          (fun σ hb ha ↦ (hres2_b σ hb ha).2.1)
          (fun σ hb ha ↦ (hres2_b σ hb ha).2.2.1)
          (fun σ hb ha ↦ (hres2_b σ hb ha).2.2.2.1)
          (fun σ hb ha σ' hb' ha' ↦ congrArg Prod.fst ((hres2_b σ hb ha).2.2.2.2.2 σ' hb' ha'))
          GoodProbe₂
        rw [show E₁ ∩ GoodProbe₂ = {σ | IsMacroBalancedMatching (deg n) θ σ ∧
          AgreesOn st₁.A st₁.f σ} ∩ GoodProbe₂ from rfl, hsum₂_bad,
          show μ.real E₁ = _ from hsum₂_tot, Finset.mul_sum]
        refine Finset.sum_le_sum fun st₂ hst₂ ↦ ?_
        let E₂ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₂.A st₂.f σ}
        by_cases hne₂ : (E₂ ∩ GoodProbe₂).Nonempty
        · obtain ⟨σ₂, hσ₂E, hbp₂, hstat2_₂, hMu₂_le⟩ := hne₂
          have hE₂_sub_E₁ : E₂ ⊆ E₁ := fun σ ⟨hb, ha⟩ ↦ ⟨hb, agreesOn_iff.mpr fun h hh ↦
            (agreesOn_iff.mp ha h ((hI₂ st₂ hst₂).2.1 hh)).trans
              (agreesOn_iff.mp (hI₂ st₂ hst₂).2.2.1 h hh)⟩
          have hσ₂E₁ : σ₂ ∈ E₁ := hE₂_sub_E₁ hσ₂E
          have hst₂_eq : (res₂ σ₂).1 = st₂ := (hI₂ st₂ hst₂).2.2.2.2 σ₂ hσ₂E.1 hσ₂E.2
          have hdet₂ : ∀ σ ∈ E₂, res₂ σ = res₂ σ₂ := fun σ hσ ↦
            (hres2_b σ₂ hσ₂E₁.1 hσ₂E₁.2).2.2.2.2.2 σ hσ.1 (hst₂_eq ▸ hσ.2)
          have hinv₂ : StubInv st₂ := hst₂_eq ▸ (hres2_b σ₂ hσ₂E₁.1 hσ₂E₁.2).1
          have hcA₂_diff : #(st₂.A \ st₁.A) ≤
              2 * T₁₂ + 2 * G_grow₂ * K_seed₂ + 2 * K_probe₂ * L_cap₂ :=
            hst₂_eq ▸ (hres2_b σ₂ hσ₂E₁.1 hσ₂E₁.2).2.2.2.2.1
          let W₂ := (res₂ σ₂).2.2
          let S_A := W₁ \ st₂.A
          have hW₂_spec : ∀ σ ∈ E₂, W₂ ⊆ unexposedComp st₂.A x.1 ∧
              ∀ u ∈ W₂, u.1 ∈ componentFinset σ x := fun σ hσ ↦ by
            have hσ₁ := hE₂_sub_E₁ hσ
            have hsp := (vertexSpreadFromState_spec hk3 θ B_max ν_crit T₁₂ K_seed₂ G_grow₂
              T_2₂ L_cap₂ K_probe₂ (le_max_left 1 _) h2KL₂ hinv₁ hx_not₁ hσ₁.1
              hσ₁.2).2.2.2.2.2.2.2.2
            have heq := hdet₂ σ hσ
            have hstat_σ : (res₂ σ).2.1 = 2 := by rw [heq]; exact hstat2_₂
            obtain ⟨hu_un, hu_c⟩ := hsp hstat_σ
            have hu_un' : (res₂ σ).2.2 ⊆ unexposedComp (res₂ σ).1.A x.1 := hu_un
            rw [heq, hst₂_eq] at hu_un'
            refine ⟨hu_un', fun u hu ↦ hu_c u ?_⟩
            change u ∈ (res₂ σ).2.2
            rwa [heq]
          have hSA_unexp : S_A ⊆ unexposedComp st₂.A i := fun w hw ↦
            mem_unexposedComp.mpr
              ⟨(mem_unexposedComp.mp (hW₁_unexp (Finset.mem_sdiff.mp hw).1)).1,
                (Finset.mem_sdiff.mp hw).2⟩
          have hdisj_SAW₂ : Disjoint S_A W₂ := Finset.disjoint_left.mpr fun w hwA hwB ↦ by
            have hw1 := (hbad_props σ₂ ⟨hσ₂E₁, hbp₂⟩).1 w (Finset.mem_sdiff.mp hwA).1
            have hw2 := (hW₂_spec σ₂ hσ₂E).2 w hwB
            have hvs₂ := (hseed_vi σ₂ hσ₂E₁).2
            exact hbp₂.2.2 (hvs₂ ▸ (componentFinset_eq_of_mem hw2).symm.trans
              (componentFinset_eq_of_mem hw1))
          have hno_edge : E₂ ∩ GoodProbe₂ ⊆ {σ | IsMacroBalancedMatching (deg n) θ σ ∧
              AgreesOn st₂.A st₂.f σ ∧ ∀ w ∈ S_A, σ w ∉ W₂} := fun σ ⟨hσE₂, hbp, _⟩ ↦ by
            refine ⟨hσE₂.1, hσE₂.2, fun w hwA hw_in ↦ ?_⟩
            have hσE₁ := hE₂_sub_E₁ hσE₂
            have hw_ne : σ w ≠ w := fun heq ↦
              Finset.disjoint_left.mp hdisj_SAW₂ hwA (heq ▸ hw_in)
            have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
              (isMacroBalancedMatching_iff.mp hσE₂.1).1).1).1
            obtain ⟨_, he⟩ := (toCompartmentGraph_adj_of_involutive hσ_inv w.1 (σ w).1).mpr
              ⟨w, hw_ne, rfl, rfl⟩
            have hw1 := (hbad_props σ ⟨hσE₁, hbp⟩).1 w (Finset.mem_sdiff.mp hwA).1
            have hw_sw : (σ w).1 ∈ componentFinset σ v_i :=
              mem_componentFinset.mpr ((mem_componentFinset.mp hw1).trans he.reachable)
            have hw2 := (hW₂_spec σ hσE₂).2 (σ w) hw_in
            exact hbp.2.2 ((hseed_vi σ hσE₁).2 ▸
              (componentFinset_eq_of_mem hw2).symm.trans (componentFinset_eq_of_mem hw_sw))
          have hi_cap : (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦
              h.1.1 = i ∧ h ∈ st₂.A)) : ℝ) + 2 * (#S_A : ℝ) ≤
              c_cap * (2 * halfTotalDeg (deg n) i) := by
            have hf_sub : Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦
                h.1.1 = i ∧ h ∈ st₂.A) ⊆ (st₂.A \ st₁.A) ∪ st₁.A := fun h hh ↦ by
              have hmem := (Finset.mem_filter.mp hh).2.2
              by_cases h1 : h ∈ st₁.A
              · exact Finset.mem_union_right _ h1
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, h1⟩)
            have hc_f : #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦
                h.1.1 = i ∧ h ∈ st₂.A)) + 2 * #S_A ≤
                (2 * R_att₁ * T₁₁ + 2 * G_grow₁ * K_seed₁ + 2 * K_probe₁ * L_cap₁ +
                  2 * T₁₂ + 2 * G_grow₂ * K_seed₂ + 2 * K_probe₂ * L_cap₂ + 2 * K_probe₁) := by
              have h1 := (Finset.card_le_card hf_sub).trans (Finset.card_union_le _ _)
              have h2 : #S_A ≤ K_probe₁ := (Finset.card_le_card Finset.sdiff_subset).trans hcW₁_ub
              omega
            have hc_f_r : (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦
                h.1.1 = i ∧ h ∈ st₂.A)) : ℝ) + 2 * (#S_A : ℝ) ≤
                ((2 * R_att₁ * T₁₁ + 2 * G_grow₁ * K_seed₁ + 2 * K_probe₁ * L_cap₁ +
                  2 * T₁₂ + 2 * G_grow₂ * K_seed₂ + 2 * K_probe₂ * L_cap₂ +
                    2 * K_probe₁ : ℕ) : ℝ) := by
              norm_cast
            exact hc_f_r.trans (hA_cap_tot.trans
              (mul_le_mul_of_nonneg_left (hdeg_bd i).1 hc_cap.le))
          have hSA_lb : (1 / 4 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32) ≤ (#S_A : ℝ) := by
            have hW1_sub : W₁ ⊆ S_A ∪ (st₂.A \ st₁.A) := fun w hw ↦ by
              by_cases hw2 : w ∈ st₂.A
              · exact Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨hw2, (mem_unexposedComp.mp (hW₁_unexp hw)).2⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hw2⟩)
            have hcard_w : (#W₁ : ℝ) ≤ (#S_A : ℝ) + (#(st₂.A \ st₁.A) : ℝ) := by
              exact_mod_cast (Finset.card_le_card hW1_sub).trans (Finset.card_union_le _ _)
            have hMu1 : (1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32) ≤ (#W₁ : ℝ) := by
              have h1 : (1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32) ≤ (M_unexp₁ : ℝ) := by
                rw [show τ / 32 = τ₁ / 2 by dsimp [τ₁]; ring]
                exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
              exact h1.trans (Nat.cast_le.mpr hgs₁.2.2)
            have hs2_r : (#(st₂.A \ st₁.A) : ℝ) ≤
                (1 / 4 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32) :=
              ((Nat.cast_le (α := ℝ)).mpr hcA₂_diff).trans hs2_A_le
            linarith only [hcard_w, hMu1, hs2_r]
          have hW₂_lb : (1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 2) ≤ (#W₂ : ℝ) :=
            ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)).trans
              (Nat.cast_le.mpr hMu₂_le)
          have hno := agreesOn_bal_no_edge_le_exp (deg := deg n) (θ := θ) hinv₂.f_closed hij
            hSA_unexp (hW₂_spec σ₂ hσ₂E).1 hdisj_SAW₂ hi_cap
          have hexp_fac : Real.exp (-((1 - θ) / (4 * (2 * (d : ℝ) + 1))) * (#S_A : ℝ) *
              (#W₂ : ℝ) / (2 * halfTotalDeg (deg n) x.1)) ≤
              (1 / 2 : ℝ) * xm ^ (-K_exp) := by
            refine (Real.exp_le_exp.mpr ?_).trans hexp_m_le
            have hprod_ge : ((1 / 4 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32)) *
                ((1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 2)) ≤ (#S_A : ℝ) * (#W₂ : ℝ) :=
              mul_le_mul hSA_lb hW₂_lb (by positivity) (Nat.cast_nonneg _)
            have hden_pos : 0 < 2 * halfTotalDeg (deg n) x.1 :=
              lt_of_lt_of_le (by positivity) (hdeg_bd x.1).1
            have hdiv_ge : ((1 / 8 : ℝ) * xm ^ ((4 : ℝ) / 3 - 17 * τ / 32)) / ((2 * μ_D) * xm) ≤
                ((#S_A : ℝ) * (#W₂ : ℝ)) / (2 * halfTotalDeg (deg n) x.1) := by
              have h1 : (1 / 8 : ℝ) * xm ^ ((4 : ℝ) / 3 - 17 * τ / 32) =
                  ((1 / 4 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 32)) *
                    ((1 / 2 : ℝ) * xm ^ ((2 : ℝ) / 3 - τ / 2)) := by
                rw [mul_mul_mul_comm, ← Real.rpow_add hx_pos,
                  show (2 : ℝ) / 3 - τ / 32 + ((2 : ℝ) / 3 - τ / 2) =
                    (4 : ℝ) / 3 - 17 * τ / 32 by ring]
                ring
              rw [h1]
              exact div_le_div₀ (Nat.cast_nonneg (#S_A * #W₂) |>.trans_eq (by push_cast; rfl))
                hprod_ge hden_pos (hdeg_bd x.1).2
            have hsimp : ((1 - θ) / (4 * (2 * (d : ℝ) + 1))) *
                (((1 / 8 : ℝ) * xm ^ ((4 : ℝ) / 3 - 17 * τ / 32)) / ((2 * μ_D) * xm)) =
                c_merge * xm ^ γ_merge := by
              have hrp : xm ^ ((4 : ℝ) / 3 - 17 * τ / 32) = xm ^ γ_merge * xm := by
                rw [show (4 : ℝ) / 3 - 17 * τ / 32 = γ_merge + 1 by dsimp [γ_merge]; ring,
                  Real.rpow_add hx_pos, Real.rpow_one]
              rw [hrp]; dsimp only [c_merge]
              field_simp [hμD_pos.ne', hx_pos.ne']; ring
            have hcf_pos : 0 ≤ (1 - θ) / (4 * (2 * (d : ℝ) + 1)) :=
              div_nonneg (sub_nonneg.mpr hθ.2.le) (by positivity)
            have hmul := mul_le_mul_of_nonneg_left hdiv_ge hcf_pos
            have hrhs : -((1 - θ) / (4 * (2 * (d : ℝ) + 1))) * (#S_A : ℝ) *
                (#W₂ : ℝ) / (2 * halfTotalDeg (deg n) x.1) =
                -(((1 - θ) / (4 * (2 * (d : ℝ) + 1))) *
                  (((#S_A : ℝ) * (#W₂ : ℝ)) / (2 * halfTotalDeg (deg n) x.1))) := by ring
            have hlhs_neg : -c_merge * (m n : ℝ) ^ ((1 : ℝ) / 3 - 17 * τ / 32) =
                -(c_merge * xm ^ γ_merge) := by dsimp only [xm, γ_merge]; ring
            rw [hrhs, hlhs_neg, ← hsimp]
            exact neg_le_neg hmul
          refine (measureReal_mono hno_edge (measure_ne_top _ _)).trans
            (hno.trans (mul_le_mul_of_nonneg_right hexp_fac measureReal_nonneg))
        · rw [Set.not_nonempty_iff_eq_empty.mp hne₂, measureReal_empty]; positivity
      have hcov₁ : E₁ ∩ BadPair ⊆
          (E₁ ∩ {σ | (res₂ σ).2.1 = 1 ∨ ((res₂ σ).2.1 = 2 ∧ #(res₂ σ).2.2 < M_unexp₂)}) ∪
            (E₁ ∩ GoodProbe₂) := fun σ ⟨hσE, hbp⟩ ↦ by
        obtain ⟨_, _, _, _, _, _, hst_or, hst0_card, _⟩ := vertexSpreadFromState_spec
          hk3 θ B_max ν_crit T₁₂ K_seed₂ G_grow₂ T_2₂ L_cap₂ K_probe₂ (le_max_left 1 _)
          h2KL₂ hinv₁ hx_not₁ hσE.1 hσE.2
        rcases hst_or with h0 | h1 | h2
        · exfalso
          have hle := hst0_card (hbad_props σ ⟨hσE, hbp⟩).2 h0
          have hle_r : (#(componentFinset σ x) : ℝ) ≤ ((T₁₂ + 1 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith only [hbp.2.1, hle_r, hfail2_lt]
        · exact .inl ⟨hσE, .inl h1⟩
        · by_cases hlt : #(res₂ σ).2.2 < M_unexp₂
          · exact .inl ⟨hσE, .inr ⟨h2, hlt⟩⟩
          · exact .inr ⟨hσE, hbp, h2, not_lt.mp hlt⟩
      refine ((measureReal_mono hcov₁ (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)).trans ((add_le_add hb_short hb_probe).trans_eq ?_)
      dsimp only [xm]; ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hne₁, measureReal_empty]; positivity

end Papers.arxiv_2108_04112
