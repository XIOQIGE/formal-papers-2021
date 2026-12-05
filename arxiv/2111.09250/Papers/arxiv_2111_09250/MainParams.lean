module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.MainProofsAux

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter Instantiation and Threshold Inequalities for Theorem 1.1

Elementary asymptotic threshold lemmas (`eventually_const_le_rpow`,
`eventually_const_mul_log_le_rpow`, `eventually_log_ge`) and algebraic verification of the
parameter inequalities needed to invoke `prob_sparse_renormalized_not_posSemidef_lt` at
`c_0 = 1400`, `C = 512`, `D_V = 40 * d * (⌈log n⌉ + 1)`, `M_m = 2`, `B_v = 4`, `W_L = n ^ 4`,
`ε = 1 / (20 * n ^ 2)`.
-/

public section

namespace Papers.arxiv_2111_09250

open Real

/-! ### Elementary asymptotic thresholds -/

/-- For any `K > 0` and `α > 0`, `K ≤ (n : ℝ) ^ α` holds for all sufficiently large `n : ℕ`. -/
theorem eventually_const_le_rpow (K α : ℝ) (hK : 0 < K) (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ (n : ℝ) ^ α := by
  refine ⟨Nat.ceil (K ^ (1 / α)) + 1, fun n hn ↦ ?_⟩
  have h1 : K ^ (1 / α) ≤ (n : ℝ) := by
    have hceil : K ^ (1 / α) ≤ (Nat.ceil (K ^ (1 / α)) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (K ^ (1 / α)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    linarith
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) h1 hα.le
  rw [← Real.rpow_mul hK.le, one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one] at h2
  exact h2

/-- For any `K > 0` and `α > 0`, `K * log n ≤ (n : ℝ) ^ α` for all sufficiently large `n : ℕ`. -/
theorem eventually_const_mul_log_le_rpow (K α : ℝ) (hK : 0 < K) (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * Real.log (n : ℝ) ≤ (n : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := eventually_const_le_rpow (K / (α / 2)) (α / 2) (by positivity) (by positivity)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (α / 2) / (α / 2) :=
    Real.log_le_rpow_div (by positivity) (by positivity)
  have hK' : K / (α / 2) ≤ (n : ℝ) ^ (α / 2) := hN n (le_trans (le_max_left N 1) hn)
  calc K * Real.log (n : ℝ)
      ≤ K * ((n : ℝ) ^ (α / 2) / (α / 2)) := mul_le_mul_of_nonneg_left hlog hK.le
    _ = (K / (α / 2)) * (n : ℝ) ^ (α / 2) := by ring
    _ ≤ (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) :=
        mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg (by positivity) _)
    _ = (n : ℝ) ^ α := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]; congr 1; ring

/-- For any `C : ℝ`, `C ≤ log n` holds for all sufficiently large `n : ℕ`. -/
theorem eventually_log_ge (C : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ Real.log (n : ℝ) := by
  refine ⟨Nat.ceil (Real.exp C) + 1, fun n hn ↦ ?_⟩
  have h1 : Real.exp C ≤ (n : ℝ) := by
    have hceil : Real.exp C ≤ (Nat.ceil (Real.exp C) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (Real.exp C) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    linarith
  have h2 := Real.log_le_log (Real.exp_pos C) h1
  rwa [Real.log_exp] at h2

/-- Combined pure-`n` threshold used by Theorem 1.1 (`main_sos_lower_bound`). -/
theorem exists_main_threshold :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      2000 ≤ Real.log (n : ℝ) ∧
      80 * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200) ∧
      (1024 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12000) := by
  obtain ⟨N₁, hN₁⟩ := eventually_log_ge 2000
  obtain ⟨N₂, hN₂⟩ := eventually_const_mul_log_le_rpow 80 (1 / 200) (by norm_num) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := eventually_const_le_rpow 1024 (1 / 12000) (by norm_num) (by norm_num)
  exact ⟨max N₁ (max N₂ N₃), fun n hn ↦
    ⟨hN₁ n (le_trans (le_max_left _ _) hn),
     hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn),
     hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)⟩⟩

/-- Helper: `1024 ≤ n ^ (1 / 12000)` implies `2 ^ m ≤ n ^ (1 / 100)` for all `m ≤ 1200`. -/
private lemma two_pow_le_rpow_of_1024 {n m : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hconst : (1024 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12000)) (hm : m ≤ 1200) :
    (2 : ℝ) ^ m ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
  have h10 : (2 : ℝ) ^ 10 ≤ (n : ℝ) ^ ((1 : ℝ) / 12000) := by
    have : (2 : ℝ) ^ 10 = 1024 := by norm_num
    linarith only [this, hconst]
  calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (10 * 120) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((2 : ℝ) ^ 10) ^ 120 := pow_mul 2 10 120
    _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 12000)) ^ 120 := pow_le_pow_left₀ (by positivity) h10 120
    _ = (n : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [← Real.rpow_natCast _ 120, ← Real.rpow_mul hn_pos.le]; norm_num

/-! ### Part 1: Basic `d, D_V, p` parameter bounds -/

/-- Derives all elementary `d, D_V, p` inequalities in the nontrivial sparse regime of
Theorem 1.1. -/
theorem main_sparse_basic_bounds {n D_SoS : ℕ} {d_deg k : ℝ}
    (hlog : 2000 ≤ Real.log (n : ℝ))
    (hlog_rpow : 80 * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200))
    (hconst : (1024 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12000))
    (hd_lo : (Real.log (n : ℝ)) ^ 2 ≤ d_deg)
    (hd_hi : d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (hD2 : 2 ≤ D_SoS)
    (hk_lo : (n : ℝ) / (8 * d_deg) < k)
    (hk_hi : k ≤ (n : ℝ) / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg)) :
    let p : ℝ := d_deg / (n : ℝ)
    let d : ℕ := (D_SoS + 1) / 2
    let D_V : ℕ := 40 * d * (Nat.ceil (Real.log (n : ℝ)) + 1)
    (2000 : ℝ) ≤ (n : ℝ) ∧ 0 < p ∧ p ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) ∧ p ≤ 1 / 2 ∧
    (1 : ℝ) ≤ (n : ℝ) * p ∧ (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200) ∧
    40 * (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ) ∧
    (D_V : ℝ) ≤ 80 * (d : ℝ) * Real.log (n : ℝ) ∧
    (D_V : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) ∧ (D_V : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) ∧
    4 * (D_V : ℝ) ^ 4 * p ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) ∧
    8 * (D_V : ℝ) ^ 4 * p ≤ 1 ∧
    Real.sqrt (2 * p) ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) ∧
    8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ (n : ℝ) ^ (-(1 : ℝ) / 6) ∧
    8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1 ∧
    (8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p) ≤ 1 ∧
    5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p) := by
  intro p d D_V
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hlog_le : Real.log (n : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hle
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge2000 : (2000 : ℝ) ≤ (n : ℝ) :=
    hlog.trans (by linarith [Real.log_le_sub_one_of_pos hn_pos])
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hd_deg_ge1 : (1 : ℝ) ≤ d_deg := by nlinarith
  have hd_deg_pos : 0 < d_deg := by linarith
  have hp0 : 0 < p := div_pos hd_deg_pos hn_pos
  have hnp_eq : (n : ℝ) * p = d_deg := mul_div_cancel₀ d_deg hn_pos.ne'
  have hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p := hnp_eq.symm ▸ hd_deg_ge1
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → (n : ℝ) ^ a ≤ (n : ℝ) ^ b := fun hab ↦
    Real.rpow_le_rpow_of_exponent_le hn_gt1.le hab
  have h2pow_le : ∀ {m : ℕ}, m ≤ 1200 → (2 : ℝ) ^ m ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := fun hm ↦
    two_pow_le_rpow_of_1024 hn_pos hconst hm
  have hp_le : p ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc p = d_deg / (n : ℝ) := rfl
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) := div_le_div_of_nonneg_right hd_hi hn_pos.le
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = (n : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hp12 : p ≤ 1 / 2 := by
    have hsqrt : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc p ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := hp_le
      _ = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le]
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hsqrt
      _ = 1 / 2 := by norm_num
  have hD_ge2R : (2 : ℝ) ≤ (D_SoS : ℝ) := by exact_mod_cast hD2
  have hD_posR : (0 : ℝ) < (D_SoS : ℝ) := by linarith
  have hd_le_DR : (d : ℝ) ≤ (D_SoS : ℝ) := by exact_mod_cast (by omega : d ≤ D_SoS)
  have hD_vs_sqrt : (D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) < 8 * Real.sqrt d_deg := by
    have hlt := lt_of_lt_of_le hk_lo hk_hi
    have hden1 : 0 < 8 * d_deg := by positivity
    have hden2 : 0 < (D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg := by positivity
    rw [div_lt_div_iff₀ hden1 hden2] at hlt
    have hlt2 : (D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg < 8 * d_deg := by nlinarith
    have hsq : Real.sqrt d_deg * Real.sqrt d_deg = d_deg := Real.mul_self_sqrt hd_deg_pos.le
    nlinarith [Real.sqrt_pos.mpr hd_deg_pos]
  have hD_le_rpow : (D_SoS : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200) := by
    have hsqrt_le : Real.sqrt d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      calc d_deg ^ ((1 : ℝ) / 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hd_deg_pos.le hd_hi (by norm_num)
        _ = (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    have h8_le : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
    have hD1400 : (D_SoS : ℝ) ^ 1400 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (D_SoS : ℝ) ^ 1400 ≤ (D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have h2 : 8 * Real.sqrt d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul h8_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      have h3 : (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]; exact hrpow_mono (by norm_num)
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hD1400 (by norm_num : (0 : ℝ) ≤ 1 / 1400)
    rw [← Real.rpow_natCast (D_SoS : ℝ) 1400, ← Real.rpow_mul hD_posR.le,
      ← Real.rpow_mul hn_pos.le] at hpow
    have heq1 : ((1400 : ℕ) : ℝ) * (1 / 1400 : ℝ) = 1 := by norm_num
    rw [heq1, Real.rpow_one] at hpow
    exact hpow.trans (hrpow_mono (by norm_num))
  have hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200) := hd_le_DR.trans hD_le_rpow
  have hDV_lo : 40 * (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ) := by
    have hceil : Real.log (n : ℝ) ≤ (Nat.ceil (Real.log (n : ℝ)) : ℝ) := Nat.le_ceil _
    have h1 : Real.log (n : ℝ) ≤ ((Nat.ceil (Real.log (n : ℝ)) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    dsimp only [D_V]; push_cast; nlinarith
  have hDV_hi : (D_V : ℝ) ≤ 80 * (d : ℝ) * Real.log (n : ℝ) := by
    have hceil : (Nat.ceil (Real.log (n : ℝ)) : ℝ) < Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one hlog_pos.le
    have h1 : ((Nat.ceil (Real.log (n : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      push_cast; linarith
    dsimp only [D_V]; push_cast; nlinarith
  have hDV_le_rpow : (D_V : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
    calc (D_V : ℝ) ≤ (d : ℝ) * (80 * Real.log (n : ℝ)) := by linarith
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 200) * (n : ℝ) ^ ((1 : ℝ) / 200) :=
          mul_le_mul hd_le_rpow hlog_rpow (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hDV3 : (D_V : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (D_V : ℝ) ^ 3 ≤ ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hDV_le_rpow 3
      _ = (n : ℝ) ^ ((3 : ℝ) / 100) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hrpow_mono (by norm_num)
  have hDV4p_le : 4 * (D_V : ℝ) ^ 4 * p ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
    have hDV4 : (D_V : ℝ) ^ 4 ≤ (n : ℝ) ^ ((4 : ℝ) / 100) := by
      calc (D_V : ℝ) ^ 4 ≤ ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hDV_le_rpow 4
        _ = (n : ℝ) ^ ((4 : ℝ) / 100) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]; norm_num
    calc 4 * (D_V : ℝ) ^ 4 * p
        ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((4 : ℝ) / 100) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul h4 hDV4 (by positivity) (by positivity)) hp_le hp0.le
            (by positivity)
      _ = (n : ℝ) ^ (-(45 : ℝ) / 100) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) := hrpow_mono (by norm_num)
  have h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      simpa using h2pow_le (m := 1) (by norm_num)
    calc 8 * (D_V : ℝ) ^ 4 * p = 2 * (4 * (D_V : ℝ) ^ 4 * p) := by ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ (-(2 : ℝ) / 5) :=
          mul_le_mul h2 hDV4p_le (by positivity) (by positivity)
      _ = (n : ℝ) ^ (-(39 : ℝ) / 100) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := hrpow_mono (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hsqrt2p_le : Real.sqrt (2 * p) ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      simpa using h2pow_le (m := 1) (by norm_num)
    rw [Real.sqrt_eq_rpow]
    calc (2 * p) ^ ((1 : ℝ) / 2)
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul h2le hp_le hp0.le (by positivity)) (by norm_num)
      _ = (n : ℝ) ^ (-(49 : ℝ) / 200) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) := hrpow_mono (by norm_num)
  have h8DV_sqrt2p : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ (n : ℝ) ^ (-(1 : ℝ) / 6) := by
    have h8_le : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
    calc 8 * (D_V : ℝ) * Real.sqrt (2 * p)
        ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ (-(1 : ℝ) / 5) :=
          mul_le_mul (mul_le_mul h8_le hDV_le_rpow (Nat.cast_nonneg _) (by positivity))
            hsqrt2p_le (Real.sqrt_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (-(18 : ℝ) / 100) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 6) := hrpow_mono (by norm_num)
  have h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1 :=
    h8DV_sqrt2p.trans ((hrpow_mono (by norm_num : -(1 : ℝ) / 6 ≤ 0)).trans_eq (Real.rpow_zero _))
  have h8_cube : (8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p) ≤ 1 := by
    have h512 : (8 : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      calc (8 : ℝ) ^ 3 = (2 : ℝ) ^ 9 := by norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
    have hDV3' : (D_V : ℝ) ^ 3 ≤ (n : ℝ) ^ ((3 : ℝ) / 100) := by
      calc (D_V : ℝ) ^ 3 ≤ ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hDV_le_rpow 3
        _ = (n : ℝ) ^ ((3 : ℝ) / 100) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]; norm_num
    calc (8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p)
        = (8 : ℝ) ^ 3 * (D_V : ℝ) ^ 3 * Real.sqrt (2 * p) := by ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((3 : ℝ) / 100) * (n : ℝ) ^ (-(1 : ℝ) / 5) :=
          mul_le_mul (mul_le_mul h512 hDV3' (by positivity) (by positivity))
            hsqrt2p_le (Real.sqrt_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (-(16 : ℝ) / 100) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := hrpow_mono (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p) := by
    have h2_12 : (3200 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
    have h1 : (2 : ℝ) ^ 12 * (D_SoS : ℝ) ≤ (D_SoS : ℝ) ^ 1400 := by
      have hpow : (2 : ℝ) ^ 12 ≤ (D_SoS : ℝ) ^ 1399 :=
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 12 ≤ 1399)).trans
          (pow_le_pow_left₀ (by norm_num) hD_ge2R 1399)
      calc (2 : ℝ) ^ 12 * (D_SoS : ℝ) ≤ (D_SoS : ℝ) ^ 1399 * (D_SoS : ℝ) :=
            mul_le_mul_of_nonneg_right hpow hD_posR.le
        _ = (D_SoS : ℝ) ^ 1400 := by rw [← pow_succ]
    have h2 : 400 * (d : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt d_deg := by
      have h3 : 3200 * (d : ℝ) * Real.log (n : ℝ) ≤ (D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) := by
        have h3200 : 3200 * (d : ℝ) ≤ (D_SoS : ℝ) ^ 1400 := by
          calc 3200 * (d : ℝ) ≤ (2 : ℝ) ^ 12 * (D_SoS : ℝ) := by
                nlinarith only [h2_12, hd_le_DR, hD_posR]
            _ ≤ (D_SoS : ℝ) ^ 1400 := h1
        exact mul_le_mul_of_nonneg_right h3200 hlog_pos.le
      linarith only [h3, hD_vs_sqrt]
    have hsqrt_mono : Real.sqrt d_deg ≤ Real.sqrt (2 * (n : ℝ) * p) := by
      rw [mul_assoc, hnp_eq]; exact Real.sqrt_le_sqrt (by linarith)
    linarith only [hDV_hi, h2, hsqrt_mono]
  exact ⟨hn_ge2000, hp0, hp_le, hp12, hnp_ge1, hd_le_rpow, hDV_lo, hDV_hi, hDV_le_rpow,
    hDV3, hDV4p_le, h8, hsqrt2p_le, h8DV_sqrt2p, h8_sqrt, h8_cube, hsep_cancel⟩

/-! ### Part 2: Decay, `M_m`, `W_L`, and `δ_frob` bounds -/

/-- Verifies the `M_m`, `W_L`, and five decay hypotheses of
`prob_sparse_renormalized_not_posSemidef_lt` at `C = 512`, `M_m = 2`, `B_v = 4`, `W_L = n ^ 4`,
`ε = 1 / (20 * n ^ 2)`. -/
theorem main_sparse_decay_bounds {n D_SoS d D_V : ℕ} {d_deg k : ℝ}
    (hlog : 2000 ≤ Real.log (n : ℝ))
    (hn_ge2000 : (2000 : ℝ) ≤ (n : ℝ))
    (hconst : (1024 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12000))
    (hd_deg_ge1 : (1 : ℝ) ≤ d_deg)
    (hD2 : 2 ≤ D_SoS) (hd1 : 1 ≤ d) (hd_le_D : d ≤ D_SoS) (hDV1 : 1 ≤ D_V)
    (hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200))
    (hDV_lo : 40 * (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hDV_hi : (D_V : ℝ) ≤ 80 * (d : ℝ) * Real.log (n : ℝ))
    (hk_pos : 0 < k)
    (hk_hi : k ≤ (n : ℝ) / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg))
    (hp_le : d_deg / (n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2))
    (hp12 : d_deg / (n : ℝ) ≤ 1 / 2) :
    let p : ℝ := d_deg / (n : ℝ)
    let C : ℕ := 512
    let M_m : ℝ := 2
    let B_v : ℝ := 4
    let W_L : ℝ := (n : ℝ) ^ 4
    let ε : ℝ := 1 / (20 * (n : ℝ) ^ 2)
    ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m ∧
    (1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * cBase d C) ^ 2 * k ≤ W_L ∧
    (160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 ∧
    (640 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 ∧
    ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
      (2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
        (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 ∧
    B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
      (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)))) ≤ 1 ∧
    B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
  intro p C M_m B_v W_L ε
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hd_deg_pos : 0 < d_deg := by linarith
  have hp0 : 0 < p := div_pos hd_deg_pos hn_pos
  have hnp_eq : (n : ℝ) * p = d_deg := mul_div_cancel₀ d_deg hn_pos.ne'
  have hD_ge2R : (2 : ℝ) ≤ (D_SoS : ℝ) := by exact_mod_cast hD2
  have hD_posR : (0 : ℝ) < (D_SoS : ℝ) := by linarith
  have hd_le_DR : (d : ℝ) ≤ (D_SoS : ℝ) := by exact_mod_cast hd_le_D
  have hd_ge1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_posR : (0 : ℝ) < (d : ℝ) := by linarith
  have hε_pos : 0 < ε := by positivity
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → (n : ℝ) ^ a ≤ (n : ℝ) ^ b := fun hab ↦
    Real.rpow_le_rpow_of_exponent_le hn_gt1.le hab
  have h2pow_le : ∀ {m : ℕ}, m ≤ 1200 → (2 : ℝ) ^ m ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := fun hm ↦
    two_pow_le_rpow_of_1024 hn_pos hconst hm
  have hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m := by
    have hinv_le : (1 - p)⁻¹ ≤ Real.exp (2 * p) := by
      have h1 : (1 - p)⁻¹ ≤ 1 + 2 * p := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - p)]; nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * p)])
    have h4pd : 4 * p * (d : ℝ) ≤ 1 / 2 := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
      calc 4 * p * (d : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 200) :=
            mul_le_mul (mul_le_mul h4 hp_le hp0.le (by positivity)) hd_le_rpow
              (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ (-(97 : ℝ) / 200) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 100) := hrpow_mono (by norm_num)
        _ ≤ 1 / 2 := by
            have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
              simpa using h2pow_le (m := 1) (by norm_num)
            rw [show (-(1 : ℝ) / 100) = -((1 : ℝ) / 100) by ring, Real.rpow_neg hn_pos.le,
              ← one_div]
            exact one_div_le_one_div_of_le (by norm_num) h2
    calc ((1 - p)⁻¹) ^ (2 * d : ℝ)
        ≤ (Real.exp (2 * p)) ^ (2 * (d : ℝ)) :=
          Real.rpow_le_rpow (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 - p)) hinv_le (by positivity)
      _ = Real.exp (4 * p * (d : ℝ)) := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h4pd
      _ ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
  have hroot_40 : (40 / ε) ^ (1 / (2 * (D_V : ℝ))) ≤ 2 := by
    have h40 : 40 / ε ≤ (n : ℝ) ^ 3 := by
      have heq : 40 / ε = 800 * (n : ℝ) ^ 2 := by dsimp only [ε]; field_simp [hn_pos.ne']; ring
      rw [heq, pow_succ]; nlinarith only [hn_ge2000, sq_nonneg (n : ℝ)]
    have hexp_le : (3 : ℝ) * Real.log (n : ℝ) / (2 * (D_V : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hDV_lo, hd_ge1R, hlog_pos]
    calc (40 / ε) ^ (1 / (2 * (D_V : ℝ)))
        ≤ ((n : ℝ) ^ 3) ^ (1 / (2 * (D_V : ℝ))) :=
          Real.rpow_le_rpow (by positivity) h40 (by positivity)
      _ = Real.exp (3 * Real.log (n : ℝ) / (2 * (D_V : ℝ))) := by
          rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le,
            Real.rpow_def_of_pos hn_pos]
          congr 1; push_cast; ring
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
  have hroot_4d : (4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ)) ≤ 2 := by
    have h4d : 4 * (d : ℝ) / ε ≤ (n : ℝ) ^ 3 := by
      have heq : 4 * (d : ℝ) / ε = 80 * (d : ℝ) * (n : ℝ) ^ 2 := by
        dsimp only [ε]; field_simp [hn_pos.ne']; ring
      rw [heq]
      have h80d : 80 * (d : ℝ) ≤ (n : ℝ) := by
        have h80 : (80 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
          calc (80 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
        calc 80 * (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 200) :=
              mul_le_mul h80 hd_le_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (n : ℝ) ^ ((3 : ℝ) / 200) := by rw [← Real.rpow_add hn_pos]; norm_num
          _ ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc 80 * (d : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h80d (sq_nonneg _)
        _ = (n : ℝ) ^ 3 := by ring
    have hexp_le : (3 : ℝ) * Real.log (n : ℝ) / (D_V : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hDV_lo, hd_ge1R, hlog_pos]
    calc (4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))
        ≤ ((n : ℝ) ^ 3) ^ (1 / (D_V : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h4d (by positivity)
      _ = Real.exp (3 * Real.log (n : ℝ) / (D_V : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le,
            Real.rpow_def_of_pos hn_pos]
          congr 1; push_cast; ring
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
  have hcBase_513 : cBase d (C + 1) ≤ (2 : ℝ) ^ 524 * (d : ℝ) ^ 44 := by
    simp only [cBase_eq]
    have h1 : (((C + 1 + 12 : ℕ) : ℝ) ^ 2) ≤ (2 : ℝ) ^ 20 := by dsimp only [C]; norm_num
    have h2 : (((2 * (C + 1) * d : ℕ) : ℝ) ^ 44) ≤ (2 : ℝ) ^ 484 * (d : ℝ) ^ 44 := by
      have hcast : ((2 * (C + 1) * d : ℕ) : ℝ) = (1026 : ℝ) * (d : ℝ) := by
        dsimp only [C]; push_cast; ring
      rw [hcast, mul_pow]
      have h1026 : (1026 : ℝ) ^ 44 ≤ (2 : ℝ) ^ 484 := by
        calc (1026 : ℝ) ^ 44 ≤ ((2 : ℝ) ^ 11) ^ 44 :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) 44
          _ = (2 : ℝ) ^ 484 := (pow_mul (2 : ℝ) 11 44).symm
      exact mul_le_mul_of_nonneg_right h1026 (by positivity)
    calc (2 ^ 20 : ℝ) * (((C + 1 + 12 : ℕ) : ℝ) ^ 2) * (((2 * (C + 1) * d : ℕ) : ℝ) ^ 44)
        ≤ (2 ^ 20 : ℝ) * (2 : ℝ) ^ 20 * ((2 : ℝ) ^ 484 * (d : ℝ) ^ 44) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
            (by positivity)
      _ = (2 : ℝ) ^ 524 * (d : ℝ) ^ 44 := by rw [← mul_assoc, ← pow_add, ← pow_add]
  have hcBase_le : cBase d C ≤ cBase d (C + 1) := cBase_mono_C (by omega)
  have hcBase_nn : 0 ≤ cBase d C := le_trans (by norm_num) (cBase_ge_one hd1 (by omega))
  have hcBase1_nn : 0 ≤ cBase d (C + 1) := hcBase_nn.trans hcBase_le
  have hcBase_rpow : cBase d (C + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hd44 : (d : ℝ) ^ 44 ≤ (n : ℝ) ^ ((44 : ℝ) / 200) := by
      calc (d : ℝ) ^ 44 ≤ ((n : ℝ) ^ ((1 : ℝ) / 200)) ^ 44 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_rpow 44
        _ = (n : ℝ) ^ ((44 : ℝ) / 200) := by
            rw [← Real.rpow_natCast _ 44, ← Real.rpow_mul hn_pos.le]; norm_num
    calc cBase d (C + 1) ≤ (2 : ℝ) ^ 524 * (d : ℝ) ^ 44 := hcBase_513
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((44 : ℝ) / 200) :=
          mul_le_mul (h2pow_le (by norm_num)) hd44 (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((46 : ℝ) / 200) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := hrpow_mono (by norm_num)
  have hk_ratio : k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ) ≤
      2 / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ)) := by
    have hsqrt2 : Real.sqrt (2 * (n : ℝ) * p) = Real.sqrt 2 * Real.sqrt d_deg := by
      rw [mul_assoc, hnp_eq, ← Real.sqrt_mul (by norm_num)]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have h1 : k * Real.sqrt d_deg / (n : ℝ) ≤ 1 / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ)) := by
      rw [div_le_iff₀ hn_pos]
      calc k * Real.sqrt d_deg
          ≤ ((n : ℝ) / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg)) *
              Real.sqrt d_deg :=
            mul_le_mul_of_nonneg_right hk_hi (Real.sqrt_nonneg _)
        _ = 1 / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ)) * (n : ℝ) := by
            have hs : Real.sqrt d_deg ≠ 0 := (Real.sqrt_pos.mpr hd_deg_pos).ne'
            field_simp [hs, hD_posR.ne', hlog_pos.ne']
    rw [hsqrt2]
    calc k * (Real.sqrt 2 * Real.sqrt d_deg) / (n : ℝ)
        = Real.sqrt 2 * (k * Real.sqrt d_deg / (n : ℝ)) := by ring
      _ ≤ 2 * (1 / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ))) :=
          mul_le_mul hsqrt2_le h1 (by positivity) (by norm_num)
      _ = 2 / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ)) := by ring
  have hdecay_int : ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
      (2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
        (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have h5DV : 5 * (D_V : ℝ) ≤ (2 : ℝ) ^ 9 * (d : ℝ) * Real.log (n : ℝ) := by
      have : 5 * (D_V : ℝ) ≤ 400 * (d : ℝ) * Real.log (n : ℝ) := by linarith only [hDV_hi]
      have h400 : (400 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
      exact this.trans (by
        have := mul_le_mul_of_nonneg_right h400 (mul_nonneg hd_posR.le hlog_pos.le)
        linarith only [this])
    have hc2 : (cBase d (C + 1)) ^ 2 ≤ (2 : ℝ) ^ 1048 * (d : ℝ) ^ 88 := by
      calc (cBase d (C + 1)) ^ 2 ≤ ((2 : ℝ) ^ 524 * (d : ℝ) ^ 44) ^ 2 :=
            pow_le_pow_left₀ (hcBase_nn.trans hcBase_le) hcBase_513 2
        _ = (2 : ℝ) ^ 1048 * (d : ℝ) ^ 88 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have hD_crushes : (2 : ℝ) ^ 1201 * (d : ℝ) ^ 107 ≤ (D_SoS : ℝ) ^ 1400 := by
      have h2_1201 : (2 : ℝ) ^ 1201 ≤ (D_SoS : ℝ) ^ 1293 :=
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1201 ≤ 1293)).trans
          (pow_le_pow_left₀ (by norm_num) hD_ge2R 1293)
      have hd107 : (d : ℝ) ^ 107 ≤ (D_SoS : ℝ) ^ 107 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_DR 107
      calc (2 : ℝ) ^ 1201 * (d : ℝ) ^ 107
          ≤ (D_SoS : ℝ) ^ 1293 * (D_SoS : ℝ) ^ 107 :=
            mul_le_mul h2_1201 hd107 (by positivity) (by positivity)
        _ = (D_SoS : ℝ) ^ 1400 := (pow_add (D_SoS : ℝ) 1293 107).symm
    have hinner : 2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
          (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤
        (2 : ℝ) ^ 1200 * (d : ℝ) ^ 107 / (D_SoS : ℝ) ^ 1400 := by
      have hprod1 : 2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
            (5 * (D_V : ℝ)) ≤
          2 ^ 140 * (d : ℝ) ^ 18 * (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 1048 * (d : ℝ) ^ 88) *
            ((2 : ℝ) ^ 9 * (d : ℝ) * Real.log (n : ℝ)) := by
        dsimp only [M_m]
        have ha := mul_le_mul_of_nonneg_left hc2
          (by positivity : (0 : ℝ) ≤ 2 ^ 140 * (d : ℝ) ^ 18 * 2 ^ 2)
        exact mul_le_mul ha h5DV (by positivity) (by positivity)
      have h2sum : (2 : ℝ) ^ 140 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ 1048 * (2 : ℝ) ^ 9 * 2 =
          (2 : ℝ) ^ 1200 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]
      have hdsum : (d : ℝ) ^ 18 * (d : ℝ) ^ 88 * (d : ℝ) = (d : ℝ) ^ 107 := by
        rw [← pow_add, ← pow_succ]
      calc _ ≤ (2 ^ 140 * (d : ℝ) ^ 18 * (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 1048 * (d : ℝ) ^ 88) *
              ((2 : ℝ) ^ 9 * (d : ℝ) * Real.log (n : ℝ))) *
            (2 / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ))) :=
            mul_le_mul hprod1 hk_ratio (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ 140 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ 1048 * (2 : ℝ) ^ 9 * 2) *
              ((d : ℝ) ^ 18 * (d : ℝ) ^ 88 * (d : ℝ)) / (D_SoS : ℝ) ^ 1400 := by
            field_simp [hD_posR.ne', hlog_pos.ne']
        _ = (2 : ℝ) ^ 1200 * (d : ℝ) ^ 107 / (D_SoS : ℝ) ^ 1400 := by rw [h2sum, hdsum]
    calc ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) * _
        ≤ 2 * ((2 : ℝ) ^ 1200 * (d : ℝ) ^ 107 / (D_SoS : ℝ) ^ 1400) :=
          mul_le_mul hroot_4d hinner (by positivity) (by norm_num)
      _ = (2 * (2 : ℝ) ^ 1200) * (d : ℝ) ^ 107 / (D_SoS : ℝ) ^ 1400 := by
          rw [← mul_div_assoc, mul_assoc]
      _ = ((2 : ℝ) ^ 1201 * (d : ℝ) ^ 107) / (D_SoS : ℝ) ^ 1400 := by rw [← pow_succ']
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hD_crushes
  clear hcBase_513
  have hroot_ge1 : (1 : ℝ) ≤ (4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ)) := by
    refine Real.one_le_rpow ?_ (by positivity)
    rw [one_le_div hε_pos]
    have hε1 : ε ≤ 1 := by
      dsimp only [ε]; rw [div_le_one (by positivity)]; nlinarith only [hn_ge2000]
    linarith only [hε1, hd_ge1R]
  have hcore_core : 2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
      (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1 := by
    have hnn : 0 ≤ 2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
        (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by positivity
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) * _ := mul_le_mul_of_nonneg_right hroot_ge1 hnn
      _ ≤ 1 := hdecay_int
  have hdecay_left : (640 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have h1 : (640 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 * 4 ≤ (2 : ℝ) ^ 140 := by
      have ha := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hroot_40 (by norm_num : (0 : ℝ) ≤ 640)) 2
      have hb : (640 * (2 : ℝ)) ^ 2 * 4 ≤ (2 : ℝ) ^ 24 := by norm_num
      have hc : (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ 140 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [ha, hb, hc]
    have hd2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 18 := pow_le_pow_right₀ hd_ge1R (by omega)
    have hc2 : (cBase d C) ^ 2 ≤ (cBase d (C + 1)) ^ 2 := pow_le_pow_left₀ hcBase_nn hcBase_le 2
    calc _ = ((640 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 * 4) * (d : ℝ) ^ 2 * M_m ^ 2 *
            (cBase d C) ^ 2 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by
          ring
      _ ≤ (2 : ℝ) ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 * (5 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by gcongr
      _ ≤ 1 := hcore_core
  have hdecay_mid : (160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (160 : ℝ) ≤ 640) (by positivity)) 2)
      (by positivity)) hdecay_left
  have hdecay_C : B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have hd11 : (d : ℝ) ^ 11 ≤ (d : ℝ) ^ 18 := pow_le_pow_right₀ hd_ge1R (by omega)
    have hc1 : cBase d (C + 1) ≤ (cBase d (C + 1)) ^ 2 := by
      have hge := cBase_ge_one hd1 (by omega : 4 ≤ C + 1)
      nlinarith only [hge]
    have hcoeff : B_v * (2 : ℝ) ^ 90 ≤ (2 : ℝ) ^ 140 := by
      dsimp only [B_v]
      calc (4 : ℝ) * (2 : ℝ) ^ 90 = (2 : ℝ) ^ 2 * (2 : ℝ) ^ 90 := by norm_num
        _ = (2 : ℝ) ^ 92 := (pow_add (2 : ℝ) 2 90).symm
        _ ≤ (2 : ℝ) ^ 140 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h35 : 3 * (D_V : ℝ) ≤ 5 * (D_V : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) D_V]
    calc _ = (B_v * (2 : ℝ) ^ 90) * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 * (5 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by gcongr
      _ ≤ 1 := hcore_core
  have hdecay_L : B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
      (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)))) ≤ 1 := by
    have hsq2d : Real.sqrt ((2 * d : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
      rw [Real.sqrt_le_iff]; constructor
      · positivity
      · push_cast; nlinarith only [hd_ge1R]
    have hsq_np : Real.sqrt ((n : ℝ) * p) ≤ Real.sqrt (2 * (n : ℝ) * p) :=
      Real.sqrt_le_sqrt (by linarith only [mul_pos hn_pos hp0])
    have hcoeff : B_v * 80 ^ 2 * 2 * 2 ≤ (2 : ℝ) ^ 140 := by
      dsimp only [B_v]
      have h1 : (4 : ℝ) * 80 ^ 2 * 2 * 2 ≤ (2 : ℝ) ^ 18 := by norm_num
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hd1_18 : (d : ℝ) ≤ (d : ℝ) ^ 18 := by
      simpa using pow_le_pow_right₀ hd_ge1R (by omega : 1 ≤ 18)
    have hc1 : cBase d C ≤ (cBase d (C + 1)) ^ 2 := by
      have hge := cBase_ge_one hd1 (by omega : 4 ≤ C + 1)
      nlinarith only [hge, hcBase_le]
    have h1_5DV : (1 : ℝ) ≤ 5 * (D_V : ℝ) := by
      have : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV1
      linarith only [this]
    calc B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
            (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ))))
        ≤ B_v * (80 ^ 2 * (M_m ^ 2 * 2 * (2 * (d : ℝ)) * cBase d C *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) := by gcongr
      _ = (B_v * 80 ^ 2 * 2 * 2) * (d : ℝ) * M_m ^ 2 * cBase d C * 1 *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 * (5 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by gcongr
      _ ≤ 1 := hcore_core
  have hk_le_n : k ≤ (n : ℝ) := by
    have hden_ge1 : (1 : ℝ) ≤ (D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg := by
      have h1 : (1 : ℝ) ≤ (D_SoS : ℝ) ^ 1400 := one_le_pow₀ (by linarith only [hD_ge2R])
      have h2 : (1 : ℝ) ≤ Real.sqrt d_deg := Real.one_le_sqrt.mpr hd_deg_ge1
      have h3 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog]
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg := by gcongr
    exact hk_hi.trans (div_le_self hn_pos.le hden_ge1)
  have hWL : (1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * cBase d C) ^ 2 * k ≤
      W_L := by
    have hbase : 1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * cBase d C ≤
        (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h5120 : (1280 : ℝ) * 2 * 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
        calc (1280 : ℝ) * 2 * 2 ≤ (2 : ℝ) ^ 13 := by norm_num
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
      calc 1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * cBase d C
          ≤ (1280 * 2 * 2) * (d : ℝ) * cBase d (C + 1) := by dsimp only [M_m]; gcongr
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 200) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul (mul_le_mul h5120 hd_le_rpow (Nat.cast_nonneg _) (by positivity))
              hcBase_rpow (hcBase_nn.trans hcBase_le) (by positivity)
        _ = (n : ℝ) ^ ((53 : ℝ) / 200) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hrpow_mono (by norm_num)
    have hsq : (1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * cBase d C) ^ 2 ≤
        (n : ℝ) := by
      calc _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
        _ = (n : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
    calc _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hsq hk_le_n hk_pos.le hn_pos.le
      _ ≤ (n : ℝ) ^ 4 := by
          have : (n : ℝ) ^ 4 = ((n : ℝ) * (n : ℝ)) * ((n : ℝ) * (n : ℝ)) := by ring
          rw [this]
          exact le_mul_of_one_le_right (by positivity) (by nlinarith only [hn_ge2000])
  exact ⟨hMm, hWL, hdecay_mid, hdecay_left, hdecay_int, hdecay_L, hdecay_C⟩

/-- Verifies the three `δ_frob` threshold inequalities of
`prob_sparse_renormalized_not_posSemidef_lt` at `C = 512`, `W_L = n ^ 4`, `ε = 1 / (20 * n ^ 2)`. -/
theorem main_sparse_frob_bounds {n d : ℕ} {d_deg : ℝ}
    (hn_ge2000 : (2000 : ℝ) ≤ (n : ℝ))
    (hconst : (1024 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12000))
    (hd_hi : d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (hd_deg_ge1 : (1 : ℝ) ≤ d_deg)
    (hd1 : 1 ≤ d)
    (hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200))
    (hsqrt2p_le : Real.sqrt (2 * (d_deg / (n : ℝ))) ≤ (n : ℝ) ^ (-(1 : ℝ) / 5)) :
    let p : ℝ := d_deg / (n : ℝ)
    let C : ℕ := 512
    let W_L : ℝ := (n : ℝ) ^ 4
    let ε : ℝ := 1 / (20 * (n : ℝ) ^ 2)
    let δ_frob : ℝ := (Real.sqrt (2 * (n : ℝ) * p)) ^ d * (Real.sqrt (2 * p)) ^ ((C - 1) * d)
    δ_frob ≤ Real.sqrt ε ∧
    128 * (d : ℝ) * δ_frob ^ 2 ≤ ε ∧
    δ_frob ^ 2 ≤ 10 * ε * W_L ^ (-(d : ℝ)) := by
  intro p C W_L ε δ_frob
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hd_deg_pos : 0 < d_deg := by linarith
  have hd_ge1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hnp_eq : (n : ℝ) * p = d_deg := mul_div_cancel₀ d_deg hn_pos.ne'
  have hε_pos : 0 < ε := by positivity
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → (n : ℝ) ^ a ≤ (n : ℝ) ^ b := fun hab ↦
    Real.rpow_le_rpow_of_exponent_le hn_gt1.le hab
  have h2pow_le : ∀ {m : ℕ}, m ≤ 1200 → (2 : ℝ) ^ m ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := fun hm ↦
    two_pow_le_rpow_of_1024 hn_pos hconst hm
  have hδ_pos : 0 ≤ δ_frob := by positivity
  have hδ_le_n : δ_frob ≤ (n : ℝ) ^ (-(100 : ℝ) * (d : ℝ)) := by
    have hsq2np : Real.sqrt (2 * (n : ℝ) * p) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [mul_assoc, hnp_eq, Real.sqrt_eq_rpow]
      calc (2 * d_deg) ^ ((1 : ℝ) / 2)
          ≤ ((n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul (by simpa using h2pow_le (m := 1) (by norm_num)) hd_hi
                hd_deg_pos.le (by positivity)) (by norm_num)
        _ = (n : ℝ) ^ ((51 : ℝ) / 200) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hrpow_mono (by norm_num)
    have hbase : Real.sqrt (2 * (n : ℝ) * p) * (Real.sqrt (2 * p)) ^ (C - 1) ≤
        (n : ℝ) ^ (-(100 : ℝ)) := by
      have h511 : (Real.sqrt (2 * p)) ^ (C - 1) ≤ (n : ℝ) ^ (-(511 : ℝ) / 5) := by
        dsimp only [C]
        calc (Real.sqrt (2 * p)) ^ (512 - 1)
            ≤ ((n : ℝ) ^ (-(1 : ℝ) / 5)) ^ 511 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt2p_le 511
          _ = (n : ℝ) ^ (-(511 : ℝ) / 5) := by
              rw [← Real.rpow_natCast _ 511, ← Real.rpow_mul hn_pos.le]; norm_num
      calc Real.sqrt (2 * (n : ℝ) * p) * (Real.sqrt (2 * p)) ^ (C - 1)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(511 : ℝ) / 5) :=
            mul_le_mul hsq2np h511 (by positivity) (by positivity)
        _ = (n : ℝ) ^ (-(1017 : ℝ) / 10) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (-(100 : ℝ)) := hrpow_mono (by norm_num)
    calc δ_frob = (Real.sqrt (2 * (n : ℝ) * p) * (Real.sqrt (2 * p)) ^ (C - 1)) ^ d := by
          dsimp only [δ_frob]; rw [mul_pow, ← pow_mul]
      _ ≤ ((n : ℝ) ^ (-(100 : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (n : ℝ) ^ (-(100 : ℝ) * (d : ℝ)) := by
          rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hn_pos.le]
  have hδ_eps_mid : δ_frob ≤ Real.sqrt ε := by
    have h1 : δ_frob ≤ (n : ℝ) ^ (-(100 : ℝ)) :=
      hδ_le_n.trans (hrpow_mono (by linarith only [hd_ge1R]))
    have h2 : (n : ℝ) ^ (-(100 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := hrpow_mono (by norm_num)
    have h3 : (n : ℝ) ^ (-(2 : ℝ)) ≤ Real.sqrt ε := by
      rw [Real.le_sqrt (by positivity) hε_pos.le]
      dsimp only [ε]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
        show (-(2 : ℝ)) * ((2 : ℕ) : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hn_pos.le, Real.rpow_natCast, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      have hn2 : (20 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; nlinarith only [hn_ge2000]
      rw [this]; exact mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
    exact h1.trans (h2.trans h3)
  have hδ_eps_int : 128 * (d : ℝ) * δ_frob ^ 2 ≤ ε := by
    have h128 : (128 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
    have hδsq : δ_frob ^ 2 ≤ (n : ℝ) ^ (-(200 : ℝ)) := by
      have h1 : δ_frob ≤ (n : ℝ) ^ (-(100 : ℝ)) :=
        hδ_le_n.trans (hrpow_mono (by linarith only [hd_ge1R]))
      calc δ_frob ^ 2 ≤ ((n : ℝ) ^ (-(100 : ℝ))) ^ 2 := pow_le_pow_left₀ hδ_pos h1 2
        _ = (n : ℝ) ^ (-(200 : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
    calc 128 * (d : ℝ) * δ_frob ^ 2
        ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 200) * (n : ℝ) ^ (-(200 : ℝ)) :=
          mul_le_mul (mul_le_mul h128 hd_le_rpow (Nat.cast_nonneg _) (by positivity))
            hδsq (sq_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (-(39997 : ℝ) / 200) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (-(3 : ℝ)) := hrpow_mono (by norm_num)
      _ ≤ ε := by
          dsimp only [ε]
          rw [Real.rpow_neg hn_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, ← one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [pow_succ]; nlinarith only [hn_ge2000, sq_nonneg (n : ℝ)]
  have hδ_WL : δ_frob ^ 2 ≤ 10 * ε * W_L ^ (-(d : ℝ)) := by
    have hsq : δ_frob ^ 2 ≤ (n : ℝ) ^ (-(200 : ℝ) * (d : ℝ)) := by
      calc δ_frob ^ 2 ≤ ((n : ℝ) ^ (-(100 : ℝ) * (d : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hδ_pos hδ_le_n 2
        _ = (n : ℝ) ^ (-(200 : ℝ) * (d : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
    have hRHS : 10 * ε * W_L ^ (-(d : ℝ)) = (1 / 2) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ) - 2) := by
      have hWL_eq : W_L ^ (-(d : ℝ)) = (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := by
        dsimp only [W_L]
        rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
      rw [hWL_eq]
      have hε_eq : 10 * ε = (1 / 2) * (n : ℝ) ^ (-(2 : ℝ)) := by
        dsimp only [ε]
        rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hn_pos.ne']; ring
      rw [hε_eq, mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    rw [hRHS]
    have hhalf : (n : ℝ) ^ (-(1 : ℝ)) ≤ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn_ge2000])
    calc δ_frob ^ 2 ≤ (n : ℝ) ^ (-(200 : ℝ) * (d : ℝ)) := hsq
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) + (-(4 : ℝ) * (d : ℝ) - 2)) :=
          hrpow_mono (by linarith only [hd_ge1R])
      _ = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ) - 2) := Real.rpow_add hn_pos _ _
      _ ≤ (1 / 2) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ) - 2) :=
          mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hn_pos.le _)
  exact ⟨hδ_eps_mid, hδ_eps_int, hδ_WL⟩

/-! ### Part 3: Truncation error threshold inequality -/

/-- Verifies the truncation-error threshold inequality `T_vert + T_edge ≤ (1 / 16) * W_L ^ (-d)`
for `C = 512`, `B_v = 4`, `W_L = n ^ 4`, `ε = 1 / (20 n ^ 2)`. -/
theorem main_sparse_trunc_bound {n d D_V : ℕ} {p : ℝ}
    (hn_ge2000 : (2000 : ℝ) ≤ (n : ℝ)) (hd1 : 1 ≤ d) (hDV1 : 1 ≤ D_V)
    (hDV_lo : 40 * (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200))
    (hDV_le_rpow : (D_V : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100))
    (hconst : (1024 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12000))
    (hp0 : 0 < p)
    (hDV4p_le : 4 * (D_V : ℝ) ^ 4 * p ≤ (n : ℝ) ^ (-(2 : ℝ) / 5))
    (hsqrt2p_le : Real.sqrt (2 * p) ≤ (n : ℝ) ^ (-(1 : ℝ) / 5))
    (h8DV_sqrt2p : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ (n : ℝ) ^ (-(1 : ℝ) / 6)) :
    let C : ℕ := 512
    let B_v : ℝ := 4
    let W_L : ℝ := (n : ℝ) ^ 4
    let ε : ℝ := 1 / (20 * (n : ℝ) ^ 2)
    ((1 / ε) * (B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) +
      B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
        (2 * B_v * (n : ℝ)) ^ (3 * d)) +
    ((2 / ε) * (((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
          (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d +
        ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
          (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d) +
      (2 * ((2 * d + 1 : ℕ) : ℝ) / ε) *
        (((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d +
         ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
           (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d)) ≤
      (1 / 16 : ℝ) * W_L ^ (-(d : ℝ)) := by
  intro C B_v W_L ε
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hd_ge1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → (n : ℝ) ^ a ≤ (n : ℝ) ^ b := fun hab ↦
    Real.rpow_le_rpow_of_exponent_le hn_gt1.le hab
  have h2pow_le : ∀ {m : ℕ}, m ≤ 1200 → (2 : ℝ) ^ m ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := fun hm ↦
    two_pow_le_rpow_of_1024 hn_pos hconst hm
  have hWL_eq : W_L ^ (-(d : ℝ)) = (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := by
    dsimp only [W_L]
    rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
  rw [hWL_eq]
  have h64_inv : (n : ℝ) ^ (-(1 : ℝ)) ≤ (1 / 64 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn_ge2000])
  have hBv_pow : B_v ^ (-(D_V : ℝ)) ≤ (n : ℝ) ^ (-(40 : ℝ) * (d : ℝ)) := by
    have he_le_4 : Real.exp 1 ≤ B_v := by dsimp only [B_v]; linarith [Real.exp_one_lt_d9]
    calc B_v ^ (-(D_V : ℝ)) = (B_v ^ (D_V : ℝ))⁻¹ := Real.rpow_neg (by norm_num) _
      _ ≤ ((Real.exp 1) ^ (D_V : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos 1) _)
            (Real.rpow_le_rpow (Real.exp_pos 1).le he_le_4 (Nat.cast_nonneg _))
      _ = Real.exp (-(D_V : ℝ)) := by rw [← Real.exp_mul, one_mul, ← Real.exp_neg]
      _ ≤ Real.exp (-(40 * (d : ℝ) * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-(40 : ℝ) * (d : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hpoly1 : 2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
    have hc : (2 : ℝ) ^ 30 * B_v ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      calc (2 : ℝ) ^ 30 * B_v = (2 : ℝ) ^ 32 := by dsimp only [B_v]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
    have hd6 : (d : ℝ) ^ 6 ≤ (n : ℝ) ^ ((6 : ℝ) / 200) := by
      calc (d : ℝ) ^ 6 ≤ ((n : ℝ) ^ ((1 : ℝ) / 200)) ^ 6 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_rpow 6
        _ = (n : ℝ) ^ ((6 : ℝ) / 200) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hn_pos.le]; norm_num
    have hpre : 2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) ≤ (n : ℝ) := by
      calc _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((6 : ℝ) / 200) *
              (n : ℝ) ^ ((1 : ℝ) / 100) :=
            mul_le_mul (mul_le_mul hc hd6 (by positivity) (by positivity)) hDV_le_rpow
              (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((10 : ℝ) / 200) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = (n : ℝ) ^ 5 := by ring
  have hpoly1' : 2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
    have hnn : (0 : ℝ) ≤ 2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4 := by positivity
    have hB4 : (1 : ℝ) ≤ B_v := by dsimp only [B_v]; norm_num
    have h1 : 2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4 ≤
        2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4 := by
      calc _ = 1 * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) := (one_mul _).symm
        _ ≤ B_v * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hB4 hnn
        _ = _ := by ring
    exact h1.trans hpoly1
  have hpoly2 : 2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
    have hd12 : (d : ℝ) ^ 12 ≤ (n : ℝ) ^ ((12 : ℝ) / 200) := by
      calc (d : ℝ) ^ 12 ≤ ((n : ℝ) ^ ((1 : ℝ) / 200)) ^ 12 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_rpow 12
        _ = (n : ℝ) ^ ((12 : ℝ) / 200) := by
            rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul hn_pos.le]; norm_num
    have hpre : (2 : ℝ) ^ 80 * (d : ℝ) ^ 12 ≤ (n : ℝ) := by
      calc _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((12 : ℝ) / 200) :=
            mul_le_mul (h2pow_le (by norm_num)) hd12 (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((14 : ℝ) / 200) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = (n : ℝ) ^ 5 := by ring
  have h1_eps : 1 / ε ≤ (n : ℝ) ^ 3 := by
    have : 1 / ε = 20 * (n : ℝ) ^ 2 := by dsimp only [ε]; field_simp [hn_pos.ne']
    rw [this, pow_succ]; nlinarith only [hn_ge2000, sq_nonneg (n : ℝ)]
  have hT1 : (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) ≤
      (1 / 64 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := by
    have hpow5 : (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d ≤
        (n : ℝ) ^ (5 * (d : ℝ)) := by
      calc _ ≤ ((n : ℝ) ^ 5) ^ d := pow_le_pow_left₀ (by positivity) hpoly1 d
        _ = (n : ℝ) ^ (5 * (d : ℝ)) := by
            rw [← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_natCast _ d,
              ← Real.rpow_mul hn_pos.le]; push_cast; rfl
    calc _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) ^ (-(40 : ℝ) * (d : ℝ)) * (n : ℝ) ^ (5 * (d : ℝ))) :=
          mul_le_mul h1_eps (mul_le_mul hBv_pow hpow5 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ (3 - 35 * (d : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; push_cast; ring
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) + -(4 : ℝ) * (d : ℝ)) := hrpow_mono (by linarith only [hd_ge1R])
      _ = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := Real.rpow_add hn_pos _ _
      _ ≤ (1 / 64 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right h64_inv (Real.rpow_nonneg hn_pos.le _)
  have hT2 : B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
        (2 * B_v * (n : ℝ)) ^ (3 * d) ≤
      (1 / 64 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := by
    have hmid_le : 64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3 ≤ (n : ℝ) ^ 7 := by
      have hε3 : 1 / ε ^ 3 = 8000 * (n : ℝ) ^ 6 := by
        dsimp only [ε]; field_simp [hn_pos.ne']; ring
      have hDV1_le : (((D_V + 1 : ℕ) : ℝ)) ≤ 2 * (D_V : ℝ) := by
        push_cast; have : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV1
        linarith only [this]
      have hDV1_4 : (((D_V + 1 : ℕ) : ℝ)) ^ 4 ≤ 16 * (n : ℝ) ^ ((4 : ℝ) / 100) := by
        calc (((D_V + 1 : ℕ) : ℝ)) ^ 4 ≤ (2 * (D_V : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hDV1_le 4
          _ = 16 * (D_V : ℝ) ^ 4 := by ring
          _ ≤ 16 * ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hDV_le_rpow 4)
                (by norm_num)
          _ = 16 * (n : ℝ) ^ ((4 : ℝ) / 100) := by
              rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]; norm_num
      have hc : (64 : ℝ) * 16 * 8000 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
        calc (64 : ℝ) * 16 * 8000 ≤ (2 : ℝ) ^ 24 := by norm_num
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
      have hpre : 64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 * 8000 ≤ (n : ℝ) := by
        calc 64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 * 8000
            ≤ 64 * (n : ℝ) ^ ((1 : ℝ) / 200) * (16 * (n : ℝ) ^ ((4 : ℝ) / 100)) * 8000 := by
              gcongr
          _ = (64 * 16 * 8000) * (n : ℝ) ^ ((1 : ℝ) / 200) * (n : ℝ) ^ ((4 : ℝ) / 100) := by
              ring
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 200) *
                (n : ℝ) ^ ((4 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
                (by positivity)
          _ = (n : ℝ) ^ ((11 : ℝ) / 200) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
          _ ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc 64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3
          = (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4) * (1 / ε ^ 3) := by ring
        _ = (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 * 8000) * (n : ℝ) ^ 6 := by
            rw [hε3]; ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hpre (by positivity)
        _ = (n : ℝ) ^ 7 := by ring
    have h8n : (2 * B_v * (n : ℝ)) ^ (3 * d) ≤ (n : ℝ) ^ (6 * (d : ℝ)) := by
      have h1 : 2 * B_v * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        dsimp only [B_v]; rw [sq]; nlinarith only [hn_ge2000]
      calc _ ≤ ((n : ℝ) ^ 2) ^ (3 * d) := pow_le_pow_left₀ (by positivity) h1 (3 * d)
        _ = (n : ℝ) ^ (6 * (d : ℝ)) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast _ (3 * d),
              ← Real.rpow_mul hn_pos.le]
            congr 1; push_cast; ring
    calc _ ≤ (n : ℝ) ^ (-(40 : ℝ) * (d : ℝ)) * (n : ℝ) ^ 7 * (n : ℝ) ^ (6 * (d : ℝ)) :=
          mul_le_mul (mul_le_mul hBv_pow hmid_le (by positivity) (by positivity)) h8n
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ (7 - 34 * (d : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 7, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; push_cast; ring
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) + -(4 : ℝ) * (d : ℝ)) := hrpow_mono (by linarith only [hd_ge1R])
      _ = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := Real.rpow_add hn_pos _ _
      _ ≤ (1 / 64 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right h64_inv (Real.rpow_nonneg hn_pos.le _)
  have hT3 : (2 / ε) * (((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
          (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d +
        ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
          (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d) ≤
      (1 / 64 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := by
    have hA : (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) ≤ (n : ℝ) ^ (-(20 : ℝ)) := by
      dsimp only [C]
      calc (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (512 / 4)
          ≤ ((n : ℝ) ^ (-(1 : ℝ) / 6)) ^ 128 :=
            pow_le_pow_left₀ (by positivity) h8DV_sqrt2p 128
        _ = (n : ℝ) ^ (-(128 : ℝ) / 6) := by
            rw [← Real.rpow_natCast _ 128, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (-(20 : ℝ)) := hrpow_mono (by norm_num)
    have hB : (4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) ≤ (n : ℝ) ^ (-(20 : ℝ)) := by
      dsimp only [C]
      calc (4 * (D_V : ℝ) ^ 4 * p) ^ (512 / 2)
          ≤ ((n : ℝ) ^ (-(2 : ℝ) / 5)) ^ 256 :=
            pow_le_pow_left₀ (by positivity) hDV4p_le 256
        _ = (n : ℝ) ^ (-(512 : ℝ) / 5) := by
            rw [← Real.rpow_natCast _ 256, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (-(20 : ℝ)) := hrpow_mono (by norm_num)
    have hcomb : ∀ {x : ℝ}, 0 ≤ x → x ≤ (n : ℝ) ^ (-(20 : ℝ)) →
        (x * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d ≤
          (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) := fun {x} hx0 hx ↦ by
      have h1 : x * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ≤
          (n : ℝ) ^ (-(15 : ℝ)) := by
        calc _ ≤ (n : ℝ) ^ (-(20 : ℝ)) * (n : ℝ) ^ 5 :=
              mul_le_mul hx hpoly1' (by positivity) (by positivity)
          _ = (n : ℝ) ^ (-(15 : ℝ)) := by
              rw [← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_add hn_pos]; norm_num
      calc _ ≤ ((n : ℝ) ^ (-(15 : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) h1 d
        _ = (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) := by
            rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hn_pos.le]
    have h2eps : 2 / ε ≤ (n : ℝ) ^ 3 := by
      have : 2 / ε = 40 * (n : ℝ) ^ 2 := by dsimp only [ε]; field_simp [hn_pos.ne']; ring
      rw [this, pow_succ]; nlinarith only [hn_ge2000, sq_nonneg (n : ℝ)]
    calc _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) + (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ))) :=
          mul_le_mul h2eps (add_le_add (hcomb (by positivity) hA) (hcomb (by positivity) hB))
            (by positivity) (by positivity)
      _ = (2 * (n : ℝ) ^ 3) * (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) := by
          have : (2 : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
            rw [pow_succ]; nlinarith only [hn_ge2000, pow_nonneg hn_pos.le 3]
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (4 - 15 * (d : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) + -(4 : ℝ) * (d : ℝ)) := hrpow_mono (by linarith only [hd_ge1R])
      _ = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := Real.rpow_add hn_pos _ _
      _ ≤ (1 / 64 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right h64_inv (Real.rpow_nonneg hn_pos.le _)
  have hT4 : (2 * ((2 * d + 1 : ℕ) : ℝ) / ε) *
        (((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d +
         ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
           (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d) ≤
      (1 / 64 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := by
    have hA : (Real.sqrt (2 * p)) ^ (C / 4) ≤ (n : ℝ) ^ (-(20 : ℝ)) := by
      dsimp only [C]
      calc (Real.sqrt (2 * p)) ^ (512 / 4)
          ≤ ((n : ℝ) ^ (-(1 : ℝ) / 5)) ^ 128 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt2p_le 128
        _ = (n : ℝ) ^ (-(128 : ℝ) / 5) := by
            rw [← Real.rpow_natCast _ 128, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (-(20 : ℝ)) := hrpow_mono (by norm_num)
    have hB : (4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) ≤ (n : ℝ) ^ (-(20 : ℝ)) := by
      dsimp only [C]
      calc (4 * (D_V : ℝ) ^ 4 * p) ^ (512 / 2)
          ≤ ((n : ℝ) ^ (-(2 : ℝ) / 5)) ^ 256 :=
            pow_le_pow_left₀ (by positivity) hDV4p_le 256
        _ = (n : ℝ) ^ (-(512 : ℝ) / 5) := by
            rw [← Real.rpow_natCast _ 256, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (-(20 : ℝ)) := hrpow_mono (by norm_num)
    have hcomb : ∀ {x : ℝ}, 0 ≤ x → x ≤ (n : ℝ) ^ (-(20 : ℝ)) →
        (x * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d ≤
          (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) := fun {x} hx0 hx ↦ by
      have h1 : x * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ (-(15 : ℝ)) := by
        calc _ ≤ (n : ℝ) ^ (-(20 : ℝ)) * (n : ℝ) ^ 5 :=
              mul_le_mul hx hpoly2 (by positivity) (by positivity)
          _ = (n : ℝ) ^ (-(15 : ℝ)) := by
              rw [← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_add hn_pos]; norm_num
      calc _ ≤ ((n : ℝ) ^ (-(15 : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) h1 d
        _ = (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) := by
            rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hn_pos.le]
    have hfac : 2 * ((2 * d + 1 : ℕ) : ℝ) / ε ≤ (n : ℝ) ^ 3 := by
      have heq : 2 * ((2 * d + 1 : ℕ) : ℝ) / ε =
          40 * ((2 * d + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
        dsimp only [ε]; field_simp [hn_pos.ne']; ring
      rw [heq]
      have h120d : 40 * ((2 * d + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h120 : (120 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
          calc (120 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := h2pow_le (by norm_num)
        have h2d1 : 40 * ((2 * d + 1 : ℕ) : ℝ) ≤ 120 * (d : ℝ) := by
          push_cast; linarith only [hd_ge1R]
        calc 40 * ((2 * d + 1 : ℕ) : ℝ) ≤ 120 * (d : ℝ) := h2d1
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 200) :=
              mul_le_mul h120 hd_le_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (n : ℝ) ^ ((3 : ℝ) / 200) := by rw [← Real.rpow_add hn_pos]; norm_num
          _ ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc 40 * ((2 * d + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h120d (sq_nonneg _)
        _ = (n : ℝ) ^ 3 := by ring
    calc _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) + (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ))) :=
          mul_le_mul hfac (add_le_add (hcomb (by positivity) hA) (hcomb (by positivity) hB))
            (by positivity) (by positivity)
      _ = (2 * (n : ℝ) ^ 3) * (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ (-(15 : ℝ) * (d : ℝ)) := by
          have : (2 : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
            rw [pow_succ]; nlinarith only [hn_ge2000, pow_nonneg hn_pos.le 3]
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (4 - 15 * (d : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) + -(4 : ℝ) * (d : ℝ)) := hrpow_mono (by linarith only [hd_ge1R])
      _ = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) := Real.rpow_add hn_pos _ _
      _ ≤ (1 / 64 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right h64_inv (Real.rpow_nonneg hn_pos.le _)
  linarith only [hT1, hT2, hT3, hT4]

end Papers.arxiv_2111_09250
