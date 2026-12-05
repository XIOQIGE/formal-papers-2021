module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Gamma Ratio Asymptotics and Discrete Sum Estimates

This module establishes the elementary Gamma-function identities, ratio asymptotics,
quantitative remainder bounds, telescoping Gamma series, and discrete power-sum, harmonic-sum,
and weighted Cesàro limit theorems used throughout the formalization of Allan Gut and Ulrich
Stadtmüller's paper *The Elephant random walk with gradually increasing memory*
(`arXiv:2110.13497v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_13497

open Filter Topology Asymptotics
open scoped Nat

/-! ## Section 1: Gamma products and canonical Gamma weights -/

/-- If `a + (k + 1) ≠ 0` for all `k : ℕ`, then `Real.Gamma (1 + a) ≠ 0`. -/
private theorem gamma_one_add_ne_zero {a : ℝ} (ha : ∀ k : ℕ, a + (k + 1 : ℕ) ≠ 0) :
    Real.Gamma (1 + a) ≠ 0 := by
  intro h
  have hC : Complex.Gamma ((1 + a : ℝ) : ℂ) = 0 := by
    rw [Complex.Gamma_ofReal, h, Complex.ofReal_zero]
  refine Complex.Gamma_ne_zero (fun k hk ↦ ?_) hC
  have hR : 1 + a = -(k : ℝ) := by exact_mod_cast hk
  have hzero : a + ((k : ℕ) + 1 : ℕ) = 0 := by
    push_cast
    linarith
  exact ha k hzero

/-- If `-1 < a`, then `a + (k + 1 : ℕ) ≠ 0` for all `k : ℕ`. -/
private theorem forall_add_nat_succ_ne_zero_of_neg_one_lt {a : ℝ} (ha : -1 < a) :
    ∀ k : ℕ, a + (k + 1 : ℕ) ≠ 0 := by
  intro k
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast
  linarith

/-- Rising-factorial product identity in terms of Gamma ratios: for `a : ℝ` avoiding negative
integers (`∀ k : ℕ, a + (k + 1 : ℕ) ≠ 0`) and `1 ≤ m`,
`∏ k ∈ Ico 1 m, (1 + a / k) = Γ(m + a) / (Γ(m) * Γ(1 + a))`. -/
theorem prod_add_div_eq_gamma_ratio {a : ℝ} (ha : ∀ k : ℕ, a + (k + 1 : ℕ) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ∏ k ∈ Finset.Ico 1 m, (1 + a / (k : ℝ)) =
      Real.Gamma ((m : ℝ) + a) / (Real.Gamma (m : ℝ) * Real.Gamma (1 + a)) := by
  have hG1 : Real.Gamma (1 + a) ≠ 0 := gamma_one_add_ne_zero ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n with
  | zero =>
    simp [Real.Gamma_one, div_self hG1]
  | succ n ih =>
    have hge : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Finset.prod_Ico_succ_top hge, ih]
    have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hnpos.ne'
    have hna : ((n + 1 : ℕ) : ℝ) + a ≠ 0 := by
      have h0 := ha n
      push_cast at h0 ⊢
      exact fun heq ↦ h0 (by linarith)
    have hGm : Real.Gamma ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hnpos).ne'
    have hG_num : Real.Gamma (((n + 1 + 1 : ℕ) : ℝ) + a) =
        (((n + 1 : ℕ) : ℝ) + a) * Real.Gamma (((n + 1 : ℕ) : ℝ) + a) := by
      have heq : ((n + 1 + 1 : ℕ) : ℝ) + a = (((n + 1 : ℕ) : ℝ) + a) + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one hna]
    have hG_den : Real.Gamma ((n + 1 + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * Real.Gamma ((n + 1 : ℕ) : ℝ) := by
      have heq : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one hne]
    rw [hG_num, hG_den]
    field_simp [hne, hGm, hG1]

/-- Specialization of `prod_add_div_eq_gamma_ratio` to `-1 < a`. -/
theorem prod_add_div_eq_gamma_ratio_of_neg_one_lt {a : ℝ} (ha : -1 < a)
    {m : ℕ} (hm : 1 ≤ m) :
    ∏ k ∈ Finset.Ico 1 m, (1 + a / (k : ℝ)) =
      Real.Gamma ((m : ℝ) + a) / (Real.Gamma (m : ℝ) * Real.Gamma (1 + a)) :=
  prod_add_div_eq_gamma_ratio (forall_add_nat_succ_ne_zero_of_neg_one_lt ha) hm

/-- Zero-based rising-factorial product identity: for `-1 < a` and `n : ℕ`,
`∏ k ∈ range n, (1 + a / (k + 1)) = Γ(n + 1 + a) / (Γ(n + 1) * Γ(1 + a))`. -/
theorem prod_range_add_div_eq_gamma_ratio {a : ℝ} (ha : -1 < a) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + a / ((k : ℝ) + 1)) =
      Real.Gamma ((n : ℝ) + 1 + a) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (1 + a)) := by
  have h := prod_add_div_eq_gamma_ratio_of_neg_one_lt ha (m := n + 1)
    (Nat.succ_le_succ (Nat.zero_le n))
  rw [Finset.prod_Ico_eq_prod_range] at h
  simpa [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, add_comm, add_left_comm,
    add_assoc] using h

/-- The canonical Gamma martingale weight `a_n = Γ(n) * Γ(1 + a) / Γ(n + a)` for parameter `a`. -/
noncomputable def gammaWeight (a : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (n : ℝ) * Real.Gamma (1 + a) / Real.Gamma ((n : ℝ) + a)

/-- Definitional formula for `gammaWeight`. -/
theorem gammaWeight_def (a : ℝ) (n : ℕ) :
    gammaWeight a n = Real.Gamma (n : ℝ) * Real.Gamma (1 + a) / Real.Gamma ((n : ℝ) + a) := by rfl

/-- At `n = 1`, `gammaWeight a 1 = 1` for `-1 < a`. -/
theorem gammaWeight_one {a : ℝ} (ha : -1 < a) : gammaWeight a 1 = 1 := by
  have hG : Real.Gamma (1 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp [gammaWeight, Real.Gamma_one, div_self hG]

/-- One-step recurrence for `gammaWeight`: for `-1 < a` and `1 ≤ n`,
`gammaWeight a (n + 1) = (n / (n + a)) * gammaWeight a n`. -/
theorem gammaWeight_succ {a : ℝ} {n : ℕ} (ha : -1 < a) (hn : 1 ≤ n) :
    gammaWeight a (n + 1) = (n : ℝ) / ((n : ℝ) + a) * gammaWeight a n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hna_pos : (0 : ℝ) < (n : ℝ) + a := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hG_num : Real.Gamma (((n + 1 : ℕ) : ℝ)) = (n : ℝ) * Real.Gamma (n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hn_pos.ne']
  have hG_den : Real.Gamma (((n + 1 : ℕ) : ℝ) + a) =
      ((n : ℝ) + a) * Real.Gamma ((n : ℝ) + a) := by
    have heq : ((n + 1 : ℕ) : ℝ) + a = ((n : ℝ) + a) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one hna_pos.ne']
  simp only [gammaWeight, hG_num, hG_den]
  have hGn : Real.Gamma ((n : ℝ) + a) ≠ 0 := (Real.Gamma_pos_of_pos hna_pos).ne'
  field_simp [hna_pos.ne', hGn]

/-- Positivity of `gammaWeight a n` for `-1 < a` and `1 ≤ n`. -/
theorem gammaWeight_pos {a : ℝ} {n : ℕ} (ha : -1 < a) (hn : 1 ≤ n) :
    0 < gammaWeight a n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h1a_pos : (0 : ℝ) < 1 + a := by linarith
  have hna_pos : (0 : ℝ) < (n : ℝ) + a := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  rw [gammaWeight]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hn_pos) (Real.Gamma_pos_of_pos h1a_pos))
    (Real.Gamma_pos_of_pos hna_pos)

/-- Reciprocal relation between `gammaWeight` and the rising-factorial product. -/
theorem gammaWeight_eq_inv_prod {a : ℝ} {n : ℕ} (ha : -1 < a) (hn : 1 ≤ n) :
    gammaWeight a n = (∏ k ∈ Finset.Ico 1 n, (1 + a / (k : ℝ)))⁻¹ := by
  rw [prod_add_div_eq_gamma_ratio_of_neg_one_lt ha hn, inv_div, gammaWeight]

/-! ## Section 2: Gamma ratio asymptotics and `O(1 / m)` quantitative bound -/

/-- Rising product `∏ j < n, (a + j) = Γ(a + n) / Γ(a)` for `0 < a`. -/
private theorem prod_range_add_eq_gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∏ j ∈ Finset.range n, (a + (j : ℝ)) = Real.Gamma (a + (n : ℝ)) / Real.Gamma a := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  induction n with
  | zero => simp [div_self hGa]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hpos : 0 < a + (n : ℝ) := by positivity
    have heq : a + ((n + 1 : ℕ) : ℝ) = (a + (n : ℝ)) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one hpos.ne']
    field_simp [hGa]

/-- Ratio `(n : ℝ) / ((n : ℝ) + a)` tends to `1` as `n → ∞`. -/
private theorem tendsto_nat_div_add (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + a)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ ↦ (1 + a / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)
  refine hden.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

/-- Gamma ratio asymptotic for `0 < a`: `Γ(n + a) / (Γ(n) * n ^ a) → 1`. -/
private theorem tendsto_gamma_add_div_gamma_mul_rpow_of_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ a))
      atTop (𝓝 1) := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hseq : Tendsto (fun n : ℕ ↦ Real.GammaSeq a n / Real.Gamma a) atTop (𝓝 1) := by
    simpa [div_self hGa] using (Real.GammaSeq_tendsto_Gamma a).div_const (Real.Gamma a)
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + a) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_nat_div_add a).inv₀ one_ne_zero
    simpa [inv_div] using h1
  have hprod : Tendsto
      (fun n : ℕ ↦ (Real.GammaSeq a n / Real.Gamma a) * (((n : ℝ) + a) / (n : ℝ)))
      atTop (𝓝 1) := by
    simpa using hseq.mul hrat
  have hinv : Tendsto
      (fun n : ℕ ↦ ((Real.GammaSeq a n / Real.Gamma a) * (((n : ℝ) + a) / (n : ℝ)))⁻¹)
      atTop (𝓝 1) := by
    simpa using hprod.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hna_pos : (0 : ℝ) < (n : ℝ) + a := by linarith
  have hGna : Real.Gamma ((n : ℝ) + a) ≠ 0 := (Real.Gamma_pos_of_pos hna_pos).ne'
  have hGn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  have hrpow : (n : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hn_pos a).ne'
  rw [Real.GammaSeq, prod_range_add_eq_gamma_div ha (n + 1), ← Real.Gamma_nat_eq_factorial n]
  have hG_n1 : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma (n : ℝ) :=
    Real.Gamma_add_one hn_pos.ne'
  have hG_na1 : Real.Gamma (a + ((n + 1 : ℕ) : ℝ)) =
      ((n : ℝ) + a) * Real.Gamma ((n : ℝ) + a) := by
    have heq : a + ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + a) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one hna_pos.ne']
  rw [hG_n1, hG_na1]
  field_simp [hGa, hn_pos.ne', hna_pos.ne', hGna, hGn, hrpow]

/-- **Gamma ratio asymptotic (Wendel/Euler limit):** for any `a : ℝ`,
`Γ(n + a) / (Γ(n) * n ^ a) → 1` as `n → ∞`. -/
theorem tendsto_gamma_add_div_gamma_mul_rpow (a : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ a))
      atTop (𝓝 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-a)
  have hpos : 0 < a + (k : ℝ) := by linarith
  clear hk
  induction k generalizing a with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hpos
    exact tendsto_gamma_add_div_gamma_mul_rpow_of_pos hpos
  | succ k ih =>
    have hpos' : 0 < (a + 1) + (k : ℝ) := by push_cast at hpos; linarith
    have h1 := ih (a + 1) hpos'
    have hstep : Tendsto
        (fun n : ℕ ↦ (Real.Gamma ((n : ℝ) + (a + 1)) /
          (Real.Gamma (n : ℝ) * (n : ℝ) ^ (a + 1))) * ((n : ℝ) / ((n : ℝ) + a)))
        atTop (𝓝 1) := by
      simpa using h1.mul (tendsto_nat_div_add a)
    refine hstep.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (-a))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (hN.trans_le hN_le)
    have hna_pos : (0 : ℝ) < (n : ℝ) + a := by
      have : -a < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) (hN.trans_le hN_le)
      linarith
    have hG_add : Real.Gamma ((n : ℝ) + (a + 1)) =
        ((n : ℝ) + a) * Real.Gamma ((n : ℝ) + a) := by
      rw [← add_assoc, Real.Gamma_add_one hna_pos.ne']
    have hrpow : (n : ℝ) ^ (a + 1) = (n : ℝ) ^ a * (n : ℝ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [hG_add, hrpow]
    have hGn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
    have hrpow0 : (n : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hn_pos a).ne'
    field_simp [hn_pos.ne', hna_pos.ne', hGn, hrpow0]

/-- Two-parameter Gamma ratio asymptotic: for any `a b : ℝ`,
`Γ(n + a) / (Γ(n + b) * n ^ (a - b)) → 1` as `n → ∞`. -/
theorem tendsto_gamma_add_div_gamma_add_mul_rpow (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) /
        (Real.Gamma ((n : ℝ) + b) * (n : ℝ) ^ (a - b)))
      atTop (𝓝 1) := by
  have hdiv := (tendsto_gamma_add_div_gamma_mul_rpow a).div
    (tendsto_gamma_add_div_gamma_mul_rpow b) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (max (-a) (-b)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (hN.trans_le hN_le)
  have hnb_pos : (0 : ℝ) < (n : ℝ) + b := by
    have : -b < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (hN.trans_le hN_le)
    linarith
  have hGn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  have hGnb : Real.Gamma ((n : ℝ) + b) ≠ 0 := (Real.Gamma_pos_of_pos hnb_pos).ne'
  have hra : (n : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hn_pos a).ne'
  have hrb : (n : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos hn_pos b).ne'
  simp only [Pi.div_apply]
  rw [Real.rpow_sub hn_pos]
  field_simp [hGn, hGnb, hra, hrb]

/-- Asymptotic behavior of `gammaWeight`: for `-1 < a`,
`gammaWeight a n * n ^ a → Γ(1 + a)` as `n → ∞`. -/
theorem tendsto_gammaWeight_mul_rpow {a : ℝ} (ha : -1 < a) :
    Tendsto (fun n : ℕ ↦ gammaWeight a n * (n : ℝ) ^ a) atTop (𝓝 (Real.Gamma (1 + a))) := by
  have hinv := (tendsto_gamma_add_div_gamma_mul_rpow a).inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hmul : Tendsto
      (fun n : ℕ ↦ Real.Gamma (1 + a) *
        (Real.Gamma ((n : ℝ) + a) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ a))⁻¹)
      atTop (𝓝 (Real.Gamma (1 + a))) := by
    simpa using hinv.const_mul (Real.Gamma (1 + a))
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hna_pos : (0 : ℝ) < (n : ℝ) + a := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hGna : Real.Gamma ((n : ℝ) + a) ≠ 0 := (Real.Gamma_pos_of_pos hna_pos).ne'
  rw [gammaWeight, inv_div]
  field_simp [hGna]

/-- Elementary log bound: `x - x ^ 2 ≤ log (1 + x)` for `0 ≤ x`. -/
private theorem sub_sq_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have hlow := Real.one_sub_inv_le_log_of_pos h1x
  have halg : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    have hdiff : (1 - (1 + x)⁻¹) - (x - x ^ 2) = x ^ 3 / (1 + x) := by
      field_simp [h1x.ne']
      ring
    have hnonneg : 0 ≤ x ^ 3 / (1 + x) := div_nonneg (pow_nonneg hx 3) h1x.le
    linarith
  exact halg.trans hlow

/-- Elementary log bound: `-y - 2 * y ^ 2 ≤ log (1 - y)` for `y ≤ 1 / 2`. -/
private theorem neg_sub_two_sq_le_log_one_sub {y : ℝ} (hy1 : y ≤ 1 / 2) :
    -y - 2 * y ^ 2 ≤ Real.log (1 - y) := by
  have h1y : 0 < 1 - y := by linarith
  have hlow := Real.one_sub_inv_le_log_of_pos h1y
  have halg : -y - 2 * y ^ 2 ≤ 1 - (1 - y)⁻¹ := by
    have hdiff : (1 - (1 - y)⁻¹) - (-y - 2 * y ^ 2) = y ^ 2 * (1 - 2 * y) / (1 - y) := by
      field_simp [h1y.ne']
      ring
    have hnonneg : 0 ≤ y ^ 2 * (1 - 2 * y) / (1 - y) :=
      div_nonneg (mul_nonneg (sq_nonneg y) (by linarith)) h1y.le
    linarith
  exact halg.trans hlow

/-- One-step logarithmic increment bound for `u m = m ^ r * Γ(m + 1 - r) / Γ(m + 1)`. -/
private theorem abs_log_ratio_step_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    |r * Real.log (1 + ((k : ℝ))⁻¹) + Real.log (1 - r / ((k : ℝ) + 1))| ≤
      4 * (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hx0 : 0 ≤ ((k : ℝ))⁻¹ := inv_nonneg.mpr hk_pos.le
  have hy1 : r / ((k : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hk1_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hup1 : Real.log (1 + ((k : ℝ))⁻¹) ≤ ((k : ℝ))⁻¹ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ((k : ℝ))⁻¹)
    linarith
  have hup2 : Real.log (1 - r / ((k : ℝ) + 1)) ≤ -(r / ((k : ℝ) + 1)) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - r / ((k : ℝ) + 1))
    linarith
  have hlo1 : ((k : ℝ))⁻¹ - (((k : ℝ))⁻¹) ^ 2 ≤ Real.log (1 + ((k : ℝ))⁻¹) :=
    sub_sq_le_log_one_add hx0
  have hlo2 : -(r / ((k : ℝ) + 1)) - 2 * (r / ((k : ℝ) + 1)) ^ 2 ≤
      Real.log (1 - r / ((k : ℝ) + 1)) :=
    neg_sub_two_sq_le_log_one_sub hy1
  have htele : ((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹ = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    field_simp [hk_pos.ne', hk1_pos.ne']
    ring
  have hsq1 : (((k : ℝ))⁻¹) ^ 2 ≤ 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hk_pos)
      (mul_pos hk_pos hk1_pos)]
    nlinarith
  have hsq2 : (r / ((k : ℝ) + 1)) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hk1_pos) (mul_pos hk_pos hk1_pos)]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [htele, abs_le]
  constructor
  · have hstep1 : r * (((k : ℝ))⁻¹ - (((k : ℝ))⁻¹) ^ 2) +
        (-(r / ((k : ℝ) + 1)) - 2 * (r / ((k : ℝ) + 1)) ^ 2) ≤
        r * Real.log (1 + ((k : ℝ))⁻¹) + Real.log (1 - r / ((k : ℝ) + 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hlo1 hr0.le) hlo2
    have hpos_diff : 0 ≤ r * (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) := by
      rw [htele]
      positivity
    have hrearr : r * (((k : ℝ))⁻¹ - (((k : ℝ))⁻¹) ^ 2) +
        (-(r / ((k : ℝ) + 1)) - 2 * (r / ((k : ℝ) + 1)) ^ 2) =
        r * (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) - r * (((k : ℝ))⁻¹) ^ 2 -
          2 * (r / ((k : ℝ) + 1)) ^ 2 := by
      ring
    have hbound1 : r * (((k : ℝ))⁻¹) ^ 2 ≤ 2 / ((k : ℝ) * ((k : ℝ) + 1)) :=
      (mul_le_of_le_one_left (sq_nonneg _) hr1.le).trans hsq1
    have h4 : 4 * (1 / ((k : ℝ) * ((k : ℝ) + 1))) =
        2 / ((k : ℝ) * ((k : ℝ) + 1)) + 2 * (1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
      ring
    linarith
  · have hstep2 : r * Real.log (1 + ((k : ℝ))⁻¹) + Real.log (1 - r / ((k : ℝ) + 1)) ≤
        r * ((k : ℝ))⁻¹ + (-(r / ((k : ℝ) + 1))) :=
      add_le_add (mul_le_mul_of_nonneg_left hup1 hr0.le) hup2
    have hdiff : r * ((k : ℝ))⁻¹ + (-(r / ((k : ℝ) + 1))) =
        r / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    have hle : r / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 4 * (1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hk_pos hk1_pos).le
    linarith

/-- Telescoping sum identity on `Finset.Ico m n`. -/
private theorem sum_Ico_sub_succ (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f (k + 1) - f k) = f n - f m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m d), ih]
    ring

/-- **Quantitative `O(1 / m)` Gamma ratio bound** (used in Proposition 4.2(a)):
for `0 < r < 1`, `m ^ r * Γ(m + 1 - r) / Γ(m + 1) - 1 = O(1 / m)` as `m → ∞`. -/
theorem isBigO_rpow_mul_gamma_sub_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (fun m : ℕ ↦ (m : ℝ) ^ r * Real.Gamma ((m : ℝ) + 1 - r) / Real.Gamma ((m : ℝ) + 1) - 1)
      =O[atTop] (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
  let u : ℕ → ℝ := fun m ↦ (m : ℝ) ^ r * Real.Gamma ((m : ℝ) + 1 - r) / Real.Gamma ((m : ℝ) + 1)
  have hu_pos : ∀ {m : ℕ}, 1 ≤ m → 0 < u m := fun {m} hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have h1 : 0 < (m : ℝ) + 1 - r := by linarith
    have h2 : 0 < (m : ℝ) + 1 := by linarith
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hm_pos r) (Real.Gamma_pos_of_pos h1))
      (Real.Gamma_pos_of_pos h2)
  have hu_tendsto : Tendsto u atTop (𝓝 1) := by
    have h := tendsto_gamma_add_div_gamma_add_mul_rpow (1 - r) 1
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hsub : (1 - r) - 1 = -r := by ring
    have hadd : (m : ℝ) + (1 - r) = (m : ℝ) + 1 - r := by ring
    rw [hsub, hadd, Real.rpow_neg hm_pos.le]
    dsimp only [u]
    field_simp [(Real.rpow_pos_of_pos hm_pos r).ne']
  have hlog_step : ∀ {k : ℕ}, 1 ≤ k →
      Real.log (u (k + 1)) - Real.log (u k) =
        r * Real.log (1 + ((k : ℝ))⁻¹) + Real.log (1 - r / ((k : ℝ) + 1)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hkr_pos : (0 : ℝ) < (k : ℝ) + 1 - r := by linarith
    have hu_k : 0 < u k := hu_pos hk
    have hu_k1 : 0 < u (k + 1) := hu_pos (Nat.le_succ_of_le hk)
    rw [← Real.log_div hu_k1.ne' hu_k.ne']
    have hratio : u (k + 1) / u k =
        (1 + ((k : ℝ))⁻¹) ^ r * (1 - r / ((k : ℝ) + 1)) := by
      dsimp only [u]
      have hG1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 - r) =
          ((k : ℝ) + 1 - r) * Real.Gamma ((k : ℝ) + 1 - r) := by
        have heq : ((k + 1 : ℕ) : ℝ) + 1 - r = ((k : ℝ) + 1 - r) + 1 := by push_cast; ring
        rw [heq, Real.Gamma_add_one hkr_pos.ne']
      have hG2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1) =
          ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by
        have heq : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
        rw [heq, Real.Gamma_add_one hk1_pos.ne']
      have hrpow_div : (((k + 1 : ℕ) : ℝ) ^ r) / ((k : ℝ) ^ r) = (1 + ((k : ℝ))⁻¹) ^ r := by
        rw [← Real.div_rpow (by positivity) hk_pos.le]
        congr 1
        push_cast
        field_simp [hk_pos.ne']
      have hGk1 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hk1_pos).ne'
      have hGkr : Real.Gamma ((k : ℝ) + 1 - r) ≠ 0 := (Real.Gamma_pos_of_pos hkr_pos).ne'
      have hkrpow : (k : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hk_pos r).ne'
      rw [hG1, hG2, ← hrpow_div]
      field_simp [hk1_pos.ne', hGk1, hGkr, hkrpow]
    rw [hratio, Real.log_mul (Real.rpow_pos_of_pos (by positivity) r).ne' (by
      have : r / ((k : ℝ) + 1) < 1 := (div_lt_one hk1_pos).mpr (by linarith)
      linarith), Real.log_rpow (by positivity)]
  have hlog_bound : ∀ {m : ℕ}, 1 ≤ m → |Real.log (u m)| ≤ 4 * ((m : ℝ))⁻¹ := by
    intro m hm
    have hlim : Tendsto (fun N : ℕ ↦ |Real.log (u N) - Real.log (u m)|) atTop
        (𝓝 |Real.log (u m)|) := by
      have h1 : Tendsto (fun N : ℕ ↦ Real.log (u N)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hu_tendsto
      simpa [zero_sub, abs_neg] using (h1.sub_const (Real.log (u m))).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    have htele_u : Real.log (u N) - Real.log (u m) =
        ∑ k ∈ Finset.Ico m N, (Real.log (u (k + 1)) - Real.log (u k)) :=
      (sum_Ico_sub_succ (fun k ↦ Real.log (u k)) hN).symm
    have htele_inv : ∑ k ∈ Finset.Ico m N, (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) =
        ((m : ℝ))⁻¹ - ((N : ℝ))⁻¹ := by
      have h := sum_Ico_sub_succ (fun k : ℕ ↦ -((k : ℝ))⁻¹) hN
      simp only [sub_neg_eq_add, neg_add_eq_sub, Nat.cast_add, Nat.cast_one] at h
      exact h
    calc |Real.log (u N) - Real.log (u m)|
        = |∑ k ∈ Finset.Ico m N, (Real.log (u (k + 1)) - Real.log (u k))| := by rw [htele_u]
      _ ≤ ∑ k ∈ Finset.Ico m N, |Real.log (u (k + 1)) - Real.log (u k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico m N, 4 * (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := hm.trans (Finset.mem_Ico.mp hk).1
          rw [hlog_step hk1]
          exact abs_log_ratio_step_le hr0 hr1 hk1
      _ = 4 * (((m : ℝ))⁻¹ - ((N : ℝ))⁻¹) := by rw [← Finset.mul_sum, htele_inv]
      _ ≤ 4 * ((m : ℝ))⁻¹ := by
          have hN0 : (0 : ℝ) ≤ ((N : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
          linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 4) hm
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_le : |Real.log (u m)| ≤ 4 * ((m : ℝ))⁻¹ := hlog_bound hm1
  have hlog_le1 : |Real.log (u m)| ≤ 1 := by
    have : 4 * ((m : ℝ))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hm_pos]
      linarith
    exact hlog_le.trans this
  have hexp : u m = Real.exp (Real.log (u m)) := (Real.exp_log (hu_pos hm1)).symm
  have habs := Real.abs_exp_sub_one_le hlog_le1
  rw [← hexp] at habs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
  dsimp only [u] at habs hlog_le ⊢
  linarith

/-! ## Section 3: Exact telescoping Gamma series and tail asymptotics -/

/-- Exact telescoping identity for Gamma ratios: for `-1 < a`, `a < b`, and `1 ≤ m`,
`∑ k ∈ Ico 1 m, Γ(k + a) / Γ(k + 1 + b) = (1 / (b - a)) * (Γ(1 + a)/Γ(1 + b) - Γ(m + a)/Γ(m + b))`.
-/
theorem sum_Ico_gamma_div_gamma_eq {a b : ℝ} (ha : -1 < a) (hab : a < b)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico 1 m, Real.Gamma ((k : ℝ) + a) / Real.Gamma ((k : ℝ) + 1 + b) =
      (1 / (b - a)) * (Real.Gamma (1 + a) / Real.Gamma (1 + b) -
        Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let f : ℕ → ℝ := fun k ↦ Real.Gamma ((k : ℝ) + a) / Real.Gamma ((k : ℝ) + b)
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      Real.Gamma ((k : ℝ) + a) / Real.Gamma ((k : ℝ) + 1 + b) =
        (1 / (b - a)) * (f k - f (k + 1)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Ico.mp hk).1
    have hka_pos : (0 : ℝ) < (k : ℝ) + a := by linarith
    have hkb_pos : (0 : ℝ) < (k : ℝ) + b := by linarith
    have hGa : Real.Gamma (((k + 1 : ℕ) : ℝ) + a) =
        ((k : ℝ) + a) * Real.Gamma ((k : ℝ) + a) := by
      have heq : ((k + 1 : ℕ) : ℝ) + a = ((k : ℝ) + a) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one hka_pos.ne']
    have hGb : Real.Gamma (((k + 1 : ℕ) : ℝ) + b) =
        ((k : ℝ) + b) * Real.Gamma ((k : ℝ) + b) := by
      have heq : ((k + 1 : ℕ) : ℝ) + b = ((k : ℝ) + b) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one hkb_pos.ne']
    have hGb_eq : Real.Gamma ((k : ℝ) + 1 + b) = ((k : ℝ) + b) * Real.Gamma ((k : ℝ) + b) := by
      have heq : (k : ℝ) + 1 + b = ((k : ℝ) + b) + 1 := by ring
      rw [heq, Real.Gamma_add_one hkb_pos.ne']
    have hGkb : Real.Gamma ((k : ℝ) + b) ≠ 0 := (Real.Gamma_pos_of_pos hkb_pos).ne'
    dsimp only [f]
    rw [hGa, hGb, hGb_eq]
    field_simp [hba, hkb_pos.ne', hGkb]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have htele := sum_Ico_sub_succ (fun k ↦ -f k) hm
  simp only [sub_neg_eq_add, neg_add_eq_sub] at htele
  rw [htele]
  simp [f]

/-- Limit of the telescoping Gamma series: for `-1 < a` and `a < b`,
`∑ k ∈ Ico 1 m, Γ(k + a) / Γ(k + 1 + b) → Γ(1 + a) / ((b - a) * Γ(1 + b))` as `m → ∞`. -/
theorem tendsto_sum_Ico_gamma_div_gamma {a b : ℝ} (ha : -1 < a) (hab : a < b) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 m,
        Real.Gamma ((k : ℝ) + a) / Real.Gamma ((k : ℝ) + 1 + b))
      atTop (𝓝 (Real.Gamma (1 + a) / ((b - a) * Real.Gamma (1 + b)))) := by
  have htail : Tendsto (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (a - b)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
        |>.congr fun m ↦ by dsimp only [Function.comp_apply]; congr 1; ring
    have hprod : Tendsto
        (fun m : ℕ ↦ (Real.Gamma ((m : ℝ) + a) /
          (Real.Gamma ((m : ℝ) + b) * (m : ℝ) ^ (a - b))) * (m : ℝ) ^ (a - b))
        atTop (𝓝 0) := by
      simpa using (tendsto_gamma_add_div_gamma_add_mul_rpow a b).mul hpow
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hpow_ne : (m : ℝ) ^ (a - b) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    field_simp [hpow_ne]
  have hlim : Tendsto
      (fun m : ℕ ↦ (1 / (b - a)) * (Real.Gamma (1 + a) / Real.Gamma (1 + b) -
        Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b)))
      atTop (𝓝 (Real.Gamma (1 + a) / ((b - a) * Real.Gamma (1 + b)))) := by
    have h := (tendsto_const_nhds (x := Real.Gamma (1 + a) / Real.Gamma (1 + b)).sub
      htail).const_mul (1 / (b - a))
    rw [sub_zero, one_div_mul_eq_div, div_div, mul_comm (Real.Gamma (1 + b)) (b - a)] at h
    exact h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (sum_Ico_gamma_div_gamma_eq ha hab hm).symm

/-- Exact asymptotic order of Gamma ratios: for any `a b : ℝ`,
`Γ(m + a) / Γ(m + b) =Θ[atTop] m ^ (a - b)`. -/
theorem isTheta_gamma_div_gamma_rpow (a b : ℝ) :
    (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b)) =Θ[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (a - b)) := by
  have heq : (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b)) ~[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (a - b)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · refine (tendsto_gamma_add_div_gamma_add_mul_rpow a b).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m _
      simp only [Pi.div_apply]
      rw [div_div]
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      exact (Real.rpow_pos_of_pos hm_pos _).ne'
  exact heq.isTheta

/-! ## Section 4: Discrete power-sum, harmonic-sum, and weighted Cesàro asymptotics -/

/-- Discrete power-sum asymptotic: for `-1 < s`,
`(∑ k ∈ Ico 1 m, k ^ s) / (m ^ (s + 1) / (s + 1)) → 1` as `m → ∞`. -/
theorem tendsto_sum_Ico_rpow_div {s : ℝ} (hs : -1 < s) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Ico 1 m, (k : ℝ) ^ s) /
        ((m : ℝ) ^ (s + 1) / (s + 1)))
      atTop (𝓝 1) := by
  have hs1 : 0 < s + 1 := by linarith
  let a : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Ico 1 m, (k : ℝ) ^ s
  let b : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (s + 1) / (s + 1)
  have hb_mono : StrictMono b := fun m n hmn ↦ by
    dsimp only [b]
    exact div_lt_div_of_pos_right
      (Real.rpow_lt_rpow (Nat.cast_nonneg m) (Nat.cast_lt.mpr hmn) hs1) hs1
  have hb_top : Tendsto b atTop atTop :=
    ((tendsto_rpow_atTop hs1).comp tendsto_natCast_atTop_atTop).atTop_div_const hs1
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (s + 1)) (s + 1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have h2 := h1.rpow_const (p := s + 1) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
    simpa using h2
  have hslope : Tendsto (fun x : ℝ ↦ ((1 + x) ^ (s + 1) - 1) / x) (𝓝[≠] 0) (𝓝 (s + 1)) := by
    have h := hderiv.tendsto_slope_zero
    simpa [slope_def_field, Real.one_rpow, div_eq_inv_mul] using h
  have hinv_nhds : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_ge_atTop 1).mono fun m hm ↦
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm))⟩
  have hratio_inv : Tendsto
      (fun m : ℕ ↦ (b (m + 1) - b m) / (a (m + 1) - a m)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (((1 + ((m : ℝ))⁻¹) ^ (s + 1) - 1) / ((m : ℝ))⁻¹) / (s + 1))
        atTop (𝓝 1) := by
      simpa [div_self hs1.ne'] using (hslope.comp hinv_nhds).div_const (s + 1)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have ha_diff : a (m + 1) - a m = (m : ℝ) ^ s := by
      dsimp only [a]
      rw [Finset.sum_Ico_succ_top hm, add_sub_cancel_left]
    have hrpow_s1 : (m : ℝ) ^ (s + 1) = (m : ℝ) ^ s * (m : ℝ) := by
      rw [Real.rpow_add hm_pos, Real.rpow_one]
    have hrpow_m1 : ((m + 1 : ℕ) : ℝ) ^ (s + 1) =
        (m : ℝ) ^ (s + 1) * (1 + ((m : ℝ))⁻¹) ^ (s + 1) := by
      rw [← Real.mul_rpow hm_pos.le (by positivity)]
      congr 1
      push_cast
      field_simp [hm_pos.ne']
    dsimp only [b]
    rw [ha_diff, hrpow_m1, hrpow_s1]
    have hms : (m : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hm_pos s).ne'
    field_simp [hs1.ne', hm_pos.ne', hms]
  have hab : Tendsto (fun m : ℕ ↦ (b (m + 1) - b m)⁻¹ • (a (m + 1) - a m)) atTop (𝓝 1) := by
    have h := hratio_inv.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr fun m ↦ ?_
    rw [inv_div, smul_eq_mul, div_eq_inv_mul]
  have hsc := Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hab
  exact hsc.congr fun m ↦ by
    dsimp only [a, b]
    rw [smul_eq_mul, inv_mul_eq_div]

/-- Harmonic sum asymptotic: `(∑ k ∈ Ico 1 m, k⁻¹) / log m → 1` as `m → ∞`. -/
theorem tendsto_sum_Ico_inv_div_log :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Ico 1 m, ((k : ℝ))⁻¹) / Real.log (m : ℝ))
      atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper_lim : Tendsto (fun m : ℕ ↦ 1 + (Real.log (m : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hlog_top.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    rw [le_div_iff₀ hlog_pos, one_mul]
    have hharm : (harmonic (m - 1) : ℝ) = ∑ k ∈ Finset.Ico 1 m, ((k : ℝ))⁻¹ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      have hset : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hset]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    have hlow := log_add_one_le_harmonic (m - 1)
    rw [show m - 1 + 1 = m by omega, hharm] at hlow
    exact hlow
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hharm : (harmonic (m - 1) : ℝ) = ∑ k ∈ Finset.Ico 1 m, ((k : ℝ))⁻¹ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      have hset : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hset]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    have hup := harmonic_le_one_add_log (m - 1)
    rw [hharm] at hup
    have hlog_mono : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m - 1))
        (by exact_mod_cast (by omega : m - 1 ≤ m))
    rw [div_le_iff₀ hlog_pos, add_mul, one_mul, inv_mul_cancel₀ hlog_pos.ne']
    linarith

/-- Weighted Cesàro limit theorem over `Finset.Ico 1 m`: if `w ≥ 0` has divergent partial sums
and `c k → L`, then `(∑ k ∈ Ico 1 m, w k * c k) / (∑ k ∈ Ico 1 m, w k) → L`. -/
theorem tendsto_weighted_cesaro {w c : ℕ → ℝ} {L : ℝ}
    (hw : ∀ k : ℕ, 0 ≤ w k)
    (hsum : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 m, w k) atTop atTop)
    (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Ico 1 m, w k * c k) /
        (∑ k ∈ Finset.Ico 1 m, w k))
      atTop (𝓝 L) := by
  let w' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else w k
  have hw' : ∀ k : ℕ, 0 ≤ w' k := fun k ↦ by
    dsimp only [w']
    split_ifs
    · exact le_rfl
    · exact hw k
  have hsum_eq : ∀ {m : ℕ}, 1 ≤ m →
      ∑ k ∈ Finset.range m, w' k = ∑ k ∈ Finset.Ico 1 m, w k := by
    intro m hm
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hm]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, w', ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hk).1).ne'
    simp [hk0]
  have hsum_mul_eq : ∀ {m : ℕ}, 1 ≤ m →
      ∑ k ∈ Finset.range m, w' k * c k = ∑ k ∈ Finset.Ico 1 m, w k * c k := by
    intro m hm
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hm]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, w', ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hk).1).ne'
    simp [hk0]
  have hsum' : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, w' k) atTop atTop :=
    hsum.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ (hsum_eq hm).symm)
  have hriesz := hc.rieszMean hw' hsum'
  refine hriesz.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Filter.rieszMean_def, smul_eq_mul, inv_mul_eq_div]
  simp_rw [smul_eq_mul]
  rw [hsum_eq hm, hsum_mul_eq hm]

/-- Weighted ratio-of-sums asymptotic: if `v k > 0` for `k ≥ 1`, `∑ k ∈ Ico 1 m, v k → ∞`, and
`u k / v k → L`, then `(∑ k ∈ Ico 1 m, u k) / (∑ k ∈ Ico 1 m, v k) → L`. -/
theorem tendsto_weighted_sum_div {u v : ℕ → ℝ} {L : ℝ}
    (hv : ∀ k : ℕ, 1 ≤ k → 0 < v k)
    (hsum : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 m, v k) atTop atTop)
    (huv : Tendsto (fun k : ℕ ↦ u k / v k) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Ico 1 m, u k) /
        (∑ k ∈ Finset.Ico 1 m, v k))
      atTop (𝓝 L) := by
  let w : ℕ → ℝ := fun k ↦ if 1 ≤ k then v k else 0
  have hw : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by
    dsimp only [w]
    split_ifs with h
    · exact (hv k h).le
    · exact le_rfl
  have hsum_w : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 m, w k) atTop atTop := by
    refine hsum.congr fun m ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    simp [w, (Finset.mem_Ico.mp hk).1]
  have hces := tendsto_weighted_cesaro hw hsum_w huv
  refine hces.congr fun m ↦ ?_
  have hnum : ∑ k ∈ Finset.Ico 1 m, w k * (u k / v k) = ∑ k ∈ Finset.Ico 1 m, u k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    simp only [w, hk1, ↓reduceIte]
    exact mul_div_cancel₀ (u k) (hv k hk1).ne'
  have hden : ∑ k ∈ Finset.Ico 1 m, w k = ∑ k ∈ Finset.Ico 1 m, v k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [w, (Finset.mem_Ico.mp hk).1]
  rw [hnum, hden]

end Papers.arxiv_2110_13497
