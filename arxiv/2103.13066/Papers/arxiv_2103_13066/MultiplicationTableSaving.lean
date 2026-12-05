module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren,
   "Additive and multiplicative Sidon sets", arXiv:2103.13066 (v1),
   https://arxiv.org/abs/2103.13066. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev

/-!
# Erdős Multiplication-Table Logarithmic Saving on `[1, X]`

Establishes an unconditional polynomial-in-`log X` saving on the cardinality of the integer
multiplication table `Finset.Icc 1 X * Finset.Icc 1 X` strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), providing the number-theoretic input for the
logarithmic improvement to `#(A * A)` and the rebalanced Balog–Wooley construction in Section 3.2
(lines 562–566) and Section 3.3 (line 572) of Oliver Roche-Newton and Audie Warren, *"Additive
and multiplicative Sidon sets"* (`arXiv:2103.13066v1`).

## Main declarations

* `exists_card_mul_self_Icc_le_div_log_rpow`: there exists an absolute constant `C > 0` such that
  `#(Finset.Icc 1 X * Finset.Icc 1 X) ≤ C * X^2 / (log X)^(1/100)` for every integer `X ≥ 2`.

## Source correspondence

* Section 3.2, post-proof remark after Theorem 3.6 (line 562, logarithmic saving in the odd
  product set underlying `|A * A| ≤ N^5`): `exists_card_mul_self_Icc_le_div_log_rpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_13066

open Finset Filter
open scoped Pointwise Nat.Prime

private lemma log_le_inv_mul_rpow_aux {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have h1 : ε * Real.log x ≤ x ^ ε := by
    rw [← Real.log_rpow hx ε]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)]
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h2

private lemma log_two_gt_twenty_div_twenty_nine : (20 : ℝ) / 29 < Real.log 2 := by
  have hexp1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hexp20 : Real.exp 20 < (2 : ℝ) ^ 29 := by
    have hpow : (Real.exp 1) ^ 20 < (272 / 100 : ℝ) ^ 20 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    have h20 : Real.exp 20 = (Real.exp 1) ^ 20 := by
      rw [show (20 : ℝ) = (20 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    linarith [show (272 / 100 : ℝ) ^ 20 < (2 : ℝ) ^ 29 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 20) hexp20
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_four_thirds_lt_three_tenths : Real.log (4 / 3) < (3 : ℝ) / 10 := by
  have hexp1 : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlt : (4 / 3 : ℝ) ^ 10 < Real.exp 3 := by
    have hpow : ((2718 : ℝ) / 1000) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    linarith [show (4 / 3 : ℝ) ^ 10 < ((2718 : ℝ) / 1000) ^ 3 by norm_num]
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma exists_primeCounting_floor_le_mul_div_log :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, 2 ≤ x → (π ⌊x⌋₊ : ℝ) ≤ C₀ * x / Real.log x := by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  set M : ℝ := max B 2
  have hM2 : 2 ≤ M := le_max_right B 2
  set C₀ : ℝ := max (Real.log 4 + 1) (Real.log M)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (Real.log_pos (by linarith)) (le_max_right _ _)
  refine ⟨C₀, hC₀_pos, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxB : B ≤ x
  · exact (hB x hxB).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hlogx_pos.le)
  · push Not at hxB
    have hxM : x ≤ M := hxB.le.trans (le_max_left B 2)
    have hlog_le : Real.log x ≤ C₀ :=
      (Real.log_le_log (by linarith) hxM).trans (le_max_right _ _)
    have hpi_nat : π ⌊x⌋₊ ≤ ⌊x⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
      exact (card_filter_le _ _).trans (by simp)
    have hpi_real : (π ⌊x⌋₊ : ℝ) ≤ x :=
      (Nat.cast_le.mpr hpi_nat).trans (Nat.floor_le (by linarith))
    calc
      (π ⌊x⌋₊ : ℝ) ≤ x := hpi_real
      _ = Real.log x * x / Real.log x := by rw [mul_div_cancel_left₀ x hlogx_pos.ne']
      _ ≤ C₀ * x / Real.log x := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlog_le (by linarith)) hlogx_pos.le

private lemma sum_Icc_inv_sq_le_sub {D : ℕ} (hD : 2 ≤ D) :
    ∀ k : ℕ, ∑ d ∈ Finset.Icc D (D + k), ((d : ℝ) ^ 2)⁻¹ ≤
      1 / ((D - 1 : ℕ) : ℝ) - 1 / ((D + k : ℕ) : ℝ)
  | 0 => by
      rw [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hDm1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D - 1 by omega)
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [div_sub_div _ _ hDm1_pos.ne' hD_pos.ne', hcast]
      rw [show (1 : ℝ) * (D : ℝ) - ((D : ℝ) - 1) * 1 = 1 by ring, ← one_div]
      exact one_div_le_one_div_of_le (mul_pos (by linarith) hD_pos) (by nlinarith)
  | k + 1 => by
      have hIcc : Finset.Icc D (D + (k + 1)) =
          insert (D + k + 1) (Finset.Icc D (D + k)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnotmem : D + k + 1 ∉ Finset.Icc D (D + k) := by simp only [mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotmem]
      have ih := sum_Icc_inv_sq_le_sub hD k
      set m : ℕ := D + k
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', Nat.cast_add, Nat.cast_one]
        rw [show (1 : ℝ) * ((m : ℝ) + 1) - (m : ℝ) * 1 = 1 by ring, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      rw [show D + (k + 1) = m + 1 by omega]
      linarith

private lemma sum_Icc_inv_sq_le {D X : ℕ} (hD : 2 ≤ D) :
    ∑ d ∈ Finset.Icc D X, ((d : ℝ) ^ 2)⁻¹ ≤ 1 / ((D - 1 : ℕ) : ℝ) := by
  by_cases hDX : D ≤ X
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hDX
    have h := sum_Icc_inv_sq_le_sub hD k
    have hpos : 0 ≤ 1 / ((D + k : ℕ) : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc D X = ∅ := by
      ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

private lemma sum_Icc_one_inv_sq_le_two (A₀ : ℕ) :
    ∑ a ∈ Finset.Icc 1 A₀, ((a : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos A₀ with rfl | hpos
  · simp
  · have hsplit : Finset.Icc 1 A₀ = insert 1 (Finset.Icc 2 A₀) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 A₀ := by simp only [mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have htail := sum_Icc_inv_sq_le (D := 2) (X := A₀) (by omega)
    norm_num at htail ⊢
    linarith

private lemma two_pow_card_primeFactors_le_self {d : ℕ} (hd : 1 ≤ d) :
    2 ^ d.primeFactors.card ≤ d := by
  calc
    2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

private lemma filter_dvd_Icc_eq_image_mul_aux {a : ℕ} (ha : 0 < a) (M : ℕ) :
    (Finset.Icc 1 M).filter (a ∣ ·) = (Finset.Icc 1 (M / a)).image (a * ·) := by
  ext k
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hk1, hkM⟩, ⟨j, rfl⟩⟩
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hp
      · simp at hk1
      · exact hp
    exact ⟨j, ⟨hj1, (Nat.le_div_iff_mul_le ha).mpr (mul_comm a j ▸ hkM)⟩, rfl⟩
  · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos ha hj1, mul_comm a j ▸ (Nat.le_div_iff_mul_le ha).mp hjM⟩,
      dvd_mul_right a j⟩

private lemma sum_Icc_inv_le_log_add_one_aux {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ ≤ Real.log M + 1 := by
  induction M, hM using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one, Real.log_one, zero_add]
  | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotmem]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ))⁻¹ := by
          rw [Nat.cast_add, Nat.cast_one]
          have hne : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        linarith
      linarith

private lemma sum_two_pow_card_primeFactors_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ w ∈ Finset.Icc 1 M, (2 : ℝ) ^ w.primeFactors.card ≤ (M : ℝ) * (Real.log M + 1) := by
  have hpow_le_div : ∀ w ∈ Finset.Icc 1 M,
      2 ^ w.primeFactors.card ≤ #((Finset.Icc 1 M).filter (· ∣ w)) := fun w hw ↦ by
    rcases mem_Icc.mp hw with ⟨hw1, hwM⟩
    rw [← Finset.card_powerset]
    have hinj : Set.InjOn (fun s : Finset ℕ ↦ ∏ p ∈ s, p) (w.primeFactors.powerset : Set _) := by
      intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      rw [mem_coe, mem_powerset] at hs₁ hs₂
      have hp₁ : (∏ p ∈ s₁, p).primeFactors = s₁ :=
        Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₁ hp)
      have hp₂ : (∏ p ∈ s₂, p).primeFactors = s₂ :=
        Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₂ hp)
      rw [← hp₁, heq, hp₂]
    have hsub : w.primeFactors.powerset.image (fun s : Finset ℕ ↦ ∏ p ∈ s, p) ⊆
        (Finset.Icc 1 M).filter (· ∣ w) := by
      intro a ha
      rcases mem_image.mp ha with ⟨s, hs, rfl⟩
      rw [mem_powerset] at hs
      have hdvd : (∏ p ∈ s, p) ∣ w :=
        (Finset.prod_dvd_prod_of_subset s w.primeFactors id hs).trans (Nat.prod_primeFactors_dvd w)
      have ha1 : 1 ≤ ∏ p ∈ s, p :=
        Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (hs hp)).pos
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, (Nat.le_of_dvd hw1 hdvd).trans hwM⟩, hdvd⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact card_le_card hsub
  have hnat : ∑ w ∈ Finset.Icc 1 M, 2 ^ w.primeFactors.card ≤
      ∑ a ∈ Finset.Icc 1 M, (M / a) := by
    calc
      ∑ w ∈ Finset.Icc 1 M, 2 ^ w.primeFactors.card
        ≤ ∑ w ∈ Finset.Icc 1 M, #((Finset.Icc 1 M).filter (· ∣ w)) :=
          Finset.sum_le_sum hpow_le_div
      _ = ∑ w ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, (if a ∣ w then 1 else 0) :=
          Finset.sum_congr rfl fun w _ ↦ by rw [Finset.card_filter]
      _ = ∑ a ∈ Finset.Icc 1 M, ∑ w ∈ Finset.Icc 1 M, (if a ∣ w then 1 else 0) := Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 M, (M / a) := Finset.sum_congr rfl fun a ha ↦ by
          have ha_pos : 0 < a := (mem_Icc.mp ha).1
          rw [← Finset.card_filter, filter_dvd_Icc_eq_image_mul_aux ha_pos M,
            Finset.card_image_of_injective _ (mul_right_injective₀ ha_pos.ne'),
            Nat.card_Icc, Nat.add_sub_cancel]
  have hreal : (∑ w ∈ Finset.Icc 1 M, (2 : ℝ) ^ w.primeFactors.card) ≤
      ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    ∑ w ∈ Finset.Icc 1 M, (2 : ℝ) ^ w.primeFactors.card
      ≤ ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := hreal
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) * (a : ℝ)⁻¹ :=
        Finset.sum_le_sum fun a _ ↦ by
          rw [← div_eq_mul_inv]
          exact Nat.cast_div_le
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (Real.log M + 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_add_one_aux hM) (Nat.cast_nonneg M)

private lemma sum_primesLE_log_div_le_aux {M : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (M : ℝ) + 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h_double : ∑ p ∈ Nat.primesLE M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (M : ℝ) * Real.log (M : ℝ) := by
    have h_card : ∀ p ∈ Nat.primesLE M,
        (∑ k ∈ Finset.Icc 1 M, if p ∣ k then Real.log (p : ℝ) else 0) =
          ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      rw [filter_dvd_Icc_eq_image_mul_aux hp_pos M,
        Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne'),
        Nat.card_Icc, Nat.add_sub_cancel]
    rw [← Finset.sum_congr rfl h_card, Finset.sum_comm]
    calc
      ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ Nat.primesLE M, (if p ∣ k then Real.log (p : ℝ) else 0)
        ≤ ∑ _k ∈ Finset.Icc 1 M, Real.log (M : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
          rw [← Finset.sum_filter]
          have hpf : (Nat.primesLE M).filter (· ∣ k) = k.primeFactors := by
            ext p
            rw [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors_of_ne_zero (by omega)]
            exact ⟨fun ⟨⟨_, hp⟩, hd⟩ ↦ ⟨hp, hd⟩,
              fun ⟨hp, hd⟩ ↦ ⟨⟨(Nat.le_of_dvd hk1 hd).trans hkM, hp⟩, hd⟩⟩
          rw [hpf, ← Real.log_prod (fun p hp ↦
            Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
          have hprod_pos : (0 : ℝ) < ∏ p ∈ k.primeFactors, (p : ℝ) :=
            Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
          have hprod_le : ∏ p ∈ k.primeFactors, (p : ℝ) ≤ (M : ℝ) := by
            rw [← Nat.cast_prod]
            exact_mod_cast (Nat.le_of_dvd hk1 (Nat.prod_primeFactors_dvd k)).trans hkM
          exact Real.log_le_log hprod_pos hprod_le
      _ = (M : ℝ) * Real.log (M : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have h_lower : (M : ℝ) * (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) -
        Chebyshev.theta (M : ℝ) ≤
      ∑ p ∈ Nat.primesLE M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log M, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hdiv_ge : (M : ℝ) / (p : ℝ) - 1 ≤ ((M / p : ℕ) : ℝ) := by
      have hmod : (M : ℝ) = (p : ℝ) * ((M / p : ℕ) : ℝ) + ((M % p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod M p).symm
      have hlt : ((M % p : ℕ) : ℝ) < (p : ℝ) := by
        exact_mod_cast Nat.mod_lt M hp_prime.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    calc
      (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((M : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv_ge (Real.log_natCast_nonneg p)
  have htheta_le : Chebyshev.theta (M : ℝ) ≤ 2 * (M : ℝ) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (Chebyshev.theta_le_log4_mul_x hM_pos.le).trans
      (mul_le_mul_of_nonneg_right hlog4 hM_pos.le)
  have hmul_le : (M : ℝ) * (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) ≤
      (M : ℝ) * (Real.log (M : ℝ) + 2) := by
    linarith
  exact le_of_mul_le_mul_left hmul_le hM_pos

private lemma sum_primesLE_inv_le_aux {M : ℕ} (hM : 2 ≤ M) :
    ∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹ ≤ Real.log (Real.log (M : ℝ)) + 6 := by
  let a : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 2 n, a k
  have hS_eq : ∀ n : ℕ, S n = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
    intro n
    dsimp only [S, a]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hpn⟩, hp⟩ ↦ ⟨hpn, hp⟩, fun ⟨hpn, hp⟩ ↦ ⟨⟨hp.two_le, hpn⟩, hp⟩⟩
  have h_sum_eq : ∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹ =
      ∑ k ∈ Finset.Icc 2 M, a k / Real.log (k : ℝ) := by
    have hflt : Nat.primesLE M = (Finset.Icc 2 M).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hpM, hp⟩ ↦ ⟨⟨hp.two_le, hpM⟩, hp⟩, fun ⟨⟨_, hpM⟩, hp⟩ ↦ ⟨hpM, hp⟩⟩
    rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [a]
    split_ifs with hp
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hlog_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hlog_ne]
    · simp only [zero_div]
  have h_abel : ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Icc 2 N, a k / Real.log (k : ℝ) =
        S N / Real.log (N : ℝ) +
          ∑ n ∈ Finset.Ico 2 N,
            S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      dsimp only [S]
      rw [Finset.Icc_self, Finset.Ico_self, Finset.sum_singleton, Finset.sum_singleton,
        Finset.sum_empty, add_zero]
    | succ N hN ih =>
      have hIcc : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico 2 (N + 1) = insert N (Finset.Ico 2 N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_Icc : N + 1 ∉ Finset.Icc 2 N := by simp only [Finset.mem_Icc]; omega
      have hnot_Ico : N ∉ Finset.Ico 2 N := by simp only [Finset.mem_Ico]; omega
      have hS_succ : S (N + 1) = S N + a (N + 1) := by
        dsimp only [S]
        rw [hIcc, Finset.sum_insert hnot_Icc]
        ring
      rw [hIcc, Finset.sum_insert hnot_Icc, ih, hIco, Finset.sum_insert hnot_Ico, hS_succ]
      ring
  rw [h_sum_eq, h_abel M hM]
  have hlog2_gt : (20 : ℝ) / 29 < Real.log 2 := log_two_gt_twenty_div_twenty_nine
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    hlog2_pos.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hM))
  have h_head : S M / Real.log (M : ℝ) ≤ 1 + 2 / Real.log (M : ℝ) := by
    rw [hS_eq M]
    calc
      (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) / Real.log (M : ℝ)
        ≤ (Real.log (M : ℝ) + 2) / Real.log (M : ℝ) :=
          div_le_div_of_nonneg_right (sum_primesLE_log_div_le_aux (by omega)) hlogM_pos.le
      _ = 1 + 2 / Real.log (M : ℝ) := by
          rw [add_div, div_self hlogM_pos.ne']
  let g : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ)) - 2 / Real.log (n : ℝ)
  have h_step : ∀ n ∈ Finset.Ico 2 M,
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ g (n + 1) - g n := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlog_n : 0 < Real.log (n : ℝ) :=
      hlog2_pos.trans_le (Real.log_le_log (by norm_num) hn_real)
    have hlog_n1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      hlog_n.trans_le (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
    have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hlog_n
        (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)))
    have hSn_le : S n ≤ Real.log (n : ℝ) + 2 := by
      rw [hS_eq n]
      exact sum_primesLE_log_div_le_aux (by omega)
    have h_alg : (Real.log (n : ℝ) + 2) *
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) +
          (2 / Real.log (n : ℝ) - 2 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      have h1 : Real.log (n : ℝ) ≠ 0 := hlog_n.ne'
      have h2 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := hlog_n1.ne'
      field_simp
    have h_loglog :
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlog_n hlog_n1)
      rw [Real.log_div hlog_n.ne' hlog_n1.ne'] at h1
      rw [sub_div, div_self hlog_n1.ne']
      linarith
    calc
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        ≤ (Real.log (n : ℝ) + 2) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hSn_le hdiff_nn
      _ = (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) +
            (2 / Real.log (n : ℝ) - 2 / Real.log ((n + 1 : ℕ) : ℝ)) := h_alg
      _ ≤ g (n + 1) - g n := by
          dsimp only [g]
          linarith
  have h_tele : ∀ N : ℕ, 2 ≤ N → ∑ n ∈ Finset.Ico 2 N, (g (n + 1) - g n) = g N - g 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self]
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      ring
  have h_sum_le : ∑ n ∈ Finset.Ico 2 M,
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ g M - g 2 :=
    (Finset.sum_le_sum h_step).trans_eq (h_tele M hM)
  have h_neg_loglog2 : -Real.log (Real.log 2) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hlog2_pos)
    rw [Real.log_inv] at h
    have hinv : (Real.log 2)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀' hlog2_pos).mpr (by linarith)
    linarith
  have h_two_log2 : 2 / Real.log 2 ≤ 4 := (div_le_iff₀ hlog2_pos).mpr (by linarith)
  have hgM : g M = Real.log (Real.log (M : ℝ)) - 2 / Real.log (M : ℝ) := rfl
  have hg2 : g 2 = Real.log (Real.log 2) - 2 / Real.log 2 := by dsimp only [g]; push_cast; rfl
  rw [hgM, hg2] at h_sum_le
  linarith

private lemma factorial_mul_sum_powersetCard_prod_le (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) :
    ∀ j : ℕ, (j.factorial : ℝ) * ∑ s ∈ P.powersetCard j, ∏ p ∈ s, g p ≤
      (∑ p ∈ P, g p) ^ j
  | 0 => by simp
  | j + 1 => by
      have hstep : ((j + 1 : ℕ) : ℝ) * ∑ t ∈ P.powersetCard (j + 1), ∏ p ∈ t, g p ≤
          (∑ q ∈ P, g q) * ∑ s ∈ P.powersetCard j, ∏ p ∈ s, g p := by
        have hlhs : ((j + 1 : ℕ) : ℝ) * ∑ t ∈ P.powersetCard (j + 1), ∏ p ∈ t, g p =
            ∑ q ∈ P, ∑ t ∈ (P.powersetCard (j + 1)).filter (q ∈ ·),
              g q * ∏ p ∈ t.erase q, g p := by
          rw [Finset.mul_sum]
          have h1 : ∀ t ∈ P.powersetCard (j + 1), ((j + 1 : ℕ) : ℝ) * ∏ p ∈ t, g p =
              ∑ q ∈ P, if q ∈ t then g q * ∏ p ∈ t.erase q, g p else 0 := fun t ht ↦ by
            rcases mem_powersetCard.mp ht with ⟨htP, htc⟩
            have hsum_t : ∑ q ∈ t, g q * ∏ p ∈ t.erase q, g p =
                ((j + 1 : ℕ) : ℝ) * ∏ p ∈ t, g p := by
              calc
                ∑ q ∈ t, g q * ∏ p ∈ t.erase q, g p
                  = ∑ _q ∈ t, ∏ p ∈ t, g p :=
                    Finset.sum_congr rfl fun q hq ↦ Finset.mul_prod_erase t g hq
                _ = (#t : ℝ) * ∏ p ∈ t, g p := by simp
                _ = ((j + 1 : ℕ) : ℝ) * ∏ p ∈ t, g p := by rw [htc]
            rw [← hsum_t, ← Finset.sum_filter]
            congr 1
            ext q
            simp only [mem_filter]
            exact ⟨fun hq ↦ ⟨htP hq, hq⟩, fun h ↦ h.2⟩
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_filter _ _).symm
        rw [hlhs, Finset.sum_mul]
        refine Finset.sum_le_sum fun q hqP ↦ ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hg q hqP)
        set F := (P.powersetCard (j + 1)).filter (q ∈ ·)
        have hinj : Set.InjOn (fun t : Finset ℕ ↦ t.erase q) (F : Set (Finset ℕ)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          dsimp only at heq
          rw [mem_coe, mem_filter] at ht₁ ht₂
          rw [← Finset.insert_erase ht₁.2, heq, Finset.insert_erase ht₂.2]
        have himg : F.image (fun t ↦ t.erase q) ⊆ P.powersetCard j := by
          intro s hs
          rcases mem_image.mp hs with ⟨t, ht, rfl⟩
          rcases mem_filter.mp ht with ⟨htcard, hqt⟩
          rcases mem_powersetCard.mp htcard with ⟨htP, htc⟩
          rw [mem_powersetCard]
          exact ⟨(erase_subset q t).trans htP, by rw [card_erase_of_mem hqt, htc]; omega⟩
        have hsum_img : ∑ t ∈ F, ∏ p ∈ t.erase q, g p =
            ∑ s ∈ F.image (fun t ↦ t.erase q), ∏ p ∈ s, g p :=
          (Finset.sum_image (f := fun s ↦ ∏ p ∈ s, g p) hinj).symm
        rw [hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg fun s hs _ ↦
          Finset.prod_nonneg fun p hp ↦ hg p ((mem_powersetCard.mp hs).1 hp)
      have ih := factorial_mul_sum_powersetCard_prod_le P g hg j
      have hsum_nn : 0 ≤ ∑ q ∈ P, g q := Finset.sum_nonneg hg
      calc
        ((j + 1).factorial : ℝ) * ∑ t ∈ P.powersetCard (j + 1), ∏ p ∈ t, g p
          = (j.factorial : ℝ) *
              (((j + 1 : ℕ) : ℝ) * ∑ t ∈ P.powersetCard (j + 1), ∏ p ∈ t, g p) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ ≤ (j.factorial : ℝ) *
              ((∑ q ∈ P, g q) * ∑ s ∈ P.powersetCard j, ∏ p ∈ s, g p) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = (∑ q ∈ P, g q) *
              ((j.factorial : ℝ) * ∑ s ∈ P.powersetCard j, ∏ p ∈ s, g p) := by ring
        _ ≤ (∑ q ∈ P, g q) * (∑ p ∈ P, g p) ^ j := mul_le_mul_of_nonneg_left ih hsum_nn
        _ = (∑ p ∈ P, g p) ^ (j + 1) := by rw [pow_succ']

private lemma sum_powersetCard_inv_le_rpow {X : ℕ} (hX : 2 ≤ X) {L : ℝ}
    (hL_eq : L = Real.log (Real.log X)) (hL_pos : 0 < L) :
    ∑ j ∈ Finset.range (⌊(3 / 4 : ℝ) * L⌋₊ + 1),
      (∑ s ∈ (Nat.primesLE X).powersetCard j, ∏ p ∈ s, (p : ℝ)⁻¹) ≤
      Real.exp (9 / 2) * (Real.log X) ^ ((39 : ℝ) / 40) := by
  set P := Nat.primesLE X
  set K₁ := ⌊(3 / 4 : ℝ) * L⌋₊
  set Mp : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹
  have hMp_le : Mp ≤ L + 6 := by
    rw [hL_eq]
    exact sum_primesLE_inv_le_aux hX
  have hMp_nn : 0 ≤ Mp := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hterm : ∀ j ∈ Finset.range (K₁ + 1),
      (∑ s ∈ P.powersetCard j, ∏ p ∈ s, (p : ℝ)⁻¹) ≤
        (4 / 3 : ℝ) ^ K₁ * (((3 / 4 : ℝ) * Mp) ^ j / (j.factorial : ℝ)) := fun j hj ↦ by
    have hjK : j ≤ K₁ := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h1 : (∑ s ∈ P.powersetCard j, ∏ p ∈ s, (p : ℝ)⁻¹) ≤ Mp ^ j / (j.factorial : ℝ) := by
      rw [le_div_iff₀' hfac_pos]
      exact factorial_mul_sum_powersetCard_prod_le P (fun p ↦ (p : ℝ)⁻¹)
        (fun _ _ ↦ by positivity) j
    have hpow_eq : Mp ^ j = (4 / 3 : ℝ) ^ j * ((3 / 4 : ℝ) * Mp) ^ j := by
      rw [← mul_pow]
      congr 1
      ring
    have hpow_le : (4 / 3 : ℝ) ^ j ≤ (4 / 3 : ℝ) ^ K₁ :=
      pow_le_pow_right₀ (by norm_num) hjK
    refine h1.trans ?_
    rw [hpow_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hsum1 : ∑ j ∈ Finset.range (K₁ + 1), (∑ s ∈ P.powersetCard j, ∏ p ∈ s, (p : ℝ)⁻¹) ≤
      (4 / 3 : ℝ) ^ K₁ * Real.exp ((3 / 4 : ℝ) * Mp) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (by positivity) (K₁ + 1)) (by positivity)
  have h43_le : (4 / 3 : ℝ) ^ K₁ ≤ Real.exp ((9 / 40 : ℝ) * L) := by
    have hK_le : (K₁ : ℝ) ≤ (3 / 4 : ℝ) * L := Nat.floor_le (by positivity)
    calc
      (4 / 3 : ℝ) ^ K₁ = (4 / 3 : ℝ) ^ (K₁ : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (4 / 3 : ℝ) ^ ((3 / 4 : ℝ) * L) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
      _ = Real.exp (Real.log (4 / 3) * ((3 / 4 : ℝ) * L)) :=
          Real.rpow_def_of_pos (by norm_num) _
      _ ≤ Real.exp ((9 / 40 : ℝ) * L) :=
          Real.exp_le_exp.mpr (by nlinarith [log_four_thirds_lt_three_tenths])
  have hexp_le : Real.exp ((3 / 4 : ℝ) * Mp) ≤ Real.exp (9 / 2) * Real.exp ((3 / 4 : ℝ) * L) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  calc
    ∑ j ∈ Finset.range (K₁ + 1), (∑ s ∈ P.powersetCard j, ∏ p ∈ s, (p : ℝ)⁻¹)
      ≤ (4 / 3 : ℝ) ^ K₁ * Real.exp ((3 / 4 : ℝ) * Mp) := hsum1
    _ ≤ Real.exp ((9 / 40 : ℝ) * L) * (Real.exp (9 / 2) * Real.exp ((3 / 4 : ℝ) * L)) :=
        mul_le_mul h43_le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (9 / 2) * Real.exp (L * ((39 : ℝ) / 40)) := by
        rw [show Real.exp ((9 / 40 : ℝ) * L) * (Real.exp (9 / 2) * Real.exp ((3 / 4 : ℝ) * L)) =
          Real.exp (9 / 2) * (Real.exp ((9 / 40 : ℝ) * L) * Real.exp ((3 / 4 : ℝ) * L)) by ring]
        rw [← Real.exp_add]
        congr 2
        ring
    _ = Real.exp (9 / 2) * (Real.log X) ^ ((39 : ℝ) / 40) := by
        rw [Real.rpow_def_of_pos hlogX_pos, ← hL_eq]

private lemma eventually_card_low_omega_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ X : ℕ in atTop,
      (#((Finset.Icc 1 X).filter fun u ↦
        (u.primeFactors.card : ℝ) ≤ (3 / 4 : ℝ) * Real.log (Real.log X)) : ℝ) ≤
        C₁ * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) := by
  obtain ⟨C₀, hC₀_pos, hpi⟩ := exists_primeCounting_floor_le_mul_div_log
  set C₁ : ℝ := 5 + 300 * C₀ * Real.exp (9 / 2)
  refine ⟨C₁, by positivity, ?_⟩
  have hL_ev : ∀ᶠ X : ℕ in atTop, 8 ≤ Real.log (Real.log (X : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 65536, hL_ev] with X hX_ge hL_ge
  set L : ℝ := Real.log (Real.log X) with hL_def
  have hX2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < X := by positivity
  have hL_pos : 0 < L := by linarith
  have hlogX_gt1 : 1 < Real.log X := by
    by_contra hle
    push Not at hle
    have hlog_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have : Real.log (Real.log X) ≤ 0 := Real.log_nonpos hlog_pos.le hle
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogX_rpow_pos : 0 < (Real.log X) ^ ((1 : ℝ) / 100) :=
    Real.rpow_pos_of_pos hlogX_pos _
  set K₁ : ℕ := ⌊(3 / 4 : ℝ) * L⌋₊
  set A₀ : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 8)⌋₊
  set B₀ : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊
  have hX16_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 16) := by
    have h65536 : (2 : ℝ) ^ 16 ≤ (X : ℝ) := by
      have : (65536 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge
      linarith [show (2 : ℝ) ^ 16 = 65536 by norm_num]
    have h1 := Real.rpow_le_rpow (by norm_num) h65536 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rwa [← Real.rpow_natCast _ 16, ← Real.rpow_mul (by norm_num),
      show (16 : ℕ) * ((1 : ℝ) / 16) = 1 by norm_num, Real.rpow_one] at h1
  have hX8_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
    have hsq : (X : ℝ) ^ ((1 : ℝ) / 8) = ((X : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hX_pos.le]
      congr 1
      norm_num
    rw [hsq]
    nlinarith
  have hlog_rpow_le_X16 : (Real.log X) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 16) := by
    have hlog_le_X : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX_pos]
    calc
      (Real.log X) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow hlogX_pos.le hlog_le_X (by norm_num)
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hlog_rpow_le_half_X8 : 2 * (Real.log X) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
    have hsq : (X : ℝ) ^ ((1 : ℝ) / 8) =
        (X : ℝ) ^ ((1 : ℝ) / 16) * (X : ℝ) ^ ((1 : ℝ) / 16) := by
      rw [← Real.rpow_add hX_pos]
      congr 1
      norm_num
    rw [hsq]
    nlinarith
  have hA₀_ge4 : 4 ≤ A₀ := Nat.le_floor hX8_ge4
  let Y : ℕ → ℝ := fun a ↦ (X : ℝ) / ((a : ℝ) ^ 2)
  let Good : ℕ → ℕ → Finset (Finset ℕ) := fun a j ↦
    ((Nat.primesLE X).powersetCard j).filter fun s ↦
      2 ≤ Y a / (∏ p ∈ s, (p : ℝ)) ∧
        (2 / 3 : ℝ) * Real.log X / L ≤ Real.log (Y a / (∏ p ∈ s, (p : ℝ)))
  let B₃ : ℕ → Finset ℕ := fun a ↦
    (Finset.range (K₁ + 1)).biUnion fun j ↦
      (Good a j).biUnion fun s ↦
        (Nat.primesLE ⌊Y a / (∏ p ∈ s, (p : ℝ))⌋₊).image fun q ↦ q * ∏ p ∈ s, p
  let U₁ : Finset ℕ :=
    (Finset.Icc (A₀ + 1) X).biUnion fun a ↦ (Finset.Icc 1 (X / a ^ 2)).image fun b ↦ a ^ 2 * b
  let U₂ : Finset ℕ := (Finset.Icc 1 A₀ ×ˢ Finset.Icc 1 B₀).image fun p ↦ p.1 ^ 2 * p.2
  let U₃ : Finset ℕ := (Finset.Icc 1 A₀).biUnion fun a ↦ (B₃ a).image fun b ↦ a ^ 2 * b
  set Slow := (Finset.Icc 1 X).filter fun u ↦ (u.primeFactors.card : ℝ) ≤ (3 / 4 : ℝ) * L
  have hcov : Slow ⊆ U₁ ∪ U₂ ∪ U₃ := by
    intro u hu
    rcases mem_filter.mp hu with ⟨huIcc, hu_om⟩
    rcases mem_Icc.mp huIcc with ⟨hu1, huX⟩
    obtain ⟨b, a, hb_pos, ha_pos, hab_eq, hb_sf⟩ := Nat.sq_mul_squarefree_of_pos hu1
    by_cases ha_big : A₀ + 1 ≤ a
    · refine mem_union_left _ (mem_union_left _ ?_)
      have haX : a ≤ X := by
        have ha2 : a ≤ a ^ 2 := by nlinarith
        have ha2u : a ^ 2 ≤ u := by nlinarith
        omega
      have hb_div : b ≤ X / a ^ 2 :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; omega)
      exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha_big, haX⟩,
        mem_image.mpr ⟨b, mem_Icc.mpr ⟨hb_pos, hb_div⟩, hab_eq⟩⟩
    · by_cases hb_small : b ≤ B₀
      · refine mem_union_left _ (mem_union_right _ ?_)
        exact mem_image.mpr ⟨(a, b), mem_product.mpr
          ⟨mem_Icc.mpr ⟨ha_pos, by omega⟩, mem_Icc.mpr ⟨hb_pos, hb_small⟩⟩, hab_eq⟩
      · refine mem_union_right _ ?_
        have ha_le : a ≤ A₀ := by omega
        have hb_gt_rpow : (X : ℝ) ^ ((1 : ℝ) / 2) < (b : ℝ) :=
          not_le.mp fun hle ↦ hb_small (Nat.le_floor hle)
        have hX_sqrt_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          calc
            (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 16) := hX16_ge2
            _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu1.trans huX) (by norm_num)
        have hb_ge2 : 2 ≤ b := by
          have : (2 : ℝ) < (b : ℝ) := lt_of_le_of_lt hX_sqrt_ge2 hb_gt_rpow
          exact_mod_cast this.le
        have hb_pf_ne : b.primeFactors.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hp := Nat.prod_primeFactors_of_squarefree hb_sf
          rw [hemp, Finset.prod_empty] at hp
          omega
        set q : ℕ := b.primeFactors.max' hb_pf_ne
        set s : Finset ℕ := b.primeFactors.erase q
        have hq_mem : q ∈ b.primeFactors := Finset.max'_mem _ hb_pf_ne
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hqm_eq : q * ∏ p ∈ s, p = b :=
          (Finset.mul_prod_erase b.primeFactors id hq_mem).trans
            (Nat.prod_primeFactors_of_squarefree hb_sf)
        have hb_le_X : b ≤ X :=
          (Nat.le_mul_of_pos_left b (pow_pos ha_pos 2)).trans (hab_eq.trans_le huX)
        have hs_sub : s ⊆ Nat.primesLE X := fun p hp ↦ by
          have hp_pf : p ∈ b.primeFactors := mem_of_mem_erase hp
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
          have hp_le : p ≤ b := Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_primeFactors hp_pf)
          exact Nat.mem_primesLE.mpr ⟨hp_le.trans hb_le_X, hp_pr⟩
        have hb_om_le : b.primeFactors.card ≤ K₁ := by
          have hsub : b.primeFactors ⊆ u.primeFactors :=
            Nat.primeFactors_mono ⟨a ^ 2, by linarith⟩ (by omega)
          exact (card_le_card hsub).trans (Nat.le_floor hu_om)
        have hs_card_le : s.card ≤ K₁ := card_erase_le.trans hb_om_le
        have hprod_pos : (0 : ℝ) < ∏ p ∈ s, (p : ℝ) :=
          Finset.prod_pos fun p hp ↦ by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos
        have hb_le_Ya : (b : ℝ) ≤ Y a := by
          dsimp only [Y]
          rw [le_div_iff₀' (by positivity)]
          exact_mod_cast (hab_eq.trans_le huX)
        have hq_le_div : (q : ℝ) ≤ Y a / (∏ p ∈ s, (p : ℝ)) := by
          rw [le_div_iff₀ hprod_pos]
          have hcast : (q : ℝ) * (∏ p ∈ s, (p : ℝ)) = (b : ℝ) := by
            rw [← Nat.cast_prod]; exact_mod_cast hqm_eq
          linarith
        have h2_le_div : 2 ≤ Y a / (∏ p ∈ s, (p : ℝ)) :=
          le_trans (by exact_mod_cast hq_prime.two_le) hq_le_div
        have hq_pow : b ≤ q ^ K₁ := by
          calc
            b = ∏ p ∈ b.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hb_sf).symm
            _ ≤ ∏ _p ∈ b.primeFactors, q :=
                Finset.prod_le_prod fun p hp ↦ Finset.le_max' _ p hp
            _ = q ^ b.primeFactors.card := by simp
            _ ≤ q ^ K₁ := Nat.pow_le_pow_right hq_prime.pos hb_om_le
        have hlog_lb : (2 / 3 : ℝ) * Real.log X / L ≤ Real.log (Y a / (∏ p ∈ s, (p : ℝ))) := by
          have hlt_pow : (X : ℝ) ^ ((1 : ℝ) / 2) < (q : ℝ) ^ K₁ :=
            lt_of_lt_of_le hb_gt_rpow (by exact_mod_cast hq_pow)
          have hlog_lt := Real.log_lt_log (by positivity) hlt_pow
          rw [Real.log_rpow hX_pos, Real.log_pow] at hlog_lt
          have hK_le : (K₁ : ℝ) ≤ (3 / 4 : ℝ) * L := Nat.floor_le (by positivity)
          have hlogq_nn : 0 ≤ Real.log q :=
            Real.log_nonneg (by exact_mod_cast hq_prime.one_lt.le)
          have h1 : (1 / 2 : ℝ) * Real.log X ≤ ((3 / 4 : ℝ) * L) * Real.log q :=
            hlog_lt.le.trans (mul_le_mul_of_nonneg_right hK_le hlogq_nn)
          have h2 : (2 / 3 : ℝ) * Real.log X / L ≤ Real.log q := by
            rw [div_le_iff₀ hL_pos]
            linarith
          exact h2.trans (Real.log_le_log (by exact_mod_cast hq_prime.pos) hq_le_div)
        have hs_good : s ∈ Good a s.card :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs_sub, rfl⟩, h2_le_div, hlog_lb⟩
        have hq_primes : q ∈ Nat.primesLE ⌊Y a / (∏ p ∈ s, (p : ℝ))⌋₊ :=
          Nat.mem_primesLE.mpr ⟨Nat.le_floor hq_le_div, hq_prime⟩
        have hb_B3 : b ∈ B₃ a :=
          mem_biUnion.mpr ⟨s.card, mem_range.mpr (by omega),
            mem_biUnion.mpr ⟨s, hs_good, mem_image.mpr ⟨q, hq_primes, hqm_eq⟩⟩⟩
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha_pos, ha_le⟩,
          mem_image.mpr ⟨b, hb_B3, hab_eq⟩⟩
  have hU1_le : (#U₁ : ℝ) ≤ 4 * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) := by
    have hnat : #U₁ ≤ ∑ a ∈ Finset.Icc (A₀ + 1) X, (X / a ^ 2) :=
      card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦
        card_image_le.trans (by simp))
    have hreal : (#U₁ : ℝ) ≤ (X : ℝ) * ∑ a ∈ Finset.Icc (A₀ + 1) X, ((a : ℝ) ^ 2)⁻¹ := by
      refine (Nat.cast_le.mpr hnat).trans ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← div_eq_mul_inv, ← Nat.cast_pow]
      exact Nat.cast_div_le
    have hsum_sq := sum_Icc_inv_sq_le (D := A₀ + 1) (X := X) (by omega)
    rw [Nat.add_sub_cancel] at hsum_sq
    have hA₀_lb : (Real.log X) ^ ((1 : ℝ) / 100) ≤ (A₀ : ℝ) := by
      have hfl : (X : ℝ) ^ ((1 : ℝ) / 8) - 1 ≤ (A₀ : ℝ) := (Nat.sub_one_lt_floor _).le
      linarith
    calc
      (#U₁ : ℝ) ≤ (X : ℝ) * (1 / (A₀ : ℝ)) :=
        hreal.trans (mul_le_mul_of_nonneg_left hsum_sq hX_pos.le)
      _ = (X : ℝ) / (A₀ : ℝ) := by ring
      _ ≤ (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) :=
        div_le_div_of_nonneg_left hX_pos.le hlogX_rpow_pos hA₀_lb
      _ ≤ 4 * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) := by
        have hnn : 0 ≤ (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) := by positivity
        rw [show 4 * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) =
          4 * ((X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100)) by ring]
        linarith
  have hU2_le : (#U₂ : ℝ) ≤ (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) := by
    have hnat : #U₂ ≤ A₀ * B₀ := card_image_le.trans (by simp)
    have hAB : (A₀ : ℝ) * (B₀ : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / 8) := by
      have hA : (A₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := Nat.floor_le (by positivity)
      have hB : (B₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
      calc
        (A₀ : ℝ) * (B₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ ((5 : ℝ) / 8) := by
          rw [← Real.rpow_add hX_pos]; congr 1; norm_num
    have h58 : (X : ℝ) ^ ((5 : ℝ) / 8) * (Real.log X) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) := by
      calc
        (X : ℝ) ^ ((5 : ℝ) / 8) * (Real.log X) ^ ((1 : ℝ) / 100)
          ≤ (X : ℝ) ^ ((5 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_left hlog_rpow_le_X16 (by positivity)
        _ = (X : ℝ) ^ ((11 : ℝ) / 16) := by
            rw [← Real.rpow_add hX_pos]; congr 1; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega))
              (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    rw [le_div_iff₀ hlogX_rpow_pos]
    exact (mul_le_mul_of_nonneg_right
      ((by exact_mod_cast hnat : (#U₂ : ℝ) ≤ (A₀ : ℝ) * (B₀ : ℝ)).trans hAB)
      hlogX_rpow_pos.le).trans h58
  have hB3_le : ∀ a ∈ Finset.Icc 1 A₀, (#(B₃ a) : ℝ) ≤
      150 * C₀ * Real.exp (9 / 2) * Y a / (Real.log X) ^ ((1 : ℝ) / 100) := fun a ha ↦ by
    have ha_pos : 0 < a := (mem_Icc.mp ha).1
    have hYa_pos : 0 < Y a := by dsimp only [Y]; positivity
    have hnat : #(B₃ a) ≤ ∑ j ∈ Finset.range (K₁ + 1), ∑ s ∈ Good a j,
        π ⌊Y a / (∏ p ∈ s, (p : ℝ))⌋₊ := by
      refine card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
      exact card_image_le.trans_eq (Nat.primesLE_card_eq_primeCounting _)
    have hreal : (#(B₃ a) : ℝ) ≤ ((3 / 2 : ℝ) * C₀ * Y a * L / Real.log X) *
        ∑ j ∈ Finset.range (K₁ + 1),
          ∑ s ∈ (Nat.primesLE X).powersetCard j, ∏ p ∈ s, (p : ℝ)⁻¹ := by
      refine (Nat.cast_le.mpr hnat).trans ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      have hstep_good : ∑ s ∈ Good a j, (π ⌊Y a / (∏ p ∈ s, (p : ℝ))⌋₊ : ℝ) ≤
          ∑ s ∈ Good a j, ((3 / 2 : ℝ) * C₀ * Y a * L / Real.log X) *
            ∏ p ∈ s, (p : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rcases mem_filter.mp hs with ⟨_, h2_le, hlog_lb⟩
        set z : ℝ := Y a / (∏ p ∈ s, (p : ℝ))
        have hcheb := hpi z h2_le
        have hlb_pos : 0 < (2 / 3 : ℝ) * Real.log X / L := by positivity
        calc
          (π ⌊z⌋₊ : ℝ) ≤ C₀ * z / Real.log z := hcheb
          _ ≤ C₀ * z / ((2 / 3 : ℝ) * Real.log X / L) :=
              div_le_div_of_nonneg_left (by positivity) hlb_pos hlog_lb
          _ = ((3 / 2 : ℝ) * C₀ * Y a * L / Real.log X) * ∏ p ∈ s, (p : ℝ)⁻¹ := by
              dsimp only [z]
              rw [Finset.prod_inv_distrib]
              have hL_ne : L ≠ 0 := hL_pos.ne'
              have hlog_ne : Real.log X ≠ 0 := hlogX_pos.ne'
              field_simp
      refine hstep_good.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    have hpow_sum := sum_powersetCard_inv_le_rpow hX2 hL_def hL_pos
    have hL_rpow : L ≤ 100 * (Real.log X) ^ ((1 : ℝ) / 100) := by
      simpa [hL_def] using log_le_inv_mul_rpow_aux hlogX_pos (by norm_num : (0 : ℝ) < 1 / 100)
    have hexp_combine : (L / Real.log X) * (Real.log X) ^ ((39 : ℝ) / 40) ≤
        100 / (Real.log X) ^ ((1 : ℝ) / 100) := by
      have h1 : (L / Real.log X) * (Real.log X) ^ ((39 : ℝ) / 40) ≤
          100 * ((Real.log X) ^ ((1 : ℝ) / 100) * (Real.log X) ^ ((39 : ℝ) / 40) /
            Real.log X) := by
        calc
          (L / Real.log X) * (Real.log X) ^ ((39 : ℝ) / 40)
            ≤ (100 * (Real.log X) ^ ((1 : ℝ) / 100) / Real.log X) *
                (Real.log X) ^ ((39 : ℝ) / 40) := by gcongr
          _ = 100 * ((Real.log X) ^ ((1 : ℝ) / 100) * (Real.log X) ^ ((39 : ℝ) / 40) /
                Real.log X) := by ring
      have h2 : (Real.log X) ^ ((1 : ℝ) / 100) * (Real.log X) ^ ((39 : ℝ) / 40) / Real.log X =
          (Real.log X) ^ (-(3 : ℝ) / 200) := by
        nth_rw 3 [← Real.rpow_one (Real.log X)]
        rw [← Real.rpow_add hlogX_pos, ← Real.rpow_sub hlogX_pos]
        congr 1
        norm_num
      have h3 : (Real.log X) ^ (-(3 : ℝ) / 200) ≤ 1 / (Real.log X) ^ ((1 : ℝ) / 100) := by
        rw [one_div, ← Real.rpow_neg hlogX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hlogX_gt1.le (by norm_num)
      rw [h2] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq (by ring))
    calc
      (#(B₃ a) : ℝ)
        ≤ ((3 / 2 : ℝ) * C₀ * Y a * L / Real.log X) *
            (Real.exp (9 / 2) * (Real.log X) ^ ((39 : ℝ) / 40)) :=
          hreal.trans (mul_le_mul_of_nonneg_left hpow_sum (by positivity))
      _ = ((3 / 2 : ℝ) * C₀ * Real.exp (9 / 2) * Y a) *
            ((L / Real.log X) * (Real.log X) ^ ((39 : ℝ) / 40)) := by ring
      _ ≤ ((3 / 2 : ℝ) * C₀ * Real.exp (9 / 2) * Y a) *
            (100 / (Real.log X) ^ ((1 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left hexp_combine (by positivity)
      _ = 150 * C₀ * Real.exp (9 / 2) * Y a / (Real.log X) ^ ((1 : ℝ) / 100) := by ring
  have hU3_le : (#U₃ : ℝ) ≤
      300 * C₀ * Real.exp (9 / 2) * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) := by
    have hnat : #U₃ ≤ ∑ a ∈ Finset.Icc 1 A₀, #(B₃ a) :=
      card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦ card_image_le)
    calc
      (#U₃ : ℝ) ≤ ∑ a ∈ Finset.Icc 1 A₀, (#(B₃ a) : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ a ∈ Finset.Icc 1 A₀,
            150 * C₀ * Real.exp (9 / 2) * Y a / (Real.log X) ^ ((1 : ℝ) / 100) :=
          Finset.sum_le_sum hB3_le
      _ = (150 * C₀ * Real.exp (9 / 2) * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100)) *
            ∑ a ∈ Finset.Icc 1 A₀, ((a : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [Y]
          ring
      _ ≤ (150 * C₀ * Real.exp (9 / 2) * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_inv_sq_le_two A₀) (by positivity)
      _ = 300 * C₀ * Real.exp (9 / 2) * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) := by ring
  have hcard_tot : (#Slow : ℝ) ≤ (#U₁ : ℝ) + (#U₂ : ℝ) + (#U₃ : ℝ) := by
    have hnat : #Slow ≤ #U₁ + #U₂ + #U₃ :=
      (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast hnat
  calc
    (#Slow : ℝ) ≤ (#U₁ : ℝ) + (#U₂ : ℝ) + (#U₃ : ℝ) := hcard_tot
    _ ≤ 4 * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) +
          (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) +
          300 * C₀ * Real.exp (9 / 2) * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) :=
        add_le_add (add_le_add hU1_le hU2_le) hU3_le
    _ = C₁ * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100) := by dsimp only [C₁]; ring

private lemma eventually_card_mul_self_Icc_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ X : ℕ in atTop,
      (#(Finset.Icc 1 X * Finset.Icc 1 X) : ℝ) ≤
        C₂ * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by
  obtain ⟨C₁, hC₁_pos, hlow_ev⟩ := eventually_card_low_omega_le
  set C₂ : ℝ := 2 * C₁ + 6
  refine ⟨C₂, by positivity, ?_⟩
  have hL_ev : ∀ᶠ X : ℕ in atTop, 100 ≤ Real.log (Real.log (X : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 100
  filter_upwards [eventually_ge_atTop 16, hL_ev, hlow_ev] with X hX16 hL100 hlow
  set L : ℝ := Real.log (Real.log X)
  have hX_pos : (0 : ℝ) < X := by positivity
  have hL_pos : 0 < L := by linarith
  have hlogX_gt1 : 1 < Real.log X := by
    by_contra hle; push Not at hle
    have hlog_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    linarith [Real.log_nonpos hlog_pos.le hle]
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogX_rpow_pos : 0 < (Real.log X) ^ ((1 : ℝ) / 100) :=
    Real.rpow_pos_of_pos hlogX_pos _
  set Slow := (Finset.Icc 1 X).filter fun u ↦ (u.primeFactors.card : ℝ) ≤ (3 / 4 : ℝ) * L
  set D : ℕ := ⌈(Real.log X) ^ ((1 : ℝ) / 100)⌉₊
  have hD_ge2 : 2 ≤ D := by
    have h2 : (1 : ℝ) < (Real.log X) ^ ((1 : ℝ) / 100) :=
      Real.one_lt_rpow hlogX_gt1 (by norm_num)
    exact Nat.lt_ceil.mpr (by exact_mod_cast h2)
  let W_low1 : Finset ℕ := (Slow ×ˢ Finset.Icc 1 X).image fun p ↦ p.1 * p.2
  let W_low2 : Finset ℕ := (Finset.Icc 1 X ×ˢ Slow).image fun p ↦ p.1 * p.2
  let W_gcd : Finset ℕ :=
    (Finset.Icc D X).biUnion fun d ↦
      (Finset.Icc 1 (X / d) ×ˢ Finset.Icc 1 (X / d)).image fun p ↦ d ^ 2 * p.1 * p.2
  let W_high : Finset ℕ :=
    (Finset.Icc 1 (X ^ 2)).filter fun w ↦ (59 / 40 : ℝ) * L ≤ (w.primeFactors.card : ℝ)
  have hcov : Finset.Icc 1 X * Finset.Icc 1 X ⊆ W_low1 ∪ W_low2 ∪ W_gcd ∪ W_high := by
    intro w hw
    rcases Finset.mem_mul.mp hw with ⟨u, hu, v, hv, rfl⟩
    rcases mem_Icc.mp hu with ⟨hu1, huX⟩
    rcases mem_Icc.mp hv with ⟨hv1, hvX⟩
    by_cases hu_low : (u.primeFactors.card : ℝ) ≤ (3 / 4 : ℝ) * L
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨(u, v), mem_product.mpr ⟨mem_filter.mpr ⟨hu, hu_low⟩, hv⟩, rfl⟩)))
    · by_cases hv_low : (v.primeFactors.card : ℝ) ≤ (3 / 4 : ℝ) * L
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, mem_filter.mpr ⟨hv, hv_low⟩⟩, rfl⟩)))
      · by_cases hgcd_big : (1 / 50 : ℝ) * L ≤ ((u.gcd v).primeFactors.card : ℝ)
        · refine mem_union_left _ (mem_union_right _ ?_)
          set d : ℕ := u.gcd v
          have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left v hu1
          have hd_le_X : d ≤ X := (Nat.le_of_dvd hu1 (Nat.gcd_dvd_left u v)).trans huX
          have hd_rpow : (Real.log X) ^ ((1 : ℝ) / 100) ≤ (d : ℝ) := by
            have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
              linarith [log_two_gt_twenty_div_twenty_nine]
            calc
              (Real.log X) ^ ((1 : ℝ) / 100)
                = Real.exp (L * ((1 : ℝ) / 100)) := Real.rpow_def_of_pos hlogX_pos _
              _ ≤ Real.exp (Real.log 2 * ((1 / 50 : ℝ) * L)) :=
                  Real.exp_le_exp.mpr (by nlinarith)
              _ = (2 : ℝ) ^ ((1 / 50 : ℝ) * L) :=
                  (Real.rpow_def_of_pos (by norm_num) _).symm
              _ ≤ (2 : ℝ) ^ ((d.primeFactors.card : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hgcd_big
              _ = ((2 ^ d.primeFactors.card : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
              _ ≤ (d : ℝ) := Nat.cast_le.mpr (two_pow_card_primeFactors_le_self hd_pos)
          have hD_le_d : D ≤ d := Nat.ceil_le.mpr hd_rpow
          obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u v
          obtain ⟨v', hv'⟩ := Nat.gcd_dvd_right u v
          change u = d * u' at hu'
          change v = d * v' at hv'
          have hu'_pos : 1 ≤ u' := by
            rcases Nat.eq_zero_or_pos u' with rfl | hp; · simp at hu'; omega
            exact hp
          have hv'_pos : 1 ≤ v' := by
            rcases Nat.eq_zero_or_pos v' with rfl | hp; · simp at hv'; omega
            exact hp
          have hu'_le : u' ≤ X / d :=
            (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, ← hu']; exact huX)
          have hv'_le : v' ≤ X / d :=
            (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, ← hv']; exact hvX)
          exact mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hD_le_d, hd_le_X⟩,
            mem_image.mpr ⟨(u', v'), mem_product.mpr
              ⟨mem_Icc.mpr ⟨hu'_pos, hu'_le⟩, mem_Icc.mpr ⟨hv'_pos, hv'_le⟩⟩,
              by rw [hu', hv']; ring⟩⟩
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hu1 hv1, ?_⟩, ?_⟩)
          · rw [sq]; exact Nat.mul_le_mul huX hvX
          · push Not at hu_low hv_low hgcd_big
            have hunion : (u * v).primeFactors.card + (u.gcd v).primeFactors.card =
                u.primeFactors.card + v.primeFactors.card := by
              rw [Nat.primeFactors_mul (by omega) (by omega),
                Nat.primeFactors_gcd (by omega) (by omega), Finset.card_union_add_card_inter]
            have hunion_real : ((u * v).primeFactors.card : ℝ) +
                ((u.gcd v).primeFactors.card : ℝ) =
                (u.primeFactors.card : ℝ) + (v.primeFactors.card : ℝ) := by
              exact_mod_cast hunion
            linarith
  have hlow1_le : (#W_low1 : ℝ) ≤ C₁ * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by
    have hnat : #W_low1 ≤ #Slow * X := card_image_le.trans (by simp)
    calc
      (#W_low1 : ℝ) ≤ (#Slow : ℝ) * (X : ℝ) := by exact_mod_cast hnat
      _ ≤ (C₁ * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100)) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right hlow hX_pos.le
      _ = C₁ * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by ring
  have hlow2_le : (#W_low2 : ℝ) ≤ C₁ * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by
    have hnat : #W_low2 ≤ X * #Slow := card_image_le.trans (by simp)
    calc
      (#W_low2 : ℝ) ≤ (X : ℝ) * (#Slow : ℝ) := by exact_mod_cast hnat
      _ ≤ (X : ℝ) * (C₁ * (X : ℝ) / (Real.log X) ^ ((1 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left hlow hX_pos.le
      _ = C₁ * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by ring
  have hgcd_le : (#W_gcd : ℝ) ≤ 2 * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by
    have hnat : #W_gcd ≤ ∑ d ∈ Finset.Icc D X, (X / d) ^ 2 :=
      card_biUnion_le.trans (Finset.sum_le_sum fun d _ ↦
        card_image_le.trans (by simp [sq]))
    have hreal : (#W_gcd : ℝ) ≤ (X : ℝ) ^ 2 * ∑ d ∈ Finset.Icc D X, ((d : ℝ) ^ 2)⁻¹ := by
      refine (Nat.cast_le.mpr hnat).trans ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
      rw [Nat.cast_pow]
      exact hsq.trans_eq (by rw [div_pow, div_eq_mul_inv])
    have hDm1_lb : (Real.log X) ^ ((1 : ℝ) / 100) / 2 ≤ ((D - 1 : ℕ) : ℝ) := by
      have hD_ge : (Real.log X) ^ ((1 : ℝ) / 100) ≤ (D : ℝ) := Nat.le_ceil _
      have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge2
      have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    calc
      (#W_gcd : ℝ) ≤ (X : ℝ) ^ 2 * (1 / ((D - 1 : ℕ) : ℝ)) :=
          hreal.trans (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le hD_ge2) (by positivity))
      _ = (X : ℝ) ^ 2 / ((D - 1 : ℕ) : ℝ) := by ring
      _ ≤ (X : ℝ) ^ 2 / ((Real.log X) ^ ((1 : ℝ) / 100) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDm1_lb
      _ = 2 * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by ring
  have hhigh_le : (#W_high : ℝ) ≤ 4 * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by
    have h2_lb : (Real.log X) ^ ((101 : ℝ) / 100) ≤ (2 : ℝ) ^ ((59 / 40 : ℝ) * L) := by
      have hlog2 := log_two_gt_twenty_div_twenty_nine
      calc
        (Real.log X) ^ ((101 : ℝ) / 100)
          = Real.exp (L * ((101 : ℝ) / 100)) := Real.rpow_def_of_pos hlogX_pos _
        _ ≤ Real.exp (Real.log 2 * ((59 / 40 : ℝ) * L)) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = (2 : ℝ) ^ ((59 / 40 : ℝ) * L) := (Real.rpow_def_of_pos (by norm_num) _).symm
    have hmarkov : (#W_high : ℝ) * (Real.log X) ^ ((101 : ℝ) / 100) ≤
        ∑ w ∈ Finset.Icc 1 (X ^ 2), (2 : ℝ) ^ w.primeFactors.card := by
      calc
        (#W_high : ℝ) * (Real.log X) ^ ((101 : ℝ) / 100)
          = ∑ _w ∈ W_high, (Real.log X) ^ ((101 : ℝ) / 100) := by simp
        _ ≤ ∑ w ∈ W_high, (2 : ℝ) ^ w.primeFactors.card :=
            Finset.sum_le_sum fun w hw ↦ by
              have hw_om := (mem_filter.mp hw).2
              refine h2_lb.trans ?_
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_om
        _ ≤ ∑ w ∈ Finset.Icc 1 (X ^ 2), (2 : ℝ) ^ w.primeFactors.card :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    have hmom := sum_two_pow_card_primeFactors_le (M := X ^ 2) (by nlinarith)
    have hmom_le : (((X ^ 2 : ℕ) : ℝ) * (Real.log ((X ^ 2 : ℕ) : ℝ) + 1)) ≤
        4 * (X : ℝ) ^ 2 * Real.log X := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      nlinarith
    have hprod_le : (#W_high : ℝ) * (Real.log X) ^ ((101 : ℝ) / 100) ≤
        4 * (X : ℝ) ^ 2 * Real.log X := hmarkov.trans (hmom.trans hmom_le)
    have hsplit : (Real.log X) ^ ((101 : ℝ) / 100) =
        Real.log X * (Real.log X) ^ ((1 : ℝ) / 100) := by
      nth_rw 2 [← Real.rpow_one (Real.log X)]
      rw [← Real.rpow_add hlogX_pos]
      congr 1
      norm_num
    rw [le_div_iff₀ hlogX_rpow_pos]
    nlinarith [hprod_le, hsplit]
  have hcard_tot : (#(Finset.Icc 1 X * Finset.Icc 1 X) : ℝ) ≤
      (#W_low1 : ℝ) + (#W_low2 : ℝ) + (#W_gcd : ℝ) + (#W_high : ℝ) := by
    have hnat : #(Finset.Icc 1 X * Finset.Icc 1 X) ≤
        #W_low1 + #W_low2 + #W_gcd + #W_high :=
      (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _)) _))
    exact_mod_cast hnat
  calc
    (#(Finset.Icc 1 X * Finset.Icc 1 X) : ℝ)
      ≤ (#W_low1 : ℝ) + (#W_low2 : ℝ) + (#W_gcd : ℝ) + (#W_high : ℝ) := hcard_tot
    _ ≤ C₁ * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) +
          C₁ * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) +
          2 * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) +
          4 * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) :=
        add_le_add (add_le_add (add_le_add hlow1_le hlow2_le) hgcd_le) hhigh_le
    _ = C₂ * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by dsimp only [C₂]; ring

/-- Erdős multiplication-table logarithmic saving on integer intervals `[1, X]`: there exists an
absolute constant `C > 0` such that `#(Finset.Icc 1 X * Finset.Icc 1 X) ≤ C * X^2 / (log X)^(1/100)`
for every integer `X ≥ 2`. -/
theorem exists_card_mul_self_Icc_le_div_log_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (#(Finset.Icc 1 X * Finset.Icc 1 X) : ℝ) ≤
        C * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by
  obtain ⟨C₂, hC₂_pos, hev⟩ := eventually_card_mul_self_Icc_le
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  set M₀ : ℕ := max X₀ 2
  set C : ℝ := max C₂ ((Real.log (M₀ : ℝ)) ^ ((1 : ℝ) / 100))
  refine ⟨C, lt_of_lt_of_le hC₂_pos (le_max_left _ _), fun X hX2 ↦ ?_⟩
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogX_rpow_pos : 0 < (Real.log X) ^ ((1 : ℝ) / 100) :=
    Real.rpow_pos_of_pos hlogX_pos _
  by_cases hX : X₀ ≤ X
  · exact (hX₀ X hX).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlogX_rpow_pos.le)
  · push Not at hX
    have hXM : X ≤ M₀ := hX.le.trans (le_max_left X₀ 2)
    have hsub : Finset.Icc 1 X * Finset.Icc 1 X ⊆ Finset.Icc 1 (X ^ 2) := fun w hw ↦ by
      rcases Finset.mem_mul.mp hw with ⟨u, hu, v, hv, rfl⟩
      rcases mem_Icc.mp hu with ⟨hu1, huX⟩
      rcases mem_Icc.mp hv with ⟨hv1, hvX⟩
      exact mem_Icc.mpr ⟨Nat.mul_pos hu1 hv1, by rw [sq]; exact Nat.mul_le_mul huX hvX⟩
    have htriv : (#(Finset.Icc 1 X * Finset.Icc 1 X) : ℝ) ≤ (X : ℝ) ^ 2 := by
      have hnat : #(Finset.Icc 1 X * Finset.Icc 1 X) ≤ X ^ 2 :=
        (card_le_card hsub).trans (by simp)
      exact_mod_cast hnat
    have hrpow_le : (Real.log X) ^ ((1 : ℝ) / 100) ≤ C :=
      (Real.rpow_le_rpow hlogX_pos.le
        (Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast hXM))
        (by norm_num)).trans (le_max_right _ _)
    calc
      (#(Finset.Icc 1 X * Finset.Icc 1 X) : ℝ) ≤ (X : ℝ) ^ 2 := htriv
      _ = (Real.log X) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := by
          rw [mul_div_cancel_left₀ _ hlogX_rpow_pos.ne']
      _ ≤ C * (X : ℝ) ^ 2 / (Real.log X) ^ ((1 : ℝ) / 100) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrpow_le (by positivity)) hlogX_rpow_pos.le

end Papers.arxiv_2103_13066
