module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05230.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Finset.Powerset

/-!
# Permanent of Random Binary Matrices (Section 5)

This module formalizes Section 5 of Cambie, Cames van Batenburg, Davies, and Kang,
"Packing list-colourings" (`listpack.tex`), proving all results under standard Lean axioms:

- **Lemma `lem:comp_estimate`**: uniform asymptotic bound on
  `Nat.choose k s * Nat.choose k t * p ^ (s * t)` for `2 ≤ s ≤ t ≤ k` and `s + t ≥ k` whenever
  `k ^ 5 * p ^ k → 0` (together with an explicit quantitative finite-`k` version);
- **Remark on negative correlation**: upper bound `P(per(A) = 0) ≤ (1 + ε) * 2 * k * p ^ k`
  whenever every `S × T` submatrix with `#S + #T = k + 1` has negatively correlated entries;
- **Theorem `thr:Permenant_BernoulliDistributedMatrix`**: asymptotic formula
  `P(per(A) = 0) = (1 + o(1)) * 2 * k * p ^ k` for independent Bernoulli random binary matrices
  (both for fixed `0 ≤ p < 1` and for `p = p(k)` with `k ^ 5 * p(k) ^ k → 0`, including the
  sufficient condition `p(k) ≤ 1 - (5 * log k + ω(k)) / k`);
- **Theorem `thm:EverettSteijn`**: the fraction of binary `k × k` matrices with permanent `0`
  is `(1 + o(1)) * k * 2 ^ (1 - k)` as `k → ∞`.
-/

public section

namespace Papers.arxiv_2110_05230

open Finset Filter MeasureTheory ProbabilityTheory Topology

section CombinatorialEstimate

private lemma nat_sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | n + 5, _ => by
    have ih := nat_sq_le_two_pow (n + 4) (by omega)
    have hpow : 2 ^ (n + 5) = 2 * 2 ^ (n + 4) := by ring
    nlinarith

private lemma nat_choose_le_two_pow (k s : ℕ) : Nat.choose k s ≤ 2 ^ k := by
  by_cases hs : s ≤ k
  · calc Nat.choose k s
        ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose k i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ k := Nat.sum_range_choose k
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma nat_choose_le_pow (k s : ℕ) : Nat.choose k s ≤ k ^ s := by
  have hfac : 0 < Nat.factorial s := Nat.factorial_pos s
  have hmul : Nat.choose k s * Nat.factorial s ≤ k ^ s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow k s
  exact le_trans (Nat.le_mul_of_pos_right _ hfac) hmul

private lemma tendsto_mul_half_pow_div_ten :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ (k / 10)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨10 * (Nat.ceil (15 / ε) + 4), fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  set m := k / 10
  have hm4 : 4 ≤ m := by omega
  have hmceil : Nat.ceil (15 / ε) + 4 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : 15 / ε < (m : ℝ) := by
    have h1 : 15 / ε ≤ (Nat.ceil (15 / ε) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (15 / ε) + 4 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmceil
    push_cast at h2
    linarith
  have hk_le : (k : ℝ) ≤ 15 * (m : ℝ) := by
    have hk_nat : k ≤ 15 * m := by omega
    exact_mod_cast hk_nat
  have hsq : ((m : ℝ) ^ 2) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast nat_sq_le_two_pow m hm4
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc (k : ℝ) * (1 / 2 : ℝ) ^ m
      = (k : ℝ) / (2 : ℝ) ^ m := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ (15 * (m : ℝ)) / ((m : ℝ) ^ 2) := by
        exact div_le_div₀ (by positivity) hk_le (by positivity) hsq
    _ = 15 / (m : ℝ) := by field_simp
    _ < ε := by
        rw [div_lt_iff₀ hm_pos]
        have := (div_lt_iff₀ hε).mp hm_ge
        linarith

private lemma tendsto_mul_half_pow_pred :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_
    tendsto_mul_half_pow_div_ten
  filter_upwards [eventually_ge_atTop 2] with k hk
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

private lemma eventually_le_of_tendsto_zero {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hlim : Tendsto f atTop (nhds 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, f k ≤ c := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) c hc
  filter_upwards [eventually_ge_atTop N] with k hk
  have hdist := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 k)] at hdist
  exact hdist.le

private lemma eventually_four_pow_seven_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (4 : ℝ) ^ 7 ≤ ε * (k : ℝ) ^ 2 := by
  set N := Nat.ceil ((4 : ℝ) ^ 7 / ε)
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hce : (4 : ℝ) ^ 7 / ε ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : N ≤ k))
  have hlin : (4 : ℝ) ^ 7 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hce
  calc (4 : ℝ) ^ 7 ≤ ε * (k : ℝ) := by linarith
    _ ≤ ε * ((k : ℝ) * (k : ℝ)) := by nlinarith
    _ = ε * (k : ℝ) ^ 2 := by ring

/-- Quantitative finite-`k` version of **Lemma `lem:comp_estimate`** (`listpack.tex:803-847`). -/
theorem lem_comp_estimate_quantitative {k : ℕ} {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hε : 0 < ε)
    (hk256 : 256 ≤ k) (hk4 : (4 : ℝ) ^ 7 ≤ ε * (k : ℝ) ^ 2)
    (hk2 : (k : ℝ) * (1 / 2 : ℝ) ^ (k / 10) ≤ min 1 ε)
    (hpk : (k : ℝ) ^ 5 * p ^ k ≤ min 1 (ε / 16))
    {s t : ℕ} (hs2 : 2 ≤ s) (hst : s ≤ t) (htk : t ≤ k) (hkst : k ≤ s + t) :
    (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t) ≤
      ε * ((1 / (k : ℝ)) * p ^ k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hpzero : p = 0
  · subst hpzero
    have hst_pos : 0 < s * t := by nlinarith
    rw [zero_pow (by omega : s * t ≠ 0), mul_zero]
    positivity
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpzero)
  have hkst_mul : k ≤ s * t := by nlinarith
  have hgoal :
      (k : ℝ) * (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t - k) ≤ ε := by
    by_cases hcase : k ≤ 2 * s
    · -- Case 1: `s ≥ k / 2`
      set m := k / 4 - 1
      have hm1 : 1 ≤ m := by omega
      have hmk_le : m * k ≤ s * t - k := by
        have h4 : 4 * ((k / 4) * k) ≤ 4 * (s * t) := by
          have h1 : 4 * (k / 4) ≤ k := by omega
          have h2 : k * k ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hcase hcase
          have h3 : (2 * s) * (2 * s) ≤ 4 * (s * t) := by nlinarith
          nlinarith
        have h5 : (k / 4) * k ≤ s * t := by omega
        have h6 : m * k + k = (k / 4) * k := by
          have : m + 1 = k / 4 := by omega
          calc m * k + k = (m + 1) * k := by ring
            _ = (k / 4) * k := by rw [this]
        omega
      have hp_pow : p ^ (s * t - k) ≤ (p ^ k) ^ m := by
        rw [← pow_mul, mul_comm k m]
        exact pow_le_pow_of_le_one hp0 hp1.le hmk_le
      have hcs : (Nat.choose k s : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast nat_choose_le_two_pow k s
      have hct : (Nat.choose k t : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast nat_choose_le_two_pow k t
      have h4k : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ 7 * (k : ℝ) ^ m := by
        have hk_le : k ≤ 4 * m + 7 := by omega
        calc (4 : ℝ) ^ k
            ≤ (4 : ℝ) ^ (4 * m + 7) := pow_le_pow_right₀ (by norm_num) hk_le
          _ = (4 : ℝ) ^ 7 * ((4 : ℝ) ^ 4) ^ m := by rw [pow_add, pow_mul]; ring
          _ ≤ (4 : ℝ) ^ 7 * (k : ℝ) ^ m := by
              gcongr
              have : (256 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk256
              linarith
      have hprod_le :
          (k : ℝ) * (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t - k) ≤
            (4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) * (p ^ k) ^ m := by
        calc (k : ℝ) * (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t - k)
            ≤ (k : ℝ) * (2 : ℝ) ^ k * (2 : ℝ) ^ k * (p ^ k) ^ m := by gcongr
          _ = (k : ℝ) * (4 : ℝ) ^ k * (p ^ k) ^ m := by
              have h24 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
                rw [← mul_pow]; norm_num
              linarith [congrArg (fun x ↦ (k : ℝ) * x * (p ^ k) ^ m) h24]
          _ ≤ (k : ℝ) * ((4 : ℝ) ^ 7 * (k : ℝ) ^ m) * (p ^ k) ^ m := by gcongr
          _ = (4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) * (p ^ k) ^ m := by rw [pow_succ]; ring
      have hkm_pos : (0 : ℝ) < (k : ℝ) ^ (5 * m) := by positivity
      have h1 : (k : ℝ) ^ 5 * p ^ k ≤ 1 := le_trans hpk (min_le_left _ _)
      have hkm_mul :
          (k : ℝ) ^ (5 * m) * ((4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) * (p ^ k) ^ m) ≤
            ε * (k : ℝ) ^ (5 * m) := by
        have hrew :
            (k : ℝ) ^ (5 * m) * ((4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) * (p ^ k) ^ m) =
              (4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) * ((k : ℝ) ^ 5 * p ^ k) ^ m := by
          rw [mul_pow, ← pow_mul]; ring
        rw [hrew]
        have hpow1 : ((k : ℝ) ^ 5 * p ^ k) ^ m ≤ 1 :=
          pow_le_one₀ (by positivity) h1
        have hm3 : m + 3 ≤ 5 * m := by omega
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        calc (4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) * ((k : ℝ) ^ 5 * p ^ k) ^ m
            ≤ (4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) * 1 := by gcongr
          _ = (4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) := mul_one _
          _ ≤ (ε * (k : ℝ) ^ 2) * (k : ℝ) ^ (m + 1) := by gcongr
          _ = ε * (k : ℝ) ^ (m + 3) := by rw [pow_add]; ring
          _ ≤ ε * (k : ℝ) ^ (5 * m) := by gcongr
      have hle_eps : (4 : ℝ) ^ 7 * (k : ℝ) ^ (m + 1) * (p ^ k) ^ m ≤ ε := by
        nlinarith
      exact hprod_le.trans hle_eps
    · -- Case 2: `2 ≤ s` and `2 * s < k`
      push Not at hcase
      have hcs : (Nat.choose k s : ℝ) ≤ (k : ℝ) ^ s := by
        exact_mod_cast nat_choose_le_pow k s
      have hct : (Nat.choose k t : ℝ) ≤ (k : ℝ) ^ s := by
        have hct1 : Nat.choose k t = Nat.choose k (k - t) := (Nat.choose_symm htk).symm
        have hct2 : Nat.choose k (k - t) ≤ k ^ (k - t) := nat_choose_le_pow k (k - t)
        have hct3 : k ^ (k - t) ≤ k ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast (hct1.le.trans (hct2.trans hct3))
      have hs2_le : s ^ 2 ≤ (s - 1) * k := by
        rcases eq_or_lt_of_le hs2 with rfl | hs3
        · omega
        · have : 2 * s + 1 ≤ k := by omega
          have h1 : (s - 1) * (2 * s + 1) ≤ (s - 1) * k := Nat.mul_le_mul_left _ this
          have h2 : s ^ 2 ≤ (s - 1) * (2 * s + 1) := by
            cases s with
            | zero => omega
            | succ r =>
              simp only [Nat.add_sub_cancel]
              nlinarith
          exact h2.trans h1
      have hexp : (s - 1) * k - s ^ 2 ≤ s * t - k := by
        have hst' : s * (k - s) ≤ s * t := Nat.mul_le_mul_left s (by omega)
        have hsk : s * (k - s) = (s - 1) * k - s ^ 2 + k := by
          cases s with
          | zero => omega
          | succ r =>
            simp only [Nat.add_sub_cancel] at hs2_le ⊢
            zify [show r + 1 ≤ k by omega, hs2_le]
            ring
        omega
      have hbase :
          (k : ℝ) * (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t - k) ≤
            (k : ℝ) ^ (2 * s + 1) * p ^ ((s - 1) * k - s ^ 2) := by
        have hp_le : p ^ (s * t - k) ≤ p ^ ((s - 1) * k - s ^ 2) :=
          pow_le_pow_of_le_one hp0 hp1.le hexp
        calc (k : ℝ) * (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t - k)
            ≤ (k : ℝ) * (k : ℝ) ^ s * (k : ℝ) ^ s * p ^ ((s - 1) * k - s ^ 2) := by gcongr
          _ = (k : ℝ) ^ (2 * s + 1) * p ^ ((s - 1) * k - s ^ 2) := by
              have : (k : ℝ) * (k : ℝ) ^ s * (k : ℝ) ^ s = (k : ℝ) ^ (2 * s + 1) := by
                rw [two_mul, pow_add, pow_add, pow_one]; ring
              rw [this]
      refine hbase.trans ?_
      by_cases hp_half : p ≤ 1 / 2
      · -- Subcase 2a: `p ≤ 1 / 2`
        have hexp10 : (2 * s + 1) * (k / 10) ≤ (s - 1) * k - s ^ 2 := by
          have h10 : 10 * ((2 * s + 1) * (k / 10)) ≤ (2 * s + 1) * k := by
            have : 10 * (k / 10) ≤ k := by omega
            calc 10 * ((2 * s + 1) * (k / 10))
                = (2 * s + 1) * (10 * (k / 10)) := by ring
              _ ≤ (2 * s + 1) * k := Nat.mul_le_mul_left _ this
          have hmain : (2 * s + 1) * k + 10 * s ^ 2 ≤ 10 * ((s - 1) * k) := by
            rcases eq_or_lt_of_le hs2 with rfl | hs3
            · omega
            · cases s with
              | zero => omega
              | succ r =>
                simp only [Nat.add_sub_cancel]
                have hk_ge : 2 * (r + 1) + 1 ≤ k := by omega
                have hr2 : 2 ≤ r := by omega
                have hstep : (8 * r - 3) * (2 * (r + 1) + 1) ≤ (8 * r - 3) * k :=
                  Nat.mul_le_mul_left _ hk_ge
                zify [show 3 ≤ 8 * r by omega] at hstep ⊢
                nlinarith
          have h10_sub : 10 * ((s - 1) * k - s ^ 2) = 10 * ((s - 1) * k) - 10 * s ^ 2 := by
            zify [hs2_le, show 10 * s ^ 2 ≤ 10 * ((s - 1) * k) by omega]
            ring
          omega
        have hterm1 : (k : ℝ) * (1 / 2 : ℝ) ^ (k / 10) ≤ 1 := le_trans hk2 (min_le_left _ _)
        have hterm_eps : (k : ℝ) * (1 / 2 : ℝ) ^ (k / 10) ≤ ε := le_trans hk2 (min_le_right _ _)
        calc (k : ℝ) ^ (2 * s + 1) * p ^ ((s - 1) * k - s ^ 2)
            ≤ (k : ℝ) ^ (2 * s + 1) * (1 / 2 : ℝ) ^ ((s - 1) * k - s ^ 2) := by gcongr
          _ ≤ (k : ℝ) ^ (2 * s + 1) * (1 / 2 : ℝ) ^ ((2 * s + 1) * (k / 10)) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp10) (by positivity)
          _ = ((k : ℝ) * (1 / 2 : ℝ) ^ (k / 10)) ^ (2 * s + 1) := by
              rw [mul_pow, ← pow_mul, mul_comm (k / 10)]
          _ ≤ ((k : ℝ) * (1 / 2 : ℝ) ^ (k / 10)) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) hterm1 (by omega)
          _ = (k : ℝ) * (1 / 2 : ℝ) ^ (k / 10) := pow_one _
          _ ≤ ε := hterm_eps
      · -- Subcase 2b: `1 / 2 < p < 1`
        push Not at hp_half
        rcases eq_or_lt_of_le hs2 with rfl | hs3
        · -- `s = 2`
          have heq1 : (2 - 1) * k - 2 ^ 2 = k - 4 := by omega
          rw [show 2 * 2 + 1 = 5 by rfl, heq1]
          have hp4 : (1 / 16 : ℝ) ≤ p ^ 4 := by
            have : (1 / 2 : ℝ) ^ 4 ≤ p ^ 4 := by gcongr
            norm_num at this
            exact this
          have hsplit : p ^ k = p ^ 4 * p ^ (k - 4) := by
            rw [← pow_add, show 4 + (k - 4) = k by omega]
          have hpk_eps : (k : ℝ) ^ 5 * p ^ k ≤ ε / 16 := le_trans hpk (min_le_right _ _)
          have hmul : (1 / 16 : ℝ) * ((k : ℝ) ^ 5 * p ^ (k - 4)) ≤ (k : ℝ) ^ 5 * p ^ k := by
            rw [hsplit]
            have : (1 / 16 : ℝ) * ((k : ℝ) ^ 5 * p ^ (k - 4)) =
                (k : ℝ) ^ 5 * ((1 / 16 : ℝ) * p ^ (k - 4)) := by ring
            rw [this]
            gcongr
          linarith
        · -- `3 ≤ s` and `2 * s < k`
          have hexp5 : (2 * s + 1) * k ≤ 5 * ((s - 1) * k - s ^ 2) := by
            have hmain : (2 * s + 1) * k + 5 * s ^ 2 ≤ 5 * ((s - 1) * k) := by
              by_cases hs9 : s ≤ 9
              · cases s with
                | zero => omega
                | succ r =>
                  simp only [Nat.add_sub_cancel]
                  have hr2 : 2 ≤ r := by omega
                  have hr8 : r ≤ 8 := by omega
                  nlinarith
              · cases s with
                | zero => omega
                | succ r =>
                  simp only [Nat.add_sub_cancel]
                  have hr9 : 9 ≤ r := by omega
                  have hk_ge : 2 * (r + 1) + 1 ≤ k := by omega
                  have hstep : (3 * r - 3) * (2 * (r + 1) + 1) ≤ (3 * r - 3) * k :=
                    Nat.mul_le_mul_left _ hk_ge
                  zify [show 3 ≤ 3 * r by omega] at hstep ⊢
                  nlinarith
            have h5_sub : 5 * ((s - 1) * k - s ^ 2) = 5 * ((s - 1) * k) - 5 * s ^ 2 := by
              zify [hs2_le, show 5 * s ^ 2 ≤ 5 * ((s - 1) * k) by omega]
              ring
            omega
          set X : ℝ := (k : ℝ) ^ (2 * s + 1) * p ^ ((s - 1) * k - s ^ 2)
          set Y : ℝ := (k : ℝ) ^ 5 * p ^ k
          have hX0 : 0 ≤ X := by positivity
          have hY0 : 0 ≤ Y := by positivity
          have hY1 : Y ≤ 1 := le_trans hpk (min_le_left _ _)
          have hYeps : Y ≤ ε := by
            have := le_trans hpk (min_le_right _ _)
            linarith
          have hX5 : X ^ 5 ≤ Y ^ 5 := by
            calc X ^ 5
                = ((k : ℝ) ^ 5) ^ (2 * s + 1) * p ^ (5 * ((s - 1) * k - s ^ 2)) := by
                    simp only [X]
                    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
                      mul_comm (2 * s + 1) 5, mul_comm _ 5]
              _ ≤ ((k : ℝ) ^ 5) ^ (2 * s + 1) * p ^ ((2 * s + 1) * k) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1.le hexp5)
                      (by positivity)
              _ = Y ^ (2 * s + 1) := by
                    simp only [Y]
                    rw [mul_pow, ← pow_mul p, mul_comm k (2 * s + 1)]
              _ ≤ Y ^ 5 := pow_le_pow_of_le_one hY0 hY1 (by omega)
          have hXY : X ≤ Y := le_of_pow_le_pow_left₀ (by omega : 5 ≠ 0) hY0 hX5
          exact hXY.trans hYeps
  have hmul :
      (k : ℝ) * ((Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t)) ≤
        (k : ℝ) * (ε * ((1 / (k : ℝ)) * p ^ k)) := by
    have hsplit : p ^ (s * t) = p ^ (s * t - k) * p ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkst_mul]
    calc (k : ℝ) * ((Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t))
        = ((k : ℝ) * (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t - k)) * p ^ k := by
            rw [hsplit]; ring
      _ ≤ ε * p ^ k := by gcongr
      _ = (k : ℝ) * (ε * ((1 / (k : ℝ)) * p ^ k)) := by field_simp
  exact le_of_mul_le_mul_left hmul hk_pos

/-- **Lemma `lem:comp_estimate`** (`listpack.tex:803-847`):
if `0 ≤ p k < 1` and `k ^ 5 * (p k) ^ k → 0` as `k → ∞`, then uniformly over all
`2 ≤ s ≤ t ≤ k` with `s + t ≥ k`, `C(k, s) * C(k, t) * (p k) ^ (s * t) = o((1 / k) * (p k) ^ k)`. -/
theorem lem_comp_estimate {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k < 1)
    (hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 5 * (p k) ^ k) atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ∀ s t : ℕ, 2 ≤ s → s ≤ t → t ≤ k → k ≤ s + t →
        (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * (p k) ^ (s * t) ≤
          ε * ((1 / (k : ℝ)) * (p k) ^ k) := by
  intro ε hε
  have hev_pk := eventually_le_of_tendsto_zero
    (fun k ↦ mul_nonneg (by positivity) (pow_nonneg (hp0 k) k))
    hlim (lt_min zero_lt_one (by positivity : 0 < ε / 16))
  have hev_half := eventually_le_of_tendsto_zero (fun _ ↦ by positivity)
    tendsto_mul_half_pow_div_ten (lt_min zero_lt_one hε)
  filter_upwards [eventually_ge_atTop 256, eventually_four_pow_seven_le hε, hev_half, hev_pk] with
    k hk256 hk4 hk2 hpk s t hs2 hst htk hkst
  exact lem_comp_estimate_quantitative (hp0 k) (hp1 k) hε hk256 hk4 hk2 hpk hs2 hst htk hkst

end CombinatorialEstimate

section PermanentUpperBound

private lemma permanent_eq_zero_subset_bad_submatrices {Ω : Type*} {k : ℕ}
    {A : Ω → Matrix (Fin k) (Fin k) ℕ} (hbin : ∀ ω i j, A ω i j = 0 ∨ A ω i j = 1) :
    {ω | (A ω).permanent = 0} ⊆
      ⋃ t ∈ Finset.Icc 1 k,
        ⋃ ST ∈ (Finset.univ.powersetCard (k + 1 - t) ×ˢ Finset.univ.powersetCard t),
          {ω | ∀ i ∈ ST.1, ∀ j ∈ ST.2, A ω i j = 0} := by
  intro ω hperm
  have hnot : ¬ HasOneTransversal (A ω) := by
    rw [hasOneTransversal_iff_permanent_ne_zero (hbin ω)]
    exact not_not.mpr hperm
  obtain ⟨S, T, hcard, hzero⟩ :=
    (not_hasOneTransversal_iff_exists_zero_submatrix (hbin ω)).mp hnot
  simp only [Fintype.card_fin] at hcard
  have hS_le : S.card ≤ k := by simpa using Finset.card_le_univ S
  have hT_ge : k + 1 - S.card ≤ T.card := by omega
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hT_ge
  have hT'_le : T'.card ≤ k := by simpa using Finset.card_le_univ T'
  have hT'_ge1 : 1 ≤ T'.card := by omega
  have hS_eq : S.card = k + 1 - T'.card := by omega
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, Finset.mem_product,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨T'.card, ⟨hT'_ge1, hT'_le⟩, (S, T'), ⟨hS_eq, rfl⟩, ?_⟩
  intro i hi j hj
  exact hzero i hi j (hT'sub hj)

/-- Quantitative finite-`k` upper bound on `P(per(A) = 0)` under submatrix upper bounds
`P(A|_{S × T} = 0) ≤ p ^ (#S * #T)` for `#S + #T = k + 1`. -/
theorem perm_zero_prob_upper_quantitative
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {A : Ω → Matrix (Fin k) (Fin k) ℕ}
    (hbin : ∀ ω i j, A ω i j = 0 ∨ A ω i j = 1)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hε : 0 < ε)
    (hk256 : 256 ≤ k) (hk4 : (4 : ℝ) ^ 7 ≤ ε * (k : ℝ) ^ 2)
    (hk2 : (k : ℝ) * (1 / 2 : ℝ) ^ (k / 10) ≤ min 1 ε)
    (hpk : (k : ℝ) ^ 5 * p ^ k ≤ min 1 (ε / 16))
    (hsub : ∀ (S T : Finset (Fin k)), S.card + T.card = k + 1 →
      P.real {ω | ∀ i ∈ S, ∀ j ∈ T, A ω i j = 0} ≤ p ^ (S.card * T.card)) :
    P.real {ω | (A ω).permanent = 0} ≤ (2 * (k : ℝ) + ε) * p ^ k := by
  have h1 : P.real {ω | (A ω).permanent = 0} ≤
      ∑ t ∈ Finset.Icc 1 k,
        (Nat.choose k (k + 1 - t) : ℝ) * (Nat.choose k t : ℝ) * p ^ ((k + 1 - t) * t) := by
    calc P.real {ω | (A ω).permanent = 0}
        ≤ P.real (⋃ t ∈ Finset.Icc 1 k,
            ⋃ ST ∈ (Finset.univ.powersetCard (k + 1 - t) ×ˢ Finset.univ.powersetCard t),
              {ω | ∀ i ∈ ST.1, ∀ j ∈ ST.2, A ω i j = 0}) :=
          measureReal_mono (permanent_eq_zero_subset_bad_submatrices hbin) (measure_ne_top P _)
      _ ≤ ∑ t ∈ Finset.Icc 1 k,
            P.real (⋃ ST ∈ (Finset.univ.powersetCard (k + 1 - t) ×ˢ Finset.univ.powersetCard t),
              {ω | ∀ i ∈ ST.1, ∀ j ∈ ST.2, A ω i j = 0}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 k,
            ∑ ST ∈ (Finset.univ.powersetCard (k + 1 - t) ×ˢ Finset.univ.powersetCard t),
              P.real {ω | ∀ i ∈ ST.1, ∀ j ∈ ST.2, A ω i j = 0} :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 k,
            ∑ _ST ∈ (Finset.univ.powersetCard (k + 1 - t) ×ˢ Finset.univ.powersetCard t),
              p ^ ((k + 1 - t) * t) := by
          refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun ST hST ↦ ?_
          simp only [Finset.mem_Icc] at ht
          simp only [Finset.mem_product, Finset.mem_powersetCard] at hST
          have hcard : ST.1.card + ST.2.card = k + 1 := by omega
          have hbound := hsub ST.1 ST.2 hcard
          rwa [hST.1.2, hST.2.2] at hbound
      _ = ∑ t ∈ Finset.Icc 1 k,
            (Nat.choose k (k + 1 - t) : ℝ) * (Nat.choose k t : ℝ) * p ^ ((k + 1 - t) * t) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_powersetCard,
            Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          push_cast
          rfl
  refine h1.trans ?_
  have hIcc_split : Finset.Icc 1 k = insert 1 (insert k (Finset.Icc 2 (k - 1))) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_notmem : 1 ∉ insert k (Finset.Icc 2 (k - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hk_notmem : k ∉ Finset.Icc 2 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc_split, Finset.sum_insert h1_notmem, Finset.sum_insert hk_notmem]
  have ht1 :
      (Nat.choose k (k + 1 - 1) : ℝ) * (Nat.choose k 1 : ℝ) * p ^ ((k + 1 - 1) * 1) =
        (k : ℝ) * p ^ k := by
    simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_one_right,
      mul_one]
  have htk :
      (Nat.choose k (k + 1 - k) : ℝ) * (Nat.choose k k : ℝ) * p ^ ((k + 1 - k) * k) =
        (k : ℝ) * p ^ k := by
    have hsub1 : k + 1 - k = 1 := by omega
    rw [hsub1]
    simp only [Nat.choose_one_right, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
  rw [ht1, htk]
  have hmid :
      ∑ t ∈ Finset.Icc 2 (k - 1),
        (Nat.choose k (k + 1 - t) : ℝ) * (Nat.choose k t : ℝ) * p ^ ((k + 1 - t) * t) ≤
        ε * p ^ k := by
    have hterm : ∀ t ∈ Finset.Icc 2 (k - 1),
        (Nat.choose k (k + 1 - t) : ℝ) * (Nat.choose k t : ℝ) * p ^ ((k + 1 - t) * t) ≤
          ε * ((1 / (k : ℝ)) * p ^ k) := by
      intro t ht
      simp only [Finset.mem_Icc] at ht
      set s := k + 1 - t
      rcases le_total s t with hst | hts
      · exact lem_comp_estimate_quantitative hp0 hp1 hε hk256 hk4 hk2 hpk
          (by omega) hst (by omega) (by omega)
      · have hcomm :
            (Nat.choose k s : ℝ) * (Nat.choose k t : ℝ) * p ^ (s * t) =
              (Nat.choose k t : ℝ) * (Nat.choose k s : ℝ) * p ^ (t * s) := by
          rw [mul_comm s t]; ring
        rw [hcomm]
        exact lem_comp_estimate_quantitative hp0 hp1 hε hk256 hk4 hk2 hpk
          (by omega) hts (by omega) (by omega)
    calc ∑ t ∈ Finset.Icc 2 (k - 1),
            (Nat.choose k (k + 1 - t) : ℝ) * (Nat.choose k t : ℝ) * p ^ ((k + 1 - t) * t)
        ≤ ∑ _t ∈ Finset.Icc 2 (k - 1), (ε * ((1 / (k : ℝ)) * p ^ k)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 (k - 1)).card : ℝ) * (ε * ((1 / (k : ℝ)) * p ^ k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (ε * ((1 / (k : ℝ)) * p ^ k)) := by
          gcongr
          have hcard : (Finset.Icc 2 (k - 1)).card ≤ k := by
            rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = ε * p ^ k := by
          have hk_ne : (k : ℝ) ≠ 0 := by positivity
          field_simp
  linarith

/-- Convenient uniform finite-`k` specialization (`ε = 1`): for all `k ≥ 256` and `0 ≤ p < 1`
with `k ^ 5 * p ^ k ≤ 1 / 16`, any binary random `k × k` matrix whose `(k + 1)`-sized submatrices
satisfy `P(A|_{S × T} = 0) ≤ p ^ (#S * #T)` has `P(per(A) = 0) ≤ 3 * k * p ^ k`. -/
theorem perm_zero_prob_upper_of_le_one_div_sixteen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {A : Ω → Matrix (Fin k) (Fin k) ℕ}
    (hbin : ∀ ω i j, A ω i j = 0 ∨ A ω i j = 1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hk : 256 ≤ k) (hpk : (k : ℝ) ^ 5 * p ^ k ≤ 1 / 16)
    (hsub : ∀ (S T : Finset (Fin k)), S.card + T.card = k + 1 →
      P.real {ω | ∀ i ∈ S, ∀ j ∈ T, A ω i j = 0} ≤ p ^ (S.card * T.card)) :
    P.real {ω | (A ω).permanent = 0} ≤ 3 * (k : ℝ) * p ^ k := by
  have hk4 : (4 : ℝ) ^ 7 ≤ 1 * (k : ℝ) ^ 2 := by
    have hk' : (256 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hk2 : (k : ℝ) * (1 / 2 : ℝ) ^ (k / 10) ≤ min 1 (1 : ℝ) := by
    rw [min_self]
    set m := k / 10
    have hm25 : 25 ≤ m := by omega
    have hsq : ((m : ℝ) ^ 2) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast nat_sq_le_two_pow m (by omega)
    have hk_le : (k : ℝ) ≤ 15 * (m : ℝ) := by
      exact_mod_cast (show k ≤ 15 * m by omega)
    have h15 : 15 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm' : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm25
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one h2pos]
    exact hk_le.trans (h15.trans hsq)
  have hpk' : (k : ℝ) ^ 5 * p ^ k ≤ min 1 ((1 : ℝ) / 16) := by
    rw [min_eq_right (by norm_num)]
    exact hpk
  have hbound :=
    perm_zero_prob_upper_quantitative (P := P) hbin hp0 hp1 zero_lt_one hk hk4 hk2 hpk' hsub
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hpk0 : 0 ≤ p ^ k := by positivity
  nlinarith

/-- Asymptotic upper bound for `P(per(A) = 0)` under submatrix upper bounds
`P(A|_{S × T} = 0) ≤ (p k) ^ (#S * #T)` (`listpack.tex:851-860`, `877-879`). -/
theorem perm_zero_prob_upper_of_submatrix_negcorr
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (A : ∀ k, Ω k → Matrix (Fin k) (Fin k) ℕ)
    (hbin : ∀ k ω i j, A k ω i j = 0 ∨ A k ω i j = 1)
    {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k < 1)
    (hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 5 * (p k) ^ k) atTop (nhds 0))
    (hsub : ∀ k (S T : Finset (Fin k)), S.card + T.card = k + 1 →
      (P k).real {ω | ∀ i ∈ S, ∀ j ∈ T, A k ω i j = 0} ≤ (p k) ^ (S.card * T.card)) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      (P k).real {ω | (A k ω).permanent = 0} ≤ (1 + ε) * (2 * (k : ℝ) * (p k) ^ k) := by
  intro ε hε
  have hev_pk := eventually_le_of_tendsto_zero
    (fun k ↦ mul_nonneg (by positivity) (pow_nonneg (hp0 k) k))
    hlim (lt_min zero_lt_one (by positivity : 0 < ε / 16))
  have hev_half := eventually_le_of_tendsto_zero (fun _ ↦ by positivity)
    tendsto_mul_half_pow_div_ten (lt_min zero_lt_one hε)
  filter_upwards [eventually_ge_atTop 256, eventually_four_pow_seven_le hε, hev_half, hev_pk] with
    k hk256 hk4 hk2 hpk
  have hbound := perm_zero_prob_upper_quantitative (P := P k) (hbin k) (hp0 k) (hp1 k) hε
    hk256 hk4 hk2 hpk (hsub k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hpk0 : 0 ≤ (p k) ^ k := pow_nonneg (hp0 k) k
  have hcoef : 2 * (k : ℝ) + ε ≤ (1 + ε) * (2 * (k : ℝ)) := by nlinarith
  calc (P k).real {ω | (A k ω).permanent = 0}
      ≤ (2 * (k : ℝ) + ε) * (p k) ^ k := hbound
    _ ≤ (1 + ε) * (2 * (k : ℝ)) * (p k) ^ k := mul_le_mul_of_nonneg_right hcoef hpk0
    _ = (1 + ε) * (2 * (k : ℝ) * (p k) ^ k) := by ring

/-- **Remark (`listpack.tex:877-879`)**:
the upper bound `P(per(A) = 0) ≤ (1 + ε) * 2 * k * (p k) ^ k` holds whenever for each choice of
rows `S` and columns `T` with `#S + #T = k + 1`, the entries of the induced submatrix `A_{S × T}`
are negatively correlated (`IsNegativelyCorrelatedBool`) with zero-marginal probabilities
`≤ p k`. -/
theorem perm_zero_prob_upper_of_isNegativelyCorrelatedBool
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (A : ∀ k, Ω k → Matrix (Fin k) (Fin k) ℕ)
    (hbin : ∀ k ω i j, A k ω i j = 0 ∨ A k ω i j = 1)
    {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k < 1)
    (hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 5 * (p k) ^ k) atTop (nhds 0))
    (hmarg : ∀ k i j, (P k).real {ω | A k ω i j = 0} ≤ p k)
    (hnc : ∀ k (S T : Finset (Fin k)), S.card + T.card = k + 1 →
      IsNegativelyCorrelatedBool (P k)
        (fun e : (S ×ˢ T : Finset (Fin k × Fin k)) ↦ fun ω ↦ (A k ω e.1.1 e.1.2 : ℝ))) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      (P k).real {ω | (A k ω).permanent = 0} ≤ (1 + ε) * (2 * (k : ℝ) * (p k) ^ k) := by
  refine perm_zero_prob_upper_of_submatrix_negcorr P A hbin hp0 hp1 hlim ?_
  intro k S T hcard
  have h0 := (hnc k S T hcard).measureReal_all_eq_zero_le Finset.univ
  have hset : {ω | ∀ i ∈ S, ∀ j ∈ T, A k ω i j = 0} =
      {ω | ∀ e ∈ (Finset.univ : Finset (S ×ˢ T)), (A k ω e.1.1 e.1.2 : ℝ) = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left, Subtype.forall,
      Finset.mem_product, Prod.forall, Nat.cast_eq_zero]
    exact ⟨fun h i j hij ↦ h i hij.1 j hij.2, fun h i hi j hj ↦ h i j ⟨hi, hj⟩⟩
  rw [hset]
  calc (P k).real {ω | ∀ e ∈ (Finset.univ : Finset (S ×ˢ T)), (A k ω e.1.1 e.1.2 : ℝ) = 0}
      ≤ ∏ e ∈ (Finset.univ : Finset (S ×ˢ T)),
          (P k).real {ω | (A k ω e.1.1 e.1.2 : ℝ) = 0} := h0
    _ ≤ ∏ _e ∈ (Finset.univ : Finset (S ×ˢ T)), p k := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun e _ ↦ ?_
        have hcast : {ω | (A k ω e.1.1 e.1.2 : ℝ) = 0} = {ω | A k ω e.1.1 e.1.2 = 0} := by
          ext ω; simp
        rw [hcast]
        exact hmarg k e.1.1 e.1.2
    _ = (p k) ^ (S.card * T.card) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_product]

end PermanentUpperBound

section PermanentLowerBoundAndBernoulli

private lemma bonferroni_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] :
    ∀ {n : ℕ} (E : Fin n → Set Ω), (∀ i, MeasurableSet (E i)) →
      (∑ i : Fin n, P.real (E i)) -
        ∑ i : Fin n, ∑ j : Fin n, (if i < j then P.real (E i ∩ E j) else 0) ≤
        P.real (⋃ i : Fin n, E i)
  | 0, _, _ => by simp
  | n + 1, E, hE => by
    let E' : Fin n → Set Ω := fun i ↦ E i.castSucc
    have hE' : ∀ i : Fin n, MeasurableSet (E' i) := fun i ↦ hE i.castSucc
    have ih := bonferroni_lower (P := P) E' hE'
    set U : Set Ω := ⋃ i : Fin n, E' i
    set A : Set Ω := E (Fin.last n)
    have hU : MeasurableSet U := MeasurableSet.iUnion hE'
    have hA : MeasurableSet A := hE (Fin.last n)
    have hunion_eq : (⋃ i : Fin (n + 1), E i) = U ∪ A := by
      ext ω
      simp only [U, A, E', Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · intro h; exact Or.inr h
        · intro j h; exact Or.inl ⟨j, h⟩
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last n, h⟩
    have hadd := measureReal_union_add_inter (μ := P) (s := U) (t := A) hA
      (measure_ne_top P U) (measure_ne_top P A)
    have hinter_le : P.real (U ∩ A) ≤ ∑ i : Fin n, P.real (E' i ∩ A) := by
      have hrew : U ∩ A = ⋃ i : Fin n, (E' i ∩ A) := by
        ext ω; simp [U]
      rw [hrew]
      simpa using measureReal_biUnion_finset_le (μ := P) Finset.univ (fun i : Fin n ↦ E' i ∩ A)
    have hsum1 : ∑ i : Fin (n + 1), P.real (E i) = (∑ i : Fin n, P.real (E' i)) + P.real A :=
      Fin.sum_univ_castSucc fun i ↦ P.real (E i)
    have hsum2 :
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (if i < j then P.real (E i ∩ E j) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, (if i < j then P.real (E' i ∩ E' j) else 0)) +
            ∑ i : Fin n, P.real (E' i ∩ A) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ∑ j : Fin (n + 1),
          (if Fin.last n < j then P.real (E (Fin.last n) ∩ E j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ Fin.last n < j := not_lt.mpr (Fin.le_last j)
        simp [hnot]
      rw [hlast, add_zero]
      have hstep : ∀ i : Fin n,
          ∑ j : Fin (n + 1), (if i.castSucc < j then P.real (E i.castSucc ∩ E j) else 0) =
            (∑ j : Fin n, if i < j then P.real (E' i ∩ E' j) else 0) + P.real (E' i ∩ A) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
        simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff, E', A]
      simp_rw [hstep, Finset.sum_add_distrib]
    rw [hunion_eq, hsum1, hsum2]
    linarith

private lemma permanent_eq_zero_of_zero_row {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    (r : Fin k) (hr : ∀ j : Fin k, A r j = 0) : A.permanent = 0 := by
  rw [Matrix.permanent]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm r)) ?_
  simpa using hr (σ.symm r)

private lemma permanent_eq_zero_of_zero_col {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    (c : Fin k) (hc : ∀ i : Fin k, A i c = 0) : A.permanent = 0 := by
  rw [Matrix.permanent]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  exact Finset.prod_eq_zero (Finset.mem_univ c) (hc (σ c))

private lemma perm_zero_prob_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hk : 1 ≤ k) {A : Ω → Matrix (Fin k) (Fin k) ℕ}
    (hmeas : ∀ i j, MeasurableSet {ω | A ω i j = 0})
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hind : ∀ S : Finset (Fin k × Fin k),
      P.real {ω | ∀ e ∈ S, A ω e.1 e.2 = 0} = p ^ S.card) :
    2 * (k : ℝ) * p ^ k - 3 * (k : ℝ) ^ 2 * p ^ (2 * k - 1) ≤
      P.real {ω | (A ω).permanent = 0} := by
  let R : Fin k → Set Ω := fun r ↦ {ω | ∀ j : Fin k, A ω r j = 0}
  let C : Fin k → Set Ω := fun c ↦ {ω | ∀ r : Fin k, A ω r c = 0}
  let E : Fin (k + k) → Set Ω := fun x ↦ Sum.elim R C (finSumFinEquiv.symm x)
  have hR_meas : ∀ r : Fin k, MeasurableSet (R r) := by
    intro r
    have : R r = ⋂ j : Fin k, {ω | A ω r j = 0} := by ext ω; simp [R]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ hmeas r j
  have hC_meas : ∀ c : Fin k, MeasurableSet (C c) := by
    intro c
    have : C c = ⋂ r : Fin k, {ω | A ω r c = 0} := by ext ω; simp [C]
    rw [this]
    exact MeasurableSet.iInter fun r ↦ hmeas r c
  have hE_meas : ∀ x : Fin (k + k), MeasurableSet (E x) := by
    intro x
    cases hx : finSumFinEquiv.symm x with
    | inl r => simp [E, hx, hR_meas r]
    | inr c => simp [E, hx, hC_meas c]
  have hsub_perm : (⋃ x : Fin (k + k), E x) ⊆ {ω | (A ω).permanent = 0} := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨x, hx⟩ := hω
    cases hfx : finSumFinEquiv.symm x with
    | inl r =>
      simp only [E, hfx, Sum.elim_inl] at hx
      exact permanent_eq_zero_of_zero_row r hx
    | inr c =>
      simp only [E, hfx, Sum.elim_inr] at hx
      exact permanent_eq_zero_of_zero_col c hx
  have hR_prob : ∀ r : Fin k, P.real (R r) = p ^ k := by
    intro r
    have hset : R r = {ω | ∀ e ∈ ({r} ×ˢ (Finset.univ : Finset (Fin k))), A ω e.1 e.2 = 0} := by
      ext ω; simp [R]
    rw [hset, hind, Finset.card_product, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin, one_mul]
  have hC_prob : ∀ c : Fin k, P.real (C c) = p ^ k := by
    intro c
    have hset : C c = {ω | ∀ e ∈ ((Finset.univ : Finset (Fin k)) ×ˢ {c}), A ω e.1 e.2 = 0} := by
      ext ω; simp [C]
    rw [hset, hind, Finset.card_product, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin, mul_one]
  have hRR_prob : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → P.real (R r₁ ∩ R r₂) = p ^ (2 * k) := by
    intro r₁ r₂ hne
    have hset : R r₁ ∩ R r₂ =
        {ω | ∀ e ∈ ({r₁, r₂} ×ˢ (Finset.univ : Finset (Fin k))), A ω e.1 e.2 = 0} := by
      ext ω
      simp only [R, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, and_true, Prod.forall]
      constructor
      · rintro ⟨h1, h2⟩ r j (rfl | rfl)
        · exact h1 j
        · exact h2 j
      · intro h
        exact ⟨fun j ↦ h r₁ j (Or.inl rfl), fun j ↦ h r₂ j (Or.inr rfl)⟩
    rw [hset, hind, Finset.card_product, Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]
  have hCC_prob : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → P.real (C c₁ ∩ C c₂) = p ^ (2 * k) := by
    intro c₁ c₂ hne
    have hset : C c₁ ∩ C c₂ =
        {ω | ∀ e ∈ ((Finset.univ : Finset (Fin k)) ×ˢ {c₁, c₂}), A ω e.1 e.2 = 0} := by
      ext ω
      simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, true_and, Prod.forall]
      constructor
      · rintro ⟨h1, h2⟩ r c (rfl | rfl)
        · exact h1 r
        · exact h2 r
      · intro h
        exact ⟨fun r ↦ h r c₁ (Or.inl rfl), fun r ↦ h r c₂ (Or.inr rfl)⟩
    rw [hset, hind, Finset.card_product, Finset.card_pair hne, Finset.card_univ, Fintype.card_fin,
      mul_comm]
  have hRC_prob : ∀ r c : Fin k, P.real (R r ∩ C c) = p ^ (2 * k - 1) := by
    intro r c
    let S : Finset (Fin k × Fin k) :=
      ({r} ×ˢ (Finset.univ : Finset (Fin k))) ∪ ((Finset.univ : Finset (Fin k)) ×ˢ {c})
    have hset : R r ∩ C c = {ω | ∀ e ∈ S, A ω e.1 e.2 = 0} := by
      ext ω
      simp only [R, C, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true, true_and, Prod.forall]
      constructor
      · rintro ⟨h1, h2⟩ i j (rfl | rfl)
        · exact h1 j
        · exact h2 i
      · intro h
        exact ⟨fun j ↦ h r j (Or.inl rfl), fun i ↦ h i c (Or.inr rfl)⟩
    have hinter :
        (({r} ×ˢ (Finset.univ : Finset (Fin k))) ∩ ((Finset.univ : Finset (Fin k)) ×ˢ {c})) =
          {(r, c)} := by
      ext ⟨i, j⟩
      simp [eq_comm]
    have hScard : S.card = 2 * k - 1 := by
      have hu := Finset.card_union_add_card_inter
        ({r} ×ˢ (Finset.univ : Finset (Fin k))) ((Finset.univ : Finset (Fin k)) ×ˢ {c})
      rw [hinter, Finset.card_singleton, Finset.card_product, Finset.card_product,
        Finset.card_singleton, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hu
      change S.card + 1 = 1 * k + k * 1 at hu
      omega
    rw [hset, hind, hScard]
  have hsum1 : ∑ x : Fin (k + k), P.real (E x) = 2 * (k : ℝ) * p ^ k := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp only [Fintype.sum_sum_type, E, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      hR_prob, hC_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hp_mono : p ^ (2 * k) ≤ p ^ (2 * k - 1) :=
    pow_le_pow_of_le_one hp0 hp1.le (by omega)
  have hsum2 :
      ∑ x : Fin (k + k), ∑ y : Fin (k + k), (if x < y then P.real (E x ∩ E y) else 0) ≤
        3 * (k : ℝ) ^ 2 * p ^ (2 * k - 1) := by
    let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, E, e, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
    change (∑ r₁ : Fin k, ∑ r₂ : Fin k,
          (if e (Sum.inl r₁) < e (Sum.inl r₂) then P.real (R r₁ ∩ R r₂) else 0) +
        ∑ c : Fin k, ∑ r : Fin k,
          (if e (Sum.inr c) < e (Sum.inl r) then P.real (C c ∩ R r) else 0)) +
      (∑ r : Fin k, ∑ c : Fin k,
          (if e (Sum.inl r) < e (Sum.inr c) then P.real (R r ∩ C c) else 0) +
        ∑ c₁ : Fin k, ∑ c₂ : Fin k,
          (if e (Sum.inr c₁) < e (Sum.inr c₂) then P.real (C c₁ ∩ C c₂) else 0)) ≤ _
    have hRR_le :
        ∑ r₁ : Fin k, ∑ r₂ : Fin k,
          (if e (Sum.inl r₁) < e (Sum.inl r₂) then
            P.real (R r₁ ∩ R r₂) else 0) ≤ (k : ℝ) ^ 2 * p ^ (2 * k - 1) := by
      calc ∑ r₁ : Fin k, ∑ r₂ : Fin k,
              (if e (Sum.inl r₁) < e (Sum.inl r₂) then
                P.real (R r₁ ∩ R r₂) else 0)
          ≤ ∑ _r₁ : Fin k, ∑ _r₂ : Fin k, p ^ (2 * k - 1) := by
            refine Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦ ?_
            split_ifs with hlt
            · have hne : r₁ ≠ r₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
              rw [hRR_prob r₁ r₂ hne]
              exact hp_mono
            · positivity
        _ = (k : ℝ) ^ 2 * p ^ (2 * k - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hCC_le :
        ∑ c₁ : Fin k, ∑ c₂ : Fin k,
          (if e (Sum.inr c₁) < e (Sum.inr c₂) then
            P.real (C c₁ ∩ C c₂) else 0) ≤ (k : ℝ) ^ 2 * p ^ (2 * k - 1) := by
      calc ∑ c₁ : Fin k, ∑ c₂ : Fin k,
              (if e (Sum.inr c₁) < e (Sum.inr c₂) then
                P.real (C c₁ ∩ C c₂) else 0)
          ≤ ∑ _c₁ : Fin k, ∑ _c₂ : Fin k, p ^ (2 * k - 1) := by
            refine Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦ ?_
            split_ifs with hlt
            · have hne : c₁ ≠ c₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
              rw [hCC_prob c₁ c₂ hne]
              exact hp_mono
            · positivity
        _ = (k : ℝ) ^ 2 * p ^ (2 * k - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hRC_le :
        ∑ r : Fin k, ∑ c : Fin k,
          (if e (Sum.inl r) < e (Sum.inr c) then
            P.real (R r ∩ C c) else 0) ≤ (k : ℝ) ^ 2 * p ^ (2 * k - 1) := by
      calc ∑ r : Fin k, ∑ c : Fin k,
              (if e (Sum.inl r) < e (Sum.inr c) then
                P.real (R r ∩ C c) else 0)
          ≤ ∑ _r : Fin k, ∑ _c : Fin k, p ^ (2 * k - 1) := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
            split_ifs
            · rw [hRC_prob r c]
            · positivity
        _ = (k : ℝ) ^ 2 * p ^ (2 * k - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hCR_zero :
        ∑ c : Fin k, ∑ r : Fin k,
          (if e (Sum.inr c) < e (Sum.inl r) then
            P.real (C c ∩ R r) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : ¬ e (Sum.inr c) < e (Sum.inl r) := by
        simp only [e, Fin.lt_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          Fin.val_natAdd, Fin.val_castAdd]
        omega
      simp [hnot]
    linarith
  have hbonf := bonferroni_lower (P := P) E hE_meas
  have hmono : P.real (⋃ x : Fin (k + k), E x) ≤ P.real {ω | (A ω).permanent = 0} :=
    measureReal_mono hsub_perm
  linarith

/-- Sufficient criterion from **Theorem `thr:Permenant_BernoulliDistributedMatrix`**
(`listpack.tex:794`): if `0 ≤ p k` and `p k ≤ 1 - (5 * log k + ω k) / k` eventually with
`ω k → ∞`, then `k ^ 5 * (p k) ^ k → 0`. -/
theorem tendsto_pow_five_mul_pow_of_le_one_sub_log
    {p ω : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hω : Tendsto ω atTop atTop)
    (hp : ∀ᶠ k : ℕ in atTop, p k ≤ 1 - (5 * Real.log (k : ℝ) + ω k) / (k : ℝ)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 5 * (p k) ^ k) atTop (nhds 0) := by
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-ω k)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hω)
  refine squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (by positivity)
    (pow_nonneg (hp0 k) k)) ?_ hexp
  filter_upwards [eventually_ge_atTop 1, hp] with k hk hpk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hle_exp : p k ≤ Real.exp (-(5 * Real.log (k : ℝ) + ω k) / (k : ℝ)) := by
    have h1 := Real.add_one_le_exp (-(5 * Real.log (k : ℝ) + ω k) / (k : ℝ))
    have hneg : -(5 * Real.log (k : ℝ) + ω k) / (k : ℝ) =
        -((5 * Real.log (k : ℝ) + ω k) / (k : ℝ)) := neg_div _ _
    linarith
  have hpow : (p k) ^ k ≤ Real.exp (-(5 * Real.log (k : ℝ) + ω k)) := by
    calc (p k) ^ k
        ≤ (Real.exp (-(5 * Real.log (k : ℝ) + ω k) / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (hp0 k) hle_exp k
      _ = Real.exp ((k : ℝ) * (-(5 * Real.log (k : ℝ) + ω k) / (k : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-(5 * Real.log (k : ℝ) + ω k)) := by
          congr 1
          field_simp
  have hk5 : (k : ℝ) ^ 5 = Real.exp (5 * Real.log (k : ℝ)) := by
    rw [show (5 : ℝ) * Real.log (k : ℝ) = ((5 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hk_pos]
  calc (k : ℝ) ^ 5 * (p k) ^ k
      ≤ (k : ℝ) ^ 5 * Real.exp (-(5 * Real.log (k : ℝ) + ω k)) := by gcongr
    _ = Real.exp (5 * Real.log (k : ℝ)) * Real.exp (-(5 * Real.log (k : ℝ) + ω k)) := by rw [hk5]
    _ = Real.exp (-ω k) := by rw [← Real.exp_add]; congr 1; ring

/-- Constant-`p` criterion: for any fixed `0 ≤ p < 1`, `k ^ 5 * p ^ k → 0` as `k → ∞`. -/
theorem tendsto_pow_five_mul_const_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 5 * p ^ k) atTop (nhds 0) := by
  let ω : ℕ → ℝ := fun k ↦ (1 - p) * (k : ℝ) - 5 * Real.log (k : ℝ)
  have hω : Tendsto ω atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hlog_le : ∀ k : ℕ, 1 ≤ k → 5 * Real.log (k : ℝ) ≤ (1 - p) / 2 * (k : ℝ) +
        5 * (Real.log (10 / (1 - p))) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hratio : 0 < (1 - p) / 10 * (k : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hratio
      have h2 : Real.log ((1 - p) / 10 * (k : ℝ)) =
          Real.log (k : ℝ) - Real.log (10 / (1 - p)) := by
        rw [Real.log_mul (by positivity) hk_pos.ne', Real.log_div (by norm_num) h1p.ne',
          Real.log_div h1p.ne' (by norm_num)]
        ring
      linarith
    set N := Nat.ceil (2 * (b + 5 * Real.log (10 / (1 - p))) / (1 - p))
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    have hle := hlog_le k (by omega)
    have hce : 2 * (b + 5 * Real.log (10 / (1 - p))) / (1 - p) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : N ≤ k))
    have hmul : 2 * (b + 5 * Real.log (10 / (1 - p))) ≤ (k : ℝ) * (1 - p) :=
      (div_le_iff₀ h1p).mp hce
    simp only [ω]
    linarith
  refine tendsto_pow_five_mul_pow_of_le_one_sub_log (fun _ ↦ hp0) hω ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  simp only [ω]
  have : 1 - (5 * Real.log (k : ℝ) + ((1 - p) * (k : ℝ) - 5 * Real.log (k : ℝ))) / (k : ℝ) = p := by
    field_simp; ring
  linarith

/-- **Theorem `thr:Permenant_BernoulliDistributedMatrix`** (`listpack.tex:789-795`, `851-865`):
for a sequence of `k × k` binary random matrices `A k` with independent entries each equal to `0`
with probability `p k` (where `0 ≤ p k < 1` and `k ^ 5 * (p k) ^ k → 0`), we have
`P(per(A k) = 0) = (1 + o(1)) * 2 * k * (p k) ^ k` as `k → ∞`. -/
theorem thr_Permenant_BernoulliDistributedMatrix
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (A : ∀ k, Ω k → Matrix (Fin k) (Fin k) ℕ)
    (hbin : ∀ k ω i j, A k ω i j = 0 ∨ A k ω i j = 1)
    (hmeas : ∀ k i j, MeasurableSet {ω | A k ω i j = 0})
    {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k < 1)
    (hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 5 * (p k) ^ k) atTop (nhds 0))
    (hind : ∀ k (S : Finset (Fin k × Fin k)),
      (P k).real {ω | ∀ e ∈ S, A k ω e.1 e.2 = 0} = (p k) ^ S.card) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      |(P k).real {ω | (A k ω).permanent = 0} - 2 * (k : ℝ) * (p k) ^ k| ≤
        ε * (2 * (k : ℝ) * (p k) ^ k) := by
  intro ε hε
  have hsub : ∀ k (S T : Finset (Fin k)), S.card + T.card = k + 1 →
      (P k).real {ω | ∀ i ∈ S, ∀ j ∈ T, A k ω i j = 0} ≤ (p k) ^ (S.card * T.card) := by
    intro k S T _
    have hset : {ω | ∀ i ∈ S, ∀ j ∈ T, A k ω i j = 0} =
        {ω | ∀ e ∈ S ×ˢ T, A k ω e.1 e.2 = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_product, Prod.forall]
      exact ⟨fun h i j hij ↦ h i hij.1 j hij.2, fun h i hi j hj ↦ h i j ⟨hi, hj⟩⟩
    rw [hset, hind k (S ×ˢ T), Finset.card_product]
  have hupper := perm_zero_prob_upper_of_submatrix_negcorr P A hbin hp0 hp1 hlim hsub ε hε
  have hlow_err : ∀ᶠ k : ℕ in atTop, (3 / 2 : ℝ) * (k : ℝ) * (p k) ^ (k - 1) ≤ ε := by
    have hlim1 := eventually_le_of_tendsto_zero
      (fun k ↦ mul_nonneg (by positivity) (pow_nonneg (hp0 k) k)) hlim (by positivity : 0 < ε / 3)
    have hlim2 := eventually_le_of_tendsto_zero (fun _ ↦ by positivity)
      tendsto_mul_half_pow_pred (by positivity : 0 < (2 / 3 : ℝ) * ε)
    filter_upwards [eventually_ge_atTop 1, hlim1, hlim2] with k hk h1 h2
    by_cases hph : p k ≤ 1 / 2
    · have hpow : (p k) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (hp0 k) hph _
      calc (3 / 2 : ℝ) * (k : ℝ) * (p k) ^ (k - 1)
          ≤ (3 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) := by nlinarith
        _ ≤ (3 / 2 : ℝ) * ((2 / 3 : ℝ) * ε) := by gcongr
        _ = ε := by ring
    · push Not at hph
      have hsplit : (p k) ^ k = (p k) * (p k) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 5 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ hk1 (by omega)
      have hmul : (1 / 2 : ℝ) * ((k : ℝ) * (p k) ^ (k - 1)) ≤ (k : ℝ) ^ 5 * (p k) ^ k := by
        calc (1 / 2 : ℝ) * ((k : ℝ) * (p k) ^ (k - 1))
            ≤ (p k) * ((k : ℝ) * (p k) ^ (k - 1)) := by gcongr
          _ = (k : ℝ) * (p k) ^ k := by rw [hsplit]; ring
          _ ≤ (k : ℝ) ^ 5 * (p k) ^ k := by gcongr
      linarith
  filter_upwards [eventually_ge_atTop 1, hupper, hlow_err] with k hk hup herr
  have hlow := perm_zero_prob_lower_bound (P := P k) hk (hmeas k) (hp0 k) (hp1 k) (hind k)
  have hfactor :
      3 * (k : ℝ) ^ 2 * (p k) ^ (2 * k - 1) =
        ((3 / 2 : ℝ) * (k : ℝ) * (p k) ^ (k - 1)) * (2 * (k : ℝ) * (p k) ^ k) := by
    have hexp : 2 * k - 1 = (k - 1) + k := by omega
    rw [hexp, pow_add]
    ring
  have hp0k : 0 ≤ p k := hp0 k
  have hmain_pos : 0 ≤ 2 * (k : ℝ) * (p k) ^ k := by positivity
  have hlow' : (1 - ε) * (2 * (k : ℝ) * (p k) ^ k) ≤ (P k).real {ω | (A k ω).permanent = 0} := by
    have hstep : 3 * (k : ℝ) ^ 2 * (p k) ^ (2 * k - 1) ≤ ε * (2 * (k : ℝ) * (p k) ^ k) := by
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right herr hmain_pos
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Constant-`p` specialization of **Theorem `thr:Permenant_BernoulliDistributedMatrix`**
(`listpack.tex:789-793`). -/
theorem thr_Permenant_BernoulliDistributedMatrix_const
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (A : ∀ k, Ω k → Matrix (Fin k) (Fin k) ℕ)
    (hbin : ∀ k ω i j, A k ω i j = 0 ∨ A k ω i j = 1)
    (hmeas : ∀ k i j, MeasurableSet {ω | A k ω i j = 0})
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hind : ∀ k (S : Finset (Fin k × Fin k)),
      (P k).real {ω | ∀ e ∈ S, A k ω e.1 e.2 = 0} = p ^ S.card) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      |(P k).real {ω | (A k ω).permanent = 0} - 2 * (k : ℝ) * p ^ k| ≤
        ε * (2 * (k : ℝ) * p ^ k) :=
  thr_Permenant_BernoulliDistributedMatrix P A hbin hmeas (fun _ ↦ hp0) (fun _ ↦ hp1)
    (tendsto_pow_five_mul_const_pow hp0 hp1) hind

end PermanentLowerBoundAndBernoulli

section EverettSteijn

private lemma card_filter_zero_submatrix (k : ℕ) (S : Finset (Fin k × Fin k)) :
    (Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
      ∀ e ∈ S, (M.map Fin.val) e.1 e.2 = 0).card = 2 ^ (k * k - S.card) := by
  classical
  let eEquiv : {M : Matrix (Fin k) (Fin k) (Fin 2) // ∀ e ∈ S, (M.map Fin.val) e.1 e.2 = 0} ≃
      ({e : Fin k × Fin k // e ∉ S} → Fin 2) :=
    { toFun := fun M e ↦ M.1 e.1.1 e.1.2
      invFun := fun f ↦
        ⟨Matrix.of fun i j ↦ if h : (i, j) ∈ S then 0 else f ⟨(i, j), h⟩, fun e he ↦ by
          simp [Matrix.map_apply, he]⟩
      left_inv := fun M ↦ by
        ext i j
        by_cases h : (i, j) ∈ S
        · have h0 := M.2 (i, j) h
          simp only [Matrix.map_apply, Fin.val_eq_zero_iff] at h0
          simp [h, h0]
        · simp [h]
      right_inv := fun f ↦ by
        ext ⟨⟨i, j⟩, hij⟩
        simp [hij] }
  have h1 : (Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
      ∀ e ∈ S, (M.map Fin.val) e.1 e.2 = 0).card =
      Fintype.card {M : Matrix (Fin k) (Fin k) (Fin 2) // ∀ e ∈ S, (M.map Fin.val) e.1 e.2 = 0} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr eEquiv, Fintype.card_fun, Fintype.card_fin]
  have hcomp : Fintype.card {e : Fin k × Fin k // e ∉ S} = k * k - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [hcomp]

private lemma uniformOfFinset_univ_real_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : α → Prop) [DecidablePred p] :
    (Measure.uniformOfFinset (Finset.univ : Finset α)).real {x : α | p x} =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Measure.real, Measure.uniformOfFinset_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Finset.card_univ]
  congr 3
  ext x
  simp

/-- **Theorem `thm:EverettSteijn`** (`listpack.tex:782-784`, Everett–Stein 1973):
the fraction of binary `k × k` matrices with permanent `0` is `(1 + o(1)) * k * 2 ^ (1 - k)`
as `k → ∞`. -/
theorem thm_EverettSteijn :
    Tendsto
      (fun k : ℕ ↦
        ((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
          (M.map Fin.val).permanent = 0).card : ℝ) /
          ((2 : ℝ) ^ (k ^ 2)) /
          ((k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))))
      atTop (nhds 1) := by
  let _ : ∀ k, MeasurableSpace (Matrix (Fin k) (Fin k) (Fin 2)) := fun _ ↦ ⊤
  have _ : ∀ k, MeasurableSingletonClass (Matrix (Fin k) (Fin k) (Fin 2)) :=
    fun _ ↦ ⟨fun _ ↦ trivial⟩
  let P : ∀ k, Measure (Matrix (Fin k) (Fin k) (Fin 2)) :=
    fun k ↦ Measure.uniformOfFinset (Finset.univ : Finset (Matrix (Fin k) (Fin k) (Fin 2)))
  have _ : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ ⟨by
    change Measure.uniformOfFinset (Finset.univ : Finset (Matrix (Fin k) (Fin k) (Fin 2)))
      Set.univ = 1
    rw [Measure.uniformOfFinset_apply]
    have hcard_ne : (Fintype.card (Matrix (Fin k) (Fin k) (Fin 2)) : ENNReal) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [Finset.card_univ, ENNReal.div_self hcard_ne (ENNReal.natCast_ne_top _)]⟩
  let A : ∀ k, Matrix (Fin k) (Fin k) (Fin 2) → Matrix (Fin k) (Fin k) ℕ :=
    fun _ M ↦ M.map Fin.val
  have hbin : ∀ k M i j, A k M i j = 0 ∨ A k M i j = 1 := by
    intro k M i j
    simp only [A, Matrix.map_apply]
    have hlt := (M i j).isLt
    omega
  have hmeas : ∀ k i j, MeasurableSet {M : Matrix (Fin k) (Fin k) (Fin 2) | A k M i j = 0} :=
    fun _ _ _ ↦ trivial
  have hcard_mat :
      ∀ k, (Fintype.card (Matrix (Fin k) (Fin k) (Fin 2)) : ℝ) = (2 : ℝ) ^ (k ^ 2) := by
    intro k
    have hc : Fintype.card (Matrix (Fin k) (Fin k) (Fin 2)) = 2 ^ (k ^ 2) := by
      rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ← pow_mul, sq]
    exact_mod_cast hc
  have hind : ∀ k (S : Finset (Fin k × Fin k)),
      (P k).real {M | ∀ e ∈ S, A k M e.1 e.2 = 0} = (1 / 2 : ℝ) ^ S.card := by
    intro k S
    classical
    have hreal := uniformOfFinset_univ_real_filter (α := Matrix (Fin k) (Fin k) (Fin 2))
      (fun M ↦ ∀ e ∈ S, A k M e.1 e.2 = 0)
    change (P k).real {M | ∀ e ∈ S, A k M e.1 e.2 = 0} = _
    rw [hreal, hcard_mat k, card_filter_zero_submatrix k S]
    have hSle : S.card ≤ k * k := by
      have : S.card ≤ Fintype.card (Fin k × Fin k) := Finset.card_le_univ S
      simpa [Fintype.card_prod, Fintype.card_fin] using this
    rw [Nat.cast_pow, Nat.cast_ofNat, sq]
    have h2 : (2 : ℝ) ^ (k * k) = (2 : ℝ) ^ (k * k - S.card) * (2 : ℝ) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hSle]
    rw [h2, one_div, inv_pow]
    field_simp
  have hmain := thr_Permenant_BernoulliDistributedMatrix_const P A hbin hmeas
    (p := 1 / 2) (by norm_num) (by norm_num) hind
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := hmain (ε / 2) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hbound := hN k hkN
  have hreal_perm :
      (P k).real {M | (A k M).permanent = 0} =
        ((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
          (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) := by
    have hreal := uniformOfFinset_univ_real_filter (α := Matrix (Fin k) (Fin k) (Fin 2))
      (fun M ↦ (A k M).permanent = 0)
    rw [← hcard_mat k]
    exact hreal
  have hdenom_eq : 2 * (k : ℝ) * (1 / 2 : ℝ) ^ k = (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, one_div, inv_pow]
    ring
  have hdenom_pos : 0 < (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by positivity
  rw [hreal_perm, hdenom_eq] at hbound
  rw [Real.dist_eq]
  have hdiv :
      |((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
          (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) /
        ((k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))) - 1| ≤ ε / 2 := by
    have hrew :
        ((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
          (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) /
          ((k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))) - 1 =
        (((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
          (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) -
          (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))) / ((k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))) := by
      field_simp
    rw [hrew, abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
    exact hbound
  linarith

/-- Convenient asymptotic upper-bound form of **Theorem `thm:EverettSteijn`**
(`listpack.tex:782-784`) for direct application in Section 6. -/
theorem thm_EverettSteijn_upper :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
        (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) ≤
        (2 + ε) * (k : ℝ) * ((1 / 2 : ℝ) ^ k) := by
  intro ε hε
  have h := (Metric.tendsto_atTop.mp thm_EverettSteijn) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := h
  filter_upwards [eventually_ge_atTop (max N 1)] with k hk
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hdist := hN k hkN
  rw [Real.dist_eq] at hdist
  have hle :
      ((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
        (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) /
        ((k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))) ≤ 1 + ε / 2 := by
    linarith [(abs_lt.mp hdist).2]
  have hdenom_pos : 0 < (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by positivity
  have hmul := (div_le_iff₀ hdenom_pos).mp hle
  have hdenom_eq : (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) = 2 * (k : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, one_div, inv_pow]
    ring
  rw [hdenom_eq] at hmul
  linarith

end EverettSteijn

end Papers.arxiv_2110_05230
