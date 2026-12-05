/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Ron-Zewi, Ronen Shaltiel, and Nithin
   Varma, "Query Complexity Lower Bounds for Local List-Decoding and Hard-Core Predicates (Even
   for Small Rate and Huge Lists)", lipics-itcs-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.lipics_itcs_2021_33.Defs
import Cslib.Probability.PMF
import CslibFrontier.Computability.DecisionTree.Basic
import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.BitString.BinarySymmetricChannel
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2021_33.CoinKL
import Papers.lipics_itcs_2021_33.LargeEpsHelpers
import Papers.lipics_itcs_2021_33.SmallEps

/-!
# Tight Query Complexity Lower Bound for Large `ε` (Theorem 5)

This module formalizes **Theorem 5** of Ron-Zewi, Shaltiel, and Varma (ITCS 2021) and its
optimality corollary for the Hadamard code:

* `query_lower_bound_large_eps` (Theorem 5): there exist universal constants `ν, c₁ > 0`
  (explicitly `ν = 1 / 1000`, `c₁ = 100000`) such that for any `k, n > 0`, list size
  `L ≤ 2 ^ (k ^ (9 / 10))`, `ε ∈ (k ^ (-ν), 1 / 4)`, and `δ ∈ (k ^ (-ν), 1 / 3)`, every
  `(1 / 2 - ε, L, q, δ)`-local list-decoder for `enc : BitString k → BitString n` satisfies
  `Real.log (1 / δ) / (c₁ * ε ^ 2) ≤ q`.
* `hadamard_large_eps_query_lower_bound`: specialization to
  `Enc^Had : BitString k → BitString (2 ^ k)`.

The proof amplifies local error via `majTree`, selects a good `rShared` and list index `j₀` on
`RNSY_{1/2 - (3/2) ε}^Enc`, applies the deterministic greedy KL-fixing lemma
(`kl_fixing_partialAssign`) for each useful message `m ∈ M₀`, eliminates codeword-length dependence
on `n` via the heavy-hitter trench-warfare reduction (`trench_warfare_aux`) and Raz–Holenstein
subset marginal agreement (`subset_marginal_agreement_le`), and finishes via the KL-divergence
coin-problem lower bound (`coinProblem_kl_lower_bound`).
-/

public section

namespace Papers.lipics_itcs_2021_33

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped unitInterval

/-! ### Helper steps for Theorem 5 -/

private lemma largeEps_tail_le {k n : ℕ} (hk0 : (0 : ℝ) < k) (hn0 : (0 : ℝ) < n)
    (hrpow_base4 : ∀ a : ℕ, 1 ≤ a → (4 : ℝ) ^ a ≤ (k : ℝ) ^ ((a : ℝ) / 1000))
    (hn_half : (k : ℝ) / 2 ≤ n) {ε : ℝ} (hε_lo : (k : ℝ) ^ (-(1 / 1000 : ℝ)) < ε)
    (hε_hi : ε < 1 / 4) (hε_pos : 0 < ε) :
    let pI : I := ⟨1 / 2 - (3 / 2 : ℝ) * ε, by linarith, by linarith⟩
    ((bscNoisePMF n pI).toOuterMeasure
      {z : BitString n | 1 / 2 - ε < (BitString.weight z : ℝ) / n}).toReal ≤ 1 / 100 := by
  intro pI
  let rMax : ℕ := Nat.floor ((1 / 2 - ε) * n)
  have hsub : {z : BitString n | 1 / 2 - ε < (BitString.weight z : ℝ) / n} ⊆
      {z : BitString n | rMax < BitString.weight z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    rw [lt_div_iff₀ hn0] at hz
    by_contra! hle
    have hleR : (BitString.weight z : ℝ) ≤ rMax := by exact_mod_cast hle
    have hfl : (rMax : ℝ) ≤ (1 / 2 - ε) * n := Nat.floor_le (mul_nonneg (by linarith) hn0.le)
    linarith
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
  have hr1 : (Fintype.card (Fin n) : ℝ) * (pI : ℝ) ≤ (rMax : ℝ) + 1 := by
    rw [Fintype.card_fin]
    have hlt : (1 / 2 - ε) * n < (rMax : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpI_le : (pI : ℝ) ≤ 1 / 2 - ε := by dsimp [pI]; linarith
    nlinarith
  have hhoeff := Cslib.BitString.bscNoise_toOuterMeasure_lt_weight_toReal_le (ι := Fin n) pI hr1
  rw [bscNoisePMF_eq]
  refine hhoeff.trans ?_
  rw [Fintype.card_fin]
  have hgap_ge : (1 / 2 : ℝ) * ε * n ≤ (rMax : ℝ) + 1 - n * (pI : ℝ) := by
    have hlt : (1 / 2 - ε) * n < (rMax : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp [pI]
    linarith
  have hn_eps_sq : (20 : ℝ) ≤ n * ε ^ 2 := by
    have h1 : (k : ℝ) ^ (-2 / 1000 : ℝ) ≤ ε ^ 2 := by
      have hlo : (k : ℝ) ^ (-1 / 1000 : ℝ) ≤ ε := by
        rw [show (-1 / 1000 : ℝ) = -(1 / 1000 : ℝ) by norm_num]; exact hε_lo.le
      calc (k : ℝ) ^ (-2 / 1000 : ℝ) = ((k : ℝ) ^ (-1 / 1000 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast ((k : ℝ) ^ (-1 / 1000 : ℝ)) 2, ← Real.rpow_mul hk0.le]
            congr 1; norm_num
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (Real.rpow_pos_of_pos hk0 _).le hlo 2
    have h2 : (40 : ℝ) ≤ (k : ℝ) * (k : ℝ) ^ (-2 / 1000 : ℝ) := by
      have hpow : (40 : ℝ) ≤ (k : ℝ) ^ (998 / 1000 : ℝ) := by
        have h4 := hrpow_base4 998 (by norm_num)
        have h4pow : (40 : ℝ) ≤ (4 : ℝ) ^ 998 := by
          calc (40 : ℝ) ≤ (4 : ℝ) ^ 3 := by norm_num
            _ ≤ (4 : ℝ) ^ 998 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        exact h4pow.trans h4
      calc (40 : ℝ) ≤ (k : ℝ) ^ (998 / 1000 : ℝ) := hpow
        _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-2 / 1000 : ℝ) := by
          rw [← Real.rpow_add hk0]; norm_num
        _ = (k : ℝ) * (k : ℝ) ^ (-2 / 1000 : ℝ) := by simp
    nlinarith
  have hexp_arg : -2 * ((rMax : ℝ) + 1 - n * (pI : ℝ)) ^ 2 / n ≤ -10 := by
    have h1 : ((1 / 2 : ℝ) * ε * n) ^ 2 ≤ ((rMax : ℝ) + 1 - n * (pI : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap_ge 2
    have h2 : 2 * ((1 / 2 : ℝ) * ε * n) ^ 2 / n = (1 / 2 : ℝ) * (n * ε ^ 2) := by
      field_simp
    have h3 : (10 : ℝ) ≤ 2 * ((rMax : ℝ) + 1 - n * (pI : ℝ)) ^ 2 / n := by
      have hdiv : 2 * ((1 / 2 : ℝ) * ε * n) ^ 2 / n ≤
          2 * ((rMax : ℝ) + 1 - n * (pI : ℝ)) ^ 2 / n := by gcongr
      linarith
    rw [neg_mul, neg_div]
    linarith
  have h_exp10 : Real.exp (-10) ≤ 1 / 100 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow10 : (1024 : ℝ) ≤ (Real.exp 1) ^ 10 := by
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) hexp1 10
    have h10 : (Real.exp 1) ^ 10 ≤ Real.exp 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he10 : Real.exp (-10) ≤ 1 / 1024 := by
      calc Real.exp (-10) = (Real.exp 10)⁻¹ := Real.exp_neg 10
        _ ≤ ((Real.exp 1) ^ 10)⁻¹ := inv_anti₀ (by positivity) h10
        _ ≤ 1024⁻¹ := inv_anti₀ (by norm_num) hpow10
        _ = 1 / 1024 := by norm_num
    exact he10.trans (by norm_num)
  exact (Real.exp_le_exp.2 hexp_arg).trans h_exp10

private lemma largeEps_choose_rS_j0 {k n L q : ℕ} (_hn0 : (0 : ℝ) < n)
    (enc : BitString k → BitString n) {ε δ : ℝ} (hL1 : 1 ≤ L)
    (D : LocalListDecoder k n L q) (hD : IsLocalListDecoder enc (1 / 2 - ε) δ D) (pI : I)
    (htail : ((bscNoisePMF n pI).toOuterMeasure
      {z : BitString n | 1 / 2 - ε < (BitString.weight z : ℝ) / n}).toReal ≤ 1 / 100) :
    ∃ (rS : D.RShared) (j₀ : Fin L),
      let M₀ : Finset (BitString k) := univ.filter fun m =>
        3 / (10 * (L : ℝ)) ≤ ((bscNoisePMF n pI).toOuterMeasure
          {z | LocallyComputes (fun i rL => (D.dec i j₀ rS rL).eval (enc m + z)) m δ}).toReal
      (3 / (10 * (L : ℝ))) * (2 : ℝ) ^ k ≤ M₀.card := by
  classical
  rw [isLocalListDecoder_iff] at hD
  have hS_pos : (0 : ℝ) < Fintype.card D.RShared := by
    exact_mod_cast Fintype.card_pos (α := D.RShared)
  let goodPair (m : BitString k) (z : BitString n) (rS : D.RShared) : Prop :=
    ∃ j : Fin L, LocallyComputes (fun i rL => (D.dec i j rS rL).eval (enc m + z)) m δ
  have h1 : ∀ m : BitString k, ∀ z : BitString n,
      (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε →
      (2 / 3 : ℝ) * Fintype.card D.RShared ≤
        ∑ rS : D.RShared, if goodPair m z rS then (1 : ℝ) else 0 := by
    intro m z hz
    have hmem : m ∈ listOf enc (1 / 2 - ε) (enc m + z) := by
      rw [mem_listOf, relHammingDist_add_left]; exact hz
    have hDm := (le_div_iff₀ hS_pos).1 (hD (enc m + z) m hmem)
    refine hDm.trans_eq ?_
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun rS _ => ?_
    simp [goodPair]
  have hzgood : (99 / 100 : ℝ) ≤ ∑ z : BitString n,
      if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
      then ((bscNoisePMF n pI) z).toReal else 0 := by
    have hbad : (∑ z : BitString n,
        if 1 / 2 - ε < (BitString.weight z : ℝ) / n
        then ((bscNoisePMF n pI) z).toReal else 0) ≤ 1 / 100 := by
      have hb := htail
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hb
      simp only [Set.mem_ofPred_eq] at hb
      exact hb
    have htot : (∑ z : BitString n,
        if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
        then ((bscNoisePMF n pI) z).toReal else 0) +
        (∑ z : BitString n,
        if 1 / 2 - ε < (BitString.weight z : ℝ) / n
        then ((bscNoisePMF n pI) z).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hs : ∀ z : BitString n,
          (if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
            then ((bscNoisePMF n pI) z).toReal else 0) +
          (if 1 / 2 - ε < (BitString.weight z : ℝ) / n
            then ((bscNoisePMF n pI) z).toReal else 0) = ((bscNoisePMF n pI) z).toReal := by
        intro z
        by_cases hle : (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
        · have hnot : ¬(1 / 2 - ε < (BitString.weight z : ℝ) / n) := not_lt.mpr hle
          simp only [hle, hnot, ↓reduceIte, add_zero]
        · have hlt : 1 / 2 - ε < (BitString.weight z : ℝ) / n := lt_of_not_ge hle
          simp only [hle, hlt, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl fun z _ => hs z]
      exact Cslib.Probability.PMF.sum_toReal _
    linarith
  have h2 : ∀ m : BitString k,
      (3 / 5 : ℝ) * Fintype.card D.RShared ≤
        ∑ rS : D.RShared, ((bscNoisePMF n pI).toOuterMeasure {z | goodPair m z rS}).toReal := by
    intro m
    calc (3 / 5 : ℝ) * Fintype.card D.RShared
        ≤ (99 / 100 : ℝ) * ((2 / 3 : ℝ) * Fintype.card D.RShared) := by
          have : 0 ≤ (Fintype.card D.RShared : ℝ) := by positivity
          nlinarith
      _ ≤ (∑ z : BitString n,
            if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
            then ((bscNoisePMF n pI) z).toReal else 0) *
            ((2 / 3 : ℝ) * Fintype.card D.RShared) := by gcongr
      _ = ∑ z : BitString n,
            (if (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
            then ((bscNoisePMF n pI) z).toReal * ((2 / 3 : ℝ) * Fintype.card D.RShared)
            else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ z : BitString n, ((bscNoisePMF n pI) z).toReal *
            ∑ rS : D.RShared, if goodPair m z rS then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : (BitString.weight z : ℝ) / n ≤ 1 / 2 - ε
          · simp only [hz, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (h1 m z hz) ENNReal.toReal_nonneg
          · simp only [hz, ↓reduceIte]
            exact mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      _ = ∑ rS : D.RShared, ((bscNoisePMF n pI).toOuterMeasure {z | goodPair m z rS}).toReal := by
          simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun rS _ => ?_
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hg : goodPair m z rS <;> simp [hg]
  have havg_rS : (3 / 5 : ℝ) * (2 : ℝ) ^ k * Fintype.card D.RShared ≤
      ∑ rS : D.RShared, ∑ m : BitString k,
        ((bscNoisePMF n pI).toOuterMeasure {z | goodPair m z rS}).toReal := by
    calc (3 / 5 : ℝ) * (2 : ℝ) ^ k * Fintype.card D.RShared
        = ∑ _m : BitString k, ((3 / 5 : ℝ) * Fintype.card D.RShared) := by
          simp [Fintype.card_bool]; ring
      _ ≤ ∑ m : BitString k, ∑ rS : D.RShared,
          ((bscNoisePMF n pI).toOuterMeasure {z | goodPair m z rS}).toReal :=
          Finset.sum_le_sum fun m _ => h2 m
      _ = ∑ rS : D.RShared, ∑ m : BitString k,
          ((bscNoisePMF n pI).toOuterMeasure {z | goodPair m z rS}).toReal :=
          Finset.sum_comm
  have hsum_rS : (univ : Finset D.RShared).sum (fun _ => (3 / 5 : ℝ) * (2 : ℝ) ^ k) ≤
      ∑ rS : D.RShared, ∑ m : BitString k,
        ((bscNoisePMF n pI).toOuterMeasure {z | goodPair m z rS}).toReal := by
    calc (univ : Finset D.RShared).sum (fun _ => (3 / 5 : ℝ) * (2 : ℝ) ^ k)
        = (3 / 5 : ℝ) * (2 : ℝ) ^ k * Fintype.card D.RShared := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ _ := havg_rS
  obtain ⟨rS, _, hrS'⟩ := Finset.exists_le_of_sum_le
    (univ_nonempty : (univ : Finset D.RShared).Nonempty) hsum_rS
  let E_mj (m : BitString k) (j : Fin L) : Set (BitString n) :=
    {z | LocallyComputes (fun i rL => (D.dec i j rS rL).eval (enc m + z)) m δ}
  have hrS_j : (3 / 5 : ℝ) * (2 : ℝ) ^ k ≤
      ∑ j : Fin L, ∑ m : BitString k, ((bscNoisePMF n pI).toOuterMeasure (E_mj m j)).toReal := by
    calc (3 / 5 : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ m : BitString k,
            ((bscNoisePMF n pI).toOuterMeasure {z | goodPair m z rS}).toReal := hrS'
      _ ≤ ∑ m : BitString k, ∑ j : Fin L,
            ((bscNoisePMF n pI).toOuterMeasure (E_mj m j)).toReal := by
          refine Finset.sum_le_sum fun m _ => ?_
          simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hg : goodPair m z rS
          · simp only [Set.mem_ofPred_eq, hg, ↓reduceIte]
            obtain ⟨j₀, hj₀⟩ := hg
            have hj₀_mem : z ∈ E_mj m j₀ := hj₀
            calc ((bscNoisePMF n pI) z).toReal
                = if z ∈ E_mj m j₀ then ((bscNoisePMF n pI) z).toReal else 0 := by simp [hj₀_mem]
              _ ≤ ∑ j : Fin L, if z ∈ E_mj m j then ((bscNoisePMF n pI) z).toReal else 0 :=
                Finset.single_le_sum
                  (f := fun j => if z ∈ E_mj m j then ((bscNoisePMF n pI) z).toReal else 0)
                  (fun j _ => by by_cases hj : z ∈ E_mj m j <;> simp [hj, ENNReal.toReal_nonneg])
                  (Finset.mem_univ j₀)
          · simp only [Set.mem_ofPred_eq, hg, ↓reduceIte]
            exact Finset.sum_nonneg fun j _ => by
              by_cases hj : z ∈ E_mj m j <;> simp [hj, ENNReal.toReal_nonneg]
      _ = ∑ j : Fin L, ∑ m : BitString k,
            ((bscNoisePMF n pI).toOuterMeasure (E_mj m j)).toReal := Finset.sum_comm
  have hL_univ : (univ : Finset (Fin L)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, hL1⟩⟩
  have hsum_j : (univ : Finset (Fin L)).sum (fun _ => (3 / (5 * (L : ℝ))) * (2 : ℝ) ^ k) ≤
      ∑ j : Fin L, ∑ m : BitString k, ((bscNoisePMF n pI).toOuterMeasure (E_mj m j)).toReal := by
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    calc (univ : Finset (Fin L)).sum (fun _ => (3 / (5 * (L : ℝ))) * (2 : ℝ) ^ k)
        = (L : ℝ) * ((3 / (5 * (L : ℝ))) * (2 : ℝ) ^ k) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (3 / 5 : ℝ) * (2 : ℝ) ^ k := by field_simp
      _ ≤ _ := hrS_j
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_le_of_sum_le hL_univ hsum_j
  refine ⟨rS, j₀, ?_⟩
  intro M₀
  have hsplit : ∑ m : BitString k, ((bscNoisePMF n pI).toOuterMeasure (E_mj m j₀)).toReal ≤
      (M₀.card : ℝ) * 1 + (2 : ℝ) ^ k * (3 / (10 * (L : ℝ))) := by
    calc ∑ m : BitString k, ((bscNoisePMF n pI).toOuterMeasure (E_mj m j₀)).toReal
        ≤ ∑ m : BitString k,
            if m ∈ M₀ then (1 : ℝ) else 3 / (10 * (L : ℝ)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hm : m ∈ M₀
          · simp only [hm, ↓reduceIte]
            exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
          · simp only [hm, ↓reduceIte]
            simp only [mem_filter, mem_univ, true_and, not_le, M₀] at hm
            exact hm.le
      _ = (M₀.card : ℝ) * 1 +
          ((univ \ M₀).card : ℝ) * (3 / (10 * (L : ℝ))) := by
          rw [Finset.sum_ite]
          have h1 : (univ.filter fun m => m ∈ M₀) = M₀ := by ext m; simp
          have h2 : (univ.filter fun m => m ∉ M₀) = univ \ M₀ := by ext m; simp
          rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (M₀.card : ℝ) * 1 + (2 : ℝ) ^ k * (3 / (10 * (L : ℝ))) := by
          have hle_univ : ((univ \ M₀).card : ℝ) ≤ (2 : ℝ) ^ k := by
            have hc : (univ \ M₀).card ≤ (univ : Finset (BitString k)).card :=
              Finset.card_le_card (Finset.sdiff_subset)
            have hcR : ((univ \ M₀).card : ℝ) ≤ (univ : Finset (BitString k)).card := by
              exact_mod_cast hc
            simpa [Fintype.card_bool] using hcR
          gcongr
  have hrew : (3 / (5 * (L : ℝ))) * (2 : ℝ) ^ k =
      (3 / (10 * (L : ℝ))) * (2 : ℝ) ^ k + (2 : ℝ) ^ k * (3 / (10 * (L : ℝ))) := by ring
  linarith

private lemma largeEps_ha_avg {k n t q' : ℕ} (hk : 0 < k) (enc : BitString k → BitString n)
    {RLocal : Type*} [Fintype RLocal] (rsPMF : PMF (Fin t → RLocal))
    (dec : Fin k → (Fin t → RLocal) → DecisionTree (Fin n) Bool)
    (hdec_depth : ∀ i rs, (dec i rs).depth ≤ q') (ρ_m : BitString k → PartialAssignment (Fin n))
    (M' : Finset (BitString k)) (hM'_ne : M'.Nonempty) (σStar : PartialAssignment (Fin n))
    (σPriv : BitString k → PartialAssignment (Fin n))
    (hcomb_eq' : ∀ m ∈ M', combinePartial σStar (σPriv m) = wordPart (enc m) (ρ_m m))
    {α : ℝ} (hα_pos : 0 < α)
    (hlight : ∀ j : Fin n, ((M'.filter fun m => (σPriv m j).isSome).card : ℝ) <
      2 * α * M'.card)
    (hq'_alpha : (q' : ℝ) * (2 * α) ≤ 1 / 100)
    (hraz_bd : Real.sqrt ((k * Real.log 2 - Real.log M'.card) / (2 * k)) ≤ 1 / 100) :
    let qHalf : I := ⟨1 / 2, by norm_num⟩
    let aProb (m : BitString k) (i : Fin k) (rs : Fin t → RLocal) : ℝ :=
      ((bscNoisePMF q' qHalf).toOuterMeasure
        {x | decide (evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 ≠ m i) = true}).toReal
    (12 / 25 : ℝ) * ((M'.card : ℝ) * k) ≤
      ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, (rsPMF rs).toReal * aProb m i rs := by
  classical
  intro qHalf aProb
  have hM'_pos : (0 : ℝ) < M'.card := Nat.cast_pos.mpr (Finset.card_pos.2 hM'_ne)
  have ha_word (m : BitString k) (hm : m ∈ M') (i : Fin k) (rs : Fin t → RLocal) :
      aProb m i rs = ((bscNoisePMF q' qHalf).toOuterMeasure
        {x | evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 ≠ m i}).toReal := by
    have htap := prob_evalWithNoiseTape_half_eq_evalPartialWord (enc m) (ρ_m m)
      (dec i rs) 0 (by simpa using hdec_depth i rs)
    rw [← hcomb_eq' m hm] at htap
    dsimp [aProb]
    cases hmi : m i
    · have h1 : {x : BitString q' |
          decide (evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 ≠ false) = true} =
          {x | evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 = true} := by
        ext x; simp
      have h2 : {x : BitString q' | evalPartialWord (combinePartial σStar (σPriv m))
            (dec i rs) x 0 ≠ false} =
          {x | evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 = true} := by
        ext x; simp
      rw [h1, h2, htap]
    · have hnotL : ((bscNoisePMF q' qHalf).toOuterMeasure
          {x | decide (evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 ≠ true) = true}).toReal =
          1 - ((bscNoisePMF q' qHalf).toOuterMeasure
            {x | evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 = true}).toReal := by
        rw [eq_sub_iff_add_eq]
        simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        rw [← Finset.sum_add_distrib]
        trans ∑ x : BitString q', ((bscNoisePMF q' qHalf) x).toReal
        · refine Finset.sum_congr rfl fun x _ => ?_
          cases hev : evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 <;> simp [hev]
        · exact Cslib.Probability.PMF.sum_toReal _
      have hnotR : ((bscNoisePMF q' qHalf).toOuterMeasure
            {x | evalPartialWord (combinePartial σStar (σPriv m))
              (dec i rs) x 0 ≠ true}).toReal =
          1 - ((bscNoisePMF q' qHalf).toOuterMeasure
            {x | evalPartialWord (combinePartial σStar (σPriv m))
              (dec i rs) x 0 = true}).toReal := by
        rw [eq_sub_iff_add_eq]
        simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        rw [← Finset.sum_add_distrib]
        trans ∑ x : BitString q', ((bscNoisePMF q' qHalf) x).toReal
        · refine Finset.sum_congr rfl fun x _ => ?_
          cases hev : evalPartialWord (combinePartial σStar (σPriv m))
              (dec i rs) x 0 <;> simp [hev]
        · exact Cslib.Probability.PMF.sum_toReal _
      rw [hnotL, hnotR, htap]
  have hexp_x (rs : Fin t → RLocal) (x : BitString q') :
      (48 / 100 : ℝ) * ((M'.card : ℝ) * k) ≤
        ∑ m ∈ M', ∑ i : Fin k,
          if evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 ≠ m i
          then (1 : ℝ) else 0 := by
    let yhat : BitString k := fun i => evalPartialWord σStar (dec i rs) x 0
    have hagree := subset_marginal_agreement_le hk M' hM'_ne yhat
    have hdisagree : (49 / 100 : ℝ) * ((M'.card : ℝ) * k) ≤
        ∑ m ∈ M', ∑ i : Fin k, if yhat i ≠ m i then (1 : ℝ) else 0 := by
      have hsum_eq : ∑ i : Fin k, ((M'.filter fun m => m i = yhat i).card : ℝ) / M'.card =
          ((∑ m ∈ M', ∑ i : Fin k, if yhat i = m i then (1 : ℝ) else 0) / M'.card) := by
        calc ∑ i : Fin k, ((M'.filter fun m => m i = yhat i).card : ℝ) / M'.card
            = (∑ i : Fin k, ((M'.filter fun m => m i = yhat i).card : ℝ)) / M'.card := by
              rw [← Finset.sum_div]
          _ = (∑ i : Fin k, ∑ m ∈ M', if yhat i = m i then (1 : ℝ) else 0) / M'.card := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases h : m i = yhat i <;> simp [h, eq_comm]
          _ = (∑ m ∈ M', ∑ i : Fin k, if yhat i = m i then (1 : ℝ) else 0) / M'.card := by
              rw [Finset.sum_comm]
      have hdis : (∑ m ∈ M', ∑ i : Fin k, if yhat i = m i then (1 : ℝ) else 0) ≤
          (51 / 100 : ℝ) * ((M'.card : ℝ) * k) := by
        have h1 : (1 / (k : ℝ)) *
            ((∑ m ∈ M', ∑ i : Fin k, if yhat i = m i then (1 : ℝ) else 0) / M'.card) ≤
            51 / 100 := by
          rw [hsum_eq] at hagree
          linarith
        have h2 : (∑ m ∈ M', ∑ i : Fin k, if yhat i = m i then (1 : ℝ) else 0) /
            ((M'.card : ℝ) * k) ≤ 51 / 100 := by
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
        exact (div_le_iff₀ (by positivity)).1 h2
      have htot : (∑ m ∈ M', ∑ i : Fin k, if yhat i = m i then (1 : ℝ) else 0) +
          (∑ m ∈ M', ∑ i : Fin k, if yhat i ≠ m i then (1 : ℝ) else 0) =
          (M'.card : ℝ) * k := by
        rw [← Finset.sum_add_distrib]
        calc ∑ m ∈ M', ((∑ i : Fin k, if yhat i = m i then (1 : ℝ) else 0) +
              (∑ i : Fin k, if yhat i ≠ m i then (1 : ℝ) else 0))
            = ∑ _m ∈ M', (k : ℝ) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [← Finset.sum_add_distrib]
              calc ∑ i : Fin k, ((if yhat i = m i then (1 : ℝ) else 0) +
                    if yhat i ≠ m i then 1 else 0)
                  = ∑ _i : Fin k, (1 : ℝ) :=
                    Finset.sum_congr rfl fun i _ => by by_cases h : yhat i = m i <;> simp [h]
                _ = k := by simp
          _ = (M'.card : ℝ) * k := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hdiff_cnt : ∑ m ∈ M', ∑ i : Fin k,
        (if evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 ≠
          yhat i then (1 : ℝ) else 0) ≤ (1 / 100 : ℝ) * ((M'.card : ℝ) * k) := by
      rw [Finset.sum_comm]
      calc ∑ i : Fin k, ∑ m ∈ M',
            (if evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 ≠
              yhat i then (1 : ℝ) else 0)
          ≤ ∑ i : Fin k, ∑ m ∈ M',
              if ∃ y ∈ queriesPartialWord σStar (dec i rs) x 0,
                (σPriv m y).isSome then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ => ?_
            split_ifs with hne hex
            · rfl
            · push Not at hex
              exfalso; apply hne
              refine evalPartialWord_eq_of_queries σStar (combinePartial σStar (σPriv m))
                (dec i rs) x 0 (fun j b hb => combinePartial_eq_self_of_fixed hb) ?_
              intro y hy
              have hnone : σPriv m y = none := Option.not_isSome_iff_eq_none.1 (hex y hy)
              exact combinePartial_eq_self_of_none hnone
            · exact zero_le_one
            · rfl
        _ ≤ ∑ i : Fin k, ∑ y ∈ queriesPartialWord σStar (dec i rs) x 0,
              ((M'.filter fun m => (σPriv m y).isSome).card : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun m _ => ?_
            split_ifs with hex
            · obtain ⟨y, hy, hys⟩ := hex
              calc (1 : ℝ) = if (σPriv m y).isSome = true then (1 : ℝ) else 0 := by simp [hys]
                _ ≤ ∑ y ∈ queriesPartialWord σStar (dec i rs) x 0,
                    if (σPriv m y).isSome = true then (1 : ℝ) else 0 :=
                  Finset.single_le_sum
                    (f := fun y => if (σPriv m y).isSome = true then (1 : ℝ) else 0)
                    (fun y _ => by by_cases h : (σPriv m y).isSome = true <;> simp [h]) hy
            · exact Finset.sum_nonneg fun y _ => by
                by_cases h : (σPriv m y).isSome = true <;> simp [h]
        _ ≤ ∑ i : Fin k, (q' : ℝ) * (2 * α * M'.card) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hcard_q : ((queriesPartialWord σStar (dec i rs) x 0).card : ℝ) ≤ q' := by
              exact_mod_cast (card_queriesPartialWord_le σStar (dec i rs) x 0).trans
                (hdec_depth i rs)
            calc ∑ y ∈ queriesPartialWord σStar (dec i rs) x 0,
                  ((M'.filter fun m => (σPriv m y).isSome).card : ℝ)
                ≤ ∑ _y ∈ queriesPartialWord σStar (dec i rs) x 0,
                    (2 * α * M'.card) :=
                  Finset.sum_le_sum fun y _ => (hlight y).le
              _ = ((queriesPartialWord σStar (dec i rs) x 0).card : ℝ) *
                    (2 * α * M'.card) := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (q' : ℝ) * (2 * α * M'.card) := by gcongr
        _ = (k : ℝ) * (q' * (2 * α) * M'.card) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (k : ℝ) * ((1 / 100 : ℝ) * M'.card) := by gcongr
        _ = (1 / 100 : ℝ) * ((M'.card : ℝ) * k) := by ring
    have htri : ∑ m ∈ M', ∑ i : Fin k, (if yhat i ≠ m i then (1 : ℝ) else 0) ≤
        (∑ m ∈ M', ∑ i : Fin k,
          if evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 ≠
            m i then (1 : ℝ) else 0) +
        (∑ m ∈ M', ∑ i : Fin k,
          if evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 ≠
            yhat i then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h1 : yhat i = m i <;>
        by_cases h2 : evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 = yhat i <;>
        by_cases h3 : evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 = m i <;>
        simp_all
    linarith
  calc (12 / 25 : ℝ) * ((M'.card : ℝ) * k)
      = ∑ rs : Fin t → RLocal, (rsPMF rs).toReal *
          ((48 / 100 : ℝ) * ((M'.card : ℝ) * k)) := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]; ring
    _ ≤ ∑ rs : Fin t → RLocal, (rsPMF rs).toReal *
          ∑ x : BitString q', ((bscNoisePMF q' qHalf) x).toReal *
            (∑ m ∈ M', ∑ i : Fin k,
              if evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 ≠
                m i then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun rs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc (48 / 100 : ℝ) * ((M'.card : ℝ) * k)
            = ∑ x : BitString q', ((bscNoisePMF q' qHalf) x).toReal *
                ((48 / 100 : ℝ) * ((M'.card : ℝ) * k)) := by
              rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hexp_x rs x) ENNReal.toReal_nonneg
    _ = ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
          (rsPMF rs).toReal * aProb m i rs := by
        have hs1 : ∀ rs : Fin t → RLocal,
            (∑ x : BitString q', ((bscNoisePMF q' qHalf) x).toReal *
              (∑ m ∈ M', ∑ i : Fin k,
                if evalPartialWord (combinePartial σStar (σPriv m)) (dec i rs) x 0 ≠
                  m i then (1 : ℝ) else 0)) =
            ∑ m ∈ M', ∑ i : Fin k,
              ((bscNoisePMF q' qHalf).toOuterMeasure
                {x | evalPartialWord (combinePartial σStar (σPriv m))
                  (dec i rs) x 0 ≠ m i}).toReal := by
          intro rs
          simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp
        simp_rw [hs1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun rs _ => ?_
        rw [ha_word m hm i rs]

private lemma largeEps_hb_avg {k n t q' : ℕ} (enc : BitString k → BitString n)
    {RLocal : Type*} [Fintype RLocal] (rsPMF : PMF (Fin t → RLocal))
    (dec : Fin k → (Fin t → RLocal) → DecisionTree (Fin n) Bool)
    (hdec_depth : ∀ i rs, (dec i rs).depth ≤ q') (pI : I) (hpI_pos : 0 < (pI : ℝ))
    (hpI_lt1 : (pI : ℝ) < 1) (E : BitString k → Set (BitString n))
    (M₀ : Finset (BitString k)) (M' : Finset (BitString k)) (hM'_sub : M' ⊆ M₀)
    (ρ_m : BitString k → PartialAssignment (Fin n)) (Dpar τ δ' : ℝ)
    (hρ_m : ∀ m ∈ M₀, 0 < assignCondProb pI (ρ_m m) (E m) ∧
      ((ρ_m m).freeᶜ.card : ℝ) ≤ q' * (Dpar / τ) ∧
      ∀ (i : Fin k) (rs : Fin t → RLocal),
        |eventCondProb pI (ρ_m m) (E m)
            {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true} -
          assignCondProb pI (ρ_m m)
            {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true}| ≤ δ')
    (hamp_err : ∀ {m : BitString k}, ∀ z ∈ E m, ∀ i : Fin k,
      (rsPMF.toOuterMeasure {rs | (dec i rs).eval (enc m + z) ≠ m i}).toReal ≤ δ') :
    let T (m : BitString k) (i : Fin k) (rs : Fin t → RLocal) (x : BitString q') : Bool :=
      decide (evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 ≠ m i)
    let bProb (m : BitString k) (i : Fin k) (rs : Fin t → RLocal) : ℝ :=
      ((bscNoisePMF q' pI).toOuterMeasure {x | T m i rs x = true}).toReal
    ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, (rsPMF rs).toReal * bProb m i rs ≤
      (M'.card : ℝ) * k * (2 * δ') := by
  classical
  intro T bProb
  have hden_agree_pos (m : BitString k) :
      0 < ((bscNoisePMF n pI).toOuterMeasure {z | (ρ_m m).Agrees z}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff]
    refine ⟨(ρ_m m).fill fun _ => false, PartialAssignment.agrees_fill _ _, ?_⟩
    rw [PMF.mem_support_iff]
    intro h0
    have hpos' : 0 < ((bscNoisePMF n pI) ((ρ_m m).fill fun _ => false)).toReal := by
      rw [bscNoisePMF_eq, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod]
      refine Finset.prod_pos fun c _ => ?_
      rw [Cslib.Probability.PMF.coin_apply_toReal]
      cases ((ρ_m m).fill fun _ => false) c
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_pos]; exact hpI_lt1
      · simp only [↓reduceIte]; exact hpI_pos
    rw [h0, ENNReal.toReal_zero] at hpos'
    exact lt_irrefl 0 hpos'
  have heach_m (m : BitString k) (hm : m ∈ M') (i : Fin k) :
      ∑ rs : Fin t → RLocal, (rsPMF rs).toReal * bProb m i rs ≤ 2 * δ' := by
    have hm₀ : m ∈ M₀ := hM'_sub hm
    obtain ⟨hρE, _, hkl⟩ := hρ_m m hm₀
    let den := ((bscNoisePMF n pI).toOuterMeasure {z | (ρ_m m).Agrees z ∧ z ∈ E m}).toReal
    have hden_pos : 0 < den := by
      dsimp [den]
      rw [assignCondProb_def] at hρE
      exact pos_of_mul_pos_left hρE (inv_nonneg.mpr (hden_agree_pos m).le)
    have hev_avg : ∑ rs : Fin t → RLocal, (rsPMF rs).toReal *
        eventCondProb pI (ρ_m m) (E m) {z | (dec i rs).eval (enc m + z) ≠ m i} ≤ δ' := by
      calc ∑ rs : Fin t → RLocal, (rsPMF rs).toReal *
            eventCondProb pI (ρ_m m) (E m) {z | (dec i rs).eval (enc m + z) ≠ m i}
          = (∑ z : BitString n, if (ρ_m m).Agrees z ∧ z ∈ E m then
              ((bscNoisePMF n pI) z).toReal *
                (∑ rs : Fin t → RLocal, if (dec i rs).eval (enc m + z) ≠ m i
                  then (rsPMF rs).toReal else 0) else 0) / den := by
            dsimp [den]
            simp only [eventCondProb_def, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
              mul_div_assoc', ← Finset.sum_div]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : (ρ_m m).Agrees z ∧ z ∈ E m
            · simp only [hz]
              refine Finset.sum_congr rfl fun rs _ => ?_
              by_cases hne : (dec i rs).eval (enc m + z) ≠ m i
              · simp [hz.1, hz.2, hne]; ring
              · simp [hz.1, hz.2, hne]
            · simp only [hz]
              refine Finset.sum_eq_zero fun rs _ => ?_
              have hnot : ¬((ρ_m m).Agrees z ∧ z ∈ E m ∧
                  (dec i rs).eval (enc m + z) ≠ m i) := fun h => hz ⟨h.1, h.2.1⟩
              simp [hnot]
        _ ≤ (∑ z : BitString n, if (ρ_m m).Agrees z ∧ z ∈ E m then
              ((bscNoisePMF n pI) z).toReal * δ' else 0) / den := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ?_) hden_pos.le
            by_cases hz : (ρ_m m).Agrees z ∧ z ∈ E m
            · simp only [hz]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have herr := hamp_err z hz.2 i
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at herr
              refine le_trans (Finset.sum_le_sum fun rs _ => ?_) herr
              by_cases hne : (dec i rs).eval (enc m + z) ≠ m i <;> simp [hne]
            · simp [hz]
        _ = δ' := by
            have hnum : (∑ z : BitString n, if (ρ_m m).Agrees z ∧ z ∈ E m then
                ((bscNoisePMF n pI) z).toReal * δ' else 0) = den * δ' := by
              dsimp [den]
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hz : (ρ_m m).Agrees z ∧ z ∈ E m <;> simp [hz]
            rw [hnum, mul_div_cancel_left₀ _ hden_pos.ne']
    have hterm_le (rs : Fin t → RLocal) :
        bProb m i rs ≤ eventCondProb pI (ρ_m m) (E m)
          {z | (dec i rs).eval (enc m + z) ≠ m i} + δ' := by
      have htap := prob_evalWithNoiseTape_eq_assignCondProb hpI_pos hpI_lt1 (enc m) (ρ_m m)
        (dec i rs) 0 (by simpa using hdec_depth i rs)
      have hkl' := hkl i rs
      have hshift_eval (z : BitString n) :
          (shiftOracleTree (enc m) (dec i rs)).eval z = (dec i rs).eval (enc m + z) :=
        eval_shiftOracleTree _ _ _
      have hdiff_ne :
          |eventCondProb pI (ρ_m m) (E m) {z | (dec i rs).eval (enc m + z) ≠ m i} -
            assignCondProb pI (ρ_m m) {z | (dec i rs).eval (enc m + z) ≠ m i}| ≤ δ' := by
        cases hmi : m i
        · have h1 : eventCondProb pI (ρ_m m) (E m)
              {z | (dec i rs).eval (enc m + z) ≠ false} =
              eventCondProb pI (ρ_m m) (E m)
                {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true} := by
            congr 1; ext z; simp [hshift_eval]
          have h2 : assignCondProb pI (ρ_m m)
              {z | (dec i rs).eval (enc m + z) ≠ false} =
              assignCondProb pI (ρ_m m)
                {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true} := by
            congr 1; ext z; simp [hshift_eval]
          simpa [h1, h2] using hkl'
        · have hcomp_ev : eventCondProb pI (ρ_m m) (E m)
              {z | (dec i rs).eval (enc m + z) ≠ true} =
              1 - eventCondProb pI (ρ_m m) (E m)
                {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true} := by
            rw [eventCondProb_def, eventCondProb_def, eq_sub_iff_add_eq, ← add_div]
            have hadd_num : ((bscNoisePMF n pI).toOuterMeasure
                {z | (ρ_m m).Agrees z ∧ z ∈ E m ∧
                  z ∈ {z | (dec i rs).eval (enc m + z) ≠ true}}).toReal +
                ((bscNoisePMF n pI).toOuterMeasure {z | (ρ_m m).Agrees z ∧ z ∈ E m ∧
                  z ∈ {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true}}).toReal =
                den := by
              dsimp [den]
              simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases ha : (ρ_m m).Agrees z <;> by_cases hb : z ∈ E m <;>
                by_cases hc : (dec i rs).eval (enc m + z) = true <;>
                simp [ha, hb, hc, hshift_eval]
            rw [hadd_num, div_self hden_pos.ne']
          have hcomp_as : assignCondProb pI (ρ_m m)
              {z | (dec i rs).eval (enc m + z) ≠ true} =
              1 - assignCondProb pI (ρ_m m)
                {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true} := by
            let denA := ((bscNoisePMF n pI).toOuterMeasure {z | (ρ_m m).Agrees z}).toReal
            have hdenA_pos : 0 < denA := hden_agree_pos m
            rw [assignCondProb_def, assignCondProb_def, eq_sub_iff_add_eq, ← add_div]
            have hadd_num : ((bscNoisePMF n pI).toOuterMeasure
                {z | (ρ_m m).Agrees z ∧
                  z ∈ {z | (dec i rs).eval (enc m + z) ≠ true}}).toReal +
                ((bscNoisePMF n pI).toOuterMeasure {z | (ρ_m m).Agrees z ∧
                  z ∈ {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true}}).toReal =
                denA := by
              dsimp [denA]
              simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases ha : (ρ_m m).Agrees z <;>
                by_cases hc : (dec i rs).eval (enc m + z) = true <;>
                simp [ha, hc, hshift_eval]
            rw [hadd_num, div_self hdenA_pos.ne']
          rw [hcomp_ev, hcomp_as]
          rw [show (1 - eventCondProb pI (ρ_m m) (E m)
                {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true}) -
              (1 - assignCondProb pI (ρ_m m)
                {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true}) =
              -(eventCondProb pI (ρ_m m) (E m)
                {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true} -
                assignCondProb pI (ρ_m m)
                  {z | (shiftOracleTree (enc m) (dec i rs)).eval z = true}) by ring,
            abs_neg]
          exact hkl'
      have hb_eq : bProb m i rs =
          assignCondProb pI (ρ_m m) {z | (dec i rs).eval (enc m + z) ≠ m i} := by
        cases hmi : m i
        · have h1 : {x : BitString q' | T m i rs x = true} =
              {x | evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 = true} := by
            ext x; simp [T, hmi]
          have h2 : {z : BitString n | (dec i rs).eval (enc m + z) ≠ false} =
              {z | (dec i rs).eval (enc m + z) = true} := by
            ext z; simp
          dsimp [bProb]
          rw [h1, h2, htap]
        · have hnot : ((bscNoisePMF q' pI).toOuterMeasure {x | T m i rs x = true}).toReal =
              1 - ((bscNoisePMF q' pI).toOuterMeasure
                {x | evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 = true}).toReal := by
            rw [eq_sub_iff_add_eq]
            simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            rw [← Finset.sum_add_distrib]
            trans ∑ x : BitString q', ((bscNoisePMF q' pI) x).toReal
            · refine Finset.sum_congr rfl fun x _ => ?_
              cases hev : evalWithNoiseTape (enc m) (ρ_m m) (dec i rs) x 0 <;>
                simp [T, hmi, hev]
            · exact Cslib.Probability.PMF.sum_toReal _
          have hcomp_as : assignCondProb pI (ρ_m m)
              {z | (dec i rs).eval (enc m + z) ≠ true} =
              1 - assignCondProb pI (ρ_m m) {z | (dec i rs).eval (enc m + z) = true} := by
            let denA := ((bscNoisePMF n pI).toOuterMeasure {z | (ρ_m m).Agrees z}).toReal
            have hdenA_pos : 0 < denA := hden_agree_pos m
            rw [assignCondProb_def, assignCondProb_def, eq_sub_iff_add_eq, ← add_div]
            have hadd_num : ((bscNoisePMF n pI).toOuterMeasure
                {z | (ρ_m m).Agrees z ∧ z ∈ {z | (dec i rs).eval (enc m + z) ≠ true}}).toReal +
                ((bscNoisePMF n pI).toOuterMeasure {z | (ρ_m m).Agrees z ∧
                  z ∈ {z | (dec i rs).eval (enc m + z) = true}}).toReal = denA := by
              dsimp [denA]
              simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases ha : (ρ_m m).Agrees z <;>
                by_cases hc : (dec i rs).eval (enc m + z) = true <;> simp [ha, hc]
            rw [hadd_num, div_self hdenA_pos.ne']
          dsimp [bProb]
          rw [hnot, hcomp_as, htap]
      rw [hb_eq]
      linarith [(abs_le.mp hdiff_ne).1]
    calc ∑ rs : Fin t → RLocal, (rsPMF rs).toReal * bProb m i rs
        ≤ ∑ rs : Fin t → RLocal, (rsPMF rs).toReal *
            (eventCondProb pI (ρ_m m) (E m) {z | (dec i rs).eval (enc m + z) ≠ m i} + δ') :=
          Finset.sum_le_sum fun rs _ => mul_le_mul_of_nonneg_left (hterm_le rs)
            ENNReal.toReal_nonneg
      _ = (∑ rs : Fin t → RLocal, (rsPMF rs).toReal *
            eventCondProb pI (ρ_m m) (E m) {z | (dec i rs).eval (enc m + z) ≠ m i}) + δ' := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ δ' + δ' := by gcongr
      _ = 2 * δ' := by ring
  calc ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, (rsPMF rs).toReal * bProb m i rs
      ≤ ∑ _m ∈ M', ∑ _i : Fin k, (2 * δ') :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i _ => heach_m m hm i
    _ = (M'.card : ℝ) * k * (2 * δ') := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma largeEps_markov_witness {k t q' : ℕ} (hk : 0 < k)
    {RLocal : Type*} [Fintype RLocal] (rsPMF : PMF (Fin t → RLocal))
    (M' : Finset (BitString k)) (hM'_ne : M'.Nonempty) {pI qHalf : I}
    (T : BitString k → Fin k → (Fin t → RLocal) → BitString q' → Bool) (δ' : ℝ)
    (hδ'_pos : 0 < δ')
    (ha_avg : (12 / 25 : ℝ) * ((M'.card : ℝ) * k) ≤
      ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
        (rsPMF rs).toReal * ((bscNoisePMF q' qHalf).toOuterMeasure {x | T m i rs x = true}).toReal)
    (hb_avg : ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
        (rsPMF rs).toReal * ((bscNoisePMF q' pI).toOuterMeasure {x | T m i rs x = true}).toReal ≤
      (M'.card : ℝ) * k * (2 * δ')) :
    ∃ m ∈ M', ∃ i : Fin k, ∃ rs : Fin t → RLocal,
      1 / 3 ≤ ((bscNoisePMF q' qHalf).toOuterMeasure {x | T m i rs x = true}).toReal ∧
      ((bscNoisePMF q' pI).toOuterMeasure {x | T m i rs x = true}).toReal ≤ 11 * δ' := by
  classical
  let wgt (rs : Fin t → RLocal) : ℝ := (rsPMF rs).toReal
  let aProb (m : BitString k) (i : Fin k) (rs : Fin t → RLocal) : ℝ :=
    ((bscNoisePMF q' qHalf).toOuterMeasure {x | T m i rs x = true}).toReal
  let bProb (m : BitString k) (i : Fin k) (rs : Fin t → RLocal) : ℝ :=
    ((bscNoisePMF q' pI).toOuterMeasure {x | T m i rs x = true}).toReal
  have hbad_b : ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
      (if 11 * δ' < bProb m i rs then wgt rs else 0) ≤
      (2 / 11 : ℝ) * ((M'.card : ℝ) * k) := by
    have hmul : (11 * δ') * ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
        (if 11 * δ' < bProb m i rs then wgt rs else 0) ≤
        ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, wgt rs * bProb m i rs := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun rs _ => ?_
      split_ifs with hlt
      · have hw0 : 0 ≤ wgt rs := ENNReal.toReal_nonneg
        nlinarith
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hle' := hmul.trans hb_avg
    have h11 : 0 < 11 * δ' := by positivity
    calc ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
          (if 11 * δ' < bProb m i rs then wgt rs else 0)
        ≤ ((M'.card : ℝ) * k * (2 * δ')) / (11 * δ') := (le_div_iff₀' h11).2 hle'
      _ = (2 / 11 : ℝ) * ((M'.card : ℝ) * k) := by
          have hne : δ' ≠ 0 := hδ'_pos.ne'
          field_simp
  have hbad_a : ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
      (if aProb m i rs < 1 / 3 then wgt rs else 0) ≤
      (39 / 50 : ℝ) * ((M'.card : ℝ) * k) := by
    have hmul : (2 / 3 : ℝ) * ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
        (if aProb m i rs < 1 / 3 then wgt rs else 0) ≤
        ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, wgt rs * (1 - aProb m i rs) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun rs _ => ?_
      split_ifs with hlt
      · have hw0 : 0 ≤ wgt rs := ENNReal.toReal_nonneg
        nlinarith
      · have ha1 : aProb m i rs ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
        rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ha1)
    have htot : ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, wgt rs * (1 - aProb m i rs) ≤
        (13 / 25 : ℝ) * ((M'.card : ℝ) * k) := by
      have h1 : ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, wgt rs * (1 - aProb m i rs) =
          ((M'.card : ℝ) * k) -
            ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, wgt rs * aProb m i rs := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        congr 1
        have hsum_wgt : ∑ rs : Fin t → RLocal, wgt rs = 1 := Cslib.Probability.PMF.sum_toReal _
        rw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hsum_wgt]
        simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    linarith
  by_contra hnone
  push Not at hnone
  have hcover : (M'.card : ℝ) * k ≤
      (∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
        (if aProb m i rs < 1 / 3 then wgt rs else 0)) +
      (∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal,
        (if 11 * δ' < bProb m i rs then wgt rs else 0)) := by
    have hs : (M'.card : ℝ) * k =
        ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → RLocal, wgt rs := by
      have h1 : ∑ rs : Fin t → RLocal, wgt rs = 1 := Cslib.Probability.PMF.sum_toReal _
      simp [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hs, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun rs _ => ?_
    have hbad := hnone m hm i rs
    by_cases ha : aProb m i rs < 1 / 3
    · simp only [ha, ↓reduceIte]
      have hw0 : 0 ≤ wgt rs := ENNReal.toReal_nonneg
      split_ifs <;> linarith
    · have hge : 1 / 3 ≤ aProb m i rs := le_of_not_gt ha
      have hb : 11 * δ' < bProb m i rs := hbad hge
      simp only [ha, hb, ↓reduceIte, zero_add, le_rfl]
  have hsum_lt : (39 / 50 : ℝ) * ((M'.card : ℝ) * k) + (2 / 11 : ℝ) * ((M'.card : ℝ) * k) <
      (M'.card : ℝ) * k := by
    have hM'_pos : (0 : ℝ) < M'.card := Nat.cast_pos.mpr (Finset.card_pos.2 hM'_ne)
    have hMk : (0 : ℝ) < (M'.card : ℝ) * k := by positivity
    nlinarith
  linarith

/-! ### Theorem 5: Tight query complexity lower bound for large `ε` -/

private lemma two_pow_2000_lt_of_rpow_lt {k : ℕ} (hk : 0 < k)
    (h : (k : ℝ) ^ (-1 / 1000 : ℝ) < 1 / 4) : (2 : ℝ) ^ 2000 < k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hneg : (-1 / 1000 : ℝ) = -(1 / 1000 : ℝ) := by norm_num
  rw [hneg, Real.rpow_neg hk0.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hk0 _) (by norm_num)] at h
  have hpow := pow_lt_pow_left₀ h (by norm_num) (by norm_num : 1000 ≠ 0)
  have hrhs : ((k : ℝ) ^ (1 / 1000 : ℝ)) ^ 1000 = k := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 1000 : ℝ)) 1000, ← Real.rpow_mul hk0.le]
    norm_num
  have hlhs : ((1 / 4 : ℝ)⁻¹) ^ 1000 = (2 : ℝ) ^ 2000 := by
    calc ((1 / 4 : ℝ)⁻¹) ^ 1000 = ((2 : ℝ) ^ 2) ^ 1000 := by norm_num
      _ = (2 : ℝ) ^ 2000 := by rw [← pow_mul]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- **Theorem 5 (Tight lower bounds for large `ε`)**: There exist universal constants `ν, c₁ > 0`
such that for any `k, n, L, q` with `0 < k`, `0 < n`, `L ≤ 2 ^ (k ^ (9 / 10))`,
`ε ∈ (k ^ (-ν), 1 / 4)`, and `δ ∈ (k ^ (-ν), 1 / 3)`, every `(1/2 - ε, L, q, δ)`-local
list-decoder for `enc : BitString k → BitString n` must satisfy
`Real.log (1 / δ) / (c₁ * ε ^ 2) ≤ q`. -/
theorem query_lower_bound_large_eps :
    ∃ ν c₁ : ℝ, 0 < ν ∧ 0 < c₁ ∧
      ∀ {k n L q : ℕ} (_hk : 0 < k) (_hn : 0 < n) (enc : BitString k → BitString n)
        {ε δ : ℝ} (_hL : (L : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ (9 / 10 : ℝ)))
        (_hε_lo : (k : ℝ) ^ (-ν) < ε) (_hε_hi : ε < 1 / 4)
        (_hδ_lo : (k : ℝ) ^ (-ν) < δ) (_hδ_hi : δ < 1 / 3)
        (D : LocalListDecoder k n L q),
        IsLocalListDecoder enc (1 / 2 - ε) δ D →
        Real.log (1 / δ) / (c₁ * ε ^ 2) ≤ q := by
  refine ⟨1 / 1000, 100000, by norm_num, by norm_num, ?_⟩
  intro k n L q hk hn enc ε δ hL hε_lo hε_hi hδ_lo hδ_hi D hD
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hkrpow_lt : (k : ℝ) ^ (-1 / 1000 : ℝ) < 1 / 4 := by
    have : -(1 / 1000 : ℝ) = (-1 / 1000 : ℝ) := by norm_num
    linarith
  have hk_big : (2 : ℝ) ^ 2000 < k := two_pow_2000_lt_of_rpow_lt hk hkrpow_lt
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrpow_pos (a : ℝ) : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos hk0 a
  have hrpow_base4 (a : ℕ) (ha : 1 ≤ a) : (4 : ℝ) ^ a ≤ (k : ℝ) ^ ((a : ℝ) / 1000) := by
    have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ (1 / 1000 : ℝ) := by
      have hneg : -(1 / 1000 : ℝ) = (-1 / 1000 : ℝ) := by norm_num
      have hlt := hkrpow_lt
      rw [show (-1 / 1000 : ℝ) = -(1 / 1000 : ℝ) by norm_num, Real.rpow_neg hk0.le,
        inv_lt_comm₀ (hrpow_pos _) (by norm_num)] at hlt
      linarith [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
    have hpow := pow_le_pow_left₀ (by norm_num) hk4 a
    have heq : ((k : ℝ) ^ (1 / 1000 : ℝ)) ^ a = (k : ℝ) ^ ((a : ℝ) / 1000) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 1000 : ℝ)) a, ← Real.rpow_mul hk0.le]
      congr 1; ring
    exact heq ▸ hpow
  have hlogk_le : Real.log k ≤ 200 * (k : ℝ) ^ (1 / 200 : ℝ) := by
    have h1 := log_le_inv_mul_rpow hk0 (by norm_num : (0 : ℝ) < 1 / 200)
    linarith [show (k : ℝ) ^ (1 / 200 : ℝ) / (1 / 200 : ℝ) = 200 * (k : ℝ) ^ (1 / 200 : ℝ) by ring]
  have hlogk_le100 : Real.log k ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
    have h200 : (200 : ℝ) ≤ (k : ℝ) ^ (1 / 200 : ℝ) := by
      have h4 := hrpow_base4 5 (by norm_num)
      norm_num at h4
      linarith
    calc Real.log k ≤ 200 * (k : ℝ) ^ (1 / 200 : ℝ) := hlogk_le
      _ ≤ (k : ℝ) ^ (1 / 200 : ℝ) * (k : ℝ) ^ (1 / 200 : ℝ) := by gcongr
      _ = (k : ℝ) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_add hk0]; norm_num
  have hα_nonneg : 0 ≤ 1 / 2 - ε := by linarith
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨hL1, h2k_le⟩ := two_pow_le_of_isLocalListDecoder hD hα_nonneg hδhalf
  have hε_pos : 0 < ε := lt_of_lt_of_le (hrpow_pos _) hε_lo.le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hrpow_pos _) hδ_lo.le
  -- Case 1: if `k ^ (1 / 100) ≤ q`, the target bound holds immediately
  by_cases hq_big : (k : ℝ) ^ (1 / 100 : ℝ) ≤ q
  · have hlog_δ : Real.log (1 / δ) ≤ (k : ℝ) ^ (1 / 1000 : ℝ) * 0 + (1 / 1000) * Real.log k := by
      have hinv : 1 / δ ≤ (k : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [one_div, inv_le_iff_one_le_mul₀ hδ_pos]
        have h1 : (k : ℝ) ^ (-1 / 1000 : ℝ) * (k : ℝ) ^ (1 / 1000 : ℝ) = 1 := by
          rw [← Real.rpow_add hk0]; norm_num
        have h2 : (k : ℝ) ^ (-(1 / 1000 : ℝ)) < δ := hδ_lo
        rw [show -(1 / 1000 : ℝ) = (-1 / 1000 : ℝ) by norm_num] at h2
        nlinarith [hrpow_pos (1 / 1000 : ℝ)]
      have hll := Real.log_le_log (div_pos one_pos hδ_pos) hinv
      rw [Real.log_rpow hk0] at hll
      linarith
    have heps_sq : 1 / ε ^ 2 ≤ (k : ℝ) ^ (2 / 1000 : ℝ) := by
      have hinv : 1 / ε ≤ (k : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [one_div, inv_le_iff_one_le_mul₀ hε_pos]
        have h1 : (k : ℝ) ^ (-1 / 1000 : ℝ) * (k : ℝ) ^ (1 / 1000 : ℝ) = 1 := by
          rw [← Real.rpow_add hk0]; norm_num
        have h2 : (k : ℝ) ^ (-(1 / 1000 : ℝ)) < ε := hε_lo
        rw [show -(1 / 1000 : ℝ) = (-1 / 1000 : ℝ) by norm_num] at h2
        nlinarith [hrpow_pos (1 / 1000 : ℝ)]
      calc 1 / ε ^ 2 = (1 / ε) ^ 2 := by ring
        _ ≤ ((k : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
        _ = (k : ℝ) ^ (2 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 1000 : ℝ)) 2, ← Real.rpow_mul hk0.le]
          congr 1; norm_num
    have hlog_bd : Real.log (1 / δ) ≤ (k : ℝ) ^ (1 / 200 : ℝ) := by
      have h1 : (1 / 1000 : ℝ) * Real.log k ≤ (1 / 1000 : ℝ) * (200 * (k : ℝ) ^ (1 / 200 : ℝ)) := by
        gcongr
      linarith [hrpow_pos (1 / 200 : ℝ)]
    have hbound : Real.log (1 / δ) / (100000 * ε ^ 2) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
      calc Real.log (1 / δ) / (100000 * ε ^ 2)
          = Real.log (1 / δ) * (1 / ε ^ 2) / 100000 := by ring
        _ ≤ (k : ℝ) ^ (1 / 200 : ℝ) * (k : ℝ) ^ (2 / 1000 : ℝ) / 100000 := by
          gcongr
        _ = (k : ℝ) ^ (7 / 1000 : ℝ) / 100000 := by
          rw [← Real.rpow_add hk0]; norm_num
        _ ≤ (k : ℝ) ^ (7 / 1000 : ℝ) := div_le_self (hrpow_pos _).le (by norm_num)
        _ ≤ (k : ℝ) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
    exact hbound.trans hq_big
  -- Case 2: `q < k ^ (1 / 100)`
  push Not at hq_big
  -- Step 1: lower-bound `n ≥ k / 2` from `2 ^ k ≤ (3 / 2) * 2 ^ n * L`
  have hn_half : (k : ℝ) / 2 ≤ n := by
    have hk9 : (k : ℝ) ^ (9 / 10 : ℝ) ≤ (k : ℝ) / 10 := by
      have h10 : (10 : ℝ) ≤ (k : ℝ) ^ (1 / 10 : ℝ) := by
        have h4 := hrpow_base4 100 (by norm_num)
        have hpow4 : (10 : ℝ) ≤ (4 : ℝ) ^ 100 := by
          have : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 100 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          linarith [show (10 : ℝ) ≤ (4 : ℝ) ^ 2 by norm_num]
        have heq : ((100 : ℕ) : ℝ) / 1000 = 1 / 10 := by norm_num
        rw [heq] at h4
        exact hpow4.trans h4
      calc (k : ℝ) ^ (9 / 10 : ℝ)
          = (k : ℝ) ^ (9 / 10 : ℝ) * 1 := by ring
        _ ≤ (k : ℝ) ^ (9 / 10 : ℝ) * ((k : ℝ) ^ (1 / 10 : ℝ) / 10) := by
          gcongr; exact (one_le_div (by norm_num)).2 h10
        _ = (k : ℝ) ^ (9 / 10 + 1 / 10 : ℝ) / 10 := by
          rw [mul_div_assoc', ← Real.rpow_add hk0]
        _ = (k : ℝ) / 10 := by norm_num
    have h2n_le : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (1 + (n : ℝ) + (k : ℝ) / 10) := by
      have hL_bd : (L : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 10) :=
        hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk9)
      have h1 : (3 / 2 : ℝ) * (2 : ℝ) ^ (n : ℝ) * L ≤
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 10) := by
        gcongr; norm_num
      have h2 : (2 : ℝ) ^ (k : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (n : ℝ) * L := by
        simpa [Real.rpow_natCast] using h2k_le
      have h3 := h2.trans h1
      rwa [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)] at h3
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) h2n_le
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    have hk_le : (k : ℝ) ≤ 1 + (n : ℝ) + (k : ℝ) / 10 := by
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact le_of_mul_le_mul_right hlog hl2
    have hk_ge10 : (10 : ℝ) ≤ k := by
      have hpow : (10 : ℝ) ≤ (2 : ℝ) ^ 2000 :=
        (by norm_num : (10 : ℝ) ≤ (2 : ℝ) ^ 4).trans
          (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact hpow.trans hk_big.le
    have h10k : (10 : ℝ) * k ≤ 10 + 10 * n + k := by
      calc (10 : ℝ) * k ≤ 10 * (1 + (n : ℝ) + (k : ℝ) / 10) := by
            exact mul_le_mul_of_nonneg_left hk_le (by norm_num)
        _ = 10 + 10 * n + k := by ring
    have h4k : (10 : ℝ) ≤ 4 * (k : ℝ) :=
      (by norm_num : (10 : ℝ) ≤ 4 * 10).trans
        (mul_le_mul_of_nonneg_left hk_ge10 (by norm_num))
    have h5k : 5 * (k : ℝ) ≤ 5 * ((n : ℝ) * 2) := by
      calc 5 * (k : ℝ) = 10 * (k : ℝ) - (k : ℝ) - 4 * (k : ℝ) := by ring
        _ ≤ (10 + 10 * (n : ℝ) + (k : ℝ)) - (k : ℝ) - 10 :=
            sub_le_sub (sub_le_sub_right h10k _) h4k
        _ = 5 * ((n : ℝ) * 2) := by ring
    exact (div_le_iff₀ (by norm_num)).2 (le_of_mul_le_mul_left h5k (by norm_num))
  -- Step 2: set up amplified error `δ' := min δ (1 / 1000)` with `t ∈ {1, 481}`
  let δ' : ℝ := min δ (1 / 1000)
  let t : ℕ := if δ ≤ 1 / 1000 then 1 else 481
  let q' : ℕ := t * q
  let dec' : Fin k → Fin L → D.RShared → (Fin t → D.RLocal) → DecisionTree (Fin n) Bool :=
    fun i j rS rs =>
      if _ : δ ≤ 1 / 1000 then D.dec i j rS (rs 0)
      else majTree t fun l => D.dec i j rS (rs l)
  have ht_pos : 1 ≤ t := by dsimp [t]; split_ifs <;> omega
  have ht_le : t ≤ 481 := by dsimp [t]; split_ifs <;> omega
  have hdec'_depth : ∀ i j rS rs, (dec' i j rS rs).depth ≤ q' := by
    intro i j rS rs
    dsimp [dec', q']
    split_ifs with h
    · have hq'1 : q ≤ t * q := by
        rw [show t = 1 by simp only [t, h, ↓reduceIte], one_mul]
      exact (D.depth_le i j rS (rs 0)).trans hq'1
    · exact depth_majTree_le _ fun l => D.depth_le i j rS (rs l)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_le : δ' ≤ 1 / 1000 := min_le_right _ _
  have hδ'_lo : (k : ℝ) ^ (-1 / 200 : ℝ) < δ' := by
    have h1000 : (k : ℝ) ^ (-1 / 200 : ℝ) < 1 / 1000 := by
      have h4 := hrpow_base4 5 (by norm_num)
      have h1024 : (1024 : ℝ) ≤ (k : ℝ) ^ (1 / 200 : ℝ) := by
        norm_num at h4
        simpa [show (5 : ℝ) / 1000 = 1 / 200 by norm_num] using h4
      rw [show (-1 / 200 : ℝ) = -(1 / 200 : ℝ) by norm_num, Real.rpow_neg hk0.le,
        inv_lt_comm₀ (hrpow_pos _) (by norm_num)]
      linarith
    have hδ_lt : (k : ℝ) ^ (-1 / 200 : ℝ) < δ := by
      have hcmp : (k : ℝ) ^ (-1 / 200 : ℝ) ≤ (k : ℝ) ^ (-(1 / 1000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      exact lt_of_le_of_lt hcmp hδ_lo
    exact lt_min hδ_lt h1000
  have hδ_le_δ' : Real.log (1 / δ) ≤ Real.log (1 / δ') :=
    Real.log_le_log (div_pos one_pos hδ_pos) (one_div_le_one_div_of_le hδ'_pos (min_le_left _ _))
  -- Amplify local computation for any `(w, m, j, rS)`
  let rsPMF : PMF (Fin t → D.RLocal) :=
    Cslib.Probability.PMF.pi fun _ => PMF.uniformOfFintype D.RLocal
  have hamp_err {w : BitString n} {m : BitString k} {j : Fin L} {rS : D.RShared}
      (hloc : LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m δ) :
      ∀ i : Fin k,
        (rsPMF.toOuterMeasure {rs | (dec' i j rS rs).eval w ≠ m i}).toReal ≤ δ' := by
    intro i
    by_cases hsmall : δ ≤ 1 / 1000
    · have hδ'eq : δ' = δ := min_eq_left hsmall
      rw [hδ'eq]
      have hsub_dec : {rs : Fin t → D.RLocal | (dec' i j rS rs).eval w ≠ m i} =
          {rs | (D.dec i j rS (rs 0)).eval w ≠ m i} := by
        ext rs; simp only [Set.mem_ofPred_eq, dec', hsmall, ↓reduceDIte]
      have hcoord : (rsPMF.toOuterMeasure {rs | (D.dec i j rS (rs 0)).eval w ≠ m i}).toReal =
          ((univ.filter fun rL : D.RLocal => (D.dec i j rS rL).eval w ≠ m i).card : ℝ) /
            Fintype.card D.RLocal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        let f : D.RLocal → ℝ := fun rL => if (D.dec i j rS rL).eval w ≠ m i then 1 else 0
        trans ∑ rs : Fin t → D.RLocal,
            ((Cslib.Probability.PMF.pi fun _ : Fin t =>
              PMF.uniformOfFintype D.RLocal) rs).toReal * f (rs 0)
        · refine Finset.sum_congr rfl fun rs _ => ?_
          simp only [Set.mem_ofPred_eq, f, rsPMF]
          by_cases hne : (D.dec i j rS (rs 0)).eval w ≠ m i <;> simp [hne]
        · rw [Cslib.Probability.PMF.sum_pi_mul_eval
            (fun _ : Fin t => PMF.uniformOfFintype D.RLocal) 0 f]
          simp only [f, mul_ite, mul_one, mul_zero, PMF.uniformOfFintype_apply,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hsub_dec, hcoord]
      exact (locallyComputes_iff_error_le (fun i rL => (D.dec i j rS rL).eval w) m δ).1 hloc i
    · rw [locallyComputes_iff] at hloc
      have hδ'eq : δ' = 1 / 1000 := min_eq_right (le_of_not_ge hsmall)
      have ht481 : t = 481 := by simp only [t, hsmall, ↓reduceIte]
      rw [hδ'eq]
      have hsub_dec : {rs : Fin t → D.RLocal | (dec' i j rS rs).eval w ≠ m i} =
          {rs | decide (t / 2 + 1 ≤
            #{l : Fin t | (D.dec i j rS (rs l)).eval w = true}) ≠ m i} := by
        ext rs; simp only [Set.mem_ofPred_eq, dec', hsmall, ↓reduceDIte, eval_majTree]
      rw [hsub_dec]
      refine (majTree_failure_le_large (fun rL => (D.dec i j rS rL).eval w) (m i)
        hδ_hi (hloc i) t).trans ?_
      rw [ht481]
      exact exp_neg_481_le
  -- Step 3: Choose `γ = (3 / 2) * ε`, Hoeffding tail on `BSC_{1/2 - γ}^n`
  let γ : ℝ := (3 / 2 : ℝ) * ε
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 3 / 8 := by dsimp [γ]; linarith
  let pI : I := ⟨1 / 2 - γ, by linarith, by linarith⟩
  have hpI_pos : 0 < (pI : ℝ) := by dsimp [pI]; linarith
  have hpI_lt1 : (pI : ℝ) < 1 := by dsimp [pI]; linarith
  have htail : ((bscNoisePMF n pI).toOuterMeasure
      {z : BitString n | 1 / 2 - ε < (BitString.weight z : ℝ) / n}).toReal ≤ 1 / 100 :=
    largeEps_tail_le hk0 hn0 hrpow_base4 hn_half hε_lo hε_hi hε_pos
  -- Steps 4 & 5: Average over `(m, rS, j)` and filter useful messages `M₀`
  obtain ⟨rS, j₀, hM₀_card⟩ := largeEps_choose_rS_j0 hn0 enc hL1 D hD pI htail
  let E (m : BitString k) : Set (BitString n) :=
    {z | LocallyComputes (fun i rL => (D.dec i j₀ rS rL).eval (enc m + z)) m δ}
  let M₀ : Finset (BitString k) := univ.filter fun m =>
    3 / (10 * (L : ℝ)) ≤ ((bscNoisePMF n pI).toOuterMeasure (E m)).toReal
  have hM₀_card' : (3 / (10 * (L : ℝ))) * (2 : ℝ) ^ k ≤ M₀.card := hM₀_card
  have hM₀_ne : M₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, Nat.cast_zero] at hM₀_card'
    have hpos : (0 : ℝ) < (3 / (10 * (L : ℝ))) * (2 : ℝ) ^ k := by positivity
    linarith
  -- Step 6: Apply KL-fixing (`kl_fixing_partialAssign`) for each `m ∈ M₀`
  let Dpar : ℝ := 2 * (k : ℝ) ^ (9 / 10 : ℝ)
  let τ : ℝ := 2 * δ' ^ 2
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hlog_10_3 : Real.log (10 / 3 : ℝ) ≤ (k : ℝ) ^ (9 / 10 : ℝ) := by
    have h1 : Real.log (10 / 3 : ℝ) ≤ 10 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : (4 : ℝ) ^ 900 ≤ (k : ℝ) ^ (9 / 10 : ℝ) := by
      have h4 := hrpow_base4 900 (by norm_num)
      rwa [show ((900 : ℕ) : ℝ) / 1000 = 9 / 10 by norm_num] at h4
    have h43 : (10 / 3 : ℝ) ≤ (4 : ℝ) ^ 900 :=
      (by norm_num : (10 / 3 : ℝ) ≤ (4 : ℝ) ^ 1).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact h1.trans ((by norm_num : (10 / 3 : ℝ) - 1 ≤ 10 / 3).trans (h43.trans h2))
  have hD_E : ∀ m ∈ M₀,
      0 < ((bscNoisePMF n pI).toOuterMeasure (E m)).toReal ∧
        -Real.log ((bscNoisePMF n pI).toOuterMeasure (E m)).toReal ≤ Dpar := by
    intro m hm
    have hm' : 3 / (10 * (L : ℝ)) ≤ ((bscNoisePMF n pI).toOuterMeasure (E m)).toReal :=
      (Finset.mem_filter.1 hm).2
    have hpos : 0 < ((bscNoisePMF n pI).toOuterMeasure (E m)).toReal :=
      lt_of_lt_of_le (by positivity) hm'
    refine ⟨hpos, ?_⟩
    have h1 := Real.log_le_log (by positivity) hm'
    have hlogL : Real.log L ≤ (k : ℝ) ^ (9 / 10 : ℝ) := by
      have hL_le := Real.log_le_log (by exact_mod_cast hL1) hL
      rw [Real.log_rpow (by norm_num)] at hL_le
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      exact hL_le.trans (mul_le_of_le_one_right (hrpow_pos _).le hl2)
    have hneg : -Real.log (3 / (10 * (L : ℝ))) = Real.log (10 / 3 : ℝ) + Real.log L := by
      rw [← Real.log_inv, inv_div, show 10 * (L : ℝ) / 3 = (10 / 3 : ℝ) * L by ring,
        Real.log_mul (by norm_num) (by positivity)]
    linarith
  have htrees_depth (m : BitString k) (x : Fin k × (Fin t → D.RLocal)) :
      (shiftOracleTree (enc m) (dec' x.1 j₀ rS x.2)).depth ≤ q' := by
    rw [depth_shiftOracleTree]
    exact hdec'_depth x.1 j₀ rS x.2
  have hkl_choose (m : BitString k) : ∃ ρ : PartialAssignment (Fin n),
      (m ∈ M₀ → 0 < assignCondProb pI ρ (E m) ∧
        ((ρ.freeᶜ).card : ℝ) ≤ q' * (Dpar / τ) ∧
        ∀ (i : Fin k) (rs : Fin t → D.RLocal),
          |eventCondProb pI ρ (E m)
              {z | (shiftOracleTree (enc m) (dec' i j₀ rS rs)).eval z = true} -
            assignCondProb pI ρ
              {z | (shiftOracleTree (enc m) (dec' i j₀ rS rs)).eval z = true}| ≤ δ') := by
    by_cases hm : m ∈ M₀
    · obtain ⟨ρ, hρE, hcard, hbound⟩ := kl_fixing_partialAssign hpI_pos hpI_lt1 (E m)
        (fun x : Fin k × (Fin t → D.RLocal) => shiftOracleTree (enc m) (dec' x.1 j₀ rS x.2))
        (htrees_depth m) hτ_pos (hD_E m hm).1 (hD_E m hm).2
      refine ⟨ρ, fun _ => ⟨hρE, hcard, fun i rs => ?_⟩⟩
      have hs : Real.sqrt (τ / 2) = δ' := by
        dsimp [τ]
        rw [show 2 * δ' ^ 2 / 2 = δ' ^ 2 by ring, Real.sqrt_sq hδ'_pos.le]
      simpa [hs] using hbound (i, rs)
    · exact ⟨PartialAssignment.empty, fun h => absurd h hm⟩
  choose ρ_m hρ_m using hkl_choose
  -- Step 7: Trench warfare on `(wordPart (enc m) (ρ_m m))`
  let b : ℕ := Nat.floor ((k : ℝ) ^ (93 / 100 : ℝ))
  have hb_bound : ∀ m ∈ M₀, (wordPart (enc m) (ρ_m m)).support.card ≤ b := by
    intro m hm
    have hcard := (hρ_m m hm).2.1
    rw [wordPart_support]
    have h481 : (481 : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
      have h4 := hrpow_base4 10 (by norm_num)
      rw [show ((10 : ℕ) : ℝ) / 1000 = 1 / 100 by norm_num] at h4
      exact (by norm_num : (481 : ℝ) ≤ (4 : ℝ) ^ 10).trans h4
    have hq'_le : (q' : ℝ) ≤ (k : ℝ) ^ (1 / 50 : ℝ) := by
      have hq'1 : (q' : ℝ) ≤ 481 * (q : ℝ) := by
        dsimp [q']; exact_mod_cast Nat.mul_le_mul_right q ht_le
      calc (q' : ℝ) ≤ 481 * (q : ℝ) := hq'1
        _ ≤ (k : ℝ) ^ (1 / 100 : ℝ) * (k : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul h481 hq_big.le (by positivity) (by positivity)
        _ = (k : ℝ) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_add hk0]; congr 1; norm_num
    have hτ_ge : (k : ℝ) ^ (-1 / 100 : ℝ) ≤ τ / 2 := by
      have h1 : (k : ℝ) ^ (-1 / 100 : ℝ) = ((k : ℝ) ^ (-1 / 200 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (-1 / 200 : ℝ)) 2, ← Real.rpow_mul hk0.le]
        congr 1; norm_num
      dsimp [τ]
      rw [show 2 * δ' ^ 2 / 2 = δ' ^ 2 by ring, h1]
      exact pow_le_pow_left₀ (hrpow_pos _).le hδ'_lo.le 2
    have hDτ : Dpar / τ ≤ (k : ℝ) ^ (91 / 100 : ℝ) := by
      calc Dpar / τ = (k : ℝ) ^ (9 / 10 : ℝ) / (τ / 2) := by dsimp [Dpar]; ring
        _ ≤ (k : ℝ) ^ (9 / 10 : ℝ) / (k : ℝ) ^ (-1 / 100 : ℝ) := by gcongr
        _ = (k : ℝ) ^ (91 / 100 : ℝ) := by
            rw [← Real.rpow_sub hk0]; congr 1; norm_num
    have hprod : ((ρ_m m).freeᶜ).card ≤ (k : ℝ) ^ (93 / 100 : ℝ) := by
      calc (((ρ_m m).freeᶜ).card : ℝ) ≤ (q' : ℝ) * (Dpar / τ) := hcard
        _ ≤ (k : ℝ) ^ (1 / 50 : ℝ) * (k : ℝ) ^ (91 / 100 : ℝ) :=
            mul_le_mul hq'_le hDτ (by positivity) (by positivity)
        _ = (k : ℝ) ^ (93 / 100 : ℝ) := by
            rw [← Real.rpow_add hk0]; congr 1; norm_num
    exact Nat.le_floor hprod
  let α : ℝ := (k : ℝ) ^ (-3 / 100 : ℝ)
  have hα_pos : 0 < α := hrpow_pos _
  have hα_le1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (by norm_num)
  obtain ⟨M', σStar, σPriv, hM'_sub, hM'_ne, hM'_sz, hcomb_eq, _, hlight⟩ :=
    trench_warfare_aux hα_pos hα_le1 b M₀ hM₀_ne PartialAssignment.empty
      (fun m => wordPart (enc m) (ρ_m m)) (fun _ _ j hj => by simp at hj) hb_bound
  have hcomb_eq' : ∀ m ∈ M', combinePartial σStar (σPriv m) = wordPart (enc m) (ρ_m m) := by
    intro m hm
    have h := hcomb_eq m hm
    rw [combinePartial_empty_left] at h
    exact h
  have hM'_pos : (0 : ℝ) < M'.card := Nat.cast_pos.mpr (Finset.card_pos.2 hM'_ne)
  -- Check `q' * (2 * α) ≤ 1 / 100`
  have hq'_alpha : (q' : ℝ) * (2 * α) ≤ 1 / 100 := by
    have h481 : (481 : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
      have h4 := hrpow_base4 10 (by norm_num)
      rw [show ((10 : ℕ) : ℝ) / 1000 = 1 / 100 by norm_num] at h4
      exact (by norm_num : (481 : ℝ) ≤ (4 : ℝ) ^ 10).trans h4
    have hq'_le : (q' : ℝ) ≤ (k : ℝ) ^ (1 / 50 : ℝ) := by
      have hq'1 : (q' : ℝ) ≤ 481 * (q : ℝ) := by
        dsimp [q']; exact_mod_cast Nat.mul_le_mul_right q ht_le
      calc (q' : ℝ) ≤ 481 * (q : ℝ) := hq'1
        _ ≤ (k : ℝ) ^ (1 / 100 : ℝ) * (k : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul h481 hq_big.le (by positivity) (by positivity)
        _ = (k : ℝ) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_add hk0]; congr 1; norm_num
    have h200 : (200 : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by linarith
    calc (q' : ℝ) * (2 * α)
        ≤ (k : ℝ) ^ (1 / 50 : ℝ) * (2 * (k : ℝ) ^ (-3 / 100 : ℝ)) := by gcongr
      _ = 2 * ((k : ℝ) ^ (1 / 50 : ℝ) * (k : ℝ) ^ (-3 / 100 : ℝ)) := by ring
      _ = 2 * (k : ℝ) ^ (-1 / 100 : ℝ) := by
          rw [← Real.rpow_add hk0]; congr 2; norm_num
      _ ≤ 2 * (1 / 200 : ℝ) := by
          gcongr
          rw [show (-1 / 100 : ℝ) = -(1 / 100 : ℝ) by norm_num, Real.rpow_neg hk0.le]
          rw [inv_le_iff_one_le_mul₀ (hrpow_pos _)]
          linarith
      _ = 1 / 100 := by norm_num
  -- Check Raz-Holenstein defect `√((k * log 2 - log M'.card) / (2 * k)) ≤ 1 / 100`
  have hraz_bd : Real.sqrt ((k * Real.log 2 - Real.log M'.card) / (2 * k)) ≤ 1 / 100 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hdefect₀ : k * Real.log 2 - Real.log M₀.card ≤ Dpar := by
      have h2k_M : Real.log ((3 / (10 * (L : ℝ))) * (2 : ℝ) ^ k) ≤ Real.log M₀.card :=
        Real.log_le_log (by positivity) hM₀_card'
      have hlogL : Real.log L ≤ (k : ℝ) ^ (9 / 10 : ℝ) := by
        have hL_le := Real.log_le_log (by exact_mod_cast hL1) hL
        rw [Real.log_rpow (by norm_num)] at hL_le
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
        exact hL_le.trans (mul_le_of_le_one_right (hrpow_pos _).le hl2)
      have hrew : Real.log ((3 / (10 * (L : ℝ))) * (2 : ℝ) ^ k) =
          k * Real.log 2 - (Real.log (10 / 3 : ℝ) + Real.log L) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_div (by norm_num) (by norm_num)]
        ring
      rw [hrew] at h2k_M
      have h1 : k * Real.log 2 - Real.log M₀.card ≤ Real.log (10 / 3 : ℝ) + Real.log L := by
        linarith
      exact h1.trans ((add_le_add hlog_10_3 hlogL).trans_eq (by dsimp [Dpar]; ring))
    have hM₀_pos : (0 : ℝ) < M₀.card := Nat.cast_pos.mpr (Finset.card_pos.2 hM₀_ne)
    have hlogM' : Real.log (α ^ b * M₀.card) ≤ Real.log M'.card :=
      Real.log_le_log (mul_pos (pow_pos hα_pos b) hM₀_pos) hM'_sz
    rw [Real.log_mul (pow_pos hα_pos b).ne' hM₀_pos.ne', Real.log_pow] at hlogM'
    have hneg_α : -Real.log α = (3 / 100 : ℝ) * Real.log k := by
      dsimp [α]
      rw [Real.log_rpow hk0]
      ring
    have hb_rpow : (b : ℝ) * (-Real.log α) ≤ (k : ℝ) ^ (94 / 100 : ℝ) := by
      have hbR : (b : ℝ) ≤ (k : ℝ) ^ (93 / 100 : ℝ) := Nat.floor_le (hrpow_pos _).le
      have h3 : (3 / 100 : ℝ) * Real.log k ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
        have hk00 : 0 ≤ (k : ℝ) ^ (1 / 100 : ℝ) := (hrpow_pos _).le
        linarith [hlogk_le100]
      rw [hneg_α]
      calc (b : ℝ) * ((3 / 100 : ℝ) * Real.log k)
          ≤ (k : ℝ) ^ (93 / 100 : ℝ) * (k : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul hbR h3 (by positivity) (by positivity)
        _ = (k : ℝ) ^ (94 / 100 : ℝ) := by
            rw [← Real.rpow_add hk0]; congr 1; norm_num
    have hdef_all : k * Real.log 2 - Real.log M'.card ≤ 3 * (k : ℝ) ^ (94 / 100 : ℝ) := by
      have hk94 : (k : ℝ) ^ (9 / 10 : ℝ) ≤ (k : ℝ) ^ (94 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      have hbound1 : k * Real.log 2 - Real.log M'.card ≤
          (k * Real.log 2 - Real.log M₀.card) + (b : ℝ) * (-Real.log α) := by
        linarith [hlogM']
      calc k * Real.log 2 - Real.log M'.card
          ≤ (k * Real.log 2 - Real.log M₀.card) + (b : ℝ) * (-Real.log α) := hbound1
        _ ≤ Dpar + (k : ℝ) ^ (94 / 100 : ℝ) := add_le_add hdefect₀ hb_rpow
        _ ≤ 2 * (k : ℝ) ^ (94 / 100 : ℝ) + (k : ℝ) ^ (94 / 100 : ℝ) := by
            dsimp [Dpar]; gcongr
        _ = 3 * (k : ℝ) ^ (94 / 100 : ℝ) := by ring
    have hk06 : (20000 : ℝ) ≤ (k : ℝ) ^ (6 / 100 : ℝ) := by
      have h4 := hrpow_base4 60 (by norm_num)
      rw [show ((60 : ℕ) : ℝ) / 1000 = 6 / 100 by norm_num] at h4
      have h20k : (20000 : ℝ) ≤ (4 : ℝ) ^ 60 :=
        (by norm_num : (20000 : ℝ) ≤ (4 : ℝ) ^ 8).trans
          (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact h20k.trans h4
    calc (k * Real.log 2 - Real.log M'.card) / (2 * k)
        ≤ (3 * (k : ℝ) ^ (94 / 100 : ℝ)) / (2 * k) := by gcongr
      _ = (3 / 2 : ℝ) * (k : ℝ) ^ (-6 / 100 : ℝ) := by
        rw [div_eq_mul_inv, show (2 * (k : ℝ))⁻¹ = (1 / 2 : ℝ) * (k : ℝ)⁻¹ by ring,
          ← Real.rpow_neg_one (k : ℝ)]
        calc 3 * (k : ℝ) ^ (94 / 100 : ℝ) * ((1 / 2 : ℝ) * (k : ℝ) ^ (-1 : ℝ))
            = (3 / 2 : ℝ) * ((k : ℝ) ^ (94 / 100 : ℝ) * (k : ℝ) ^ (-1 : ℝ)) := by ring
          _ = (3 / 2 : ℝ) * (k : ℝ) ^ (-6 / 100 : ℝ) := by
            rw [← Real.rpow_add hk0]; norm_num
      _ ≤ (3 / 2 : ℝ) * (1 / 20000 : ℝ) := by
        gcongr
        rw [show (-6 / 100 : ℝ) = -(6 / 100 : ℝ) by norm_num, Real.rpow_neg hk0.le,
          inv_le_iff_one_le_mul₀ (hrpow_pos _)]
        linarith
      _ ≤ (1 / 100 : ℝ) ^ 2 := by norm_num
  -- Step 8: Define coin distinguisher `T (m, i, rs) x` and compute averages under `pI` and `1/2`
  let qHalf : I := ⟨1 / 2, by norm_num⟩
  let T (m : BitString k) (i : Fin k) (rs : Fin t → D.RLocal) (x : BitString q') : Bool :=
    decide (evalWithNoiseTape (enc m) (ρ_m m) (dec' i j₀ rS rs) x 0 ≠ m i)
  have hb_avg : ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → D.RLocal,
      (rsPMF rs).toReal *
        ((bscNoisePMF q' pI).toOuterMeasure {x | T m i rs x = true}).toReal ≤
      (M'.card : ℝ) * k * (2 * δ') :=
    largeEps_hb_avg enc rsPMF (fun i rs => dec' i j₀ rS rs)
      (fun i rs => hdec'_depth i j₀ rS rs) pI hpI_pos hpI_lt1 E M₀ M' hM'_sub
      ρ_m Dpar τ δ' hρ_m fun _ hz i => hamp_err hz i
  have ha_avg : (12 / 25 : ℝ) * ((M'.card : ℝ) * k) ≤
      ∑ m ∈ M', ∑ i : Fin k, ∑ rs : Fin t → D.RLocal,
        (rsPMF rs).toReal *
          ((bscNoisePMF q' qHalf).toOuterMeasure {x | T m i rs x = true}).toReal :=
    largeEps_ha_avg hk enc rsPMF (fun i rs => dec' i j₀ rS rs)
      (fun i rs => hdec'_depth i j₀ rS rs) ρ_m M' hM'_ne σStar σPriv hcomb_eq'
      hα_pos hlight hq'_alpha hraz_bd
  -- Step 9: Markov over `(m ∈ M', i, rs)` to find deterministic `(m*, i*, rs*)`
  obtain ⟨mStar, _, iStar, rsStar, ha_good, hb_good⟩ :=
    largeEps_markov_witness hk rsPMF M' hM'_ne T δ' hδ'_pos ha_avg hb_avg
  -- Step 10: Apply `coinProblem_kl_lower_bound` to `T mStar iStar rsStar`
  have hkl_coin := coinProblem_kl_lower_bound (T mStar iStar rsStar) hγ0 hγ1 hδ'_pos hδ'_le
    ha_good hb_good
  have hfinal : Real.log (1 / δ) / (100000 * ε ^ 2) ≤ q := by
    have hq'R : (q' : ℝ) ≤ 481 * (q : ℝ) := by
      dsimp [q']; exact_mod_cast Nat.mul_le_mul_right q ht_le
    have h1 : Real.log (1 / δ') / (60 * γ ^ 2) ≤ 481 * (q : ℝ) := hkl_coin.trans hq'R
    have h2 : Real.log (1 / δ') / (481 * (60 * γ ^ 2)) ≤ q := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have h3 : 481 * (60 * γ ^ 2) = 64935 * ε ^ 2 := by dsimp [γ]; ring
    rw [h3] at h2
    have h4 : Real.log (1 / δ) / (100000 * ε ^ 2) ≤ Real.log (1 / δ') / (64935 * ε ^ 2) := by
      calc Real.log (1 / δ) / (100000 * ε ^ 2)
          ≤ Real.log (1 / δ') / (100000 * ε ^ 2) :=
            div_le_div_of_nonneg_right hδ_le_δ' (by positivity)
        _ ≤ Real.log (1 / δ') / (64935 * ε ^ 2) := by
            gcongr
            · exact Real.log_nonneg ((one_le_div hδ'_pos).2 (by linarith))
            · norm_num
    exact h4.trans h2
  exact hfinal

/-! ### Hadamard optimality corollary (Section 1.1.1) -/

/-- The Hadamard code viewed as a map `BitString k → BitString (2 ^ k)`. -/
noncomputable def hadamardCodeword {k : ℕ} (m : BitString k) : BitString (2 ^ k) :=
  let e := Fintype.equivFin (BitString k)
  fun j => hadamardEnc m (e.symm (j.cast (by simp [Fintype.card_bool])))

/-- **Hadamard optimality corollary**: for the Hadamard code `Enc^Had : {0,1}^k → {0,1}^{2^k}`,
every `(1/2 - ε, L, q, δ)`-local list-decoder with `L ≤ 2 ^ (k ^ (9 / 10))`,
`ε ∈ (k ^ (-ν), 1 / 4)`, and `δ ∈ (k ^ (-ν), 1 / 3)` must make
`q ≥ Real.log (1 / δ) / (c₁ * ε ^ 2)` queries (matching Goldreich–Levin up to constants). -/
theorem hadamard_large_eps_query_lower_bound :
    ∃ ν c₁ : ℝ, 0 < ν ∧ 0 < c₁ ∧
      ∀ {k L q : ℕ} (_hk : 0 < k) {ε δ : ℝ}
        (_hL : (L : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ (9 / 10 : ℝ)))
        (_hε_lo : (k : ℝ) ^ (-ν) < ε) (_hε_hi : ε < 1 / 4)
        (_hδ_lo : (k : ℝ) ^ (-ν) < δ) (_hδ_hi : δ < 1 / 3)
        (D : LocalListDecoder k (2 ^ k) L q),
        IsLocalListDecoder (hadamardCodeword (k := k)) (1 / 2 - ε) δ D →
        Real.log (1 / δ) / (c₁ * ε ^ 2) ≤ q := by
  obtain ⟨ν, c₁, hν, hc₁, hthm⟩ := query_lower_bound_large_eps
  exact ⟨ν, c₁, hν, hc₁, fun {k L q} hk {ε δ} hL hε_lo hε_hi hδ_lo hδ_hi D hD =>
    hthm hk (pow_pos (by norm_num) k) (hadamardCodeword (k := k))
      hL hε_lo hε_hi hδ_lo hδ_hi D hD⟩

/-- Zero-length boundary witness for the `0 < k` guard in `query_lower_bound_large_eps`:
when `k = 0`, Mathlib's `Real.zero_rpow` evaluates `(0 : ℝ) ^ (-ν) = 0`, so all parameter
inequalities hold at `L = 1`, `ε = 1 / 8`, `δ = 1 / 6`, `q = 0`, and a `0`-query local
list-decoder exists vacuously on `Fin 0`, violating `Real.log (1 / δ) / (c₁ * ε ^ 2) ≤ 0`. -/
theorem query_lower_bound_large_eps_zero_length_counterexample :
    ∀ {ν c₁ : ℝ}, 0 < ν → 0 < c₁ →
      ∃ (n : ℕ) (enc : BitString 0 → BitString n) (ε δ : ℝ)
        (D : LocalListDecoder 0 n 1 0),
        0 < n ∧
        ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((0 : ℕ) : ℝ) ^ (9 / 10 : ℝ)) ∧
        ((0 : ℕ) : ℝ) ^ (-ν) < ε ∧ ε < 1 / 4 ∧
        ((0 : ℕ) : ℝ) ^ (-ν) < δ ∧ δ < 1 / 3 ∧
        IsLocalListDecoder enc (1 / 2 - ε) δ D ∧
        (0 : ℕ) < Real.log (1 / δ) / (c₁ * ε ^ 2) := by
  classical
  intro ν c₁ hν hc₁
  let enc : BitString 0 → BitString 1 := fun _ _ => false
  let D : LocalListDecoder 0 1 1 0 :=
    { RShared := PUnit
      RLocal := PUnit
      dec := fun i _ _ _ => Fin.elim0 i
      depth_le := fun i _ _ _ => Fin.elim0 i }
  refine ⟨1, enc, 1 / 8, 1 / 6, D, Nat.one_pos, ?_, ?_, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num), Real.rpow_zero, Nat.cast_one]
  · rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hν.ne')]
    norm_num
  · rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hν.ne')]
    norm_num
  · rw [isLocalListDecoder_iff]
    intro w m _
    have hloc : LocallyComputes (fun i rL => (D.dec i 0 PUnit.unit rL).eval w) m (1 / 6) := by
      rw [locallyComputes_iff]
      intro i
      exact Fin.elim0 i
    have hcard : (@Finset.filter D.RShared
        (fun rS => ∃ j : Fin 1,
          LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m (1 / 6))
        (Classical.decPred _) univ).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨PUnit.unit, ?_⟩
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => ⟨0, by simpa [h] using hloc⟩⟩
    rw [hcard, Nat.cast_one]
    simp only [D, Fintype.card_unique, Nat.cast_one, div_one]
    norm_num
  · rw [Nat.cast_zero, one_div, one_div, inv_inv]
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)

end Papers.lipics_itcs_2021_33
