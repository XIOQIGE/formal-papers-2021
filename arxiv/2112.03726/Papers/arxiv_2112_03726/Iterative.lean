module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom (with an appendix co-written
   by Bhavik Mehta), "On a density conjecture about unit fractions", arXiv:2112.03726 (v2),
   https://arxiv.org/abs/2112.03726. Original paper copyright (c) 2021 Thomas F. Bloom, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03726.Defs
public import Papers.arxiv_2112_03726.Fourier
public import Papers.arxiv_2112_03726.ShortInterval

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Iterative Pruning and Unit-Fraction Reciprocal-Sum Extraction

This module formalizes the iterative greedy pruning chain and the main technical unit-fraction
subset extraction proposition under standard Lean axioms for `arXiv:2112.03726v2`.

## Main declarations

- `Papers.arxiv_2112_03726.eventually_exists_subset_recSum_eq_one_div_mem_Icc`: for sufficiently
  large $N$, any smooth, $\omega$-regular set $A \subseteq [N^{1 - 1/\log\log N}, N]$ with
  $R(A) \ge 2 / y + (\log N)^{-1/200}$ and paired small divisors in $[y, z]$ contains a subset
  $S \subseteq A$ with $R(S) = 1 / d$ for some integer $d \in [y, z]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.03726v2`):
- Lines 147–157 and 565–579:
  `eventually_exists_subset_recSum_eq_one_div_mem_Icc`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2112_03726

/-! ### Iterative Pruning Chain and Proof of the Main Technical Proposition -/

section MainTechProp

private lemma exists_decreasing_pruned_chain
    {N : ℕ} {M : ℝ} (hM_lo : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M) (hM_hi : M ≤ (N : ℝ))
    (hL_pos : 0 < Real.log (N : ℝ))
    (hstep_gap : 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) + 1 / M ≤
      1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 250))
    (hL_500_lt_200 : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 500) <
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200))
    (hpisq : ∀ (M' α : ℝ) (D : Finset ℕ),
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M' → M' ≤ (N : ℝ) →
      2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) < α →
      (∀ n ∈ D, M' ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      α + 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) ≤ (recSum D : ℝ) →
      (∀ q ∈ primePowersIn D, (q : ℝ) ≤ M' / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) →
      ∃ B ⊆ D, α - 1 / M' ≤ (recSum B : ℝ) ∧ (recSum B : ℝ) < α ∧
        (∀ q ∈ primePowersIn B,
          1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt B q : ℝ)))
    {D : Finset ℕ} (hD_mem : ∀ n ∈ D, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ))
    (hD_q : ∀ q ∈ primePowersIn D, (q : ℝ) ≤ M / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100))
    (k₀ len : ℕ) (hk₀ : 1 ≤ k₀)
    (hlen_hi : ((k₀ + len : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 500))
    (hD_rec : 2 / (k₀ : ℝ) + 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) ≤ (recSum D : ℝ)) :
    ∃ seq : ℕ → Finset ℕ,
      (∀ i ≤ len, seq i ⊆ D) ∧
      (∀ i j, i ≤ j → j ≤ len → seq j ⊆ seq i) ∧
      (∀ i ≤ len, 2 / ((k₀ + i : ℕ) : ℝ) - 1 / M ≤ (recSum (seq i) : ℝ) ∧
        (recSum (seq i) : ℝ) < 2 / ((k₀ + i : ℕ) : ℝ)) ∧
      (∀ i ≤ len, ∀ q ∈ primePowersIn (seq i),
        1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt (seq i) q : ℝ)) := by
  induction len with
  | zero =>
    have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
    have hk₀_le : (k₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 500) := by simpa using hlen_hi
    have hα : 2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) < 2 / (k₀ : ℝ) :=
      div_lt_div_of_pos_left two_pos hk₀_pos (hk₀_le.trans_lt hL_500_lt_200)
    obtain ⟨B₀, hB₀D, hlo, hhi, hq⟩ := hpisq M (2 / (k₀ : ℝ)) D hM_lo hM_hi hα hD_mem hD_rec hD_q
    refine ⟨fun _ ↦ B₀, fun _ _ ↦ hB₀D, fun _ _ _ _ ↦ Subset.rfl, ?_, fun _ _ ↦ hq⟩
    intro i hi; rw [Nat.le_zero.mp hi, add_zero]; exact ⟨hlo, hhi⟩
  | succ len ih =>
    have hlen_hi' : ((k₀ + len : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 500) :=
      (Nat.cast_le.mpr (by omega)).trans hlen_hi
    obtain ⟨seq, hsubD, hanti, hrec, hq_ge⟩ := ih hlen_hi'
    set S_last := seq len
    have hlast_sub : S_last ⊆ D := hsubD len le_rfl
    have hk_next_pos : (0 : ℝ) < ((k₀ + (len + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hα_next : 2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) <
        2 / ((k₀ + (len + 1) : ℕ) : ℝ) :=
      div_lt_div_of_pos_left two_pos hk_next_pos (hlen_hi.trans_lt hL_500_lt_200)
    have hrec_next : 2 / ((k₀ + (len + 1) : ℕ) : ℝ) +
        1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) ≤ (recSum S_last : ℝ) := by
      have hprev := (hrec len le_rfl).1
      set u : ℝ := ((k₀ + len : ℕ) : ℝ)
      have hu_ge1 : (1 : ℝ) ≤ u := by
        dsimp [u]; exact_mod_cast (by omega : 1 ≤ k₀ + len)
      have hu_pos : 0 < u := by linarith
      have hu1_eq : ((k₀ + (len + 1) : ℕ) : ℝ) = u + 1 := by dsimp [u]; push_cast; ring
      rw [hu1_eq]
      have hdiff : 2 / u - 2 / (u + 1) = 2 / (u * (u + 1)) := by
        field_simp [hu_pos.ne', (by linarith : u + 1 ≠ 0)]; ring
      have hprod_le : u * (u + 1) ≤ 2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 250) := by
        have hu_sq : u ^ 2 ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 250) := by
          have h1 := pow_le_pow_left₀ hu_pos.le hlen_hi' 2
          rw [← Real.rpow_natCast (Real.log (N : ℝ) ^ ((1 : ℝ) / 500)) 2,
            ← Real.rpow_mul hL_pos.le,
            show ((1 : ℝ) / 500) * ((2 : ℕ) : ℝ) = (1 : ℝ) / 250 by norm_num] at h1
          exact h1
        nlinarith
      have hgap_ge : 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 250) ≤ 2 / (u * (u + 1)) := by
        have h1 := div_le_div_of_nonneg_left two_pos.le (by positivity) hprod_le
        have h2 : 2 / (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 250)) =
            1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 250) := by ring
        linarith
      linarith
    obtain ⟨B_next, hB_sub, hlo, hhi, hq_next⟩ :=
      hpisq M (2 / ((k₀ + (len + 1) : ℕ) : ℝ)) S_last hM_lo hM_hi hα_next
        (fun n hn ↦ hD_mem n (hlast_sub hn)) hrec_next
        (fun q hq ↦ hD_q q (primePowersIn_mono hlast_sub hq))
    let seq' : ℕ → Finset ℕ := fun i ↦ if i ≤ len then seq i else B_next
    refine ⟨seq', fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only [seq']; split_ifs with h
      · exact hsubD i h
      · exact hB_sub.trans hlast_sub
    · dsimp only [seq']
      by_cases hi_le : i ≤ len <;> by_cases hj_le : j ≤ len <;> simp only [hi_le, hj_le, ↓reduceIte]
      · exact hanti i j hij hj_le
      · exact hB_sub.trans (hanti i len hi_le le_rfl)
      · omega
      · exact Subset.rfl
    · dsimp only [seq']; split_ifs with h
      · exact hrec i h
      · have heq : i = len + 1 := by omega
        subst heq; exact ⟨hlo, hhi⟩
    · dsimp only [seq']; split_ifs with h
      · exact hq_ge i h
      · exact hq_next

private lemma recSum_ge_log_neg_101_of_bound {L M R : ℝ} {k : ℕ}
    (hL_gt1 : 1 < L) (hk_pos : 0 < k) (hk_le : (k : ℝ) ≤ L ^ ((1 : ℝ) / 500))
    (hinv_M : 1 / M ≤ 1 / L ^ ((1 : ℝ) / 500)) (hR : 2 / (k : ℝ) - 1 / M ≤ R) :
    L ^ (-(1 : ℝ) / 101) ≤ R := by
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have h1 : 2 / L ^ ((1 : ℝ) / 500) ≤ 2 / (k : ℝ) :=
    div_le_div_of_nonneg_left two_pos.le (Nat.cast_pos.mpr hk_pos) hk_le
  have h2 : L ^ (-(1 : ℝ) / 101) ≤ 1 / L ^ ((1 : ℝ) / 500) := by
    rw [one_div, ← Real.rpow_neg hL_pos.le, ← neg_div]
    exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by norm_num)
  have h3 : 2 / L ^ ((1 : ℝ) / 500) - 1 / L ^ ((1 : ℝ) / 500) = 1 / L ^ ((1 : ℝ) / 500) := by ring
  linarith

private lemma fourier_step_tech
    {c_four c₀ : ℝ} (hc_four : 0 < c_four)
    (hfour : ∀ (N M K η : ℝ) (k : ℕ) (A : Finset ℕ),
      N ^ ((3 : ℝ) / 4) ≤ M → M ≤ N → 1 ≤ k → (k : ℝ) ≤ c_four * M → 0 < η → η < 1 →
      N ^ ((3 : ℝ) / 4) ≤ K → K ≤ M / 2 → (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ N) →
      (2 : ℝ) / (k : ℝ) - 1 / M ≤ (recSum A : ℝ) → (recSum A : ℝ) < (2 : ℝ) / (k : ℝ) →
      k ∣ A.lcm id → (∀ q ∈ primePowersIn A, (q : ℝ) ≤
        c_four * min (M / (k : ℝ)) (η * M * K ^ 2 / (N ^ 2 * (Real.log N) ^ 2))) →
      (∀ a : ℝ, (M / Real.log N ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
          ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ a + K → ¬ (n : ℤ) ∣ x)
            (Classical.decPred _) A).card : ℝ)) ∨
        (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + K ∧
          ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
            ((@Finset.filter ℕ (fun n : ℕ ↦
              ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ a + K → ¬ (n : ℤ) ∣ y)
                (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
              η * M / (q : ℝ)) (Classical.decPred _) (primePowersIn A),
            (q : ℤ) ∣ x)) →
      (∃ S ⊆ A, recSum S = 1 / (k : ℚ)) ∧
        (2 : ℝ) ^ (c₀ * (A.card : ℝ)) ≤
          ((A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card : ℝ))
    {N : ℕ} (hN16 : 16 ≤ N) (hLL10 : 10 ≤ Real.log (Real.log (N : ℝ)))
    {z : ℝ} (hz_hi : z ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 500))
    (hsm_f1 : (1 / c_four) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 500) ≤
      (N : ℝ) ^ (5 / Real.log (Real.log (N : ℝ))))
    (hsm_f2 : (2 / c_four) * (Real.log (N : ℝ)) ^ ((201 : ℝ) / 100) ≤
      (N : ℝ) ^ ((1 / 5 : ℝ) / Real.log (Real.log (N : ℝ))))
    (hK_half : 2 * (Real.log (N : ℝ)) ^ (0 : ℝ) ≤
      (N : ℝ) ^ ((7 / 5 : ℝ) / Real.log (Real.log (N : ℝ))))
    {A D : Finset ℕ} (hDA : D ⊆ A)
    (hA_mem : ∀ n ∈ A, (N : ℝ) ^ (1 - 1 / Real.log (Real.log (N : ℝ))) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ (N : ℝ))
    (hA_smooth : ∀ n ∈ A, ∀ q : ℕ, IsPrimePow q → q ∣ n →
      (q : ℝ) ≤ (N : ℝ) ^ (1 - 6 / Real.log (Real.log (N : ℝ))))
    {k : ℕ} (hk1 : 1 ≤ k) (hkz : (k : ℝ) ≤ z)
    (hRD_lo : 2 / (k : ℝ) - 1 / ((N : ℝ) ^ (1 - 1 / Real.log (Real.log (N : ℝ)))) ≤
      (recSum D : ℝ))
    (hRD_hi : (recSum D : ℝ) < 2 / (k : ℝ))
    (hk_lcm : k ∣ D.lcm id)
    (hshort : ShortIntervalDivAt N ((N : ℝ) ^ (1 - 1 / Real.log (Real.log (N : ℝ)))) (7 / 5) D) :
    ∃ S ⊆ D, recSum S = 1 / (k : ℚ) := by
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  set M : ℝ := (N : ℝ) ^ (1 - 1 / LL)
  set K : ℝ := M * (N : ℝ) ^ (-(7 / 5 : ℝ) / LL)
  set η : ℝ := 1 / (2 * L ^ ((1 : ℝ) / 100))
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_gt1 : 1 < L :=
    lt_trans (by linarith [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hN16)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hLL_pos : 0 < LL := by linarith
  have hM_lo_34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ M :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
      have : 1 / LL ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith)
  have hM_hi : M ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN_ge1
      (by linarith [div_pos one_pos hLL_pos])).trans_eq (Real.rpow_one _)
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hM_lo_34
  have hk_le_L : (k : ℝ) ≤ L ^ ((1 : ℝ) / 500) := hkz.trans hz_hi
  have hK_eq : K = (N : ℝ) ^ (1 - (12 / 5 : ℝ) / LL) := by
    dsimp only [K, M]; rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hK_lo : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ K := by
    rw [hK_eq]; refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
    have : (12 / 5 : ℝ) / LL ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hLL_pos (by norm_num)]; linarith
    linarith
  have hK_hi : K ≤ M / 2 := by
    dsimp only [K]
    have h1 : (2 : ℝ) ≤ (N : ℝ) ^ ((7 / 5 : ℝ) / LL) := by
      simpa [Real.rpow_zero, mul_one] using hK_half
    have h2 : (N : ℝ) ^ (-(7 / 5 : ℝ) / LL) ≤ 1 / 2 := by
      rw [neg_div, Real.rpow_neg hN_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos h1
    linarith [mul_le_mul_of_nonneg_left h2 hM_pos.le]
  have hM_split : M = (N : ℝ) ^ (1 - 6 / LL) * (N : ℝ) ^ (5 / LL) := by
    dsimp only [M]; rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hcf1 : (k : ℝ) ≤ c_four * (N : ℝ) ^ (5 / LL) := by
    have hm := mul_le_mul_of_nonneg_left hsm_f1 hc_four.le
    rw [← mul_assoc, mul_one_div_cancel hc_four.ne', one_mul] at hm
    exact hk_le_L.trans hm
  have hk_hi_M : (k : ℝ) ≤ c_four * M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 6 / LL) :=
      Real.one_le_rpow hN_ge1 (by
        have : 6 / LL ≤ 1 := (div_le_one hLL_pos).mpr (by linarith); linarith)
    rw [hM_split, mul_left_comm]
    exact hcf1.trans (le_mul_of_one_le_left (by positivity) h1)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt1 : η < 1 := by
    dsimp only [η]; rw [div_lt_one (by positivity)]
    linarith [Real.one_le_rpow hL_gt1.le (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  have hq_four : ∀ q ∈ primePowersIn D, (q : ℝ) ≤
      c_four * min (M / (k : ℝ)) (η * M * K ^ 2 / ((N : ℝ) ^ 2 * L ^ 2)) := by
    intro q hq
    obtain ⟨n, hn⟩ := nonempty_exactDivSub_of_mem_primePowersIn hq
    have hq_sm := hA_smooth n (hDA (exactDivSub_subset D q hn)) q
      (isPrimePow_of_mem_primePowersIn hq) (mem_exactDivSub.mp hn).2.1
    rw [mul_min_of_nonneg _ _ hc_four.le, le_min_iff]
    refine ⟨hq_sm.trans ?_, hq_sm.trans ?_⟩
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
      rw [mul_div_assoc', le_div_iff₀ hk_pos, hM_split,
        show c_four * ((N : ℝ) ^ (1 - 6 / LL) * (N : ℝ) ^ (5 / LL)) =
          (N : ℝ) ^ (1 - 6 / LL) * (c_four * (N : ℝ) ^ (5 / LL)) by ring]
      exact mul_le_mul_of_nonneg_left hcf1 (by positivity)
    · have hMK2 : M * K ^ 2 / (N : ℝ) ^ 2 =
          (N : ℝ) ^ (1 - 6 / LL) * (N : ℝ) ^ ((1 / 5 : ℝ) / LL) := by
        rw [hK_eq, ← Real.rpow_natCast ((N : ℝ) ^ (1 - (12 / 5 : ℝ) / LL)) 2,
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos,
          ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos, ← Real.rpow_add hN_pos]
        congr 1; push_cast; ring
      have hηL2 : η / L ^ 2 = 1 / (2 * L ^ ((201 : ℝ) / 100)) := by
        dsimp only [η]
        have hL2 : L ^ 2 = L ^ (2 : ℝ) := (Real.rpow_ofNat L 2).symm
        have hadd : L ^ ((1 : ℝ) / 100) * L ^ (2 : ℝ) = L ^ ((201 : ℝ) / 100) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        rw [div_div, mul_assoc, hL2, hadd]
      have hrew : c_four * (η * M * K ^ 2 / ((N : ℝ) ^ 2 * L ^ 2)) =
          (N : ℝ) ^ (1 - 6 / LL) *
            ((c_four / 2) * (N : ℝ) ^ ((1 / 5 : ℝ) / LL) / L ^ ((201 : ℝ) / 100)) := by
        calc c_four * (η * M * K ^ 2 / ((N : ℝ) ^ 2 * L ^ 2))
            = c_four * ((M * K ^ 2 / (N : ℝ) ^ 2) * (η / L ^ 2)) := by ring
          _ = (N : ℝ) ^ (1 - 6 / LL) *
                ((c_four / 2) * (N : ℝ) ^ ((1 / 5 : ℝ) / LL) / L ^ ((201 : ℝ) / 100)) := by
              rw [hMK2, hηL2]; ring
      rw [hrew]
      have hge1 : 1 ≤ (c_four / 2) * (N : ℝ) ^ ((1 / 5 : ℝ) / LL) /
          L ^ ((201 : ℝ) / 100) := by
        rw [one_le_div (by positivity)]
        have hm := mul_le_mul_of_nonneg_left hsm_f2 (half_pos hc_four).le
        have hlhs : (c_four / 2) * (2 / c_four * L ^ ((201 : ℝ) / 100)) =
            L ^ ((201 : ℝ) / 100) := by field_simp [hc_four.ne']
        linarith
      exact le_mul_of_one_le_right (by positivity) hge1
  have hI_four : ∀ a : ℝ,
      (M / L ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
          ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ a + K → ¬ (n : ℤ) ∣ x)
            (Classical.decPred _) D).card : ℝ)) ∨
      (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + K ∧
        ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
          ((@Finset.filter ℕ (fun n : ℕ ↦
            ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ a + K → ¬ (n : ℤ) ∣ y)
              (Classical.decPred _) (exactDivSub D q)).card : ℝ) <
            η * M / (q : ℝ)) (Classical.decPred _) (primePowersIn D),
          (q : ℤ) ∣ x) := by
    intro a
    have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hK_lo
    have hba : (a + K) - a ≤ M * (N : ℝ) ^ (-(7 / 5 : ℝ) / LL) := by dsimp [K]; linarith
    have hthresh_eq : ∀ q : ℕ, η * M / (q : ℝ) = M / (2 * (q : ℝ) * L ^ ((1 : ℝ) / 100)) :=
      fun q ↦ by dsimp [η]; ring
    simpa only [hthresh_eq] using
      (shortIntervalDivAt_iff N M (7 / 5) D).mp hshort a (a + K) (by linarith) hba
  exact (hfour (N : ℝ) M K η k D hM_lo_34 hM_hi hk1 hk_hi_M hη_pos hη_lt1
    hK_lo hK_hi (fun n hn ↦ hA_mem n (hDA hn)) hRD_lo hRD_hi hk_lcm hq_four hI_four).1

/-- **Unit-fraction subset extraction with small denominator**: for sufficiently large $N$, any
$1 \le y \le z \le (\log N)^{1/500}$ and $A \subseteq [N^{1 - 1/\log\log N}, N]$ satisfying
$R(A) \ge 2/y + (\log N)^{-1/200}$, paired divisors $d_1, d_2 \mid n$ with $y \le d_1$ and
$4 d_1 \le d_2 \le z$ for every $n \in A$, prime-power smoothness $q \le N^{1 - 6/\log\log N}$,
and $\frac{99}{100}\log\log N \le \omega(n) \le 2\log\log N$, there exist $S \subseteq A$ and an
integer $d \in [y, z]$ such that $R(S) = 1 / d$. -/
theorem eventually_exists_subset_recSum_eq_one_div_mem_Icc :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (y z : ℝ) (A : Finset ℕ),
      1 ≤ y → y ≤ z → z ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 500) →
      (∀ n ∈ A, (N : ℝ) ^ (1 - 1 / Real.log (Real.log (N : ℝ))) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      2 / y + (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 200) ≤ (recSum A : ℝ) →
      (∀ n ∈ A, ∃ d₁ d₂ : ℕ, d₁ ∣ n ∧ d₂ ∣ n ∧ y ≤ (d₁ : ℝ) ∧ 4 * d₁ ≤ d₂ ∧ (d₂ : ℝ) ≤ z) →
      (∀ n ∈ A, ∀ q : ℕ, IsPrimePow q → q ∣ n →
        (q : ℝ) ≤ (N : ℝ) ^ (1 - 6 / Real.log (Real.log (N : ℝ)))) →
      (∀ n ∈ A, (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          2 * Real.log (Real.log (N : ℝ))) →
      ∃ S ⊆ A, ∃ d : ℕ, y ≤ (d : ℝ) ∧ (d : ℝ) ≤ z ∧ recSum S = 1 / (d : ℚ) := by
  obtain ⟨c_four, c₀_four, hc_four, _, hfour⟩ := exists_card_subset_recSum_eq_one_div_of_fourier
  have h75 : 2 * Real.log 2 < (7 / 5 : ℝ) := by linarith [Real.log_two_lt_d9]
  have htend_L : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_LL : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_L
  filter_upwards [eventually_ge_atTop 16,
    htend_L.eventually_ge_atTop ((24 : ℝ) ^ (1000 : ℝ)),
    htend_LL.eventually_ge_atTop 10,
    eventually_exists_subset_recSum_mem_Ico_and_recSumAt_ge,
    eventually_short_interval_div_prop_tech_param h75,
    eventually_rpow_log_div_rpow_le (a := 1 / 100) (C := 1) (by norm_num : (0 : ℝ) < 5),
    eventually_rpow_log_div_rpow_le (a := 1 / 500) (C := 1 / c_four) (by norm_num : (0 : ℝ) < 5),
    eventually_rpow_log_div_rpow_le (a := 201 / 100) (C := 2 / c_four)
      (by norm_num : (0 : ℝ) < 1 / 5),
    eventually_rpow_log_div_rpow_le (a := 0) (C := 2) (by norm_num : (0 : ℝ) < 7 / 5)]
    with N hN16 hL_big hLL10 hpisq hptech hsm_pisq hsm_f1 hsm_f2 hK_half
  intro y z A hy1 hyz hz_hi hA_mem hRA_ge hA_div hA_smooth hA_ω
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  set M : ℝ := (N : ℝ) ^ (1 - 1 / LL)
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_gt1 : 1 < L :=
    lt_trans (by linarith [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hN16)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hLL_pos : 0 < LL := by linarith
  have hL1000_ge24 : 24 ≤ L ^ ((1 : ℝ) / 1000) := by
    have h24 : (24 : ℝ) = ((24 : ℝ) ^ (1000 : ℝ)) ^ ((1 : ℝ) / 1000) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact h24 ▸ Real.rpow_le_rpow (by positivity) hL_big (by norm_num)
  have hM_lo_12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
      have : 1 / LL ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
      linarith)
  have hM_hi : M ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN_ge1
      (by linarith [div_pos one_pos hLL_pos])).trans_eq (Real.rpow_one _)
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hM_lo_12
  have hinv_M_small : 1 / M ≤ (1 / 24 : ℝ) * L ^ (-(1 : ℝ) / 250) := by
    have hM_ge_L : 24 * L ^ ((1 : ℝ) / 250) ≤ M := by
      have h1 : 1 * L ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ (5 / LL) := hsm_pisq
      have h2 : 24 * L ^ ((1 : ℝ) / 250) ≤ L ^ ((1 : ℝ) / 100) := by
        have hsp : L ^ ((1 : ℝ) / 100) = L ^ ((6 : ℝ) / 1000) * L ^ ((1 : ℝ) / 250) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        rw [hsp]
        exact mul_le_mul_of_nonneg_right (hL1000_ge24.trans
          (Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by norm_num)))
          (Real.rpow_nonneg hL_pos.le _)
      have h5_le : (N : ℝ) ^ (5 / LL) ≤ M :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
          rw [le_sub_iff_add_le, ← add_div, div_le_one hLL_pos]; linarith)
      linarith
    rw [neg_div, Real.rpow_neg hL_pos.le, ← one_div,
      show (1 / 24 : ℝ) * (1 / L ^ ((1 : ℝ) / 250)) =
        1 / (24 * L ^ ((1 : ℝ) / 250)) by ring]
    exact one_div_le_one_div_of_le (by positivity) hM_ge_L
  have hinv_M_24_500 : 1 / M ≤ (1 / 24 : ℝ) * (1 / L ^ ((1 : ℝ) / 500)) := by
    have h1 : L ^ (-(1 : ℝ) / 250) ≤ L ^ (-(1 : ℝ) / 500) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by norm_num)
    have h2 : L ^ (-(1 : ℝ) / 500) = 1 / L ^ ((1 : ℝ) / 500) := by
      rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
    exact hinv_M_small.trans (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by norm_num))
  have hinv_M_500 : 1 / M ≤ 1 / L ^ ((1 : ℝ) / 500) := by
    have hpos500 : 0 ≤ 1 / L ^ ((1 : ℝ) / 500) := by positivity
    linarith
  have hL200_le_500 : 1 / L ^ ((1 : ℝ) / 200) ≤ (1 / 24 : ℝ) * (1 / L ^ ((1 : ℝ) / 500)) := by
    have hpow : L ^ (-(1 : ℝ) / 200) ≤ (1 / 24 : ℝ) * L ^ (-(1 : ℝ) / 500) := by
      have hsp : L ^ (-(1 : ℝ) / 200) = L ^ (-(3 : ℝ) / 1000) * L ^ (-(1 : ℝ) / 500) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      rw [hsp]
      have h1 : L ^ (-(3 : ℝ) / 1000) ≤ 1 / 24 := by
        have hle := Real.rpow_le_rpow_of_exponent_le hL_gt1.le
          (by norm_num : -(3 : ℝ) / 1000 ≤ -(1 : ℝ) / 1000)
        refine hle.trans ?_
        rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hL1000_ge24
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le _)
    have h200 : 1 / L ^ ((1 : ℝ) / 200) = L ^ (-(1 : ℝ) / 200) := by
      rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
    have h500 : 1 / L ^ ((1 : ℝ) / 500) = L ^ (-(1 : ℝ) / 500) := by
      rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
    rwa [h200, h500]
  have hstep_gap : 1 / L ^ ((1 : ℝ) / 200) + 1 / M ≤ 1 / L ^ ((1 : ℝ) / 250) := by
    have h1 : 1 / L ^ ((1 : ℝ) / 200) ≤ (1 / 24 : ℝ) * (1 / L ^ ((1 : ℝ) / 250)) := by
      have hsp : L ^ (-(1 : ℝ) / 200) = L ^ (-(1 : ℝ) / 1000) * L ^ (-(1 : ℝ) / 250) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hinv24 : L ^ (-(1 : ℝ) / 1000) ≤ 1 / 24 := by
        rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hL1000_ge24
      have hpow := mul_le_mul_of_nonneg_right hinv24 (Real.rpow_nonneg hL_pos.le (-(1 : ℝ) / 250))
      rw [← hsp] at hpow
      have h200 : 1 / L ^ ((1 : ℝ) / 200) = L ^ (-(1 : ℝ) / 200) := by
        rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
      have h250 : 1 / L ^ ((1 : ℝ) / 250) = L ^ (-(1 : ℝ) / 250) := by
        rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
      rwa [h200, h250]
    have h2 : 1 / M ≤ (1 / 24 : ℝ) * (1 / L ^ ((1 : ℝ) / 250)) := by
      rwa [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div] at hinv_M_small
    have : (0 : ℝ) ≤ 1 / L ^ ((1 : ℝ) / 250) := by positivity
    linarith
  have hL_500_lt_200 : L ^ ((1 : ℝ) / 500) < L ^ ((1 : ℝ) / 200) :=
    Real.rpow_lt_rpow_of_exponent_lt hL_gt1 (by norm_num)
  have hA_q_pisq : ∀ q ∈ primePowersIn A, (q : ℝ) ≤ M / L ^ ((1 : ℝ) / 100) := by
    intro q hq
    obtain ⟨n, hn⟩ := nonempty_exactDivSub_of_mem_primePowersIn hq
    have hq_sm := hA_smooth n (exactDivSub_subset A q hn) q (isPrimePow_of_mem_primePowersIn hq)
      (mem_exactDivSub.mp hn).2.1
    have hM_split : M = (N : ℝ) ^ (1 - 6 / LL) * (N : ℝ) ^ (5 / LL) := by
      dsimp only [M]; rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [le_div_iff₀ (by positivity), hM_split]
    have h1 : 1 * L ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ (5 / LL) := hsm_pisq
    rw [one_mul] at h1
    exact mul_le_mul hq_sm h1 (by positivity) (by positivity)
  have hRA_pos : 0 < (recSum A : ℝ) :=
    lt_of_lt_of_le (add_pos (div_pos two_pos (by linarith)) (Real.rpow_pos_of_pos hL_pos _)) hRA_ge
  have hA_pos : ∀ n ∈ A, 0 < n := fun n hn ↦
    by exact_mod_cast (by linarith [(hA_mem n hn).1] : (0 : ℝ) < n)
  obtain ⟨n_star, hn_star⟩ := (recSum_pos_iff_nonempty hA_pos).mp
    (by exact_mod_cast hRA_pos : 0 < recSum A)
  set d₀ : ℕ := ⌈y⌉₊
  set d_top : ℕ := ⌊z⌋₊ / 4
  have hd₀_ge1 : 1 ≤ d₀ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hd₀_le_top : d₀ ≤ d_top := by
    obtain ⟨d₁, d₂, _, _, hyd₁, h4d₁, hd₂z⟩ := hA_div n_star hn_star
    have h1 : d₀ ≤ d₁ := Nat.ceil_le.mpr hyd₁
    have h2 : d₂ ≤ ⌊z⌋₊ := Nat.le_floor hd₂z
    omega
  set t : ℕ := d_top - d₀
  have ht_hi : ((d₀ + t : ℕ) : ℝ) ≤ L ^ ((1 : ℝ) / 500) := by
    have h1 : d₀ + t ≤ ⌊z⌋₊ := by omega
    exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))).trans hz_hi
  have hRA_d₀ : 2 / (d₀ : ℝ) + 1 / L ^ ((1 : ℝ) / 200) ≤ (recSum A : ℝ) := by
    have h1 : 2 / (d₀ : ℝ) ≤ 2 / y :=
      div_le_div_of_nonneg_left two_pos.le (by linarith) (Nat.le_ceil y)
    have h2 : L ^ (-(1 : ℝ) / 200) = 1 / L ^ ((1 : ℝ) / 200) := by
      rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
    linarith
  obtain ⟨A_seq, hA_sub, hA_anti, hA_rec, hA_qge⟩ :=
    exists_decreasing_pruned_chain hM_lo_12 hM_hi hL_pos hstep_gap hL_500_lt_200 hpisq
      hA_mem hA_q_pisq d₀ t hd₀_ge1 ht_hi hRA_d₀
  have hAt_pos : 0 < (recSum (A_seq t) : ℝ) := by
    have hge := recSum_ge_log_neg_101_of_bound hL_gt1 (by omega : 0 < d₀ + t) ht_hi hinv_M_500
      (hA_rec t le_rfl).1
    exact (Real.rpow_pos_of_pos hL_pos _).trans_le hge
  obtain ⟨n_t, hn_t⟩ := (recSum_pos_iff_nonempty fun n hn ↦ hA_pos n (hA_sub t le_rfl hn)).mp
    (by exact_mod_cast hAt_pos : 0 < recSum (A_seq t))
  classical
  let GoodIdx : Finset ℕ := (Finset.Icc 0 t).filter (fun i ↦ ∃ n ∈ A_seq i, (d₀ + i) ∣ n)
  have hGood_ne : GoodIdx.Nonempty := by
    obtain ⟨d₁, d₂, hd₁n, _, hyd₁, h4d₁, hd₂z⟩ := hA_div n_t (hA_sub t le_rfl hn_t)
    have hd₁_lo : d₀ ≤ d₁ := Nat.ceil_le.mpr hyd₁
    have hd₂_hi : d₂ ≤ ⌊z⌋₊ := Nat.le_floor hd₂z
    have hd₁_hi : d₁ ≤ d_top := by omega
    refine ⟨d₁ - d₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
      n_t, hA_anti (d₁ - d₀) t (by omega) le_rfl hn_t,
      by rw [show d₀ + (d₁ - d₀) = d₁ by omega]; exact hd₁n⟩⟩
  let j : ℕ := GoodIdx.min' hGood_ne
  have hj_mem : j ∈ GoodIdx := Finset.min'_mem _ hGood_ne
  have hj_le : j ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1).2
  obtain ⟨n_j, hn_j, hdj_dvd⟩ := (Finset.mem_filter.mp hj_mem).2
  have hj_min : ∀ i < j, ∀ n ∈ A_seq j, ¬ (d₀ + i) ∣ n := fun i hij n hn hdvd ↦ by
    have hi_mem : i ∈ GoodIdx := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, n, hA_anti i j hij.le hj_le hn, hdvd⟩
    exact absurd (Finset.min'_le _ i hi_mem) (not_le.mpr hij)
  set k₁ : ℕ := d₀ + j
  have hk₁_y : y ≤ (k₁ : ℝ) := (Nat.le_ceil y).trans (Nat.cast_le.mpr (by omega))
  have hk₁_z : (k₁ : ℝ) ≤ z := by
    have : k₁ ≤ ⌊z⌋₊ := by omega
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
  have hAj_RA : L ^ (-(1 : ℝ) / 101) ≤ (recSum (A_seq j) : ℝ) :=
    recSum_ge_log_neg_101_of_bound hL_gt1 (by omega : 0 < k₁) (hk₁_z.trans hz_hi)
      hinv_M_500 (hA_rec j hj_le).1
  have hAj_RAt : ∀ q ∈ primePowersIn (A_seq j),
      L ^ (-(1 : ℝ) / 100) ≤ (recSumAt (A_seq j) q : ℝ) := fun q hq ↦ by
    rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]; exact hA_qge j hj_le q hq
  rcases (hptech M (A_seq j) hM_lo_12 hM_hi (fun n hn ↦ hA_mem n (hA_sub j hj_le hn))
    (fun n hn ↦ hA_ω n (hA_sub j hj_le hn)) hAj_RA hAj_RAt).2 with
    ⟨B, hB_Aj, hRB_ge, hB_sum⟩ | hAj_short
  · set e₀ : ℕ := 4 * k₁
    have he₀_le_z : e₀ ≤ ⌊z⌋₊ := by omega
    set r : ℕ := ⌊z⌋₊ - e₀
    have hr_hi : ((e₀ + r : ℕ) : ℝ) ≤ L ^ ((1 : ℝ) / 500) := by
      rw [show e₀ + r = ⌊z⌋₊ by omega]
      exact (Nat.floor_le (by linarith)).trans hz_hi
    have hRB_e₀ : 2 / (e₀ : ℝ) + 1 / L ^ ((1 : ℝ) / 200) ≤ (recSum B : ℝ) := by
      have hlo := (hA_rec j hj_le).1
      have he₀_cast : (e₀ : ℝ) = 4 * (k₁ : ℝ) := by dsimp [e₀]; push_cast; ring
      rw [he₀_cast, show 2 / (4 * (k₁ : ℝ)) = (1 / 2 : ℝ) / (k₁ : ℝ) by ring]
      have hgap : (1 / 6 : ℝ) / L ^ ((1 : ℝ) / 500) ≤ (1 / 6 : ℝ) / (k₁ : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0 < k₁))
          (hk₁_z.trans hz_hi)
      have hB_scale : (1 / 3 : ℝ) * (2 / (k₁ : ℝ) - 1 / M) ≤ (recSum B : ℝ) :=
        (mul_le_mul_of_nonneg_left hlo (by norm_num)).trans hRB_ge
      have halg : (1 / 3 : ℝ) * (2 / (k₁ : ℝ) - 1 / M) =
          (1 / 2 : ℝ) / (k₁ : ℝ) + (1 / 6 : ℝ) / (k₁ : ℝ) - (1 / 3 : ℝ) * (1 / M) := by ring
      have hpos500 : 0 < 1 / L ^ ((1 : ℝ) / 500) := by positivity
      have hsub1 : (1 / 2 : ℝ) / (k₁ : ℝ) + (1 / 6 : ℝ) / L ^ ((1 : ℝ) / 500) -
          (1 / 3 : ℝ) * ((1 / 24 : ℝ) * (1 / L ^ ((1 : ℝ) / 500))) ≤ (recSum B : ℝ) := by
        linarith [hB_scale, hgap, halg, hinv_M_24_500]
      have hsub2 : (1 / 6 : ℝ) / L ^ ((1 : ℝ) / 500) -
          (1 / 3 : ℝ) * ((1 / 24 : ℝ) * (1 / L ^ ((1 : ℝ) / 500))) =
          (11 / 72 : ℝ) * (1 / L ^ ((1 : ℝ) / 500)) := by ring
      have hle_200 : 1 / L ^ ((1 : ℝ) / 200) ≤ (11 / 72 : ℝ) * (1 / L ^ ((1 : ℝ) / 500)) :=
        hL200_le_500.trans (mul_le_mul_of_nonneg_right (by norm_num) hpos500.le)
      linarith
    have hBA : B ⊆ A := hB_Aj.trans (hA_sub j hj_le)
    obtain ⟨B_seq, hB_sub, hB_anti, hB_rec, hB_qge⟩ :=
      exists_decreasing_pruned_chain hM_lo_12 hM_hi hL_pos hstep_gap hL_500_lt_200 hpisq
        (fun n hn ↦ hA_mem n (hBA hn)) (fun q hq ↦ hA_q_pisq q (primePowersIn_mono hBA hq))
        e₀ r (by omega) hr_hi hRB_e₀
    have hBr_pos : 0 < (recSum (B_seq r) : ℝ) := by
      have hge := recSum_ge_log_neg_101_of_bound hL_gt1 (by omega : 0 < e₀ + r) hr_hi hinv_M_500
        (hB_rec r le_rfl).1
      exact (Real.rpow_pos_of_pos hL_pos _).trans_le hge
    obtain ⟨n_r, hn_r⟩ :=
      (recSum_pos_iff_nonempty fun n hn ↦ hA_pos n (hBA (hB_sub r le_rfl hn))).mp
        (by exact_mod_cast hBr_pos : 0 < recSum (B_seq r))
    obtain ⟨d₁, d₂, hd₁n, hd₂n, hyd₁, h4d₁, hd₂z⟩ := hA_div n_r (hBA (hB_sub r le_rfl hn_r))
    have hd₁_ge_k1 : k₁ ≤ d₁ := by
      by_contra hlt
      have hd₁_ge_d0 : d₀ ≤ d₁ := Nat.ceil_le.mpr hyd₁
      exact hj_min (d₁ - d₀) (by omega) n_r (hB_Aj (hB_sub r le_rfl hn_r))
        (by rw [show d₀ + (d₁ - d₀) = d₁ by omega]; exact hd₁n)
    have hd₂_lo : e₀ ≤ d₂ := by omega
    have hd₂_hi : d₂ ≤ e₀ + r := by have := Nat.le_floor hd₂z; omega
    set s : ℕ := d₂ - e₀
    have hs_le : s ≤ r := by omega
    have hes_eq : e₀ + s = d₂ := by omega
    have hnr_Bs : n_r ∈ B_seq s := hB_anti s r hs_le le_rfl hn_r
    have hd₂_lcm : (e₀ + s) ∣ (B_seq s).lcm id := (hes_eq.symm ▸ hd₂n).trans (Finset.dvd_lcm hnr_Bs)
    have hBs_A : B_seq s ⊆ A := (hB_sub s hs_le).trans hBA
    have hBs_RA : L ^ (-(1 : ℝ) / 101) ≤ (recSum (B_seq s) : ℝ) :=
      recSum_ge_log_neg_101_of_bound hL_gt1 (by omega : 0 < e₀ + s)
        ((Nat.cast_le.mpr (by omega)).trans hr_hi) hinv_M_500 (hB_rec s hs_le).1
    have hBs_RAt : ∀ q ∈ primePowersIn (B_seq s),
        L ^ (-(1 : ℝ) / 100) ≤ (recSumAt (B_seq s) q : ℝ) := fun q hq ↦ by
      rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]; exact hB_qge s hs_le q hq
    have hBs_sum : ∑ q ∈ primePowersIn (B_seq s), (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * LL :=
      (Finset.sum_le_sum_of_subset_of_nonneg (primePowersIn_mono (hB_sub s hs_le))
        fun _ _ _ ↦ by positivity).trans hB_sum
    have hBs_short : ShortIntervalDivAt N M (7 / 5) (B_seq s) :=
      (hptech M (B_seq s) hM_lo_12 hM_hi (fun n hn ↦ hA_mem n (hBs_A hn))
        (fun n hn ↦ hA_ω n (hBs_A hn)) hBs_RA hBs_RAt).1 hBs_sum
    have hes_z : ((e₀ + s : ℕ) : ℝ) ≤ z := hes_eq.symm ▸ hd₂z
    obtain ⟨S, hSBs, hS_rec⟩ := fourier_step_tech hc_four hfour hN16 hLL10 hz_hi hsm_f1 hsm_f2
      hK_half hBs_A hA_mem hA_smooth (by omega) hes_z (hB_rec s hs_le).1 (hB_rec s hs_le).2
      hd₂_lcm hBs_short
    exact ⟨S, hSBs.trans hBs_A, e₀ + s, hk₁_y.trans (Nat.cast_le.mpr (by omega)), hes_z, hS_rec⟩
  · have hk₁_lcm : k₁ ∣ (A_seq j).lcm id := hdj_dvd.trans (Finset.dvd_lcm hn_j)
    obtain ⟨S, hSAj, hS_rec⟩ := fourier_step_tech hc_four hfour hN16 hLL10 hz_hi hsm_f1 hsm_f2
      hK_half (hA_sub j hj_le) hA_mem hA_smooth (by omega) hk₁_z (hA_rec j hj_le).1
      (hA_rec j hj_le).2 hk₁_lcm hAj_short
    exact ⟨S, hSAj.trans (hA_sub j hj_le), k₁, hk₁_y, hk₁_z, hS_rec⟩

end MainTechProp

end Papers.arxiv_2112_03726
