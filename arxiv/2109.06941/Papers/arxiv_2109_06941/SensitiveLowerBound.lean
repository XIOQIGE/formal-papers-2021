module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Rajit Datta, Utsab
   Ghosal, Partha Mukhopadhyay, "Monotone Complexity of Spanning Tree Polynomial Re-visited",
   arXiv:2109.06941, https://arxiv.org/abs/2109.06941. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06941.Defs
public import Papers.arxiv_2109_06941.DiscrepancySensitivity
public import Papers.arxiv_2109_06941.UniversalDiscrepancy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Epsilon-Sensitive Monotone Lower Bound for the Spanning Tree Polynomial

This module formalizes Section 6 (`sec:lb-spanning-tree-polynomial`) and Theorem 1.2
(`thm:spanning-tree-sensitive`) of `arXiv:2109.06941`, combining the discrepancy-sensitivity
correspondence (`DiscrepancySensitivity`) with the low-discrepancy universal distribution
(`UniversalDiscrepancy`):

- **Theorem 1.2 (`thm:spanning-tree-sensitive`)**: There exist constants `η > 0`, `c > 0`, and
  `N₀ : ℕ` such that for every `n ≥ N₀` and every `ε ≥ 2 ^ (-η * n)`, every monotone arithmetic
  circuit computing `F_{n - 1, n} - ε * ST_n` or `F_{n - 1, n} + ε * ST_n` has size at least
  `2 ^ (c * n)` (`spanning_tree_sensitive_lower_bound`).
- **Intended-domain non-vacuity witnesses**: Explicit joint-hypothesis witnesses confirming that
  the hypotheses of Theorems 1.2 and 1.3 are simultaneously satisfied on nontrivial spanning-tree
  and inner-product-derived instances (`theorem12_nonvacuity_witness`,
  `theorem13_nonvacuity_witness`).

## Main results

- `Papers.arxiv_2109_06941.spanning_tree_sensitive_lower_bound`
- `Papers.arxiv_2109_06941.theorem12_nonvacuity_witness`
- `Papers.arxiv_2109_06941.theorem13_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_2109_06941

open MvPolynomial

/-- **Theorem 1.2 (`thm:spanning-tree-sensitive`)**:
There exist universal constants `η > 0`, `c > 0`, and `N₀ : ℕ` such that for all `n ≥ N₀` and all
`ε : ℝ` with `2 ^ (-η * n) ≤ ε`, every monotone arithmetic circuit computing either
`F_{n - 1, n} - ε * ST_n` or `F_{n - 1, n} + ε * ST_n` has size at least `2 ^ (c * n)`. -/
theorem spanning_tree_sensitive_lower_bound :
    ∃ (η c : ℝ) (N₀ : ℕ), 0 < η ∧ 0 < c ∧
      ∀ (n : ℕ) (hn : 0 < n) (ε : ℝ),
        N₀ ≤ n → (2 : ℝ) ^ (-η * (n : ℝ)) ≤ ε →
        (∀ C : MonotoneCircuit (n - 1) n,
          monotoneCircuitPoly C =
            fullSetMultilinear (n - 1) n - MvPolynomial.C ε * completeSpanningTreePoly hn →
          (2 : ℝ) ^ (c * (n : ℝ)) ≤ (C.size : ℝ)) ∧
        (∀ C : MonotoneCircuit (n - 1) n,
          monotoneCircuitPoly C =
            fullSetMultilinear (n - 1) n + MvPolynomial.C ε * completeSpanningTreePoly hn →
          (2 : ℝ) ^ (c * (n : ℝ)) ≤ (C.size : ℝ)) := by
  obtain ⟨c₀, N₁, hc₀_pos, hdisc⟩ := exists_universal_dist_spanning_tree
  let η : ℝ := c₀ / 2
  let c : ℝ := c₀ / 4
  let N₀ : ℕ := max (max N₁ 10) (Nat.ceil (20 / c₀) + 1)
  have hη_pos : 0 < η := by positivity
  have hc_pos : 0 < c := by positivity
  refine ⟨η, c, N₀, hη_pos, hc_pos, ?_⟩
  intro n hn ε hN hε
  have hN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hn10 : 10 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hc₀n : (20 : ℝ) ≤ c₀ * (n : ℝ) := by
    have hceil : 20 / c₀ ≤ (n : ℝ) := by
      have h1 : Nat.ceil (20 / c₀) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hmul := mul_le_mul_of_nonneg_left hceil hc₀_pos.le
    rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at hmul
  obtain ⟨Δ, hΔ⟩ := hdisc n hn hN₁
  set f := completeSpanningTreePoly hn
  set γ := bestPartitionDiscrepancy Δ f
  have hf_sm : MvPolynomial.IsSetMultilinear
      (Prod.fst : Fin (n - 1) × Fin n → Fin (n - 1)) Finset.univ f := by
    rw [show f = spanningTreePoly hn ⊤ from completeSpanningTreePoly_eq hn]
    exact isSetMultilinear_spanningTreePoly hn ⊤
  have hf_zo : IsZeroOnePoly f := by
    rw [show f = spanningTreePoly hn ⊤ from completeSpanningTreePoly_eq hn]
    exact isZeroOnePoly_spanningTreePoly hn ⊤
  have hγ_pos : 0 < γ := bestPartitionDiscrepancy_pos (by omega) hn Δ f
  have hγ_le : γ ≤ (2 : ℝ) ^ (-c₀ * (n : ℝ)) := hΔ
  have h2_20 : (2 : ℝ) ^ (-c₀ * (n : ℝ)) ≤ (2 : ℝ) ^ (-20 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have h2_20_val : (2 : ℝ) ^ (-20 : ℝ) = (1 : ℝ) / 1048576 := by
    rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hγ_small : γ < 1 / 3 := by
    have h1 : γ ≤ 1 / 1048576 := hγ_le.trans (h2_20.trans_eq h2_20_val)
    linarith
  -- Check `6 * γ / (1 - 3 * γ) ≤ 12 * γ ≤ 2 ^ (4 - c₀ * n) ≤ 2 ^ (-η * n) ≤ ε`.
  have hε_cond : 6 * γ / (1 - 3 * γ) ≤ ε := by
    have h1 : 6 * γ / (1 - 3 * γ) ≤ 12 * γ := by
      have hden : (1 : ℝ) / 2 ≤ 1 - 3 * γ := by
        have : γ ≤ 1 / 1048576 := hγ_le.trans (h2_20.trans_eq h2_20_val)
        linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : 12 * γ ≤ (2 : ℝ) ^ (4 + -c₀ * (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) ^ (4 : ℝ) = 16 by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
      nlinarith
    have h3 : (2 : ℝ) ^ (4 + -c₀ * (n : ℝ)) ≤ (2 : ℝ) ^ (-η * (n : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp only [η]
      linarith
    exact (h1.trans h2).trans (h3.trans hε)
  -- Check `2 ^ (c * n) ≤ ε / (3 * (1 + ε) * γ)` (and hence also `≤ ε / (3 * γ)`).
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hratio_ge : (2 : ℝ) ^ (c * (n : ℝ)) ≤ ε / (3 * (1 + ε) * γ) := by
    have h1 : (2 : ℝ) ^ (-η * (n : ℝ)) / (6 * γ) ≤ ε / (3 * (1 + ε) * γ) := by
      -- Since `x ↦ x / (1 + x)` is increasing on `x > 0` and `2 ^ (-η * n) ≤ 1`:
      have hmin : (2 : ℝ) ^ (-η * (n : ℝ)) / 2 ≤ ε / (1 + ε) := by
        have hle1 : (2 : ℝ) ^ (-η * (n : ℝ)) ≤ 1 := by
          rw [← Real.rpow_zero (2 : ℝ)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      calc (2 : ℝ) ^ (-η * (n : ℝ)) / (6 * γ)
          = ((2 : ℝ) ^ (-η * (n : ℝ)) / 2) / (3 * γ) := by ring
        _ ≤ (ε / (1 + ε)) / (3 * γ) :=
            div_le_div_of_nonneg_right hmin (by positivity)
        _ = ε / (3 * (1 + ε) * γ) := by field_simp
    have h2 : (2 : ℝ) ^ (c * (n : ℝ)) ≤ (2 : ℝ) ^ (-η * (n : ℝ)) / (6 * γ) := by
      rw [le_div_iff₀ (by positivity)]
      have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      calc (2 : ℝ) ^ (c * (n : ℝ)) * (6 * γ)
          ≤ (2 : ℝ) ^ (c * (n : ℝ)) * ((2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-c₀ * (n : ℝ))) := by
            gcongr
        _ = (2 : ℝ) ^ (c * (n : ℝ) + 3 + -c₀ * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            ring_nf
        _ ≤ (2 : ℝ) ^ (-η * (n : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            dsimp only [η, c]
            linarith
    exact h2.trans h1
  constructor
  · intro C hC
    have hsub := discrepancy_sensitivity_sub (by omega : 2 < n - 1) hn hf_sm hf_zo Δ hγ_small
      hε_cond C hC
    have hle_sub : ε / (3 * (1 + ε) * γ) ≤ ε / (3 * γ) :=
      div_le_div_of_nonneg_left hε_pos.le (by positivity) (by nlinarith)
    exact (hratio_ge.trans hle_sub).trans hsub
  · intro C hC
    have hadd := discrepancy_sensitivity_add_general (by omega : 2 < n - 1) hn hf_sm hf_zo Δ
      hγ_small hε_cond C hC
    exact hratio_ge.trans hadd

/-- Joint intended-domain non-vacuity witness for Theorem 1.2: for the constants `η, c, N₀`
produced by `spanning_tree_sensitive_lower_bound`, there exist concrete `(n, ε)` satisfying
`N₀ ≤ n`, `2 ^ (-η * n) ≤ ε`, and `ε ≤ 1 / 2` (so both `F_{n-1,n} - ε * ST_n` and
`F_{n-1,n} + ε * ST_n` are strictly positive monotone polynomials). -/
theorem theorem12_nonvacuity_witness :
    ∃ (η c : ℝ) (N₀ n : ℕ) (hn : 0 < n) (ε : ℝ),
      0 < η ∧ 0 < c ∧ N₀ ≤ n ∧ (2 : ℝ) ^ (-η * (n : ℝ)) ≤ ε ∧ ε ≤ 1 / 2 ∧
      IsMonotonePoly
        (fullSetMultilinear (n - 1) n - MvPolynomial.C ε * completeSpanningTreePoly hn) ∧
      IsMonotonePoly
        (fullSetMultilinear (n - 1) n + MvPolynomial.C ε * completeSpanningTreePoly hn) := by
  obtain ⟨η, c, N₀, hη, hc, _⟩ := spanning_tree_sensitive_lower_bound
  let n : ℕ := max (max N₀ 2) (Nat.ceil (1 / η) + 1)
  have hn : 0 < n := by omega
  have hηn : (1 : ℝ) ≤ η * (n : ℝ) := by
    have hceil : 1 / η ≤ (n : ℝ) := by
      have h1 : Nat.ceil (1 / η) ≤ n := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hmul := mul_le_mul_of_nonneg_left hceil hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at hmul
  have h2le : (2 : ℝ) ^ (-η * (n : ℝ)) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (-η * (n : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
      rw [Real.rpow_neg_one]; norm_num
    exact h1.trans_eq h2
  have hN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨η, c, N₀, n, hn, 1 / 2, hη, hc, hN₀, h2le, le_rfl, ?_, ?_⟩
  · refine isMonotonePoly_of_forall fun e ↦ ?_
    rw [coeff_sub_eq, MvPolynomial.coeff_C_mul]
    by_cases h : (completeSpanningTreePoly hn).coeff e = 0
    · rw [h, mul_zero, sub_zero]
      exact (isZeroOnePoly_fullSetMultilinear (n - 1) n).isMonotonePoly.coeff_nonneg e
    · have hmem : e ∈ (completeSpanningTreePoly hn).support := MvPolynomial.mem_support_iff.mpr h
      rw [completeSpanningTreePoly_eq] at hmem ⊢
      obtain ⟨bc, hbc⟩ := isSetMultilinear_spanningTreePoly hn ⊤ e hmem
      let ν : Fin (n - 1) → Fin n := fun i ↦ (bc ⟨i, Finset.mem_univ i⟩).1.2
      have hνe : setMultilinearExp ν = e := by
        rw [← hbc]
        ext ⟨i, j⟩
        rw [setMultilinearExp_apply,
          MvPolynomial.blockMonomial_apply_of_eq bc (i := ⟨i, Finset.mem_univ i⟩)
            (v := (i, j)) rfl]
        have hfst : (bc ⟨i, Finset.mem_univ i⟩).1.1 = i := (bc ⟨i, Finset.mem_univ i⟩).2
        have hpair : (bc ⟨i, Finset.mem_univ i⟩).1 = (i, j) ↔ ν i = j :=
          ⟨fun hp ↦ congrArg Prod.snd hp, fun hj ↦ Prod.ext hfst hj⟩
        simp [hpair]
      rw [← hνe, coeff_fullSetMultilinear_setMultilinearExp]
      rcases (isZeroOnePoly_spanningTreePoly hn ⊤).coeff_eq_zero_or_one (setMultilinearExp ν)
        with h0 | h1 <;> linarith
  · refine isMonotonePoly_of_forall fun e ↦ ?_
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
    have hF := (isZeroOnePoly_fullSetMultilinear (n - 1) n).isMonotonePoly.coeff_nonneg e
    have hf : 0 ≤ (completeSpanningTreePoly hn).coeff e := by
      rw [completeSpanningTreePoly_eq]
      exact (isZeroOnePoly_spanningTreePoly hn ⊤).isMonotonePoly.coeff_nonneg e
    linarith

/-- Joint intended-domain non-vacuity witness for Theorem 1.3 (`discrepancy_sensitivity_sub` and
`discrepancy_sensitivity_add`): `completeSpanningTreePoly` with `universalDist` simultaneously
satisfies `2 < n - 1`, `0 < n`, `IsSetMultilinear`, `IsZeroOnePoly`,
`bestPartitionDiscrepancy Δ f < 1 / 12`, and `6γ / (1 - 12γ) ≤ 1 / 2 ≤ 1`. -/
theorem theorem13_nonvacuity_witness :
    ∃ (n : ℕ) (hn : 0 < n) (Δ : PMF (Fin (n - 1) → Fin n)),
      2 < n - 1 ∧
      MvPolynomial.IsSetMultilinear (Prod.fst : Fin (n - 1) × Fin n → Fin (n - 1)) Finset.univ
        (completeSpanningTreePoly hn) ∧
      IsZeroOnePoly (completeSpanningTreePoly hn) ∧
      bestPartitionDiscrepancy Δ (completeSpanningTreePoly hn) < 1 / 12 ∧
      6 * bestPartitionDiscrepancy Δ (completeSpanningTreePoly hn) /
        (1 - 12 * bestPartitionDiscrepancy Δ (completeSpanningTreePoly hn)) ≤ 1 / 2 := by
  obtain ⟨c₀, N₁, hc₀_pos, hdisc⟩ := exists_universal_dist_spanning_tree
  let n : ℕ := max (max N₁ 10) (Nat.ceil (10 / c₀) + 1)
  have hn : 0 < n := by omega
  have hN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl
  obtain ⟨Δ, hΔ⟩ := hdisc n hn hN₁
  have hc₀n : (10 : ℝ) ≤ c₀ * (n : ℝ) := by
    have hceil : 10 / c₀ ≤ (n : ℝ) := by
      have h1 : Nat.ceil (10 / c₀) ≤ n := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hmul := mul_le_mul_of_nonneg_left hceil hc₀_pos.le
    rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at hmul
  have hγ_le : bestPartitionDiscrepancy Δ (completeSpanningTreePoly hn) ≤ 1 / 1024 := by
    refine hΔ.trans ?_
    have h1 : (2 : ℝ) ^ (-c₀ * (n : ℝ)) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by
      rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    exact h1.trans_eq h2
  have hγ_nn : 0 ≤ bestPartitionDiscrepancy Δ (completeSpanningTreePoly hn) :=
    bestPartitionDiscrepancy_nonneg (by omega) Δ _
  refine ⟨n, hn, Δ, by omega, ?_, ?_, by linarith, ?_⟩
  · rw [completeSpanningTreePoly_eq]; exact isSetMultilinear_spanningTreePoly hn ⊤
  · rw [completeSpanningTreePoly_eq]; exact isZeroOnePoly_spanningTreePoly hn ⊤
  · rw [div_le_iff₀ (by linarith)]
    linarith

end Papers.arxiv_2109_06941
