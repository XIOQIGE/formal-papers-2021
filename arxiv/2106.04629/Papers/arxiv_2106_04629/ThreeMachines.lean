module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasis Dwibedy, Rakesh Mohanty, "New
   Competitive Semi-online Scheduling Algorithms for Small Number of Identical Machines",
   arXiv:2106.04629v1, https://arxiv.org/abs/2106.04629v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04629.Defs
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three Identical Parallel Machines (`P_3 | Decr, Sum | C_max`)

Formalization of Section 3.2 (`main.tex:271-409`) of Debasis Dwibedy and Rakesh Mohanty,
*New Competitive Semi-online Scheduling Algorithms for Small Number of Identical Machines*
(`arXiv:2106.04629v1`), under standard Lean axioms.

## Main results

* **Theorem 6 (`main.tex:274-276`) — Proved (`theorem6`, `theorem6_decimal`)**:
  Every deterministic semi-online algorithm for `P_3 | Decr, Sum | C_max` incurs competitive ratio
  at least `10 / 9 > 1.11` against both `optMakespan 3` and `fractionalLowerBound 3`, witnessed by
  a 7-job `Decr` adversary family with `Sum = 54` and `C_{OPT} = 18`.
* **Theorem 7 (`main.tex:324-326`) — Proved (`makespan_is3DSSchedule_equalJobs`, `theorem7`,
  `theorem7_alg3DS`, `theorem7_fractional`)**:
  For equal-size jobs `I_1`, every tie-breaking schedule satisfying `Is3DSSchedule` (including
  `alg3DS`) achieves exact optimality `C_{3DS} = C_{OPT}` (ratio `1 ≤ 3 / 2`), and ratio at most
  `3 / 2 = 1.5` against `fractionalLowerBound 3` for `n ≥ 4`.
* **Theorem 8 (`main.tex:339-341`) — Refuted (`theorem8_refuted`, `not_theorem8`,
  `theorem8_refuted_fractional`)**:
  On the `I_2` instance `![17, 15, 14, 13, 12, 11]`, every schedule satisfying `Is3DSSchedule`
  (regardless of tie-breaking between `M_2` and `M_3`) incurs makespan `38` while
  `optMakespan 3 ≤ 28`, giving ratio `≥ 19 / 14 > 6 / 5 = 1.2`. Companion
  `makespan_is3DSSchedule_le_three_halves` proves the true sharp upper bound `3 / 2` for `3DS`.
* **Theorem 9 (`main.tex:380-382`) — Refuted (`theorem9_refuted_normalized`,
  `theorem9_intended_refuted_normalized`, `theorem9_intended_refuted_small_first`,
  `not_theorem9`, `not_theorem9_intended`, `not_theorem9_sum27`, `not_theorem9_intended_sum27`)**:
  Both the literal pseudocode `algI3DS` (`main.tex:364`) and the proof-implied variant
  `algI3DSIntended` (`main.tex:389`) fail the claimed `10 / 9` (`1.11`) upper bound on
  `![21 / 2, 101 / 10, 33 / 10, 31 / 10]` (`Sum = 27`, `n = 4`, `p_4 = 3.1 ≥ 3`, ratio
  `206 / 105 > 10 / 9`) and even with `p_1 < (1 / 3) * Sum` on
  `![51 / 10, 46 / 10, 45 / 10, 44 / 10, 43 / 10, 41 / 10]` (ratios `219 / 92` and `32 / 23`).
-/

public section

namespace Papers.arxiv_2106_04629

open Finset
open Cslib.Algorithms.Lean.Scheduling

private theorem sum_ge_of_subset_load3 {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (σ : Fin n → Fin 3) (i : Fin 3) (S : Finset (Fin n)) (hS : ∀ j ∈ S, σ j = i) :
    ∑ j ∈ S, p j ≤ load p σ i := by
  rw [load_def]
  refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hp j)
  exact mem_filter.mpr ⟨mem_univ j, hS j hj⟩

private theorem load_three_add {n : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin 3) :
    load p σ 0 + load p σ 1 + load p σ 2 = ∑ j, p j := by
  simpa [Fin.sum_univ_three] using sum_load p σ

private theorem fin3_third_unique {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x ≠ a → x ≠ b → x = c := by
  revert a b hab
  decide

private theorem fin3_eq_of_ne {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ≠ a) : x = b ∨ x = c := by
  revert a b c x hab hac hbc hx
  decide

private theorem fin3_pigeonhole3 {a b c x y z : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a) :
    (x = b ∧ y = b) ∨ (x = b ∧ z = b) ∨ (y = b ∧ z = b) ∨
      (x = c ∧ y = c) ∨ (x = c ∧ z = c) ∨ (y = c ∧ z = c) := by
  rcases fin3_eq_of_ne hab hac hbc hx with rfl | rfl <;>
    rcases fin3_eq_of_ne hab hac hbc hy with rfl | rfl <;>
    rcases fin3_eq_of_ne hab hac hbc hz with rfl | rfl <;>
    simp

/-! ### Theorem 6 (`main.tex:274-276`): Lower Bound `10 / 9 > 1.11` for `P_3 | Decr, Sum | C_max` -/

private def thm6Inst1 : Fin 7 → ℝ := ![18, 8, 6, 6, 6, 6, 4]

private def thm6Inst2 : Fin 7 → ℝ := ![18, 8, 8, 6, 6, 6, 2]

private def thm6Inst3 : Fin 7 → ℝ := ![18, 8, 8, 5, 5, 5, 5]

private theorem sum_thm6Inst1 : ∑ j : Fin 7, thm6Inst1 j = 54 := by
  simp [Fin.sum_univ_seven, thm6Inst1]; norm_num

private theorem sum_thm6Inst2 : ∑ j : Fin 7, thm6Inst2 j = 54 := by
  simp [Fin.sum_univ_seven, thm6Inst2]; norm_num

private theorem sum_thm6Inst3 : ∑ j : Fin 7, thm6Inst3 j = 54 := by
  simp [Fin.sum_univ_seven, thm6Inst3]; norm_num

private theorem pos_thm6Inst1 : ∀ j : Fin 7, 0 < thm6Inst1 j := by
  intro j; fin_cases j <;> norm_num [thm6Inst1]

private theorem pos_thm6Inst2 : ∀ j : Fin 7, 0 < thm6Inst2 j := by
  intro j; fin_cases j <;> norm_num [thm6Inst2]

private theorem pos_thm6Inst3 : ∀ j : Fin 7, 0 < thm6Inst3 j := by
  intro j; fin_cases j <;> norm_num [thm6Inst3]

private theorem anti_thm6Inst1 : Antitone thm6Inst1 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm6Inst1] <;> norm_num

private theorem anti_thm6Inst2 : Antitone thm6Inst2 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm6Inst2] <;> norm_num

private theorem anti_thm6Inst3 : Antitone thm6Inst3 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm6Inst3] <;> norm_num

private theorem optMakespan_thm6Inst1 : optMakespan 3 thm6Inst1 = 18 := by
  refine le_antisymm ?_ ?_
  · let τ : Fin 7 → Fin 3 := ![0, 1, 1, 2, 2, 2, 1]
    refine le_trans (optMakespan_le thm6Inst1 τ) ?_
    rw [makespan_three_eq, load_def, load_def, load_def,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_seven, Fin.sum_univ_seven, Fin.sum_univ_seven]
    norm_num [thm6Inst1, τ]
  · have h := sum_le_card_nsmul_optMakespan (m := 3) thm6Inst1
    rw [sum_thm6Inst1, nsmul_eq_mul] at h
    norm_num at h; linarith

private theorem optMakespan_thm6Inst2 : optMakespan 3 thm6Inst2 = 18 := by
  refine le_antisymm ?_ ?_
  · let τ : Fin 7 → Fin 3 := ![0, 1, 1, 2, 2, 2, 1]
    refine le_trans (optMakespan_le thm6Inst2 τ) ?_
    rw [makespan_three_eq, load_def, load_def, load_def,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_seven, Fin.sum_univ_seven, Fin.sum_univ_seven]
    norm_num [thm6Inst2, τ]
  · have h := sum_le_card_nsmul_optMakespan (m := 3) thm6Inst2
    rw [sum_thm6Inst2, nsmul_eq_mul] at h
    norm_num at h; linarith

private theorem optMakespan_thm6Inst3 : optMakespan 3 thm6Inst3 = 18 := by
  refine le_antisymm ?_ ?_
  · let τ : Fin 7 → Fin 3 := ![0, 1, 2, 1, 1, 2, 2]
    refine le_trans (optMakespan_le thm6Inst3 τ) ?_
    rw [makespan_three_eq, load_def, load_def, load_def,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_seven, Fin.sum_univ_seven, Fin.sum_univ_seven]
    norm_num [thm6Inst3, τ]
  · have h := sum_le_card_nsmul_optMakespan (m := 3) thm6Inst3
    rw [sum_thm6Inst3, nsmul_eq_mul] at h
    norm_num at h; linarith

private theorem thm6_branch2b_ge20 {σ : Fin 7 → Fin 3} (h01 : σ 0 ≠ σ 1) (h21 : σ 2 = σ 1) :
    (20 : ℝ) ≤ makespan thm6Inst3 σ := by
  by_cases hex0 : ∃ j : Fin 7, j ∈ ({3, 4, 5, 6} : Finset (Fin 7)) ∧ σ j = σ 0
  · obtain ⟨j, hj, hσj⟩ := hex0
    have hj0 : j ≠ 0 := by
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    have hsub : ∑ k ∈ ({0, j} : Finset (Fin 7)), thm6Inst3 k ≤ load thm6Inst3 σ (σ 0) := by
      refine sum_ge_of_subset_load3 thm6Inst3 (fun k ↦ (pos_thm6Inst3 k).le) σ (σ 0) _ ?_
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · rfl
      · exact hσj
    have hsum2 : ∑ k ∈ ({0, j} : Finset (Fin 7)), thm6Inst3 k = 18 + thm6Inst3 j := by
      rw [sum_pair hj0.symm]; norm_num [thm6Inst3]
    have hpj : (5 : ℝ) ≤ thm6Inst3 j := by fin_cases j <;> norm_num [thm6Inst3]
    linarith [load_le_makespan thm6Inst3 σ (σ 0)]
  · by_cases hex1 : ∃ j : Fin 7, j ∈ ({3, 4, 5, 6} : Finset (Fin 7)) ∧ σ j = σ 1
    · obtain ⟨j, hj, hσj⟩ := hex1
      have hj1 : j ≠ 1 := by
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> decide
      have hj2 : j ≠ 2 := by
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> decide
      have hsub : ∑ k ∈ ({1, 2, j} : Finset (Fin 7)), thm6Inst3 k ≤ load thm6Inst3 σ (σ 1) := by
        refine sum_ge_of_subset_load3 thm6Inst3 (fun k ↦ (pos_thm6Inst3 k).le) σ (σ 1) _ ?_
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rfl
        · exact h21
        · exact hσj
      have hsum3 : ∑ k ∈ ({1, 2, j} : Finset (Fin 7)), thm6Inst3 k = 8 + 8 + thm6Inst3 j := by
        rw [sum_insert (by simp [hj1.symm]), sum_pair hj2.symm]
        norm_num [thm6Inst3]; ring
      have hpj : (5 : ℝ) ≤ thm6Inst3 j := by fin_cases j <;> norm_num [thm6Inst3]
      linarith [load_le_makespan thm6Inst3 σ (σ 1)]
    · push Not at hex0 hex1
      obtain ⟨m2, _, _, hm2_uniq⟩ := fin3_third_unique h01
      have hm2 : ∀ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), σ j = m2 :=
        fun j hj ↦ hm2_uniq (σ j) (hex0 j hj) (hex1 j hj)
      have hsub : ∑ k ∈ ({3, 4, 5, 6} : Finset (Fin 7)), thm6Inst3 k ≤ load thm6Inst3 σ m2 :=
        sum_ge_of_subset_load3 thm6Inst3 (fun k ↦ (pos_thm6Inst3 k).le) σ m2 _ hm2
      have hsum4 : ∑ k ∈ ({3, 4, 5, 6} : Finset (Fin 7)), thm6Inst3 k = 20 := by
        norm_num [thm6Inst3]
      linarith [load_le_makespan thm6Inst3 σ m2]

private theorem thm6_branch2c_ge20 {σ : Fin 7 → Fin 3} (h01 : σ 0 ≠ σ 1) (h20 : σ 2 ≠ σ 0)
    (h21 : σ 2 ≠ σ 1) : (20 : ℝ) ≤ makespan thm6Inst2 σ := by
  by_cases hex0 : ∃ j : Fin 7, j ∈ ({3, 4, 5} : Finset (Fin 7)) ∧ σ j = σ 0
  · obtain ⟨j, hj, hσj⟩ := hex0
    have hj0 : j ≠ 0 := by
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> decide
    have hsub : ∑ k ∈ ({0, j} : Finset (Fin 7)), thm6Inst2 k ≤ load thm6Inst2 σ (σ 0) := by
      refine sum_ge_of_subset_load3 thm6Inst2 (fun k ↦ (pos_thm6Inst2 k).le) σ (σ 0) _ ?_
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · rfl
      · exact hσj
    have hsum2 : ∑ k ∈ ({0, j} : Finset (Fin 7)), thm6Inst2 k = 18 + thm6Inst2 j := by
      rw [sum_pair hj0.symm]; norm_num [thm6Inst2]
    have hpj : (6 : ℝ) ≤ thm6Inst2 j := by
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> norm_num [thm6Inst2]
    linarith [load_le_makespan thm6Inst2 σ (σ 0)]
  · push Not at hex0
    have hpair_ge : ∀ (u a b : Fin 7), u ∈ ({1, 2} : Finset (Fin 7)) →
        a ∈ ({3, 4, 5} : Finset (Fin 7)) → b ∈ ({3, 4, 5} : Finset (Fin 7)) →
        a ≠ b → σ a = σ u → σ b = σ u → (20 : ℝ) ≤ makespan thm6Inst2 σ := by
      intro u a b hu ha hb hab hσa hσb
      have hau : a ≠ u := by
        simp only [mem_insert, mem_singleton] at hu ha
        rcases hu with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> decide
      have hbu : b ≠ u := by
        simp only [mem_insert, mem_singleton] at hu hb
        rcases hu with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
      have hsub : ∑ k ∈ ({u, a, b} : Finset (Fin 7)), thm6Inst2 k ≤ load thm6Inst2 σ (σ u) := by
        refine sum_ge_of_subset_load3 thm6Inst2 (fun k ↦ (pos_thm6Inst2 k).le) σ (σ u) _ ?_
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rfl
        · exact hσa
        · exact hσb
      have hsum3 : ∑ k ∈ ({u, a, b} : Finset (Fin 7)), thm6Inst2 k =
          thm6Inst2 u + thm6Inst2 a + thm6Inst2 b := by
        rw [sum_insert (by simp [hau.symm, hbu.symm]), sum_pair hab]; ring
      have hpu : thm6Inst2 u = 8 := by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> norm_num [thm6Inst2]
      have hpa : thm6Inst2 a = 6 := by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> norm_num [thm6Inst2]
      have hpb : thm6Inst2 b = 6 := by
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> norm_num [thm6Inst2]
      linarith [load_le_makespan thm6Inst2 σ (σ u)]
    have hcases := fin3_pigeonhole3 h01 (Ne.symm h20) (Ne.symm h21)
      (hex0 3 (by decide)) (hex0 4 (by decide)) (hex0 5 (by decide))
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpair_ge 1 3 4 (by decide) (by decide) (by decide) (by decide) h1 h2
    · exact hpair_ge 1 3 5 (by decide) (by decide) (by decide) (by decide) h1 h2
    · exact hpair_ge 1 4 5 (by decide) (by decide) (by decide) (by decide) h1 h2
    · exact hpair_ge 2 3 4 (by decide) (by decide) (by decide) (by decide) h1 h2
    · exact hpair_ge 2 3 5 (by decide) (by decide) (by decide) (by decide) h1 h2
    · exact hpair_ge 2 4 5 (by decide) (by decide) (by decide) (by decide) h1 h2

private theorem thm6Inst1_eq_thm6Inst2 (i : ℕ) (hi : i ≤ 1) :
    thm6Inst1 ⟨i, by omega⟩ = thm6Inst2 ⟨i, by omega⟩ := by
  interval_cases i <;> simp [thm6Inst1, thm6Inst2]

private theorem thm6Inst2_eq_thm6Inst3 (i : ℕ) (hi : i ≤ 2) :
    thm6Inst2 ⟨i, by omega⟩ = thm6Inst3 ⟨i, by omega⟩ := by
  interval_cases i <;> simp [thm6Inst2, thm6Inst3]

/-- **Theorem 6 (`main.tex:274-276`, exact ratio `10 / 9`)**: Any deterministic semi-online
algorithm `alg` for `P_3 | Decr, Sum | C_max` incurs competitive ratio at least `10 / 9 > 1.11`
against `optMakespan 3` (and identically against `fractionalLowerBound 3`, since both equal `18`
on all adversary branches). -/
theorem theorem6 (alg : SemiOnlineAlg 3 ℝ) :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      0 < n ∧ (∀ j, 0 < p j) ∧ Antitone p ∧
      0 < optMakespan 3 p ∧
      (10 / 9 : ℝ) ≤ makespan p (alg.schedule p) / optMakespan 3 p := by
  have h12_0 : alg.schedule thm6Inst1 0 = alg.schedule thm6Inst2 0 :=
    alg.schedule_eq_of_prefix (k := 0) (by omega) (by omega) (by rw [sum_thm6Inst1, sum_thm6Inst2])
      fun i hi ↦ thm6Inst1_eq_thm6Inst2 i (by omega)
  have h12_1 : alg.schedule thm6Inst1 1 = alg.schedule thm6Inst2 1 :=
    alg.schedule_eq_of_prefix (k := 1) (by omega) (by omega) (by rw [sum_thm6Inst1, sum_thm6Inst2])
      fun i hi ↦ thm6Inst1_eq_thm6Inst2 i hi
  have h23_0 : alg.schedule thm6Inst2 0 = alg.schedule thm6Inst3 0 :=
    alg.schedule_eq_of_prefix (k := 0) (by omega) (by omega) (by rw [sum_thm6Inst2, sum_thm6Inst3])
      fun i hi ↦ thm6Inst2_eq_thm6Inst3 i (by omega)
  have h23_1 : alg.schedule thm6Inst2 1 = alg.schedule thm6Inst3 1 :=
    alg.schedule_eq_of_prefix (k := 1) (by omega) (by omega) (by rw [sum_thm6Inst2, sum_thm6Inst3])
      fun i hi ↦ thm6Inst2_eq_thm6Inst3 i (by omega)
  have h23_2 : alg.schedule thm6Inst2 2 = alg.schedule thm6Inst3 2 :=
    alg.schedule_eq_of_prefix (k := 2) (by omega) (by omega) (by rw [sum_thm6Inst2, sum_thm6Inst3])
      fun i hi ↦ thm6Inst2_eq_thm6Inst3 i hi
  by_cases h01 : alg.schedule thm6Inst1 0 = alg.schedule thm6Inst1 1
  · refine ⟨7, thm6Inst1, by omega, pos_thm6Inst1, anti_thm6Inst1,
      by rw [optMakespan_thm6Inst1]; norm_num, ?_⟩
    rw [optMakespan_thm6Inst1, le_div_iff₀ (by norm_num)]
    set σ := alg.schedule thm6Inst1
    have hsub : ∑ k ∈ ({0, 1} : Finset (Fin 7)), thm6Inst1 k ≤ load thm6Inst1 σ (σ 0) := by
      refine sum_ge_of_subset_load3 thm6Inst1 (fun k ↦ (pos_thm6Inst1 k).le) σ (σ 0) _ ?_
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · rfl
      · exact h01.symm
    have hsum2 : ∑ k ∈ ({0, 1} : Finset (Fin 7)), thm6Inst1 k = 26 := by
      rw [sum_pair (by decide)]; norm_num [thm6Inst1]
    linarith [load_le_makespan thm6Inst1 σ (σ 0)]
  · have h01_2 : alg.schedule thm6Inst2 0 ≠ alg.schedule thm6Inst2 1 := by
      rw [← h12_0, ← h12_1]; exact h01
    by_cases h20 : alg.schedule thm6Inst2 2 = alg.schedule thm6Inst2 0
    · refine ⟨7, thm6Inst2, by omega, pos_thm6Inst2, anti_thm6Inst2,
        by rw [optMakespan_thm6Inst2]; norm_num, ?_⟩
      rw [optMakespan_thm6Inst2, le_div_iff₀ (by norm_num)]
      set σ := alg.schedule thm6Inst2
      have hsub : ∑ k ∈ ({0, 2} : Finset (Fin 7)), thm6Inst2 k ≤ load thm6Inst2 σ (σ 0) := by
        refine sum_ge_of_subset_load3 thm6Inst2 (fun k ↦ (pos_thm6Inst2 k).le) σ (σ 0) _ ?_
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · rfl
        · exact h20
      have hsum2 : ∑ k ∈ ({0, 2} : Finset (Fin 7)), thm6Inst2 k = 26 := by
        rw [sum_pair (by decide)]; norm_num [thm6Inst2]
      linarith [load_le_makespan thm6Inst2 σ (σ 0)]
    · by_cases h21 : alg.schedule thm6Inst2 2 = alg.schedule thm6Inst2 1
      · refine ⟨7, thm6Inst3, by omega, pos_thm6Inst3, anti_thm6Inst3,
          by rw [optMakespan_thm6Inst3]; norm_num, ?_⟩
        rw [optMakespan_thm6Inst3, le_div_iff₀ (by norm_num)]
        have h01_3 : alg.schedule thm6Inst3 0 ≠ alg.schedule thm6Inst3 1 := by
          rw [← h23_0, ← h23_1]; exact h01_2
        have h21_3 : alg.schedule thm6Inst3 2 = alg.schedule thm6Inst3 1 := by
          rw [← h23_2, ← h23_1]; exact h21
        linarith [thm6_branch2b_ge20 h01_3 h21_3]
      · refine ⟨7, thm6Inst2, by omega, pos_thm6Inst2, anti_thm6Inst2,
          by rw [optMakespan_thm6Inst2]; norm_num, ?_⟩
        rw [optMakespan_thm6Inst2, le_div_iff₀ (by norm_num)]
        linarith [thm6_branch2c_ge20 h01_2 h20 h21]

/-- Corollary of Theorem 6 (`main.tex:274-276`) with the paper's two-decimal value `1.11`. -/
theorem theorem6_decimal (alg : SemiOnlineAlg 3 ℝ) :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      0 < n ∧ (∀ j, 0 < p j) ∧ Antitone p ∧
      0 < optMakespan 3 p ∧
      (111 / 100 : ℝ) ≤ makespan p (alg.schedule p) / optMakespan 3 p := by
  obtain ⟨n, p, hn, hpos, hanti, hopt, hle⟩ := theorem6 alg
  exact ⟨n, p, hn, hpos, hanti, hopt, by linarith⟩

/-! ### Theorem 7 (`main.tex:324-326`): Algorithm `3DS` on Equal-Size Jobs (`I_1`) -/

private theorem is3DSSchedule_equalJobs_inv {n : ℕ} {x : ℝ} (hx : 0 < x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) {σ : Fin n → Fin 3} (hσ : Is3DSSchedule p σ) :
    ∀ k ≤ n,
      prefixLoad p σ k 0 = (min k (n / 3) : ℕ) * x ∧
      ∃ c₁ c₂ : ℕ,
        prefixLoad p σ k 1 = (c₁ : ℝ) * x ∧
        prefixLoad p σ k 2 = (c₂ : ℝ) * x ∧
        c₁ ≤ c₂ + 1 ∧ c₂ ≤ c₁ + 1 := by
  have hsum : ∑ j : Fin n, p j = (n : ℝ) * x := by simp [hp]
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨by simp [prefixLoad_zero], 0, 0, by simp [prefixLoad_zero], by simp [prefixLoad_zero],
      by omega, by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨h0, c₁, c₂, h1, h2, hbal1, hbal2⟩ := ih (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k, hk⟩
    have hj := (is3DSSchedule_iff p σ).mp hσ j
    have hs0 := prefixLoad_succ p σ j 0
    have hs1 := prefixLoad_succ p σ j 1
    have hs2 := prefixLoad_succ p σ j 2
    change prefixLoad p σ (j.val + 1) 0 = _ ∧
      ∃ c₁' c₂' : ℕ, prefixLoad p σ (j.val + 1) 1 = (c₁' : ℝ) * x ∧
        prefixLoad p σ (j.val + 1) 2 = (c₂' : ℝ) * x ∧ c₁' ≤ c₂' + 1 ∧ c₂' ≤ c₁' + 1
    by_cases hka : k < n / 3
    · have hmin1 : min k (n / 3) = k := Nat.min_eq_left hka.le
      have hmin2 : min (k + 1) (n / 3) = k + 1 := Nat.min_eq_left hka
      have hle : prefixLoad p σ j 0 + p j ≤ (1 / 3 : ℝ) * ∑ i, p i := by
        rw [show (j : ℕ) = k from rfl, h0, hmin1, hp j, hsum]
        have hnat : 3 * (k + 1) ≤ n := by omega
        have hreal : (3 : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnat
        nlinarith
      rw [ite_eq_left hle] at hj
      refine ⟨?_, c₁, c₂, ?_, ?_, hbal1, hbal2⟩
      · rw [hs0, ite_eq_left hj, show (j : ℕ) = k from rfl, h0, hmin1, hmin2, hp j]
        push_cast; ring
      · rw [hs1, ite_eq_right (by rw [hj]; decide), add_zero]
        exact h1
      · rw [hs2, ite_eq_right (by rw [hj]; decide), add_zero]
        exact h2
    · have hmin1 : min k (n / 3) = n / 3 := Nat.min_eq_right (Nat.le_of_not_lt hka)
      have hmin2 : min (k + 1) (n / 3) = n / 3 :=
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_lt hka) (Nat.le_succ k))
      have hgt : ¬ prefixLoad p σ j 0 + p j ≤ (1 / 3 : ℝ) * ∑ i, p i := by
        rw [show (j : ℕ) = k from rfl, h0, hmin1, hp j, hsum]
        have hnat : n < 3 * (n / 3 + 1) := by omega
        have hreal : (n : ℝ) < (3 : ℝ) * (((n / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        nlinarith
      rw [ite_eq_right hgt] at hj
      have hne0 : σ j ≠ 0 := by rcases hj.1 with h | h <;> (rw [h]; decide)
      have h0' : prefixLoad p σ (j.val + 1) 0 = (min (k + 1) (n / 3) : ℕ) * x := by
        rw [hs0, ite_eq_right hne0, add_zero, show (j : ℕ) = k from rfl, h0, hmin1, hmin2]
      rcases hj.1 with hσ1 | hσ2
      · have hle12 := hj.2 2 (by decide)
        rw [hσ1, show (j : ℕ) = k from rfl, h1, h2] at hle12
        have hc12 : c₁ ≤ c₂ := by
          have : (c₁ : ℝ) ≤ (c₂ : ℝ) := le_of_mul_le_mul_right hle12 hx
          exact_mod_cast this
        refine ⟨h0', c₁ + 1, c₂, ?_, ?_, by omega, by omega⟩
        · rw [hs1, ite_eq_left hσ1, show (j : ℕ) = k from rfl, h1, hp j]
          push_cast; ring
        · rw [hs2, ite_eq_right (by rw [hσ1]; decide), add_zero]
          exact h2
      · have hle21 := hj.2 1 (by decide)
        rw [hσ2, show (j : ℕ) = k from rfl, h1, h2] at hle21
        have hc21 : c₂ ≤ c₁ := by
          have : (c₂ : ℝ) ≤ (c₁ : ℝ) := le_of_mul_le_mul_right hle21 hx
          exact_mod_cast this
        refine ⟨h0', c₁, c₂ + 1, ?_, ?_, by omega, by omega⟩
        · rw [hs1, ite_eq_right (by rw [hσ2]; decide), add_zero]
          exact h1
        · rw [hs2, ite_eq_left hσ2, show (j : ℕ) = k from rfl, h2, hp j]
          push_cast; ring

/-- On `n` equal-size jobs of size `x > 0`, every `Is3DSSchedule` (regardless of tie-breaking)
achieves exact makespan `((n + 2) / 3 : ℕ) * x = optMakespan 3 p`. -/
theorem makespan_is3DSSchedule_equalJobs {n : ℕ} {x : ℝ} (hx : 0 < x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) {σ : Fin n → Fin 3} (hσ : Is3DSSchedule p σ) :
    makespan p σ = ((n + 2) / 3 : ℕ) * x ∧ optMakespan 3 p = ((n + 2) / 3 : ℕ) * x := by
  have hsum : ∑ j : Fin n, p j = (n : ℝ) * x := by simp [hp]
  obtain ⟨h0, c₁, c₂, h1, h2, hbal1, hbal2⟩ := is3DSSchedule_equalJobs_inv hx hp hσ n le_rfl
  rw [prefixLoad_of_le p σ le_rfl 0, Nat.min_eq_right (Nat.div_le_self n 3)] at h0
  rw [prefixLoad_of_le p σ le_rfl 1] at h1
  rw [prefixLoad_of_le p σ le_rfl 2] at h2
  have hadd := load_three_add p σ
  rw [h0, h1, h2, hsum] at hadd
  have hcsumR : ((n / 3 + c₁ + c₂ : ℕ) : ℝ) * x = (n : ℝ) * x := by
    push_cast; linarith
  have hcsum : n / 3 + c₁ + c₂ = n := by
    have : ((n / 3 + c₁ + c₂ : ℕ) : ℝ) = (n : ℝ) := mul_right_cancel₀ hx.ne' hcsumR
    exact_mod_cast this
  have hmaxN : max (n / 3) (max c₁ c₂) = (n + 2) / 3 := by omega
  have hms : makespan p σ = ((n + 2) / 3 : ℕ) * x := by
    rw [makespan_three_eq, h0, h1, h2, ← max_mul_of_nonneg _ _ hx.le,
      ← max_mul_of_nonneg _ _ hx.le]
    have hmaxR : max ((n / 3 : ℕ) : ℝ) (max (c₁ : ℝ) (c₂ : ℝ)) = (((n + 2) / 3 : ℕ) : ℝ) := by
      exact_mod_cast hmaxN
    rw [hmaxR]
  refine ⟨hms, le_antisymm (hms ▸ optMakespan_le p σ) ?_⟩
  obtain ⟨τ, hτ⟩ := exists_makespan_eq_optMakespan 3 p
  rw [← hτ, makespan_three_eq]
  have hload : ∀ i : Fin 3, load p τ i = (#(univ.filter fun j : Fin n ↦ τ j = i) : ℝ) * x := by
    intro i; rw [load_def]; simp [hp]
  have hcard : #(univ.filter fun j : Fin n ↦ τ j = 0) +
      #(univ.filter fun j : Fin n ↦ τ j = 1) +
      #(univ.filter fun j : Fin n ↦ τ j = 2) = n := by
    have h := card_eq_sum_card_fiberwise (f := τ) (s := (univ : Finset (Fin n)))
      (t := (univ : Finset (Fin 3))) (fun _ _ ↦ mem_univ _)
    simp only [card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
    exact h.symm
  have hmax : (n + 2) / 3 ≤ max (#(univ.filter fun j : Fin n ↦ τ j = 0))
      (max (#(univ.filter fun j : Fin n ↦ τ j = 1)) (#(univ.filter fun j : Fin n ↦ τ j = 2))) := by
    omega
  rw [hload 0, hload 1, hload 2, ← max_mul_of_nonneg _ _ hx.le, ← max_mul_of_nonneg _ _ hx.le]
  have hmaxR : (((n + 2) / 3 : ℕ) : ℝ) ≤
      max (#(univ.filter fun j : Fin n ↦ τ j = 0) : ℝ)
        (max (#(univ.filter fun j : Fin n ↦ τ j = 1) : ℝ)
          (#(univ.filter fun j : Fin n ↦ τ j = 2) : ℝ)) := by
    exact_mod_cast hmax
  exact mul_le_mul_of_nonneg_right hmaxR hx.le

/-- **Theorem 7 (`main.tex:324-326`)**: For `P_3 | Decr, Sum | C_max` with equal-size jobs `I_1`
(`p_i = x`, `x ≥ 1`, `n ≥ 4`), every `3DS` schedule satisfies `C_{3DS} / C_{OPT} ≤ 3 / 2`
(in fact `C_{3DS} / C_{OPT} = 1`). -/
theorem theorem7 {n : ℕ} {x : ℝ} (hn : 4 ≤ n) (hx : 1 ≤ x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) {σ : Fin n → Fin 3} (hσ : Is3DSSchedule p σ) :
    makespan p σ / optMakespan 3 p ≤ 3 / 2 := by
  have hxpos : 0 < x := by linarith
  obtain ⟨hms, hopt⟩ := makespan_is3DSSchedule_equalJobs hxpos hp hσ
  have hopt_pos : 0 < optMakespan 3 p := by
    rw [hopt]
    have h1 : (0 : ℝ) < (((n + 2) / 3 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (n + 2) / 3 by omega)
    positivity
  rw [hms, hopt, div_self (by rw [← hopt]; exact hopt_pos.ne')]
  norm_num

/-- Corollary of Theorem 7 specialized to computable `alg3DS`. -/
theorem theorem7_alg3DS {n : ℕ} {x : ℝ} (hn : 4 ≤ n) (hx : 1 ≤ x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) :
    makespan p (alg3DS.schedule p) / optMakespan 3 p ≤ 3 / 2 :=
  theorem7 hn hx hp (is3DSSchedule_alg3DS p)

/-- **Theorem 7 against Table 1 `fractionalLowerBound 3` (`main.tex:324-338`)**: For `n ≥ 4`
equal-size jobs of size `x ≥ 1`, every `3DS` schedule satisfies
`C_{3DS} / fractionalLowerBound 3 p ≤ 3 / 2`. -/
theorem theorem7_fractional {n : ℕ} {x : ℝ} (hn : 4 ≤ n) (hx : 1 ≤ x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) {σ : Fin n → Fin 3} (hσ : Is3DSSchedule p σ) :
    makespan p σ / fractionalLowerBound 3 p ≤ 3 / 2 := by
  have hxpos : 0 < x := by linarith
  obtain ⟨hms, _⟩ := makespan_is3DSSchedule_equalJobs hxpos hp hσ
  have hsum : ∑ j : Fin n, p j = (n : ℝ) * x := by simp [hp]
  have hflb_ge : (n : ℝ) * x / 3 ≤ fractionalLowerBound 3 p := by
    have := div_sum_le_fractionalLowerBound (m := 3) p (by omega)
    simpa [hsum] using this
  have hflb_pos : 0 < fractionalLowerBound 3 p := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith [mul_pos hnR hxpos]
  rw [div_le_iff₀ hflb_pos, hms]
  have hnat : 2 * ((n + 2) / 3) ≤ n := by omega
  have hreal : (2 : ℝ) * (((n + 2) / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
  nlinarith

/-! ### Theorem 8 (`main.tex:339-341`): Refutation of `6 / 5` and Sharp `3 / 2` Bound for `3DS` -/

private def swap12 : Fin 3 → Fin 3 := ![0, 2, 1]

private theorem swap12_invol (i : Fin 3) : swap12 (swap12 i) = i := by
  fin_cases i <;> decide

private theorem prefixLoad_swap12 {n : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin 3) (k : ℕ) (i : Fin 3) :
    prefixLoad p (swap12 ∘ σ) k i = prefixLoad p σ k (swap12 i) := by
  rw [prefixLoad_def, prefixLoad_def]
  refine sum_congr (filter_congr fun j _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨hlt, h⟩
    exact ⟨hlt, by rw [← h, swap12_invol]⟩
  · rintro ⟨hlt, h⟩
    exact ⟨hlt, by rw [h, swap12_invol]⟩

private theorem load_swap12 {n : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin 3) (i : Fin 3) :
    load p (swap12 ∘ σ) i = load p σ (swap12 i) := by
  rw [← prefixLoad_of_le p _ le_rfl, ← prefixLoad_of_le p σ le_rfl]
  exact prefixLoad_swap12 p σ n i

private theorem makespan_swap12 {n : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin 3) :
    makespan p (swap12 ∘ σ) = makespan p σ := by
  rw [makespan_three_eq, makespan_three_eq, load_swap12, load_swap12, load_swap12]
  have h0 : swap12 0 = 0 := rfl
  have h1 : swap12 1 = 2 := rfl
  have h2 : swap12 2 = 1 := rfl
  rw [h0, h1, h2, max_comm (load p σ 2) (load p σ 1)]

private theorem is3DSSchedule_swap12 {n : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin 3}
    (hσ : Is3DSSchedule p σ) : Is3DSSchedule p (swap12 ∘ σ) := by
  rw [is3DSSchedule_iff]
  intro j
  have hj := (is3DSSchedule_iff p σ).mp hσ j
  rw [prefixLoad_swap12]
  have h0 : swap12 0 = 0 := rfl
  rw [h0]
  by_cases hle : prefixLoad p σ j 0 + p j ≤ (1 / 3 : ℝ) * ∑ k, p k
  · rw [ite_eq_left hle] at hj ⊢
    simp [Function.comp_apply, hj, swap12]
  · rw [ite_eq_right hle] at hj ⊢
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rcases hj.1 with h1 | h2
      · exact Or.inr (by simp [Function.comp_apply, h1, swap12])
      · exact Or.inl (by simp [Function.comp_apply, h2, swap12])
    · rw [prefixLoad_swap12, prefixLoad_swap12]
      simp only [Function.comp_apply, swap12_invol]
      have hne : swap12 i ≠ 0 := by fin_cases i <;> simp_all [swap12]
      exact hj.2 (swap12 i) hne

private def thm8Counter : Fin 6 → ℝ := ![17, 15, 14, 13, 12, 11]

private theorem sum_thm8Counter : ∑ j : Fin 6, thm8Counter j = 82 := by
  simp [Fin.sum_univ_six, thm8Counter]; norm_num

private theorem makespan_thm8Counter_of_one {σ : Fin 6 → Fin 3}
    (hσ : Is3DSSchedule thm8Counter σ) (hσ1 : σ 1 = 1) :
    makespan thm8Counter σ = 38 := by
  rw [is3DSSchedule_iff] at hσ
  have h0 : σ 0 = 0 := by
    have hj := hσ 0
    rw [Fin.val_zero, prefixLoad_zero, sum_thm8Counter,
      ite_eq_left (by norm_num [thm8Counter])] at hj
    exact hj
  have hp1_0 : prefixLoad thm8Counter σ 1 0 = 17 := by
    have h := prefixLoad_succ thm8Counter σ 0 0
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_left h0] at h
    simpa [thm8Counter] using h
  have hp1_1 : prefixLoad thm8Counter σ 1 1 = 0 := by
    have h := prefixLoad_succ thm8Counter σ 0 1
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_right (by rw [h0]; decide)] at h
    simpa using h
  have hp1_2 : prefixLoad thm8Counter σ 1 2 = 0 := by
    have h := prefixLoad_succ thm8Counter σ 0 2
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_right (by rw [h0]; decide)] at h
    simpa using h
  have hp2_0 : prefixLoad thm8Counter σ 2 0 = 17 := by
    have h := prefixLoad_succ thm8Counter σ 1 0
    rw [Fin.val_one, hp1_0, ite_eq_right (by rw [hσ1]; decide)] at h
    simpa using h
  have hp2_1 : prefixLoad thm8Counter σ 2 1 = 15 := by
    have h := prefixLoad_succ thm8Counter σ 1 1
    rw [Fin.val_one, hp1_1, ite_eq_left hσ1] at h
    simpa [thm8Counter] using h
  have hp2_2 : prefixLoad thm8Counter σ 2 2 = 0 := by
    have h := prefixLoad_succ thm8Counter σ 1 2
    rw [Fin.val_one, hp1_2, ite_eq_right (by rw [hσ1]; decide)] at h
    simpa using h
  have hσ2 : σ 2 = 2 := by
    have hj := hσ 2
    rw [Fin.val_two, hp2_0, sum_thm8Counter,
      ite_eq_right (by norm_num [thm8Counter])] at hj
    rcases hj.1 with h1 | h2
    · exfalso
      have hle := hj.2 2 (by decide)
      rw [h1, hp2_1, hp2_2] at hle
      linarith
    · exact h2
  have hp3_0 : prefixLoad thm8Counter σ 3 0 = 17 := by
    have h := prefixLoad_succ thm8Counter σ 2 0
    rw [Fin.val_two, hp2_0, ite_eq_right (by rw [hσ2]; decide)] at h; simpa using h
  have hp3_1 : prefixLoad thm8Counter σ 3 1 = 15 := by
    have h := prefixLoad_succ thm8Counter σ 2 1
    rw [Fin.val_two, hp2_1, ite_eq_right (by rw [hσ2]; decide)] at h; simpa using h
  have hp3_2 : prefixLoad thm8Counter σ 3 2 = 14 := by
    have h := prefixLoad_succ thm8Counter σ 2 2
    rw [Fin.val_two, hp2_2, ite_eq_left hσ2] at h; simpa [thm8Counter] using h
  have hσ3 : σ 3 = 2 := by
    have hj := hσ 3
    rw [show (3 : Fin 6).val = 3 from rfl, hp3_0, sum_thm8Counter,
      ite_eq_right (by norm_num [thm8Counter])] at hj
    rcases hj.1 with h1 | h2
    · exfalso
      have hle := hj.2 2 (by decide)
      rw [h1, hp3_1, hp3_2] at hle
      linarith
    · exact h2
  have hp4_0 : prefixLoad thm8Counter σ 4 0 = 17 := by
    have h := prefixLoad_succ thm8Counter σ 3 0
    rw [show (3 : Fin 6).val = 3 from rfl, hp3_0, ite_eq_right (by rw [hσ3]; decide)] at h
    simpa using h
  have hp4_1 : prefixLoad thm8Counter σ 4 1 = 15 := by
    have h := prefixLoad_succ thm8Counter σ 3 1
    rw [show (3 : Fin 6).val = 3 from rfl, hp3_1, ite_eq_right (by rw [hσ3]; decide)] at h
    simpa using h
  have hp4_2 : prefixLoad thm8Counter σ 4 2 = 27 := by
    have h := prefixLoad_succ thm8Counter σ 3 2
    rw [show (3 : Fin 6).val = 3 from rfl, hp3_2, ite_eq_left hσ3] at h
    rw [h]; norm_num [thm8Counter]
  have hσ4 : σ 4 = 1 := by
    have hj := hσ 4
    rw [show (4 : Fin 6).val = 4 from rfl, hp4_0, sum_thm8Counter,
      ite_eq_right (by norm_num [thm8Counter])] at hj
    rcases hj.1 with h1 | h2
    · exact h1
    · exfalso
      have hle := hj.2 1 (by decide)
      rw [h2, hp4_1, hp4_2] at hle
      linarith
  have hp5_0 : prefixLoad thm8Counter σ 5 0 = 17 := by
    have h := prefixLoad_succ thm8Counter σ 4 0
    rw [show (4 : Fin 6).val = 4 from rfl, hp4_0, ite_eq_right (by rw [hσ4]; decide)] at h
    simpa using h
  have hp5_1 : prefixLoad thm8Counter σ 5 1 = 27 := by
    have h := prefixLoad_succ thm8Counter σ 4 1
    rw [show (4 : Fin 6).val = 4 from rfl, hp4_1, ite_eq_left hσ4] at h
    rw [h]; norm_num [thm8Counter]
  have hp5_2 : prefixLoad thm8Counter σ 5 2 = 27 := by
    have h := prefixLoad_succ thm8Counter σ 4 2
    rw [show (4 : Fin 6).val = 4 from rfl, hp4_2, ite_eq_right (by rw [hσ4]; decide)] at h
    simpa using h
  have hσ5 : σ 5 = 1 ∨ σ 5 = 2 := by
    have hj := hσ 5
    rw [show (5 : Fin 6).val = 5 from rfl, hp5_0, sum_thm8Counter,
      ite_eq_right (by norm_num [thm8Counter])] at hj
    exact hj.1
  have hL0 : load thm8Counter σ 0 = 17 := by
    rw [← prefixLoad_of_le thm8Counter σ le_rfl 0]
    have h := prefixLoad_succ thm8Counter σ 5 0
    have hne : σ 5 ≠ 0 := by rcases hσ5 with h1 | h1 <;> (rw [h1]; decide)
    rw [show (5 : Fin 6).val = 5 from rfl, hp5_0, ite_eq_right hne] at h; simpa using h
  rcases hσ5 with h51 | h52
  · have hL1 : load thm8Counter σ 1 = 38 := by
      rw [← prefixLoad_of_le thm8Counter σ le_rfl 1]
      have h := prefixLoad_succ thm8Counter σ 5 1
      rw [show (5 : Fin 6).val = 5 from rfl, hp5_1, ite_eq_left h51] at h
      rw [h]; norm_num [thm8Counter]
    have hL2 : load thm8Counter σ 2 = 27 := by
      rw [← prefixLoad_of_le thm8Counter σ le_rfl 2]
      have h := prefixLoad_succ thm8Counter σ 5 2
      rw [show (5 : Fin 6).val = 5 from rfl, hp5_2, ite_eq_right (by rw [h51]; decide)] at h
      simpa using h
    rw [makespan_three_eq, hL0, hL1, hL2]; norm_num
  · have hL1 : load thm8Counter σ 1 = 27 := by
      rw [← prefixLoad_of_le thm8Counter σ le_rfl 1]
      have h := prefixLoad_succ thm8Counter σ 5 1
      rw [show (5 : Fin 6).val = 5 from rfl, hp5_1, ite_eq_right (by rw [h52]; decide)] at h
      simpa using h
    have hL2 : load thm8Counter σ 2 = 38 := by
      rw [← prefixLoad_of_le thm8Counter σ le_rfl 2]
      have h := prefixLoad_succ thm8Counter σ 5 2
      rw [show (5 : Fin 6).val = 5 from rfl, hp5_2, ite_eq_left h52] at h
      rw [h]; norm_num [thm8Counter]
    rw [makespan_three_eq, hL0, hL1, hL2]; norm_num

private theorem makespan_thm8Counter_eq {σ : Fin 6 → Fin 3} (hσ : Is3DSSchedule thm8Counter σ) :
    makespan thm8Counter σ = 38 := by
  have hσ' := (is3DSSchedule_iff thm8Counter σ).mp hσ
  have h0 : σ 0 = 0 := by
    have hj := hσ' 0
    rw [Fin.val_zero, prefixLoad_zero, sum_thm8Counter,
      ite_eq_left (by norm_num [thm8Counter])] at hj
    exact hj
  have hp1_0 : prefixLoad thm8Counter σ 1 0 = 17 := by
    have h := prefixLoad_succ thm8Counter σ 0 0
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_left h0] at h
    simpa [thm8Counter] using h
  have h1 : σ 1 = 1 ∨ σ 1 = 2 := by
    have hj := hσ' 1
    rw [Fin.val_one, hp1_0, sum_thm8Counter, ite_eq_right (by norm_num [thm8Counter])] at hj
    exact hj.1
  rcases h1 with h11 | h12
  · exact makespan_thm8Counter_of_one hσ h11
  · rw [← makespan_swap12 thm8Counter σ]
    exact makespan_thm8Counter_of_one (is3DSSchedule_swap12 hσ) (by simp [swap12, h12])

private theorem optMakespan_thm8Counter_le : optMakespan 3 thm8Counter ≤ 28 := by
  let τ : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 0]
  refine le_trans (optMakespan_le thm8Counter τ) ?_
  rw [makespan_three_eq, load_def, load_def, load_def,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]
  norm_num [thm8Counter, τ]

/-- **Refutation of Theorem 8 (`main.tex:339-341`)**: On the `I_2` sequence
`![17, 15, 14, 13, 12, 11]` (`n = 6 ≥ 4`, `p_j ≥ 11 ≥ 3`), every schedule satisfying
`Is3DSSchedule` (regardless of tie-breaking between `M_2` and `M_3`) incurs makespan `38` while
`optMakespan 3 ≤ 28`, giving ratio `≥ 19 / 14 > 6 / 5 = 1.2`. -/
theorem theorem8_refuted :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      4 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧
      0 < optMakespan 3 p ∧
      ∀ σ : Fin n → Fin 3, Is3DSSchedule p σ →
        (6 / 5 : ℝ) < makespan p σ / optMakespan 3 p := by
  refine ⟨6, thm8Counter, by decide, ?_, ?_, ?_, fun σ hσ ↦ ?_⟩
  · intro j; fin_cases j <;> norm_num [thm8Counter]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm8Counter] <;> norm_num
  · exact optMakespan_pos thm8Counter (fun j ↦ by fin_cases j <;> norm_num [thm8Counter]) 0
      (by norm_num [thm8Counter])
  · have hopt_pos : 0 < optMakespan 3 thm8Counter :=
      optMakespan_pos thm8Counter (fun j ↦ by fin_cases j <;> norm_num [thm8Counter]) 0
        (by norm_num [thm8Counter])
    rw [lt_div_iff₀ hopt_pos, makespan_thm8Counter_eq hσ]
    linarith [optMakespan_thm8Counter_le]

/-- Explicit negation of Theorem 8 (`main.tex:339-341`) for `alg3DS`. -/
theorem not_theorem8 :
    ¬ ∀ {n : ℕ} (p : Fin n → ℝ),
        4 ≤ n → (∀ j, 3 ≤ p j) → StrictAnti p →
        makespan p (alg3DS.schedule p) / optMakespan 3 p ≤ 6 / 5 := by
  intro hall
  obtain ⟨n, p, hn, hp, hanti, _, hgt⟩ := theorem8_refuted
  linarith [hall p hn hp hanti, hgt (alg3DS.schedule p) (is3DSSchedule_alg3DS p)]

/-- **Refutation of Theorem 8 against `fractionalLowerBound 3`**: On `![17, 15, 14, 13, 12, 11]`,
every `3DS` schedule gives ratio `≥ 38 / (82 / 3) = 57 / 41 > 6 / 5`. -/
theorem theorem8_refuted_fractional :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      4 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧
      0 < fractionalLowerBound 3 p ∧
      ∀ σ : Fin n → Fin 3, Is3DSSchedule p σ →
        (6 / 5 : ℝ) < makespan p σ / fractionalLowerBound 3 p := by
  refine ⟨6, thm8Counter, by decide, ?_, ?_, ?_, fun σ hσ ↦ ?_⟩
  · intro j; fin_cases j <;> norm_num [thm8Counter]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm8Counter] <;> norm_num
  · exact fractionalLowerBound_pos thm8Counter 0 (by norm_num [thm8Counter])
  · have hflb_pos : 0 < fractionalLowerBound 3 thm8Counter :=
      fractionalLowerBound_pos thm8Counter 0 (by norm_num [thm8Counter])
    have hflb_le : fractionalLowerBound 3 thm8Counter ≤ 28 :=
      le_trans (fractionalLowerBound_le_optMakespan thm8Counter
        (fun j ↦ by fin_cases j <;> norm_num [thm8Counter])) optMakespan_thm8Counter_le
    rw [lt_div_iff₀ hflb_pos, makespan_thm8Counter_eq hσ]
    linarith

/-- **Sharp companion upper bound for Algorithm `3DS`**: For every nonnegative non-increasing
(`Decr`) job sequence `p : Fin n → ℝ` and every schedule `σ` satisfying `Is3DSSchedule p σ`,
`makespan p σ ≤ (3 / 2) * fractionalLowerBound 3 p ≤ (3 / 2) * optMakespan 3 p`. -/
theorem makespan_is3DSSchedule_le_three_halves {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hanti : Antitone p) {σ : Fin n → Fin 3} (hσ : Is3DSSchedule p σ) :
    makespan p σ ≤ (3 / 2 : ℝ) * fractionalLowerBound 3 p ∧
      makespan p σ ≤ (3 / 2 : ℝ) * optMakespan 3 p := by
  have hflb_le : fractionalLowerBound 3 p ≤ optMakespan 3 p :=
    fractionalLowerBound_le_optMakespan p hp
  suffices h : makespan p σ ≤ (3 / 2 : ℝ) * fractionalLowerBound 3 p from
    ⟨h, le_trans h (by linarith)⟩
  set S := ∑ j, p j
  set B := (3 / 2 : ℝ) * fractionalLowerBound 3 p
  have hflb_nn : 0 ≤ fractionalLowerBound 3 p := fractionalLowerBound_nonneg (m := 3) p hp
  have hB_nn : 0 ≤ B := by positivity
  rw [makespan_le_iff]
  refine load_le_of_forall_completion_le p σ hB_nn fun j ↦ ?_
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have havg : S / 3 ≤ fractionalLowerBound 3 p := div_sum_le_fractionalLowerBound p hn_pos
  rw [is3DSSchedule_iff] at hσ
  have hj_rule := hσ j
  by_cases hfit : prefixLoad p σ j 0 + p j ≤ (1 / 3 : ℝ) * S
  · rw [ite_eq_left hfit] at hj_rule
    rw [hj_rule]
    dsimp only [B]; linarith
  · rw [ite_eq_right hfit] at hj_rule
    -- Job `j` goes to `M_2` (`1`) or `M_3` (`2`).
    by_cases hj0 : j.val = 0
    · rw [hj0, prefixLoad_zero, zero_add]
      have hle := le_fractionalLowerBound (m := 3) p j
      dsimp only [B]; linarith
    by_cases hj1 : j.val = 1
    · -- Before job `1`, only job `0` is scheduled, so one of `{M_2, M_3}` has load `0`.
      have hmin0 : prefixLoad p σ 1 (σ j) ≤ 0 := by
        have h0_12 : prefixLoad p σ 1 1 = 0 ∨ prefixLoad p σ 1 2 = 0 := by
          have hs1 := prefixLoad_succ p σ ⟨0, hn_pos⟩ 1
          have hs2 := prefixLoad_succ p σ ⟨0, hn_pos⟩ 2
          rw [show (⟨0, hn_pos⟩ : Fin n).val = 0 from rfl, prefixLoad_zero, zero_add] at hs1 hs2
          generalize h0 : σ ⟨0, hn_pos⟩ = c at hs1 hs2
          fin_cases c <;> simp [hs1, hs2]
        rcases h0_12 with h1z | h2z
        · simpa [hj1, h1z] using hj_rule.2 1 (by decide)
        · simpa [hj1, h2z] using hj_rule.2 2 (by decide)
      rw [hj1]
      have hle := le_fractionalLowerBound (m := 3) p j
      dsimp only [B]; linarith
    · -- `j.val ≥ 2`: we prove `p j ≤ prefixLoad p σ j 0`, giving `2 * completion ≤ S ≤ 2 * B`.
      have hj_ge2 : 2 ≤ j.val := by omega
      let j0 : Fin n := ⟨0, hn_pos⟩
      let j1 : Fin n := ⟨1, by omega⟩
      have hsum_pref : prefixLoad p σ j 0 + prefixLoad p σ j 1 + prefixLoad p σ j 2 =
          ∑ k : Fin n with k.val < j.val, p k := by
        simpa [Fin.sum_univ_three] using sum_prefixLoad p σ j
      have hpref_add_pj : (∑ k : Fin n with k.val < j.val, p k) + p j ≤ S := by
        have hdisj : j ∉ univ.filter (fun k : Fin n ↦ k.val < j.val) := by simp
        rw [← sum_singleton p j, ← sum_union (disjoint_singleton_right.mpr hdisj)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ hp k
      have h2load : 2 * prefixLoad p σ j (σ j) ≤ prefixLoad p σ j 1 + prefixLoad p σ j 2 := by
        have h1 := hj_rule.2 1 (by decide)
        have h2 := hj_rule.2 2 (by decide)
        linarith
      have hpj_le_pref0 : p j ≤ prefixLoad p σ j 0 := by
        by_cases hp0 : p j0 ≤ (1 / 3 : ℝ) * S
        · have hσ0 : σ j0 = 0 := by
            have h0 := hσ j0
            rw [show (j0 : ℕ) = 0 from rfl, prefixLoad_zero, zero_add, ite_eq_left hp0] at h0
            exact h0
          have hmem : j0 ∈ univ.filter fun k : Fin n ↦ k.val < j.val ∧ σ k = 0 :=
            mem_filter.mpr ⟨mem_univ j0, by dsimp [j0]; omega, hσ0⟩
          have hle0 : p j0 ≤ prefixLoad p σ j 0 := by
            rw [prefixLoad_def]
            exact single_le_sum (fun k _ ↦ hp k) hmem
          exact le_trans (hanti (Fin.le_def.mpr (Nat.zero_le _))) hle0
        · push Not at hp0
          have hσ0_ne : σ j0 ≠ 0 := by
            have h0 := hσ j0
            rw [show (j0 : ℕ) = 0 from rfl, prefixLoad_zero, zero_add,
              ite_eq_right (not_le.mpr hp0)] at h0
            rcases h0.1 with h | h <;> (rw [h]; decide)
          have hpref1_0 : prefixLoad p σ 1 0 = 0 := by
            have hs := prefixLoad_succ p σ j0 0
            rw [show (j0 : ℕ) = 0 from rfl, prefixLoad_zero, ite_eq_right hσ0_ne, add_zero] at hs
            exact hs
          by_cases hp1 : p j1 ≤ (1 / 3 : ℝ) * S
          · have hσ1 : σ j1 = 0 := by
              have h1 := hσ j1
              rw [show (j1 : ℕ) = 1 from rfl, hpref1_0, zero_add, ite_eq_left hp1] at h1
              exact h1
            have hmem : j1 ∈ univ.filter fun k : Fin n ↦ k.val < j.val ∧ σ k = 0 :=
              mem_filter.mpr ⟨mem_univ j1, by dsimp [j1]; omega, hσ1⟩
            have hle1 : p j1 ≤ prefixLoad p σ j 0 := by
              rw [prefixLoad_def]
              exact single_le_sum (fun k _ ↦ hp k) hmem
            exact le_trans (hanti (Fin.le_def.mpr (by dsimp [j1]; omega))) hle1
          · push Not at hp1
            have hσ1_ne : σ j1 ≠ 0 := by
              have h1 := hσ j1
              rw [show (j1 : ℕ) = 1 from rfl, hpref1_0, zero_add,
                ite_eq_right (not_le.mpr hp1)] at h1
              rcases h1.1 with h | h <;> (rw [h]; decide)
            exfalso
            have hsub : prefixLoad p σ j 0 + p j ≤ ∑ k ∈ (univ.erase j0).erase j1, p k := by
              rw [prefixLoad_def]
              have hdisj : j ∉ univ.filter (fun k : Fin n ↦ k.val < j.val ∧ σ k = 0) := by simp
              rw [← sum_singleton p j, ← sum_union (disjoint_singleton_right.mpr hdisj)]
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hp k)
              intro k hk
              simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton,
                mem_erase] at hk ⊢
              rcases hk with ⟨_, hσk⟩ | rfl
              · exact ⟨fun hkj1 ↦ hσ1_ne (hkj1 ▸ hσk),
                  fun hkj0 ↦ hσ0_ne (hkj0 ▸ hσk), trivial⟩
              · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega,
                  fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega, trivial⟩
            have herase : ∑ k ∈ (univ.erase j0).erase j1, p k = S - p j0 - p j1 := by
              have h1 := add_sum_erase univ p (mem_univ j0)
              have hj1_in : j1 ∈ univ.erase j0 :=
                mem_erase.mpr ⟨by simp [Fin.ext_iff, j0, j1], mem_univ j1⟩
              have h2 := add_sum_erase (univ.erase j0) p hj1_in
              linarith
            linarith
      dsimp only [B]; linarith

/-! ### Theorem 9 (`main.tex:380-382`): Refutation for Both Literal and Proof-Implied `I3DS` -/

private noncomputable def thm9CounterNorm : Fin 4 → ℝ := ![21 / 2, 101 / 10, 33 / 10, 31 / 10]

private theorem sum_thm9CounterNorm : ∑ j : Fin 4, thm9CounterNorm j = 27 := by
  simp [Fin.sum_univ_four, thm9CounterNorm]; norm_num

private theorem optMakespan_thm9CounterNorm : optMakespan 3 thm9CounterNorm = 21 / 2 := by
  refine le_antisymm ?_ ?_
  · let τ : Fin 4 → Fin 3 := ![0, 1, 2, 2]
    refine le_trans (optMakespan_le thm9CounterNorm τ) ?_
    rw [makespan_three_eq, load_def, load_def, load_def,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [thm9CounterNorm, τ]
  · exact le_optMakespan thm9CounterNorm
      (fun j ↦ by fin_cases j <;> norm_num [thm9CounterNorm]) 0

private theorem makespan_algI3DS_thm9CounterNorm :
    makespan thm9CounterNorm (algI3DS.schedule thm9CounterNorm) = 103 / 5 := by
  set σ := algI3DS.schedule thm9CounterNorm
  have hstep : ∀ j : Fin 4, σ j =
      if prefixLoad thm9CounterNorm σ j 0 + thm9CounterNorm j ≤
          (1 / 3 : ℝ) * ∑ k, thm9CounterNorm k then 0
      else if prefixLoad thm9CounterNorm σ j 0 + thm9CounterNorm j ≤
          (10 / 27 : ℝ) * ∑ k, thm9CounterNorm k then 1
      else 2 := fun j ↦ algI3DS_schedule_eq thm9CounterNorm j
  have h0 : σ 0 = 2 := by
    rw [hstep 0, Fin.val_zero, prefixLoad_zero, sum_thm9CounterNorm]
    norm_num [thm9CounterNorm]
  have hp1_0 : prefixLoad thm9CounterNorm σ 1 0 = 0 := by
    have h := prefixLoad_succ thm9CounterNorm σ 0 0
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_right (by rw [h0]; decide)] at h; simpa using h
  have h1 : σ 1 = 2 := by
    rw [hstep 1, Fin.val_one, hp1_0, sum_thm9CounterNorm]
    norm_num [thm9CounterNorm]
  have hp2_0 : prefixLoad thm9CounterNorm σ 2 0 = 0 := by
    have h := prefixLoad_succ thm9CounterNorm σ 1 0
    rw [Fin.val_one, hp1_0, ite_eq_right (by rw [h1]; decide)] at h; simpa using h
  have h2 : σ 2 = 0 := by
    rw [hstep 2, Fin.val_two, hp2_0, sum_thm9CounterNorm]
    norm_num [thm9CounterNorm]
  have hp3_0 : prefixLoad thm9CounterNorm σ 3 0 = 33 / 10 := by
    have h := prefixLoad_succ thm9CounterNorm σ 2 0
    rw [Fin.val_two, hp2_0, ite_eq_left h2] at h; simpa [thm9CounterNorm] using h
  have h3 : σ 3 = 0 := by
    rw [hstep 3, show (3 : Fin 4).val = 3 from rfl, hp3_0, sum_thm9CounterNorm]
    norm_num [thm9CounterNorm]
  have hL0 : load thm9CounterNorm σ 0 = 32 / 5 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num [thm9CounterNorm]
  have hL1 : load thm9CounterNorm σ 1 = 0 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num [thm9CounterNorm]
  have hL2 : load thm9CounterNorm σ 2 = 103 / 5 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num [thm9CounterNorm]
  rw [makespan_three_eq, hL0, hL1, hL2]; norm_num

private theorem makespan_algI3DSIntended_thm9CounterNorm :
    makespan thm9CounterNorm (algI3DSIntended.schedule thm9CounterNorm) = 103 / 5 := by
  set σ := algI3DSIntended.schedule thm9CounterNorm
  have hstep : ∀ j : Fin 4, σ j =
      if prefixLoad thm9CounterNorm σ j 0 + thm9CounterNorm j ≤
          (1 / 3 : ℝ) * ∑ k, thm9CounterNorm k then 0
      else if prefixLoad thm9CounterNorm σ j 1 + thm9CounterNorm j ≤
          (10 / 27 : ℝ) * ∑ k, thm9CounterNorm k then 1
      else 2 := fun j ↦ algI3DSIntended_schedule_eq thm9CounterNorm j
  have h0 : σ 0 = 2 := by
    rw [hstep 0, Fin.val_zero, prefixLoad_zero, prefixLoad_zero, sum_thm9CounterNorm]
    norm_num [thm9CounterNorm]
  have hp1_0 : prefixLoad thm9CounterNorm σ 1 0 = 0 := by
    have h := prefixLoad_succ thm9CounterNorm σ 0 0
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_right (by rw [h0]; decide)] at h; simpa using h
  have hp1_1 : prefixLoad thm9CounterNorm σ 1 1 = 0 := by
    have h := prefixLoad_succ thm9CounterNorm σ 0 1
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_right (by rw [h0]; decide)] at h; simpa using h
  have h1 : σ 1 = 2 := by
    rw [hstep 1, Fin.val_one, hp1_0, hp1_1, sum_thm9CounterNorm]
    norm_num [thm9CounterNorm]
  have hp2_0 : prefixLoad thm9CounterNorm σ 2 0 = 0 := by
    have h := prefixLoad_succ thm9CounterNorm σ 1 0
    rw [Fin.val_one, hp1_0, ite_eq_right (by rw [h1]; decide)] at h; simpa using h
  have h2 : σ 2 = 0 := by
    rw [hstep 2, Fin.val_two, hp2_0, sum_thm9CounterNorm]
    norm_num [thm9CounterNorm]
  have hp3_0 : prefixLoad thm9CounterNorm σ 3 0 = 33 / 10 := by
    have h := prefixLoad_succ thm9CounterNorm σ 2 0
    rw [Fin.val_two, hp2_0, ite_eq_left h2] at h; simpa [thm9CounterNorm] using h
  have h3 : σ 3 = 0 := by
    rw [hstep 3, show (3 : Fin 4).val = 3 from rfl, hp3_0, sum_thm9CounterNorm]
    norm_num [thm9CounterNorm]
  have hL0 : load thm9CounterNorm σ 0 = 32 / 5 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num [thm9CounterNorm]
  have hL1 : load thm9CounterNorm σ 1 = 0 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num [thm9CounterNorm]
  have hL2 : load thm9CounterNorm σ 2 = 103 / 5 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num [thm9CounterNorm]
  rw [makespan_three_eq, hL0, hL1, hL2]; norm_num

/-- **Refutation of Theorem 9 (`main.tex:380-382`) for literal `algI3DS`**: On the normalized
`Sum = 27` strictly decreasing (`I_2`) sequence `![21 / 2, 101 / 10, 33 / 10, 31 / 10]`
(`n = 4 ≥ 4`, `p_j ≥ 3.1 ≥ 3`), `algI3DS` incurs makespan `103 / 5` while
`optMakespan 3 = fractionalLowerBound 3 = 21 / 2`, giving ratio `206 / 105 > 10 / 9 > 1.11`. -/
theorem theorem9_refuted_normalized :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      4 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧ ∑ j, p j = 27 ∧
      0 < optMakespan 3 p ∧
      (10 / 9 : ℝ) < makespan p (algI3DS.schedule p) / optMakespan 3 p := by
  refine ⟨4, thm9CounterNorm, by decide, ?_, ?_, sum_thm9CounterNorm,
    by rw [optMakespan_thm9CounterNorm]; norm_num, ?_⟩
  · intro j; fin_cases j <;> norm_num [thm9CounterNorm]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm9CounterNorm] <;> norm_num
  · rw [makespan_algI3DS_thm9CounterNorm, optMakespan_thm9CounterNorm]; norm_num

/-- **Refutation of Theorem 9 (`main.tex:380-382`) for proof-implied `algI3DSIntended`**: On the
exact same normalized `Sum = 27` sequence `![21 / 2, 101 / 10, 33 / 10, 31 / 10]`,
`algI3DSIntended` also incurs makespan `103 / 5` against `optMakespan 3 = 21 / 2`, giving ratio
`206 / 105 > 10 / 9 > 1.11`. -/
theorem theorem9_intended_refuted_normalized :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      4 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧ ∑ j, p j = 27 ∧
      0 < optMakespan 3 p ∧
      (10 / 9 : ℝ) < makespan p (algI3DSIntended.schedule p) / optMakespan 3 p := by
  refine ⟨4, thm9CounterNorm, by decide, ?_, ?_, sum_thm9CounterNorm,
    by rw [optMakespan_thm9CounterNorm]; norm_num, ?_⟩
  · intro j; fin_cases j <;> norm_num [thm9CounterNorm]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm9CounterNorm] <;> norm_num
  · rw [makespan_algI3DSIntended_thm9CounterNorm, optMakespan_thm9CounterNorm]; norm_num

private noncomputable def thm9SmallFirst : Fin 6 → ℝ :=
  ![51 / 10, 46 / 10, 45 / 10, 44 / 10, 43 / 10, 41 / 10]

private theorem sum_thm9SmallFirst : ∑ j : Fin 6, thm9SmallFirst j = 27 := by
  simp [Fin.sum_univ_six, thm9SmallFirst]; norm_num

private theorem optMakespan_thm9SmallFirst_le : optMakespan 3 thm9SmallFirst ≤ 46 / 5 := by
  let τ : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 0]
  refine le_trans (optMakespan_le thm9SmallFirst τ) ?_
  rw [makespan_three_eq, load_def, load_def, load_def,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]
  norm_num [thm9SmallFirst, τ]

private theorem strictAnti_thm9SmallFirst : StrictAnti thm9SmallFirst := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm9SmallFirst] <;> norm_num

private theorem makespan_algI3DSIntended_thm9SmallFirst :
    makespan thm9SmallFirst (algI3DSIntended.schedule thm9SmallFirst) = 64 / 5 := by
  set p := thm9SmallFirst
  set σ := algI3DSIntended.schedule p
  have hstep : ∀ j : Fin 6, σ j =
      if prefixLoad p σ j 0 + p j ≤ (1 / 3 : ℝ) * ∑ k, p k then 0
      else if prefixLoad p σ j 1 + p j ≤ (10 / 27 : ℝ) * ∑ k, p k then 1
      else 2 := fun j ↦ algI3DSIntended_schedule_eq p j
  have h0 : σ 0 = 0 := by
    rw [hstep 0, Fin.val_zero, prefixLoad_zero, sum_thm9SmallFirst]
    norm_num [p, thm9SmallFirst]
  have hp1_0 : prefixLoad p σ 1 0 = 51 / 10 := by
    have h := prefixLoad_succ p σ 0 0
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_left h0] at h; simpa [p, thm9SmallFirst] using h
  have hp1_1 : prefixLoad p σ 1 1 = 0 := by
    have h := prefixLoad_succ p σ 0 1
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_right (by rw [h0]; decide)] at h; simpa using h
  have h1 : σ 1 = 1 := by
    rw [hstep 1, Fin.val_one, hp1_0, hp1_1, sum_thm9SmallFirst]
    norm_num [p, thm9SmallFirst]
  have hp2_0 : prefixLoad p σ 2 0 = 51 / 10 := by
    have h := prefixLoad_succ p σ 1 0
    rw [Fin.val_one, hp1_0, ite_eq_right (by rw [h1]; decide)] at h; simpa using h
  have hp2_1 : prefixLoad p σ 2 1 = 46 / 10 := by
    have h := prefixLoad_succ p σ 1 1
    rw [Fin.val_one, hp1_1, ite_eq_left h1] at h; simpa [p, thm9SmallFirst] using h
  have h2 : σ 2 = 1 := by
    rw [hstep 2, Fin.val_two, hp2_0, hp2_1, sum_thm9SmallFirst]
    norm_num [p, thm9SmallFirst]
  have hp3_0 : prefixLoad p σ 3 0 = 51 / 10 := by
    have h := prefixLoad_succ p σ 2 0
    rw [Fin.val_two, hp2_0, ite_eq_right (by rw [h2]; decide)] at h; simpa using h
  have hp3_1 : prefixLoad p σ 3 1 = 91 / 10 := by
    have h := prefixLoad_succ p σ 2 1
    rw [Fin.val_two, hp2_1, ite_eq_left h2] at h; rw [h]; norm_num [p, thm9SmallFirst]
  have h3 : σ 3 = 2 := by
    rw [hstep 3, show (3 : Fin 6).val = 3 from rfl, hp3_0, hp3_1, sum_thm9SmallFirst]
    norm_num [p, thm9SmallFirst]
  have hp4_0 : prefixLoad p σ 4 0 = 51 / 10 := by
    have h := prefixLoad_succ p σ 3 0
    rw [show (3 : Fin 6).val = 3 from rfl, hp3_0, ite_eq_right (by rw [h3]; decide)] at h
    simpa using h
  have hp4_1 : prefixLoad p σ 4 1 = 91 / 10 := by
    have h := prefixLoad_succ p σ 3 1
    rw [show (3 : Fin 6).val = 3 from rfl, hp3_1, ite_eq_right (by rw [h3]; decide)] at h
    simpa using h
  have h4 : σ 4 = 2 := by
    rw [hstep 4, show (4 : Fin 6).val = 4 from rfl, hp4_0, hp4_1, sum_thm9SmallFirst]
    norm_num [p, thm9SmallFirst]
  have hp5_0 : prefixLoad p σ 5 0 = 51 / 10 := by
    have h := prefixLoad_succ p σ 4 0
    rw [show (4 : Fin 6).val = 4 from rfl, hp4_0, ite_eq_right (by rw [h4]; decide)] at h
    simpa using h
  have hp5_1 : prefixLoad p σ 5 1 = 91 / 10 := by
    have h := prefixLoad_succ p σ 4 1
    rw [show (4 : Fin 6).val = 4 from rfl, hp4_1, ite_eq_right (by rw [h4]; decide)] at h
    simpa using h
  have h5 : σ 5 = 2 := by
    rw [hstep 5, show (5 : Fin 6).val = 5 from rfl, hp5_0, hp5_1, sum_thm9SmallFirst]
    norm_num [p, thm9SmallFirst]
  have hL0 : load p σ 0 = 51 / 10 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    norm_num [p, thm9SmallFirst]
  have hL1 : load p σ 1 = 91 / 10 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    norm_num [p, thm9SmallFirst]
  have hL2 : load p σ 2 = 64 / 5 := by
    rw [load_def, Finset.sum_filter, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    norm_num [p, thm9SmallFirst]
  rw [makespan_three_eq, hL0, hL1, hL2]; norm_num

/-- **Refutation of Theorem 9 even when `p_1 < (1 / 3) * Sum` (`algI3DSIntended`)**: On
`![51 / 10, 46 / 10, 45 / 10, 44 / 10, 43 / 10, 41 / 10]` (`Sum = 27`, `n = 6 ≥ 4`, `p_j ≥ 4.1`,
`p_0 = 5.1 < 9`), `algI3DSIntended` incurs makespan `64 / 5` while `optMakespan 3 ≤ 46 / 5`,
giving ratio `≥ 32 / 23 > 10 / 9 > 1.11`. -/
theorem theorem9_intended_refuted_small_first :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      4 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧ ∑ j, p j = 27 ∧
      (∀ j, p j < (1 / 3 : ℝ) * ∑ k, p k) ∧
      0 < optMakespan 3 p ∧
      (10 / 9 : ℝ) < makespan p (algI3DSIntended.schedule p) / optMakespan 3 p := by
  have hopt_pos : 0 < optMakespan 3 thm9SmallFirst :=
    optMakespan_pos thm9SmallFirst (fun j ↦ by fin_cases j <;> norm_num [thm9SmallFirst]) 0
      (by norm_num [thm9SmallFirst])
  refine ⟨6, thm9SmallFirst, by decide, ?_, strictAnti_thm9SmallFirst, sum_thm9SmallFirst, ?_,
    hopt_pos, ?_⟩
  · intro j; fin_cases j <;> norm_num [thm9SmallFirst]
  · intro j; rw [sum_thm9SmallFirst]; fin_cases j <;> norm_num [thm9SmallFirst]
  · rw [lt_div_iff₀ hopt_pos, makespan_algI3DSIntended_thm9SmallFirst]
    linarith [optMakespan_thm9SmallFirst_le]

/-- Explicit negation of Theorem 9 (`main.tex:380-382`) for literal `algI3DS`. -/
theorem not_theorem9 :
    ¬ ∀ {n : ℕ} (p : Fin n → ℝ),
        4 ≤ n → (∀ j, 3 ≤ p j) → StrictAnti p →
        makespan p (algI3DS.schedule p) / optMakespan 3 p ≤ 10 / 9 := by
  intro hall
  obtain ⟨n, p, hn, hp, hanti, _, _, hgt⟩ := theorem9_refuted_normalized
  linarith [hall p hn hp hanti]

/-- Explicit negation of Theorem 9 (`main.tex:380-382`) for literal `algI3DS`, even under the
normalized `∑ j, p j = 27` assumption (`main.tex:358, 378, 384`). -/
theorem not_theorem9_sum27 :
    ¬ ∀ {n : ℕ} (p : Fin n → ℝ),
        4 ≤ n → (∀ j, 3 ≤ p j) → StrictAnti p → ∑ j, p j = 27 →
        makespan p (algI3DS.schedule p) / optMakespan 3 p ≤ 10 / 9 := by
  intro hall
  obtain ⟨n, p, hn, hp, hanti, hsum, _, hgt⟩ := theorem9_refuted_normalized
  linarith [hall p hn hp hanti hsum]

/-- Explicit negation of Theorem 9 (`main.tex:380-382`) for proof-implied `algI3DSIntended`. -/
theorem not_theorem9_intended :
    ¬ ∀ {n : ℕ} (p : Fin n → ℝ),
        4 ≤ n → (∀ j, 3 ≤ p j) → StrictAnti p →
        makespan p (algI3DSIntended.schedule p) / optMakespan 3 p ≤ 10 / 9 := by
  intro hall
  obtain ⟨n, p, hn, hp, hanti, _, _, hgt⟩ := theorem9_intended_refuted_normalized
  linarith [hall p hn hp hanti]

/-- Explicit negation of Theorem 9 (`main.tex:380-382`) for proof-implied `algI3DSIntended`, even
under the normalized `∑ j, p j = 27` assumption. -/
theorem not_theorem9_intended_sum27 :
    ¬ ∀ {n : ℕ} (p : Fin n → ℝ),
        4 ≤ n → (∀ j, 3 ≤ p j) → StrictAnti p → ∑ j, p j = 27 →
        makespan p (algI3DSIntended.schedule p) / optMakespan 3 p ≤ 10 / 9 := by
  intro hall
  obtain ⟨n, p, hn, hp, hanti, hsum, _, hgt⟩ := theorem9_intended_refuted_normalized
  linarith [hall p hn hp hanti hsum]

/-- Non-vacuity witness for three-machine standing hypotheses: `![17, 15, 14, 13, 12, 11]` is a
non-degenerate strictly decreasing (`I_2`, hence `Decr`) instance with `n = 6 ≥ 4`, `p_j ≥ 3`,
`0 < optMakespan 3 p`, inhabited by `Is3DSSchedule` (`alg3DS`), `algI3DS`, and `algI3DSIntended`.
-/
theorem threeMachines_nonvacuity :
    ∃ (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Fin 3),
      4 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧ Antitone p ∧
      Is3DSSchedule p σ ∧ 0 < optMakespan 3 p ∧ 0 < makespan p σ := by
  obtain ⟨n, p, hn, hge, hanti, hopt, hgt⟩ := theorem8_refuted
  refine ⟨n, p, alg3DS.schedule p, hn, hge, hanti, hanti.antitone, is3DSSchedule_alg3DS p, hopt,
    ?_⟩
  have h := hgt (alg3DS.schedule p) (is3DSSchedule_alg3DS p)
  rw [lt_div_iff₀ hopt] at h
  linarith

end Papers.arxiv_2106_04629
