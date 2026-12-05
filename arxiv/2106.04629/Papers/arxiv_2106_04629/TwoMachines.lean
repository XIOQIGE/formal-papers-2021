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
import CslibFrontier.Algorithms.Lean.Scheduling.LPT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two Identical Parallel Machines (`P_2 | Decr, Sum | C_max`)

Formalization of Section 3.1 (`main.tex:137-270`) of Debasis Dwibedy and Rakesh Mohanty,
*New Competitive Semi-online Scheduling Algorithms for Small Number of Identical Machines*
(`arXiv:2106.04629v1`), under standard Lean axioms.

## Main results

* **Theorem 1 (`main.tex:141-143`) — Refuted (`theorem1_refuted`, `not_theorem1`)**:
  Against the true optimal offline makespan `optMakespan`, Graham's `listScheduleAlg 2 ℝ`
  (via `CslibFrontier.Algorithms.Lean.Scheduling.LPT`) is a deterministic semi-online algorithm
  achieving competitive ratio at most `7 / 6 < 1.33 < 4 / 3` on all `Decr` instances. The
  companion `theorem1_fractional_lower_bound` explains why the paper obtained `4 / 3` against the
  Table 1 fractional lower bound `fractionalLowerBound 2`.
* **Theorem 2 (`main.tex:162-164`) — Proved (`theorem2`, `theorem2_strong`)**:
  Every deterministic semi-online algorithm for `P_2 | Decr, Sum | C_max` with strictly decreasing
  jobs `I_2` incurs ratio at least `83 / 75 > 26 / 25 = 1.04` on a 6-job `I_2` adversary family.
* **Theorem 3 (`main.tex:195-198`) — Proved (`theorem3`, `theorem3_fractional`)**:
  On equal-size jobs `I_1`, Algorithm `2DS` achieves exact optimality `C_{2DS} = C_{OPT}` (ratio
  `1 ≤ 1.33 ≤ 4 / 3`), and ratio at most `4 / 3` against `fractionalLowerBound 2` for `n ≥ 3`.
* **Theorem 4 (`main.tex:207-209`) — Refuted (`theorem4_refuted`, `not_theorem4`,
  `theorem4_refuted_fractional`)**:
  On the `I_2` instance `![12, 10, 9, 8]`, `C_{2DS} = 27` while `optMakespan 2 = 20` (`27 / 20 =
  1.35 > 4 / 3 > 1.33`), and `fractionalLowerBound 2 = 39 / 2` (`18 / 13 > 4 / 3`). Companion
  `makespan_alg2DS_le_three_halves` establishes the true sharp upper bound `3 / 2` for `2DS`.
* **Theorem 5 (`main.tex:259-261`) — Proved (`makespan_algI2DS_le_seven_sixths`, `theorem5`,
  `theorem5_tight`)**:
  Algorithm `I2DS` achieves makespan at most `(7 / 6) * optMakespan 2 p` for all nonnegative
  `Antitone` sequences (generalizing Theorem 5's `I_2`, `n ≥ 3`, `p_n ≥ 3` hypotheses). The bound
  `7 / 6` is attained on `![9, 7, 5, 3]` (showing that the paper's `1.16` is a two-decimal
  truncation of `7 / 6` derived on `main.tex:269`), whereas `theorem5_fractional_counterexample`
  shows that `I2DS` exceeds `7 / 6` against `fractionalLowerBound 2` on `![9 / 2, 4, 7 / 2]`.
-/

public section

namespace Papers.arxiv_2106_04629

open Finset
open Cslib.Algorithms.Lean.Scheduling

private theorem load_two_add {n : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin 2) :
    load p σ 0 + load p σ 1 = ∑ j, p j := by
  simpa [Fin.sum_univ_two] using sum_load p σ

/-! ### Theorem 1 (`main.tex:141-143`): Refutation under `optMakespan` and Fractional Note -/

/-- **Refutation of Theorem 1 (`main.tex:141-143`)**: Graham's `listScheduleAlg 2 ℝ` is a
deterministic semi-online algorithm for `P_2 | Decr, Sum | C_max` whose makespan is at most
`(7 / 6) * optMakespan 2 p` on every nonnegative non-increasing (`Decr`) job sequence, strictly
beating the claimed `1.33` (`4 / 3`) lower bound. -/
theorem theorem1_refuted :
    ∃ alg : SemiOnlineAlg 2 ℝ,
      ∀ {n : ℕ} (p : Fin n → ℝ),
        (∀ j, 0 ≤ p j) → Antitone p →
        makespan p (alg.schedule p) ≤ (7 / 6 : ℝ) * optMakespan 2 p := by
  refine ⟨listScheduleAlg 2 ℝ, fun p hp hanti ↦ ?_⟩
  rw [listScheduleAlg_schedule_eq]
  have h := (isListSchedule_listSchedule (m := 2) p).makespan_le_optMakespan_of_antitone hp hanti
  norm_num at h
  exact h

/-- Explicit negation of Theorem 1 (`main.tex:141-143`) in its supremum competitive-ratio form:
not every deterministic semi-online algorithm for `P_2 | Decr, Sum | C_max` has competitive ratio
at least `1.33` (nor `4 / 3`). -/
theorem not_theorem1_sup :
    ¬ ∀ alg : SemiOnlineAlg 2 ℝ,
        ∀ b < (133 / 100 : ℝ),
          ∃ (n : ℕ) (p : Fin n → ℝ),
            0 < n ∧ (∀ j, 0 < p j) ∧ Antitone p ∧
            b * optMakespan 2 p < makespan p (alg.schedule p) := by
  intro hall
  obtain ⟨alg, halg⟩ := theorem1_refuted
  obtain ⟨n, p, _, hpos, hanti, hlt⟩ := hall alg (7 / 6 : ℝ) (by norm_num)
  have hle := halg p (fun j ↦ (hpos j).le) hanti
  linarith

/-- Explicit negation of Theorem 1 (`main.tex:141-143`) in its attained ratio form against
`optMakespan`. -/
theorem not_theorem1 :
    ¬ ∀ alg : SemiOnlineAlg 2 ℝ,
        ∃ (n : ℕ) (p : Fin n → ℝ),
          0 < n ∧ (∀ j, 0 < p j) ∧ Antitone p ∧
          (133 / 100 : ℝ) * optMakespan 2 p ≤ makespan p (alg.schedule p) := by
  intro hall
  obtain ⟨alg, halg⟩ := theorem1_refuted
  obtain ⟨n, p, hn, hpos, hanti, hge⟩ := hall alg
  have hle := halg p (fun j ↦ (hpos j).le) hanti
  have hopt : 0 < optMakespan 2 p :=
    optMakespan_pos p (fun j ↦ (hpos j).le) ⟨0, hn⟩ (hpos ⟨0, hn⟩)
  linarith

/-- Explanatory companion to Theorem 1 (`main.tex:81, 91, 141-154`): against the Table 1
fractional lower bound `fractionalLowerBound 2`, even every offline schedule on the 3-job unit
instance `![1, 1, 1]` has makespan `≥ (4 / 3) * fractionalLowerBound 2` (`2 ≥ 4 / 3 * 3 / 2`),
whereas the true optimal makespan is `2`. -/
theorem theorem1_fractional_lower_bound :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      0 < n ∧ Antitone p ∧ (∀ j, 0 < p j) ∧
      fractionalLowerBound 2 p = 3 / 2 ∧
      optMakespan 2 p = 2 ∧
      ∀ σ : Fin n → Fin 2, (4 / 3 : ℝ) * fractionalLowerBound 2 p ≤ makespan p σ := by
  let p : Fin 3 → ℝ := ![1, 1, 1]
  have hp_pos : ∀ j : Fin 3, 0 < p j := by
    intro j; fin_cases j <;> norm_num [p]
  have hp_anti : Antitone p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [p]
  have hsum : ∑ j : Fin 3, p j = 3 := by
    simp [Fin.sum_univ_three, p]
    norm_num
  have hflb : fractionalLowerBound 2 p = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [fractionalLowerBound_le_iff p (by decide)]
      refine ⟨by rw [hsum]; norm_num, fun j ↦ ?_⟩
      fin_cases j <;> norm_num [p]
    · have := div_sum_le_fractionalLowerBound (m := 2) p (by decide)
      rw [hsum] at this
      norm_num at this
      exact this
  have hall_two : ∀ σ : Fin 3 → Fin 2, (2 : ℝ) ≤ makespan p σ := by
    intro σ
    rw [makespan_two_eq]
    have h0 : load p σ 0 = (if σ 0 = 0 then (1 : ℝ) else 0) + (if σ 1 = 0 then 1 else 0) +
        (if σ 2 = 0 then 1 else 0) := by
      rw [load_def, Finset.sum_filter, Fin.sum_univ_three]
      simp [p]
    have h1 : load p σ 1 = (if σ 0 = 1 then (1 : ℝ) else 0) + (if σ 1 = 1 then 1 else 0) +
        (if σ 2 = 1 then 1 else 0) := by
      rw [load_def, Finset.sum_filter, Fin.sum_univ_three]
      simp [p]
    rw [h0, h1]
    generalize hσ0 : σ 0 = a
    generalize hσ1 : σ 1 = b
    generalize hσ2 : σ 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num
  have hopt : optMakespan 2 p = 2 := by
    refine le_antisymm ?_ ?_
    · let τ : Fin 3 → Fin 2 := ![0, 0, 1]
      refine le_trans (optMakespan_le p τ) ?_
      rw [makespan_two_eq, load_def, load_def, Finset.sum_filter, Finset.sum_filter,
        Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [p, τ]
    · obtain ⟨σ, hσ⟩ := exists_makespan_eq_optMakespan 2 p
      exact hσ ▸ hall_two σ
  refine ⟨3, p, by decide, hp_anti, hp_pos, hflb, hopt, fun σ ↦ ?_⟩
  rw [hflb]
  linarith [hall_two σ]

/-! ### Theorem 2 (`main.tex:162-164`): Lower Bound for `P_2 | Decr, Sum | C_max` with `I_2` -/

private def thm2InstA : Fin 6 → ℝ := ![402, 398, 253, 251, 249, 247]

private def thm2InstB : Fin 6 → ℝ := ![402, 398, 302, 300, 298, 100]

private theorem sum_thm2InstA : ∑ j : Fin 6, thm2InstA j = 1800 := by
  simp [Fin.sum_univ_six, thm2InstA]
  norm_num

private theorem sum_thm2InstB : ∑ j : Fin 6, thm2InstB j = 1800 := by
  simp [Fin.sum_univ_six, thm2InstB]
  norm_num

private theorem strictAnti_thm2InstA : StrictAnti thm2InstA := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [thm2InstA] <;> norm_num

private theorem strictAnti_thm2InstB : StrictAnti thm2InstB := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [thm2InstB] <;> norm_num

private theorem pos_thm2InstA : ∀ j : Fin 6, 0 < thm2InstA j := by
  intro j; fin_cases j <;> norm_num [thm2InstA]

private theorem pos_thm2InstB : ∀ j : Fin 6, 0 < thm2InstB j := by
  intro j; fin_cases j <;> norm_num [thm2InstB]

private theorem optMakespan_thm2InstA : optMakespan 2 thm2InstA = 900 := by
  refine le_antisymm ?_ ?_
  · let τ : Fin 6 → Fin 2 := ![0, 1, 1, 0, 1, 0]
    refine le_trans (optMakespan_le thm2InstA τ) ?_
    rw [makespan_two_eq, load_def, load_def, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_six, Fin.sum_univ_six]
    norm_num [thm2InstA, τ]
  · have h := sum_le_card_nsmul_optMakespan (m := 2) thm2InstA
    rw [sum_thm2InstA, nsmul_eq_mul] at h
    norm_num at h
    linarith

private theorem optMakespan_thm2InstB : optMakespan 2 thm2InstB = 900 := by
  refine le_antisymm ?_ ?_
  · let τ : Fin 6 → Fin 2 := ![0, 0, 1, 1, 1, 0]
    refine le_trans (optMakespan_le thm2InstB τ) ?_
    rw [makespan_two_eq, load_def, load_def, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_six, Fin.sum_univ_six]
    norm_num [thm2InstB, τ]
  · have h := sum_le_card_nsmul_optMakespan (m := 2) thm2InstB
    rw [sum_thm2InstB, nsmul_eq_mul] at h
    norm_num at h
    linarith

private theorem sum_ge_of_subset_load {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (σ : Fin n → Fin m) (i : Fin m) (S : Finset (Fin n)) (hS : ∀ j ∈ S, σ j = i) :
    ∑ j ∈ S, p j ≤ load p σ i := by
  rw [load_def]
  refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hp j)
  exact mem_filter.mpr ⟨mem_univ j, hS j hj⟩

/-- **Strengthened Theorem 2 (`main.tex:162-164`)**: Every deterministic semi-online algorithm for
`P_2 | Decr, Sum | C_max` with strictly decreasing jobs (`I_2`) incurs competitive ratio at least
`83 / 75 > 26 / 25 = 1.04` against `optMakespan 2` (and identically against
`fractionalLowerBound 2`, since both equal `900` on the adversary instances). -/
theorem theorem2_strong (alg : SemiOnlineAlg 2 ℝ) :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      0 < n ∧ (∀ j, 0 < p j) ∧ StrictAnti p ∧
      0 < optMakespan 2 p ∧
      (83 / 75 : ℝ) * optMakespan 2 p ≤ makespan p (alg.schedule p) := by
  have h0_eq : alg.schedule thm2InstA 0 = alg.schedule thm2InstB 0 := by
    apply alg.schedule_eq_of_prefix (by decide) (by decide) (by rw [sum_thm2InstA, sum_thm2InstB])
    intro i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    rfl
  have h1_eq : alg.schedule thm2InstA 1 = alg.schedule thm2InstB 1 := by
    apply alg.schedule_eq_of_prefix (by decide) (by decide) (by rw [sum_thm2InstA, sum_thm2InstB])
    intro i hi
    interval_cases i <;> rfl
  by_cases hsame : alg.schedule thm2InstA 0 = alg.schedule thm2InstA 1
  · refine ⟨6, thm2InstA, by decide, pos_thm2InstA, strictAnti_thm2InstA,
      by rw [optMakespan_thm2InstA]; norm_num, ?_⟩
    rw [optMakespan_thm2InstA]
    set σ := alg.schedule thm2InstA
    set m0 := σ 0
    have hσ1 : σ 1 = m0 := hsame.symm
    have h996 : (996 : ℝ) ≤ makespan thm2InstA σ := by
      by_cases hex : ∃ j : Fin 6, j ∈ ({2, 3, 4, 5} : Finset (Fin 6)) ∧ σ j = m0
      · obtain ⟨j, hj, hσj⟩ := hex
        have hj0 : j ≠ 0 := by
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl <;> decide
        have hj1 : j ≠ 1 := by
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl <;> decide
        have hsub : ∑ k ∈ ({0, 1, j} : Finset (Fin 6)), thm2InstA k ≤ load thm2InstA σ m0 := by
          refine sum_ge_of_subset_load thm2InstA (fun k ↦ (pos_thm2InstA k).le) σ m0 _ ?_
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · rfl
          · exact hσ1
          · exact hσj
        have hsum3 : ∑ k ∈ ({0, 1, j} : Finset (Fin 6)), thm2InstA k =
            402 + 398 + thm2InstA j := by
          rw [sum_insert (by simp [hj0.symm]), sum_insert (by simp [hj1.symm]), sum_singleton]
          norm_num [thm2InstA]
          ring
        have hpj : (247 : ℝ) ≤ thm2InstA j := by
          fin_cases j <;> norm_num [thm2InstA]
        have hle := load_le_makespan thm2InstA σ m0
        linarith
      · push Not at hex
        have hother : ∃ m1 : Fin 2, m1 ≠ m0 ∧
            ∀ j ∈ ({2, 3, 4, 5} : Finset (Fin 6)), σ j = m1 := by
          have hne_sub : ∀ x : Fin 2, 1 - x ≠ x := by intro x; fin_cases x <;> decide
          have heq_sub : ∀ x y : Fin 2, y ≠ x → y = 1 - x := by
            intro x y; fin_cases x <;> fin_cases y <;> decide
          exact ⟨1 - m0, hne_sub m0, fun j hj ↦ heq_sub m0 (σ j) (hex j hj)⟩
        obtain ⟨m1, _, hm1⟩ := hother
        have hsub : ∑ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), thm2InstA k ≤ load thm2InstA σ m1 :=
          sum_ge_of_subset_load thm2InstA (fun k ↦ (pos_thm2InstA k).le) σ m1 _ hm1
        have hsum4 : ∑ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), thm2InstA k = 1000 := by
          norm_num [thm2InstA]
        have hle := load_le_makespan thm2InstA σ m1
        linarith
    linarith
  · refine ⟨6, thm2InstB, by decide, pos_thm2InstB, strictAnti_thm2InstB,
      by rw [optMakespan_thm2InstB]; norm_num, ?_⟩
    rw [optMakespan_thm2InstB]
    set σ := alg.schedule thm2InstB
    have h01 : σ 0 ≠ σ 1 := by
      rw [← h0_eq, ← h1_eq]
      exact hsame
    have h996 : (996 : ℝ) ≤ makespan thm2InstB σ := by
      have hge0 : ∀ a b : Fin 6, a ≠ 0 → b ≠ 0 → a ≠ b → σ a = σ 0 → σ b = σ 0 →
          thm2InstB 0 + thm2InstB a + thm2InstB b ≤ makespan thm2InstB σ := by
        intro a b ha0 hb0 hab ha hb
        have hsub : ∑ k ∈ ({0, a, b} : Finset (Fin 6)), thm2InstB k ≤ load thm2InstB σ (σ 0) := by
          refine sum_ge_of_subset_load thm2InstB (fun k ↦ (pos_thm2InstB k).le) σ (σ 0) _ ?_
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · rfl
          · exact ha
          · exact hb
        have hsum3 : ∑ k ∈ ({0, a, b} : Finset (Fin 6)), thm2InstB k =
            thm2InstB 0 + thm2InstB a + thm2InstB b := by
          rw [sum_insert (by simp [ha0.symm, hb0.symm]), sum_insert (by simp [hab]), sum_singleton]
          ring
        linarith [load_le_makespan thm2InstB σ (σ 0)]
      have hge1 : ∀ a b : Fin 6, a ≠ 1 → b ≠ 1 → a ≠ b → σ a = σ 1 → σ b = σ 1 →
          thm2InstB 1 + thm2InstB a + thm2InstB b ≤ makespan thm2InstB σ := by
        intro a b ha1 hb1 hab ha hb
        have hsub : ∑ k ∈ ({1, a, b} : Finset (Fin 6)), thm2InstB k ≤ load thm2InstB σ (σ 1) := by
          refine sum_ge_of_subset_load thm2InstB (fun k ↦ (pos_thm2InstB k).le) σ (σ 1) _ ?_
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · rfl
          · exact ha
          · exact hb
        have hsum3 : ∑ k ∈ ({1, a, b} : Finset (Fin 6)), thm2InstB k =
            thm2InstB 1 + thm2InstB a + thm2InstB b := by
          rw [sum_insert (by simp [ha1.symm, hb1.symm]), sum_insert (by simp [hab]), sum_singleton]
          ring
        linarith [load_le_makespan thm2InstB σ (σ 1)]
      have hcases : (σ 2 = σ 0 ∧ σ 3 = σ 0) ∨ (σ 2 = σ 0 ∧ σ 4 = σ 0) ∨
          (σ 3 = σ 0 ∧ σ 4 = σ 0) ∨ (σ 2 = σ 1 ∧ σ 3 = σ 1) ∨
          (σ 2 = σ 1 ∧ σ 4 = σ 1) ∨ (σ 3 = σ 1 ∧ σ 4 = σ 1) := by
        generalize h0 : σ 0 = m0 at h01 ⊢
        generalize h1 : σ 1 = m1 at h01 ⊢
        generalize h2 : σ 2 = m2
        generalize h3 : σ 3 = m3
        generalize h4 : σ 4 = m4
        fin_cases m0 <;> fin_cases m1 <;> fin_cases m2 <;> fin_cases m3 <;> fin_cases m4 <;>
          simp_all
      rcases hcases with ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
      · linarith [hge0 2 3 (by decide) (by decide) (by decide) h2 h3,
          show thm2InstB 0 + thm2InstB 2 + thm2InstB 3 = 1004 by norm_num [thm2InstB]]
      · linarith [hge0 2 4 (by decide) (by decide) (by decide) h2 h4,
          show thm2InstB 0 + thm2InstB 2 + thm2InstB 4 = 1002 by norm_num [thm2InstB]]
      · linarith [hge0 3 4 (by decide) (by decide) (by decide) h3 h4,
          show thm2InstB 0 + thm2InstB 3 + thm2InstB 4 = 1000 by norm_num [thm2InstB]]
      · linarith [hge1 2 3 (by decide) (by decide) (by decide) h2 h3,
          show thm2InstB 1 + thm2InstB 2 + thm2InstB 3 = 1000 by norm_num [thm2InstB]]
      · linarith [hge1 2 4 (by decide) (by decide) (by decide) h2 h4,
          show thm2InstB 1 + thm2InstB 2 + thm2InstB 4 = 998 by norm_num [thm2InstB]]
      · linarith [hge1 3 4 (by decide) (by decide) (by decide) h3 h4,
          show thm2InstB 1 + thm2InstB 3 + thm2InstB 4 = 996 by norm_num [thm2InstB]]
    linarith

/-- **Theorem 2 (`main.tex:162-164`)**: Any deterministic semi-online algorithm `alg` for
`P_2 | Decr, Sum | C_max` with strictly decreasing jobs (`I_2`) has competitive ratio at least
`1.04 = 26 / 25`. -/
theorem theorem2 (alg : SemiOnlineAlg 2 ℝ) :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      0 < n ∧ (∀ j, 0 < p j) ∧ StrictAnti p ∧
      0 < optMakespan 2 p ∧
      (26 / 25 : ℝ) ≤ makespan p (alg.schedule p) / optMakespan 2 p := by
  obtain ⟨n, p, hn, hpos, hanti, hopt, hle⟩ := theorem2_strong alg
  refine ⟨n, p, hn, hpos, hanti, hopt, ?_⟩
  rw [le_div_iff₀ hopt]
  linarith

/-! ### Theorem 3 (`main.tex:195-198`): Algorithm `2DS` on Equal-Size Jobs (`I_1`) -/

private theorem prefixLoad_alg2DS_equalJobs {n : ℕ} {x : ℝ} (hx : 0 < x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) :
    ∀ k ≤ n, prefixLoad p (alg2DS.schedule p) k 0 = (min k (n / 2) : ℕ) * x := by
  have hsum : ∑ j : Fin n, p j = (n : ℝ) * x := by
    simp [hp]
  intro k
  induction k with
  | zero =>
    intro _
    simp [prefixLoad_zero]
  | succ k ih =>
    intro hk
    let j : Fin n := ⟨k, hk⟩
    have hstep := prefixLoad_succ p (alg2DS.schedule p) j 0
    have hih := ih (Nat.le_of_succ_le hk)
    change prefixLoad p (alg2DS.schedule p) (j.val + 1) 0 = _
    rw [hstep, hih, hp j]
    by_cases hka : k < n / 2
    · have hmin1 : min k (n / 2) = k := Nat.min_eq_left hka.le
      have hmin2 : min (k + 1) (n / 2) = k + 1 := Nat.min_eq_left hka
      have hle : (k : ℝ) * x + x ≤ (1 / 2 : ℝ) * ∑ i, p i := by
        rw [hsum]
        have hnat : 2 * (k + 1) ≤ n := by omega
        have hreal : (2 : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnat
        nlinarith
      have h0 : alg2DS.schedule p j = 0 := by
        rw [alg2DS_schedule_eq_zero_iff, hih, hmin1, hp j]
        exact hle
      rw [ite_eq_left h0, hmin1, hmin2]
      push_cast
      ring
    · have hmin1 : min k (n / 2) = n / 2 := Nat.min_eq_right (Nat.le_of_not_lt hka)
      have hmin2 : min (k + 1) (n / 2) = n / 2 :=
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_lt hka) (Nat.le_succ k))
      have hgt : (1 / 2 : ℝ) * ∑ i, p i < ((n / 2 : ℕ) : ℝ) * x + x := by
        rw [hsum]
        have hnat : n < 2 * (n / 2 + 1) := by omega
        have hreal : (n : ℝ) < (2 : ℝ) * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        nlinarith
      have h1 : alg2DS.schedule p j = 1 := by
        rw [alg2DS_schedule_eq_one_iff, hih, hmin1, hp j]
        exact hgt
      have hne : alg2DS.schedule p j ≠ 0 := by rw [h1]; decide
      rw [ite_eq_right hne, add_zero, hmin1, hmin2]

/-- On `n` equal-size jobs of size `x > 0`, Algorithm `2DS` achieves exact makespan
`((n - n / 2 : ℕ) : ℝ) * x = optMakespan 2 p`. -/
theorem makespan_alg2DS_equalJobs {n : ℕ} {x : ℝ} (hx : 0 < x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) :
    makespan p (alg2DS.schedule p) = ((n - n / 2 : ℕ) : ℝ) * x ∧
      optMakespan 2 p = ((n - n / 2 : ℕ) : ℝ) * x := by
  have hsum : ∑ j : Fin n, p j = (n : ℝ) * x := by simp [hp]
  have hL0 : load p (alg2DS.schedule p) 0 = ((n / 2 : ℕ) : ℝ) * x := by
    rw [← prefixLoad_of_le p (alg2DS.schedule p) le_rfl 0,
      prefixLoad_alg2DS_equalJobs hx hp n le_rfl, Nat.min_eq_right (Nat.div_le_self n 2)]
  have hL1 : load p (alg2DS.schedule p) 1 = ((n - n / 2 : ℕ) : ℝ) * x := by
    have hadd := load_two_add p (alg2DS.schedule p)
    rw [hsum, hL0] at hadd
    have hsub : ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) - ((n / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.div_le_self n 2)]
    rw [hsub]
    linarith
  have hms : makespan p (alg2DS.schedule p) = ((n - n / 2 : ℕ) : ℝ) * x := by
    rw [makespan_two_eq, hL0, hL1]
    have hle : ((n / 2 : ℕ) : ℝ) ≤ ((n - n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n / 2 ≤ n - n / 2 by omega)
    exact max_eq_right (mul_le_mul_of_nonneg_right hle hx.le)
  refine ⟨hms, le_antisymm (hms ▸ optMakespan_le p _) ?_⟩
  obtain ⟨τ, hτ⟩ := exists_makespan_eq_optMakespan 2 p
  rw [← hτ, makespan_two_eq]
  have hload : ∀ i : Fin 2, load p τ i = (#(univ.filter fun j : Fin n ↦ τ j = i) : ℝ) * x := by
    intro i
    rw [load_def]
    simp [hp]
  have hcard : #(univ.filter fun j : Fin n ↦ τ j = 0) +
      #(univ.filter fun j : Fin n ↦ τ j = 1) = n := by
    have h := card_eq_sum_card_fiberwise (f := τ) (s := (univ : Finset (Fin n)))
      (t := (univ : Finset (Fin 2))) (fun _ _ ↦ mem_univ _)
    simp only [card_univ, Fintype.card_fin, Fin.sum_univ_two] at h
    exact h.symm
  have hmax : n - n / 2 ≤ max (#(univ.filter fun j : Fin n ↦ τ j = 0))
      (#(univ.filter fun j : Fin n ↦ τ j = 1)) := by omega
  rw [hload 0, hload 1, ← max_mul_of_nonneg _ _ hx.le]
  have hmaxR : ((n - n / 2 : ℕ) : ℝ) ≤
      max (#(univ.filter fun j : Fin n ↦ τ j = 0) : ℝ)
        (#(univ.filter fun j : Fin n ↦ τ j = 1) : ℝ) := by
    exact_mod_cast hmax
  exact mul_le_mul_of_nonneg_right hmaxR hx.le

/-- **Theorem 3 (`main.tex:195-198`)**: For `P_2 | Sum | C_max` with equal-size jobs `I_1`
(`p_i = x`, `x ≥ 1`, `n ≥ 3`), Algorithm `2DS` satisfies `C_{2DS} / C_{OPT} ≤ 1.33` (in fact
`C_{2DS} / C_{OPT} = 1`). -/
theorem theorem3 {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : 1 ≤ x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) :
    makespan p (alg2DS.schedule p) / optMakespan 2 p ≤ 133 / 100 := by
  have hxpos : 0 < x := by linarith
  obtain ⟨hms, hopt⟩ := makespan_alg2DS_equalJobs hxpos hp
  have hopt_pos : 0 < optMakespan 2 p := by
    rw [hopt]
    have h1 : (0 : ℝ) < ((n - n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - n / 2 by omega)
    positivity
  rw [hms, hopt, div_self (by rw [← hopt]; exact hopt_pos.ne')]
  norm_num

/-- **Theorem 3 against Table 1 `fractionalLowerBound 2` (`main.tex:195-206`)**: For `n ≥ 3`
equal-size jobs of size `x ≥ 1`, Algorithm `2DS` satisfies
`C_{2DS} / fractionalLowerBound 2 p ≤ 4 / 3`. -/
theorem theorem3_fractional {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : 1 ≤ x)
    {p : Fin n → ℝ} (hp : ∀ j, p j = x) :
    makespan p (alg2DS.schedule p) / fractionalLowerBound 2 p ≤ 4 / 3 := by
  have hxpos : 0 < x := by linarith
  obtain ⟨hms, _⟩ := makespan_alg2DS_equalJobs hxpos hp
  have hsum : ∑ j : Fin n, p j = (n : ℝ) * x := by simp [hp]
  have hflb_ge : (n : ℝ) * x / 2 ≤ fractionalLowerBound 2 p := by
    have := div_sum_le_fractionalLowerBound (m := 2) p (by omega)
    simpa [hsum] using this
  have hflb_pos : 0 < fractionalLowerBound 2 p := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith [mul_pos hnR hxpos]
  rw [div_le_iff₀ hflb_pos, hms]
  have hnat : 3 * (n - n / 2) ≤ 2 * n := by omega
  have hreal : (3 : ℝ) * ((n - n / 2 : ℕ) : ℝ) ≤ (2 : ℝ) * (n : ℝ) := by exact_mod_cast hnat
  nlinarith

/-! ### Theorem 4 (`main.tex:207-209`): Refutation of `4 / 3` and Sharp `3 / 2` Bound for `2DS` -/

private def thm4Counter : Fin 4 → ℝ := ![12, 10, 9, 8]

private theorem sum_thm4Counter : ∑ j : Fin 4, thm4Counter j = 39 := by
  simp [Fin.sum_univ_four, thm4Counter]
  norm_num

private theorem makespan_alg2DS_thm4Counter :
    makespan thm4Counter (alg2DS.schedule thm4Counter) = 27 := by
  set σ := alg2DS.schedule thm4Counter
  have h0 : σ 0 = 0 := by
    rw [alg2DS_schedule_eq_zero_iff, Fin.val_zero, prefixLoad_zero, sum_thm4Counter]
    norm_num [thm4Counter]
  have hp1 : prefixLoad thm4Counter σ 1 0 = 12 := by
    have h := prefixLoad_succ thm4Counter σ 0 0
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_left h0] at h
    simpa [thm4Counter] using h
  have h1 : σ 1 = 1 := by
    rw [alg2DS_schedule_eq_one_iff, Fin.val_one, hp1, sum_thm4Counter]
    norm_num [thm4Counter]
  have hp2 : prefixLoad thm4Counter σ 2 0 = 12 := by
    have h := prefixLoad_succ thm4Counter σ 1 0
    rw [Fin.val_one, hp1, ite_eq_right (by rw [h1]; decide)] at h
    simpa using h
  have h2 : σ 2 = 1 := by
    rw [alg2DS_schedule_eq_one_iff, Fin.val_two, hp2, sum_thm4Counter]
    norm_num [thm4Counter]
  have hp3 : prefixLoad thm4Counter σ 3 0 = 12 := by
    have h := prefixLoad_succ thm4Counter σ 2 0
    rw [Fin.val_two, hp2, ite_eq_right (by rw [h2]; decide)] at h
    simpa using h
  have h3 : σ 3 = 1 := by
    rw [alg2DS_schedule_eq_one_iff, show (3 : Fin 4).val = 3 from rfl, hp3, sum_thm4Counter]
    norm_num [thm4Counter]
  have hL0 : load thm4Counter σ 0 = 12 := by
    rw [← prefixLoad_of_le thm4Counter σ le_rfl 0]
    have h := prefixLoad_succ thm4Counter σ 3 0
    rw [show (3 : Fin 4).val = 3 from rfl, hp3, ite_eq_right (by rw [h3]; decide)] at h
    simpa using h
  have hL1 : load thm4Counter σ 1 = 27 := by
    have hadd := load_two_add thm4Counter σ
    rw [sum_thm4Counter, hL0] at hadd
    linarith
  rw [makespan_two_eq, hL0, hL1]
  norm_num

private theorem optMakespan_thm4Counter_le : optMakespan 2 thm4Counter ≤ 20 := by
  let τ : Fin 4 → Fin 2 := ![0, 1, 1, 0]
  refine le_trans (optMakespan_le thm4Counter τ) ?_
  rw [makespan_two_eq, load_def, load_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [thm4Counter, τ]

/-- **Refutation of Theorem 4 (`main.tex:207-209`)**: The strictly decreasing (`I_2`) positive
integer sequence `![12, 10, 9, 8]` satisfies `n = 4 ≥ 3` and `p_j ≥ 8 ≥ 3`, yet Algorithm `2DS`
produces makespan `27` while `optMakespan 2 ≤ 20`, giving ratio `≥ 27 / 20 = 1.35 > 4 / 3 > 1.33`.
-/
theorem theorem4_refuted :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      3 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧
      0 < optMakespan 2 p ∧
      (4 / 3 : ℝ) < makespan p (alg2DS.schedule p) / optMakespan 2 p := by
  refine ⟨4, thm4Counter, by decide, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [thm4Counter]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm4Counter] <;> norm_num
  · exact optMakespan_pos thm4Counter (fun j ↦ by fin_cases j <;> norm_num [thm4Counter]) 0
      (by norm_num [thm4Counter])
  · have hopt_pos : 0 < optMakespan 2 thm4Counter :=
      optMakespan_pos thm4Counter (fun j ↦ by fin_cases j <;> norm_num [thm4Counter]) 0
        (by norm_num [thm4Counter])
    rw [lt_div_iff₀ hopt_pos, makespan_alg2DS_thm4Counter]
    linarith [optMakespan_thm4Counter_le]

/-- Explicit negation of Theorem 4 (`main.tex:207-209`) for the exact bound `4 / 3` (and hence
for `1.33`). -/
theorem not_theorem4 :
    ¬ ∀ {n : ℕ} (p : Fin n → ℝ),
        3 ≤ n → (∀ j, 3 ≤ p j) → StrictAnti p →
        makespan p (alg2DS.schedule p) / optMakespan 2 p ≤ 4 / 3 := by
  intro hall
  obtain ⟨n, p, hn, hp, hanti, _, hgt⟩ := theorem4_refuted
  linarith [hall p hn hp hanti]

/-- **Refutation of Theorem 4 against `fractionalLowerBound 2`**: On `![12, 10, 9, 8]`,
`C_{2DS} / fractionalLowerBound 2 = 27 / (39 / 2) = 18 / 13 > 4 / 3`. -/
theorem theorem4_refuted_fractional :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      3 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧
      0 < fractionalLowerBound 2 p ∧
      (4 / 3 : ℝ) < makespan p (alg2DS.schedule p) / fractionalLowerBound 2 p := by
  refine ⟨4, thm4Counter, by decide, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [thm4Counter]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm4Counter] <;> norm_num
  · exact fractionalLowerBound_pos thm4Counter 0 (by norm_num [thm4Counter])
  · have hflb_pos : 0 < fractionalLowerBound 2 thm4Counter :=
      fractionalLowerBound_pos thm4Counter 0 (by norm_num [thm4Counter])
    have hflb_le : fractionalLowerBound 2 thm4Counter ≤ 20 :=
      le_trans (fractionalLowerBound_le_optMakespan thm4Counter
        (fun j ↦ by fin_cases j <;> norm_num [thm4Counter])) optMakespan_thm4Counter_le
    rw [lt_div_iff₀ hflb_pos, makespan_alg2DS_thm4Counter]
    linarith

/-- **Sharp companion upper bound for Algorithm `2DS`**: For every nonnegative non-increasing
(`Decr`) job sequence, `C_{2DS} ≤ (3 / 2) * fractionalLowerBound 2 p ≤ (3 / 2) * optMakespan 2 p`.
-/
theorem makespan_alg2DS_le_three_halves {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hanti : Antitone p) :
    makespan p (alg2DS.schedule p) ≤ (3 / 2 : ℝ) * fractionalLowerBound 2 p ∧
      makespan p (alg2DS.schedule p) ≤ (3 / 2 : ℝ) * optMakespan 2 p := by
  set σ := alg2DS.schedule p
  set S := ∑ j, p j
  have hflb_le : fractionalLowerBound 2 p ≤ optMakespan 2 p :=
    fractionalLowerBound_le_optMakespan p hp
  suffices h : makespan p σ ≤ (3 / 2 : ℝ) * fractionalLowerBound 2 p from
    ⟨h, le_trans h (by linarith)⟩
  by_cases hn : n = 0
  · subst hn
    have hms0 : makespan p σ = 0 := by
      rw [makespan_two_eq, load_def, load_def]
      simp
    rw [hms0]
    have := fractionalLowerBound_nonneg (m := 2) p hp
    linarith
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hadd : load p σ 0 + load p σ 1 = S := load_two_add p σ
  have hL0 : load p σ 0 ≤ (1 / 2 : ℝ) * S := load_zero_alg2DS_le p hp
  have havg : S / 2 ≤ fractionalLowerBound 2 p := div_sum_le_fractionalLowerBound p hn_pos
  have hS_nonneg : 0 ≤ S := sum_nonneg fun j _ ↦ hp j
  rw [makespan_two_eq]
  refine max_le (by linarith) ?_
  by_cases hL1 : load p σ 1 ≤ (3 / 4 : ℝ) * S
  · linarith
  push Not at hL1
  have hL0_lt : load p σ 0 < (1 / 4 : ℝ) * S := by linarith
  have hS_pos : 0 < S := by
    have hL0_nn : 0 ≤ load p σ 0 := by
      rw [load_def]; exact sum_nonneg fun j _ ↦ hp j
    linarith
  let j0 : Fin n := ⟨0, hn_pos⟩
  by_cases hp0 : (1 / 2 : ℝ) * S < p j0
  · -- `J_0` goes to `M_2`, and all remaining jobs sum to `< S / 2` so all go to `M_1`.
    have hσ0 : σ j0 = 1 := by
      rw [alg2DS_schedule_eq_one_iff, show (j0 : ℕ) = 0 from rfl, prefixLoad_zero, zero_add]
      exact hp0
    have hall0 : ∀ j : Fin n, j ≠ j0 → σ j = 0 := by
      intro j hj
      rw [alg2DS_schedule_eq_zero_iff]
      have hsub : prefixLoad p σ j 0 + p j ≤ ∑ k ∈ univ.erase j0, p k := by
        rw [prefixLoad_def]
        have hdisj : j ∉ univ.filter (fun k : Fin n ↦ k.val < j.val ∧ σ k = 0) := by
          simp
        rw [← sum_singleton p j, ← sum_union (disjoint_singleton_right.mpr hdisj)]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hp k)
        intro k hk
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, mem_erase] at hk ⊢
        rcases hk with ⟨_, hσk⟩ | rfl
        · exact ⟨fun hkj0 ↦ by rw [hkj0, hσ0] at hσk; exact absurd hσk (by decide), trivial⟩
        · exact ⟨hj, trivial⟩
      have herase : ∑ k ∈ univ.erase j0, p k = S - p j0 := by
        have := add_sum_erase univ p (mem_univ j0)
        linarith
      linarith
    have hL1_eq : load p σ 1 = p j0 := by
      rw [load_def]
      have hfilt : univ.filter (fun j : Fin n ↦ σ j = 1) = {j0} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h1
          by_contra hne
          rw [hall0 j hne] at h1
          exact absurd h1 (by decide)
        · rintro rfl
          exact hσ0
      rw [hfilt, sum_singleton]
    have hle := le_fractionalLowerBound (m := 2) p j0
    have hflb_nn := fractionalLowerBound_nonneg (m := 2) p hp
    linarith
  · -- `J_0` goes to `M_1`, so `p j ≤ load 0 < S / 4`, contradicting `M_2` nonempty.
    push Not at hp0
    have hσ0 : σ j0 = 0 := by
      rw [alg2DS_schedule_eq_zero_iff, show (j0 : ℕ) = 0 from rfl, prefixLoad_zero, zero_add]
      exact hp0
    have hp0_le_L0 : p j0 ≤ load p σ 0 := by
      rw [load_def]
      exact single_le_sum (fun j _ ↦ hp j) (mem_filter.mpr ⟨mem_univ j0, hσ0⟩)
    have hM2_ne : (univ.filter fun j : Fin n ↦ σ j = 1).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hL1_zero : load p σ 1 = 0 := by rw [load_def, hempty, sum_empty]
      linarith
    obtain ⟨j, hj⟩ := hM2_ne
    have hσj : σ j = 1 := (mem_filter.mp hj).2
    have hgt : (1 / 2 : ℝ) * S < prefixLoad p σ j 0 + p j :=
      (alg2DS_schedule_eq_one_iff p j).mp hσj
    have hpref_le : prefixLoad p σ j 0 ≤ load p σ 0 := prefixLoad_le_load p hp σ j 0
    have hpj_le : p j ≤ p j0 := hanti (Fin.le_def.mpr (Nat.zero_le _))
    linarith

/-! ### Theorem 5 (`main.tex:259-261`): Algorithm `I2DS` Achieves `7 / 6` on All `Decr` Instances -/

/-- **Generalized Theorem 5 (`main.tex:259-261`)**: For every nonnegative non-increasing (`Decr`)
job sequence `p : Fin n → ℝ`, Algorithm `I2DS` achieves makespan `≤ (7 / 6) * optMakespan 2 p`.
-/
theorem makespan_algI2DS_le_seven_sixths {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hanti : Antitone p) :
    makespan p (algI2DS.schedule p) ≤ (7 / 6 : ℝ) * optMakespan 2 p := by
  set σ := algI2DS.schedule p
  set S := ∑ j, p j
  have hadd : load p σ 0 + load p σ 1 = S := load_two_add p σ
  have hL0 : load p σ 0 ≤ (7 / 12 : ℝ) * S := load_zero_algI2DS_le p hp
  have hS_le : S ≤ 2 * optMakespan 2 p := by
    have h := sum_le_card_nsmul_optMakespan (m := 2) p
    rw [nsmul_eq_mul] at h
    norm_num at h
    exact h
  have hS_nn : 0 ≤ S := sum_nonneg fun j _ ↦ hp j
  have hopt_nn : 0 ≤ optMakespan 2 p := by linarith
  rw [makespan_two_eq]
  refine max_le (by linarith) ?_
  by_cases hL1 : load p σ 1 ≤ (7 / 12 : ℝ) * S
  · linarith
  push Not at hL1
  have hL0_lt : load p σ 0 < (5 / 12 : ℝ) * S := by linarith
  have hL0_nn : 0 ≤ load p σ 0 := by rw [load_def]; exact sum_nonneg fun j _ ↦ hp j
  have hS_pos : 0 < S := by linarith
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp [S] at hS_pos
  let j0 : Fin n := ⟨0, hn_pos⟩
  by_cases hp0 : (7 / 12 : ℝ) * S < p j0
  · -- Case 1: `p 0 > (7 / 12) * S`. `J_0` goes to `M_2`, all remaining jobs go to `M_1`.
    have hσ0 : σ j0 = 1 := by
      rw [algI2DS_schedule_eq_one_iff, show (j0 : ℕ) = 0 from rfl, prefixLoad_zero, zero_add]
      exact hp0
    have hall0 : ∀ j : Fin n, j ≠ j0 → σ j = 0 := by
      intro j hj
      rw [algI2DS_schedule_eq_zero_iff]
      have hsub : prefixLoad p σ j 0 + p j ≤ ∑ k ∈ univ.erase j0, p k := by
        rw [prefixLoad_def]
        have hdisj : j ∉ univ.filter (fun k : Fin n ↦ k.val < j.val ∧ σ k = 0) := by simp
        rw [← sum_singleton p j, ← sum_union (disjoint_singleton_right.mpr hdisj)]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hp k)
        intro k hk
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, mem_erase] at hk ⊢
        rcases hk with ⟨_, hσk⟩ | rfl
        · exact ⟨fun hkj0 ↦ by rw [hkj0, hσ0] at hσk; exact absurd hσk (by decide), trivial⟩
        · exact ⟨hj, trivial⟩
      have herase : ∑ k ∈ univ.erase j0, p k = S - p j0 := by
        have := add_sum_erase univ p (mem_univ j0)
        linarith
      linarith
    have hL1_eq : load p σ 1 = p j0 := by
      rw [load_def]
      have hfilt : univ.filter (fun j : Fin n ↦ σ j = 1) = {j0} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h1
          by_contra hne
          rw [hall0 j hne] at h1
          exact absurd h1 (by decide)
        · rintro rfl
          exact hσ0
      rw [hfilt, sum_singleton]
    have hle := le_optMakespan (m := 2) p hp j0
    linarith
  · -- Case 2: `p 0 ≤ (7 / 12) * S`, so `J_0` goes to `M_1`. Analyze the last job `r` on `M_2`.
    push Not at hp0
    have hσ0 : σ j0 = 0 := by
      rw [algI2DS_schedule_eq_zero_iff, show (j0 : ℕ) = 0 from rfl, prefixLoad_zero, zero_add]
      exact hp0
    set M2 : Finset (Fin n) := univ.filter fun j : Fin n ↦ σ j = 1 with hM2_def
    have hM2_ne : M2.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hL1_zero : load p σ 1 = 0 := by rw [load_def, ← hM2_def, hempty, sum_empty]
      linarith
    set r : Fin n := M2.max' hM2_ne with hr_def
    have hr_mem : r ∈ M2 := max'_mem M2 hM2_ne
    have hσr : σ r = 1 := (mem_filter.mp hr_mem).2
    have hM2_le_r : ∀ j ∈ M2, j ≤ r := fun j hj ↦ le_max' M2 j hj
    have hr_gt : (7 / 12 : ℝ) * S < prefixLoad p σ r 0 + p r :=
      (algI2DS_schedule_eq_one_iff p r).mp hσr
    set L0' : ℝ := prefixLoad p σ r 0 with hL0'_def
    have hL0'_le : L0' ≤ load p σ 0 := prefixLoad_le_load p hp σ r 0
    have hL0'_lt : L0' < (5 / 12 : ℝ) * S := lt_of_le_of_lt hL0'_le hL0_lt
    have hpr_lb : (1 / 6 : ℝ) * S < p r := by linarith
    have hpr_pos : 0 < p r := by linarith
    have hr_pos : 0 < r.val := by
      by_contra h0
      have hr0 : r = j0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hr0, hσ0] at hσr
      exact absurd hσr (by decide)
    set E0 : Finset (Fin n) := univ.filter fun j : Fin n ↦ j.val < r.val ∧ σ j = 0 with hE0_def
    have hL0'_sum : L0' = ∑ j ∈ E0, p j := prefixLoad_def p σ r 0
    have hL1_sum : load p σ 1 = ∑ j ∈ M2, p j := load_def p σ 1
    have hj0_E0 : j0 ∈ E0 := mem_filter.mpr ⟨mem_univ j0, hr_pos, hσ0⟩
    have hE0_pos : 1 ≤ #E0 := card_pos.mpr ⟨j0, hj0_E0⟩
    have hE0_ge : (#E0 : ℝ) * p r ≤ L0' := by
      rw [hL0'_sum]
      have h := card_nsmul_le_sum E0 p (p r) fun j hj ↦
        hanti (Fin.le_def.mpr (mem_filter.mp hj).2.1.le)
      rwa [nsmul_eq_mul] at h
    have hM2_ge : (#M2 : ℝ) * p r ≤ load p σ 1 := by
      rw [hL1_sum]
      have h := card_nsmul_le_sum M2 p (p r) fun j hj ↦ hanti (hM2_le_r j hj)
      rwa [nsmul_eq_mul] at h
    have hdisj : Disjoint E0 M2 := by
      rw [disjoint_left]
      intro j hj0 hj1
      have h0' := (mem_filter.mp hj0).2.2
      have h1' := (mem_filter.mp hj1).2
      rw [h0'] at h1'
      exact absurd h1' (by decide)
    have hunion : E0 ∪ M2 = Iic r := by
      ext j
      simp only [mem_union, hE0_def, hM2_def, mem_filter, mem_univ, true_and, mem_Iic]
      constructor
      · rintro (⟨hlt, _⟩ | h1)
        · exact Fin.le_def.mpr hlt.le
        · exact hM2_le_r j (mem_filter.mpr ⟨mem_univ j, h1⟩)
      · intro hle
        generalize hσj : σ j = c
        fin_cases c
        · left
          refine ⟨?_, rfl⟩
          have hne : j ≠ r := by
            intro hEq
            rw [hEq, hσr] at hσj
            exact absurd hσj (by decide)
          exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun hv ↦ hne (Fin.ext hv))
        · exact Or.inr rfl
    have hcard_eq : #E0 + #M2 = r.val + 1 := by
      rw [← card_union_of_disjoint hdisj, hunion, Fin.card_Iic]
    have hE0_le2 : #E0 ≤ 2 := by
      by_contra h3
      have h3R : (3 : ℝ) ≤ (#E0 : ℝ) := by exact_mod_cast (show 3 ≤ #E0 by omega)
      nlinarith
    have hM2_ge2 : 2 ≤ #M2 := by
      by_contra hlt2
      have hcard1 : #M2 = 1 := by
        have hpos1 : 1 ≤ #M2 := card_pos.mpr hM2_ne
        omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hcard1
      have hxr : r = x := mem_singleton.mp (hx ▸ hr_mem)
      have hL1_pr : load p σ 1 = p r := by rw [hL1_sum, hx, sum_singleton, hxr]
      have hp0_le : p j0 ≤ load p σ 0 := by
        rw [load_def]
        exact single_le_sum (fun j _ ↦ hp j) (mem_filter.mpr ⟨mem_univ j0, hσ0⟩)
      have hpr_le : p r ≤ p j0 := hanti (Fin.le_def.mpr (Nat.zero_le _))
      linarith
    have hIic_le_S : L0' + load p σ 1 ≤ S := by linarith
    have hM2_le3 : #M2 ≤ 3 := by
      by_contra h4
      have h4R : (4 : ℝ) ≤ (#M2 : ℝ) := by exact_mod_cast (show 4 ≤ #M2 by omega)
      nlinarith
    obtain ⟨τ, hτ⟩ := exists_makespan_eq_optMakespan 2 p
    -- Split over the four remaining `(card E0, card M2)` cases: `(1,2), (1,3), (2,2), (2,3)`.
    have hE0_cases : #E0 = 1 ∨ #E0 = 2 := by omega
    have hM2_cases : #M2 = 2 ∨ #M2 = 3 := by omega
    rcases hE0_cases with hE1 | hE2 <;> rcases hM2_cases with hM2 | hM3
    · -- Subcase `(#E0, #M2) = (1, 2)`: `r = 2`, `M2 = {1, 2}`, Pigeonhole on `{0, 1, 2}`.
      have hr2 : r.val = 2 := by omega
      have h1lt : 1 < n := by omega
      have h2lt : 2 < n := by omega
      let j1 : Fin n := ⟨1, h1lt⟩
      let j2 : Fin n := ⟨2, h2lt⟩
      have hj2r : j2 = r := Fin.ext hr2.symm
      have hE0_eq : E0 = {j0} := by
        obtain ⟨x, hx⟩ := card_eq_one.mp hE1
        have hxj0 : j0 = x := mem_singleton.mp (hx ▸ hj0_E0)
        rw [hx, hxj0]
      have hM2_eq : M2 = {j1, j2} := by
        ext j
        have hmem_Iic : j ∈ Iic r ↔ j = j0 ∨ j = j1 ∨ j = j2 := by
          simp only [mem_Iic, Fin.le_def, hr2, Fin.ext_iff]
          dsimp [j0, j1, j2]
          omega
        constructor
        · intro hj
          have hI : j ∈ Iic r := hunion ▸ mem_union_right E0 hj
          rcases hmem_Iic.mp hI with rfl | rfl | rfl
          · exfalso
            exact disjoint_left.mp hdisj hj0_E0 hj
          · simp
          · simp
        · intro hj
          simp only [mem_insert, mem_singleton] at hj
          have hI : j ∈ Iic r := hmem_Iic.mpr (Or.inr hj)
          have hu : j ∈ E0 ∪ M2 := hunion.symm ▸ hI
          rcases mem_union.mp hu with hE | hM
          · rw [hE0_eq, mem_singleton] at hE
            rcases hj with rfl | rfl <;> simp [Fin.ext_iff, j0, j1, j2] at hE
          · exact hM
      have hL1_eq : load p σ 1 = p j1 + p j2 := by
        rw [hL1_sum, hM2_eq, sum_pair (by simp [Fin.ext_iff, j1, j2])]
      have hp01 : p j1 ≤ p j0 := hanti (by simp [Fin.le_def, j0, j1])
      have hp12 : p j2 ≤ p j1 := hanti (by simp [Fin.le_def, j1, j2])
      have hpair : ∀ a b : Fin n, a ≠ b → τ a = τ b → p a + p b ≤ optMakespan 2 p := by
        intro a b hab hτab
        rw [← hτ]
        have hle := load_le_makespan p τ (τ a)
        have hsub : p a + p b ≤ load p τ (τ a) := by
          rw [load_def, ← sum_pair hab]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hp k)
          intro k hk
          simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and] at hk ⊢
          rcases hk with rfl | rfl
          · rfl
          · exact hτab.symm
        linarith
      have hpig : τ j0 = τ j1 ∨ τ j0 = τ j2 ∨ τ j1 = τ j2 := by
        generalize h0 : τ j0 = a
        generalize h1 : τ j1 = b
        generalize h2 : τ j2 = c
        fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
      rcases hpig with h | h | h
      · have := hpair j0 j1 (by simp [Fin.ext_iff, j0, j1]) h
        linarith
      · have := hpair j0 j2 (by simp [Fin.ext_iff, j0, j2]) h
        linarith
      · have := hpair j1 j2 (by simp [Fin.ext_iff, j1, j2]) h
        linarith
    · -- Subcase `(#E0, #M2) = (1, 3)`: `r = 3`, `E0 = {0}`, `M2 = {1, 2, 3}`.
      have hr3 : r.val = 3 := by omega
      have h1lt : 1 < n := by omega
      have h2lt : 2 < n := by omega
      have h3lt : 3 < n := by omega
      let j1 : Fin n := ⟨1, h1lt⟩
      let j2 : Fin n := ⟨2, h2lt⟩
      let j3 : Fin n := ⟨3, h3lt⟩
      have hj3r : j3 = r := Fin.ext hr3.symm
      have hE0_eq : E0 = {j0} := by
        obtain ⟨x, hx⟩ := card_eq_one.mp hE1
        have hxj0 : j0 = x := mem_singleton.mp (hx ▸ hj0_E0)
        rw [hx, hxj0]
      have hL0'_eq : L0' = p j0 := by rw [hL0'_sum, hE0_eq, sum_singleton]
      have hM2_eq : M2 = {j1, j2, j3} := by
        ext j
        have hmem_Iic : j ∈ Iic r ↔ j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3 := by
          simp only [mem_Iic, Fin.le_def, hr3, Fin.ext_iff]
          dsimp [j0, j1, j2, j3]
          omega
        constructor
        · intro hj
          have hI : j ∈ Iic r := hunion ▸ mem_union_right E0 hj
          rcases hmem_Iic.mp hI with rfl | rfl | rfl | rfl
          · exfalso
            exact disjoint_left.mp hdisj hj0_E0 hj
          · simp
          · simp
          · simp
        · intro hj
          simp only [mem_insert, mem_singleton] at hj
          have hI : j ∈ Iic r := hmem_Iic.mpr (Or.inr hj)
          have hu : j ∈ E0 ∪ M2 := hunion.symm ▸ hI
          rcases mem_union.mp hu with hE | hM
          · rw [hE0_eq, mem_singleton] at hE
            rcases hj with rfl | rfl | rfl <;> simp [Fin.ext_iff, j0, j1, j2, j3] at hE
          · exact hM
      have hL1_eq : load p σ 1 = p j1 + p j2 + p j3 := by
        rw [hL1_sum, hM2_eq, sum_insert (by simp [Fin.ext_iff, j1, j2, j3]),
          sum_pair (by simp [Fin.ext_iff, j2, j3])]
        ring
      have hp0_gt : (3 / 8 : ℝ) * S < p j0 := by
        have h3 : (3 : ℝ) * p r ≤ load p σ 1 := by simpa [hM3] using hM2_ge
        linarith
      have hL1_lt : load p σ 1 < (5 / 8 : ℝ) * S := by linarith
      by_cases hshare : τ j1 = τ j0 ∨ τ j2 = τ j0 ∨ τ j3 = τ j0
      · have hopt_gt : (7 / 12 : ℝ) * S < optMakespan 2 p := by
          rw [← hτ]
          have hpair : ∀ k : Fin n, k ≠ j0 → k ≤ r → τ k = τ j0 →
              (7 / 12 : ℝ) * S < makespan p τ := by
            intro k hkj0 hkr hτk
            have hsub : p j0 + p k ≤ load p τ (τ j0) := by
              rw [load_def, ← sum_pair hkj0.symm]
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hp i)
              intro i hi
              simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and] at hi ⊢
              rcases hi with rfl | rfl
              · rfl
              · exact hτk
            have hpk : p r ≤ p k := hanti hkr
            linarith [load_le_makespan p τ (τ j0)]
          rcases hshare with h | h | h
          · exact hpair j1 (by simp [Fin.ext_iff, j0, j1]) (by simp [Fin.le_def, j1, hr3]) h
          · exact hpair j2 (by simp [Fin.ext_iff, j0, j2]) (by simp [Fin.le_def, j2, hr3]) h
          · exact hpair j3 (by simp [Fin.ext_iff, j0, j3]) (by simp [Fin.le_def, j3, hr3]) h
        linarith
      · push Not at hshare
        obtain ⟨h1ne, h2ne, h3ne⟩ := hshare
        have hfin2 : ∀ x y z : Fin 2, y ≠ x → z ≠ x → z = y := by
          intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
        have h12 : τ j2 = τ j1 := hfin2 (τ j0) (τ j1) (τ j2) h1ne h2ne
        have h13 : τ j3 = τ j1 := hfin2 (τ j0) (τ j1) (τ j3) h1ne h3ne
        have hsub : load p σ 1 ≤ load p τ (τ j1) := by
          rw [hL1_sum, hM2_eq, load_def]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hp k)
          intro k hk
          simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and] at hk ⊢
          rcases hk with rfl | rfl | rfl
          · rfl
          · exact h12
          · exact h13
        have hle := load_le_makespan p τ (τ j1)
        rw [hτ] at hle
        linarith
    · -- Subcase `(#E0, #M2) = (2, 2)`: impossible since `L1 ≤ L0' < (5 / 12) * S`.
      exfalso
      have hE0_sub : #(E0.erase j0) = 1 := by rw [card_erase_of_mem hj0_E0, hE2]
      have hM2_sub : #(M2.erase r) = 1 := by rw [card_erase_of_mem hr_mem, hM2]
      obtain ⟨a, ha⟩ := card_eq_one.mp hE0_sub
      obtain ⟨b, hb⟩ := card_eq_one.mp hM2_sub
      have ha_mem : a ∈ E0 := mem_of_mem_erase (ha ▸ mem_singleton_self a)
      have hb_mem : b ∈ M2 := mem_of_mem_erase (hb ▸ mem_singleton_self b)
      have hL0'_eq : L0' = p j0 + p a := by
        rw [hL0'_sum, ← add_sum_erase E0 p hj0_E0, ha, sum_singleton]
      have hL1_eq : load p σ 1 = p r + p b := by
        rw [hL1_sum, ← add_sum_erase M2 p hr_mem, hb, sum_singleton]
      have hpb_le : p b ≤ p j0 := hanti (Fin.le_def.mpr (Nat.zero_le _))
      have hpr_le : p r ≤ p a := hanti (Fin.le_def.mpr (mem_filter.mp ha_mem).2.1.le)
      linarith
    · -- Subcase `(#E0, #M2) = (2, 3)`: `r = 4`, 5 jobs `≤ r`, Pigeonhole gives `3 * p r ≤ OPT`.
      have hcard5 : #(Iic r) = 5 := by rw [Fin.card_Iic]; omega
      have hFsum : #((Iic r).filter fun j ↦ τ j = 0) + #((Iic r).filter fun j ↦ τ j = 1) = 5 := by
        have h := card_eq_sum_card_fiberwise (f := τ) (s := Iic r)
          (t := (univ : Finset (Fin 2))) (fun _ _ ↦ mem_univ _)
        simp only [Fin.sum_univ_two] at h
        omega
      have h3pr : 3 * p r ≤ optMakespan 2 p := by
        rw [← hτ]
        have hfiber : ∀ i : Fin 2, 3 ≤ #((Iic r).filter fun j ↦ τ j = i) →
            3 * p r ≤ makespan p τ := by
          intro i h3i
          have hsum_ge := card_nsmul_le_sum ((Iic r).filter fun j ↦ τ j = i) p (p r)
            (fun j hj ↦ hanti (mem_Iic.mp (mem_filter.mp hj).1))
          rw [nsmul_eq_mul] at hsum_ge
          have hsub : ∑ j ∈ (Iic r).filter (fun j ↦ τ j = i), p j ≤ load p τ i := by
            rw [load_def]
            refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hp j)
            exact mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2⟩
          have h3R : (3 : ℝ) ≤ (#((Iic r).filter fun j ↦ τ j = i) : ℝ) := by exact_mod_cast h3i
          have hle := load_le_makespan p τ i
          nlinarith
        by_cases h0 : 3 ≤ #((Iic r).filter fun j ↦ τ j = 0)
        · exact hfiber 0 h0
        · exact hfiber 1 (by omega)
      linarith

/-- **Theorem 5 (`main.tex:259-261`, exact bound `7 / 6`)**: Under the paper's stated hypotheses
(`I_2`, `n ≥ 3`, `p_n ≥ 3`), Algorithm `I2DS` satisfies `C_{I2DS} / C_{OPT} ≤ 7 / 6` (written as
the two-decimal truncation `1.16` in `main.tex:261, 269`). -/
theorem theorem5 {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ}
    (hanti : StrictAnti p) (hlast : 3 ≤ p ⟨n - 1, by omega⟩) :
    makespan p (algI2DS.schedule p) / optMakespan 2 p ≤ 7 / 6 := by
  have hge : ∀ j : Fin n, 3 ≤ p j := fun j ↦
    le_trans hlast (hanti.antitone (Fin.le_def.mpr (by dsimp; omega)))
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ by linarith [hge j]
  have hopt_pos : 0 < optMakespan 2 p :=
    optMakespan_pos p hp_nn ⟨0, by omega⟩ (by linarith [hge ⟨0, by omega⟩])
  rw [div_le_iff₀ hopt_pos]
  exact makespan_algI2DS_le_seven_sixths p hp_nn hanti.antitone

private def thm5Tight : Fin 4 → ℝ := ![9, 7, 5, 3]

private theorem sum_thm5Tight : ∑ j : Fin 4, thm5Tight j = 24 := by
  simp [Fin.sum_univ_four, thm5Tight]
  norm_num

private theorem makespan_algI2DS_thm5Tight :
    makespan thm5Tight (algI2DS.schedule thm5Tight) = 14 := by
  set σ := algI2DS.schedule thm5Tight
  have h0 : σ 0 = 0 := by
    rw [algI2DS_schedule_eq_zero_iff, Fin.val_zero, prefixLoad_zero, sum_thm5Tight]
    norm_num [thm5Tight]
  have hp1 : prefixLoad thm5Tight σ 1 0 = 9 := by
    have h := prefixLoad_succ thm5Tight σ 0 0
    rw [Fin.val_zero, prefixLoad_zero, ite_eq_left h0] at h
    simpa [thm5Tight] using h
  have h1 : σ 1 = 1 := by
    rw [algI2DS_schedule_eq_one_iff, Fin.val_one, hp1, sum_thm5Tight]
    norm_num [thm5Tight]
  have hp2 : prefixLoad thm5Tight σ 2 0 = 9 := by
    have h := prefixLoad_succ thm5Tight σ 1 0
    rw [Fin.val_one, hp1, ite_eq_right (by rw [h1]; decide)] at h
    simpa using h
  have h2 : σ 2 = 0 := by
    rw [algI2DS_schedule_eq_zero_iff, Fin.val_two, hp2, sum_thm5Tight]
    norm_num [thm5Tight]
  have hp3 : prefixLoad thm5Tight σ 3 0 = 14 := by
    have h := prefixLoad_succ thm5Tight σ 2 0
    rw [Fin.val_two, hp2, ite_eq_left h2] at h
    rw [h]; norm_num [thm5Tight]
  have h3 : σ 3 = 1 := by
    rw [algI2DS_schedule_eq_one_iff, show (3 : Fin 4).val = 3 from rfl, hp3, sum_thm5Tight]
    norm_num [thm5Tight]
  have hL0 : load thm5Tight σ 0 = 14 := by
    rw [← prefixLoad_of_le thm5Tight σ le_rfl 0]
    have h := prefixLoad_succ thm5Tight σ 3 0
    rw [show (3 : Fin 4).val = 3 from rfl, hp3, ite_eq_right (by rw [h3]; decide)] at h
    simpa using h
  have hL1 : load thm5Tight σ 1 = 10 := by
    have hadd := load_two_add thm5Tight σ
    rw [sum_thm5Tight, hL0] at hadd
    linarith
  rw [makespan_two_eq, hL0, hL1]
  norm_num

private theorem optMakespan_thm5Tight : optMakespan 2 thm5Tight = 12 := by
  refine le_antisymm ?_ ?_
  · let τ : Fin 4 → Fin 2 := ![0, 1, 1, 0]
    refine le_trans (optMakespan_le thm5Tight τ) ?_
    rw [makespan_two_eq, load_def, load_def, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [thm5Tight, τ]
  · have h := sum_le_card_nsmul_optMakespan (m := 2) thm5Tight
    rw [sum_thm5Tight, nsmul_eq_mul] at h
    norm_num at h
    linarith

/-- **Tightness of Theorem 5 (`7 / 6`) and truncation note (`1.16 < 7 / 6`)**: On the `I_2`
instance `![9, 7, 5, 3]` (satisfying `n = 4 ≥ 3` and `p_j ≥ 3`), Algorithm `I2DS` attains
`C_{I2DS} = 14` while `optMakespan 2 = 12`, giving exact ratio `7 / 6 > 1.16`. -/
theorem theorem5_tight :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      3 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧
      makespan p (algI2DS.schedule p) = 14 ∧
      optMakespan 2 p = 12 ∧
      makespan p (algI2DS.schedule p) / optMakespan 2 p = 7 / 6 := by
  refine ⟨4, thm5Tight, by decide, ?_, ?_, makespan_algI2DS_thm5Tight, optMakespan_thm5Tight, ?_⟩
  · intro j; fin_cases j <;> norm_num [thm5Tight]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thm5Tight] <;> norm_num
  · rw [makespan_algI2DS_thm5Tight, optMakespan_thm5Tight]
    norm_num

/-- Companion note for Theorem 5 against Table 1 `fractionalLowerBound 2`: even with `Sum = 12`,
`n = 3`, `p_j ≥ 3`, and `I_2`, the instance `![9 / 2, 4, 7 / 2]` has `C_{I2DS} = 15 / 2` and
`fractionalLowerBound 2 = 6`, giving ratio `5 / 4 > 7 / 6`. -/
theorem theorem5_fractional_counterexample :
    ∃ (n : ℕ) (p : Fin n → ℝ),
      3 ≤ n ∧ StrictAnti p ∧ (∀ j, 3 ≤ p j) ∧ ∑ j, p j = 12 ∧
      makespan p (algI2DS.schedule p) = 15 / 2 ∧
      fractionalLowerBound 2 p = 6 ∧
      (7 / 6 : ℝ) < makespan p (algI2DS.schedule p) / fractionalLowerBound 2 p := by
  let p : Fin 3 → ℝ := ![9 / 2, 4, 7 / 2]
  have hsum : ∑ j : Fin 3, p j = 12 := by
    simp [Fin.sum_univ_three, p]
    norm_num
  have hms : makespan p (algI2DS.schedule p) = 15 / 2 := by
    set σ := algI2DS.schedule p
    have h0 : σ 0 = 0 := by
      rw [algI2DS_schedule_eq_zero_iff, Fin.val_zero, prefixLoad_zero, hsum]
      norm_num [p]
    have hp1 : prefixLoad p σ 1 0 = 9 / 2 := by
      have h := prefixLoad_succ p σ 0 0
      rw [Fin.val_zero, prefixLoad_zero, ite_eq_left h0] at h
      simpa [p] using h
    have h1 : σ 1 = 1 := by
      rw [algI2DS_schedule_eq_one_iff, Fin.val_one, hp1, hsum]
      norm_num [p]
    have hp2 : prefixLoad p σ 2 0 = 9 / 2 := by
      have h := prefixLoad_succ p σ 1 0
      rw [Fin.val_one, hp1, ite_eq_right (by rw [h1]; decide)] at h
      simpa using h
    have h2 : σ 2 = 1 := by
      rw [algI2DS_schedule_eq_one_iff, Fin.val_two, hp2, hsum]
      norm_num [p]
    have hL0 : load p σ 0 = 9 / 2 := by
      rw [← prefixLoad_of_le p σ le_rfl 0]
      have h := prefixLoad_succ p σ 2 0
      rw [Fin.val_two, hp2, ite_eq_right (by rw [h2]; decide)] at h
      simpa using h
    have hL1 : load p σ 1 = 15 / 2 := by
      have hadd := load_two_add p σ
      rw [hsum, hL0] at hadd
      linarith
    rw [makespan_two_eq, hL0, hL1]
    norm_num
  have hflb : fractionalLowerBound 2 p = 6 := by
    refine le_antisymm ?_ ?_
    · rw [fractionalLowerBound_le_iff p (by decide)]
      refine ⟨by rw [hsum]; norm_num, fun j ↦ ?_⟩
      fin_cases j <;> norm_num [p]
    · have := div_sum_le_fractionalLowerBound (m := 2) p (by decide)
      rw [hsum] at this
      norm_num at this
      exact this
  refine ⟨3, p, by decide, ?_, ?_, hsum, hms, hflb, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p] <;> norm_num
  · intro j; fin_cases j <;> norm_num [p]
  · rw [hms, hflb]; norm_num

/-- Non-vacuity witness for two-machine standing hypotheses: `![9, 7, 5, 3]` is a non-degenerate
strictly decreasing (`I_2`, hence `Decr`) instance with `n = 4 ≥ 3`, `p_j ≥ 3`, and positive
optimal makespan `12`, while `alg2DS`, `algI2DS`, and `listScheduleAlg 2 ℝ` are concrete
`SemiOnlineAlg 2 ℝ` instances. -/
theorem twoMachines_nonvacuity :
    ∃ (n : ℕ) (p : Fin n → ℝ) (alg : SemiOnlineAlg 2 ℝ),
      3 ≤ n ∧ (∀ j, 3 ≤ p j) ∧ StrictAnti p ∧ Antitone p ∧
      0 < optMakespan 2 p ∧ 0 < makespan p (alg.schedule p) := by
  obtain ⟨n, p, hn, hge, hanti, hms, hopt, _⟩ := theorem5_tight
  exact ⟨n, p, algI2DS, hn, hge, hanti, hanti.antitone, by linarith, by linarith⟩

end Papers.arxiv_2106_04629
