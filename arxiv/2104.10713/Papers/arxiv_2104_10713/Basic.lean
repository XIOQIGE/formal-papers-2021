module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Schwob, Peter Shiue, Rama
   Venkat, "Novel Theorems and Algorithms Relating to the Collatz Conjecture", arXiv:2104.10713,
   https://arxiv.org/abs/2104.10713. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.Accelerated
public import PaperLib.NumberTheory.Collatz.Basic
public import PaperLib.NumberTheory.Collatz.StoppingTime
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Shared Classical Collatz Bridges and Peak-Value Definitions

This module provides paper-local helper lemmas for the canonical classical Collatz map
`Nat.collatzClassicStep` (from `PaperLib.NumberTheory.Collatz.StoppingTime`), its bridges to
`Nat.CollatzTerminates` and `Nat.CollatzConjecture`, and the orbit peak-value function
`collatzPeak` ($T^*(n) := \sup_{k \ge 0} T^k(n)$) used across the formalization of Schwob, Shiue,
and Venkat, *Novel Theorems and Algorithms Relating to the Collatz Conjecture*
(`arXiv:2104.10713`).

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no custom axioms.

## Main declarations

- `collatzClassicStep_mod_two_eq_zero`, `collatzClassicStep_mod_two_eq_one`,
  `collatzClassicStep_four`, `collatzClassicStep_pos`, `collatzClassicStep_iter_zero`,
  `collatzClassicStep_iter_pos`, `collatzClassicStep_iter_mul_two_pow`,
  `collatzClassicStep_iter_four_pow_mul`, `collatzClassicStep_iter_three_one`,
  `collatzClassicStep_iter_three_mul_one`, `collatzClassicStep_iter_one_le_four`: elementary
  evaluation, positivity, dyadic halving, and $3$-cycle lemmas for `Nat.collatzClassicStep`.
- `odd_ordCompl_two`, `collatzClassicStep_iter_factorization_two`,
  `factorization_two_eq_of_eq_two_pow_mul_odd`,
  `collatzClassicStep_iter_eq_of_eq_two_pow_mul_odd`: $2$-adic odd-part factorization bridges.
- `collatzTerminates_iff_classic_all`, `collatzTerminates_iff_classic_pos_steps`,
  `collatzTerminates_of_classic_iter`, `collatzTerminates_bddAbove_classic`,
  `collatzConjecture_bddAbove_classic`: orbit-termination and boundedness bridges.
- `collatzPeak`, `collatzPeak_def`, `collatzClassicStep_iter_le_collatzPeak`,
  `self_le_collatzPeak`, `collatzPeak_mem_range`, `collatzPeak_pos`,
  `collatzPeak_eq_max_of_iter_eq_one`, `collatzPeak_one`, `collatzPeak_two`, `collatzPeak_four`:
  the classical Collatz orbit peak value $T^*(n)$ and its basic evaluation API.

## Source correspondence

- `paper.tex` (`arXiv:2104.10713`):
  - Section 2 (lines 137–145): classical Collatz map $T$ (`Nat.collatzClassicStep`) and iterates.
  - Subsection 2.2 (lines 403–406): peak value $T^*(n)$ (`collatzPeak`).

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2104_10713

/-! ### 1. Elementary Lemmas for `Nat.collatzClassicStep` -/

/-- Evaluation of `Nat.collatzClassicStep` when `n % 2 = 0`. -/
theorem collatzClassicStep_mod_two_eq_zero {n : ℕ} (hn : n % 2 = 0) :
    Nat.collatzClassicStep n = n / 2 :=
  Nat.collatzClassicStep_of_even (Nat.even_iff.mpr hn)

/-- Evaluation of `Nat.collatzClassicStep` when `n % 2 = 1`. -/
theorem collatzClassicStep_mod_two_eq_one {n : ℕ} (hn : n % 2 = 1) :
    Nat.collatzClassicStep n = 3 * n + 1 :=
  Nat.collatzClassicStep_of_odd (Nat.odd_iff.mpr hn)

/-- Evaluation of `Nat.collatzClassicStep` at `4`: `Nat.collatzClassicStep 4 = 2`. -/
theorem collatzClassicStep_four : Nat.collatzClassicStep 4 = 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, Nat.collatzClassicStep_two_mul]

/-- Positivity invariance of `Nat.collatzClassicStep`. -/
theorem collatzClassicStep_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.collatzClassicStep n := by
  by_cases h : n % 2 = 0
  · rw [collatzClassicStep_mod_two_eq_zero h]; omega
  · rw [collatzClassicStep_mod_two_eq_one (by omega)]; omega

/-- `0` is fixed by every iterate of `Nat.collatzClassicStep`. -/
theorem collatzClassicStep_iter_zero (k : ℕ) : Nat.collatzClassicStep^[k] 0 = 0 :=
  Function.iterate_fixed Nat.collatzClassicStep_zero k

/-- Positivity invariance for iterates of `Nat.collatzClassicStep`. -/
theorem collatzClassicStep_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < Nat.collatzClassicStep^[k] n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (collatzClassicStep_pos hn)

/-- Right-factored dyadic halving reduction: `Nat.collatzClassicStep^[k] (m * 2 ^ k) = m`. -/
theorem collatzClassicStep_iter_mul_two_pow (m k : ℕ) :
    Nat.collatzClassicStep^[k] (m * 2 ^ k) = m := by
  rw [mul_comm, Nat.iterate_collatzClassicStep_two_pow_mul]

/-- Base-`4` halving reduction: `Nat.collatzClassicStep^[2 * k] (4 ^ k * m) = m`. -/
theorem collatzClassicStep_iter_four_pow_mul (k m : ℕ) :
    Nat.collatzClassicStep^[2 * k] (4 ^ k * m) = m := by
  have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, Nat.iterate_collatzClassicStep_two_pow_mul]

/-- Fundamental $3$-cycle on `1`: `Nat.collatzClassicStep^[3] 1 = 1`. -/
theorem collatzClassicStep_iter_three_one : Nat.collatzClassicStep^[3] 1 = 1 := by
  simp [Function.iterate_succ_apply, collatzClassicStep_four]

/-- Every multiple of `3` iterations fixes `1`. -/
theorem collatzClassicStep_iter_three_mul_one (k : ℕ) :
    Nat.collatzClassicStep^[3 * k] 1 = 1 := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed collatzClassicStep_iter_three_one k

/-- Periodicity of the classical Collatz orbit of `1` modulo `3`. -/
theorem collatzClassicStep_iter_one_mod_three (k : ℕ) :
    Nat.collatzClassicStep^[k] 1 = Nat.collatzClassicStep^[k % 3] 1 := by
  conv_lhs =>
    rw [← Nat.mod_add_div k 3, Function.iterate_add_apply, collatzClassicStep_iter_three_mul_one]

/-- Every classical Collatz iterate of `1` is at most `4`. -/
theorem collatzClassicStep_iter_one_le_four (k : ℕ) : Nat.collatzClassicStep^[k] 1 ≤ 4 := by
  rw [collatzClassicStep_iter_one_mod_three]
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h | h | h
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp [Function.iterate_succ_apply, collatzClassicStep_four]

/-! ### 2. $2$-Adic Odd-Part Factorization Bridges -/

/-- For any nonzero natural number `m`, its odd part `m / 2 ^ m.factorization 2` is odd. -/
theorem odd_ordCompl_two {m : ℕ} (hm : m ≠ 0) : Odd (m / 2 ^ m.factorization 2) :=
  Nat.not_even_iff_odd.mp fun h ↦ Nat.not_dvd_ordCompl Nat.prime_two hm h.two_dvd

/-- Dividing out the full $2$-power from `m` equals `m.factorization 2` classical Collatz steps. -/
theorem collatzClassicStep_iter_factorization_two (m : ℕ) :
    Nat.collatzClassicStep^[m.factorization 2] m = m / 2 ^ m.factorization 2 := by
  have hm := Nat.ordProj_mul_ordCompl_eq_self m 2
  conv_lhs => rhs; rw [← hm]
  exact Nat.iterate_collatzClassicStep_two_pow_mul (m.factorization 2) (m / 2 ^ m.factorization 2)

/-- If `m = 2 ^ e * v` with `v` odd, then `m.factorization 2 = e`. -/
theorem factorization_two_eq_of_eq_two_pow_mul_odd {m e v : ℕ} (hv : Odd v)
    (hm : m = 2 ^ e * v) : m.factorization 2 = e := by
  have hv0 : v ≠ 0 := hv.pos.ne'
  have h2e0 : 2 ^ e ≠ 0 := pow_ne_zero e (by decide)
  have hndvd : ¬ 2 ∣ v := fun h ↦ (Nat.not_even_iff_odd.mpr hv) (even_iff_two_dvd.mpr h)
  rw [hm, Nat.factorization_mul h2e0 hv0, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-- If `m = 2 ^ e * v` with `v` odd, then `Nat.collatzClassicStep^[m.factorization 2] m = v`. -/
theorem collatzClassicStep_iter_eq_of_eq_two_pow_mul_odd {m e v : ℕ} (hv : Odd v)
    (hm : m = 2 ^ e * v) : Nat.collatzClassicStep^[m.factorization 2] m = v := by
  rw [factorization_two_eq_of_eq_two_pow_mul_odd hv hm, hm,
    Nat.iterate_collatzClassicStep_two_pow_mul]

/-! ### 3. Orbit Termination and Boundedness Bridges -/

/-- Exact equivalence between `Nat.CollatzTerminates n` and reaching `1` under
`Nat.collatzClassicStep`, valid for every `n : ℕ`. -/
theorem collatzTerminates_iff_classic_all {n : ℕ} :
    Nat.CollatzTerminates n ↔ ∃ k : ℕ, Nat.collatzClassicStep^[k] n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro h0
      exact absurd h0 Nat.not_collatzTerminates_zero
    · rintro ⟨k, hk⟩
      rw [collatzClassicStep_iter_zero] at hk
      omega
  · exact Nat.collatzTerminates_iff_classic hn

/-- Positive-step characterization of `Nat.CollatzTerminates` under `Nat.collatzClassicStep`. -/
theorem collatzTerminates_iff_classic_pos_steps {n : ℕ} :
    Nat.CollatzTerminates n ↔ ∃ k : ℕ, 0 < k ∧ Nat.collatzClassicStep^[k] n = 1 := by
  rw [collatzTerminates_iff_classic_all]
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hn : n = 1 := hk
      exact ⟨3, by decide, by rw [hn, collatzClassicStep_iter_three_one]⟩
    · exact ⟨k, hkpos, hk⟩
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

/-- Backward iterate closure for `Nat.CollatzTerminates` along `Nat.collatzClassicStep`. -/
theorem collatzTerminates_of_classic_iter {n m : ℕ}
    (h : Nat.CollatzTerminates (Nat.collatzClassicStep^[m] n)) : Nat.CollatzTerminates n := by
  obtain ⟨k, hk⟩ := collatzTerminates_iff_classic_all.mp h
  exact collatzTerminates_iff_classic_all.mpr ⟨k + m, by rwa [Function.iterate_add_apply]⟩

/-- Every terminating orbit under `Nat.collatzClassicStep` is bounded above. -/
theorem collatzTerminates_bddAbove_classic {n : ℕ} (h : Nat.CollatzTerminates n) :
    BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n) := by
  obtain ⟨K, hK⟩ := collatzTerminates_iff_classic_all.mp h
  refine ⟨max 4 ((Finset.range (K + 1)).sup fun k ↦ Nat.collatzClassicStep^[k] n), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ K
  · have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.le_sup (f := fun j ↦ Nat.collatzClassicStep^[j] n) hk_mem)
      (le_max_right _ _)
  · have hKk : K ≤ k := by omega
    have h1 : Nat.collatzClassicStep^[k] n = Nat.collatzClassicStep^[k - K] 1 := by
      rw [← hK, ← Function.iterate_add_apply, Nat.sub_add_cancel hKk]
    dsimp only
    rw [h1]
    exact le_trans (collatzClassicStep_iter_one_le_four (k - K)) (le_max_left _ _)

/-- Under `Nat.CollatzConjecture`, every positive integer has a bounded classical Collatz orbit. -/
theorem collatzConjecture_bddAbove_classic (hC : Nat.CollatzConjecture) {n : ℕ} (hn : 0 < n) :
    BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n) :=
  collatzTerminates_bddAbove_classic (Nat.CollatzConjecture.terminates hC hn)

/-! ### 4. Classical Collatz Peak Value $T^*(n)$ -/

/-- The **peak value** $T^*(n) := \sup_{k \ge 0} T^k(n)$ of the classical Collatz orbit of `n`
(taking the standard totalized value `0` in `ℕ` when the orbit is unbounded above). -/
noncomputable def collatzPeak (n : ℕ) : ℕ :=
  sSup (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n)

/-- Definitional unfolding of `collatzPeak`. -/
theorem collatzPeak_def (n : ℕ) :
    collatzPeak n = sSup (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n) := by
  rfl

/-- Every iterate of a bounded classical Collatz orbit is at most `collatzPeak n`. -/
theorem collatzClassicStep_iter_le_collatzPeak {n : ℕ}
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n)) (k : ℕ) :
    Nat.collatzClassicStep^[k] n ≤ collatzPeak n :=
  le_csSup hbdd ⟨k, rfl⟩

/-- A number with a bounded classical Collatz orbit is at most its peak value. -/
theorem self_le_collatzPeak {n : ℕ}
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n)) :
    n ≤ collatzPeak n :=
  collatzClassicStep_iter_le_collatzPeak hbdd 0

/-- The peak value of a bounded classical Collatz orbit is attained at some iterate. -/
theorem collatzPeak_mem_range {n : ℕ}
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n)) :
    collatzPeak n ∈ Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n :=
  Nat.sSup_mem (Set.range_nonempty _) hbdd

/-- The peak value of a positive integer with a bounded classical Collatz orbit is positive. -/
theorem collatzPeak_pos {n : ℕ} (hn : 0 < n)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n)) :
    0 < collatzPeak n :=
  lt_of_lt_of_le hn (self_le_collatzPeak hbdd)

/-- When `Nat.collatzClassicStep^[K] n = 1`, `collatzPeak n` equals
`max 4 (sup_{k ≤ K} Nat.collatzClassicStep^[k] n)`. -/
theorem collatzPeak_eq_max_of_iter_eq_one {n K : ℕ} (hK : Nat.collatzClassicStep^[K] n = 1) :
    collatzPeak n = max 4 ((Finset.range (K + 1)).sup fun k ↦ Nat.collatzClassicStep^[k] n) := by
  have h1 : Nat.CollatzTerminates n := collatzTerminates_iff_classic_all.mpr ⟨K, hK⟩
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n) :=
    collatzTerminates_bddAbove_classic h1
  apply le_antisymm
  · rw [collatzPeak_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k ≤ K
    · have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup (f := fun j ↦ Nat.collatzClassicStep^[j] n) hk_mem)
        (le_max_right _ _)
    · have hKk : K ≤ k := by omega
      have hsub : Nat.collatzClassicStep^[k] n = Nat.collatzClassicStep^[k - K] 1 := by
        rw [← hK, ← Function.iterate_add_apply, Nat.sub_add_cancel hKk]
      rw [hsub]
      exact le_trans (collatzClassicStep_iter_one_le_four (k - K)) (le_max_left _ _)
  · refine max_le ?_
      (Finset.sup_le fun k _ ↦ collatzClassicStep_iter_le_collatzPeak hbdd k)
    have h4 : Nat.collatzClassicStep^[K + 1] n = 4 := by
      rw [Function.iterate_succ_apply', hK, Nat.collatzClassicStep_one]
    rw [← h4]
    exact collatzClassicStep_iter_le_collatzPeak hbdd (K + 1)

/-- Exact peak value at `1`: `collatzPeak 1 = 4`. -/
theorem collatzPeak_one : collatzPeak 1 = 4 := by
  rw [collatzPeak_eq_max_of_iter_eq_one (K := 0) rfl]
  decide

/-- Exact peak value at `2`: `collatzPeak 2 = 4`. -/
theorem collatzPeak_two : collatzPeak 2 = 4 := by
  have h2 : Nat.collatzClassicStep^[1] 2 = 1 := by decide
  rw [collatzPeak_eq_max_of_iter_eq_one h2]
  decide

/-- Exact peak value at `4`: `collatzPeak 4 = 4`. -/
theorem collatzPeak_four : collatzPeak 4 = 4 := by
  have h4 : Nat.collatzClassicStep^[2] 4 = 1 := by decide
  rw [collatzPeak_eq_max_of_iter_eq_one h4]
  decide

end Papers.arxiv_2104_10713
