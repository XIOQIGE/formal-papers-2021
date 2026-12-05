module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy McMahan, "A $D$-competitive
   algorithm for the Multilevel Aggregation Problem with Deadlines", arXiv:2108.04422,
   https://arxiv.org/abs/2108.04422. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_04422.PathsDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 & Appendix A: Competitive Ratio Analysis of `Double` on Paths

This module formalizes the competitive-ratio theorems and counterexample/repair for Section 3.2
(`main.tex:170-209`) and Appendix A (`main.tex:514-541`) of Jeremy McMahan, *"A $D$-competitive
algorithm for the Multilevel Aggregation Problem with Deadlines"* (`arXiv:2108.04422`).

## Main results

- `double_small_services_sum_lt_of_larger`, `double_small_services_sum_lt`: sharp repaired forms
  of Lemma 3.3 (`lemma: doubling`, `main.tex:195-198`).
- `double_isCompetitive_improved` (Appendix A, `main.tex:199, 535-541`): `Double` is
  `(4 - 2 ^ (1 - D / 2))`-competitive on any rooted path of depth `D`.
- `double_isCompetitive` (Theorem 3.2, `main.tex:170-172`): `Double` is
  `(4 - 2 ^ (-D))`-competitive on any rooted path of depth `D`.
- `double_competitive_ratio_lt_four` (Corollary 3.3.1, `main.tex:201-204`): on any finite path of
  depth `D`, `4 - 2 ^ (-D) < 4`, so any integer upper bound `≤ 4 - 2 ^ (-D)` is at most `3`.
- `lemma_doubling_counterexample`: counterexample to the literal unmodified statement of Lemma 3.3
  (`main.tex:195-198`) on a 4-node path (`README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2108_04422

/-! ### Real-Algebra Doubling Bounds -/

/-- Unconditional geometric sum bound for `k ≥ 1` doubling intervals bounded above by `M`. -/
private lemma doubling_sum_unconditional {k : ℕ} (hk : 0 < k)
    (p s : Fin k → ℝ) (M : ℝ)
    (hstep : ∀ i : ℕ, (hi : i + 1 < k) → 2 * p ⟨i, Nat.lt_of_succ_lt hi⟩ < p ⟨i + 1, hi⟩)
    (hs : ∀ i : Fin k, s i ≤ 2 * p i)
    (hlast_s : s ⟨k - 1, Nat.sub_lt hk one_pos⟩ < M)
    (hlast_p : p ⟨k - 1, Nat.sub_lt hk one_pos⟩ < M) :
    ∑ i : Fin k, s i < (3 - (2 : ℝ) ^ (2 - (k : ℤ))) * M := by
  have hpi : ∀ i : Fin k,
      p i ≤ (2 : ℝ) ^ ((i.1 : ℤ) - ((k - 1 : ℕ) : ℤ)) * p ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
    intro ⟨i, hi⟩
    induction hdiff : (k - 1) - i generalizing i with
    | zero =>
      have heq : i = k - 1 := by omega
      subst heq
      simp
    | succ d ih =>
      have hi1 : i + 1 < k := by omega
      have h1 := hstep i hi1
      have h2 := ih (i + 1) hi1 (by omega)
      have hpow : (2 : ℝ) ^ (((i + 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ)) =
          2 * (2 : ℝ) ^ ((i : ℤ) - ((k - 1 : ℕ) : ℤ)) := by
        have heq : ((i + 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) =
            ((i : ℤ) - ((k - 1 : ℕ) : ℤ)) + 1 := by omega
        rw [heq, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      rw [hpow] at h2
      linarith
  have hsplit : ∑ i : Fin k, s i =
      (∑ j : Fin (k - 1), s ⟨j.1, Nat.lt_trans j.2 (Nat.sub_lt hk one_pos)⟩) +
        s ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
    rcases k with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      exact Fin.sum_univ_castSucc s
  rw [hsplit]
  have hgeom : ∀ m : ℕ,
      ∑ j : Fin m, (2 : ℝ) ^ ((j.1 : ℤ) + 1 - (m : ℤ)) = 2 - (2 : ℝ) ^ (1 - (m : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hterm : ∀ j : Fin m,
          (2 : ℝ) ^ ((j.1 : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) =
            (1 / 2 : ℝ) * (2 : ℝ) ^ ((j.1 : ℤ) + 1 - (m : ℤ)) := by
        intro j
        have hexp : (j.1 : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) =
            ((j.1 : ℤ) + 1 - (m : ℤ)) - 1 := by omega
        rw [hexp, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      simp_rw [Fin.val_castSucc, hterm]
      rw [← Finset.mul_sum, ih]
      have hlast_exp : ((m : ℕ) : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) = 0 := by omega
      have hnext_exp : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = (1 - (m : ℤ)) - 1 := by omega
      rw [Fin.val_last, hlast_exp, zpow_zero, hnext_exp, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
  have h1 : ∀ j : Fin (k - 1),
      s ⟨j.1, Nat.lt_trans j.2 (Nat.sub_lt hk one_pos)⟩ ≤
        (2 : ℝ) ^ ((j.1 : ℤ) + 1 - ((k - 1 : ℕ) : ℤ)) * M := by
    intro j
    have hjs := hs ⟨j.1, Nat.lt_trans j.2 (Nat.sub_lt hk one_pos)⟩
    have hjp := hpi ⟨j.1, Nat.lt_trans j.2 (Nat.sub_lt hk one_pos)⟩
    have hexp : (j.1 : ℤ) + 1 - ((k - 1 : ℕ) : ℤ) =
        ((j.1 : ℤ) - ((k - 1 : ℕ) : ℤ)) + 1 := by omega
    have hpow_pos : 0 < (2 : ℝ) ^ ((j.1 : ℤ) + 1 - ((k - 1 : ℕ) : ℤ)) := by positivity
    have hmul : 2 * ((2 : ℝ) ^ ((j.1 : ℤ) - ((k - 1 : ℕ) : ℤ)) *
          p ⟨k - 1, Nat.sub_lt hk one_pos⟩) =
        (2 : ℝ) ^ ((j.1 : ℤ) + 1 - ((k - 1 : ℕ) : ℤ)) * p ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
      rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have hleM : (2 : ℝ) ^ ((j.1 : ℤ) + 1 - ((k - 1 : ℕ) : ℤ)) *
          p ⟨k - 1, Nat.sub_lt hk one_pos⟩ ≤
        (2 : ℝ) ^ ((j.1 : ℤ) + 1 - ((k - 1 : ℕ) : ℤ)) * M :=
      mul_le_mul_of_nonneg_left hlast_p.le hpow_pos.le
    linarith
  have hsum_prev :
      ∑ j : Fin (k - 1), s ⟨j.1, Nat.lt_trans j.2 (Nat.sub_lt hk one_pos)⟩ ≤
        (2 - (2 : ℝ) ^ (2 - (k : ℤ))) * M := by
    calc
      ∑ j : Fin (k - 1), s ⟨j.1, Nat.lt_trans j.2 (Nat.sub_lt hk one_pos)⟩
        ≤ ∑ j : Fin (k - 1), (2 : ℝ) ^ ((j.1 : ℤ) + 1 - ((k - 1 : ℕ) : ℤ)) * M :=
          Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (∑ j : Fin (k - 1), (2 : ℝ) ^ ((j.1 : ℤ) + 1 - ((k - 1 : ℕ) : ℤ))) * M := by
          rw [Finset.sum_mul]
      _ = (2 - (2 : ℝ) ^ (1 - ((k - 1 : ℕ) : ℤ))) * M := by rw [hgeom (k - 1)]
      _ = (2 - (2 : ℝ) ^ (2 - (k : ℤ))) * M := by
          have hexp : (1 : ℤ) - ((k - 1 : ℕ) : ℤ) = 2 - (k : ℤ) := by omega
          rw [hexp]
  linarith

/-- Geometric sum bound when a top interval `p_k` satisfies `2 p_{k-1} < p_k`. -/
private lemma doubling_sum_with_top {k : ℕ}
    (p : Fin (k + 1) → ℝ) (s : Fin k → ℝ)
    (hstep : ∀ i : Fin k, 2 * p i.castSucc < p i.succ)
    (hs : ∀ i : Fin k, s i ≤ 2 * p i.castSucc) :
    ∑ i : Fin k, s i ≤ (2 - (2 : ℝ) ^ (1 - (k : ℤ))) * p ⟨k, Nat.lt_succ_self k⟩ ∧
      (0 < k →
        ∑ i : Fin k, s i < (2 - (2 : ℝ) ^ (1 - (k : ℤ))) * p ⟨k, Nat.lt_succ_self k⟩) := by
  induction k with
  | zero =>
    constructor
    · simp
    · intro h; omega
  | succ k ih =>
    let p' : Fin (k + 1) → ℝ := fun i ↦ p i.castSucc
    let s' : Fin k → ℝ := fun i ↦ s i.castSucc
    have hih := ih p' s' (fun i ↦ hstep i.castSucc) (fun i ↦ hs i.castSucc)
    have hsum : ∑ i : Fin (k + 1), s i = (∑ i : Fin k, s' i) + s (Fin.last k) :=
      Fin.sum_univ_castSucc s
    have hlast_s := hs (Fin.last k)
    have hlast_p := hstep (Fin.last k)
    have hcoeff_pos : 0 < 4 - (2 : ℝ) ^ (1 - (k : ℤ)) := by
      have hle2 : (2 : ℝ) ^ (1 - (k : ℤ)) ≤ 2 := by
        have h1 : (2 : ℝ) ^ (1 - (k : ℤ)) ≤ (2 : ℝ) ^ (1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        simpa using h1
      linarith
    have hexp : (2 : ℝ) ^ (1 - (k : ℤ)) / 2 = (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ)) := by
      have h1 : (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = (1 - (k : ℤ)) - 1 := by omega
      rw [h1, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have hstrict : ∑ i : Fin (k + 1), s i <
        (2 - (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ))) * p ⟨k + 1, Nat.lt_succ_self _⟩ := by
      rw [hsum]
      have h1 : (∑ i : Fin k, s' i) + s (Fin.last k) ≤
          (4 - (2 : ℝ) ^ (1 - (k : ℤ))) * p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := by
        have hih1 : ∑ i : Fin k, s' i ≤
            (2 - (2 : ℝ) ^ (1 - (k : ℤ))) * p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := hih.1
        have hs' : s (Fin.last k) ≤ 2 * p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := hlast_s
        linarith
      have h2 : (4 - (2 : ℝ) ^ (1 - (k : ℤ))) * p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ <
          ((4 - (2 : ℝ) ^ (1 - (k : ℤ))) / 2) * p ⟨k + 1, Nat.lt_succ_self _⟩ := by
        have hhalf : p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ <
            p ⟨k + 1, Nat.lt_succ_self _⟩ / 2 := by
          have : 2 * p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ <
              p ⟨k + 1, Nat.lt_succ_self _⟩ := hlast_p
          linarith
        have hmul := mul_lt_mul_of_pos_left hhalf hcoeff_pos
        linarith
      have h3 : (4 - (2 : ℝ) ^ (1 - (k : ℤ))) / 2 = 2 - (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ)) := by
        linarith
      rw [← h3]
      exact h1.trans_lt h2
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- Refined Appendix A gap recurrence bound (`main.tex:537-541`):
`∑ s_i ≤ (2 - 2 ^ (1 - (m k - m 0) / 2)) * p k`. -/
private lemma doubling_gap_recurrence {k : ℕ}
    (p : Fin (k + 1) → ℝ) (s : Fin k → ℝ) (m : Fin (k + 1) → ℕ)
    (hp_pos : ∀ i, 0 < p i)
    (hstep : ∀ i : Fin k, 2 * p i.castSucc < p i.succ)
    (hm : ∀ i : Fin k, m i.castSucc < m i.succ)
    (hs : ∀ i : Fin k,
      s i ≤ if m i.castSucc + 1 = m i.succ then p i.castSucc else 2 * p i.castSucc) :
    ∑ i : Fin k, s i ≤
      (2 - (2 : ℝ) ^ ((1 : ℝ) -
        ((m ⟨k, Nat.lt_succ_self k⟩ - m ⟨0, Nat.zero_lt_succ k⟩ : ℕ) : ℝ) / 2)) *
        p ⟨k, Nat.lt_succ_self k⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    let p' : Fin (k + 1) → ℝ := fun i ↦ p i.castSucc
    let s' : Fin k → ℝ := fun i ↦ s i.castSucc
    let m' : Fin (k + 1) → ℕ := fun i ↦ m i.castSucc
    have hih := ih p' s' m'
      (fun i ↦ hp_pos i.castSucc)
      (fun i ↦ hstep i.castSucc)
      (fun i ↦ hm i.castSucc)
      (fun i ↦ hs i.castSucc)
    have hmono_m : m ⟨0, Nat.zero_lt_succ _⟩ ≤ m ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ :=
      (Fin.strictMono_iff_lt_succ.mpr hm).monotone (Fin.mk_le_mk.mpr (Nat.zero_le k))
    have hgap : m ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ < m ⟨k + 1, Nat.lt_succ_self _⟩ :=
      hm (Fin.last k)
    set n : ℕ := m ⟨k + 1, Nat.lt_succ_self _⟩ - m ⟨0, Nat.zero_lt_succ _⟩
    set n' : ℕ := m ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - m ⟨0, Nat.zero_lt_succ _⟩
    have hcast_last : (Fin.last k).castSucc = (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ :
        Fin (k + 2)) := rfl
    have hsucc_last : (Fin.last k).succ = (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 2)) := rfl
    have hslast : s (Fin.last k) ≤
        if m ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ + 1 = m ⟨k + 1, Nat.lt_succ_self _⟩ then
          p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
        else 2 * p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := by
      simpa only [hcast_last, hsucc_last] using hs (Fin.last k)
    have hplast : 2 * p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ <
        p ⟨k + 1, Nat.lt_succ_self _⟩ := by
      simpa only [hcast_last, hsucc_last] using hstep (Fin.last k)
    have hpk1_pos : 0 < p ⟨k + 1, Nat.lt_succ_self _⟩ := hp_pos _
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hih' : ∑ i : Fin k, s i.castSucc ≤
        (2 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) *
          p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := hih
    by_cases hunit :
        m ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ + 1 = m ⟨k + 1, Nat.lt_succ_self _⟩
    · simp only [hunit, ↓reduceIte] at hslast
      have hn' : (n' : ℝ) = (n : ℝ) - 1 := by
        have : n = n' + 1 := by omega
        rw [this]
        push_cast
        ring
      have hbound : (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) ≤ 2 := by
        calc
          (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [Nat.cast_nonneg (α := ℝ) n'])
          _ = 2 := Real.rpow_one 2
      have hcoeff_pos : 0 < 3 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) := by linarith
      have hstep1 : (∑ i : Fin k, s i.castSucc) + s (Fin.last k) ≤
          (3 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) *
            p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := by linarith
      have hstep2 : (3 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) *
            p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤
          ((3 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) / 2) * p ⟨k + 1, Nat.lt_succ_self _⟩ := by
        have hhalf : p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤
            p ⟨k + 1, Nat.lt_succ_self _⟩ / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hhalf hcoeff_pos.le
        linarith
      have hcomp : (3 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) / 2 ≤
          2 - (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ) / 2) := by
        have hpow_rel : (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ) / 2) =
            (2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) := by
          rw [← Real.rpow_add h2pos, hn']
          congr 1
          ring
        have hsq' : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (2 : ℕ) = 1 / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        have hpos_m : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos h2pos _
        have hinv_le : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 3 / 4 := by nlinarith
        have hinv_ge : 1 / 2 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by nlinarith
        have hpos_p : 0 < (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) := Real.rpow_pos_of_pos h2pos _
        have hdiff_le : ((2 : ℝ) ^ (-(1 : ℝ) / 2) - 1 / 2) * (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) ≤
            (3 / 4 - 1 / 2) * 2 := by nlinarith
        rw [hpow_rel]
        linarith
      exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right hcomp hpk1_pos.le))
    · simp only [hunit, ↓reduceIte] at hslast
      have hn'le : n' + 2 ≤ n := by omega
      have hbound : (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) ≤ 2 := by
        calc
          (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [Nat.cast_nonneg (α := ℝ) n'])
          _ = 2 := Real.rpow_one 2
      have hcoeff_pos : 0 < 4 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) := by linarith
      have hstep1 : (∑ i : Fin k, s i.castSucc) + s (Fin.last k) ≤
          (4 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) *
            p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := by linarith
      have hstep2 : (4 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) *
            p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤
          ((4 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) / 2) * p ⟨k + 1, Nat.lt_succ_self _⟩ := by
        have hhalf : p ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤
            p ⟨k + 1, Nat.lt_succ_self _⟩ / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hhalf hcoeff_pos.le
        linarith
      have hcomp : (4 - (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2)) / 2 ≤
          2 - (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ) / 2) := by
        have hpow_div : (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) / 2 =
            (2 : ℝ) ^ ((1 : ℝ) - ((n' : ℝ) + 2) / 2) := by
          have h1 : (2 : ℝ) ^ ((1 : ℝ) - (n' : ℝ) / 2) =
              (2 : ℝ) ^ ((1 : ℝ) - ((n' : ℝ) + 2) / 2) * 2 := by
            rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
            ring
          linarith
        have hexp_le : (1 : ℝ) - (n : ℝ) / 2 ≤ (1 : ℝ) - ((n' : ℝ) + 2) / 2 := by
          have hcast : (n' : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn'le
          linarith
        have hpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
        linarith
      exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right hcomp hpk1_pos.le))

/-! ### Repaired Lemma 3.3 and Competitive-Ratio Theorems for Paths -/

/-- **Repaired Lemma 3.3 (conditional on a larger service, `main.tex:195-198`)**:
if `ρ_1, …, ρ_k` (`k ≥ 1`) are satisfied by `(O, t)` and trigger smaller `Double` services
`S_1, …, S_k` (`c(S_i) < c(O)`), and there is also a request `ρ_big` satisfied by `(O, t)` that
triggers a larger `Double` service `S_big` (`c(S_big) ≥ c(O)`), then
`∑_{i=1}^k c(S_i) < (2 - 2 ^ (-k)) * c(O)`. -/
theorem double_small_services_sum_lt_of_larger {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} (hpath : I.tree.IsRootedPath)
    {O : Service I.tree Time}
    {k : ℕ} (hk : 0 < k)
    (ρs : Fin k → Request V Time) (idxs : Fin k → Fin (doubleSchedule I).length)
    (hinc : StrictMono fun i ↦ (ρs i).deadline)
    (htrig : ∀ i, TriggersDouble I (ρs i) (idxs i))
    (hsat : ∀ i, (ρs i).IsSatisfiedBy O)
    (hsmall : ∀ i, I.tree.nodeSetCost ((doubleSchedule I)[idxs i]).nodes <
      I.tree.nodeSetCost O.nodes)
    (ρbig : Request V Time) (ibig : Fin (doubleSchedule I).length)
    (hbig_trig : TriggersDouble I ρbig ibig)
    (hbig_sat : ρbig.IsSatisfiedBy O)
    (hbig_cost : I.tree.nodeSetCost O.nodes ≤ I.tree.nodeSetCost ((doubleSchedule I)[ibig]).nodes) :
    ∑ i : Fin k, I.tree.nodeSetCost ((doubleSchedule I)[idxs i]).nodes <
      (2 - (2 : ℝ) ^ (-(k : ℤ))) * I.tree.nodeSetCost O.nodes := by
  rcases doubleSchedule_trace I with ⟨tr, hinv⟩
  have hρ_eq : ∀ i : Fin k, ρs i = tr[(idxs i).1]'(hinv.len_eq ▸ (idxs i).2) :=
    fun i ↦ triggersDouble_eq_trace hinv (htrig i)
  have hbig_eq : ρbig = tr[ibig.1]'(hinv.len_eq ▸ ibig.2) :=
    triggersDouble_eq_trace hinv hbig_trig
  have hidx_strict : StrictMono fun i : Fin k ↦ (idxs i).1 := by
    intro a b hab
    have hdl : (tr[(idxs a).1]'(hinv.len_eq ▸ (idxs a).2)).deadline <
        (tr[(idxs b).1]'(hinv.len_eq ▸ (idxs b).2)).deadline := by
      rw [← hρ_eq a, ← hρ_eq b]
      exact hinc hab
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hdl' := (List.pairwise_iff_getElem.mp hinv.triggers_pw)
        (idxs b).1 (idxs a).1 (hinv.len_eq ▸ (idxs b).2) (hinv.len_eq ▸ (idxs a).2) hlt
      exact not_lt_of_gt hdl hdl'
    · simp only [heq] at hdl
      exact lt_irrefl _ hdl
  have hidx_lt_big : ∀ i : Fin k, (idxs i).1 < ibig.1 := by
    intro i
    have hle := double_at_most_one_larger hpath hinv hbig_cost
      (hbig_eq ▸ hbig_sat) (hρ_eq i ▸ hsat i)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hfin : idxs i = ibig := Fin.ext heq
    have hsrv : (doubleSchedule I)[idxs i] = (doubleSchedule I)[ibig] :=
      congrArg (fun j : Fin (doubleSchedule I).length ↦ (doubleSchedule I)[j]) hfin
    have hsm := hsmall i
    rw [hsrv] at hsm
    linarith
  let idxTop : Fin (k + 1) → Fin (doubleSchedule I).length := Fin.snoc idxs ibig
  have hidxTop_cast : ∀ t : Fin k, idxTop t.castSucc = idxs t := by
    intro t
    simp [idxTop]
  have hidxTop_last : idxTop ⟨k, Nat.lt_succ_self k⟩ = ibig := by
    exact Fin.snoc_last (α := fun _ ↦ Fin (doubleSchedule I).length) ibig idxs
  have hidxTop_strict : ∀ t : Fin k, (idxTop t.castSucc).1 < (idxTop t.succ).1 := by
    intro t
    rw [hidxTop_cast t]
    by_cases hlast : t.1 + 1 < k
    · have hsucc_eq : t.succ = (⟨t.1 + 1, hlast⟩ : Fin k).castSucc := by ext; simp
      rw [hsucc_eq, hidxTop_cast]
      exact hidx_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.1))
    · have hsucc_eq : t.succ = ⟨k, Nat.lt_succ_self k⟩ := by ext; simp; omega
      rw [hsucc_eq, hidxTop_last]
      exact hidx_lt_big t
  have hidxTop_sat : ∀ t : Fin (k + 1),
      (tr[(idxTop t).1]'(hinv.len_eq ▸ (idxTop t).2)).IsSatisfiedBy O := by
    intro t
    refine Fin.lastCases ?_ ?_ t
    · simpa only [Fin.last, hidxTop_last, ← hbig_eq] using hbig_sat
    · intro j
      simpa only [hidxTop_cast j, ← hρ_eq j] using hsat j
  let p : Fin (k + 1) → ℝ := fun t ↦
    I.tree.nodeSetCost (I.tree.pathTo (tr[(idxTop t).1]'(hinv.len_eq ▸ (idxTop t).2)).node)
  let s : Fin k → ℝ := fun t ↦ I.tree.nodeSetCost ((doubleSchedule I)[idxs t]).nodes
  have hlt1 := (doubling_sum_with_top p s
    (fun t ↦ by
      have h1 := Request.isSatisfiedBy_iff.mp (hidxTop_sat t.castSucc)
      have h2 := Request.isSatisfiedBy_iff.mp (hidxTop_sat t.succ)
      exact (double_path_doubling_step hpath hinv
        (hinv.len_eq ▸ (idxTop t.castSucc).2)
        (hinv.len_eq ▸ (idxTop t.succ).2)
        (hidxTop_strict t) (h2.2.1.trans h1.2.2)).2)
    (fun t ↦ by
      have hc := hinv.cost_le (idxs t).1 (hinv.len_eq ▸ (idxs t).2)
      have hpeq : p t.castSucc =
          I.tree.nodeSetCost (I.tree.pathTo (tr[(idxs t).1]'(hinv.len_eq ▸ (idxs t).2)).node) := by
        simp only [p, hidxTop_cast t]
      rw [hpeq]
      exact hc)).2 hk
  have hp_last_le : p ⟨k, Nat.lt_succ_self k⟩ ≤ I.tree.nodeSetCost O.nodes := by
    have hpeq : p ⟨k, Nat.lt_succ_self k⟩ = I.tree.nodeSetCost (I.tree.pathTo ρbig.node) := by
      simp only [p, hidxTop_last, ← hbig_eq]
    rw [hpeq]
    exact I.tree.nodeSetCost_mono
      (I.tree.pathTo_subset_of_mem O.isSubtree (Request.isSatisfiedBy_iff.mp hbig_sat).1)
  have hpow_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (1 - (k : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hcoeff_nonneg : 0 ≤ 2 - (2 : ℝ) ^ (1 - (k : ℤ)) := by
    have h1 : (2 : ℝ) ^ (1 - (k : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2 : (2 : ℝ) ^ (0 : ℤ) = 1 := by norm_num
    linarith
  have hOpos : 0 < I.tree.nodeSetCost O.nodes :=
    I.tree.nodeSetCost_pos_of_nonempty ⟨I.tree.root, (I.tree.isSubtree_iff.mp O.isSubtree).1⟩
  calc
    ∑ i : Fin k, s i < (2 - (2 : ℝ) ^ (1 - (k : ℤ))) * p ⟨k, Nat.lt_succ_self k⟩ := hlt1
    _ ≤ (2 - (2 : ℝ) ^ (1 - (k : ℤ))) * I.tree.nodeSetCost O.nodes :=
        mul_le_mul_of_nonneg_left hp_last_le hcoeff_nonneg
    _ ≤ (2 - (2 : ℝ) ^ (-(k : ℤ))) * I.tree.nodeSetCost O.nodes := by nlinarith

/-- **Repaired Lemma 3.3 (unconditional, `main.tex:195-198`)**: without assuming a larger service
charged to `O`, any `k ≥ 1` smaller services of `Double` triggered by requests satisfied by `O`
satisfy `∑_{i=1}^k c(S_i) < (3 - 2 ^ (2 - k)) * c(O)`. -/
theorem double_small_services_sum_lt {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} (hpath : I.tree.IsRootedPath)
    {O : Service I.tree Time}
    {k : ℕ} (hk : 0 < k)
    (ρs : Fin k → Request V Time) (idxs : Fin k → Fin (doubleSchedule I).length)
    (hinc : StrictMono fun i ↦ (ρs i).deadline)
    (htrig : ∀ i, TriggersDouble I (ρs i) (idxs i))
    (hsat : ∀ i, (ρs i).IsSatisfiedBy O)
    (hsmall : ∀ i, I.tree.nodeSetCost ((doubleSchedule I)[idxs i]).nodes <
      I.tree.nodeSetCost O.nodes) :
    ∑ i : Fin k, I.tree.nodeSetCost ((doubleSchedule I)[idxs i]).nodes <
      (3 - (2 : ℝ) ^ (2 - (k : ℤ))) * I.tree.nodeSetCost O.nodes := by
  rcases doubleSchedule_trace I with ⟨tr, hinv⟩
  have hρ_eq : ∀ i : Fin k, ρs i = tr[(idxs i).1]'(hinv.len_eq ▸ (idxs i).2) :=
    fun i ↦ triggersDouble_eq_trace hinv (htrig i)
  have hidx_strict : StrictMono fun i : Fin k ↦ (idxs i).1 := by
    intro a b hab
    have hdl : (tr[(idxs a).1]'(hinv.len_eq ▸ (idxs a).2)).deadline <
        (tr[(idxs b).1]'(hinv.len_eq ▸ (idxs b).2)).deadline := by
      rw [← hρ_eq a, ← hρ_eq b]
      exact hinc hab
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hdl' := (List.pairwise_iff_getElem.mp hinv.triggers_pw)
        (idxs b).1 (idxs a).1 (hinv.len_eq ▸ (idxs b).2) (hinv.len_eq ▸ (idxs a).2) hlt
      exact not_lt_of_gt hdl hdl'
    · simp only [heq] at hdl
      exact lt_irrefl _ hdl
  let p : Fin k → ℝ := fun i ↦ I.tree.nodeSetCost (I.tree.pathTo (ρs i).node)
  let s : Fin k → ℝ := fun i ↦ I.tree.nodeSetCost ((doubleSchedule I)[idxs i]).nodes
  apply doubling_sum_unconditional hk p s (I.tree.nodeSetCost O.nodes)
  · intro i hi
    have hlt := hidx_strict (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k) < ⟨i + 1, hi⟩ from
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have h1 := Request.isSatisfiedBy_iff.mp (hsat ⟨i, Nat.lt_of_succ_lt hi⟩)
    have h2 := Request.isSatisfiedBy_iff.mp (hsat ⟨i + 1, hi⟩)
    have harr : (tr[(idxs ⟨i + 1, hi⟩).1]'(hinv.len_eq ▸ (idxs ⟨i + 1, hi⟩).2)).arrival ≤
        (tr[(idxs ⟨i, Nat.lt_of_succ_lt hi⟩).1]'(hinv.len_eq ▸
          (idxs ⟨i, Nat.lt_of_succ_lt hi⟩).2)).deadline := by
      rw [← hρ_eq, ← hρ_eq]
      exact h2.2.1.trans h1.2.2
    have hstep := (double_path_doubling_step hpath hinv
      (hinv.len_eq ▸ (idxs ⟨i, Nat.lt_of_succ_lt hi⟩).2)
      (hinv.len_eq ▸ (idxs ⟨i + 1, hi⟩).2) hlt harr).2
    simpa only [p, hρ_eq] using hstep
  · intro i
    have hc := hinv.cost_le (idxs i).1 (hinv.len_eq ▸ (idxs i).2)
    simpa only [p, s, hρ_eq, Fin.getElem_fin] using hc
  · exact hsmall ⟨k - 1, Nat.sub_lt hk one_pos⟩
  · have hsub := hinv.path_sub (idxs ⟨k - 1, Nat.sub_lt hk one_pos⟩).1
      (hinv.len_eq ▸ (idxs ⟨k - 1, Nat.sub_lt hk one_pos⟩).2)
    have hle : p ⟨k - 1, Nat.sub_lt hk one_pos⟩ ≤ s ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
      simpa only [p, s, hρ_eq, Fin.getElem_fin] using I.tree.nodeSetCost_mono hsub
    exact hle.trans_lt (hsmall ⟨k - 1, Nat.sub_lt hk one_pos⟩)

/-- Per-OPT-service charge bound for `Double` on rooted paths (`main.tex:179-191, 537-541`). -/
private lemma double_per_opt_bound {V Time : Type*} [Fintype V] [DecidableEq V] [LinearOrder Time]
    {I : MLAPDInstance V Time} (hpath : I.tree.IsRootedPath)
    {tr : List (Request V Time)}
    (hinv : DoubleTrace I I.sortedReqs (doubleSchedule I) tr)
    (O : Service I.tree Time)
    (S_all : Finset (Fin (doubleSchedule I).length))
    (hsat_all : ∀ i ∈ S_all, (tr[i.1]'(hinv.len_eq ▸ i.2)).IsSatisfiedBy O) :
    ∑ i ∈ S_all, I.tree.nodeSetCost ((doubleSchedule I)[i]).nodes ≤
      (4 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2)) * I.tree.nodeSetCost O.nodes := by
  classical
  let alg := doubleSchedule I
  let S_big := S_all.filter fun i ↦
    I.tree.nodeSetCost O.nodes ≤ I.tree.nodeSetCost (alg[i]).nodes
  let S_small := S_all.filter fun i ↦
    I.tree.nodeSetCost (alg[i]).nodes < I.tree.nodeSetCost O.nodes
  have hpart : S_all = S_big ∪ S_small := by
    ext i
    simp only [S_big, S_small, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      rcases le_or_gt (I.tree.nodeSetCost O.nodes) (I.tree.nodeSetCost (alg[i]).nodes) with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint S_big S_small := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [S_big, S_small, Finset.mem_filter] at h1 h2
    linarith [h1.2, h2.2]
  rw [hpart, Finset.sum_union hdisj]
  have hOpos : 0 < I.tree.nodeSetCost O.nodes :=
    I.tree.nodeSetCost_pos_of_nonempty ⟨I.tree.root, (I.tree.isSubtree_iff.mp O.isSubtree).1⟩
  have hbig_subsingleton : (S_big : Set (Fin alg.length)).Subsingleton := by
    intro i₁ hi₁ i₂ hi₂
    simp only [Finset.mem_coe, S_big, Finset.mem_filter] at hi₁ hi₂
    have hle12 := double_at_most_one_larger hpath hinv hi₁.2 (hsat_all i₁ hi₁.1) (hsat_all i₂ hi₂.1)
    have hle21 := double_at_most_one_larger hpath hinv hi₂.2 (hsat_all i₂ hi₂.1) (hsat_all i₁ hi₁.1)
    exact Fin.ext (le_antisymm hle21 hle12)
  by_cases hD1 : I.tree.depth = 1
  · have hall_eq : ∀ S : Finset V, I.tree.IsSubtree S → S = {I.tree.root} := by
      intro S hS
      ext v
      simp only [Finset.mem_singleton]
      constructor
      · intro hv
        have hlv : I.tree.level v ≤ 1 := hD1 ▸ I.tree.level_le_depth v
        have h1 : 1 ≤ I.tree.level v := I.tree.one_le_level v
        exact I.tree.level_eq_one_iff.mp (le_antisymm hlv h1)
      · rintro rfl
        exact (I.tree.isSubtree_iff.mp hS).1
    have hsmall_empty : S_small = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [S_small, Finset.mem_filter] at hi
      rw [hall_eq (alg[i]).nodes (alg[i]).isSubtree, hall_eq O.nodes O.isSubtree] at hi
      exact lt_irrefl _ hi.2
    rw [hsmall_empty, Finset.sum_empty, add_zero]
    have hbig_le : ∑ i ∈ S_big, I.tree.nodeSetCost (alg[i]).nodes ≤
        I.tree.nodeSetCost O.nodes := by
      rcases S_big.eq_empty_or_nonempty with h | ⟨ib, hib⟩
      · rw [h, Finset.sum_empty]; exact hOpos.le
      · have hsing : S_big = {ib} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ hbig_subsingleton hx hib, fun h ↦ h ▸ hib⟩
        rw [hsing, Finset.sum_singleton, hall_eq (alg[ib]).nodes (alg[ib]).isSubtree,
          hall_eq O.nodes O.isSubtree]
    have h4gt1 : (1 : ℝ) ≤ 4 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) := by
      rw [hD1]
      have hle2 : (2 : ℝ) ^ ((1 : ℝ) - ((1 : ℕ) : ℝ) / 2) ≤ 2 := by
        calc
          (2 : ℝ) ^ ((1 : ℝ) - ((1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      linarith
    nlinarith
  · have hD2 : 2 ≤ I.tree.depth := by
      have := I.tree.one_le_depth
      omega
    let k := S_small.card
    let emb : Fin k ↪o Fin alg.length := S_small.orderEmbOfFin rfl
    have hsmall_sum_eq : ∑ i ∈ S_small, I.tree.nodeSetCost (alg[i]).nodes =
        ∑ t : Fin k, I.tree.nodeSetCost (alg[emb t]).nodes := by
      symm
      calc
        ∑ t : Fin k, I.tree.nodeSetCost (alg[emb t]).nodes
          = ∑ i ∈ Finset.univ.image emb, I.tree.nodeSetCost (alg[i]).nodes := by
            symm
            exact Finset.sum_image fun a _ b _ h ↦ emb.injective h
        _ = ∑ i ∈ S_small, I.tree.nodeSetCost (alg[i]).nodes := by
            congr 1
            ext i
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨t, rfl⟩
              exact Finset.orderEmbOfFin_mem S_small rfl t
            · intro hi
              have hrange := Finset.range_orderEmbOfFin S_small (rfl : S_small.card = k)
              have : i ∈ Set.range emb := by rw [hrange]; exact hi
              exact this
    have hemb_mem : ∀ t : Fin k, emb t ∈ S_small :=
      fun t ↦ Finset.orderEmbOfFin_mem S_small rfl t
    have hemb_sat : ∀ t : Fin k,
        (tr[(emb t).1]'(hinv.len_eq ▸ (emb t).2)).IsSatisfiedBy O := by
      intro t
      have hm := hemb_mem t
      simp only [S_small, Finset.mem_filter] at hm
      exact hsat_all (emb t) hm.1
    have hemb_small : ∀ t : Fin k,
        I.tree.nodeSetCost (alg[emb t]).nodes < I.tree.nodeSetCost O.nodes := by
      intro t
      have hm := hemb_mem t
      simp only [S_small, Finset.mem_filter] at hm
      exact hm.2
    rcases S_big.eq_empty_or_nonempty with hbig_empty | ⟨ib, hib⟩
    · rw [hbig_empty, Finset.sum_empty, zero_add, hsmall_sum_eq]
      have h3_le : (3 : ℝ) ≤ 4 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) := by
        have hpow_le1 : (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) ≤ 1 := by
          calc
            (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) ≤ (2 : ℝ) ^ (0 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hD2r : (2 : ℝ) ≤ (I.tree.depth : ℝ) := by exact_mod_cast hD2
              linarith
            _ = 1 := Real.rpow_zero 2
        linarith
      by_cases hk0 : k = 0
      · have hempty : S_small = ∅ := Finset.card_eq_zero.mp hk0
        rw [← hsmall_sum_eq, hempty, Finset.sum_empty]
        nlinarith
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        let p : Fin k → ℝ := fun t ↦
          I.tree.nodeSetCost (I.tree.pathTo (tr[(emb t).1]'(hinv.len_eq ▸ (emb t).2)).node)
        let s : Fin k → ℝ := fun t ↦ I.tree.nodeSetCost (alg[emb t]).nodes
        have hlt3 : ∑ t : Fin k, s t <
            (3 - (2 : ℝ) ^ (2 - (k : ℤ))) * I.tree.nodeSetCost O.nodes := by
          apply doubling_sum_unconditional hkpos p s (I.tree.nodeSetCost O.nodes)
          · intro i hi
            have hlt_idx : (emb ⟨i, Nat.lt_of_succ_lt hi⟩).1 < (emb ⟨i + 1, hi⟩).1 :=
              emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
            have h1 := Request.isSatisfiedBy_iff.mp (hemb_sat ⟨i, Nat.lt_of_succ_lt hi⟩)
            have h2 := Request.isSatisfiedBy_iff.mp (hemb_sat ⟨i + 1, hi⟩)
            exact (double_path_doubling_step hpath hinv
              (hinv.len_eq ▸ (emb ⟨i, Nat.lt_of_succ_lt hi⟩).2)
              (hinv.len_eq ▸ (emb ⟨i + 1, hi⟩).2) hlt_idx (h2.2.1.trans h1.2.2)).2
          · intro t
            exact hinv.cost_le (emb t).1 (hinv.len_eq ▸ (emb t).2)
          · exact hemb_small ⟨k - 1, Nat.sub_lt hkpos one_pos⟩
          · have hsub := hinv.path_sub (emb ⟨k - 1, Nat.sub_lt hkpos one_pos⟩).1
              (hinv.len_eq ▸ (emb ⟨k - 1, Nat.sub_lt hkpos one_pos⟩).2)
            exact (I.tree.nodeSetCost_mono hsub).trans_lt
              (hemb_small ⟨k - 1, Nat.sub_lt hkpos one_pos⟩)
        have hpow_pos : 0 < (2 : ℝ) ^ (2 - (k : ℤ)) := by positivity
        nlinarith
    · have hsing : S_big = {ib} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ hbig_subsingleton hx hib, fun h ↦ h ▸ hib⟩
      rw [hsing, Finset.sum_singleton, hsmall_sum_eq]
      have hib_mem := hib
      simp only [S_big, Finset.mem_filter] at hib_mem
      have hib_sat : (tr[ib.1]'(hinv.len_eq ▸ ib.2)).IsSatisfiedBy O := hsat_all ib hib_mem.1
      have hPbig_sub_O : I.tree.pathTo (tr[ib.1]'(hinv.len_eq ▸ ib.2)).node ⊆ O.nodes :=
        I.tree.pathTo_subset_of_mem O.isSubtree (Request.isSatisfiedBy_iff.mp hib_sat).1
      have hPbig_le_O : I.tree.nodeSetCost (I.tree.pathTo (tr[ib.1]'(hinv.len_eq ▸ ib.2)).node) ≤
          I.tree.nodeSetCost O.nodes :=
        I.tree.nodeSetCost_mono hPbig_sub_O
      have hbig_le_2O : I.tree.nodeSetCost (alg[ib]).nodes ≤ 2 * I.tree.nodeSetCost O.nodes := by
        have h1 : I.tree.nodeSetCost (alg[ib]).nodes ≤
            2 * I.tree.nodeSetCost (I.tree.pathTo (tr[ib.1]'(hinv.len_eq ▸ ib.2)).node) :=
          hinv.cost_le ib.1 (hinv.len_eq ▸ ib.2)
        linarith
      have hemb_lt_ib : ∀ t : Fin k, (emb t).1 < ib.1 := by
        intro t
        have hle := double_at_most_one_larger hpath hinv hib_mem.2 hib_sat (hemb_sat t)
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hfin : emb t = ib := Fin.ext heq
        have hsrv : alg[emb t] = alg[ib] :=
          congrArg (fun x : Fin alg.length ↦ alg[x]) hfin
        have hsm := hemb_small t
        rw [hsrv] at hsm
        linarith [hib_mem.2]
      let idxTop : Fin (k + 1) → Fin alg.length := Fin.snoc emb ib
      have hidxTop_cast : ∀ t : Fin k, idxTop t.castSucc = emb t := by
        intro t; simp [idxTop]
      have hidxTop_last : idxTop ⟨k, Nat.lt_succ_self k⟩ = ib :=
        Fin.snoc_last (α := fun _ ↦ Fin alg.length) ib emb
      have hidxTop_strict : ∀ t : Fin k, (idxTop t.castSucc).1 < (idxTop t.succ).1 := by
        intro t
        rw [hidxTop_cast t]
        by_cases hlast : t.1 + 1 < k
        · have hsucc_eq : t.succ = (⟨t.1 + 1, hlast⟩ : Fin k).castSucc := by ext; simp
          rw [hsucc_eq, hidxTop_cast]
          exact emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.1))
        · have hsucc_eq : t.succ = ⟨k, Nat.lt_succ_self k⟩ := by ext; simp; omega
          rw [hsucc_eq, hidxTop_last]
          exact hemb_lt_ib t
      have hidxTop_sat : ∀ t : Fin (k + 1),
          (tr[(idxTop t).1]'(hinv.len_eq ▸ (idxTop t).2)).IsSatisfiedBy O := by
        intro t
        refine Fin.lastCases ?_ ?_ t
        · simpa only [Fin.last, hidxTop_last] using hib_sat
        · intro j
          simpa only [hidxTop_cast j] using hemb_sat j
      let p : Fin (k + 1) → ℝ := fun t ↦
        I.tree.nodeSetCost (I.tree.pathTo (tr[(idxTop t).1]'(hinv.len_eq ▸ (idxTop t).2)).node)
      let s : Fin k → ℝ := fun t ↦ I.tree.nodeSetCost (alg[emb t]).nodes
      let m : Fin (k + 1) → ℕ := fun t ↦
        I.tree.level (tr[(idxTop t).1]'(hinv.len_eq ▸ (idxTop t).2)).node
      have hgap_bound := doubling_gap_recurrence p s m
        (fun _ ↦ I.tree.nodeSetCost_pos_of_nonempty ⟨I.tree.root, I.tree.root_mem_pathTo _⟩)
        (fun t ↦ by
          have h1 := Request.isSatisfiedBy_iff.mp (hidxTop_sat t.castSucc)
          have h2 := Request.isSatisfiedBy_iff.mp (hidxTop_sat t.succ)
          exact (double_path_doubling_step hpath hinv
            (hinv.len_eq ▸ (idxTop t.castSucc).2)
            (hinv.len_eq ▸ (idxTop t.succ).2)
            (hidxTop_strict t) (h2.2.1.trans h1.2.2)).2)
        (fun t ↦ by
          have h1 := Request.isSatisfiedBy_iff.mp (hidxTop_sat t.castSucc)
          have h2 := Request.isSatisfiedBy_iff.mp (hidxTop_sat t.succ)
          have hssub := (double_path_doubling_step hpath hinv
            (hinv.len_eq ▸ (idxTop t.castSucc).2)
            (hinv.len_eq ▸ (idxTop t.succ).2)
            (hidxTop_strict t) (h2.2.1.trans h1.2.2)).1
          have hPsub := hinv.path_sub (idxTop t.castSucc).1
            (hinv.len_eq ▸ (idxTop t.castSucc).2)
          have hPssub : I.tree.pathTo (tr[(idxTop t.castSucc).1]'(hinv.len_eq ▸
              (idxTop t.castSucc).2)).node ⊂
              I.tree.pathTo (tr[(idxTop t.succ).1]'(hinv.len_eq ▸
                (idxTop t.succ).2)).node :=
            Finset.ssubset_of_subset_of_ssubset hPsub hssub
          have hcard := Finset.card_lt_card hPssub
          simpa only [m, I.tree.card_pathTo] using hcard)
        (fun t ↦ by
          split_ifs with hunit
          · have h1 := Request.isSatisfiedBy_iff.mp (hidxTop_sat t.castSucc)
            have h2 := Request.isSatisfiedBy_iff.mp (hidxTop_sat t.succ)
            have hssub := (double_path_doubling_step hpath hinv
              (hinv.len_eq ▸ (idxTop t.castSucc).2)
              (hinv.len_eq ▸ (idxTop t.succ).2)
              (hidxTop_strict t) (h2.2.1.trans h1.2.2)).1
            have hPsub := hinv.path_sub (idxTop t.castSucc).1
              (hinv.len_eq ▸ (idxTop t.castSucc).2)
            have hcard_le : (I.tree.pathTo (tr[(idxTop t.castSucc).1]'(hinv.len_eq ▸
                (idxTop t.castSucc).2)).node).card ≤ (alg[idxTop t.castSucc]).nodes.card :=
              Finset.card_le_card hPsub
            have hcard_lt : (alg[idxTop t.castSucc]).nodes.card <
                (I.tree.pathTo (tr[(idxTop t.succ).1]'(hinv.len_eq ▸
                  (idxTop t.succ).2)).node).card :=
              Finset.card_lt_card hssub
            rw [I.tree.card_pathTo] at hcard_le hcard_lt
            dsimp only [m] at hunit
            have hcard_eq : (I.tree.pathTo (tr[(idxTop t.castSucc).1]'(hinv.len_eq ▸
                (idxTop t.castSucc).2)).node).card = (alg[idxTop t.castSucc]).nodes.card := by
              rw [I.tree.card_pathTo]
              omega
            have hset_eq : (alg[idxTop t.castSucc]).nodes =
                I.tree.pathTo (tr[(idxTop t.castSucc).1]'(hinv.len_eq ▸
                  (idxTop t.castSucc).2)).node :=
              (Finset.eq_of_subset_of_card_le hPsub hcard_eq.ge).symm
            have hsrv : alg[emb t] = alg[idxTop t.castSucc] :=
              congrArg (fun x : Fin alg.length ↦ alg[x]) (hidxTop_cast t).symm
            have hpeq : p t.castSucc =
                I.tree.nodeSetCost (I.tree.pathTo (tr[(idxTop t.castSucc).1]'(hinv.len_eq ▸
                  (idxTop t.castSucc).2)).node) := rfl
            change I.tree.nodeSetCost (alg[emb t]).nodes ≤ p t.castSucc
            rw [hsrv, hset_eq, hpeq]
          · have hpeq : p t.castSucc =
                I.tree.nodeSetCost (I.tree.pathTo (tr[(emb t).1]'(hinv.len_eq ▸
                  (emb t).2)).node) := by
              simp only [p, hidxTop_cast t]
            change I.tree.nodeSetCost (alg[emb t]).nodes ≤ 2 * p t.castSucc
            rw [hpeq]
            exact hinv.cost_le (emb t).1 (hinv.len_eq ▸ (emb t).2))
      have hdiff_le : m ⟨k, Nat.lt_succ_self k⟩ - m ⟨0, Nat.zero_lt_succ k⟩ ≤ I.tree.depth := by
        have hmle : m ⟨k, Nat.lt_succ_self k⟩ ≤ I.tree.depth := I.tree.level_le_depth _
        omega
      have hcoeff_le :
          2 - (2 : ℝ) ^ ((1 : ℝ) -
              ((m ⟨k, Nat.lt_succ_self k⟩ - m ⟨0, Nat.zero_lt_succ k⟩ : ℕ) : ℝ) / 2) ≤
            2 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) := by
        have hpow_le : (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) ≤
            (2 : ℝ) ^ ((1 : ℝ) -
              ((m ⟨k, Nat.lt_succ_self k⟩ - m ⟨0, Nat.zero_lt_succ k⟩ : ℕ) : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hcast : ((m ⟨k, Nat.lt_succ_self k⟩ - m ⟨0, Nat.zero_lt_succ k⟩ : ℕ) : ℝ) ≤
              (I.tree.depth : ℝ) := by exact_mod_cast hdiff_le
          linarith
        linarith
      have hcoeff_nonneg : 0 ≤ 2 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) := by
        have hpow_le2 : (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) ≤ 2 := by
          calc
            (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by linarith [Nat.cast_nonneg (α := ℝ) I.tree.depth])
            _ = 2 := Real.rpow_one 2
        linarith
      have hp_last_eq : p ⟨k, Nat.lt_succ_self k⟩ =
          I.tree.nodeSetCost (I.tree.pathTo (tr[ib.1]'(hinv.len_eq ▸ ib.2)).node) := by
        simp only [p, hidxTop_last]
      have hp_last_pos : 0 < p ⟨k, Nat.lt_succ_self k⟩ :=
        I.tree.nodeSetCost_pos_of_nonempty ⟨I.tree.root, I.tree.root_mem_pathTo _⟩
      have hsmall_bound : ∑ t : Fin k, s t ≤
          (2 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2)) * I.tree.nodeSetCost O.nodes := by
        calc
          ∑ t : Fin k, s t ≤
              (2 - (2 : ℝ) ^ ((1 : ℝ) -
                ((m ⟨k, Nat.lt_succ_self k⟩ - m ⟨0, Nat.zero_lt_succ k⟩ : ℕ) : ℝ) / 2)) *
                p ⟨k, Nat.lt_succ_self k⟩ := hgap_bound
          _ ≤ (2 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2)) *
                p ⟨k, Nat.lt_succ_self k⟩ :=
              mul_le_mul_of_nonneg_right hcoeff_le hp_last_pos.le
          _ ≤ (2 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2)) *
                I.tree.nodeSetCost O.nodes := by
              rw [hp_last_eq]
              exact mul_le_mul_of_nonneg_left hPbig_le_O hcoeff_nonneg
      change I.tree.nodeSetCost (alg[ib]).nodes + ∑ t : Fin k, s t ≤ _
      linarith

/-- **Appendix A Improved Competitive Ratio** (`main.tex:199, 535-541`): `Double` is
`(4 - 2 ^ (1 - D / 2))`-competitive on any rooted path of depth `D`. -/
theorem double_isCompetitive_improved {V Time : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder Time] (I : MLAPDInstance V Time) (hpath : I.tree.IsRootedPath) :
    I.IsFeasibleSchedule (doubleSchedule I) ∧
      ∀ opt, I.IsFeasibleSchedule opt →
        scheduleCost (doubleSchedule I) ≤
          (4 - (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2)) * scheduleCost opt := by
  classical
  refine ⟨doubleSchedule_isFeasible I, fun opt hopt ↦ ?_⟩
  rcases doubleSchedule_trace I with ⟨tr, hinv⟩
  set alg := doubleSchedule I
  have hsat_alg : ∀ i : Fin alg.length,
      ∃ j : Fin opt.length, (tr[i.1]'(hinv.len_eq ▸ i.2)).IsSatisfiedBy opt[j] := by
    intro i
    have hmem : tr[i.1]'(hinv.len_eq ▸ i.2) ∈ I.reqs :=
      I.mem_sortedReqs_iff.mp (hinv.triggers_sub _ (List.getElem_mem (hinv.len_eq ▸ i.2)))
    rcases isSatisfiedBySchedule_iff.mp ((I.isFeasibleSchedule_iff.mp hopt) _ hmem) with
      ⟨s, hs, hsat⟩
    rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, hsat⟩
  let charge : Fin alg.length → Fin opt.length := fun i ↦ (hsat_alg i).choose
  have hcharge_spec : ∀ i : Fin alg.length,
      (tr[i.1]'(hinv.len_eq ▸ i.2)).IsSatisfiedBy opt[charge i] :=
    fun i ↦ (hsat_alg i).choose_spec
  have hcost_alg : scheduleCost alg = ∑ i : Fin alg.length, I.tree.nodeSetCost (alg[i]).nodes := by
    rw [scheduleCost_eq_sum]
    rw [← List.sum_ofFn (f := fun i : Fin alg.length ↦ I.tree.nodeSetCost (alg[i]).nodes)]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hcost_opt : scheduleCost opt = ∑ j : Fin opt.length, I.tree.nodeSetCost (opt[j]).nodes := by
    rw [scheduleCost_eq_sum]
    rw [← List.sum_ofFn (f := fun j : Fin opt.length ↦ I.tree.nodeSetCost (opt[j]).nodes)]
    congr 1
    exact List.ext_getElem (by simp) fun j _ _ ↦ by simp
  have hfiber : ∑ i : Fin alg.length, I.tree.nodeSetCost (alg[i]).nodes =
      ∑ j : Fin opt.length,
        ∑ i ∈ Finset.univ.filter (fun i : Fin alg.length ↦ charge i = j),
          I.tree.nodeSetCost (alg[i]).nodes := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hcost_alg, hcost_opt, hfiber, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ double_per_opt_bound hpath hinv (opt[j]) _ ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have h := hcharge_spec i
  have heq : opt[charge i] = opt[j] := congrArg (fun k : Fin opt.length ↦ opt[k]) hi
  rwa [heq] at h

/-- **Theorem 3.2** (`main.tex:170-172`): `Double` is `(4 - 2 ^ (-D))`-competitive for any rooted
path of depth `D`. -/
theorem double_isCompetitive {V Time : Type*} [Fintype V] [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (hpath : I.tree.IsRootedPath) :
    I.IsFeasibleSchedule (doubleSchedule I) ∧
      ∀ opt, I.IsFeasibleSchedule opt →
        scheduleCost (doubleSchedule I) ≤
          (4 - (2 : ℝ) ^ (-(I.tree.depth : ℤ))) * scheduleCost opt := by
  rcases double_isCompetitive_improved I hpath with ⟨hfeas, himp⟩
  refine ⟨hfeas, fun opt hopt ↦ ?_⟩
  have h1 := himp opt hopt
  have hpow : (2 : ℝ) ^ (-(I.tree.depth : ℤ)) ≤
      (2 : ℝ) ^ ((1 : ℝ) - (I.tree.depth : ℝ) / 2) := by
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) I.tree.depth]
  have hnn := scheduleCost_nonneg opt
  nlinarith

/-- **Corollary 3.3.1** (`main.tex:201-204`): for any finite path of depth `D`, the competitive
ratio `4 - 2 ^ (-D)` achieved by `Double` is strictly less than `4`; consequently, any integer
upper bound `c ≤ 4 - 2 ^ (-D)` satisfies `c ≤ 3`. -/
theorem double_competitive_ratio_lt_four {V Time : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder Time] (I : MLAPDInstance V Time) (hpath : I.tree.IsRootedPath) :
    (4 - (2 : ℝ) ^ (-(I.tree.depth : ℤ)) < 4) ∧
      (∀ c : ℝ, c ≤ 4 - (2 : ℝ) ^ (-(I.tree.depth : ℤ)) →
        c ≤ 3 ∨ ¬ ∃ n : ℤ, c = (n : ℝ)) ∧
      (I.IsFeasibleSchedule (doubleSchedule I) ∧
        ∀ opt, I.IsFeasibleSchedule opt →
          scheduleCost (doubleSchedule I) ≤
            (4 - (2 : ℝ) ^ (-(I.tree.depth : ℤ))) * scheduleCost opt) := by
  have hpos : 0 < (2 : ℝ) ^ (-(I.tree.depth : ℤ)) := by positivity
  refine ⟨by linarith, ?_, double_isCompetitive I hpath⟩
  intro c hc
  by_cases hint : ∃ n : ℤ, c = (n : ℝ)
  · left
    rcases hint with ⟨n, rfl⟩
    have hlt4 : (n : ℝ) < (4 : ℤ) := by
      push_cast
      linarith
    have hnlt : n < 4 := Int.cast_lt.mp hlt4
    have hnle : n ≤ 3 := by omega
    exact_mod_cast hnle
  · exact Or.inr hint

/-! ### Counterexample to Literal Lemma 3.3 (`main.tex:195-198`) -/

/-- **Counterexample to literal Lemma 3.3 (`lemma: doubling`, `main.tex:195-198`)**:
on a 4-node rooted path (`c = (49, 49, 1, 1)`) with 5 requests having distinct deadlines and strict
arrival-deadline windows, there is a globally optimal schedule `opt` (transmitting only at request
deadlines) with a service `O ∈ opt` (`c(O) = 100`) and two requests `ρ₁, ρ₂` (`d_{ρ₁} < d_{ρ₂}`)
satisfied by `O` that trigger `Double` services `S₁, S₂` with `c(S₁) = 98 < c(O)` and
`c(S₂) = 99 < c(O)`, yet `c(S₁) + c(S₂) = 197 ≥ 175 = (2 - 2 ^ (-2)) * c(O)`.

See `Papers/arxiv_2108_04422/README.md` (`## Formalization Notes`). -/
theorem lemma_doubling_counterexample :
    ∃ (I : MLAPDInstance (Fin 4) ℕ) (opt : Schedule I.tree ℕ)
      (O : Service I.tree ℕ) (ρ₁ ρ₂ : Request (Fin 4) ℕ)
      (i₁ i₂ : Fin (doubleSchedule I).length),
      I.tree.IsRootedPath ∧
      I.tree.depth = 4 ∧
      I.IsOptimalSchedule opt ∧
      (∀ s ∈ opt, ∃ ρ ∈ I.reqs, s.time = ρ.deadline) ∧
      O ∈ opt ∧
      ρ₁.deadline < ρ₂.deadline ∧
      ρ₁.IsSatisfiedBy O ∧ ρ₂.IsSatisfiedBy O ∧
      TriggersDouble I ρ₁ i₁ ∧ TriggersDouble I ρ₂ i₂ ∧
      I.tree.nodeSetCost ((doubleSchedule I)[i₁]).nodes < I.tree.nodeSetCost O.nodes ∧
      I.tree.nodeSetCost ((doubleSchedule I)[i₂]).nodes < I.tree.nodeSetCost O.nodes ∧
      ¬ (I.tree.nodeSetCost ((doubleSchedule I)[i₁]).nodes +
          I.tree.nodeSetCost ((doubleSchedule I)[i₂]).nodes <
          (2 - (2 : ℝ) ^ (-(2 : ℤ))) * I.tree.nodeSetCost O.nodes) := by
  let cost : Fin 4 → ℝ := fun v ↦
    match v.1 with
    | 0 => 49
    | 1 => 49
    | 2 => 1
    | _ => 1
  have hpos : ∀ v : Fin 4, 0 < cost v := by
    intro v
    fin_cases v <;> norm_num [cost]
  let T : WeightedRootedTree (Fin 4) := pathWeightedTree (by decide : 0 < 4) cost hpos
  have hpath : T.IsRootedPath := pathWeightedTree_isRootedPath (by decide) cost hpos
  have hdepth : T.depth = 4 := pathWeightedTree_depth (by decide) cost hpos
  let v0 : Fin 4 := ⟨0, by decide⟩
  let v1 : Fin 4 := ⟨1, by decide⟩
  let v2 : Fin 4 := ⟨2, by decide⟩
  let v3 : Fin 4 := ⟨3, by decide⟩
  let ρ₀ : Request (Fin 4) ℕ := ⟨v1, 0, 2, by decide⟩
  let ρ₁ : Request (Fin 4) ℕ := ⟨v0, 3, 4, by decide⟩
  let β₁ : Request (Fin 4) ℕ := ⟨v1, 3, 6, by decide⟩
  let ρ₂ : Request (Fin 4) ℕ := ⟨v2, 3, 8, by decide⟩
  let γ  : Request (Fin 4) ℕ := ⟨v3, 0, 10, by decide⟩
  let reqList : List (Request (Fin 4) ℕ) := [ρ₀, ρ₁, β₁, ρ₂, γ]
  let reqs : Finset (Request (Fin 4) ℕ) := reqList.toFinset
  have hdl_inj : (reqs : Set (Request (Fin 4) ℕ)).InjOn Request.deadline := by
    intro a ha b hb hd
    simp only [reqs, reqList, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp [ρ₀, ρ₁, β₁, ρ₂, γ] at hd ⊢
  let I : MLAPDInstance (Fin 4) ℕ := ⟨T, reqs, hdl_inj⟩
  have hP0 : T.pathTo v0 = {v0} := by
    ext u
    rw [T.mem_pathTo_iff, pathWeightedTree_isAncestor_iff]
    fin_cases u <;> simp [v0]
  have hP1 : T.pathTo v1 = {v0, v1} := by
    ext u
    rw [T.mem_pathTo_iff, pathWeightedTree_isAncestor_iff]
    fin_cases u <;> simp [v0, v1]
  have hP2 : T.pathTo v2 = {v0, v1, v2} := by
    ext u
    rw [T.mem_pathTo_iff, pathWeightedTree_isAncestor_iff]
    fin_cases u <;> simp [v0, v1, v2]
  have hP3 : T.pathTo v3 = {v0, v1, v2, v3} := by
    ext u
    rw [T.mem_pathTo_iff, pathWeightedTree_isAncestor_iff]
    fin_cases u <;> simp [v0, v1, v2, v3]
  have hcP0 : T.nodeSetCost {v0} = 49 := by
    rw [T.nodeSetCost_singleton]
    simp only [T, pathWeightedTree_cost, cost, v0]
  have hcP1 : T.nodeSetCost {v0, v1} = 98 := by
    rw [T.nodeSetCost_eq_sum, Finset.sum_pair (by decide : v0 ≠ v1)]
    simp only [T, pathWeightedTree_cost, cost, v0, v1]
    norm_num
  have hcP2 : T.nodeSetCost {v0, v1, v2} = 99 := by
    rw [T.nodeSetCost_eq_sum, Finset.sum_insert (by decide : v0 ∉ ({v1, v2} : Finset (Fin 4))),
      Finset.sum_pair (by decide : v1 ≠ v2)]
    simp only [T, pathWeightedTree_cost, cost, v0, v1, v2]
    norm_num
  have hcP3 : T.nodeSetCost {v0, v1, v2, v3} = 100 := by
    rw [T.nodeSetCost_eq_sum,
      Finset.sum_insert (by decide : v0 ∉ ({v1, v2, v3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : v1 ∉ ({v2, v3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : v2 ≠ v3)]
    simp only [T, pathWeightedTree_cost, cost, v0, v1, v2, v3]
    norm_num
  let O₁ : Service T ℕ := ⟨{v0, v1}, hP1 ▸ T.isSubtree_pathTo v1, 2⟩
  let O₂ : Service T ℕ := ⟨{v0, v1, v2, v3}, hP3 ▸ T.isSubtree_pathTo v3, 4⟩
  let opt : Schedule T ℕ := [O₁, O₂]
  have hopt_cost : scheduleCost opt = 198 := by
    rw [scheduleCost_cons, scheduleCost_cons, scheduleCost_nil]
    change T.nodeSetCost {v0, v1} + (T.nodeSetCost {v0, v1, v2, v3} + 0) = 198
    linarith [hcP1, hcP3]
  have hopt_feas : I.IsFeasibleSchedule opt := by
    rw [I.isFeasibleSchedule_iff]
    intro ρ hρ
    simp only [I, reqs, reqList, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at hρ
    rw [isSatisfiedBySchedule_iff]
    rcases hρ with rfl | rfl | rfl | rfl | rfl
    · exact ⟨O₁, List.mem_cons_self,
        Request.isSatisfiedBy_iff.mpr ⟨by simp [O₁, ρ₀], by simp [O₁, ρ₀], by simp [O₁, ρ₀]⟩⟩
    · exact ⟨O₂, List.mem_cons_of_mem _ List.mem_cons_self,
        Request.isSatisfiedBy_iff.mpr ⟨by simp [O₂, ρ₁], by simp [O₂, ρ₁], by simp [O₂, ρ₁]⟩⟩
    · exact ⟨O₂, List.mem_cons_of_mem _ List.mem_cons_self,
        Request.isSatisfiedBy_iff.mpr ⟨by simp [O₂, β₁], by simp [O₂, β₁], by simp [O₂, β₁]⟩⟩
    · exact ⟨O₂, List.mem_cons_of_mem _ List.mem_cons_self,
        Request.isSatisfiedBy_iff.mpr ⟨by simp [O₂, ρ₂], by simp [O₂, ρ₂], by simp [O₂, ρ₂]⟩⟩
    · exact ⟨O₂, List.mem_cons_of_mem _ List.mem_cons_self,
        Request.isSatisfiedBy_iff.mpr ⟨by simp [O₂, γ], by simp [O₂, γ], by simp [O₂, γ]⟩⟩
  have hopt_opt : I.IsOptimalSchedule opt := by
    rw [I.isOptimalSchedule_iff]
    refine ⟨hopt_feas, fun sched hsched ↦ ?_⟩
    rw [hopt_cost]
    have hf := I.isFeasibleSchedule_iff.mp hsched
    have hmem_req : ∀ x ∈ reqList, x ∈ I.reqs := fun x hx ↦ List.mem_toFinset.mpr hx
    rcases isSatisfiedBySchedule_iff.mp (hf ρ₀ (hmem_req ρ₀ (by simp [reqList]))) with
      ⟨s₁, hs₁, hsat₁⟩
    rcases isSatisfiedBySchedule_iff.mp (hf ρ₁ (hmem_req ρ₁ (by simp [reqList]))) with
      ⟨s₂, hs₂, hsat₂⟩
    rcases isSatisfiedBySchedule_iff.mp (hf ρ₂ (hmem_req ρ₂ (by simp [reqList]))) with
      ⟨s₃, hs₃, hsat₃⟩
    rcases isSatisfiedBySchedule_iff.mp (hf γ (hmem_req γ (by simp [reqList]))) with
      ⟨s₄, hs₄, hsat₄⟩
    rcases List.mem_iff_getElem.mp hs₁ with ⟨j₁, hj₁, rfl⟩
    rcases List.mem_iff_getElem.mp hs₂ with ⟨j₂, hj₂, rfl⟩
    rcases List.mem_iff_getElem.mp hs₃ with ⟨j₃, hj₃, rfl⟩
    rcases List.mem_iff_getElem.mp hs₄ with ⟨j₄, hj₄, rfl⟩
    have hsat₁' := Request.isSatisfiedBy_iff.mp hsat₁
    have hsat₂' := Request.isSatisfiedBy_iff.mp hsat₂
    have hsat₃' := Request.isSatisfiedBy_iff.mp hsat₃
    have hsat₄' := Request.isSatisfiedBy_iff.mp hsat₄
    let f1 : Fin sched.length := ⟨j₁, hj₁⟩
    let f2 : Fin sched.length := ⟨j₂, hj₂⟩
    let f3 : Fin sched.length := ⟨j₃, hj₃⟩
    let f4 : Fin sched.length := ⟨j₄, hj₄⟩
    have hne12 : f1 ≠ f2 := by
      intro heq
      have ht : (sched[f1]).time = (sched[f2]).time :=
        congrArg (fun k : Fin sched.length ↦ (sched[k]).time) heq
      have h1 : (sched[f1]).time ≤ 2 := hsat₁'.2.2
      have h2 : 3 ≤ (sched[f2]).time := hsat₂'.2.1
      omega
    have hne13 : f1 ≠ f3 := by
      intro heq
      have ht : (sched[f1]).time = (sched[f3]).time :=
        congrArg (fun k : Fin sched.length ↦ (sched[k]).time) heq
      have h1 : (sched[f1]).time ≤ 2 := hsat₁'.2.2
      have h3 : 3 ≤ (sched[f3]).time := hsat₃'.2.1
      omega
    have hcost_ge : ∀ (j : Fin sched.length) (v : Fin 4), v ∈ (sched[j]).nodes →
        T.nodeSetCost (T.pathTo v) ≤ T.nodeSetCost (sched[j]).nodes := fun j v hv ↦
      T.nodeSetCost_mono (T.pathTo_subset_of_mem (sched[j]).isSubtree hv)
    have hsched_eq : scheduleCost sched =
        ∑ j : Fin sched.length, T.nodeSetCost (sched[j]).nodes := by
      rw [scheduleCost_eq_sum]
      rw [← List.sum_ofFn (f := fun j : Fin sched.length ↦ T.nodeSetCost (sched[j]).nodes)]
      congr 1
      exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [I]
    rw [hsched_eq]
    have hpair_le : ∀ (a b : Fin sched.length), a ≠ b →
        T.nodeSetCost (sched[a]).nodes + T.nodeSetCost (sched[b]).nodes ≤
          ∑ j : Fin sched.length, T.nodeSetCost (sched[j]).nodes := by
      intro a b hab
      have hsub : ({a, b} : Finset (Fin sched.length)) ⊆ Finset.univ := Finset.subset_univ _
      calc
        T.nodeSetCost (sched[a]).nodes + T.nodeSetCost (sched[b]).nodes
          = ∑ j ∈ ({a, b} : Finset (Fin sched.length)), T.nodeSetCost (sched[j]).nodes := by
            rw [Finset.sum_pair hab]
        _ ≤ ∑ j : Fin sched.length, T.nodeSetCost (sched[j]).nodes :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ T.nodeSetCost_nonneg _
    have htriple_le : ∀ (a b c : Fin sched.length), a ≠ b → a ≠ c → b ≠ c →
        T.nodeSetCost (sched[a]).nodes + T.nodeSetCost (sched[b]).nodes +
            T.nodeSetCost (sched[c]).nodes ≤
          ∑ j : Fin sched.length, T.nodeSetCost (sched[j]).nodes := by
      intro a b c hab hac hbc
      have hsub : ({a, b, c} : Finset (Fin sched.length)) ⊆ Finset.univ := Finset.subset_univ _
      have ha_not : a ∉ ({b, c} : Finset (Fin sched.length)) := by simp [hab, hac]
      calc
        T.nodeSetCost (sched[a]).nodes + T.nodeSetCost (sched[b]).nodes +
            T.nodeSetCost (sched[c]).nodes
          = ∑ j ∈ ({a, b, c} : Finset (Fin sched.length)), T.nodeSetCost (sched[j]).nodes := by
            rw [Finset.sum_insert ha_not, Finset.sum_pair hbc]
            ring
        _ ≤ ∑ j : Fin sched.length, T.nodeSetCost (sched[j]).nodes :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ T.nodeSetCost_nonneg _
    have hc1 : 98 ≤ T.nodeSetCost (sched[f1]).nodes := by
      have := hcost_ge f1 v1 hsat₁'.1
      rwa [hP1, hcP1] at this
    have hc2 : 49 ≤ T.nodeSetCost (sched[f2]).nodes := by
      have := hcost_ge f2 v0 hsat₂'.1
      rwa [hP0, hcP0] at this
    have hc3 : 99 ≤ T.nodeSetCost (sched[f3]).nodes := by
      have := hcost_ge f3 v2 hsat₃'.1
      rwa [hP2, hcP2] at this
    have hc4 : 100 ≤ T.nodeSetCost (sched[f4]).nodes := by
      have := hcost_ge f4 v3 hsat₄'.1
      rwa [hP3, hcP3] at this
    by_cases h23 : f2 = f3
    · by_cases h41 : f4 = f1
      · have hc1' : 100 ≤ T.nodeSetCost (sched[f1]).nodes := by
          have heq := congrArg (fun k : Fin sched.length ↦ T.nodeSetCost (sched[k]).nodes) h41
          linarith
        have hp := hpair_le f1 f3 hne13
        linarith
      · by_cases h43 : f4 = f3
        · have hc3' : 100 ≤ T.nodeSetCost (sched[f3]).nodes := by
            have heq := congrArg (fun k : Fin sched.length ↦ T.nodeSetCost (sched[k]).nodes) h43
            linarith
          have hp := hpair_le f1 f3 hne13
          linarith
        · have ht := htriple_le f1 f3 f4 hne13 (Ne.symm h41) (Ne.symm h43)
          linarith
    · have ht := htriple_le f1 f2 f3 hne12 hne13 h23
      linarith
  have hsorted : I.sortedReqs = [ρ₀, ρ₁, β₁, ρ₂, γ] := by
    have hlen : I.sortedReqs.length = 5 := by
      rw [I.length_sortedReqs]
      change reqs.card = 5
      have hnd : reqList.Nodup := by
        simp only [reqList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
          (intro h; have hd := congrArg Request.deadline h; simp [ρ₀, ρ₁, β₁, ρ₂, γ] at hd)
      rw [List.toFinset_card_of_nodup hnd]
      rfl
    have hdl_eq : I.sortedReqs.map Request.deadline = [2, 4, 6, 8, 10] := by
      have hpw : (I.sortedReqs.map Request.deadline).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact I.sortedReqs_pairwise_lt
      have hmem_iff : ∀ x : ℕ, x ∈ I.sortedReqs.map Request.deadline ↔
          x ∈ ([2, 4, 6, 8, 10] : List ℕ) := by
        intro x
        simp only [List.mem_map, I.mem_sortedReqs_iff]
        constructor
        · rintro ⟨ρ, hρ, rfl⟩
          simp only [I, reqs, reqList, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
            or_false] at hρ
          rcases hρ with rfl | rfl | rfl | rfl | rfl <;> simp [ρ₀, ρ₁, β₁, ρ₂, γ]
        · intro hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact ⟨ρ₀, List.mem_toFinset.mpr (by simp [reqList]), rfl⟩
          · exact ⟨ρ₁, List.mem_toFinset.mpr (by simp [reqList]), rfl⟩
          · exact ⟨β₁, List.mem_toFinset.mpr (by simp [reqList]), rfl⟩
          · exact ⟨ρ₂, List.mem_toFinset.mpr (by simp [reqList]), rfl⟩
          · exact ⟨γ, List.mem_toFinset.mpr (by simp [reqList]), rfl⟩
      have hlen_m : (I.sortedReqs.map Request.deadline).length = 5 := by simp [hlen]
      match hm : I.sortedReqs.map Request.deadline with
      | [a0, a1, a2, a3, a4] =>
        rw [hm] at hpw hmem_iff
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
        have ha0 := (hmem_iff a0).mp (by simp)
        have ha1 := (hmem_iff a1).mp (by simp)
        have ha2 := (hmem_iff a2).mp (by simp)
        have ha3 := (hmem_iff a3).mp (by simp)
        have ha4 := (hmem_iff a4).mp (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha0 ha1 ha2 ha3 ha4
        have h0 : a0 = 2 := by omega
        have h1 : a1 = 4 := by omega
        have h2 : a2 = 6 := by omega
        have h3 : a3 = 8 := by omega
        have h4 : a4 = 10 := by omega
        simp [h0, h1, h2, h3, h4]
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp [hm] at hlen_m
    apply List.ext_getElem (by simp [hlen])
    intro idx hi₁ hi₂
    have hidx5 : idx < 5 := by omega
    have hmem_idx : I.sortedReqs[idx]'hi₁ ∈ I.reqs :=
      I.mem_sortedReqs_iff.mp (List.getElem_mem hi₁)
    have hd_idx : (I.sortedReqs[idx]'hi₁).deadline =
        ([2, 4, 6, 8, 10] : List ℕ)[idx]'hidx5 := by
      have h := congrArg (fun l : List ℕ ↦ l[idx]?) hdl_eq
      rw [List.getElem?_map, List.getElem?_eq_getElem hi₁, Option.map_some,
        List.getElem?_eq_getElem (show idx < ([2, 4, 6, 8, 10] : List ℕ).length from hidx5)] at h
      exact Option.some.inj h
    have hreq_mem : ([ρ₀, ρ₁, β₁, ρ₂, γ] : List (Request (Fin 4) ℕ))[idx]'hi₂ ∈ I.reqs :=
      List.mem_toFinset.mpr (List.getElem_mem hi₂)
    have hreq_dl : (([ρ₀, ρ₁, β₁, ρ₂, γ] : List (Request (Fin 4) ℕ))[idx]'hi₂).deadline =
        ([2, 4, 6, 8, 10] : List ℕ)[idx]'hidx5 := by
      interval_cases idx <;> rfl
    exact I.eq_of_deadline_eq hmem_idx hreq_mem (hd_idx.trans hreq_dl.symm)
  let S₀ : Service T ℕ := ⟨{v0, v1, v2, v3}, hP3 ▸ T.isSubtree_pathTo v3, 2⟩
  let S₁ : Service T ℕ := ⟨{v0, v1}, hP1 ▸ T.isSubtree_pathTo v1, 4⟩
  let S₂ : Service T ℕ := ⟨{v0, v1, v2}, hP2 ▸ T.isSubtree_pathTo v2, 8⟩
  have hsched_eq : doubleSchedule I = [S₀, S₁, S₂] := by
    classical
    rw [doubleSchedule_eq_foldl, hsorted]
    simp only [List.foldl_cons, List.foldl_nil]
    have hstep0 : doubleStep I [] ρ₀ = [S₀] := by
      have hunsat : ¬ IsSatisfiedBySchedule ([] : Schedule I.tree ℕ) ρ₀ := by
        rw [isSatisfiedBySchedule_iff]; simp
      rcases doubleStep_of_not_satisfied (I := I) hunsat with ⟨s, hs_nodes, hs_time, hEq⟩
      rw [hEq, List.nil_append, List.cons.injEq]
      refine ⟨Service.ext ?_ hs_time, rfl⟩
      rw [hs_nodes, doubleActive_eq_filter, hsorted]
      have hfilt : (List.filter (fun x ↦
          decide (x.arrival ≤ ρ₀.deadline ∧ ¬ IsSatisfiedBySchedule ([] : Schedule I.tree ℕ) x))
          [ρ₀, ρ₁, β₁, ρ₂, γ]) = [ρ₀, γ] := by
        have hnot : ∀ x : Request (Fin 4) ℕ,
            ¬ IsSatisfiedBySchedule ([] : Schedule I.tree ℕ) x := by
          intro x; rw [isSatisfiedBySchedule_iff]; simp
        simp [ρ₀, ρ₁, β₁, ρ₂, γ, hnot]
      rw [hfilt]
      change doubleExtend T (2 * T.nodeSetCost (T.pathTo v1)) (T.pathTo v1) [ρ₀, γ] =
        {v0, v1, v2, v3}
      rw [doubleExtend_cons]
      have hv1_in : ρ₀.node ∈ T.pathTo v1 := T.self_mem_pathTo v1
      simp only [hv1_in, ↓reduceIte]
      rw [doubleExtend_cons]
      have hv3_not : γ.node ∉ ({v0, v1} : Finset (Fin 4)) := by decide
      have hP3' : T.pathTo γ.node = {v0, v1, v2, v3} := hP3
      have hunion : ({v0, v1} : Finset (Fin 4)) ∪ {v0, v1, v2, v3} = {v0, v1, v2, v3} := by
        decide
      have hnotgt : ¬ (100 : ℝ) > 2 * 98 := by norm_num
      rw [hP1, hP3', hunion, hcP1, hcP3]
      simp only [hv3_not, hnotgt, ↓reduceIte]
      rw [doubleExtend_nil]
    rw [hstep0]
    have hsat_S0 : ∀ x,
        IsSatisfiedBySchedule ([S₀] : Schedule I.tree ℕ) x ↔ x.IsSatisfiedBy S₀ := by
      intro x; simp [isSatisfiedBySchedule_iff]
    have hstep1 : doubleStep I [S₀] ρ₁ = [S₀, S₁] := by
      have hunsat : ¬ IsSatisfiedBySchedule ([S₀] : Schedule I.tree ℕ) ρ₁ := by
        rw [hsat_S0, Request.isSatisfiedBy_iff]; simp [S₀, ρ₁]
      rcases doubleStep_of_not_satisfied (I := I) hunsat with ⟨s, hs_nodes, hs_time, hEq⟩
      rw [hEq, List.cons_append, List.nil_append, List.cons.injEq, List.cons.injEq]
      refine ⟨rfl, Service.ext ?_ hs_time, rfl⟩
      rw [hs_nodes, doubleActive_eq_filter, hsorted]
      have hfilt : (List.filter (fun x ↦
          decide (x.arrival ≤ ρ₁.deadline ∧ ¬ IsSatisfiedBySchedule ([S₀] : Schedule I.tree ℕ) x))
          [ρ₀, ρ₁, β₁, ρ₂, γ]) = [ρ₁, β₁, ρ₂] := by
        have hsat_ρ0 : IsSatisfiedBySchedule ([S₀] : Schedule I.tree ℕ) ρ₀ := by
          rw [hsat_S0, Request.isSatisfiedBy_iff]
          exact ⟨by simp [S₀, ρ₀], by simp [S₀, ρ₀], by simp [S₀, ρ₀]⟩
        have hsat_γ : IsSatisfiedBySchedule ([S₀] : Schedule I.tree ℕ) γ := by
          rw [hsat_S0, Request.isSatisfiedBy_iff]
          exact ⟨by simp [S₀, γ], by simp [S₀, γ], by simp [S₀, γ]⟩
        have hunsat_β1 : ¬ IsSatisfiedBySchedule ([S₀] : Schedule I.tree ℕ) β₁ := by
          rw [hsat_S0, Request.isSatisfiedBy_iff]; simp [S₀, β₁]
        have hunsat_ρ2 : ¬ IsSatisfiedBySchedule ([S₀] : Schedule I.tree ℕ) ρ₂ := by
          rw [hsat_S0, Request.isSatisfiedBy_iff]; simp [S₀, ρ₂]
        simp [ρ₀, ρ₁, β₁, ρ₂, γ, hsat_ρ0, hsat_γ, hunsat, hunsat_β1, hunsat_ρ2]
      rw [hfilt]
      change doubleExtend T (2 * T.nodeSetCost (T.pathTo ρ₁.node)) (T.pathTo ρ₁.node)
        [ρ₁, β₁, ρ₂] = {v0, v1}
      rw [doubleExtend_cons]
      have hv0_in : ρ₁.node ∈ T.pathTo ρ₁.node := T.self_mem_pathTo _
      simp only [hv0_in, ↓reduceIte]
      rw [doubleExtend_cons]
      have hP0' : T.pathTo ρ₁.node = {v0} := hP0
      have hP1' : T.pathTo β₁.node = {v0, v1} := hP1
      have hP2' : T.pathTo ρ₂.node = {v0, v1, v2} := hP2
      have hv1_not : β₁.node ∉ ({v0} : Finset (Fin 4)) := by decide
      have hu1 : ({v0} : Finset (Fin 4)) ∪ {v0, v1} = {v0, v1} := by decide
      have hv2_not : ρ₂.node ∉ ({v0, v1} : Finset (Fin 4)) := by decide
      have hu2 : ({v0, v1} : Finset (Fin 4)) ∪ {v0, v1, v2} = {v0, v1, v2} := by decide
      have hnotgt1 : ¬ (98 : ℝ) > 2 * 49 := by norm_num
      have hgt2 : (99 : ℝ) > 2 * 49 := by norm_num
      rw [hP0', hP1', hu1, hcP0, hcP1]
      simp only [hv1_not, hnotgt1, ↓reduceIte]
      rw [doubleExtend_cons, hP2', hu2, hcP2]
      simp only [hv2_not, hgt2, ↓reduceIte]
    rw [hstep1]
    have hstep2 : doubleStep I [S₀, S₁] β₁ = [S₀, S₁] := by
      apply doubleStep_of_satisfied (I := I)
      rw [isSatisfiedBySchedule_iff]
      exact ⟨S₁, by simp, Request.isSatisfiedBy_iff.mpr
        ⟨by simp [S₁, β₁], by simp [S₁, β₁], by simp [S₁, β₁]⟩⟩
    rw [hstep2]
    have hstep3 : doubleStep I [S₀, S₁] ρ₂ = [S₀, S₁, S₂] := by
      have hunsat : ¬ IsSatisfiedBySchedule ([S₀, S₁] : Schedule I.tree ℕ) ρ₂ := by
        rw [isSatisfiedBySchedule_iff]
        rintro ⟨s, hs, hsat⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> rw [Request.isSatisfiedBy_iff] at hsat
        · simp [S₀, ρ₂] at hsat
        · simp [S₁, ρ₂, v0, v1, v2] at hsat
      rcases doubleStep_of_not_satisfied (I := I) hunsat with ⟨s, hs_nodes, hs_time, hEq⟩
      rw [hEq, List.cons_append, List.cons_append, List.nil_append, List.cons.injEq,
        List.cons.injEq, List.cons.injEq]
      refine ⟨rfl, rfl, Service.ext ?_ hs_time, rfl⟩
      rw [hs_nodes, doubleActive_eq_filter, hsorted]
      have hfilt : (List.filter (fun x ↦
          decide (x.arrival ≤ ρ₂.deadline ∧
            ¬ IsSatisfiedBySchedule ([S₀, S₁] : Schedule I.tree ℕ) x))
          [ρ₀, ρ₁, β₁, ρ₂, γ]) = [ρ₂] := by
        have hsat_ρ0 : IsSatisfiedBySchedule ([S₀, S₁] : Schedule I.tree ℕ) ρ₀ :=
          isSatisfiedBySchedule_iff.mpr ⟨S₀, by simp,
            Request.isSatisfiedBy_iff.mpr ⟨by simp [S₀, ρ₀], by simp [S₀, ρ₀], by simp [S₀, ρ₀]⟩⟩
        have hsat_ρ1 : IsSatisfiedBySchedule ([S₀, S₁] : Schedule I.tree ℕ) ρ₁ :=
          isSatisfiedBySchedule_iff.mpr ⟨S₁, by simp,
            Request.isSatisfiedBy_iff.mpr ⟨by simp [S₁, ρ₁], by simp [S₁, ρ₁], by simp [S₁, ρ₁]⟩⟩
        have hsat_β1 : IsSatisfiedBySchedule ([S₀, S₁] : Schedule I.tree ℕ) β₁ :=
          isSatisfiedBySchedule_iff.mpr ⟨S₁, by simp,
            Request.isSatisfiedBy_iff.mpr ⟨by simp [S₁, β₁], by simp [S₁, β₁], by simp [S₁, β₁]⟩⟩
        have hsat_γ : IsSatisfiedBySchedule ([S₀, S₁] : Schedule I.tree ℕ) γ :=
          isSatisfiedBySchedule_iff.mpr ⟨S₀, by simp,
            Request.isSatisfiedBy_iff.mpr ⟨by simp [S₀, γ], by simp [S₀, γ], by simp [S₀, γ]⟩⟩
        simp [ρ₀, ρ₁, β₁, ρ₂, γ, hsat_ρ0, hsat_ρ1, hsat_β1, hsat_γ, hunsat]
      rw [hfilt]
      change doubleExtend T (2 * T.nodeSetCost (T.pathTo ρ₂.node)) (T.pathTo ρ₂.node) [ρ₂] =
        {v0, v1, v2}
      rw [doubleExtend_cons]
      have hv2_in : ρ₂.node ∈ T.pathTo ρ₂.node := T.self_mem_pathTo _
      simp only [hv2_in, ↓reduceIte]
      rw [doubleExtend_nil]
      exact hP2
    rw [hstep3]
    apply doubleStep_of_satisfied (I := I)
    exact isSatisfiedBySchedule_iff.mpr ⟨S₀, by simp,
      Request.isSatisfiedBy_iff.mpr ⟨by simp [S₀, γ], by simp [S₀, γ], by simp [S₀, γ]⟩⟩
  have hlen3 : (doubleSchedule I).length = 3 := by rw [hsched_eq]; rfl
  let i₁ : Fin (doubleSchedule I).length := ⟨1, by omega⟩
  let i₂ : Fin (doubleSchedule I).length := ⟨2, by omega⟩
  have hget1 : (doubleSchedule I)[i₁] = S₁ := by
    simp only [i₁]
    have h := congrArg (fun l : Schedule T ℕ ↦ l[1]?) hsched_eq
    simp only [List.getElem?_eq_getElem (by omega : 1 < (doubleSchedule I).length),
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  have hget2 : (doubleSchedule I)[i₂] = S₂ := by
    simp only [i₂]
    have h := congrArg (fun l : Schedule T ℕ ↦ l[2]?) hsched_eq
    simp only [List.getElem?_eq_getElem (by omega : 2 < (doubleSchedule I).length),
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  refine ⟨I, opt, O₂, ρ₁, ρ₂, i₁, i₂, hpath, hdepth, hopt_opt, ?_, ?_, by simp [ρ₁, ρ₂], ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [opt, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨ρ₀, List.mem_toFinset.mpr (by simp [reqList]), rfl⟩
    · exact ⟨ρ₁, List.mem_toFinset.mpr (by simp [reqList]), rfl⟩
  · simp [opt]
  · exact Request.isSatisfiedBy_iff.mpr ⟨by simp [O₂, ρ₁], by simp [O₂, ρ₁], by simp [O₂, ρ₁]⟩
  · exact Request.isSatisfiedBy_iff.mpr ⟨by simp [O₂, ρ₂], by simp [O₂, ρ₂], by simp [O₂, ρ₂]⟩
  · exact triggersDouble_iff.mpr ⟨List.mem_toFinset.mpr (by simp [reqList]), by rw [hget1]⟩
  · exact triggersDouble_iff.mpr ⟨List.mem_toFinset.mpr (by simp [reqList]), by rw [hget2]⟩
  · rw [hget1]
    change T.nodeSetCost {v0, v1} < T.nodeSetCost {v0, v1, v2, v3}
    linarith [hcP1, hcP3]
  · rw [hget2]
    change T.nodeSetCost {v0, v1, v2} < T.nodeSetCost {v0, v1, v2, v3}
    linarith [hcP2, hcP3]
  · rw [hget1, hget2]
    change ¬ (T.nodeSetCost {v0, v1} + T.nodeSetCost {v0, v1, v2} <
      (2 - (2 : ℝ) ^ (-(2 : ℤ))) * T.nodeSetCost {v0, v1, v2, v3})
    rw [hcP1, hcP2, hcP3]
    norm_num

end Papers.arxiv_2108_04422
