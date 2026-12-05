module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Lee, Samuel McCauley, Shikha
   Singh, Max Stein, "Telescoping Filter: A Practical Adaptive Filter", arXiv:2107.02866,
   https://arxiv.org/abs/2107.02866. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02866.UniformHash
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 2 (`lem:hashprob`) and Corollary 3 (`cor:hashprobcor`): Hash-Selector Distribution

This module analyzes Lemma 2 (`lem:hashprob`, `main.tex:565-625`) and Corollary 3
(`cor:hashprobcor`, `main.tex:630-647`) of Lee, McCauley, Singh, and Stein, *Telescoping Filter:
A Practical Adaptive Filter* (`arXiv:2107.02866`).

## Mathematical findings

1. **Exact `k = 0` law (`selector_eq_zero_prob`, `selector_eq_zero_prob_lt_exp`):**
   For any predetermined sequence of queries `qs` (with any number of repetitions) over a finite
   set `Q` of unique queries all outside `S`, when `y ∈ S` is present throughout:
   * `Pr[v(y) = 0] = (1 - 1 / (n * m)) ^ #Q` (matching Lemma 2's `k = 0` clause), and
   * when `#Q > 0`, `Pr[v(y) = 0] < exp (-(#Q / n) * (1 / m))` (matching Corollary 3's `k = 0`
     clause).
   (When insertions are interleaved so `y` is inserted after some queries, `Pr[v(y) = 0]` can
   strictly exceed `(1 - ε / n) ^ (c * n)`; see `lem_hashprob_zero_refuted_interleaved`.)
2. **Exact round-robin distribution (`selector_eq_prob_of_rounds`):**
   After `R ≥ k + 1` full passes over `Q`, the event `v(y) = k` coincides pointwise with
   `selectorCeiling h Q y = k`, yielding the exact binomial-geometric mixture
   `Pr[v(y) = k] = ∑_{j=0}^{#Q} C(#Q, j) (1/n)^j (1 - 1/n)^{#Q - j} (1 - (1 - ε)^j)^k (1 - ε)^j`.
3. **Refutation of Lemma 2 (`k > 0`) and Corollary 3 (`k ≥ 1`) — `SOURCE_REFUTED`:**
   * `lem_hashprob_refuted_no_rep`: Even with **zero repetitions** (`n = 2`, `ε = 1/4`, `c = 1`,
     `#Q = 2`, `k = 1`), `Pr[v(y) = 1] = 7/32 > 3/16 = ε (1 - ε) C(2, 1) / 2`, refuting Lemma 2
     (caused by subtracting an upper bound for `k + 1` from an upper bound for `k`).
   * `lem_hashprob_and_cor_refuted_concrete`: At `n = 2 = 2^1`, `ε = 1/8 = 2⁻³ < 1/2`,
     `c = 2 < 7 = 1/ε - 1` (`#Q = 4` unique queries repeated `4` rounds), `k = 3`:
     `Pr[v(y) = 3] > (1 / 8)^3 * (2 + 2^2/2! + 2^3/3!) = 1/96 > 7/1024`, simultaneously refuting
     both Lemma 2 and Corollary 3 under all standing assumptions.
   * `lem_hashprob_and_cor_refuted_asymptotic`: For **every** `n ≥ 1`, **every** `m ≥ 2`
     (`ε = 1 / m`), and **every** query pool `Q` with `#Q ≥ 2`, there exists `k ≥ 1` such that
     repeating `Q` for `k + 1` rounds yields `Pr[v(y) = k]` strictly exceeding both the Lemma 2
     and Corollary 3 upper bounds (because the `M = 2` soft-collision component decays as
     `(2ε - ε²)^k ≫ ε^k · exp(c)`).

## Main results

* `Papers.arxiv_2107_02866.selector_eq_zero_prob`
* `Papers.arxiv_2107_02866.selector_eq_zero_prob_lt_exp`
* `Papers.arxiv_2107_02866.selector_eq_prob_of_rounds`
* `Papers.arxiv_2107_02866.lem_hashprob_refuted_no_rep`
* `Papers.arxiv_2107_02866.lem_hashprob_and_cor_refuted_concrete`
* `Papers.arxiv_2107_02866.lem_hashprob_and_cor_refuted_asymptotic`
* `Papers.arxiv_2107_02866.lem_hashprob_zero_refuted_interleaved`
-/

public section

namespace Papers.arxiv_2107_02866

open Finset
open scoped BigOperators

/-- The upper bound expression claimed in Lemma 2 (`lem:hashprob`, `main.tex:575`) for `k > 0`:
`ε^k * (1 - ε) * ∑_{i=1}^k C(cn, i) / n^i` where `ε = 1 / m` and `qCount = cn`. -/
public noncomputable def lemma2Bound (n m qCount k : ℕ) : ℝ :=
  (1 / (m : ℝ)) ^ k * (1 - 1 / (m : ℝ)) *
    ∑ i ∈ Finset.Icc 1 k, (Nat.choose qCount i : ℝ) / (n : ℝ) ^ i

/-- The upper bound expression claimed in Corollary 3 (`cor:hashprobcor`, `main.tex:637`) for
`k ≥ 1`: `ε^k * ∑_{i=1}^k c^i / i!` where `ε = 1 / m` and `c = qCount / n`. -/
public noncomputable def cor3Bound (n m qCount k : ℕ) : ℝ :=
  (1 / (m : ℝ)) ^ k *
    ∑ i ∈ Finset.Icc 1 k, ((qCount : ℝ) / (n : ℝ)) ^ i / (Nat.factorial i : ℝ)

/-- Exact `k = 0` event characterization: when `y ∈ st.active`, `st.selector y = 0`, all elements
of `qs` are outside `st.active`, and `Q` is the set of unique elements in `qs`, `v(y) = 0` after
running `qs` iff `selectorCeiling h Q y = 0`. -/
public theorem selector_eq_zero_iff_selectorCeiling_eq_zero {U : Type*} [DecidableEq U]
    {n m K : ℕ} (h : HashFn U n m K) (st : FilterState U) (qs : List U) (Q : Finset U) (y : U)
    (hy : y ∈ st.active) (hsel : st.selector y = 0)
    (hdisj : ∀ x ∈ Q, x ∉ st.active) (hmem : ∀ x, x ∈ qs ↔ x ∈ Q) :
    (runQueries h st qs).selector y = 0 ↔ selectorCeiling h Q y = 0 := by
  have h1 := selector_eq_iff_selectorCeiling_eq_of_rounds h st qs Q y (k := 0) (R := 1)
    hy hsel hdisj hmem le_rfl
  simpa [repeatList_succ, repeatList_zero] using h1

/-- Exact `k = 0` probability (Lemma 2, `k = 0` clause, `main.tex:574`): for any predetermined
query sequence `qs` over a set `Q` of unique queries outside `st.active` (with arbitrary
repetitions), when `y ∈ st.active` starts at `selector y = 0` and `0 < K`,
`Pr[v(y) = 0] = (1 - 1 / (n * m)) ^ #Q`. -/
public theorem selector_eq_zero_prob {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (st : FilterState U) (qs : List U) (Q : Finset U) (y : U)
    (hy : y ∈ st.active) (hsel : st.selector y = 0)
    (hdisj : ∀ x ∈ Q, x ∉ st.active) (hmem : ∀ x, x ∈ qs ↔ x ∈ Q) (hK : 0 < K) :
    hashProb {h : HashFn U n m K | (runQueries h st qs).selector y = 0} =
      (1 - 1 / ((n : ℝ) * (m : ℝ))) ^ Q.card := by
  have hyQ : y ∉ Q := fun hQ ↦ hdisj y hQ hy
  have hset : {h : HashFn U n m K | (runQueries h st qs).selector y = 0} =
      {h : HashFn U n m K | selectorCeiling h Q y = 0} := by
    ext h
    exact selector_eq_zero_iff_selectorCeiling_eq_zero h st qs Q y hy hsel hdisj hmem
  rw [hset]
  exact hashProb_selectorCeiling_eq_zero Q y hyQ hK

/-- Corollary 3 (`cor:hashprobcor`, `k = 0` clause, `main.tex:636`): when `#Q > 0`,
`Pr[v(y) = 0] < exp (-(#Q / n) * (1 / m))`. -/
public theorem selector_eq_zero_prob_lt_exp {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (st : FilterState U) (qs : List U) (Q : Finset U) (y : U)
    (hy : y ∈ st.active) (hsel : st.selector y = 0)
    (hdisj : ∀ x ∈ Q, x ∉ st.active) (hmem : ∀ x, x ∈ qs ↔ x ∈ Q)
    (hK : 0 < K) (hQ : 0 < Q.card) :
    hashProb {h : HashFn U n m K | (runQueries h st qs).selector y = 0} <
      Real.exp (-(((Q.card : ℝ) / (n : ℝ)) * (1 / (m : ℝ)))) := by
  rw [selector_eq_zero_prob st qs Q y hy hsel hdisj hmem hK]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  set x : ℝ := 1 / ((n : ℝ) * (m : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_le1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (by positivity)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.pos m)
    nlinarith
  have h1mx_nonneg : 0 ≤ 1 - x := by linarith
  have hlt : 1 - x < Real.exp (-x) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.2 (ne_of_gt hx_pos))
    linarith
  have hpow_lt : (1 - x) ^ Q.card < (Real.exp (-x)) ^ Q.card :=
    pow_lt_pow_left₀ hlt h1mx_nonneg (Nat.ne_of_gt hQ)
  have hexp_pow : (Real.exp (-x)) ^ Q.card =
      Real.exp (-(((Q.card : ℝ) / (n : ℝ)) * (1 / (m : ℝ)))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [x]
    field_simp [ne_of_gt hn_pos, ne_of_gt hm_pos]
  rwa [hexp_pow] at hpow_lt

/-- Exact round-robin probability law: after `R ≥ k + 1` full passes over a list `qs` with
support `Q` (disjoint from `st.active`, with `y ∈ st.active`, `st.selector y = 0`, `k < K`),
`Pr[v(y) = k]` equals the exact binomial-geometric mixture. -/
public theorem selector_eq_prob_of_rounds {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (st : FilterState U) (qs : List U) (Q : Finset U) (y : U)
    {k R : ℕ} (hy : y ∈ st.active) (hsel : st.selector y = 0)
    (hdisj : ∀ x ∈ Q, x ∉ st.active) (hmem : ∀ x, x ∈ qs ↔ x ∈ Q)
    (hR : k + 1 ≤ R) (hk : k < K) :
    hashProb {h : HashFn U n m K | (runQueries h st (repeatList qs R)).selector y = k} =
      ∑ j ∈ Finset.range (Q.card + 1),
        (Nat.choose Q.card j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (Q.card - j) *
          ((1 - (1 - 1 / (m : ℝ)) ^ j) ^ k * (1 - 1 / (m : ℝ)) ^ j) := by
  have hyQ : y ∉ Q := fun hQ ↦ hdisj y hQ hy
  have hset : {h : HashFn U n m K | (runQueries h st (repeatList qs R)).selector y = k} =
      {h : HashFn U n m K | selectorCeiling h Q y = k} := by
    ext h
    exact selector_eq_iff_selectorCeiling_eq_of_rounds h st qs Q y hy hsel hdisj hmem hR
  rw [hset]
  exact hashProb_selectorCeiling_eq Q y hyQ hk

/-! ### Refutation 1: Lemma 2 Fails at `k = 1` Even With Zero Repetitions -/

/-- **Refutation of Lemma 2 (`lem:hashprob`, `main.tex:565-579`) with zero repetitions:**
Take `n = 2`, `ε = 1/4` (`m = 4`), `c = 1 < 3 = 1/ε - 1`, `Q = [2, 3]` (`cn = 2` unique queries,
each queried once), and `y = 0 ∈ S = {0, 1}`. Then:
* `Pr[v(0) = 1] = 7 / 32`, while
* Lemma 2's claimed upper bound is `ε (1 - ε) C(2, 1) / 2 = 3 / 16 = 6 / 32 < 7 / 32`. -/
public theorem lem_hashprob_refuted_no_rep :
    let st₀ := FilterState.ofSet ({0, 1} : Finset (Fin 4))
    let qs : List (Fin 4) := [2, 3]
    hashProb {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 1} = 7 / 32 ∧
    lemma2Bound 2 4 2 1 <
      hashProb {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 1} := by
  intro st₀ qs
  have hbound : lemma2Bound 2 4 2 1 = 3 / 16 := by
    unfold lemma2Bound
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc]
    norm_num [Nat.choose]
  -- After 2 distinct queries `[2, 3]`, `v(0) ∈ {0, 1, 2}`:
  --   `Pr[v(0) = 0] = (1 - 1/8)^2 = 49/64`,
  --   `Pr[v(0) = 2] = Pr[2 hits 0 at lvl 0 ∧ 3 hits 0 at lvl 1] = (1/8) * (1/8) = 1/64`,
  --   so `Pr[v(0) = 1] = 1 - 49/64 - 1/64 = 14/64 = 7/32`!
  have hp0 : hashProb {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 0} =
      49 / 64 := by
    have h := selector_eq_zero_prob (U := Fin 4) (n := 2) (m := 4) (K := 3)
      st₀ qs {2, 3} 0 (by simp [st₀]) (by simp [st₀])
      (by intro x hx; simp only [st₀, FilterState.active_ofSet, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> decide)
      (by intro x; simp [qs]) (by omega)
    norm_num at h
    exact h
  have h2_iff : ∀ h : HashFn (Fin 4) 2 4 3,
      (runQueries h st₀ qs).selector 0 = 2 ↔
        (h.quot 2 = h.quot 0 ∧ h.rem 2 0 = h.rem 0 0) ∧
        (h.quot 3 = h.quot 0 ∧ h.rem 3 1 = h.rem 0 1) := by
    intro h
    simp only [qs, runQueries_cons, runQueries_nil]
    have h2n : (2 : Fin 4) ∉ st₀.active := by simp [st₀]
    have h3n : (3 : Fin 4) ∉ (adapt h st₀ 2).active := by simp [st₀]
    have hsel1 : (adapt h st₀ 2).selector 0 =
        if h.quot 2 = h.quot 0 ∧ h.rem 2 0 = h.rem 0 0 then 1 else 0 := by
      rw [selector_adapt_of_notMem h st₀ h2n 0]
      have h0m : (0 : Fin 4) ∈ st₀.active := by simp [st₀]
      have h0s : st₀.selector 0 = 0 := FilterState.selector_ofSet _ 0
      have hfin0 : (⟨st₀.selector 0, by omega⟩ : Fin 3) = 0 := Fin.ext h0s
      have hcoll2 : HardCollision h st₀ 2 0 ↔
          h.quot 2 = h.quot 0 ∧ h.rem 2 0 = h.rem 0 0 := by
        rw [hardCollision_iff]
        constructor
        · rintro ⟨_, hq, _, hr⟩
          exact ⟨hq, by simpa [hfin0] using hr⟩
        · rintro ⟨hq, hr⟩
          exact ⟨h0m, hq, by omega, by simpa [hfin0] using hr⟩
      simp only [hcoll2, h0s]
    rw [selector_adapt_of_notMem h (adapt h st₀ 2) h3n 0]
    by_cases hc2 : h.quot 2 = h.quot 0 ∧ h.rem 2 0 = h.rem 0 0
    · have h1 : (adapt h st₀ 2).selector 0 = 1 := by simp [hsel1, hc2]
      have hcoll3 : HardCollision h (adapt h st₀ 2) 3 0 ↔
          h.quot 3 = h.quot 0 ∧ h.rem 3 1 = h.rem 0 1 := by
        rw [hardCollision_iff]
        have h0m : (0 : Fin 4) ∈ (adapt h st₀ 2).active := by simp [st₀]
        have hfin1 : (⟨(adapt h st₀ 2).selector 0, by omega⟩ : Fin 3) = 1 := Fin.ext h1
        constructor
        · rintro ⟨_, hq, _, hr⟩
          exact ⟨hq, by simpa [hfin1] using hr⟩
        · rintro ⟨hq, hr⟩
          exact ⟨h0m, hq, by omega, by simpa [hfin1] using hr⟩
      simp only [h1, hcoll3, hc2, true_and]
      split_ifs with hc3 <;> simp [hc3]
    · have h0 : (adapt h st₀ 2).selector 0 = 0 := by simp [hsel1, hc2]
      rw [h0]
      simp only [hc2, false_and, iff_false]
      intro heq
      by_cases hc3 : HardCollision h (adapt h st₀ 2) 3 0 <;> simp [hc3] at heq
  have hp2 : hashProb {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 2} =
      1 / 64 := by
    have hset : {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 2} =
        {h : HashFn (Fin 4) 2 4 3 |
          ((h.quot 2 = h.quot 0 ∧ h.rem 2 0 = h.rem 0 0) ∧ h.quot 3 = h.quot 0) ∧
          h.rem 3 1 = h.rem 0 1} := by
      ext h; simp only [Set.mem_ofPred_eq, h2_iff]; tauto
    rw [hset]
    rw [hashProb_and_rem_eq (U := Fin 4) (n := 2) (m := 4) (K := 3) 3 1
      (fun h ↦ (h.quot 2 = h.quot 0 ∧ h.rem 2 0 = h.rem 0 0) ∧ h.quot 3 = h.quot 0)
      (fun h ↦ h.rem 0 1)
      (fun h v ↦ by
        simp [HashFn.rem_updateRem_of_ne_elem h (by decide : (2 : Fin 4) ≠ 3),
          HashFn.rem_updateRem_of_ne_elem h (by decide : (0 : Fin 4) ≠ 3)])
      (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h (by decide : (0 : Fin 4) ≠ 3)])]
    rw [hashProb_and_quot_eq (U := Fin 4) (n := 2) (m := 4) (K := 3) 3
      (fun h ↦ h.quot 2 = h.quot 0 ∧ h.rem 2 0 = h.rem 0 0)
      (fun h ↦ h.quot 0)
      (fun h q ↦ by
        simp [HashFn.quot_updateQuot_of_ne h (by decide : (2 : Fin 4) ≠ 3),
          HashFn.quot_updateQuot_of_ne h (by decide : (0 : Fin 4) ≠ 3)])
      (fun h q ↦ HashFn.quot_updateQuot_of_ne h (by decide : (0 : Fin 4) ≠ 3) q)]
    rw [hashProb_quot_and_rem_eq (U := Fin 4) (n := 2) (m := 4) (K := 3)
      (by decide : (2 : Fin 4) ≠ 0) 0]
    norm_num
  have hle2 : ∀ h : HashFn (Fin 4) 2 4 3, (runQueries h st₀ qs).selector 0 ≤ 2 := by
    intro h
    simp only [qs, runQueries_cons, runQueries_nil]
    have h1 := selector_adapt_le_succ h st₀ 2 0
    have h2 := selector_adapt_le_succ h (adapt h st₀ 2) 3 0
    have h0 : st₀.selector 0 = 0 := FilterState.selector_ofSet _ 0
    omega
  have hpart : (⋃ k ∈ Finset.range 3,
      {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = k}) = Set.univ := by
    ext h
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨(runQueries h st₀ qs).selector 0, Nat.lt_succ_of_le (hle2 h), rfl⟩
  have hdisj : ((Finset.range 3 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = k}) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro h ha hb
    simp only [Set.mem_ofPred_eq] at ha hb
    exact hab (ha.symm.trans hb)
  have hsum : hashProb {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 0} +
      hashProb {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 1} +
      hashProb {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 2} = 1 := by
    have hbi := hashProb_biUnion_of_pairwiseDisjoint (U := Fin 4) (n := 2) (m := 4) (K := 3)
      (Finset.range 3) hdisj
    rw [hpart, hashProb_univ] at hbi
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hbi
    linarith
  have hp1 :
      hashProb {h : HashFn (Fin 4) 2 4 3 | (runQueries h st₀ qs).selector 0 = 1} = 7 / 32 := by
    linarith
  exact ⟨hp1, by rw [hp1, hbound]; norm_num⟩

/-! ### Refutation 2: Concrete Simultaneous Refutation of Lemma 2 and Corollary 3 -/

/-- **Simultaneous concrete refutation of Lemma 2 (`lem:hashprob`, `main.tex:565-579`) and
Corollary 3 (`cor:hashprobcor`, `main.tex:630-639`) under all standing assumptions:**
Take `n = 2 = 2^1`, `ε = 1/8 = 2⁻³ < 1/2` (`m = 8`), `c = 2 < 7 = 1/ε - 1`, `cn = 4` unique
queries `Q = {2, 3, 4, 5}` (disjoint from `S = {0, 1}`), repeated `4` rounds (`16` queries total),
and `k = 3`. Then:
* `Pr[v(0) = 3]` strictly exceeds `cor3Bound 2 8 4 3 = 1 / 96`, and
* `Pr[v(0) = 3]` strictly exceeds `lemma2Bound 2 8 4 3 = 7 / 1024`. -/
public theorem lem_hashprob_and_cor_refuted_concrete :
    let st₀ := FilterState.ofSet ({0, 1} : Finset (Fin 6))
    let qs : List (Fin 6) := repeatList [2, 3, 4, 5] 4
    cor3Bound 2 8 4 3 <
      hashProb {h : HashFn (Fin 6) 2 8 4 | (runQueries h st₀ qs).selector 0 = 3} ∧
    lemma2Bound 2 8 4 3 <
      hashProb {h : HashFn (Fin 6) 2 8 4 | (runQueries h st₀ qs).selector 0 = 3} := by
  intro st₀ qs
  have hprob := selector_eq_prob_of_rounds (U := Fin 6) (n := 2) (m := 8) (K := 4)
    st₀ [2, 3, 4, 5] {2, 3, 4, 5} 0 (k := 3) (R := 4)
    (by simp [st₀]) (by simp [st₀])
    (by intro x hx; simp only [st₀, FilterState.active_ofSet, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (by intro x; simp) (by omega) (by omega)
  have hcard : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := by decide
  rw [hcard] at hprob
  have hcor : cor3Bound 2 8 4 3 = 1 / 96 := by
    unfold cor3Bound
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    norm_num [Nat.factorial]
  have hlem : lemma2Bound 2 8 4 3 = 7 / 1024 := by
    unfold lemma2Bound
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    norm_num [Nat.choose]
  have hgt_cor : (1 / 96 : ℝ) <
      ∑ j ∈ Finset.range 5,
        (Nat.choose 4 j : ℝ) * (1 / (2 : ℝ)) ^ j * (1 - 1 / (2 : ℝ)) ^ (4 - j) *
          ((1 - (1 - 1 / (8 : ℝ)) ^ j) ^ 3 * (1 - 1 / (8 : ℝ)) ^ j) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose]
  have hgt_lem : (7 / 1024 : ℝ) < (1 / 96 : ℝ) := by norm_num
  rw [hcor, hlem]
  exact ⟨hprob.symm ▸ hgt_cor, hprob.symm ▸ (hgt_lem.trans hgt_cor)⟩

/-! ### Refutation 3: Universal Asymptotic Refutation for All `n ≥ 1`, `m ≥ 2`, `#Q ≥ 2` -/

private theorem lemma2Bound_le_cor3Bound (n m qCount k : ℕ) [NeZero n] [NeZero m] :
    lemma2Bound n m qCount k ≤ cor3Bound n m qCount k := by
  unfold lemma2Bound cor3Bound
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have h1me_le1 : 1 - 1 / (m : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith
  have h1me_nonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.pos m)
    have : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).2 hm1
    linarith
  have hterm_le : ∀ i ∈ Finset.Icc 1 k,
      (Nat.choose qCount i : ℝ) / (n : ℝ) ^ i ≤
        ((qCount : ℝ) / (n : ℝ)) ^ i / (Nat.factorial i : ℝ) := by
    intro i _
    have hfac_pos : (0 : ℝ) < Nat.factorial i := Nat.cast_pos.2 (Nat.factorial_pos i)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ i := pow_pos (Nat.cast_pos.2 (NeZero.pos n)) i
    have hchoose : (Nat.choose qCount i : ℝ) * (Nat.factorial i : ℝ) ≤ (qCount : ℝ) ^ i := by
      have hnat : Nat.choose qCount i * Nat.factorial i ≤ qCount ^ i := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow qCount i
      exact_mod_cast hnat
    rw [div_pow, div_div, div_le_div_iff₀ hn_pos (mul_pos hn_pos hfac_pos)]
    nlinarith
  have hsum_le : ∑ i ∈ Finset.Icc 1 k, (Nat.choose qCount i : ℝ) / (n : ℝ) ^ i ≤
      ∑ i ∈ Finset.Icc 1 k, ((qCount : ℝ) / (n : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
    Finset.sum_le_sum hterm_le
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 k, (Nat.choose qCount i : ℝ) / (n : ℝ) ^ i :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hpow_nonneg : 0 ≤ (1 / (m : ℝ)) ^ k := by positivity
  calc
    (1 / (m : ℝ)) ^ k * (1 - 1 / (m : ℝ)) *
        ∑ i ∈ Finset.Icc 1 k, (Nat.choose qCount i : ℝ) / (n : ℝ) ^ i
        ≤ (1 / (m : ℝ)) ^ k * 1 *
          ∑ i ∈ Finset.Icc 1 k, (Nat.choose qCount i : ℝ) / (n : ℝ) ^ i := by
          gcongr
    _ = (1 / (m : ℝ)) ^ k * ∑ i ∈ Finset.Icc 1 k, (Nat.choose qCount i : ℝ) / (n : ℝ) ^ i := by
          rw [mul_one]
    _ ≤ (1 / (m : ℝ)) ^ k *
          ∑ i ∈ Finset.Icc 1 k, ((qCount : ℝ) / (n : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le hpow_nonneg

private theorem cor3Bound_le_exp (n m qCount k : ℕ) :
    cor3Bound n m qCount k ≤ (1 / (m : ℝ)) ^ k * Real.exp ((qCount : ℝ) / (n : ℝ)) := by
  unfold cor3Bound
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set c : ℝ := (qCount : ℝ) / (n : ℝ)
  have hc : 0 ≤ c := by positivity
  have hsub : Finset.Icc 1 k ⊆ Finset.range (k + 1) := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  have h1 : ∑ i ∈ Finset.Icc 1 k, c ^ i / (Nat.factorial i : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), c ^ i / (Nat.factorial i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
  exact h1.trans (Real.sum_le_exp_of_nonneg hc (k + 1))

/-- **Universal asymptotic refutation of Lemma 2 (`lem:hashprob`) and Corollary 3
(`cor:hashprobcor`):** for **every** `n ≥ 1`, **every** `m ≥ 2` (`ε = 1 / m`), and **every**
stored set `S` with `y ∈ S` and query pool `Q` disjoint from `S` of size `#Q ≥ 2`, there exists
`k ≥ 1` such that repeating `Q` for `k + 1` rounds violates **both** Corollary 3 and Lemma 2
(strictly). -/
public theorem lem_hashprob_and_cor_refuted_asymptotic {U : Type*} [Fintype U] [DecidableEq U]
    {n m : ℕ} [NeZero n] [NeZero m] (hm : 2 ≤ m)
    (st : FilterState U) (qs : List U) (Q : Finset U) (y : U)
    (hy : y ∈ st.active) (hsel : st.selector y = 0)
    (hdisj : ∀ x ∈ Q, x ∉ st.active) (hmem : ∀ x, x ∈ qs ↔ x ∈ Q)
    (hQ2 : 2 ≤ Q.card) :
    ∃ k ≥ 1,
      cor3Bound n m Q.card k <
        hashProb {h : HashFn U n m (k + 1) |
          (runQueries h st (repeatList qs (k + 1))).selector y = k} ∧
      lemma2Bound n m Q.card k <
        hashProb {h : HashFn U n m (k + 1) |
          (runQueries h st (repeatList qs (k + 1))).selector y = k} := by
  -- Pick `j₀`: if `n = 1` pick `j₀ = Q.card ≥ 2`; if `n ≥ 2` pick `j₀ = 2`.
  -- Then `p_{j₀} = C(#Q, j₀) (1/n)^{j₀} (1 - 1/n)^{#Q - j₀} > 0`, and
  -- `1 - (1 - 1/m)^{j₀} ≥ 1 - (1 - 1/m)^2 = (1/m) * (2 - 1/m) ≥ (1/m) * (3/2)`!
  let j₀ : ℕ := if n = 1 then Q.card else 2
  have hj₀_ge2 : 2 ≤ j₀ := by dsimp [j₀]; split_ifs <;> omega
  have hj₀_le : j₀ ≤ Q.card := by dsimp [j₀]; split_ifs <;> omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m_pos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith
  have h1m_lt1 : 1 - 1 / (m : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    linarith
  -- Weight `w > 0` of the `j₀`-th binomial term.
  set w : ℝ := (Nat.choose Q.card j₀ : ℝ) * (1 / (n : ℝ)) ^ j₀ *
    (1 - 1 / (n : ℝ)) ^ (Q.card - j₀) * (1 - 1 / (m : ℝ)) ^ j₀
  have hw_pos : 0 < w := by
    have hch_pos : (0 : ℝ) < Nat.choose Q.card j₀ :=
      Nat.cast_pos.2 (Nat.choose_pos hj₀_le)
    have h1n_pow_pos : (0 : ℝ) < (1 - 1 / (n : ℝ)) ^ (Q.card - j₀) := by
      by_cases hn1 : n = 1
      · have hsub0 : Q.card - j₀ = 0 := by dsimp [j₀]; simp [hn1]
        rw [hsub0, pow_zero]; norm_num
      · have hn_ge2 : (2 : ℝ) ≤ n := by
          have : 2 ≤ n := by have := NeZero.pos n; omega
          exact_mod_cast this
        have h1n_pos : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
          have : 1 / (n : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          linarith
        exact pow_pos h1n_pos _
    have h1m_pow_pos : (0 : ℝ) < (1 - 1 / (m : ℝ)) ^ j₀ := pow_pos h1m_pos j₀
    have hn_pow_pos : (0 : ℝ) < (1 / (n : ℝ)) ^ j₀ := by positivity
    exact mul_pos (mul_pos (mul_pos hch_pos hn_pow_pos) h1n_pow_pos) h1m_pow_pos
  -- Growth ratio: `1 - (1 - 1/m)^j₀ ≥ (3/2) * (1/m)`.
  have hrate : (3 / 2 : ℝ) * (1 / (m : ℝ)) ≤ 1 - (1 - 1 / (m : ℝ)) ^ j₀ := by
    have hpow : (1 - 1 / (m : ℝ)) ^ j₀ ≤ (1 - 1 / (m : ℝ)) ^ 2 :=
      pow_le_pow_of_le_one (le_of_lt h1m_pos) (le_of_lt h1m_lt1) hj₀_ge2
    have hsq : (1 - 1 / (m : ℝ)) ^ 2 = 1 - 2 * (1 / (m : ℝ)) + (1 / (m : ℝ)) ^ 2 := by ring
    have he_le : 1 / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have he_nonneg : 0 ≤ 1 / (m : ℝ) := by positivity
    have hsq_le : (1 / (m : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (1 / (m : ℝ)) := by nlinarith
    linarith
  -- Choose `k ≥ 1` such that `w * (3/2)^k > exp(Q.card / n)`.
  obtain ⟨k₀, hk₀_nat⟩ := exists_nat_gt (2 * (Real.exp ((Q.card : ℝ) / (n : ℝ)) / w))
  have hk₀ : Real.exp ((Q.card : ℝ) / (n : ℝ)) / w < (3 / 2 : ℝ) ^ k₀ := by
    have hbern : 1 + (k₀ : ℝ) * (1 / 2 : ℝ) ≤ (1 + (1 / 2 : ℝ)) ^ k₀ :=
      one_add_mul_le_pow (by norm_num) k₀
    have h32 : (1 + (1 / 2 : ℝ)) ^ k₀ = (3 / 2 : ℝ) ^ k₀ := by norm_num
    linarith
  have hprob := selector_eq_prob_of_rounds (U := U) (n := n) (m := m) (K := (k₀ + 1) + 1)
    st qs Q y (k := k₀ + 1) (R := (k₀ + 1) + 1) hy hsel hdisj hmem le_rfl (by omega)
  have hge_term : w * (1 - (1 - 1 / (m : ℝ)) ^ j₀) ^ (k₀ + 1) ≤
      hashProb {h : HashFn U n m ((k₀ + 1) + 1) |
        (runQueries h st (repeatList qs ((k₀ + 1) + 1))).selector y = k₀ + 1} := by
    rw [hprob]
    have hmem_j : j₀ ∈ Finset.range (Q.card + 1) := Finset.mem_range.2 (by omega)
    have hterm_eq : w * (1 - (1 - 1 / (m : ℝ)) ^ j₀) ^ (k₀ + 1) =
        (Nat.choose Q.card j₀ : ℝ) * (1 / (n : ℝ)) ^ j₀ * (1 - 1 / (n : ℝ)) ^ (Q.card - j₀) *
          ((1 - (1 - 1 / (m : ℝ)) ^ j₀) ^ (k₀ + 1) * (1 - 1 / (m : ℝ)) ^ j₀) := by
      dsimp [w]; ring
    rw [hterm_eq]
    refine Finset.single_le_sum (f := fun j ↦
      (Nat.choose Q.card j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (Q.card - j) *
        ((1 - (1 - 1 / (m : ℝ)) ^ j) ^ (k₀ + 1) * (1 - 1 / (m : ℝ)) ^ j))
      (fun j _ ↦ ?_) hmem_j
    have h1n_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
      have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hn1
      linarith
    have h1m_j_le : (1 - 1 / (m : ℝ)) ^ j ≤ 1 :=
      pow_le_one₀ (le_of_lt h1m_pos) (le_of_lt h1m_lt1)
    have h1_sub_nn : 0 ≤ 1 - (1 - 1 / (m : ℝ)) ^ j := by linarith
    have h1m_j_nn : 0 ≤ (1 - 1 / (m : ℝ)) ^ j := pow_nonneg (le_of_lt h1m_pos) j
    positivity
  have hpow_gt : Real.exp ((Q.card : ℝ) / (n : ℝ)) < w * (3 / 2 : ℝ) ^ (k₀ + 1) := by
    have hstep : (3 / 2 : ℝ) ^ k₀ < (3 / 2 : ℝ) ^ (k₀ + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (3 / 2 : ℝ) ^ k₀ := by positivity
      linarith
    have hlt' : Real.exp ((Q.card : ℝ) / (n : ℝ)) < (3 / 2 : ℝ) ^ (k₀ + 1) * w :=
      (div_lt_iff₀ hw_pos).1 (hk₀.trans hstep)
    linarith
  have hpow_le : ((3 / 2 : ℝ) * (1 / (m : ℝ))) ^ (k₀ + 1) ≤
      (1 - (1 - 1 / (m : ℝ)) ^ j₀) ^ (k₀ + 1) :=
    pow_le_pow_left₀ (by positivity) hrate (k₀ + 1)
  have hcor_lt : cor3Bound n m Q.card (k₀ + 1) <
      hashProb {h : HashFn U n m ((k₀ + 1) + 1) |
        (runQueries h st (repeatList qs ((k₀ + 1) + 1))).selector y = k₀ + 1} := by
    calc
      cor3Bound n m Q.card (k₀ + 1)
          ≤ (1 / (m : ℝ)) ^ (k₀ + 1) * Real.exp ((Q.card : ℝ) / (n : ℝ)) :=
            cor3Bound_le_exp n m Q.card (k₀ + 1)
      _ < (1 / (m : ℝ)) ^ (k₀ + 1) * (w * (3 / 2 : ℝ) ^ (k₀ + 1)) :=
          mul_lt_mul_of_pos_left hpow_gt (by positivity)
      _ = w * ((3 / 2 : ℝ) * (1 / (m : ℝ))) ^ (k₀ + 1) := by rw [mul_pow]; ring
      _ ≤ w * (1 - (1 - 1 / (m : ℝ)) ^ j₀) ^ (k₀ + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt hw_pos)
      _ ≤ hashProb {h : HashFn U n m ((k₀ + 1) + 1) |
            (runQueries h st (repeatList qs ((k₀ + 1) + 1))).selector y = k₀ + 1} := hge_term
  exact ⟨k₀ + 1, by omega, hcor_lt, (lemma2Bound_le_cor3Bound n m Q.card (k₀ + 1)).trans_lt hcor_lt⟩

/-! ### Note on Interleaved Insertions for `k = 0` -/

/-- When insertions are interleaved with queries (`main.tex:567`), an element `y` inserted *after*
the queries has `v(y) = 0` deterministically (`Pr[v(y) = 0] = 1`), contradicting literal equality
`Pr[v(y) = 0] = (1 - ε / n)^(cn)` and strict inequality `< exp(-cε)` of Lemma 2 / Corollary 3. -/
public theorem lem_hashprob_zero_refuted_interleaved :
    let ops : List (TafOp (Fin 3)) := [.query 2, .insert 0, .insert 1]
    hashProb {h : HashFn (Fin 3) 2 4 2 |
      (runOps h (FilterState.empty (Fin 3)) ops).selector 0 = 0} = 1 ∧
    (1 - 1 / ((2 : ℝ) * 4)) ^ (1 : ℕ) <
      hashProb {h : HashFn (Fin 3) 2 4 2 |
        (runOps h (FilterState.empty (Fin 3)) ops).selector 0 = 0} := by
  intro ops
  have h1 : ∀ h : HashFn (Fin 3) 2 4 2,
      (runOps h (FilterState.empty (Fin 3)) ops).selector 0 = 0 := by
    intro h
    simp only [ops, runOps_cons, runOps_nil, step_query, step_insert]
    rw [selector_insertElem_of_ne _ (by decide : (0 : Fin 3) ≠ 1)]
    rw [selector_insertElem_of_notMem _ (by simp)]
  have hset : {h : HashFn (Fin 3) 2 4 2 |
      (runOps h (FilterState.empty (Fin 3)) ops).selector 0 = 0} = Set.univ := by
    ext h; simp [h1 h]
  rw [hset, hashProb_univ]
  exact ⟨rfl, by norm_num⟩

end Papers.arxiv_2107_02866
