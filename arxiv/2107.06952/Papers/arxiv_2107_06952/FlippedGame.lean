module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, A. J. Hildebrand, "The
   Number of Optimal Strategies in the Penney-Ante Game", arXiv:2107.06952,
   https://arxiv.org/abs/2107.06952. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2107_06952.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Papers.arxiv_2107_06952.ConwayAlgorithm

/-!
# Optimal Strategies in the Flipped Penney-Ante Game and Section 7 Conjectures

This module proves Lemma 6.1 and Theorem 4 on optimal strategies for Player I in the flipped
Penney-Ante game (where the player whose string appears last wins), states the open conjectures
from Section 7 strictly as `Prop` definitions, and verifies the exact best-response strings and
winning probabilities of Table 8 for length `5`.

## Main declarations

- `lem_flipped_game_odds_allTrue`, `lem_flipped_game_odds_allFalse`,
  `lem_flipped_game_odds_other`: classification of pairwise odds and winning probabilities in the
  flipped Penney-Ante game of length `n ≥ 3`.
- `flippedWorstWinProb_optimal`, `thm_flipped_optimal_moves`: `HH...H` and `TT...T` are the
  unique optimal Player I strategies in the flipped game of length `n ≥ 3`, with worst-case
  winning probability `1 / 2`.
- `ConjRandOpt`, `ConjRandOptStrong`, `ConjOptRand`, `ConjFlippedOptimalResponses`: open
  conjectures on random versus optimal play and Player II best responses in the flipped game.
- `table_flipped_optimal_responses_five`, `table_flipped_optimal_responses_five_counterexample`:
  exact best-response characterization, winning probabilities, and Table 8 row 1 counterexample for
  length-`5` words starting with `H`.

## Source correspondence

Corresponds to `penney-ante-final.tex` (`arXiv:2107.06952`):
- `` (lines 1464–1602): `lem_flipped_game_odds_allTrue`,
  `lem_flipped_game_odds_allFalse`, `lem_flipped_game_odds_other`.
- `` (lines 596–602): `flippedWorstWinProb_optimal`,
  `thm_flipped_optimal_moves`.
- `` (lines 1713–1721): `ConjRandOpt`, `conjRandOpt_def`.
- `` (lines 1727–1729): `ConjRandOptStrong`,
  `conjRandOptStrong_def`.
- `` (lines 1788–1795): `ConjOptRand`, `conjOptRand_def`.
- `` (Table 8, lines 1813–1842):
  `table_flipped_optimal_responses_five`, `table_flipped_optimal_responses_five_counterexample`.
- `` (lines 1853–1863): `ConjFlippedOptimalResponses`,
  `conjFlippedOptimalResponses_def`.

## Formalization Notes

Table 8 (``, `penney-ante-final.tex:1820`) lists `HHHHH`
alongside `HHHHT` and `TTTTT` as a best response to `HHHHH` with probability `1 / 2`; because
`IsFlippedBestResponseII` requires `B ≠ A` (and self-play gives
`penneyAnteWinProb HHHHH HHHHH = 0`), the distinct best responses to `HHHHH` are `HHHHT` and
`TTTTT` (logged in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2107_06952

open Asymptotics Filter Finset

section FlippedGameOdds

private lemma flippedWinProb_add_symm {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    flippedWinProb A B + flippedWinProb B A = 1 := by
  rw [flippedWinProb_def, flippedWinProb_def]; exact penneyAnteWinProb_add_symm hn hne

private lemma flippedWinProb_pos {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    0 < flippedWinProb A B := by
  rw [flippedWinProb_def]; exact penneyAnteWinProb_pos hn hne

private lemma flippedOdds_eq_div {n : ℕ} (A B : Fin n → Bool) :
    flippedOdds A B = flippedWinProb A B / flippedWinProb B A := by
  rw [flippedOdds_def, penneyAnteOdds_def, flippedWinProb_def, flippedWinProb_def]

private lemma one_le_flippedOdds_iff {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    1 ≤ flippedOdds A B ↔ 1 / 2 ≤ flippedWinProb A B := by
  have hsum := flippedWinProb_add_symm hn hne
  rw [flippedOdds_eq_div, one_le_div (flippedWinProb_pos hn hne.symm)]
  constructor <;> intro h <;> linarith

private lemma flippedOdds_eq_one_iff {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    flippedOdds A B = 1 ↔ flippedWinProb A B = 1 / 2 := by
  have hsum := flippedWinProb_add_symm hn hne
  rw [flippedOdds_eq_div, div_eq_one_iff_eq (flippedWinProb_pos hn hne.symm).ne']
  constructor <;> intro h <;> linarith

private lemma flippedOdds_lt_one_iff {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    flippedOdds A B < 1 ↔ flippedWinProb A B < 1 / 2 := by
  have hsum := flippedWinProb_add_symm hn hne
  rw [flippedOdds_eq_div, div_lt_one (flippedWinProb_pos hn hne.symm)]
  constructor <;> intro h <;> linarith

private lemma flippedOdds_eq_conway {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    flippedOdds A B =
      ((autocorrelation A - conwayNumber A B : ℕ) : ℝ) /
        ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) := by
  rw [flippedOdds_def, penneyAnteOdds_eq_conway hn hne]

private lemma flippedOdds_symm {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    flippedOdds A B = (flippedOdds B A)⁻¹ := by
  rw [flippedOdds_def, flippedOdds_def, penneyAnteOdds_symm hn hne]

private lemma not_comp_ne {n : ℕ} {A B : Fin n → Bool} (hne : B ≠ A) : not ∘ B ≠ not ∘ A := by
  intro h; apply hne; ext i
  have hi := congrFun h i
  dsimp [Function.comp] at hi
  cases hbi : B i <;> cases hai : A i <;> simp_all

private lemma flippedOdds_comp_not {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    flippedOdds (not ∘ A) (not ∘ B) = flippedOdds A B := by
  rw [flippedOdds_eq_conway hn (not_comp_ne hne), flippedOdds_eq_conway hn hne,
    autocorrelation_comp_not, autocorrelation_comp_not,
    conwayNumber_comp_not, conwayNumber_comp_not]

private lemma flippedWinProb_comp_not {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    flippedWinProb (not ∘ A) (not ∘ B) = flippedWinProb A B := by
  rw [flippedWinProb_def, flippedWinProb_def,
    penneyAnteWinProb_eq_conway hn (not_comp_ne hne), penneyAnteWinProb_eq_conway hn hne,
    autocorrelation_comp_not, autocorrelation_comp_not,
    conwayNumber_comp_not, conwayNumber_comp_not]

private lemma sum_pow_two_fin (n : ℕ) :
    ∑ i : Fin n, 2 ^ (n - 1 - i.1) = 2 ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ (n - 1 - k)),
    Finset.sum_range_reflect (fun k ↦ 2 ^ k) n, Nat.geomSum_eq (by norm_num : 1 < 2)]
  simp only [Nat.reduceSub, Nat.div_one]

private lemma sum_ite_pow_two_fin {n s : ℕ} (hs : s ≤ n) :
    ∑ i : Fin n, (if n - s ≤ i.1 then 2 ^ (n - 1 - i.1) else 0) = 2 ^ s - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if n - s ≤ k then 2 ^ (n - 1 - k) else 0)]
  have hcong :
      ∑ k ∈ Finset.range n, (if n - s ≤ k then 2 ^ (n - 1 - k) else 0) =
        ∑ k ∈ Finset.range n, (if n - 1 - k < s then 2 ^ (n - 1 - k) else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hiff : n - s ≤ k ↔ n - 1 - k < s := by omega
    simp only [hiff]
  rw [hcong, Finset.sum_range_reflect (fun k ↦ if k < s then (2 : ℕ) ^ k else 0) n,
    ← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun k ↦ k < s) = Finset.range s := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Nat.geomSum_eq (by norm_num : 1 < 2)]
  simp only [Nat.reduceSub, Nat.div_one]

private lemma autocorrelation_allTrue (n : ℕ) :
    autocorrelation (fun _ : Fin n ↦ true) = 2 ^ n - 1 := by
  rw [autocorrelation_def, conwayNumber_def]
  have h1 : ∀ i : Fin n, conwayDelta (fun _ : Fin n ↦ true) (fun _ : Fin n ↦ true) i = 1 :=
    fun i ↦ (conwayDelta_eq_one_iff _ _ i).mpr ((conwayMatch_iff _ _ i).mpr fun _ ↦ rfl)
  simp_rw [h1, one_mul]
  exact sum_pow_two_fin n

private lemma conwayNumber_eq_two_pow_sub_one {n : ℕ} {A B : Fin n → Bool} {s : ℕ} (hs : s ≤ n)
    (hmatch : ∀ i : Fin n, conwayMatch A B i ↔ n - s ≤ i.1) :
    conwayNumber A B = 2 ^ s - 1 := by
  rw [conwayNumber_def]
  have hterm :
      ∑ i : Fin n, conwayDelta A B i * 2 ^ (n - 1 - i.1) =
        ∑ i : Fin n, (if n - s ≤ i.1 then 2 ^ (n - 1 - i.1) else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hm : conwayMatch A B i
    · rw [(conwayDelta_eq_one_iff _ _ i).mpr hm, one_mul]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd ((hmatch i).mp hm) h).symm
    · rw [(conwayDelta_eq_zero_iff _ _ i).mpr hm, zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd ((hmatch i).mpr h) hm).symm
  exact hterm.trans (sum_ite_pow_two_fin hs)

private lemma eq_allFalse_of_conwayMatch_one {n : ℕ} (hn : 2 ≤ n) {B : Fin n → Bool}
    (hne : B ≠ fun _ : Fin n ↦ true) (hm : conwayMatch B B ⟨1, by omega⟩) :
    B = fun _ : Fin n ↦ false := by
  rw [conwayMatch_iff] at hm
  have hconst : ∀ (m : ℕ) (hmn : m < n), B ⟨m, hmn⟩ = B ⟨0, by omega⟩ := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hmn
      have hstep := hm ⟨m, by dsimp; omega⟩
      have h1 : (⟨(⟨1, by omega⟩ : Fin n).1 + m, by dsimp; omega⟩ : Fin n) = ⟨m + 1, hmn⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1] at hstep
      exact hstep.trans (ih (by omega))
  have h0 : B ⟨0, by omega⟩ = false := by
    by_contra ht
    have ht' : B ⟨0, by omega⟩ = true := by cases h : B ⟨0, by omega⟩ <;> simp_all
    exact hne (funext fun i ↦ (hconst i.1 i.2).trans ht')
  exact funext fun i ↦ (hconst i.1 i.2).trans h0

private lemma autocorrelation_le_of_not_conwayMatch_one {n : ℕ} (hn : 2 ≤ n) {B : Fin n → Bool}
    (hnm : ¬ conwayMatch B B ⟨1, by omega⟩) :
    autocorrelation B ≤ 2 ^ n - 1 - 2 ^ (n - 2) := by
  rw [autocorrelation_def, conwayNumber_def]
  have hd1 : conwayDelta B B ⟨1, by omega⟩ = 0 :=
    (conwayDelta_eq_zero_iff B B ⟨1, by omega⟩).mpr hnm
  have hsplit :
      ∑ i : Fin n, conwayDelta B B i * 2 ^ (n - 1 - i.1) =
        ∑ i ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin n),
          conwayDelta B B i * 2 ^ (n - 1 - i.1) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ conwayDelta B B i * 2 ^ (n - 1 - i.1))
      (Finset.mem_univ (⟨1, by omega⟩ : Fin n)), hd1, zero_mul, zero_add]
  have hle :
      ∑ i ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin n),
        conwayDelta B B i * 2 ^ (n - 1 - i.1) ≤
      ∑ i ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin n), 2 ^ (n - 1 - i.1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd := conwayDelta_le_one B B i
    nlinarith [Nat.one_le_two_pow (n := n - 1 - i.1)]
  have hsum :
      ∑ i ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin n), 2 ^ (n - 1 - i.1) =
        2 ^ n - 1 - 2 ^ (n - 2) := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ 2 ^ (n - 1 - i.1)) (Finset.mem_univ (⟨1, by omega⟩ : Fin n))
    rw [sum_pow_two_fin n] at hadd
    have hexp : 2 ^ (n - 1 - (⟨1, by omega⟩ : Fin n).1) = 2 ^ (n - 2) :=
      congrArg (2 ^ ·) (by dsimp; omega)
    rw [hexp, Nat.add_comm] at hadd
    exact Nat.eq_sub_of_add_eq hadd
  rw [hsplit]
  exact hle.trans_eq hsum

private lemma autocorrelation_allTrue_but_last {n : ℕ} (hn : 2 ≤ n) :
    autocorrelation (fun i : Fin n ↦ decide (i.1 < n - 1)) = 2 ^ (n - 1) := by
  let B : Fin n → Bool := fun i ↦ decide (i.1 < n - 1)
  rw [autocorrelation_def, conwayNumber_def]
  have h0 : conwayMatch B B ⟨0, by omega⟩ := (conwayMatch_zero_iff (by omega) B B).mpr rfl
  have hne0 : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → ¬ conwayMatch B B i := by
    intro i hi hmatch
    have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun h0' ↦ hi (Fin.ext h0')
    rw [conwayMatch_iff] at hmatch
    have hj := hmatch ⟨n - 1 - i.1, by omega⟩
    have hlast : B ⟨i.1 + (n - 1 - i.1), by omega⟩ = false := by
      dsimp [B]; rw [decide_eq_false_iff_not]; omega
    have hpre : B ⟨n - 1 - i.1, by omega⟩ = true := by
      dsimp [B]; rw [decide_eq_true_iff]; omega
    rw [hlast, hpre] at hj
    exact Bool.false_ne_true hj
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ conwayDelta B B i * 2 ^ (n - 1 - i.1))
    (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
  have hzero :
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        conwayDelta B B i * 2 ^ (n - 1 - i.1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [(conwayDelta_eq_zero_iff B B i).mpr (hne0 i (Finset.mem_erase.mp hi).1), zero_mul]
  rw [hzero, add_zero, (conwayDelta_eq_one_iff B B ⟨0, by omega⟩).mpr h0, one_mul]
  congr 1

/-- Flipped Penney-Ante odds and winning probability when Player I chooses `HH...H` (`n ≥ 3`):
Player I has odds `≥ 1` and winning probability `≥ 1 / 2` against every `B ≠ HH...H`, with
equality if and only if `B = TT...T` or `B = HH...HT`. -/
theorem lem_flipped_game_odds_allTrue {n : ℕ} (hn : 3 ≤ n) {A B : Fin n → Bool}
    (hA : A = fun _ : Fin n ↦ true) (hne : B ≠ A) :
    1 ≤ flippedOdds A B ∧ 1 / 2 ≤ flippedWinProb A B ∧
      (flippedOdds A B = 1 ↔
        B = (fun _ : Fin n ↦ false) ∨ B = (fun i : Fin n ↦ decide (i.1 < n - 1))) ∧
      (flippedWinProb A B = 1 / 2 ↔
        B = (fun _ : Fin n ↦ false) ∨ B = (fun i : Fin n ↦ decide (i.1 < n - 1))) := by
  subst hA
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hS : (Finset.univ.filter fun k : Fin n ↦ B k = false).Nonempty := by
    by_contra hemp
    apply hne; ext k; by_contra hbk
    have hbf : B k = false := by cases h : B k <;> simp_all
    exact hemp ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hbf⟩⟩
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ B k = false
  let k₀ : Fin n := S.min' hS
  let k₁ : Fin n := S.max' hS
  have hk₀_mem : B k₀ = false := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk₁_mem : B k₁ = false := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk₀_le : k₀ ≤ k₁ := Finset.min'_le S k₁ (Finset.max'_mem S hS)
  let s : ℕ := k₀.1
  let t : ℕ := n - 1 - k₁.1
  have hs_lt : s < n := k₀.2
  have ht_lt : t < n := by dsimp [t]; omega
  have hst : s + t ≤ n - 1 := by have : k₀.1 ≤ k₁.1 := hk₀_le; dsimp [s, t]; omega
  have hpre : ∀ j : Fin n, j.1 < s → B j = true := by
    intro j hj; by_contra hnt
    have hbf : B j = false := by cases h : B j <;> simp_all
    have hle := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbf⟩)
    exact Nat.not_lt_of_le hle hj
  have hsuf : ∀ j : Fin n, k₁.1 < j.1 → B j = true := by
    intro j hj; by_contra hnt
    have hbf : B j = false := by cases h : B j <;> simp_all
    have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbf⟩)
    exact Nat.not_lt_of_le hle hj
  have hmatchAB : ∀ i : Fin n, conwayMatch (fun _ : Fin n ↦ true) B i ↔ n - s ≤ i.1 := by
    intro i; rw [conwayMatch_iff]; constructor
    · intro h; by_contra hlt
      have hEq := h ⟨s, by omega⟩
      have hk₀_eq : (⟨s, hs_lt⟩ : Fin n) = k₀ := Fin.ext rfl
      change true = B ⟨s, hs_lt⟩ at hEq
      rw [hk₀_eq, hk₀_mem] at hEq
      exact Bool.false_ne_true hEq.symm
    · intro hle j; exact (hpre ⟨j.1, by omega⟩ (by dsimp; omega)).symm
  have hmatchBA : ∀ i : Fin n, conwayMatch B (fun _ : Fin n ↦ true) i ↔ n - t ≤ i.1 := by
    intro i; rw [conwayMatch_iff]
    have hnt_eq : n - t = k₁.1 + 1 := by dsimp [t]; omega
    constructor
    · intro h; by_contra hlt
      have hEq := h ⟨k₁.1 - i.1, by omega⟩
      have hk₁_eq : (⟨i.1 + (k₁.1 - i.1), by omega⟩ : Fin n) = k₁ := Fin.ext (by dsimp; omega)
      dsimp only at hEq
      rw [hk₁_eq, hk₁_mem] at hEq
      exact Bool.false_ne_true hEq
    · intro hle j; exact hsuf ⟨i.1 + j.1, by omega⟩ (by dsimp; omega)
  have hCAA : autocorrelation (fun _ : Fin n ↦ true) = 2 ^ n - 1 := autocorrelation_allTrue n
  have hCAB : conwayNumber (fun _ : Fin n ↦ true) B = 2 ^ s - 1 :=
    conwayNumber_eq_two_pow_sub_one hs_lt.le hmatchAB
  have hCBA : conwayNumber B (fun _ : Fin n ↦ true) = 2 ^ t - 1 :=
    conwayNumber_eq_two_pow_sub_one ht_lt.le hmatchBA
  have hdB_pos : 0 < autocorrelation B - conwayNumber B (fun _ : Fin n ↦ true) :=
    Nat.sub_pos_of_lt (conwayNumber_lt_autocorrelation hn1 hne)
  have hdA_pos :
      0 < autocorrelation (fun _ : Fin n ↦ true) - conwayNumber (fun _ : Fin n ↦ true) B :=
    Nat.sub_pos_of_lt (conwayNumber_lt_autocorrelation hn1 hne.symm)
  have hodds_eq :
      flippedOdds (fun _ : Fin n ↦ true) B =
        ((autocorrelation (fun _ : Fin n ↦ true) -
          conwayNumber (fun _ : Fin n ↦ true) B : ℕ) : ℝ) /
          ((autocorrelation B - conwayNumber B (fun _ : Fin n ↦ true) : ℕ) : ℝ) :=
    flippedOdds_eq_conway hn1 hne
  have hwrap :
      ∀ (hle : 1 ≤ flippedOdds (fun _ : Fin n ↦ true) B)
        (hiff : flippedOdds (fun _ : Fin n ↦ true) B = 1 ↔
          B = (fun _ : Fin n ↦ false) ∨ B = (fun i : Fin n ↦ decide (i.1 < n - 1))),
        1 ≤ flippedOdds (fun _ : Fin n ↦ true) B ∧
          1 / 2 ≤ flippedWinProb (fun _ : Fin n ↦ true) B ∧
          (flippedOdds (fun _ : Fin n ↦ true) B = 1 ↔
            B = (fun _ : Fin n ↦ false) ∨ B = (fun i : Fin n ↦ decide (i.1 < n - 1))) ∧
          (flippedWinProb (fun _ : Fin n ↦ true) B = 1 / 2 ↔
            B = (fun _ : Fin n ↦ false) ∨ B = (fun i : Fin n ↦ decide (i.1 < n - 1))) := by
    intro hle hiff
    refine ⟨hle, (one_le_flippedOdds_iff hn1 hne).mp hle, hiff, ?_⟩
    rw [← flippedOdds_eq_one_iff hn1 hne]
    exact hiff
  by_cases hm1 : conwayMatch B B ⟨1, by omega⟩
  · have hBF : B = fun _ : Fin n ↦ false := eq_allFalse_of_conwayMatch_one hn2 hne hm1
    have hcomp : B = not ∘ (fun _ : Fin n ↦ true) := by subst hBF; rfl
    have hCBB : autocorrelation B = 2 ^ n - 1 := by
      rw [hcomp, autocorrelation_comp_not, hCAA]
    have hs0 : s = 0 := by
      have h0mem : (⟨0, hn1⟩ : Fin n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hBF ⟨0, hn1⟩⟩
      exact Nat.le_zero.mp (Finset.min'_le S ⟨0, hn1⟩ h0mem)
    have ht0 : t = 0 := by
      have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hBF ⟨n - 1, by omega⟩⟩
      have hle := Finset.le_max' S ⟨n - 1, by omega⟩ hlast
      change n - 1 ≤ k₁.1 at hle
      dsimp [t]; omega
    have hCAB0 : conwayNumber (fun _ : Fin n ↦ true) B = 0 := by
      rw [hCAB, hs0, pow_zero, Nat.sub_self]
    have hCBA0 : conwayNumber B (fun _ : Fin n ↦ true) = 0 := by
      rw [hCBA, ht0, pow_zero, Nat.sub_self]
    have hq1 : flippedOdds (fun _ : Fin n ↦ true) B = 1 := by
      rw [hodds_eq, hCAA, hCBB, hCAB0, hCBA0, Nat.sub_zero]
      have hpos_den : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt (show 1 < 2 ^ n by
          have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
          omega)
      exact div_self hpos_den.ne'
    exact hwrap (le_of_eq hq1.symm) ⟨fun _ ↦ Or.inl hBF, fun _ ↦ hq1⟩
  · have hneF : B ≠ fun _ : Fin n ↦ false := by
      intro hBF; apply hm1; rw [conwayMatch_iff]; intro j
      rw [congrFun hBF _, congrFun hBF _]
    have hCBB_le : autocorrelation B ≤ 2 ^ n - 1 - 2 ^ (n - 2) :=
      autocorrelation_le_of_not_conwayMatch_one hn2 hm1
    by_cases hs : s < n - 1
    · have hpow_s : 2 ^ s ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_2 : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hpow_s_ge1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hpow_s_le : 2 ^ s ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hs_lt.le
      have hdA_eq :
          autocorrelation (fun _ : Fin n ↦ true) - conwayNumber (fun _ : Fin n ↦ true) B =
            2 ^ n - 2 ^ s := by
        rw [hCAA, hCAB]; omega
      have hd_lt :
          autocorrelation B - conwayNumber B (fun _ : Fin n ↦ true) <
            autocorrelation (fun _ : Fin n ↦ true) - conwayNumber (fun _ : Fin n ↦ true) B := by
        rw [hdA_eq]; omega
      have hq_gt : 1 < flippedOdds (fun _ : Fin n ↦ true) B := by
        rw [hodds_eq, one_lt_div (by exact_mod_cast hdB_pos)]
        exact_mod_cast hd_lt
      have hneL : B ≠ fun i : Fin n ↦ decide (i.1 < n - 1) := by
        intro hEq
        have hk0 : B k₀ = decide (k₀.1 < n - 1) := congrFun hEq k₀
        rw [hk₀_mem, decide_eq_true hs] at hk0
        exact Bool.false_ne_true hk0
      exact hwrap hq_gt.le
        ⟨fun hq1 ↦ absurd hq1 hq_gt.ne', fun hdisj ↦ absurd hdisj (not_or.mpr ⟨hneF, hneL⟩)⟩
    · have hs_eq : s = n - 1 := by omega
      have ht_eq : t = 0 := by omega
      have hBL : B = fun i : Fin n ↦ decide (i.1 < n - 1) := by
        ext i
        by_cases hi : i.1 < n - 1
        · rw [hpre i (by omega), decide_eq_true hi]
        · have hi_eq : i = k₀ := Fin.ext (by dsimp [s] at hs_eq; omega)
          have hdec : decide (i.1 < n - 1) = false := decide_eq_false hi
          rw [hdec, hi_eq, hk₀_mem]
      have hCBB : autocorrelation B = 2 ^ (n - 1) := by
        rw [hBL]; exact autocorrelation_allTrue_but_last hn2
      have hCAB' : conwayNumber (fun _ : Fin n ↦ true) B = 2 ^ (n - 1) - 1 := by rw [hCAB, hs_eq]
      have hCBA' : conwayNumber B (fun _ : Fin n ↦ true) = 0 := by
        rw [hCBA, ht_eq, pow_zero, Nat.sub_self]
      have hdA_eq :
          autocorrelation (fun _ : Fin n ↦ true) - conwayNumber (fun _ : Fin n ↦ true) B =
            2 ^ (n - 1) := by
        rw [hCAA, hCAB']
        have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ, mul_comm]
        have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        omega
      have hdB_eq :
          autocorrelation B - conwayNumber B (fun _ : Fin n ↦ true) = 2 ^ (n - 1) := by
        rw [hCBB, hCBA', Nat.sub_zero]
      have hq1 : flippedOdds (fun _ : Fin n ↦ true) B = 1 := by
        rw [hodds_eq, hdA_eq, hdB_eq]
        have hpos_den : (0 : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by positivity
        exact div_self hpos_den.ne'
      exact hwrap (le_of_eq hq1.symm) ⟨fun _ ↦ Or.inr hBL, fun _ ↦ hq1⟩

/-- Flipped Penney-Ante odds and winning probability when Player I chooses `TT...T` (`n ≥ 3`):
Player I has odds `≥ 1` and winning probability `≥ 1 / 2` against every `B ≠ TT...T`, with
equality if and only if `B = HH...H` or `B = TT...TH`. -/
theorem lem_flipped_game_odds_allFalse {n : ℕ} (hn : 3 ≤ n) {A B : Fin n → Bool}
    (hA : A = fun _ : Fin n ↦ false) (hne : B ≠ A) :
    1 ≤ flippedOdds A B ∧ 1 / 2 ≤ flippedWinProb A B ∧
      (flippedOdds A B = 1 ↔
        B = (fun _ : Fin n ↦ true) ∨ B = (fun i : Fin n ↦ decide (i.1 = n - 1))) ∧
      (flippedWinProb A B = 1 / 2 ↔
        B = (fun _ : Fin n ↦ true) ∨ B = (fun i : Fin n ↦ decide (i.1 = n - 1))) := by
  subst hA
  have hn1 : 1 ≤ n := by omega
  have hcompA : not ∘ (fun _ : Fin n ↦ false) = fun _ : Fin n ↦ true := rfl
  have hT := lem_flipped_game_odds_allTrue hn hcompA (not_comp_ne hne)
  rw [flippedOdds_comp_not hn1 hne, flippedWinProb_comp_not hn1 hne] at hT
  have hB_true : (not ∘ B = fun _ : Fin n ↦ false) ↔ (B = fun _ : Fin n ↦ true) := by
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      dsimp [Function.comp] at hi
      cases hbi : B i <;> simp_all
    · rw [h]; rfl
  have hB_last :
      (not ∘ B = fun i : Fin n ↦ decide (i.1 < n - 1)) ↔
        (B = fun i : Fin n ↦ decide (i.1 = n - 1)) := by
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      dsimp [Function.comp] at hi
      have hlt : i.1 < n := i.2
      by_cases hil : i.1 < n - 1
      · have hnot : i.1 ≠ n - 1 := by omega
        rw [decide_eq_true hil] at hi; rw [decide_eq_false hnot]
        cases hbi : B i <;> simp_all
      · have heq : i.1 = n - 1 := by omega
        rw [decide_eq_false hil] at hi; rw [decide_eq_true heq]
        cases hbi : B i <;> simp_all
    · rw [h]; dsimp [Function.comp]
      have hlt : i.1 < n := i.2
      by_cases hil : i.1 < n - 1
      · rw [decide_eq_true hil, decide_eq_false (by omega), Bool.not_false]
      · rw [decide_eq_false hil, decide_eq_true (by omega), Bool.not_true]
  rw [hB_true, hB_last] at hT
  exact hT

/-- For any string `A` of length `n ≥ 3` other than `HH...H` and `TT...T`, there exists a
counter-string `B ≠ A` giving Player I odds `< 1` and winning probability `< 1 / 2` in the
flipped Penney-Ante game. -/
theorem lem_flipped_game_odds_other {n : ℕ} (hn : 3 ≤ n) (A : Fin n → Bool)
    (hT : A ≠ fun _ : Fin n ↦ true) (hF : A ≠ fun _ : Fin n ↦ false) :
    ∃ B : Fin n → Bool, B ≠ A ∧ flippedOdds A B < 1 ∧ flippedWinProb A B < 1 / 2 := by
  have hn1 : 1 ≤ n := by omega
  let B₁ : Fin n → Bool := fun _ ↦ true
  let B₂ : Fin n → Bool := fun _ ↦ false
  have h1 := lem_flipped_game_odds_allTrue hn (rfl : B₁ = fun _ ↦ true) hT
  have h2 := lem_flipped_game_odds_allFalse hn (rfl : B₂ = fun _ ↦ false) hF
  have hne12 :
      (fun i : Fin n ↦ decide (i.1 < n - 1)) ≠ (fun i : Fin n ↦ decide (i.1 = n - 1)) := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    dsimp at h0
    rw [decide_eq_true (by omega), decide_eq_false (by omega)] at h0
    exact Bool.false_ne_true h0.symm
  by_cases hA1 : A = fun i : Fin n ↦ decide (i.1 < n - 1)
  · have hne2 : A ≠ fun i : Fin n ↦ decide (i.1 = n - 1) := by rw [hA1]; exact hne12
    have hq2_ne : flippedOdds B₂ A ≠ 1 := fun hq ↦ by
      rcases h2.2.2.1.mp hq with hT' | hL'
      · exact hT hT'
      · exact hne2 hL'
    have hq2_gt : 1 < flippedOdds B₂ A := lt_of_le_of_ne h2.1 hq2_ne.symm
    have hq_lt : flippedOdds A B₂ < 1 := by
      rw [flippedOdds_symm hn1 hF.symm]
      exact inv_lt_one_of_one_lt₀ hq2_gt
    exact ⟨B₂, hF.symm, hq_lt, (flippedOdds_lt_one_iff hn1 hF.symm).mp hq_lt⟩
  · have hq1_ne : flippedOdds B₁ A ≠ 1 := fun hq ↦ by
      rcases h1.2.2.1.mp hq with hF' | hL'
      · exact hF hF'
      · exact hA1 hL'
    have hq1_gt : 1 < flippedOdds B₁ A := lt_of_le_of_ne h1.1 hq1_ne.symm
    have hq_lt : flippedOdds A B₁ < 1 := by
      rw [flippedOdds_symm hn1 hT.symm]
      exact inv_lt_one_of_one_lt₀ hq1_gt
    exact ⟨B₁, hT.symm, hq_lt, (flippedOdds_lt_one_iff hn1 hT.symm).mp hq_lt⟩

end FlippedGameOdds

section OptimalFlippedStrategies

/-- For `n ≥ 3`, Player I's worst-case winning probability in the flipped game for `HH...H` or
`TT...T` is `1 / 2`. -/
theorem flippedWorstWinProb_optimal {n : ℕ} (hn : 3 ≤ n) (A : Fin n → Bool)
    (hA : A = (fun _ : Fin n ↦ true) ∨ A = (fun _ : Fin n ↦ false)) :
    flippedWorstWinProb (by omega) A = 1 / 2 := by
  have hn1 : 1 ≤ n := by omega
  rcases hA with rfl | rfl
  · have hge : 1 / 2 ≤ flippedWorstWinProb hn1 (fun _ : Fin n ↦ true) := by
      rw [le_flippedWorstWinProb_iff]
      intro B hne
      exact (lem_flipped_game_odds_allTrue hn rfl hne).2.1
    have hneTF : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := by
      intro h; exact Bool.false_ne_true (congrFun h ⟨0, hn1⟩)
    have heq : flippedWinProb (fun _ : Fin n ↦ true) (fun _ : Fin n ↦ false) = 1 / 2 :=
      (lem_flipped_game_odds_allTrue hn rfl hneTF).2.2.2.mpr (Or.inl rfl)
    have hle : flippedWorstWinProb hn1 (fun _ : Fin n ↦ true) ≤ 1 / 2 := by
      rw [← heq]; exact flippedWorstWinProb_le hn1 hneTF
    exact le_antisymm hle hge
  · have hge : 1 / 2 ≤ flippedWorstWinProb hn1 (fun _ : Fin n ↦ false) := by
      rw [le_flippedWorstWinProb_iff]
      intro B hne
      exact (lem_flipped_game_odds_allFalse hn rfl hne).2.1
    have hneFT : (fun _ : Fin n ↦ true) ≠ (fun _ : Fin n ↦ false) := by
      intro h; exact Bool.false_ne_true (congrFun h ⟨0, hn1⟩).symm
    have heq : flippedWinProb (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ true) = 1 / 2 :=
      (lem_flipped_game_odds_allFalse hn rfl hneFT).2.2.2.mpr (Or.inl rfl)
    have hle : flippedWorstWinProb hn1 (fun _ : Fin n ↦ false) ≤ 1 / 2 := by
      rw [← heq]; exact flippedWorstWinProb_le hn1 hneFT
    exact le_antisymm hle hge

/-- For `n ≥ 3`, `HH...H` and `TT...T` are the unique optimal Player I strategies in the flipped
Penney-Ante game. -/
theorem thm_flipped_optimal_moves {n : ℕ} (hn : 3 ≤ n) (A : Fin n → Bool) :
    IsOptimalFlippedPlayerIStrategy n A ↔
      A = (fun _ : Fin n ↦ true) ∨ A = (fun _ : Fin n ↦ false) := by
  have hn1 : 1 ≤ n := by omega
  rw [isOptimalFlippedPlayerIStrategy_iff hn1 A]
  have hle_half : ∀ A' : Fin n → Bool, flippedWorstWinProb hn1 A' ≤ 1 / 2 := by
    intro A'
    by_cases hA' : A' = (fun _ : Fin n ↦ true) ∨ A' = (fun _ : Fin n ↦ false)
    · exact le_of_eq (flippedWorstWinProb_optimal hn A' hA')
    · rw [not_or] at hA'
      obtain ⟨B, hne, _, hlt⟩ := lem_flipped_game_odds_other hn A' hA'.1 hA'.2
      exact (flippedWorstWinProb_le hn1 hne).trans hlt.le
  constructor
  · intro hopt
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨B, hne, _, hlt⟩ := lem_flipped_game_odds_other hn A hnot.1 hnot.2
    have hworst_lt : flippedWorstWinProb hn1 A < 1 / 2 :=
      lt_of_le_of_lt (flippedWorstWinProb_le hn1 hne) hlt
    have hopt_T := hopt (fun _ : Fin n ↦ true)
    rw [flippedWorstWinProb_optimal hn (fun _ : Fin n ↦ true) (Or.inl rfl)] at hopt_T
    linarith
  · intro hA A'
    rw [flippedWorstWinProb_optimal hn A hA]
    exact hle_half A'

end OptimalFlippedStrategies

section FurtherResultsConjectures

/-- Conjecture on the convergence rate of Player II's winning probability under random play by
Player I and optimal play by Player II: `pRandOpt (n + 1) - 2 / 3 = O((n + 1) / 2^(n + 1))`. -/
def ConjRandOpt : Prop :=
  (fun n : ℕ ↦ pRandOpt (Nat.le_add_left 1 n) - 2 / 3) =O[atTop]
    (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))

/-- Definitional expansion of `ConjRandOpt`. -/
lemma conjRandOpt_def :
    ConjRandOpt =
      ((fun n : ℕ ↦ pRandOpt (Nat.le_add_left 1 n) - 2 / 3) =O[atTop]
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))) := by rfl

/-- Strong asymptotic conjecture for `pRandOpt`: there exists `c > 0` such that
`pRandOpt (n + 1) - 2 / 3 ~ c * (n + 1) / 2^(n + 1)` as `n → ∞`. -/
def ConjRandOptStrong : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (fun n : ℕ ↦ pRandOpt (Nat.le_add_left 1 n) - 2 / 3) ~[atTop]
      (fun n : ℕ ↦ c * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))

/-- Definitional expansion of `ConjRandOptStrong`. -/
lemma conjRandOptStrong_def :
    ConjRandOptStrong =
      (∃ c : ℝ, 0 < c ∧
        (fun n : ℕ ↦ pRandOpt (Nat.le_add_left 1 n) - 2 / 3) ~[atTop]
          (fun n : ℕ ↦ c * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))) := by rfl

/-- Asymptotic conjecture for `pOptRand`: `1 / 2 - pOptRand n ~ (1 / 4) * n / 2^n` as `n → ∞`. -/
def ConjOptRand : Prop :=
  (fun n : ℕ ↦ 1 / 2 - pOptRand n) ~[atTop] (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) / (2 : ℝ) ^ n)

/-- Definitional expansion of `ConjOptRand`. -/
lemma conjOptRand_def :
    ConjOptRand =
      ((fun n : ℕ ↦ 1 / 2 - pOptRand n) ~[atTop]
        (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) / (2 : ℝ) ^ n)) := by rfl

/-- Conjecture classifying Player II's best responses in the flipped Penney-Ante game of length
`n ≥ 3`: any best response to `A = a₁...aₙ` is one of `HH...H`, `TT...T`, `a₂...aₙH`, or
`a₂...aₙT`. -/
def ConjFlippedOptimalResponses : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ A B : Fin n → Bool, IsFlippedBestResponseII A B →
    B = (fun _ ↦ true) ∨ B = (fun _ ↦ false) ∨
      B = (fun i ↦ if h : i.1 + 1 < n then A ⟨i.1 + 1, h⟩ else true) ∨
      B = (fun i ↦ if h : i.1 + 1 < n then A ⟨i.1 + 1, h⟩ else false)

/-- Definitional expansion of `ConjFlippedOptimalResponses`. -/
lemma conjFlippedOptimalResponses_def :
    ConjFlippedOptimalResponses =
      (∀ {n : ℕ}, 3 ≤ n → ∀ A B : Fin n → Bool, IsFlippedBestResponseII A B →
        B = (fun _ ↦ true) ∨ B = (fun _ ↦ false) ∨
          B = (fun i ↦ if h : i.1 + 1 < n then A ⟨i.1 + 1, h⟩ else true) ∨
          B = (fun i ↦ if h : i.1 + 1 < n then A ⟨i.1 + 1, h⟩ else false)) := by rfl

end FurtherResultsConjectures

section TableEight

private def cMatchNat {n : ℕ} (A B : Fin n → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if h : i + k < n then (A ⟨i + k, h⟩ == B ⟨k, by omega⟩) && cMatchNat A B i k else false

private lemma cMatchNat_eq_true {n : ℕ} (A B : Fin n → Bool) (i : Fin n) (k : ℕ)
    (hk : k ≤ n - i.1) :
    cMatchNat A B i.1 k = true ↔
      ∀ j : Fin n, (hj : j.1 < k) → A ⟨i.1 + j.1, by omega⟩ = B j := by
  induction k with
  | zero => simp [cMatchNat]
  | succ k ih =>
    have hik : i.1 + k < n := by omega
    simp only [cMatchNat, hik, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, ih (by omega)]
    constructor
    · rintro ⟨hlast, hprev⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hprev j hlt
      · exact (congrArg A (Fin.ext (by dsimp; omega))).trans
          (hlast.trans (congrArg B (Fin.ext heq.symm)))
    · intro hall
      exact ⟨hall ⟨k, by omega⟩ (Nat.lt_succ_self k), fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)⟩

private def cNumNat {n : ℕ} (A B : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    cNumNat A B k +
      if k < n then if cMatchNat A B k (n - k) then 2 ^ (n - 1 - k) else 0 else 0

private lemma cNumNat_eq {n : ℕ} (A B : Fin n → Bool) :
    cNumNat A B n = conwayNumber A B := by
  have hrec : ∀ m ≤ n, cNumNat A B m =
      ∑ k ∈ Finset.range m,
        if hk : k < n then conwayDelta A B ⟨k, hk⟩ * 2 ^ (n - 1 - k) else 0 := by
    intro m hm; induction m with
    | zero => simp [cNumNat]
    | succ m ih =>
      have hmn : m < n := by omega
      rw [cNumNat, ih (by omega), Finset.sum_range_succ]
      simp only [hmn, ↓reduceIte, ↓reduceDIte]
      congr 1
      have hiff : cMatchNat A B m (n - m) = true ↔ conwayMatch A B ⟨m, hmn⟩ := by
        rw [cMatchNat_eq_true A B ⟨m, hmn⟩ (n - m) le_rfl, conwayMatch_iff]
        exact ⟨fun h j ↦ h ⟨j.1, by omega⟩ j.isLt, fun h j hj ↦ h ⟨j.1, hj⟩⟩
      by_cases hm' : conwayMatch A B ⟨m, hmn⟩
      · rw [(conwayDelta_eq_one_iff A B ⟨m, hmn⟩).mpr hm', one_mul]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hm') h
      · rw [(conwayDelta_eq_zero_iff A B ⟨m, hmn⟩).mpr hm', zero_mul]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hm'
  rw [hrec n le_rfl, conwayNumber_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

private def cDiff {n : ℕ} (A B : Fin n → Bool) : ℕ := cNumNat B B n - cNumNat B A n

private def cDen {n : ℕ} (A B : Fin n → Bool) : ℕ := cDiff A B + cDiff B A

private lemma cDen_pos {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    0 < cDen A B := by
  dsimp only [cDen, cDiff]
  simp only [cNumNat_eq, ← autocorrelation_def]
  have h1 := Nat.sub_pos_of_lt (conwayNumber_lt_autocorrelation hn hne)
  omega

private lemma conwayWinProbRat_eq_cDiff_div {n : ℕ} (A B : Fin n → Bool) :
    conwayWinProbRat A B = (cDiff A B : ℚ) / (cDen A B : ℚ) := by
  rw [conwayWinProbRat_def]
  dsimp only [cDen, cDiff]
  simp only [cNumNat_eq, ← autocorrelation_def]
  push_cast
  rfl

private lemma penneyAnteWinProb_eq_cDiff_div {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool}
    (hne : B ≠ A) : penneyAnteWinProb A B = (cDiff A B : ℝ) / (cDen A B : ℝ) := by
  rw [penneyAnteWinProb_eq_rat hn hne.symm, conwayWinProbRat_eq_cDiff_div]
  push_cast
  rfl

private def forallWordBool : (n : ℕ) → ((Fin n → Bool) → Bool) → Bool
  | 0, P => P (fun i ↦ absurd i.isLt (Nat.not_lt_zero i.1))
  | n + 1, P =>
    forallWordBool n (fun w ↦ P (Fin.cons true w)) &&
      forallWordBool n (fun w ↦ P (Fin.cons false w))

private lemma forallWordBool_eq_true {n : ℕ} (P : (Fin n → Bool) → Bool)
    (h : forallWordBool n P = true) (w : Fin n → Bool) : P w = true := by
  induction n with
  | zero =>
    have heq : w = fun i ↦ absurd i.isLt (Nat.not_lt_zero i.1) := by
      funext i; exact absurd i.isLt (Nat.not_lt_zero i.1)
    simpa [forallWordBool, heq] using h
  | succ n ih =>
    simp only [forallWordBool, Bool.and_eq_true] at h
    rw [← Fin.cons_self_tail w]
    cases hw0 : w 0
    · exact ih _ h.2 (Fin.tail w)
    · exact ih _ h.1 (Fin.tail w)

private lemma winProb5_eq_iff_mul {A B : Fin 5 → Bool} {p q : ℕ} {r : ℝ}
    (hne : B ≠ A) (hq : 0 < q) (hr : (p : ℝ) / q = r) :
    penneyAnteWinProb A B = r ↔ cDiff A B * q = p * cDen A B := by
  rw [penneyAnteWinProb_eq_cDiff_div (by omega : 1 ≤ 5) hne, ← hr, div_eq_div_iff
    (by exact_mod_cast (cDen_pos (by omega : 1 ≤ 5) hne).ne') (by exact_mod_cast hq.ne')]
  norm_cast

private lemma winProb5_le_of_forall {A : Fin 5 → Bool} {p q : ℕ} {r : ℝ} (hq : 0 < q)
    (hr : (p : ℝ) / q = r)
    (hle : forallWordBool 5 (fun B ↦ decide (B = A ∨ cDiff A B * q ≤ p * cDen A B)) = true)
    (B : Fin 5 → Bool) (hne : B ≠ A) :
    penneyAnteWinProb A B ≤ r := by
  rcases of_decide_eq_true (forallWordBool_eq_true _ hle B) with rfl | hmul
  · exact absurd rfl hne
  · rw [penneyAnteWinProb_eq_cDiff_div (by omega : 1 ≤ 5) hne, ← hr, div_le_div_iff₀]
    · exact_mod_cast hmul
    · exact_mod_cast cDen_pos (by omega : 1 ≤ 5) hne
    · exact_mod_cast hq

private lemma flippedBest1 {A B₀ : Fin 5 → Bool} (p q : ℕ) {r : ℝ}
    (hne₀ : B₀ ≠ A := by decide) (hq : 0 < q := by omega)
    (hit : cDiff A B₀ * q = p * cDen A B₀ := by decide)
    (hle : forallWordBool 5 (fun B ↦
      decide (B = A ∨ cDiff A B * q ≤ p * cDen A B)) = true := by decide)
    (huniq : forallWordBool 5 (fun B ↦
      decide (B = A ∨ cDiff A B * q ≠ p * cDen A B ∨ B = B₀)) = true := by decide)
    (hr : (p : ℝ) / q = r := by norm_num) :
    penneyAnteWinProb A B₀ = r ∧
      ∀ B : Fin 5 → Bool, IsFlippedBestResponseII A B ↔ B = B₀ := by
  have hitR : penneyAnteWinProb A B₀ = r := (winProb5_eq_iff_mul hne₀ hq hr).mpr hit
  have hleB := winProb5_le_of_forall hq hr hle
  refine ⟨hitR, fun B ↦ ?_⟩
  rw [isFlippedBestResponseII_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hmax⟩
    have hmul := (winProb5_eq_iff_mul hne hq hr).mp
      (le_antisymm (hleB B hne) (hitR.symm.trans_le (hmax B₀ hne₀)))
    rcases of_decide_eq_true (forallWordBool_eq_true _ huniq B) with rfl | hneq | rfl
    · exact absurd rfl hne
    · exact absurd hmul hneq
    · rfl
  · rintro rfl; exact ⟨hne₀, fun B' hne' ↦ (hleB B' hne').trans_eq hitR.symm⟩

private lemma flippedBest2 {A B₁ B₂ : Fin 5 → Bool} (p q : ℕ) {r : ℝ}
    (hne₁ : B₁ ≠ A := by decide) (hne₂ : B₂ ≠ A := by decide) (hq : 0 < q := by omega)
    (hit₁ : cDiff A B₁ * q = p * cDen A B₁ := by decide)
    (hit₂ : cDiff A B₂ * q = p * cDen A B₂ := by decide)
    (hle : forallWordBool 5 (fun B ↦
      decide (B = A ∨ cDiff A B * q ≤ p * cDen A B)) = true := by decide)
    (huniq : forallWordBool 5 (fun B ↦
      decide (B = A ∨ cDiff A B * q ≠ p * cDen A B ∨ B = B₁ ∨ B = B₂)) = true := by decide)
    (hr : (p : ℝ) / q = r := by norm_num) :
    penneyAnteWinProb A B₁ = r ∧ penneyAnteWinProb A B₂ = r ∧
      ∀ B : Fin 5 → Bool, IsFlippedBestResponseII A B ↔ B = B₁ ∨ B = B₂ := by
  have hitR₁ : penneyAnteWinProb A B₁ = r := (winProb5_eq_iff_mul hne₁ hq hr).mpr hit₁
  have hitR₂ : penneyAnteWinProb A B₂ = r := (winProb5_eq_iff_mul hne₂ hq hr).mpr hit₂
  have hleB := winProb5_le_of_forall hq hr hle
  refine ⟨hitR₁, hitR₂, fun B ↦ ?_⟩
  rw [isFlippedBestResponseII_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hmax⟩
    have hmul := (winProb5_eq_iff_mul hne hq hr).mp
      (le_antisymm (hleB B hne) (hitR₁.symm.trans_le (hmax B₁ hne₁)))
    rcases of_decide_eq_true (forallWordBool_eq_true _ huniq B) with rfl | hneq | rfl | rfl
    · exact absurd rfl hne
    · exact absurd hmul hneq
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hne₁, fun B' hne' ↦ (hleB B' hne').trans_eq hitR₁.symm⟩
    · exact ⟨hne₂, fun B' hne' ↦ (hleB B' hne').trans_eq hitR₂.symm⟩

/-- Verification of best-response strings and maximal Player II winning probabilities in the
flipped Penney-Ante game of length `5` for all `16` strings starting with `H`. -/
theorem table_flipped_optimal_responses_five :
    (penneyAnteWinProb ![true, true, true, true, true] ![true, true, true, true, false] = 1 / 2 ∧
      penneyAnteWinProb ![true, true, true, true, true] ![false, false, false, false, false] =
        1 / 2 ∧
      ∀ B, IsFlippedBestResponseII ![true, true, true, true, true] B ↔
        B = ![true, true, true, true, false] ∨ B = ![false, false, false, false, false]) ∧
    (penneyAnteWinProb ![true, true, true, true, false] ![false, false, false, false, false] =
        31 / 46 ∧
      ∀ B, IsFlippedBestResponseII ![true, true, true, true, false] B ↔
        B = ![false, false, false, false, false]) ∧
    (penneyAnteWinProb ![true, true, true, false, true] ![true, true, false, true, true] = 2 / 3 ∧
      penneyAnteWinProb ![true, true, true, false, true] ![true, true, false, true, false] =
        2 / 3 ∧
      ∀ B, IsFlippedBestResponseII ![true, true, true, false, true] B ↔
        B = ![true, true, false, true, true] ∨ B = ![true, true, false, true, false]) ∧
    (penneyAnteWinProb ![true, true, true, false, false] ![false, false, false, false, false] =
        31 / 44 ∧
      ∀ B, IsFlippedBestResponseII ![true, true, true, false, false] B ↔
        B = ![false, false, false, false, false]) ∧
    (penneyAnteWinProb ![true, true, false, true, true] ![true, true, true, true, true] = 7 / 11 ∧
      ∀ B, IsFlippedBestResponseII ![true, true, false, true, true] B ↔
        B = ![true, true, true, true, true]) ∧
    (penneyAnteWinProb ![true, true, false, true, false] ![true, false, true, false, true] =
        10 / 13 ∧
      ∀ B, IsFlippedBestResponseII ![true, true, false, true, false] B ↔
        B = ![true, false, true, false, true]) ∧
    (penneyAnteWinProb ![true, true, false, false, true] ![true, false, false, true, false] =
        9 / 13 ∧
      ∀ B, IsFlippedBestResponseII ![true, true, false, false, true] B ↔
        B = ![true, false, false, true, false]) ∧
    (penneyAnteWinProb ![true, true, false, false, false] ![false, false, false, false, false] =
        31 / 40 ∧
      ∀ B, IsFlippedBestResponseII ![true, true, false, false, false] B ↔
        B = ![false, false, false, false, false]) ∧
    (penneyAnteWinProb ![true, false, true, true, true] ![true, true, true, true, true] = 3 / 4 ∧
      ∀ B, IsFlippedBestResponseII ![true, false, true, true, true] B ↔
        B = ![true, true, true, true, true]) ∧
    (penneyAnteWinProb ![true, false, true, true, false] ![false, true, true, false, false] =
        17 / 26 ∧
      ∀ B, IsFlippedBestResponseII ![true, false, true, true, false] B ↔
        B = ![false, true, true, false, false]) ∧
    (penneyAnteWinProb ![true, false, true, false, true] ![true, true, true, true, true] = 3 / 5 ∧
      ∀ B, IsFlippedBestResponseII ![true, false, true, false, true] B ↔
        B = ![true, true, true, true, true]) ∧
    (penneyAnteWinProb ![true, false, true, false, false] ![false, true, false, false, true] =
        17 / 24 ∧
      penneyAnteWinProb ![true, false, true, false, false] ![false, true, false, false, false] =
        17 / 24 ∧
      ∀ B, IsFlippedBestResponseII ![true, false, true, false, false] B ↔
        B = ![false, true, false, false, true] ∨ B = ![false, true, false, false, false]) ∧
    (penneyAnteWinProb ![true, false, false, true, true] ![true, true, true, true, true] =
        15 / 22 ∧
      ∀ B, IsFlippedBestResponseII ![true, false, false, true, true] B ↔
        B = ![true, true, true, true, true]) ∧
    (penneyAnteWinProb ![true, false, false, true, false] ![false, false, false, false, false] =
        31 / 48 ∧
      ∀ B, IsFlippedBestResponseII ![true, false, false, true, false] B ↔
        B = ![false, false, false, false, false]) ∧
    (penneyAnteWinProb ![true, false, false, false, true] ![true, true, true, true, true] =
        15 / 23 ∧
      ∀ B, IsFlippedBestResponseII ![true, false, false, false, true] B ↔
        B = ![true, true, true, true, true]) ∧
    (penneyAnteWinProb ![true, false, false, false, false] ![false, false, false, false, false] =
        31 / 32 ∧
      ∀ B, IsFlippedBestResponseII ![true, false, false, false, false] B ↔
        B = ![false, false, false, false, false]) :=
  ⟨flippedBest2 1 2, flippedBest1 31 46, flippedBest2 2 3, flippedBest1 31 44,
   flippedBest1 7 11, flippedBest1 10 13, flippedBest1 9 13, flippedBest1 31 40,
   flippedBest1 3 4, flippedBest1 17 26, flippedBest1 3 5, flippedBest2 17 24,
   flippedBest1 15 22, flippedBest1 31 48, flippedBest1 15 23, flippedBest1 31 32⟩

/-- Counterexample witness for Table 8 (``, row 1 at
`penney-ante-final.tex:1820`): `HHHHH` is ineligible as a distinct response (`B ≠ A`) and has
zero self-play winning probability `penneyAnteWinProb HHHHH HHHHH = 0 ≠ 1 / 2`. -/
theorem table_flipped_optimal_responses_five_counterexample :
    ¬ IsFlippedBestResponseII ![true, true, true, true, true] ![true, true, true, true, true] ∧
      penneyAnteWinProb ![true, true, true, true, true] ![true, true, true, true, true] = 0 := by
  refine ⟨?_, ?_⟩
  · rw [isFlippedBestResponseII_def]
    exact fun h ↦ h.1 rfl
  · simp [penneyAnteWinProb_def, appearsBefore_def]

end TableEight

end Papers.arxiv_2107_06952
