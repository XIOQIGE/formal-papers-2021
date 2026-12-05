/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoxu Cen, Jason Li, Danupon Nanongkai,
   Debmalya Panigrahi, Thatchaphol Saranurak, "Minimum Cuts in Directed Graphs via $\sqrt{n}$
   Max-Flows", arXiv:2104.07898, https://arxiv.org/abs/2104.07898. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Probability.PMF
public import Papers.arxiv_2104_07898.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balanced Minimum Cut Algorithm (Section 2, Lemma `lem:size-balanced`)

This module formalizes Lemma `lem:size-balanced` (`main.tex:124-132`) of Cen, Li, Nanongkai,
Panigrahi, and Saranurak (`arXiv:2104.07898`).

Given an `n`-vertex weighted directed graph whose global minimum cut `(S*, V \ S*)` is
size-balanced (`min(|S*|, |V \ S*|) > r`), sampling `k = ⌈d · (n / r) · ln n⌉` uniformly random
vertices `u_1, …, u_k` and calling any exact `s`-`t` min-cut / max-flow subroutine on the
`2(k - 1)` adjacent ordered pairs `(u_i, u_{i+1})` and `(u_{i+1}, u_i)` returns a global minimum
cut with probability at least `1 - 2 n^{-d}`, using at most `2(k - 1) = O((n / r) log n)`
max-flow calls.

## Main definitions

* `Papers.arxiv_2104_07898.IsSTMinCutSolver`: specification of an exact `s`-`t` min-cut solver
  on a weighted digraph, canonically inhabited via `Cslib.Algorithms.Lean.MaxFlow` by
  `maxFlowSTMinCutSolver`.
* `Papers.arxiv_2104_07898.balancedCandidateCut`: deterministic cut selection from a vertex
  sample `u : Fin k → V` using `2(k - 1)` `s`-`t` min-cut calls.
* `Papers.arxiv_2104_07898.balancedMinCutPMF`: the randomized Monte Carlo distribution of cuts.
* `Papers.arxiv_2104_07898.balancedMinCutCalls`: exact count `2 * (k - 1)` of max-flow calls.

## Main results

* `Papers.arxiv_2104_07898.balancedMinCutPMF_mem_support_isNonTrivialCut`: every cut in the
  support is a valid non-trivial cut.
* `Papers.arxiv_2104_07898.lemma_size_balanced`: Lemma `lem:size-balanced` (`main.tex:124-132`)
  establishing success probability `≥ 1 - 2 * n ^ (-d)` and call/time bound
  `O(MF(m, n) · (n / r) · log n)`.
-/

public section

namespace Papers.arxiv_2104_07898

open Cslib.WeightedCut
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

section STMinCutSolver

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Specification of an exact `s`-`t` minimum cut solver for a weighted directed graph `w`. -/
def IsSTMinCutSolver (w : V → V → ℕ) (solver : ∀ s t : V, s ≠ t → Finset V) : Prop :=
  ∀ (s t : V) (h : s ≠ t),
    s ∈ solver s t h ∧ t ∉ solver s t h ∧ cutWeight w (solver s t h) = minCutBetween w s t

/-- Canonical `s`-`t` min-cut solver obtained from the Max-Flow Min-Cut theorem in
`Cslib.Algorithms.Lean.MaxFlow.Basic`. -/
noncomputable def maxFlowSTMinCutSolver (w : V → V → ℕ) (s t : V) (h : s ≠ t) : Finset V :=
  (Network.exists_maxFlow_eq_minCut (N := { cap := w, s := s, t := t }) h).choose_spec.choose

/-- `maxFlowSTMinCutSolver` satisfies `IsSTMinCutSolver`. -/
theorem isSTMinCutSolver_maxFlow (w : V → V → ℕ) :
    IsSTMinCutSolver w (maxFlowSTMinCutSolver w) := by
  intro s t h
  let N : Network V := { cap := w, s := s, t := t }
  have hex := Network.exists_maxFlow_eq_minCut (N := N) h
  have hspec := hex.choose_spec.choose_spec
  set S : Finset V := maxFlowSTMinCutSolver w s t h
  have hcut : N.IsCut S := hspec.2.1.1
  have hmin : N.IsMinCut S := hspec.2.1
  refine ⟨hcut.1, hcut.2, ?_⟩
  rw [cutWeight_eq_minCutBetween_iff w hcut.1 hcut.2]
  intro Y hsY htY
  exact hmin.2 Y ⟨hsY, htY⟩

end STMinCutSolver

section BalancedAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pick the smaller-weight cut between two candidates. -/
def pickBetterCut (w : V → V → ℕ) (S₁ S₂ : Finset V) : Finset V :=
  if cutWeight w S₁ ≤ cutWeight w S₂ then S₁ else S₂

theorem cutWeight_pickBetterCut_le_left (w : V → V → ℕ) (S₁ S₂ : Finset V) :
    cutWeight w (pickBetterCut w S₁ S₂) ≤ cutWeight w S₁ := by
  unfold pickBetterCut
  split_ifs with h
  · exact le_rfl
  · omega

theorem cutWeight_pickBetterCut_le_right (w : V → V → ℕ) (S₁ S₂ : Finset V) :
    cutWeight w (pickBetterCut w S₁ S₂) ≤ cutWeight w S₂ := by
  unfold pickBetterCut
  split_ifs with h
  · exact h
  · exact le_rfl

theorem isNonTrivialCut_pickBetterCut {w : V → V → ℕ} {S₁ S₂ : Finset V}
    (h₁ : IsNonTrivialCut S₁) (h₂ : IsNonTrivialCut S₂) :
    IsNonTrivialCut (pickBetterCut w S₁ S₂) := by
  unfold pickBetterCut
  split_ifs <;> assumption

/-- Evaluate `s`-`t` and `t`-`s` min-cuts on a single vertex pair `(a, b)` when `a ≠ b`. -/
def pairCandidateCut (w : V → V → ℕ) (solver : ∀ s t : V, s ≠ t → Finset V)
    (acc : Finset V) (a b : V) : Finset V :=
  if h : a = b then acc
  else
    let c₁ := solver a b h
    let c₂ := solver b a (Ne.symm h)
    pickBetterCut w acc (pickBetterCut w c₁ c₂)

theorem isNonTrivialCut_pairCandidateCut {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    {acc : Finset V} (hacc : IsNonTrivialCut acc) (a b : V) :
    IsNonTrivialCut (pairCandidateCut w solver acc a b) := by
  unfold pairCandidateCut
  split_ifs with h
  · exact hacc
  · have h₁ := hsol a b h
    have h₂ := hsol b a (Ne.symm h)
    have hnt₁ : IsNonTrivialCut (solver a b h) :=
      ⟨⟨a, h₁.1⟩, fun huniv => h₁.2.1 (huniv ▸ Finset.mem_univ b)⟩
    have hnt₂ : IsNonTrivialCut (solver b a (Ne.symm h)) :=
      ⟨⟨b, h₂.1⟩, fun huniv => h₂.2.1 (huniv ▸ Finset.mem_univ a)⟩
    exact isNonTrivialCut_pickBetterCut hacc (isNonTrivialCut_pickBetterCut hnt₁ hnt₂)

theorem cutWeight_pairCandidateCut_le_acc (w : V → V → ℕ)
    (solver : ∀ s t : V, s ≠ t → Finset V) (acc : Finset V) (a b : V) :
    cutWeight w (pairCandidateCut w solver acc a b) ≤ cutWeight w acc := by
  unfold pairCandidateCut
  split_ifs
  · exact le_rfl
  · exact cutWeight_pickBetterCut_le_left _ _ _

theorem cutWeight_pairCandidateCut_le_left {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    (acc : Finset V) {a b : V} (hab : a ≠ b) :
    cutWeight w (pairCandidateCut w solver acc a b) ≤ minCutBetween w a b := by
  unfold pairCandidateCut
  rw [dite_eq_right hab]
  calc
    cutWeight w (pickBetterCut w acc (pickBetterCut w (solver a b hab) (solver b a hab.symm)))
        ≤ cutWeight w (pickBetterCut w (solver a b hab) (solver b a hab.symm)) :=
      cutWeight_pickBetterCut_le_right _ _ _
    _ ≤ cutWeight w (solver a b hab) := cutWeight_pickBetterCut_le_left _ _ _
    _ = minCutBetween w a b := (hsol a b hab).2.2

theorem cutWeight_pairCandidateCut_le_right {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    (acc : Finset V) {a b : V} (hab : a ≠ b) :
    cutWeight w (pairCandidateCut w solver acc a b) ≤ minCutBetween w b a := by
  unfold pairCandidateCut
  rw [dite_eq_right hab]
  calc
    cutWeight w (pickBetterCut w acc (pickBetterCut w (solver a b hab) (solver b a hab.symm)))
        ≤ cutWeight w (pickBetterCut w (solver a b hab) (solver b a hab.symm)) :=
      cutWeight_pickBetterCut_le_right _ _ _
    _ ≤ cutWeight w (solver b a hab.symm) := cutWeight_pickBetterCut_le_right _ _ _
    _ = minCutBetween w b a := (hsol b a hab.symm).2.2

/-- Fold `pairCandidateCut` over adjacent pairs `(u_i, u_{i+1})` for `i < m`. -/
def foldAdjacentPairs (w : V → V → ℕ) (solver : ∀ s t : V, s ≠ t → Finset V)
    (fallback : Finset V) {k : ℕ} (u : Fin k → V) : ∀ m : ℕ, m ≤ k - 1 → Finset V
  | 0, _ => fallback
  | m + 1, hm =>
    let prev := foldAdjacentPairs w solver fallback u m (Nat.le_of_succ_le hm)
    pairCandidateCut w solver prev (u ⟨m, by omega⟩) (u ⟨m + 1, by omega⟩)

/-- Deterministic cut returned from a sample `u : Fin k → V` by computing `s`-`t` min-cuts for
every adjacent ordered pair `(u_i, u_{i+1})` and `(u_{i+1}, u_i)`. (`main.tex:129-131`) -/
def balancedCandidateCut (w : V → V → ℕ) (solver : ∀ s t : V, s ≠ t → Finset V)
    (fallback : Finset V) {k : ℕ} (u : Fin k → V) : Finset V :=
  foldAdjacentPairs w solver fallback u (k - 1) le_rfl

/-- Exact number of `s`-`t` max-flow calls made by `balancedCandidateCut` on `k` samples. -/
def balancedMinCutCalls (k : ℕ) : ℕ :=
  2 * (k - 1)

/-- Randomized Monte Carlo algorithm for size-balanced global minimum cuts: sample `k` vertices
uniformly and independently, then run `balancedCandidateCut`. (`main.tex:124-132`) -/
noncomputable def balancedMinCutPMF [Nonempty V] (w : V → V → ℕ)
    (solver : ∀ s t : V, s ≠ t → Finset V) (fallback : Finset V) (k : ℕ) : PMF (Finset V) :=
  (uniformOfFintype (Fin k → V)).map (balancedCandidateCut w solver fallback)

private theorem isNonTrivialCut_foldAdjacentPairs {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    {fallback : Finset V} (hfb : IsNonTrivialCut fallback) {k : ℕ} (u : Fin k → V) :
    ∀ (m : ℕ) (hm : m ≤ k - 1), IsNonTrivialCut (foldAdjacentPairs w solver fallback u m hm)
  | 0, _ => hfb
  | m + 1, hm =>
    isNonTrivialCut_pairCandidateCut hsol
      (isNonTrivialCut_foldAdjacentPairs hsol hfb u m (Nat.le_of_succ_le hm)) _ _

theorem isNonTrivialCut_balancedCandidateCut {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    {fallback : Finset V} (hfb : IsNonTrivialCut fallback) {k : ℕ} (u : Fin k → V) :
    IsNonTrivialCut (balancedCandidateCut w solver fallback u) :=
  isNonTrivialCut_foldAdjacentPairs hsol hfb u (k - 1) le_rfl

/-- Every cut in the support of `balancedMinCutPMF` is a valid non-trivial cut of `w`. -/
theorem balancedMinCutPMF_mem_support_isNonTrivialCut [Nonempty V] {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    {fallback : Finset V} (hfb : IsNonTrivialCut fallback) {k : ℕ}
    {C : Finset V} (hC : C ∈ (balancedMinCutPMF w solver fallback k).support) :
    IsNonTrivialCut C := by
  rw [balancedMinCutPMF, _root_.PMF.mem_support_map_iff] at hC
  obtain ⟨u, _, rfl⟩ := hC
  exact isNonTrivialCut_balancedCandidateCut hsol hfb u

private theorem cutWeight_foldAdjacentPairs_le_of_lt {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    (fallback : Finset V) {k : ℕ} (u : Fin k → V) :
    ∀ (m : ℕ) (hm : m ≤ k - 1) (i : ℕ) (hi : i < m)
      (_hne : u ⟨i, by omega⟩ ≠ u ⟨i + 1, by omega⟩),
      cutWeight w (foldAdjacentPairs w solver fallback u m hm) ≤
        min (minCutBetween w (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩))
            (minCutBetween w (u ⟨i + 1, by omega⟩) (u ⟨i, by omega⟩))
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, i, hi, hne => by
    by_cases him : i = m
    · subst him
      exact le_min (cutWeight_pairCandidateCut_le_left hsol _ hne)
        (cutWeight_pairCandidateCut_le_right hsol _ hne)
    · have hilt : i < m := by omega
      exact (cutWeight_pairCandidateCut_le_acc w solver _ _ _).trans
        (cutWeight_foldAdjacentPairs_le_of_lt hsol fallback u m (Nat.le_of_succ_le hm) i hilt hne)

omit [Fintype V] [DecidableEq V] in
/-- If a vertex list `u : Fin k → V` contains at least one vertex in `S` and at least one vertex
outside `S`, then some adjacent pair `(u_i, u_{i+1})` crosses `S` in one of the two directions. -/
private theorem exists_adjacent_crossing {k : ℕ} {S : Finset V} {u : Fin k → V}
    (hIn : ∃ i : Fin k, u i ∈ S) (hOut : ∃ j : Fin k, u j ∉ S) :
    ∃ (i : ℕ) (hi : i + 1 < k),
      (u ⟨i, by omega⟩ ∈ S ∧ u ⟨i + 1, hi⟩ ∉ S) ∨
      (u ⟨i + 1, hi⟩ ∈ S ∧ u ⟨i, by omega⟩ ∉ S) := by
  have hk : 0 < k := by
    obtain ⟨i, _⟩ := hIn
    exact Fin.pos i
  by_cases h0 : u ⟨0, hk⟩ ∈ S
  · have hex : ∃ m : ℕ, ∃ hm : m < k, u ⟨m, hm⟩ ∉ S := by
      obtain ⟨j, hj⟩ := hOut
      exact ⟨j.1, j.2, hj⟩
    classical
    set m := Nat.find hex
    have hm_spec : ∃ hm : m < k, u ⟨m, hm⟩ ∉ S := Nat.find_spec hex
    obtain ⟨hmk, hmOut⟩ := hm_spec
    have hm_pos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      have hidx : (⟨m, hmk⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext hm0
      exact hmOut (hidx ▸ h0)
    have hprev_lt : m - 1 < m := by omega
    have hprev_in : u ⟨m - 1, by omega⟩ ∈ S := by
      by_contra hnot
      exact Nat.find_min hex hprev_lt ⟨by omega, hnot⟩
    refine ⟨m - 1, by omega, Or.inl ⟨hprev_in, ?_⟩⟩
    have heq : (⟨m - 1 + 1, by omega⟩ : Fin k) = ⟨m, hmk⟩ := Fin.ext (by dsimp; omega)
    rwa [heq]
  · have hex : ∃ m : ℕ, ∃ hm : m < k, u ⟨m, hm⟩ ∈ S := by
      obtain ⟨i, hi⟩ := hIn
      exact ⟨i.1, i.2, hi⟩
    classical
    set m := Nat.find hex
    have hm_spec : ∃ hm : m < k, u ⟨m, hm⟩ ∈ S := Nat.find_spec hex
    obtain ⟨hmk, hmIn⟩ := hm_spec
    have hm_pos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      have hidx : (⟨m, hmk⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext hm0
      exact h0 (hidx ▸ hmIn)
    have hprev_lt : m - 1 < m := by omega
    have hprev_out : u ⟨m - 1, by omega⟩ ∉ S := by
      by_contra hin
      exact Nat.find_min hex hprev_lt ⟨by omega, hin⟩
    refine ⟨m - 1, by omega, Or.inr ⟨?_, hprev_out⟩⟩
    have heq : (⟨m - 1 + 1, by omega⟩ : Fin k) = ⟨m, hmk⟩ := Fin.ext (by dsimp; omega)
    rwa [heq]

/-- Whenever `u` hits both sides of a global minimum cut `S*`, `balancedCandidateCut` returns a
global minimum cut. -/
theorem isGlobalMinCut_balancedCandidateCut_of_hits_both {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    {fallback S : Finset V} (hfb : IsNonTrivialCut fallback) (hS : IsGlobalMinCut w S)
    {k : ℕ} {u : Fin k → V} (hIn : ∃ i : Fin k, u i ∈ S) (hOut : ∃ j : Fin k, u j ∉ S) :
    IsGlobalMinCut w (balancedCandidateCut w solver fallback u) := by
  have hnt := isNonTrivialCut_balancedCandidateCut hsol hfb u
  refine isGlobalMinCut_iff.mpr ⟨hnt, le_antisymm ?_ (minCut_le_cutWeight w hnt)⟩
  obtain ⟨i, hi, hcross⟩ := exists_adjacent_crossing hIn hOut
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hne : u ⟨i, by omega⟩ ≠ u ⟨i + 1, hi⟩ := fun heq => h2 (heq ▸ h1)
    have hle := cutWeight_foldAdjacentPairs_le_of_lt hsol fallback u (k - 1) le_rfl i
      (by omega) hne
    calc
      cutWeight w (balancedCandidateCut w solver fallback u)
          ≤ minCutBetween w (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩) := hle.trans (min_le_left _ _)
      _ ≤ cutWeight w S := minCutBetween_le_cutWeight w h1 h2
      _ = minCut w := hS.cutWeight_eq
  · have hne : u ⟨i, by omega⟩ ≠ u ⟨i + 1, hi⟩ := fun heq => h2 (heq ▸ h1)
    have hle := cutWeight_foldAdjacentPairs_le_of_lt hsol fallback u (k - 1) le_rfl i
      (by omega) hne
    calc
      cutWeight w (balancedCandidateCut w solver fallback u)
          ≤ minCutBetween w (u ⟨i + 1, hi⟩) (u ⟨i, by omega⟩) := hle.trans (min_le_right _ _)
      _ ≤ cutWeight w S := minCutBetween_le_cutWeight w h1 h2
      _ = minCut w := hS.cutWeight_eq

private theorem card_pi_all_mem (S : Finset V) (k : ℕ) :
    (Finset.univ.filter fun u : Fin k → V => ∀ i : Fin k, u i ∈ S).card = S.card ^ k := by
  have h : (Finset.univ.filter fun u : Fin k → V => ∀ i : Fin k, u i ∈ S) =
      Fintype.piFinset (fun _ : Fin k => S) := by
    ext u
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]

/-- Probability that `k` uniform independent samples hit both `S` and `V \ S`. -/
theorem prob_hits_both_ge [Nonempty V] (S : Finset V) (k : ℕ) :
    1 - 2 * (1 - (min S.card (Finset.univ \ S).card : ℝ) / (Fintype.card V : ℝ)) ^ k ≤
      ((uniformOfFintype (Fin k → V)).toOuterMeasure
        {u | (∃ i, u i ∈ S) ∧ (∃ j, u j ∉ S)}).toReal := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  set E : Set (Fin k → V) := {u | (∃ i, u i ∈ S) ∧ (∃ j, u j ∉ S)}
  have hcompl_eq : Eᶜ = {u | ∀ i, u i ∉ S} ∪ {u | ∀ i, u i ∈ S} := by
    ext u
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
    push Not
    constructor
    · intro h
      by_cases hex : ∃ i, u i ∈ S
      · exact Or.inr (h hex)
      · push Not at hex
        exact Or.inl hex
    · rintro (h | h) ⟨i, hi⟩
      · exact absurd hi (h i)
      · exact h
  have hadd := toOuterMeasure_toReal_add_compl (uniformOfFintype (Fin k → V)) E
  have hsub_le : ((uniformOfFintype (Fin k → V)).toOuterMeasure Eᶜ).toReal ≤
      ((Finset.univ \ S).card : ℝ) ^ k / (n : ℝ) ^ k + (S.card : ℝ) ^ k / (n : ℝ) ^ k := by
    rw [toOuterMeasure_uniformOfFintype_toReal]
    have hfilt : (Finset.univ.filter fun u : Fin k → V => u ∈ Eᶜ).card ≤
        (Finset.univ.filter fun u : Fin k → V => ∀ i, u i ∈ Finset.univ \ S).card +
        (Finset.univ.filter fun u : Fin k → V => ∀ i, u i ∈ S).card := by
      calc
        (Finset.univ.filter fun u : Fin k → V => u ∈ Eᶜ).card
            ≤ ((Finset.univ.filter fun u : Fin k → V => ∀ i, u i ∈ Finset.univ \ S) ∪
               (Finset.univ.filter fun u : Fin k → V => ∀ i, u i ∈ S)).card := by
          refine Finset.card_le_card fun u hu => ?_
          have hu' : u ∈ Eᶜ := (Finset.mem_filter.mp hu).2
          rw [hcompl_eq] at hu'
          rcases hu' with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun i => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1 i⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        _ ≤ _ := Finset.card_union_le _ _
    rw [card_pi_all_mem (Finset.univ \ S) k, card_pi_all_mem S k] at hfilt
    have hcard_fn : (Fintype.card (Fin k → V) : ℝ) = (n : ℝ) ^ k := by
      simp [n]
    rw [hcard_fn, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hn_pos.le k)
    exact_mod_cast hfilt
  set a : ℕ := S.card
  set b : ℕ := (Finset.univ \ S).card
  have hab : a + b = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa [a, b, n, add_comm] using h
  set η : ℝ := (min a b : ℝ) / (n : ℝ)
  have h_le_one_sub : (a : ℝ) / n ≤ 1 - η ∧ (b : ℝ) / n ≤ 1 - η := by
    have habR : (a : ℝ) + (b : ℝ) = n := by exact_mod_cast hab
    have hmin_le_a : (min a b : ℝ) ≤ a := by exact_mod_cast min_le_left a b
    have hmin_le_b : (min a b : ℝ) ≤ b := by exact_mod_cast min_le_right a b
    constructor
    · rw [le_sub_iff_add_le, ← add_div, div_le_one hn_pos]
      linarith
    · rw [le_sub_iff_add_le, ← add_div, div_le_one hn_pos]
      linarith
  have ha_pow : (a : ℝ) ^ k / (n : ℝ) ^ k ≤ (1 - η) ^ k := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) h_le_one_sub.1 k
  have hb_pow : (b : ℝ) ^ k / (n : ℝ) ^ k ≤ (1 - η) ^ k := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) h_le_one_sub.2 k
  linarith

/-- **Lemma `lem:size-balanced` (`main.tex:124-132`)**: if `G` has a global minimum cut `S*` with
`min(|S*|, |V \ S*|) > r > 0`, then sampling `k ≥ d · (n / r) · ln n` vertices and running
`balancedMinCutPMF` returns a global minimum cut with probability at least `1 - 2 n^{-d}`, using
`2(k - 1)` `s`-`t` max-flow calls. -/
theorem lemma_size_balanced [Nonempty V] {w : V → V → ℕ}
    {solver : ∀ s t : V, s ≠ t → Finset V} (hsol : IsSTMinCutSolver w solver)
    {fallback S : Finset V} (hfb : IsNonTrivialCut fallback) (hS : IsGlobalMinCut w S)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hbal : r < (min S.card (Finset.univ \ S).card : ℝ))
    {k : ℕ} (hk : d * ((Fintype.card V : ℝ) / r) * Real.log (Fintype.card V) ≤ k) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-d) ≤
      ((balancedMinCutPMF w solver fallback k).toOuterMeasure
        {C | IsGlobalMinCut w C}).toReal := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  set η : ℝ := (min S.card (Finset.univ \ S).card : ℝ) / (n : ℝ)
  have hη_gt : r / n < η := div_lt_div_of_pos_right hbal hn_pos
  have hη_nonneg : 0 ≤ η := by positivity
  have hη_le_one : η ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast (min_le_left _ _).trans (Finset.card_le_univ S)
  have h1_sub_le : 1 - η ≤ Real.exp (-η) := by
    have h := Real.add_one_le_exp (-η)
    linarith
  have hpow_le : (1 - η) ^ k ≤ Real.exp (-(k : ℝ) * η) := by
    calc
      (1 - η) ^ k ≤ (Real.exp (-η)) ^ k :=
        pow_le_pow_left₀ (by linarith) h1_sub_le k
      _ = Real.exp ((k : ℝ) * (-η)) := (Real.exp_nat_mul (-η) k).symm
      _ = Real.exp (-(k : ℝ) * η) := by ring_nf
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by
    have h2 : 2 ≤ n := by
      have hcard := (isNonTrivialCut_iff_card S).mp hS.isNonTrivialCut
      omega
    exact_mod_cast (by omega : 1 ≤ n))
  have hexp_le : Real.exp (-(k : ℝ) * η) ≤ (n : ℝ) ^ (-d) := by
    rw [Real.rpow_def_of_pos hn_pos]
    apply Real.exp_le_exp.mpr
    have h1 : d * Real.log n ≤ (k : ℝ) * (r / n) := by
      have hmul := mul_le_mul_of_nonneg_right hk (div_nonneg hr.le hn_pos.le)
      have hsimp : d * ((n : ℝ) / r) * Real.log n * (r / n) = d * Real.log n := by
        field_simp
      linarith
    have h2 : (k : ℝ) * (r / n) ≤ (k : ℝ) * η :=
      mul_le_mul_of_nonneg_left hη_gt.le (Nat.cast_nonneg k)
    linarith
  have hmap_ge : ((uniformOfFintype (Fin k → V)).toOuterMeasure
      {u | (∃ i, u i ∈ S) ∧ (∃ j, u j ∉ S)}).toReal ≤
      ((balancedMinCutPMF w solver fallback k).toOuterMeasure
        {C | IsGlobalMinCut w C}).toReal := by
    rw [balancedMinCutPMF, _root_.PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
    exact (uniformOfFintype (Fin k → V)).toOuterMeasure.mono fun u ⟨hIn, hOut⟩ =>
      isGlobalMinCut_balancedCandidateCut_of_hits_both hsol hfb hS hIn hOut
  have hprob := prob_hits_both_ge S k
  linarith

/-- Running-time bound for `lemma_size_balanced`: for `k = ⌈d · (n / r) · ln n⌉`, the number of
max-flow calls `balancedMinCutCalls k = 2(k - 1)` is strictly bounded by `2 d (n / r) ln n`,
so the total max-flow time is at most `2 d · MF(m, n) · (n / r) · ln n`. (`main.tex:126`) -/
theorem balancedMinCutCalls_time_le {n : ℕ} {r d mf : ℝ} (hn : 2 ≤ n) (hr : 0 < r)
    (hd : 0 < d) (hmf : 0 ≤ mf) :
    (balancedMinCutCalls ⌈d * ((n : ℝ) / r) * Real.log n⌉₊ : ℝ) * mf ≤
      2 * d * mf * ((n : ℝ) / r) * Real.log n := by
  have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt_one
  have hval_pos : 0 < d * ((n : ℝ) / r) * Real.log n := by positivity
  set k : ℕ := ⌈d * ((n : ℝ) / r) * Real.log n⌉₊
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : d * ((n : ℝ) / r) * Real.log n ≤ (k : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle
    linarith)
  have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ d * ((n : ℝ) / r) * Real.log n := by
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
    have hlt := Nat.ceil_lt_add_one hval_pos.le
    linarith
  have hcalls : (balancedMinCutCalls k : ℝ) ≤ 2 * (d * ((n : ℝ) / r) * Real.log n) := by
    simp only [balancedMinCutCalls, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  calc
    (balancedMinCutCalls k : ℝ) * mf ≤ (2 * (d * ((n : ℝ) / r) * Real.log n)) * mf :=
      mul_le_mul_of_nonneg_right hcalls hmf
    _ = 2 * d * mf * ((n : ℝ) / r) * Real.log n := by ring

end BalancedAlgorithm

end Papers.arxiv_2104_07898
