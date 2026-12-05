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

public import Papers.arxiv_2104_07898.ArborescencePacking
public import Papers.arxiv_2104_07898.BalancedCut
public import Papers.arxiv_2104_07898.TreeMincut

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Directed Minimum Cut Algorithm (Sections 1–2, Theorem `thm:main`)

This module assembles the complete randomized Monte Carlo directed minimum cut algorithm of Cen,
Li, Nanongkai, Panigrahi, and Saranurak (`arXiv:2104.07898`, Sections 1–2, `main.tex:79-85,
110-148`) unconditionally under standard Lean axioms, combining:

1. **Zero-cut reachability check (`zeroCutCandidate`)**: deterministically finds a zero-weight
   non-trivial cut whenever `minCut w = 0`, using zero max-flow calls.
2. **Case 1 — Balanced mincut (`BalancedCut.lean`, Lemma `lem:size-balanced`)**: runs
   `balancedMinCutPMF` with threshold `r = θ √n / log n` and `k = ⌈(c + 2)(n / r) log n⌉₊`
   (`O(√n log² n)` `s`-`t` max-flow calls).
3. **Case 2 — Unbalanced mincut (`Sparsification.lean`, `ArborescencePacking.lean`,
   `TreeMincut.lean`)**: fixes an arbitrary root `s₀`, loops over `O(B log n)` power-of-two guesses
   `2^j` for `λ` in both `w` and `revWeights w`, samples `L = O((c + 2) log n)` arborescences via
   `treePackingPMF` (`Lemma thm:tree-packing`), and evaluates `treeMinCutAlg` (`Algorithm alg:tree`,
   `Theorem thm:tree-alg`) on each arborescence.
4. **Main correctness and complexity (`theorem_main_nonasymptotic`, `theorem_main_correct_whp`,
   `theorem_main_complexity`)**: proves high-probability exactness (`≥ 1 - n^(-c)` for all
   sufficiently large `n`) using `Õ(√n)` black-box max-flow calls and `Õ(√n)` min-arborescence
   calls, yielding total time `Õ(m √n + MF(m, n) √n)` and `Õ(m √n + n^2)` when
   `MF(m, n) = Õ(m + n^(3/2))`.
5. **Non-vacuity witnesses**: instantiates all headline theorems unconditionally on a concrete
   4-vertex asymmetric digraph (`witnessGraph`) and an unbounded directed-cycle family
   (`cycleGraph`), using the verified canonical oracles `maxFlowSTMinCutSolver`,
   `edmondsMinArbOracle`, and `canonicalMaxFlowOracle`.

## Main definitions

* `Papers.arxiv_2104_07898.zeroCutCandidate`: deterministic `O(m)` zero-mincut check.
* `Papers.arxiv_2104_07898.balThreshold`, `balSampleCount`, `numLamGuesses`, `numArbSamples`:
  algorithm parameters for Sections 2–5.
* `Papers.arxiv_2104_07898.directedMinCutPMF`: complete Section 2 randomized Monte Carlo
  algorithm (`main.tex:120-147`).
* `Papers.arxiv_2104_07898.directedMinCutMaxFlowCalls`, `directedMinCutMinArbCalls`: exact
  oracle call counts.

## Main results

* `Papers.arxiv_2104_07898.theorem_main_nonasymptotic`: exact finite-`n` success-probability lower
  bound for all `n ≥ 2`.
* `Papers.arxiv_2104_07898.theorem_main_correct_whp`: high-probability correctness part of
  Theorem `thm:main` (`main.tex:82-85`).
* `Papers.arxiv_2104_07898.theorem_main_complexity`: `Õ(√n)` oracle call bounds and
  `Õ(m √n + MF(m, n) √n)` / `Õ(m √n + n^2)` complexity part of Theorem `thm:main`
  (`main.tex:79-85, 147`).
* `Papers.arxiv_2104_07898.nonvacuity_concrete_digraph`,
  `Papers.arxiv_2104_07898.nonvacuity_asymptotic_whp`: unconditional joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2104_07898

open Cslib.WeightedCut
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

section ZeroCutAndReversal

private def PosReach {V : Type*} (w : V → V → ℕ) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < w a b) u v

private noncomputable def posReachSet {V : Type*} [Fintype V] (w : V → V → ℕ) (s : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => PosReach w s v

private theorem cutWeight_posReachSet_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (s : V) : cutWeight w (posReachSet w s) = 0 := by
  classical
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  have huR : PosReach w s u := (Finset.mem_filter.mp hu).2
  have hvNotR : ¬ PosReach w s v := fun hr =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩)
  by_contra hne
  exact hvNotR (huR.tail (Nat.pos_of_ne_zero hne))

private theorem posReachSet_subset_of_cutWeight_zero {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℕ} {S : Finset V} {s : V} (hs : s ∈ S) (hzero : cutWeight w S = 0) :
    posReachSet w s ⊆ S := by
  classical
  have hmem : ∀ v, PosReach w s v → v ∈ S := by
    intro v hr
    induction hr with
    | refl => exact hs
    | @tail a b _ hab ih =>
      by_contra hbS
      have hge : w a b ≤ cutWeight w S := by
        calc
          w a b ≤ ∑ y ∈ Finset.univ \ S, w a y :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbS⟩)
          _ ≤ ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, w x y :=
            Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.univ \ S, w x y)
              (fun _ _ => Nat.zero_le _) ih
      omega
  intro v hv
  exact hmem v (Finset.mem_filter.mp hv).2

/-- Deterministic `O(m)` zero-mincut check: tests forward and backward reachability from `s₀ = 0`;
returns a zero-weight non-trivial cut whenever `w` is not strongly connected, and `{s₀}` otherwise.
-/
noncomputable def zeroCutCandidate {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin n → ℕ) : Finset (Fin n) :=
  let s₀ : Fin n := ⟨0, by omega⟩
  if posReachSet w s₀ ≠ Finset.univ then posReachSet w s₀
  else if posReachSet (revWeights w) s₀ ≠ Finset.univ then
    Finset.univ \ posReachSet (revWeights w) s₀
  else {s₀}

/-- `zeroCutCandidate` always produces a non-trivial cut. -/
theorem isNonTrivialCut_zeroCutCandidate {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin n → ℕ) :
    IsNonTrivialCut (zeroCutCandidate hn w) := by
  classical
  let s₀ : Fin n := ⟨0, by omega⟩
  have hmem_fwd : s₀ ∈ posReachSet w s₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, Relation.ReflTransGen.refl⟩
  have hmem_rev : s₀ ∈ posReachSet (revWeights w) s₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, Relation.ReflTransGen.refl⟩
  unfold zeroCutCandidate
  dsimp only
  split_ifs with h1 h2
  · exact ⟨⟨s₀, hmem_fwd⟩, h1⟩
  · exact isNonTrivialCut_compl ⟨⟨s₀, hmem_rev⟩, h2⟩
  · exact (isSCut_singleton (by simpa using hn) s₀).isNonTrivialCut

/-- Whenever `minCut w = 0`, `zeroCutCandidate` finds a global minimum cut deterministically. -/
theorem isGlobalMinCut_zeroCutCandidate_of_eq_zero {n : ℕ} (hn : 2 ≤ n) {w : Fin n → Fin n → ℕ}
    (h0 : minCut w = 0) : IsGlobalMinCut w (zeroCutCandidate hn w) := by
  classical
  have hnt := isNonTrivialCut_zeroCutCandidate hn w
  refine isGlobalMinCut_iff.mpr ⟨hnt, ?_⟩
  rw [h0]
  let s₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨S, hS_min⟩ := exists_isGlobalMinCut (by simpa using hn : 2 ≤ Fintype.card (Fin n)) w
  have hS0 : cutWeight w S = 0 := hS_min.cutWeight_eq.trans h0
  unfold zeroCutCandidate
  dsimp only
  split_ifs with h1 h2
  · exact cutWeight_posReachSet_eq_zero w s₀
  · rw [← cutWeight_revWeights w (posReachSet (revWeights w) s₀)]
    exact cutWeight_posReachSet_eq_zero (revWeights w) s₀
  · exfalso
    push Not at h1 h2
    by_cases hs : s₀ ∈ S
    · have hsub := posReachSet_subset_of_cutWeight_zero hs hS0
      rw [h1] at hsub
      exact hS_min.isNonTrivialCut.2
        (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
    · have hs' : s₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₀, hs⟩
      have hS'0 : cutWeight (revWeights w) (Finset.univ \ S) = 0 := by
        rw [cutWeight_revWeights, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S), hS0]
      have hsub := posReachSet_subset_of_cutWeight_zero hs' hS'0
      rw [h2] at hsub
      obtain ⟨x, hxS⟩ := hS_min.isNonTrivialCut.1
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_univ x))).2 hxS

/-- Reversing all directed edges preserves the global minimum cut value (`main.tex:138`). -/
theorem minCut_revWeights {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (w : V → V → ℕ) :
    minCut (revWeights w) = minCut w := by
  apply le_antisymm
  · obtain ⟨S, hS_nt, hS_eq⟩ := exists_minCut_achiever hV w
    rw [← hS_eq]
    have hcw : cutWeight (revWeights w) (Finset.univ \ S) = cutWeight w S := by
      rw [cutWeight_revWeights, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
    rw [← hcw]
    exact minCut_le_cutWeight (revWeights w) (isNonTrivialCut_compl hS_nt)
  · obtain ⟨S, hS_nt, hS_eq⟩ := exists_minCut_achiever hV (revWeights w)
    rw [← hS_eq, cutWeight_revWeights]
    exact minCut_le_cutWeight w (isNonTrivialCut_compl hS_nt)

/-- The complement of a global minimum cut in `w` is a global minimum cut in `revWeights w`. -/
theorem isGlobalMinCut_revWeights_compl {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {w : V → V → ℕ} {S : Finset V} (hS : IsGlobalMinCut w S) :
    IsGlobalMinCut (revWeights w) (Finset.univ \ S) := by
  refine isGlobalMinCut_iff.mpr ⟨isNonTrivialCut_compl hS.isNonTrivialCut, ?_⟩
  rw [cutWeight_revWeights, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S), hS.cutWeight_eq,
    minCut_revWeights hV w]

/-- The complement of a global minimum cut in `revWeights w` is a global minimum cut in `w`. -/
theorem isGlobalMinCut_of_revWeights_compl {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {w : V → V → ℕ} {S : Finset V}
    (hS : IsGlobalMinCut (revWeights w) S) :
    IsGlobalMinCut w (Finset.univ \ S) := by
  refine isGlobalMinCut_iff.mpr ⟨isNonTrivialCut_compl hS.isNonTrivialCut, ?_⟩
  rw [← cutWeight_revWeights, hS.cutWeight_eq, minCut_revWeights hV w]

end ZeroCutAndReversal

section MainDirectedMinCutAlgorithm

/-- Balance threshold `r = θ · √n / log n` separating Case 1 (balanced) and Case 2 (unbalanced)
in Section 2 (`main.tex:123, 134, 173`) with `ε = 1 / 10`. -/
noncomputable def balThreshold (n : ℕ) : ℝ :=
  sparsifyTheta (1 / 10) * Real.sqrt n / Real.log n

/-- Number of vertices `k = ⌈(c + 2) · (n / r) · log n⌉₊` sampled in Case 1 (`main.tex:129`). -/
noncomputable def balSampleCount (n : ℕ) (c : ℝ) : ℕ :=
  ⌈(c + 2) * ((n : ℝ) / balThreshold n) * Real.log n⌉₊

/-- Number of power-of-two mincut guesses `J = (B + 2)(⌊log₂ n⌋ + 1) + 1` covering `[1, n^(B+2)]`
for polynomially bounded weights (`main.tex:113, 140`). -/
@[expose] def numLamGuesses (n B : ℕ) : ℕ :=
  (B + 2) * (Nat.log 2 n + 1) + 1

/-- Number of arborescences `L = ⌈(c + 2) · log n / log 2⌉₊ + 1` sampled per guess and direction
in Case 2 (`main.tex:140, 145`). -/
noncomputable def numArbSamples (n : ℕ) (c : ℝ) : ℕ :=
  ⌈(c + 2) * Real.log n / Real.log 2⌉₊ + 1

private theorem balThreshold_pos {n : ℕ} (hn : 2 ≤ n) : 0 < balThreshold n := by
  unfold balThreshold
  have hθ := sparsifyTheta_pos (by norm_num : (0 : ℝ) < 1 / 10)
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  positivity

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

private theorem exists_lamGuess_idx {n B : ℕ} (hn : 2 ≤ n) {w : Fin n → Fin n → ℕ}
    (hB : PolyBoundedWeights w B) (hlam_pos : 0 < minCut w) :
    ∃ j : Fin (numLamGuesses n B),
      ((minCut w : ℕ) : ℝ) ≤ (2 : ℝ) ^ j.1 ∧ (2 : ℝ) ^ j.1 ≤ 2 * ((minCut w : ℕ) : ℝ) := by
  set lam := minCut w
  have hlam_le : lam ≤ n ^ (B + 2) := by
    have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
    have h1 := minCut_le_totalWeight hcard w
    have h2 := totalWeight_le_of_polyBounded hB
    simpa [Fintype.card_fin] using h1.trans h2
  set j : ℕ := Nat.log 2 lam + 1
  have hj_lt : j < numLamGuesses n B := by
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hpow_lt : n ^ (B + 2) < 2 ^ ((B + 2) * (Nat.log 2 n + 1)) := by
      calc
        n ^ (B + 2) < (2 ^ (Nat.log 2 n + 1)) ^ (B + 2) :=
          Nat.pow_lt_pow_left hn_lt (by omega)
        _ = 2 ^ ((Nat.log 2 n + 1) * (B + 2)) := (pow_mul 2 _ _).symm
        _ = 2 ^ ((B + 2) * (Nat.log 2 n + 1)) := by rw [Nat.mul_comm]
    have hlog_lt : Nat.log 2 lam < (B + 2) * (Nat.log 2 n + 1) :=
      (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (Nat.ne_of_gt hlam_pos)).mpr
        (lt_of_le_of_lt hlam_le hpow_lt)
    dsimp only [j, numLamGuesses]
    omega
  refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
  · have hlt : lam < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) lam
    exact_mod_cast hlt.le
  · have hle : 2 ^ Nat.log 2 lam ≤ lam :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt hlam_pos)
    have h2 : 2 ^ j ≤ 2 * lam := by
      dsimp only [j]
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 hle
    exact_mod_cast h2

/-- Finite set of all non-trivial candidate cuts evaluated by the Section 2 algorithm from:
(0) `zeroCutCandidate`, (1) the balanced-case candidate `C_bal`, and (2) all `treeMinCutAlg`
outputs across all guesses `j : Fin J`, samples `l : Fin L`, and both edge orientations. -/
noncomputable def directedMinCutCandidates {n B : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (w : Fin n → Fin n → ℕ)
    (mfOracle : (N : Network (Option (Fin n))) → N.s ≠ N.t → N.Flow)
    (C_bal : Finset (Fin n))
    (As_fwd As_rev : Fin (numLamGuesses n B) → Fin (numArbSamples n c) →
      SArb (Fin n) ⟨0, by omega⟩) :
    Finset (Finset (Fin n)) := by
  classical
  let s₀ : Fin n := ⟨0, by omega⟩
  let c0 := zeroCutCandidate hn w
  let cBal := if IsNonTrivialCut C_bal then C_bal else c0
  let fwdCands : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin (numLamGuesses n B) × Fin (numArbSamples n c))).image fun p =>
      treeMinCutAlg w s₀ (As_fwd p.1 p.2).toDigraph mfOracle
  let revCands : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin (numLamGuesses n B) × Fin (numArbSamples n c))).image fun p =>
      Finset.univ \ treeMinCutAlg (revWeights w) s₀ (As_rev p.1 p.2).toDigraph mfOracle
  exact insert c0 (insert cBal (fwdCands ∪ revCands))

/-- Deterministic cut combiner returning a minimum-weight candidate from
`directedMinCutCandidates`. (`main.tex:121, 138`) -/
noncomputable def combineDirectedMinCut {n B : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (w : Fin n → Fin n → ℕ)
    (mfOracle : (N : Network (Option (Fin n))) → N.s ≠ N.t → N.Flow)
    (C_bal : Finset (Fin n))
    (As_fwd As_rev : Fin (numLamGuesses n B) → Fin (numArbSamples n c) →
      SArb (Fin n) ⟨0, by omega⟩) :
    Finset (Fin n) :=
  let cands := directedMinCutCandidates hn c w mfOracle C_bal As_fwd As_rev
  have hne : cands.Nonempty := ⟨zeroCutCandidate hn w, Finset.mem_insert_self _ _⟩
  (Finset.exists_min_image cands (cutWeight w) hne).choose

private theorem isNonTrivialCut_combineDirectedMinCut {n B : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (w : Fin n → Fin n → ℕ)
    {mfOracle : (N : Network (Option (Fin n))) → N.s ≠ N.t → N.Flow}
    (hmf : IsMaxFlowOracle (Fin n) mfOracle)
    (C_bal : Finset (Fin n))
    (As_fwd As_rev : Fin (numLamGuesses n B) → Fin (numArbSamples n c) →
      SArb (Fin n) ⟨0, by omega⟩) :
    IsNonTrivialCut (combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev) := by
  classical
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  let cands := directedMinCutCandidates hn c w mfOracle C_bal As_fwd As_rev
  have hne : cands.Nonempty := ⟨zeroCutCandidate hn w, Finset.mem_insert_self _ _⟩
  have hmem := (Finset.exists_min_image cands (cutWeight w) hne).choose_spec.1
  change combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev ∈ cands at hmem
  rcases Finset.mem_insert.mp hmem with hEq | hmem
  · rw [hEq]
    exact isNonTrivialCut_zeroCutCandidate hn w
  · rcases Finset.mem_insert.mp hmem with hEq | hmem
    · rw [hEq]
      split_ifs with h
      · exact h
      · exact isNonTrivialCut_zeroCutCandidate hn w
    · rcases Finset.mem_union.mp hmem with hmem | hmem
      · obtain ⟨p, _, hEq⟩ := Finset.mem_image.mp hmem
        rw [← hEq]
        exact (theorem_tree_alg hcard w ⟨0, by omega⟩
          (As_fwd p.1 p.2).isSArborescence hmf).1.isNonTrivialCut
      · obtain ⟨p, _, hEq⟩ := Finset.mem_image.mp hmem
        rw [← hEq]
        exact isNonTrivialCut_compl
          (theorem_tree_alg hcard (revWeights w) ⟨0, by omega⟩
            (As_rev p.1 p.2).isSArborescence hmf).1.isNonTrivialCut

private theorem isGlobalMinCut_combineDirectedMinCut_of_mem {n B : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (w : Fin n → Fin n → ℕ)
    {mfOracle : (N : Network (Option (Fin n))) → N.s ≠ N.t → N.Flow}
    (hmf : IsMaxFlowOracle (Fin n) mfOracle)
    (C_bal : Finset (Fin n))
    (As_fwd As_rev : Fin (numLamGuesses n B) → Fin (numArbSamples n c) →
      SArb (Fin n) ⟨0, by omega⟩)
    {A : Finset (Fin n)}
    (hA_mem : A ∈ directedMinCutCandidates hn c w mfOracle C_bal As_fwd As_rev)
    (hA_min : IsGlobalMinCut w A) :
    IsGlobalMinCut w (combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev) := by
  classical
  have hout_nt := isNonTrivialCut_combineDirectedMinCut hn c w hmf C_bal As_fwd As_rev
  let cands := directedMinCutCandidates hn c w mfOracle C_bal As_fwd As_rev
  have hne : cands.Nonempty := ⟨zeroCutCandidate hn w, Finset.mem_insert_self _ _⟩
  have hle := (Finset.exists_min_image cands (cutWeight w) hne).choose_spec.2 A hA_mem
  have hmin_le : minCut w ≤
      cutWeight w (combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev) :=
    minCut_le_cutWeight w hout_nt
  refine isGlobalMinCut_iff.mpr ⟨hout_nt, ?_⟩
  have hA_eq := hA_min.cutWeight_eq
  change cutWeight w (combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev) ≤
    cutWeight w A at hle
  omega

/-- **Complete Section 2 Randomized Directed Min-Cut Algorithm (`main.tex:120-147`)**:
independently runs Case 1 (`balancedMinCutPMF`) and Case 2 (`treePackingPMF` across all `J`
power-of-two guesses in both `w` and `revWeights w`), applies `treeMinCutAlg` to every sampled
arborescence, and returns the minimum-weight non-trivial cut among all candidates (including the
deterministic `O(m)` zero-mincut check). Parameterized by black-box `s`-`t` min-cut, min-cost
arborescence, and max-flow oracles (canonically instantiated by `maxFlowSTMinCutSolver`,
`edmondsMinArbOracle`, and `canonicalMaxFlowOracle`). -/
noncomputable def directedMinCutPMF {n : ℕ} (hn : 2 ≤ n) (B : ℕ) (c : ℝ)
    (w : Fin n → Fin n → ℕ)
    (stSolver : ∀ u v : Fin n, u ≠ v → Finset (Fin n))
    (arbOracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) →
      Option (SArb (Fin n) s))
    (mfOracle : (N : Network (Option (Fin n))) → N.s ≠ N.t → N.Flow) :
    PMF (Finset (Fin n)) :=
  let s₀ : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨s₀⟩
  let P_bal := balancedMinCutPMF w stSolver {s₀} (balSampleCount n c)
  let P_fwd := pi fun j : Fin (numLamGuesses n B) =>
    treePackingPMF (by omega : 1 ≤ n) arbOracle w ((2 : ℝ) ^ j.1) s₀ (numArbSamples n c)
  let P_rev := pi fun j : Fin (numLamGuesses n B) =>
    treePackingPMF (by omega : 1 ≤ n) arbOracle (revWeights w) ((2 : ℝ) ^ j.1) s₀
      (numArbSamples n c)
  P_bal.bind fun C_bal =>
    P_fwd.bind fun As_fwd =>
      P_rev.map fun As_rev =>
        combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev

/-- Every output in the support of `directedMinCutPMF` is a valid non-trivial cut. -/
theorem directedMinCutPMF_mem_support_isNonTrivialCut {n : ℕ} (hn : 2 ≤ n) (B : ℕ) (c : ℝ)
    (w : Fin n → Fin n → ℕ)
    {stSolver : ∀ u v : Fin n, u ≠ v → Finset (Fin n)}
    {arbOracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) →
      Option (SArb (Fin n) s)}
    {mfOracle : (N : Network (Option (Fin n))) → N.s ≠ N.t → N.Flow}
    (hmf : IsMaxFlowOracle (Fin n) mfOracle)
    {C : Finset (Fin n)}
    (hC : C ∈ (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).support) :
    IsNonTrivialCut C := by
  simp only [directedMinCutPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hC
  obtain ⟨C_bal, _, As_fwd, _, As_rev, _, rfl⟩ := hC
  exact isNonTrivialCut_combineDirectedMinCut hn c w hmf C_bal As_fwd As_rev

private theorem toOuterMeasure_bind_ge_of_forall {α β : Type*} (P : PMF α) (Q : α → PMF β)
    (E : Set α) (G : Set β) (h : ∀ a ∈ E, (Q a).toOuterMeasure G = 1) :
    P.toOuterMeasure E ≤ (P.bind Q).toOuterMeasure G := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ E
  · simp [Set.indicator, ha, h a ha]
  · simp [Set.indicator, ha]

private theorem toOuterMeasure_bind_const_ge {α β : Type*} (P : PMF α) (Q : α → PMF β)
    (G : Set β) (r : ENNReal) (h : ∀ a, r ≤ (Q a).toOuterMeasure G) :
    r ≤ (P.bind Q).toOuterMeasure G := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    r = (∑' a, P a) * r := by rw [P.tsum_coe, one_mul]
    _ = ∑' a, P a * r := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' a, P a * (Q a).toOuterMeasure G :=
      tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le

/-- **Non-asymptotic correctness bound for Theorem `thm:main` (`main.tex:82-85, 120-147`)**:
for every `n ≥ 2`, `B : ℕ`, `c > 0`, polynomially bounded weighted digraph `w` on `Fin n`, and any
valid `s`-`t` min-cut, min-cost arborescence, and max-flow oracles, `directedMinCutPMF` returns a
global minimum cut with probability at least
`1 - max (2 n^(-(c+2))) (4 exp(-√n / 4800) + (1 / 2)^L)`. -/
theorem theorem_main_nonasymptotic {n : ℕ} (hn : 2 ≤ n) {B : ℕ} {c : ℝ} (hc : 0 < c)
    {w : Fin n → Fin n → ℕ} (hB : PolyBoundedWeights w B)
    {stSolver : ∀ u v : Fin n, u ≠ v → Finset (Fin n)} (hst : IsSTMinCutSolver w stSolver)
    {arbOracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) →
      Option (SArb (Fin n) s)} (harb : IsMinArbOracle n arbOracle)
    {mfOracle : (N : Network (Option (Fin n))) → N.s ≠ N.t → N.Flow}
    (hmf : IsMaxFlowOracle (Fin n) mfOracle) :
    1 - max (2 * (n : ℝ) ^ (-(c + 2)))
        (4 * Real.exp (-(Real.sqrt n / 4800)) + (1 / 2 : ℝ) ^ numArbSamples n c) ≤
      ((directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure
        {C | IsGlobalMinCut w C}).toReal := by
  classical
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  let s₀ : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨s₀⟩
  let P_bal := balancedMinCutPMF w stSolver {s₀} (balSampleCount n c)
  let P_fwd := pi fun j : Fin (numLamGuesses n B) =>
    treePackingPMF (by omega : 1 ≤ n) arbOracle w ((2 : ℝ) ^ j.1) s₀ (numArbSamples n c)
  let P_rev := pi fun j : Fin (numLamGuesses n B) =>
    treePackingPMF (by omega : 1 ≤ n) arbOracle (revWeights w) ((2 : ℝ) ^ j.1) s₀
      (numArbSamples n c)
  let Good : Set (Finset (Fin n)) := {C | IsGlobalMinCut w C}
  -- Case 0: `minCut w = 0` is solved with probability `1` by `zeroCutCandidate`
  by_cases hlam0 : minCut w = 0
  · have hzero_min : IsGlobalMinCut w (zeroCutCandidate hn w) :=
      isGlobalMinCut_zeroCutCandidate_of_eq_zero hn hlam0
    have hall : ∀ (C_bal : Finset (Fin n))
        (As_fwd As_rev : Fin (numLamGuesses n B) → Fin (numArbSamples n c) → SArb (Fin n) s₀),
        combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev ∈ Good :=
      fun C_bal As_fwd As_rev =>
        isGlobalMinCut_combineDirectedMinCut_of_mem hn c w hmf C_bal As_fwd As_rev
          (Finset.mem_insert_self _ _) hzero_min
    have hprob1 : (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good =
        1 := by
      have hsub : (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).support ⊆ Good := by
        intro C hC
        simp only [directedMinCutPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hC
        obtain ⟨C_bal, _, As_fwd, _, As_rev, _, rfl⟩ := hC
        exact hall C_bal As_fwd As_rev
      have hge : (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure
          (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).support ≤
          (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good :=
        (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure.mono hsub
      have hsupp1 : (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure
          (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).support = 1 := by
        rw [PMF.toOuterMeasure_apply]
        calc
          ∑' x, (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).support.indicator
              (fun y => directedMinCutPMF hn B c w stSolver arbOracle mfOracle y) x
              = ∑' x, directedMinCutPMF hn B c w stSolver arbOracle mfOracle x := by
                refine tsum_congr fun x => ?_
                by_cases hx : x ∈ (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).support
                · simp [Set.indicator, hx]
                · rw [PMF.mem_support_iff, not_not] at hx
                  simp [Set.indicator, hx]
          _ = 1 := (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).tsum_coe
      have hle1 : (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good ≤
          1 := by
        calc
          _ ≤ (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Set.univ :=
            (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure.mono
              (Set.subset_univ _)
          _ = 1 := by
            rw [PMF.toOuterMeasure_apply]
            simpa [tsum_fintype] using
              (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).tsum_coe
      exact le_antisymm hle1 (hsupp1 ▸ hge)
    rw [hprob1, ENNReal.toReal_one]
    have hnn : 0 ≤ 2 * (n : ℝ) ^ (-(c + 2)) := by positivity
    linarith [le_max_left (2 * (n : ℝ) ^ (-(c + 2)))
      (4 * Real.exp (-(Real.sqrt n / 4800)) + (1 / 2 : ℝ) ^ numArbSamples n c)]
  have hlam_pos : 0 < minCut w := Nat.pos_of_ne_zero hlam0
  obtain ⟨SStar, hSStar_min⟩ := exists_isGlobalMinCut hcard w
  -- Split on whether `SStar` is balanced or unbalanced relative to `balThreshold n`
  by_cases hbal : balThreshold n < (min SStar.card (Finset.univ \ SStar).card : ℝ)
  · -- Case 1 (balanced): reduce to `P_bal` via `lemma_size_balanced`
    have hbal_prob : 1 - 2 * (n : ℝ) ^ (-(c + 2)) ≤ (P_bal.toOuterMeasure Good).toReal := by
      have hfb : IsNonTrivialCut ({s₀} : Finset (Fin n)) :=
        (isSCut_singleton hcard s₀).isNonTrivialCut
      have hk : (c + 2) * ((Fintype.card (Fin n) : ℝ) / balThreshold n) *
          Real.log (Fintype.card (Fin n)) ≤ (balSampleCount n c : ℝ) := by
        simpa [Fintype.card_fin, balSampleCount] using
          Nat.le_ceil ((c + 2) * ((n : ℝ) / balThreshold n) * Real.log n)
      have hlem := lemma_size_balanced hst hfb hSStar_min (balThreshold_pos hn)
        (by linarith : (0 : ℝ) < c + 2) hbal hk
      simpa [Fintype.card_fin, P_bal, Good] using hlem
    have hge_enn : P_bal.toOuterMeasure Good ≤
        (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good := by
      change P_bal.toOuterMeasure Good ≤
        (P_bal.bind fun C_bal => P_fwd.bind fun As_fwd => P_rev.map fun As_rev =>
          combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev).toOuterMeasure Good
      refine toOuterMeasure_bind_ge_of_forall P_bal _ Good Good fun C_bal hC_min => ?_
      have hC_mem : ∀ (As_fwd As_rev :
          Fin (numLamGuesses n B) → Fin (numArbSamples n c) → SArb (Fin n) s₀),
          combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev ∈ Good := by
        intro As_fwd As_rev
        have hmem_cand : C_bal ∈ directedMinCutCandidates hn c w mfOracle C_bal As_fwd As_rev := by
          unfold directedMinCutCandidates
          simp only [hC_min.isNonTrivialCut, ite_true]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        exact isGlobalMinCut_combineDirectedMinCut_of_mem hn c w hmf C_bal As_fwd As_rev
          hmem_cand hC_min
      have hinner : ∀ As_fwd,
          (P_rev.map fun As_rev =>
            combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev).toOuterMeasure Good = 1 := by
        intro As_fwd
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : (fun As_rev =>
            combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev) ⁻¹' Good = Set.univ := by
          ext As_rev; simp [hC_mem As_fwd As_rev]
        rw [hpre, PMF.toOuterMeasure_apply]
        simpa [tsum_fintype] using P_rev.tsum_coe
      rw [PMF.toOuterMeasure_bind_apply]
      simp_rw [hinner, mul_one, P_fwd.tsum_coe]
    have hge_real : (P_bal.toOuterMeasure Good).toReal ≤
        ((directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hge_enn
    have hmax := le_max_left (2 * (n : ℝ) ^ (-(c + 2)))
      (4 * Real.exp (-(Real.sqrt n / 4800)) + (1 / 2 : ℝ) ^ numArbSamples n c)
    linarith
  · -- Case 2 (unbalanced): `min(|SStar|, |V \ SStar|) ≤ balThreshold n`
    have hunbal : (min SStar.card (Finset.univ \ SStar).card : ℝ) ≤
        sparsifyTheta (1 / 10) * Real.sqrt n / Real.log n := le_of_not_gt hbal
    obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := exists_lamGuess_idx hn hB hlam_pos
    by_cases hs₀ : s₀ ∈ SStar
    · -- Case 2a: `s₀ ∈ SStar`, use forward arborescence packing at guess `j₀`
      let GoodJ : Set (Fin (numArbSamples n c) → SArb (Fin n) s₀) :=
        {As | ∃ l : Fin (numArbSamples n c), KRespects (As l).toDigraph 1 SStar}
      let GoodFwd : Set (Fin (numLamGuesses n B) → Fin (numArbSamples n c) → SArb (Fin n) s₀) :=
        {As_fwd | As_fwd j₀ ∈ GoodJ}
      have hpack := lemma_tree_packing hn harb w hlam_pos hj₀_lo hj₀_hi hSStar_min hs₀ hunbal
        (numArbSamples n c)
      have hmarg_eq : P_fwd.toOuterMeasure GoodFwd =
          (treePackingPMF (by omega : 1 ≤ n) arbOracle w ((2 : ℝ) ^ j₀.1) s₀
            (numArbSamples n c)).toOuterMeasure GoodJ := by
        rw [← pi_map_eval (fun j : Fin (numLamGuesses n B) =>
          treePackingPMF (by omega : 1 ≤ n) arbOracle w ((2 : ℝ) ^ j.1) s₀ (numArbSamples n c)) j₀,
          PMF.toOuterMeasure_map_apply]
        rfl
      have hge_enn : P_fwd.toOuterMeasure GoodFwd ≤
          (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good := by
        change P_fwd.toOuterMeasure GoodFwd ≤
          (P_bal.bind fun C_bal => P_fwd.bind fun As_fwd => P_rev.map fun As_rev =>
            combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev).toOuterMeasure Good
        refine toOuterMeasure_bind_const_ge P_bal _ Good (P_fwd.toOuterMeasure GoodFwd)
          fun C_bal => ?_
        refine toOuterMeasure_bind_ge_of_forall P_fwd _ GoodFwd Good fun As_fwd hAs_fwd => ?_
        obtain ⟨l₀, hl₀⟩ := hAs_fwd
        have htree_min : IsGlobalMinCut w
            (treeMinCutAlg w s₀ (As_fwd j₀ l₀).toDigraph mfOracle) :=
          (theorem_tree_alg hcard w s₀ (As_fwd j₀ l₀).isSArborescence hmf).2.1
            ⟨SStar, hSStar_min, hs₀, hl₀⟩
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : (fun As_rev =>
            combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev) ⁻¹' Good = Set.univ := by
          ext As_rev
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          have hmem_cand : treeMinCutAlg w s₀ (As_fwd j₀ l₀).toDigraph mfOracle ∈
              directedMinCutCandidates hn c w mfOracle C_bal As_fwd As_rev := by
            unfold directedMinCutCandidates
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j₀, l₀), Finset.mem_univ _, rfl⟩)))
          exact isGlobalMinCut_combineDirectedMinCut_of_mem hn c w hmf C_bal As_fwd As_rev
            hmem_cand htree_min
        rw [hpre, PMF.toOuterMeasure_apply]
        simpa [tsum_fintype] using P_rev.tsum_coe
      have hge_real : (P_fwd.toOuterMeasure GoodFwd).toReal ≤
          ((directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hge_enn
      rw [hmarg_eq] at hge_real
      have hmax := le_max_right (2 * (n : ℝ) ^ (-(c + 2)))
        (4 * Real.exp (-(Real.sqrt n / 4800)) + (1 / 2 : ℝ) ^ numArbSamples n c)
      linarith
    · -- Case 2b: `s₀ ∉ SStar`, so `s₀ ∈ S' = univ \ SStar`, use reverse packing at guess `j₀`
      set S' : Finset (Fin n) := Finset.univ \ SStar
      have hmin_rev : minCut (revWeights w) = minCut w := minCut_revWeights hcard w
      have hlam_rev_pos : 0 < minCut (revWeights w) := hmin_rev ▸ hlam_pos
      have hS'_min : IsGlobalMinCut (revWeights w) S' :=
        isGlobalMinCut_revWeights_compl hcard hSStar_min
      have hs₀' : s₀ ∈ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₀, hs₀⟩
      have hunbal' : (min S'.card (Finset.univ \ S').card : ℝ) ≤
          sparsifyTheta (1 / 10) * Real.sqrt n / Real.log n := by
        have hcomp : Finset.univ \ S' = SStar :=
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ SStar)
        rw [hcomp, min_comm]
        exact hunbal
      let GoodJ : Set (Fin (numArbSamples n c) → SArb (Fin n) s₀) :=
        {As | ∃ l : Fin (numArbSamples n c), KRespects (As l).toDigraph 1 S'}
      let GoodRev : Set (Fin (numLamGuesses n B) → Fin (numArbSamples n c) → SArb (Fin n) s₀) :=
        {As_rev | As_rev j₀ ∈ GoodJ}
      have hpack := lemma_tree_packing hn harb (revWeights w) hlam_rev_pos
        (hmin_rev ▸ hj₀_lo) (hmin_rev ▸ hj₀_hi) hS'_min hs₀' hunbal' (numArbSamples n c)
      have hmarg_eq : P_rev.toOuterMeasure GoodRev =
          (treePackingPMF (by omega : 1 ≤ n) arbOracle (revWeights w) ((2 : ℝ) ^ j₀.1) s₀
            (numArbSamples n c)).toOuterMeasure GoodJ := by
        rw [← pi_map_eval (fun j : Fin (numLamGuesses n B) =>
          treePackingPMF (by omega : 1 ≤ n) arbOracle (revWeights w) ((2 : ℝ) ^ j.1) s₀
            (numArbSamples n c)) j₀,
          PMF.toOuterMeasure_map_apply]
        rfl
      have hge_enn : P_rev.toOuterMeasure GoodRev ≤
          (directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good := by
        change P_rev.toOuterMeasure GoodRev ≤
          (P_bal.bind fun C_bal => P_fwd.bind fun As_fwd => P_rev.map fun As_rev =>
            combineDirectedMinCut hn c w mfOracle C_bal As_fwd As_rev).toOuterMeasure Good
        refine toOuterMeasure_bind_const_ge P_bal _ Good (P_rev.toOuterMeasure GoodRev)
          fun C_bal => ?_
        refine toOuterMeasure_bind_const_ge P_fwd _ Good (P_rev.toOuterMeasure GoodRev)
          fun As_fwd => ?_
        rw [PMF.toOuterMeasure_map_apply]
        refine P_rev.toOuterMeasure.mono fun As_rev hAs_rev => ?_
        obtain ⟨l₀, hl₀⟩ := hAs_rev
        have htree_rev : IsGlobalMinCut (revWeights w)
            (treeMinCutAlg (revWeights w) s₀ (As_rev j₀ l₀).toDigraph mfOracle) :=
          (theorem_tree_alg hcard (revWeights w) s₀ (As_rev j₀ l₀).isSArborescence hmf).2.1
            ⟨S', hS'_min, hs₀', hl₀⟩
        have htree_min : IsGlobalMinCut w
            (Finset.univ \ treeMinCutAlg (revWeights w) s₀ (As_rev j₀ l₀).toDigraph mfOracle) :=
          isGlobalMinCut_of_revWeights_compl hcard htree_rev
        have hmem_cand : Finset.univ \
            treeMinCutAlg (revWeights w) s₀ (As_rev j₀ l₀).toDigraph mfOracle ∈
            directedMinCutCandidates hn c w mfOracle C_bal As_fwd As_rev := by
          unfold directedMinCutCandidates
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j₀, l₀), Finset.mem_univ _, rfl⟩)))
        exact isGlobalMinCut_combineDirectedMinCut_of_mem hn c w hmf C_bal As_fwd As_rev
          hmem_cand htree_min
      have hge_real : (P_rev.toOuterMeasure GoodRev).toReal ≤
          ((directedMinCutPMF hn B c w stSolver arbOracle mfOracle).toOuterMeasure Good).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hge_enn
      rw [hmarg_eq] at hge_real
      have hmax := le_max_right (2 * (n : ℝ) ^ (-(c + 2)))
        (4 * Real.exp (-(Real.sqrt n / 4800)) + (1 / 2 : ℝ) ^ numArbSamples n c)
      linarith

/-- **Theorem `thm:main` — High-Probability Correctness (`main.tex:82-85`)**:
for any desired polynomial failure exponent `c > 0`, there exists an explicit threshold `N₀` such
that on every `n`-vertex digraph (`n ≥ N₀`) with polynomially bounded integer weights
(`PolyBoundedWeights w B`) and any valid `s`-`t` min-cut, min-cost arborescence, and max-flow
oracles, `directedMinCutPMF` returns a global minimum cut with probability at least `1 - n^(-c)`.
-/
theorem theorem_main_correct_whp {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n : ℕ} (hn2 : 2 ≤ n), N₀ ≤ n →
        ∀ {B : ℕ} {w : Fin n → Fin n → ℕ}
          (_hB : PolyBoundedWeights w B)
          {stSolver : ∀ u v : Fin n, u ≠ v → Finset (Fin n)}
          (_hst : IsSTMinCutSolver w stSolver)
          {arbOracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) →
            Option (SArb (Fin n) s)}
          (_harb : IsMinArbOracle n arbOracle)
          {mfOracle : (N : Network (Option (Fin n))) → N.s ≠ N.t → N.Flow}
          (_hmf : IsMaxFlowOracle (Fin n) mfOracle),
          1 - (n : ℝ) ^ (-c) ≤
            ((directedMinCutPMF hn2 B c w stSolver arbOracle mfOracle).toOuterMeasure
              {C | IsGlobalMinCut w C}).toReal := by
  let a : ℝ := 1 / (19200 * (c + 1))
  have ha_pos : 0 < a := by positivity
  let M : ℝ := max 0 (Real.log 8 - 2 * c * Real.log a)
  have hM_nn : 0 ≤ M := le_max_left _ _
  let N₀ : ℕ := max 2 (⌈9600 * M⌉₊ ^ 2)
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro n hn2 hn B w hB stSolver hst arbOracle harb mfOracle hmf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hbase := theorem_main_nonasymptotic hn2 hc hB hst harb hmf
  -- Step 1: `2 * n^(-(c + 2)) ≤ n^(-c)` for all `n ≥ 2`
  have hbal_err : 2 * (n : ℝ) ^ (-(c + 2)) ≤ (n : ℝ) ^ (-c) := by
    have hsplit : (n : ℝ) ^ (-(c + 2)) = (n : ℝ) ^ (-c) * (n : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have hneg2 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hnc_nn : 0 ≤ (n : ℝ) ^ (-c) := Real.rpow_nonneg hn_pos.le (-c)
    rw [hsplit]
    nlinarith
  -- Step 2: `(1 / 2)^L ≤ (1 / 2) * n^(-c)`
  have halb_err : (1 / 2 : ℝ) ^ numArbSamples n c ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by
    have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) half_le_log_two
    have hL_ge : (c + 2) * Real.log n / Real.log 2 ≤ (numArbSamples n c : ℝ) := by
      unfold numArbSamples
      rw [Nat.cast_add, Nat.cast_one]
      have := Nat.le_ceil ((c + 2) * Real.log n / Real.log 2)
      linarith
    have hpow_exp : (1 / 2 : ℝ) ^ numArbSamples n c =
        Real.exp (-((numArbSamples n c : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_neg]
      congr 1; ring
    have hexp_le : Real.exp (-((numArbSamples n c : ℝ) * Real.log 2)) ≤
        Real.exp (-(c + 2) * Real.log n) := by
      apply Real.exp_le_exp.mpr
      have hmul := (div_le_iff₀ hlog2_pos).mp hL_ge
      linarith
    have hrpow_eq : Real.exp (-(c + 2) * Real.log n) = (n : ℝ) ^ (-(c + 2)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1; ring
    calc
      (1 / 2 : ℝ) ^ numArbSamples n c = Real.exp (-((numArbSamples n c : ℝ) * Real.log 2)) :=
        hpow_exp
      _ ≤ Real.exp (-(c + 2) * Real.log n) := hexp_le
      _ = (n : ℝ) ^ (-(c + 2)) := hrpow_eq
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by linarith [hbal_err]
  -- Step 3: `4 * exp(-√n / 4800) ≤ (1 / 2) * n^(-c)` for `n ≥ N₀`
  have hsp_err : 4 * Real.exp (-(Real.sqrt n / 4800)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by
    have hlog_asqrt : Real.log (a * Real.sqrt n) ≤ a * Real.sqrt n := by
      have := Real.log_le_sub_one_of_pos (mul_pos ha_pos hsqrt_pos)
      linarith
    have hlog_sqrt : Real.log (Real.sqrt n) ≤ a * Real.sqrt n - Real.log a := by
      rw [Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hsqrt_pos)] at hlog_asqrt
      linarith
    have hlog_n : Real.log n = 2 * Real.log (Real.sqrt n) := by
      have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      conv_lhs => rw [hsq]
      rw [Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt hsqrt_pos)]
      ring
    have hca : 2 * c * a ≤ 1 / 9600 := by
      dsimp only [a]
      have hne : c + 1 ≠ 0 := by linarith
      rw [show 2 * c * (1 / (19200 * (c + 1))) = c / (9600 * (c + 1)) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hM_le : 9600 * M ≤ Real.sqrt n := by
      have hceil_sq : ⌈9600 * M⌉₊ ^ 2 ≤ n := (le_max_right _ _).trans hn
      have h1 : 9600 * M ≤ (⌈9600 * M⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈9600 * M⌉₊ : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        apply Real.sqrt_le_sqrt
        exact_mod_cast hceil_sq
      linarith
    have hlog_bound : Real.log 8 + c * Real.log n ≤ Real.sqrt n / 4800 := by
      have h1 : c * Real.log n ≤ 2 * c * a * Real.sqrt n - 2 * c * Real.log a := by
        rw [hlog_n]
        have := mul_le_mul_of_nonneg_left hlog_sqrt (show (0 : ℝ) ≤ 2 * c by linarith)
        linarith
      have h2 : 2 * c * a * Real.sqrt n ≤ (1 / 9600) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hca hsqrt_pos.le
      have h3 : Real.log 8 - 2 * c * Real.log a ≤ M := le_max_right _ _
      linarith
    have hexp_bound : Real.exp (-(Real.sqrt n / 4800)) ≤
        Real.exp (-(Real.log 8 + c * Real.log n)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrhs : Real.exp (-(Real.log 8 + c * Real.log n)) = (1 / 8 : ℝ) * (n : ℝ) ^ (-c) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8),
        Real.rpow_def_of_pos hn_pos, one_div]
      congr 2; ring
    rw [hrhs] at hexp_bound
    linarith
  have hmax_le : max (2 * (n : ℝ) ^ (-(c + 2)))
      (4 * Real.exp (-(Real.sqrt n / 4800)) + (1 / 2 : ℝ) ^ numArbSamples n c) ≤ (n : ℝ) ^ (-c) :=
    max_le hbal_err (by linarith)
  linarith

end MainDirectedMinCutAlgorithm

section ComplexityBounds

/-- Total number of black-box max-flow oracle calls made by `directedMinCutPMF`:
Case 1 (`balancedMinCutCalls`) plus Case 2 (`2 * J * L * treeMinCutMaxFlowCalls n`).
(`main.tex:79, 123, 140-147`) -/
noncomputable def directedMinCutMaxFlowCalls (n B : ℕ) (c : ℝ) : ℕ :=
  balancedMinCutCalls (balSampleCount n c) +
    2 * numLamGuesses n B * numArbSamples n c * treeMinCutMaxFlowCalls n

/-- Total number of black-box min-cost `s`-arborescence oracle calls made by `directedMinCutPMF`:
`2 * J * treePackingRounds n`. (`main.tex:140, 212`) -/
noncomputable def directedMinCutMinArbCalls (n B : ℕ) : ℕ :=
  2 * numLamGuesses n B * treePackingRounds n

private theorem natLog2_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * Real.log n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hnR)
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hlog_le : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    have hhalf := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (Nat.log 2 n))
    linarith
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- **`Õ(√n)` Max-Flow Call Bound (`main.tex:79, 123, 140-147`)**:
for any weight exponent `B` and failure exponent `c > 0`, there is a constant `C > 0` such that
for all `n ≥ 2`, `directedMinCutMaxFlowCalls n B c ≤ C * √n * (log n)^3`. -/
theorem theorem_main_maxflow_calls (B : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 2 ≤ n →
        (directedMinCutMaxFlowCalls n B c : ℝ) ≤ C * Real.sqrt n * (Real.log n) ^ 3 := by
  let θ := sparsifyTheta (1 / 10)
  have hθ_pos : 0 < θ := sparsifyTheta_pos (by norm_num)
  let C₁ : ℝ := 4 * (c + 2) / θ
  let C₂ : ℝ := 2 * (4 * (B + 2 : ℝ) + 2) * (2 * (c + 2) + 4) * 4
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hnR)
  have hlogn_pos : 0 < Real.log n := by linarith
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  -- Case 1 calls: `balancedMinCutCalls (balSampleCount n c) ≤ C₁ * √n * (log n)^3`
  have hcase1 : (balancedMinCutCalls (balSampleCount n c) : ℝ) ≤
      C₁ * Real.sqrt n * (Real.log n) ^ 3 := by
    have h1 := balancedMinCutCalls_time_le (n := n) (r := balThreshold n) (d := c + 2) (mf := 1)
      hn (balThreshold_pos hn) (by linarith) (by norm_num)
    simp only [mul_one] at h1
    have hratio : (n : ℝ) / balThreshold n = Real.sqrt n * Real.log n / θ := by
      unfold balThreshold
      change (n : ℝ) / (θ * Real.sqrt n / Real.log n) = Real.sqrt n * Real.log n / θ
      have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      field_simp [ne_of_gt hθ_pos, ne_of_gt hsqrt_pos, ne_of_gt hlogn_pos]
      linarith [hsq]
    have hbal_eq : 2 * (c + 2) * ((n : ℝ) / balThreshold n) * Real.log n =
        (2 * (c + 2) / θ) * Real.sqrt n * (Real.log n) ^ 2 := by
      rw [hratio]
      ring
    have hsq_le : (Real.log n) ^ 2 ≤ 2 * (Real.log n) ^ 3 := by
      have : (1 : ℝ) ≤ 2 * Real.log n := by linarith
      nlinarith [sq_nonneg (Real.log n)]
    have h2 : (balancedMinCutCalls (balSampleCount n c) : ℝ) ≤
        (2 * (c + 2) / θ) * Real.sqrt n * (Real.log n) ^ 2 := by
      change (balancedMinCutCalls ⌈(c + 2) * ((n : ℝ) / balThreshold n) * Real.log n⌉₊ : ℝ) ≤ _
      linarith
    have hcoeff_nn : 0 ≤ (2 * (c + 2) / θ) * Real.sqrt n := by positivity
    calc
      (balancedMinCutCalls (balSampleCount n c) : ℝ)
          ≤ (2 * (c + 2) / θ) * Real.sqrt n * (Real.log n) ^ 2 := h2
      _ ≤ (2 * (c + 2) / θ) * Real.sqrt n * (2 * (Real.log n) ^ 3) :=
        mul_le_mul_of_nonneg_left hsq_le hcoeff_nn
      _ = C₁ * Real.sqrt n * (Real.log n) ^ 3 := by dsimp only [C₁]; ring
  -- Case 2 calls: `2 * J * L * ℓ ≤ C₂ * (log n)^3 ≤ C₂ * √n * (log n)^3`
  have hcase2 : ((2 * numLamGuesses n B * numArbSamples n c * treeMinCutMaxFlowCalls n : ℕ) : ℝ) ≤
      C₂ * Real.sqrt n * (Real.log n) ^ 3 := by
    have hlog_bd := natLog2_add_one_le hn
    have hJ : (numLamGuesses n B : ℝ) ≤ (4 * (B + 2 : ℝ) + 2) * Real.log n := by
      unfold numLamGuesses
      have hmul := mul_le_mul_of_nonneg_left hlog_bd (show (0 : ℝ) ≤ (B : ℝ) + 2 by positivity)
      push_cast at hmul ⊢
      linarith
    have hL : (numArbSamples n c : ℝ) ≤ (2 * (c + 2) + 4) * Real.log n := by
      unfold numArbSamples
      rw [Nat.cast_add, Nat.cast_one]
      have hceil : (⌈(c + 2) * Real.log n / Real.log 2⌉₊ : ℝ) ≤
          (c + 2) * Real.log n / Real.log 2 + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (by positivity)
          (lt_of_lt_of_le (by norm_num) half_le_log_two).le)).le
      have hdiv : (c + 2) * Real.log n / Real.log 2 ≤ 2 * (c + 2) * Real.log n := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) half_le_log_two)]
        have := mul_le_mul_of_nonneg_left half_le_log_two
          (show 0 ≤ 2 * (c + 2) * Real.log n by positivity)
        linarith
      linarith
    have hell : (treeMinCutMaxFlowCalls n : ℝ) ≤ 4 * Real.log n := by
      rw [treeMinCutMaxFlowCalls_eq]
      exact hlog_bd
    have hprod_log : 2 * (numLamGuesses n B : ℝ) * (numArbSamples n c : ℝ) *
        (treeMinCutMaxFlowCalls n : ℝ) ≤ C₂ * (Real.log n) ^ 3 := by
      have h1 : 2 * (numLamGuesses n B : ℝ) * (numArbSamples n c : ℝ) *
          (treeMinCutMaxFlowCalls n : ℝ) ≤
          2 * ((4 * (B + 2 : ℝ) + 2) * Real.log n) * ((2 * (c + 2) + 4) * Real.log n) *
            (4 * Real.log n) := by
        gcongr
      calc
        _ ≤ _ := h1
        _ = C₂ * (Real.log n) ^ 3 := by dsimp only [C₂]; ring
    have hC2_nn : 0 ≤ C₂ * (Real.log n) ^ 3 := by positivity
    push_cast
    calc
      2 * (numLamGuesses n B : ℝ) * (numArbSamples n c : ℝ) * (treeMinCutMaxFlowCalls n : ℝ)
          ≤ C₂ * (Real.log n) ^ 3 := hprod_log
      _ ≤ C₂ * (Real.log n) ^ 3 * Real.sqrt n := le_mul_of_one_le_right hC2_nn hsqrt_ge
      _ = C₂ * Real.sqrt n * (Real.log n) ^ 3 := by ring
  unfold directedMinCutMaxFlowCalls
  rw [Nat.cast_add]
  linarith

/-- **`Õ(√n)` Min-Arborescence Call Bound (`main.tex:140, 212`)**:
for any weight exponent `B`, there is a constant `C > 0` such that for all `n ≥ 2`,
`directedMinCutMinArbCalls n B ≤ C * √n * (log n)^2`. -/
theorem theorem_main_minarb_calls (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 2 ≤ n →
        (directedMinCutMinArbCalls n B : ℝ) ≤ C * Real.sqrt n * (Real.log n) ^ 2 := by
  let C : ℝ := 2 * (4 * (B + 2 : ℝ) + 2) * 3062
  refine ⟨C, by positivity, ?_⟩
  intro n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hnR)
  have hlog_bd := natLog2_add_one_le hn
  have hJ : (numLamGuesses n B : ℝ) ≤ (4 * (B + 2 : ℝ) + 2) * Real.log n := by
    unfold numLamGuesses
    have hmul := mul_le_mul_of_nonneg_left hlog_bd (show (0 : ℝ) ≤ (B : ℝ) + 2 by positivity)
    push_cast at hmul ⊢
    linarith
  have hT := treePackingRounds_le hn
  unfold directedMinCutMinArbCalls
  push_cast
  have h1 : 2 * (numLamGuesses n B : ℝ) * (treePackingRounds n : ℝ) ≤
      2 * ((4 * (B + 2 : ℝ) + 2) * Real.log n) * (3062 * Real.sqrt n * Real.log n) := by
    gcongr
  calc
    2 * (numLamGuesses n B : ℝ) * (treePackingRounds n : ℝ) ≤ _ := h1
    _ = C * Real.sqrt n * (Real.log n) ^ 2 := by dsimp only [C]; ring

/-- **Theorem `thm:main` — Running Time Bounds (`main.tex:79-85, 118, 147`)**:
1. **Black-box max-flow parameterization (`main.tex:147`)**: with max-flow time `MF(m, n)` and
   `O(m log n)` per min-arborescence call, total time is `O((m √n + MF(m, n) √n) (log n)^3)`.
2. **State-of-the-art specialization (`main.tex:79, 84`)**: when
   `MF(m, n) ≤ K (m + n^(3/2)) (log n)^p`, total time is
   `O((m √n + n^2) (log n)^(p + 3)) = Õ(m √n + n^2)`. -/
theorem theorem_main_complexity (B : ℕ) {c : ℝ} (hc : 0 < c) :
    (∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {m MF : ℝ}, 0 ≤ m → 0 ≤ MF →
        (directedMinCutMaxFlowCalls n B c : ℝ) * MF +
            (directedMinCutMinArbCalls n B : ℝ) * (m * Real.log n) ≤
          C * (m * Real.sqrt n + MF * Real.sqrt n) * (Real.log n) ^ 3) ∧
    (∀ {K : ℝ} (_hK : 0 ≤ K) (p : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {m MF : ℝ}, 0 ≤ m → 0 ≤ MF →
        MF ≤ K * (m + (n : ℝ) ^ (3 / 2 : ℝ)) * (Real.log n) ^ p →
        (directedMinCutMaxFlowCalls n B c : ℝ) * MF +
            (directedMinCutMinArbCalls n B : ℝ) * (m * Real.log n) ≤
          C * (m * Real.sqrt n + (n : ℝ) ^ 2) * (Real.log n) ^ (p + 3)) := by
  obtain ⟨Cmf, hCmf_pos, hCmf⟩ := theorem_main_maxflow_calls B hc
  obtain ⟨Carb, hCarb_pos, hCarb⟩ := theorem_main_minarb_calls B
  have hpart1 : ∀ {n : ℕ}, 2 ≤ n → ∀ {m MF : ℝ}, 0 ≤ m → 0 ≤ MF →
      (directedMinCutMaxFlowCalls n B c : ℝ) * MF +
          (directedMinCutMinArbCalls n B : ℝ) * (m * Real.log n) ≤
        (Cmf + Carb) * (m * Real.sqrt n + MF * Real.sqrt n) * (Real.log n) ^ 3 := by
    intro n hn m MF hm hMF
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : (directedMinCutMaxFlowCalls n B c : ℝ) * MF ≤
        Cmf * Real.sqrt n * (Real.log n) ^ 3 * MF :=
      mul_le_mul_of_nonneg_right (hCmf hn) hMF
    have h2 : (directedMinCutMinArbCalls n B : ℝ) * (m * Real.log n) ≤
        Carb * Real.sqrt n * (Real.log n) ^ 2 * (m * Real.log n) :=
      mul_le_mul_of_nonneg_right (hCarb hn) (mul_nonneg hm hlog_nn)
    have h3 : 0 ≤ Cmf * (m * Real.sqrt n) * (Real.log n) ^ 3 := by positivity
    have h4 : 0 ≤ Carb * (MF * Real.sqrt n) * (Real.log n) ^ 3 := by positivity
    linarith
  refine ⟨⟨Cmf + Carb, by positivity, fun hn _ _ hm hMF => hpart1 hn hm hMF⟩, ?_⟩
  intro K hK p
  let C : ℝ := (Cmf + Carb) * (2 ^ p + K)
  refine ⟨C, by positivity, ?_⟩
  intro n hn m MF hm hMF hMF_le
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hnR)
  have hlogn_pos : 0 < Real.log n := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ p * (Real.log n) ^ p := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have hpow_32 : (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n = (n : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    norm_num
  have hMF_sqrt : MF * Real.sqrt n ≤
      K * (m * Real.sqrt n + (n : ℝ) ^ 2) * (Real.log n) ^ p := by
    calc
      MF * Real.sqrt n ≤ K * (m + (n : ℝ) ^ (3 / 2 : ℝ)) * (Real.log n) ^ p * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hMF_le hsqrt_nn
      _ = K * (m * Real.sqrt n + (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n) * (Real.log n) ^ p := by
        ring
      _ = K * (m * Real.sqrt n + (n : ℝ) ^ 2) * (Real.log n) ^ p := by rw [hpow_32]
  have hm_sqrt : m * Real.sqrt n ≤
      (2 : ℝ) ^ p * (m * Real.sqrt n + (n : ℝ) ^ 2) * (Real.log n) ^ p := by
    have hle : m * Real.sqrt n ≤ m * Real.sqrt n + (n : ℝ) ^ 2 := by nlinarith
    calc
      m * Real.sqrt n = (m * Real.sqrt n) * 1 := (mul_one _).symm
      _ ≤ (m * Real.sqrt n + (n : ℝ) ^ 2) * ((2 : ℝ) ^ p * (Real.log n) ^ p) :=
        mul_le_mul hle h1_le_pow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ p * (m * Real.sqrt n + (n : ℝ) ^ 2) * (Real.log n) ^ p := by ring
  have hsum : m * Real.sqrt n + MF * Real.sqrt n ≤
      ((2 : ℝ) ^ p + K) * (m * Real.sqrt n + (n : ℝ) ^ 2) * (Real.log n) ^ p := by
    linarith
  have hbase := hpart1 hn hm hMF
  calc
    (directedMinCutMaxFlowCalls n B c : ℝ) * MF +
        (directedMinCutMinArbCalls n B : ℝ) * (m * Real.log n)
        ≤ (Cmf + Carb) * (m * Real.sqrt n + MF * Real.sqrt n) * (Real.log n) ^ 3 := hbase
    _ ≤ (Cmf + Carb) *
        (((2 : ℝ) ^ p + K) * (m * Real.sqrt n + (n : ℝ) ^ 2) * (Real.log n) ^ p) *
        (Real.log n) ^ 3 := by gcongr
    _ = C * (m * Real.sqrt n + (n : ℝ) ^ 2) * (Real.log n) ^ (p + 3) := by
      dsimp only [C]
      rw [pow_add]
      ring

end ComplexityBounds

section NonVacuityWitnesses

/-- Concrete 4-vertex asymmetric weighted digraph witnessing non-vacuity of the main definitions
and theorems: arcs `(0,1) ↦ 5`, `(1,2) ↦ 6`, `(2,3) ↦ 2`, `(3,0) ↦ 7`, `(0,2) ↦ 4`, `(2,1) ↦ 3`,
`(1,0) ↦ 4`, with unique global minimum cut `{0, 1, 2}` of weight `2` (whereas `{3}` has cut
weight `7`). -/
def witnessGraph : Fin 4 → Fin 4 → ℕ
  | 0, 1 => 5
  | 1, 2 => 6
  | 2, 3 => 2
  | 3, 0 => 7
  | 0, 2 => 4
  | 2, 1 => 3
  | 1, 0 => 4
  | _, _ => 0

/-- Unique global minimum cut `{0, 1, 2}` of `witnessGraph`. -/
def witnessMinCut : Finset (Fin 4) := {0, 1, 2}

/-- Spanning `0`-arborescence `0 → 1 → 2 → 3` on `Fin 4`, 1-respected by `witnessMinCut`. -/
def witnessArb : SArb (Fin 4) 0 where
  parent
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
  parent_root := rfl
  reaches_root := by
    intro v
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private theorem cutWeight_witnessMinCut : cutWeight witnessGraph witnessMinCut = 2 := by
  decide

private theorem witnessGraph_asymmetric : cutWeight witnessGraph ({3} : Finset (Fin 4)) = 7 := by
  decide

private theorem witnessGraph_all_cuts_ge_two :
    ∀ S : Finset (Fin 4), IsNonTrivialCut S → 2 ≤ cutWeight witnessGraph S := by
  have hall : ∀ S : Finset (Fin 4),
      S.Nonempty → S ≠ Finset.univ → 2 ≤ cutWeight witnessGraph S := by
    decide
  intro S hS
  exact hall S hS.1 hS.2

private theorem witnessGraph_minCut_eq : minCut witnessGraph = 2 := by
  apply le_antisymm
  · rw [← cutWeight_witnessMinCut]
    exact minCut_le_cutWeight witnessGraph ⟨⟨0, by decide⟩, by decide⟩
  · obtain ⟨S, hS, hEq⟩ := exists_minCut_achiever
      (by decide : 2 ≤ Fintype.card (Fin 4)) witnessGraph
    exact hEq ▸ witnessGraph_all_cuts_ge_two S hS

private theorem witnessGraph_isGlobalMinCut : IsGlobalMinCut witnessGraph witnessMinCut := by
  refine isGlobalMinCut_iff.mpr ⟨⟨⟨0, by decide⟩, by decide⟩, ?_⟩
  rw [cutWeight_witnessMinCut, witnessGraph_minCut_eq]

private theorem witnessGraph_polyBounded : PolyBoundedWeights witnessGraph 2 := by
  rw [polyBoundedWeights_iff]
  intro u v
  fin_cases u <;> fin_cases v <;> decide

private theorem witnessArb_oneRespects : KRespects witnessArb.toDigraph 1 witnessMinCut := by
  rw [kRespects_iff]
  have hsub : arborescenceCutEdges witnessArb.toDigraph witnessMinCut ⊆ {(2, 3)} := by
    intro e he
    obtain ⟨hadj, _, h2⟩ := mem_arborescenceCutEdges.mp he
    rw [SArb.toDigraph_adj_iff] at hadj
    rcases e with ⟨u, v⟩
    dsimp only at h2
    fin_cases v
    · exact absurd rfl hadj.1
    · exact absurd (by decide : (1 : Fin 4) ∈ witnessMinCut) h2
    · exact absurd (by decide : (2 : Fin 4) ∈ witnessMinCut) h2
    · have hu : u = 2 := hadj.2.symm
      subst hu
      exact Finset.mem_singleton_self (2, 3)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Unconditional joint-hypothesis non-vacuity witness on the concrete asymmetric 4-vertex digraph
`witnessGraph` (`minCut = 2`, `cutWeight {3} = 7 ≠ 2`), simultaneously instantiating
`theorem_tree_alg`, `lemma_size_balanced`, `lemma_sparsification`, `lemma_gabow_duality`, and
`theorem_main_nonasymptotic` with the canonical verified oracles. -/
theorem nonvacuity_concrete_digraph :
    IsGlobalMinCut witnessGraph
      (treeMinCutAlg witnessGraph 0 witnessArb.toDigraph (canonicalMaxFlowOracle (Fin 4))) ∧
    (1 - 2 * (4 : ℝ) ^ (-1 : ℝ) ≤
      ((balancedMinCutPMF witnessGraph (maxFlowSTMinCutSolver witnessGraph) {0}
        ⌈1 * ((4 : ℝ) / (1 / 2)) * Real.log 4⌉₊).toOuterMeasure
        {C | IsGlobalMinCut witnessGraph C}).toReal) ∧
    (1 - 4 * Real.exp (-((1 / 10 : ℝ) ^ 2 * Real.sqrt 4 / 48)) ≤
      ((sparsifyPMF (by omega : 1 ≤ 4) witnessGraph 3 (1 / 10)).toOuterMeasure
        {H | IsGoodSparsifier witnessGraph (sparsifyParam 4 3) (1 / 10) H}).toReal) ∧
    (∃ x : SArb (Fin 4) 0 → ℝ,
      IsFractionalArbPacking (fun u v => (witnessGraph u v : ℝ)) 0 x ∧
      packingValue x = sMinCutReal (fun u v => (witnessGraph u v : ℝ)) 0) ∧
    (1 - max (2 * (4 : ℝ) ^ (-(1 + 2 : ℝ)))
        (4 * Real.exp (-(Real.sqrt 4 / 4800)) + (1 / 2 : ℝ) ^ numArbSamples 4 1) ≤
      ((directedMinCutPMF (by omega : 2 ≤ 4) 2 1 witnessGraph
        (maxFlowSTMinCutSolver witnessGraph) (edmondsMinArbOracle 4)
        (canonicalMaxFlowOracle (Fin 4))).toOuterMeasure
        {C | IsGlobalMinCut witnessGraph C}).toReal) := by
  have htree := (theorem_tree_alg (by decide : 2 ≤ Fintype.card (Fin 4)) witnessGraph 0
    witnessArb.isSArborescence (canonicalMaxFlowOracle_spec (Fin 4))).2.1
    ⟨witnessMinCut, witnessGraph_isGlobalMinCut, by decide, witnessArb_oneRespects⟩
  have hbal := lemma_size_balanced (isSTMinCutSolver_maxFlow witnessGraph)
    (⟨⟨0, by decide⟩, by decide⟩ : IsNonTrivialCut ({0} : Finset (Fin 4)))
    witnessGraph_isGlobalMinCut (r := 1 / 2) (d := 1) (by norm_num) (by norm_num)
    (by
      have hcard : min witnessMinCut.card (Finset.univ \ witnessMinCut).card = 1 := by decide
      rw [← Nat.cast_min, hcard]; norm_num)
    (by simpa [Fintype.card_fin] using
      Nat.le_ceil (1 * ((4 : ℝ) / (1 / 2)) * Real.log 4))
  have hsp := (lemma_sparsification (by omega : 2 ≤ 4) witnessGraph
    (by rw [witnessGraph_minCut_eq]; omega)
    (lamHat := 3) (ε := 1 / 10)
    (by rw [witnessGraph_minCut_eq]; norm_num)
    (by rw [witnessGraph_minCut_eq]; norm_num)
    (by norm_num) (by norm_num)).2.2
  have hgab := (lemma_gabow_duality (by decide : 2 ≤ Fintype.card (Fin 4))
    (fun u v => (witnessGraph u v : ℝ)) (fun u v => Nat.cast_nonneg _) 0).1
  have hmain := theorem_main_nonasymptotic (by omega : 2 ≤ 4) (B := 2) (c := 1) (by norm_num)
    witnessGraph_polyBounded (isSTMinCutSolver_maxFlow witnessGraph)
    (edmondsMinArbOracle_spec 4) (canonicalMaxFlowOracle_spec (Fin 4))
  refine ⟨htree, ?_, hsp, hgab, hmain⟩
  simpa [Fintype.card_fin] using hbal

/-- Unit-weight directed cycle `i → (i + 1) mod n` on `Fin n` (`n ≥ 2`). -/
def cycleGraph (n : ℕ) (u v : Fin n) : ℕ :=
  if (u.1 + 1) % n = v.1 then 1 else 0

private theorem cutWeight_cycleGraph_singleton {n : ℕ} (hn : 2 ≤ n) :
    cutWeight (cycleGraph n) ({⟨0, by omega⟩} : Finset (Fin n)) = 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hv₁_mem : v₁ ∈ Finset.univ \ ({v₀} : Finset (Fin n)) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    intro h
    have := congrArg Fin.val h
    simp [v₀, v₁] at this
  rw [cutWeight, Finset.sum_singleton, Finset.sum_eq_single v₁]
  · simp [cycleGraph, v₁, Nat.mod_eq_of_lt (by omega : 1 < n)]
  · intro b _ hbv₁
    simp only [cycleGraph, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n), ite_eq_right_iff]
    intro h
    exact absurd (Fin.ext h.symm) hbv₁
  · intro h; exact absurd hv₁_mem h

private theorem one_le_cutWeight_cycleGraph {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (hS : IsNonTrivialCut S) : 1 ≤ cutWeight (cycleGraph n) S := by
  obtain ⟨u₀, hu₀⟩ := hS.1
  have hnot_all : ¬ ∀ k : ℕ, (⟨(u₀.1 + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ S := by
    intro hall
    apply hS.2
    rw [Finset.eq_univ_iff_forall]
    intro v
    let k := (v.1 + n - u₀.1) % n
    have heq : (⟨(u₀.1 + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := by
      apply Fin.ext
      dsimp only [k]
      rw [Nat.add_mod_mod, show u₀.1 + (v.1 + n - u₀.1) = v.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
    exact heq ▸ hall k
  push Not at hnot_all
  let kStar := Nat.find hnot_all
  have hk_not : (⟨(u₀.1 + kStar) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∉ S :=
    Nat.find_spec hnot_all
  have hk_pos : 1 ≤ kStar := by
    by_contra h0
    have hk0 : kStar = 0 := by omega
    rw [hk0] at hk_not
    have heq : (⟨(u₀.1 + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u₀ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt u₀.2])
    rw [heq] at hk_not
    exact hk_not hu₀
  let a : Fin n := ⟨(u₀.1 + (kStar - 1)) % n, Nat.mod_lt _ (by omega)⟩
  let b : Fin n := ⟨(u₀.1 + kStar) % n, Nat.mod_lt _ (by omega)⟩
  have haS : a ∈ S := by
    by_contra ha_not
    exact Nat.find_min hnot_all (by omega : kStar - 1 < kStar) ha_not
  have hbNotS : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hk_not⟩
  have hab : cycleGraph n a b = 1 := by
    simp only [cycleGraph, a, b, Nat.mod_add_mod,
      show u₀.1 + (kStar - 1) + 1 = u₀.1 + kStar by omega, ite_true]
  calc
    1 = cycleGraph n a b := hab.symm
    _ ≤ ∑ y ∈ Finset.univ \ S, cycleGraph n a y :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hbNotS
    _ ≤ ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, cycleGraph n x y :=
      Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.univ \ S, cycleGraph n x y)
        (fun _ _ => Nat.zero_le _) haS

private theorem minCut_cycleGraph {n : ℕ} (hn : 2 ≤ n) : minCut (cycleGraph n) = 1 := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  apply le_antisymm
  · rw [← cutWeight_cycleGraph_singleton hn]
    exact minCut_le_cutWeight (cycleGraph n) (isSCut_singleton hcard ⟨0, by omega⟩).isNonTrivialCut
  · obtain ⟨S, hS, hEq⟩ := exists_minCut_achiever hcard (cycleGraph n)
    exact hEq ▸ one_le_cutWeight_cycleGraph hn hS

/-- Unconditional joint-hypothesis asymptotic non-vacuity witness: there exists a concrete vertex
count `n ≥ 2` such that the unit directed cycle `cycleGraph n` simultaneously satisfies:
1. the unbalanced mincut hypothesis of `lemma_tree_packing` (`min(|{0}|, |V \ {0}|) = 1 ≤ r`) with
   success probability `≥ 1 - 4 exp(-√n / 4800) - (1 / 2)^2`, and
2. the threshold of `theorem_main_correct_whp` (`c = 1`), giving success probability
   `≥ 1 - (n : ℝ)^(-1)` on `directedMinCutPMF` with the canonical verified oracles. -/
theorem nonvacuity_asymptotic_whp :
    ∃ (n : ℕ) (hn : 2 ≤ n),
      let s₀ : Fin n := ⟨0, by omega⟩
      1 - 4 * Real.exp (-(Real.sqrt n / 4800)) - (1 / 2 : ℝ) ^ (2 : ℕ) ≤
        ((treePackingPMF (by omega : 1 ≤ n) (edmondsMinArbOracle n) (cycleGraph n) 1 s₀
          2).toOuterMeasure
          {As | ∃ l : Fin 2, KRespects (As l).toDigraph 1 ({s₀} : Finset (Fin n))}).toReal ∧
      1 - (n : ℝ) ^ (-1 : ℝ) ≤
        ((directedMinCutPMF hn 0 1 (cycleGraph n)
          (maxFlowSTMinCutSolver (cycleGraph n)) (edmondsMinArbOracle n)
          (canonicalMaxFlowOracle (Fin n))).toOuterMeasure
          {C | IsGlobalMinCut (cycleGraph n) C}).toReal := by
  obtain ⟨N₀, hN₀_ge, hwhp⟩ := theorem_main_correct_whp (c := 1) (by norm_num)
  -- Pick `n ≥ N₀` large enough that `1 ≤ sparsifyTheta (1 / 10) * √n / log n`
  let θ := sparsifyTheta (1 / 10)
  have hθ_pos : 0 < θ := sparsifyTheta_pos (by norm_num)
  let a : ℝ := θ / 4
  have ha_pos : 0 < a := by positivity
  let M : ℝ := max 0 (-2 * Real.log a)
  let n : ℕ := max N₀ (⌈2 * M / θ⌉₊ ^ 2 + 1)
  have hn_N₀ : N₀ ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := hN₀_ge.trans hn_N₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log n ≤ θ * Real.sqrt n := by
    have h1 : Real.log (a * Real.sqrt n) ≤ a * Real.sqrt n := by
      have := Real.log_le_sub_one_of_pos (mul_pos ha_pos hsqrt_pos)
      linarith
    have h2 : Real.log (Real.sqrt n) ≤ a * Real.sqrt n - Real.log a := by
      rw [Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hsqrt_pos)] at h1
      linarith
    have h3 : Real.log n = 2 * Real.log (Real.sqrt n) := by
      have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      conv_lhs => rw [hsq]
      rw [Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt hsqrt_pos)]
      ring
    have h4 : 2 * M / θ ≤ Real.sqrt n := by
      have hsq : ⌈2 * M / θ⌉₊ ^ 2 ≤ n := (Nat.le_succ _).trans (le_max_right _ _)
      have hc1 : 2 * M / θ ≤ (⌈2 * M / θ⌉₊ : ℝ) := Nat.le_ceil _
      have hc2 : (⌈2 * M / θ⌉₊ : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        apply Real.sqrt_le_sqrt
        exact_mod_cast hsq
      linarith
    have h5 : M ≤ (θ / 2) * Real.sqrt n := by
      have hmul := (div_le_iff₀ hθ_pos).mp h4
      linarith
    have h6 : -2 * Real.log a ≤ M := le_max_right _ _
    dsimp only [a] at h2
    linarith
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn2
  let s₀ : Fin n := ⟨0, by omega⟩
  have hmin1 : minCut (cycleGraph n) = 1 := minCut_cycleGraph hn2
  have hS_min : IsGlobalMinCut (cycleGraph n) ({s₀} : Finset (Fin n)) := by
    refine isGlobalMinCut_iff.mpr ⟨(isSCut_singleton hcard s₀).isNonTrivialCut, ?_⟩
    rw [cutWeight_cycleGraph_singleton hn2, hmin1]
  have hunbal : (min ({s₀} : Finset (Fin n)).card
      (Finset.univ \ ({s₀} : Finset (Fin n))).card : ℝ) ≤
      sparsifyTheta (1 / 10) * Real.sqrt n / Real.log n := by
    have hmin_card : min ({s₀} : Finset (Fin n)).card
        (Finset.univ \ ({s₀} : Finset (Fin n))).card = 1 := by
      have hc1 : ({s₀} : Finset (Fin n)).card = 1 := Finset.card_singleton s₀
      have hc2 : (Finset.univ \ ({s₀} : Finset (Fin n))).card = n - 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc1]
      rw [hc1, hc2]
      omega
    rw [← Nat.cast_min, hmin_card, Nat.cast_one, le_div_iff₀ hlog_pos, one_mul]
    exact hlog_le
  have hpack := lemma_tree_packing hn2 (edmondsMinArbOracle_spec n) (cycleGraph n)
    (by rw [hmin1]; omega) (lamHat := 1) (by rw [hmin1]; norm_num) (by rw [hmin1]; norm_num)
    hS_min (Finset.mem_singleton_self s₀) hunbal 2
  have hpoly : PolyBoundedWeights (cycleGraph n) 0 := by
    rw [polyBoundedWeights_iff]
    intro u v
    simp only [cycleGraph, pow_zero]
    split_ifs <;> omega
  have hmain := hwhp hn2 hn_N₀ hpoly (isSTMinCutSolver_maxFlow (cycleGraph n))
    (edmondsMinArbOracle_spec n) (canonicalMaxFlowOracle_spec (Fin n))
  exact ⟨n, hn2, hpack, hmain⟩

end NonVacuityWitnesses

end Papers.arxiv_2104_07898
