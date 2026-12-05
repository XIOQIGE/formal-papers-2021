module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import Papers.arxiv_2104_13860.Defs
import CslibFrontier.Algorithms.Recursion.StackScheme
import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2104_13860.Diam2Branching
import Papers.arxiv_2104_13860.Diam2Recurrence
import Papers.arxiv_2104_13860.Diam2RuleB4
import Papers.arxiv_2104_13860.Diam2Rules
import Papers.arxiv_2104_13860.Diam2Scheme
import Papers.arxiv_2104_13860.Diam3Primitives
import Papers.arxiv_2104_13860.Edwards
import Papers.arxiv_2104_13860.PolyTimeSolvers

/-!
# Faster subexponential algorithm for diameter-2 graphs (Section 4)

This module assembles the Section 4 branching-and-domination algorithm of Dębski, Piecyk, and
Rzążewski (`arXiv:2104.13860`) as an explicit-stack recursion scheme `diam2Scheme`, proves
correctness and the closed-form tree-size bound `2 ^ (O(n ^ (1/3) * (log n)^2))` for every target
graph `H : LoopGraph (Fin q)` (`q ≥ 3`) satisfying `(P1)`, `(P2)`, and `(P3)`, and deduces
Theorem `thm:main` (`main.tex:370-373, 675`) for `List 3-Coloring` on diameter-2 graphs.

## Main results

* `Papers.arxiv_2104_13860.thm_diam2_p123_le`, `Papers.arxiv_2104_13860.thm_diam2_p123_eq`:
  `2 ^ (O(n ^ (1/3) * (log n)^2))`-time algorithm for `List H-Coloring` on diameter-2 graphs when
  `H` satisfies `(P1)`, `(P2)`, `(P3)`.
* `Papers.arxiv_2104_13860.thm_main`: Theorem `thm:main` (`main.tex:370-373`), solving
  `List 3-Coloring` on `n`-vertex diameter-2 graphs in time `2 ^ (O(n ^ (1/3) * (log n)^2))`.
* `Papers.arxiv_2104_13860.thm_main_le`: same bound for `diam(G) ≤ 2`.
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Algorithms.StackRecursion Cslib.Complexity Cslib.GenericRAM Turing.MultiTapeTM
open FinListGraph

section Diam2Alg

/-! ### Part 2: Invariant, generic loop helper, and closed-form recursion-tree bound -/

private def diam2Inv (q n₀ : ℕ) : Invariant RawInstance (Bool × ℕ) Bool where
  node r := RawValid q r ∧ r.1 ≤ n₀
  frame r a :=
    (RawValid q r ∧ r.1 ≤ n₀) ∧
      a.2 ≤ max (q * q + 2) ((q * n₀ + 2) ^ (2 * b4Cap q n₀ + 1))
  value _ := True

private theorem diam2_loop_eval {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (Inv : Invariant RawInstance (Bool × ℕ) Bool) (r : RawInstance) (M : ℕ)
    (ch : ℕ → RawInstance)
    (hfr : ∀ acc (j : ℕ), j < M → Inv.frame r (acc, j))
    (hnext_lt : ∀ acc (j : ℕ), j < M → (diam2Scheme H).next r (acc, j) = some (ch j))
    (hnext_done : ∀ acc, (diam2Scheme H).next r (acc, M) = none)
    (yj : Fin M → Bool) (Nj hj : Fin M → ℕ)
    (heval : ∀ j : Fin M, (diam2Scheme H).Eval Inv (ch j.val) (yj j) (Nj j) (hj j)) :
    ∃ (y : Bool) (N h : ℕ),
      (diam2Scheme H).Loop Inv r (false, 0) (y, M) N h ∧
      (y = true ↔ ∃ j : Fin M, yj j = true) ∧
      N = ∑ j : Fin M, Nj j ∧
      (∀ Hmax, (∀ j : Fin M, hj j ≤ Hmax) → h ≤ Hmax) := by
  have haux : ∀ k ≤ M, ∀ acc : Bool,
      ∃ (acc' : Bool) (N h : ℕ),
        (diam2Scheme H).Loop Inv r (acc, M - k) (acc', M) N h ∧
        (acc' = true ↔ acc = true ∨ ∃ j : Fin M, M - k ≤ j.val ∧ yj j = true) ∧
        N = ∑ j ∈ Finset.univ.filter (fun j : Fin M => M - k ≤ j.val), Nj j ∧
        (∀ Hmax, (∀ j : Fin M, hj j ≤ Hmax) → h ≤ Hmax) := by
    intro k
    induction k with
    | zero =>
      intro _ acc
      refine ⟨acc, 0, 0, Scheme.Loop.done (by simpa using hnext_done acc), ?_, ?_,
        fun _ _ => Nat.zero_le _⟩
      · constructor
        · exact Or.inl
        · rintro (h | ⟨j, hj1, _⟩)
          · exact h
          · have := j.isLt; omega
      · have hempty : (Finset.univ.filter fun j : Fin M => M - 0 ≤ j.val) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; have := j.isLt; omega
        rw [hempty, Finset.sum_empty]
    | succ k ihk =>
      intro hk acc
      set idx := M - (k + 1)
      have hidx_lt : idx < M := by omega
      let jf : Fin M := ⟨idx, hidx_lt⟩
      obtain ⟨acc', Nrest, hrest, hloop_rest, hacc'_iff, hNrest, hhrest⟩ :=
        ihk (by omega) (acc || yj jf)
      have hidx_succ : idx + 1 = M - k := by omega
      have hloop_i : (diam2Scheme H).Loop Inv r (acc, idx) (acc', M)
          (Nj jf + Nrest) (max (hj jf) hrest) :=
        Scheme.Loop.child (hfr acc idx hidx_lt) (hnext_lt acc idx hidx_lt) (heval jf)
          (by simpa [diam2Scheme_absorb, hidx_succ] using hloop_rest)
      refine ⟨acc', Nj jf + Nrest, max (hj jf) hrest, hloop_i, ?_, ?_, ?_⟩
      · rw [hacc'_iff, Bool.or_eq_true]
        constructor
        · rintro ((h | h) | ⟨j, hj1, hj2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨jf, le_rfl, h⟩
          · exact Or.inr ⟨j, by omega, hj2⟩
        · rintro (h | ⟨j, hj1, hj2⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hjeq : j.val = idx
            · have : j = jf := Fin.ext hjeq
              subst this; exact Or.inl (Or.inr hj2)
            · exact Or.inr ⟨j, by omega, hj2⟩
      · have hfilt : (Finset.univ.filter fun j : Fin M => idx ≤ j.val) =
            insert jf (Finset.univ.filter fun j : Fin M => M - k ≤ j.val) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jf]
          omega
        have hnotmem : jf ∉ Finset.univ.filter (fun j : Fin M => M - k ≤ j.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, jf]; omega
        rw [hfilt, Finset.sum_insert hnotmem, hNrest]
      · intro Hmax hle
        exact max_le (hle jf) (hhrest Hmax hle)
  obtain ⟨y, N, h, hloop, hy, hN, hh⟩ := haux M le_rfl false
  rw [Nat.sub_self] at hloop hy hN
  refine ⟨y, N, h, hloop, ?_, ?_, hh⟩
  · simpa using hy
  · have huniv : (Finset.univ.filter fun j : Fin M => 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [huniv] at hN; exact hN

private theorem diam2Scheme_eval {q : ℕ} (hq : 3 ≤ q) (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] (hP1 : H.HasPropertyP1) (hP2 : H.HasPropertyP2) (hP3 : H.HasPropertyP3)
    (n₀ L : ℕ) (hL2 : 2 ≤ L) (hnL : n₀ + 2 < 2 ^ L) (hnsz : n₀.size ≤ L) :
    ∀ (m : ℕ) (r : RawInstance) (hr : RawValid q r),
      r.1 ≤ n₀ →
      (rawToFinListGraph r hr).toSimpleGraph.ediam ≤ 2 →
      IsR1Closed (rawToFinListGraph r hr).toSimpleGraph H (rawToFinListGraph r hr).listFinset →
      rawVge3Count q r ≤ m →
      ∃ (y : Bool) (N h : ℕ),
        (diam2Scheme H).Eval (diam2Inv q n₀) r y N h ∧
        (y = true ↔ HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
          (rawToFinListGraph r hr).listFinset) ∧
        (N : ℝ) ≤ diam2H q L (rawVge3Count q r) ∧
        h ≤ rawVge3Count q r + 1 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hr hrn hdiam hR1 hm
    let Inv := diam2Inv q n₀
    let R := diam2Scheme H
    set mu := rawVge3Count q r
    have hmu_le_n : mu ≤ n₀ := (rawVge3Count_le q r).trans hrn
    have hnode : Inv.node r := ⟨hr, hrn⟩
    have hleaf_case : R.isLeaf r = true →
        ∃ (y : Bool) (N h : ℕ),
          R.Eval Inv r y N h ∧
          (y = true ↔ HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
            (rawToFinListGraph r hr).listFinset) ∧
          (N : ℝ) ≤ diam2H q L mu ∧ h ≤ mu + 1 := by
      intro hleaf
      refine ⟨R.leaf r, 1, 0, Scheme.Eval.leaf hnode hleaf trivial, ?_, ?_, Nat.zero_le _⟩
      · simp only [R, diam2Scheme_isLeaf, diam2Scheme_leaf, Bool.or_eq_true,
          Bool.not_eq_true'] at hleaf ⊢
        by_cases hemp : rawHasEmptyList q r = true
        · simp only [hemp, Bool.not_true, Bool.false_and, Bool.false_eq_true, false_iff]
          intro hhom
          obtain ⟨u, hu0⟩ := (rawHasEmptyList_eq_true_iff r hr).mp hemp
          obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp hhom
          have hmem := (isListHomomorphism_iff.mp hφ).2 u
          rw [Finset.card_eq_zero.mp hu0] at hmem
          exact Finset.notMem_empty _ hmem
        · have hemp' : rawHasEmptyList q r = false := Bool.eq_false_iff.mpr hemp
          have hno3 : rawHasVge3 q r = false := hleaf.resolve_left hemp
          simp only [hemp', Bool.not_false, Bool.true_and]
          have hle2 : ∀ u : Fin r.1, ((rawToFinListGraph r hr).listFinset u).card ≤ 2 := by
            intro u
            rw [← rawListSize_eq_card r hr u]
            have hu := List.any_eq_false.mp hno3 u.val (List.mem_range.mpr u.isLt)
            have : ¬ (3 ≤ rawListSize q r u.val) := by simpa using hu
            omega
          exact rawEdwardsSolveH_eq_true_iff H r hr hle2
      · simpa using diam2H_ge_one q L mu
    by_cases hleaf : R.isLeaf r = true
    · exact hleaf_case hleaf
    · have hleaf_f : R.isLeaf r = false := Bool.eq_false_iff.mpr hleaf
      have hno_emp : rawHasEmptyList q r = false := Bool.eq_false_iff.mpr fun h =>
        hleaf (by simp [R, diam2Scheme_isLeaf, h])
      have hv3_ex : rawHasVge3 q r = true := Bool.eq_true_of_not_eq_false fun h =>
        hleaf (by simp [R, diam2Scheme_isLeaf, h])
      have hmu_pos : 1 ≤ mu := by
        by_contra h0
        have hmu0 : rawVge3Count q r = 0 := by omega
        have hfv := (rawHasVge3_eq_false_iff_count r).mpr hmu0
        rw [hv3_ex] at hfv; exact absurd hfv (by decide)
      -- Helper to evaluate any empty-list child as a leaf with `N = 1`, `h = 0`.
      have heval_empty : ∀ (rc : RawInstance) (hrc : RawValid q rc), rc.1 ≤ n₀ →
          rawHasEmptyList q rc = true →
          R.Eval Inv rc false 1 0 ∧
          (false = true ↔ HasListHomomorphism (rawToFinListGraph rc hrc).toSimpleGraph H
            (rawToFinListGraph rc hrc).listFinset) := by
        intro rc hrc hrcn hemp
        have hl : R.isLeaf rc = true := by simp [R, diam2Scheme_isLeaf, hemp]
        have hlf : R.leaf rc = false := by simp [R, diam2Scheme_leaf, hemp]
        refine ⟨hlf ▸ Scheme.Eval.leaf ⟨hrc, hrcn⟩ hl trivial, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro hhom
        obtain ⟨u, hu0⟩ := (rawHasEmptyList_eq_true_iff rc hrc).mp hemp
        obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp hhom
        have hmem := (isListHomomorphism_iff.mp hφ).2 u
        rw [Finset.card_eq_zero.mp hu0] at hmem
        exact Finset.notMem_empty _ hmem
      -- Dispatch on `mu = 1` (B0) vs `mu ≥ 2` (B1 → B2 → B3 → B4).
      by_cases hmu1 : mu = 1
      · -- Case B0: `mu = 1`, every child is a leaf (`N_j = 1`, `h_j = 0`).
        obtain ⟨hch_spec, hhom_iff⟩ := caseB0_spec H r hr hmu1
        set v0 := ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0
        have hchild : ∀ j : Fin q,
            ∃ yj : Bool, R.Eval Inv (childFixOne H r v0 j.val) yj 1 0 ∧
              (yj = true ↔ ∃ hc : RawValid q (childFixOne H r v0 j.val),
                HasListHomomorphism (rawToFinListGraph (childFixOne H r v0 j.val) hc).toSimpleGraph
                  H (rawToFinListGraph (childFixOne H r v0 j.val) hc).listFinset) := by
          intro j
          obtain ⟨hrc, hlen, hcase⟩ := hch_spec j.val j.isLt
          have hl : R.isLeaf (childFixOne H r v0 j.val) = true := by
            rcases hcase with hemp | h0
            · simp [R, diam2Scheme_isLeaf, hemp]
            · simp [R, diam2Scheme_isLeaf, (rawHasVge3_eq_false_iff_count _).mpr h0]
          refine ⟨R.leaf (childFixOne H r v0 j.val),
            Scheme.Eval.leaf ⟨hrc, hlen.trans hrn⟩ hl trivial, ?_⟩
          rcases hcase with hemp | h0
          · have hlf : R.leaf (childFixOne H r v0 j.val) = false := by
              simp [R, diam2Scheme_leaf, hemp]
            rw [hlf]
            have hno := (heval_empty _ hrc (hlen.trans hrn) hemp).2
            simp only [Bool.false_eq_true, false_iff] at hno ⊢
            rintro ⟨hc', hh⟩
            exact hno ((hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh)
          · by_cases hemp : rawHasEmptyList q (childFixOne H r v0 j.val) = true
            · have hlf : R.leaf (childFixOne H r v0 j.val) = false := by
                simp [R, diam2Scheme_leaf, hemp]
              rw [hlf]
              have hno := (heval_empty _ hrc (hlen.trans hrn) hemp).2
              simp only [Bool.false_eq_true, false_iff] at hno ⊢
              rintro ⟨hc', hh⟩
              exact hno ((hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh)
            · have hemp' := Bool.eq_false_iff.mpr hemp
              have hno3 := (rawHasVge3_eq_false_iff_count _).mpr h0
              have hle2 : ∀ u : Fin (childFixOne H r v0 j.val).1,
                  ((rawToFinListGraph (childFixOne H r v0 j.val) hrc).listFinset u).card ≤ 2 := by
                intro u
                rw [← rawListSize_eq_card _ hrc u]
                have hu := List.any_eq_false.mp hno3 u.val (List.mem_range.mpr u.isLt)
                have : ¬ (3 ≤ rawListSize q (childFixOne H r v0 j.val) u.val) := by simpa using hu
                omega
              have hlf : R.leaf (childFixOne H r v0 j.val) = true ↔
                  HasListHomomorphism
                    (rawToFinListGraph (childFixOne H r v0 j.val) hrc).toSimpleGraph H
                    (rawToFinListGraph (childFixOne H r v0 j.val) hrc).listFinset := by
                simp only [R, diam2Scheme_leaf, hemp', Bool.not_false, Bool.true_and]
                exact rawEdwardsSolveH_eq_true_iff H _ hrc hle2
              rw [hlf]
              exact ⟨fun hh => ⟨hrc, hh⟩,
                fun ⟨hc', hh⟩ => (hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh⟩
        choose yj heval_j hyj using hchild
        obtain ⟨y, N, h, hloop, hy, hN, hh⟩ :=
          diam2_loop_eval H Inv r q (childFixOne H r v0)
            (fun _ j hj => ⟨hnode, le_trans (by nlinarith only [hj, hq]) (le_max_left _ _)⟩)
            (fun acc j hj => by
              simp only [diam2Scheme_next, diam2Next_B0 H hmu1, v0, hj, decide_true, ite_true,
                Nat.min_eq_right hj.le])
            (fun acc => by
              simp [diam2Scheme_next, diam2Next_B0 H hmu1])
            yj (fun _ => 1) (fun _ => 0) heval_j
        refine ⟨y, N + 1, h + 1, Scheme.Eval.call hnode hleaf_f hloop trivial, ?_, ?_, ?_⟩
        · rw [hy, hhom_iff]
          exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, (hyj j).mp hj⟩,
            fun ⟨idx, hidx, hc, hh⟩ => ⟨⟨idx, hidx⟩, (hyj ⟨idx, hidx⟩).mpr ⟨hc, hh⟩⟩⟩
        · rw [hN, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hmu1]
          have hb0 := diam2H_B0 hq hL2
          push_cast; linarith
        · have := hh 0 (fun _ => le_rfl); omega
      · -- Now `2 ≤ mu`, dispatch `B1 → B2 → B3 → B4`.
        have hmu2 : 2 ≤ mu := by omega
        have hmu_ne1 : (mu == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        cases hB1 : rawB1Vertex q r mu with
        | some v =>
          have hB1s := caseB1_spec H hP1 r hr hB1
          dsimp only at hB1s
          obtain ⟨hdeg_gt, hch_spec, hhom_iff⟩ := hB1s
          set d := rawVge3Deg q r v
          have hd_le_mu : d ≤ mu := rawVge3Deg_le_rawVge3Count r v
          set mu' := mu - d
          have hchild : ∀ j : Fin q,
              ∃ (yj : Bool) (Nj hj : ℕ),
                R.Eval Inv (childFixOne H r v j.val) yj Nj hj ∧
                (yj = true ↔ ∃ hc : RawValid q (childFixOne H r v j.val),
                  HasListHomomorphism (rawToFinListGraph (childFixOne H r v j.val) hc).toSimpleGraph
                    H (rawToFinListGraph (childFixOne H r v j.val) hc).listFinset) ∧
                (Nj : ℝ) ≤ diam2H q L mu' ∧ hj ≤ mu := by
            intro j
            obtain ⟨hrc, hlen, hcase⟩ := hch_spec j.val j.isLt
            rcases hcase with hemp | ⟨hdrop, hed_eq, hR1c⟩
            · obtain ⟨he, hiff⟩ := heval_empty _ hrc (hlen.trans hrn) hemp
              refine ⟨false, 1, 0, he, ?_, by simpa using diam2H_ge_one q L mu', Nat.zero_le _⟩
              simp only [Bool.false_eq_true, false_iff] at hiff ⊢
              rintro ⟨hc', hh⟩
              exact hiff ((hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh)
            · have hle_mu' : rawVge3Count q (childFixOne H r v j.val) ≤ mu' := by omega
              have hlt_m : rawVge3Count q (childFixOne H r v j.val) < m := by
                have hd_pos : 1 ≤ d := by
                  by_contra h0; have : d = 0 := by omega
                  have hpos : (0 : ℝ) < (mu : ℝ) ^ ((2 : ℝ) / 3) := by positivity
                  rw [this, Nat.cast_zero] at hdeg_gt; linarith
                omega
              have hcnt_lt : rawVge3Count q (childFixOne H r v j.val) < mu := by
                have hd_pos : 1 ≤ d := by
                  by_contra h0; have : d = 0 := by omega
                  have hpos : (0 : ℝ) < (mu : ℝ) ^ ((2 : ℝ) / 3) := by positivity
                  rw [this, Nat.cast_zero] at hdeg_gt; linarith
                omega
              obtain ⟨yj, Nj, hj, he, hiff, hN, hh⟩ :=
                ih (rawVge3Count q (childFixOne H r v j.val)) hlt_m _ hrc (hlen.trans hrn)
                  (hed_eq.le.trans hdiam) hR1c le_rfl
              refine ⟨yj, Nj, hj, he, ?_, hN.trans (diam2H_mono q L hle_mu'), by omega⟩
              rw [hiff]
              exact ⟨fun hh => ⟨hrc, hh⟩,
                fun ⟨hc', hh⟩ => (hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh⟩
          choose yj Nj hj heval_j hyj hNj hhj using hchild
          obtain ⟨y, N, h, hloop, hy, hN, hh⟩ :=
            diam2_loop_eval H Inv r q (childFixOne H r v)
              (fun _ j hj => ⟨hnode, le_trans (by nlinarith only [hj, hq]) (le_max_left _ _)⟩)
              (fun acc j hj => by
                simp only [diam2Scheme_next, diam2Next_B1 H hmu_ne1 hB1, hj, decide_true, ite_true,
                  Nat.min_eq_right hj.le])
              (fun acc => by
                simp [diam2Scheme_next, diam2Next_B1 H hmu_ne1 hB1])
              yj Nj hj heval_j
          refine ⟨y, N + 1, h + 1, Scheme.Eval.call hnode hleaf_f hloop trivial, ?_, ?_, ?_⟩
          · rw [hy, hhom_iff]
            exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, (hyj j).mp hj⟩,
              fun ⟨idx, hidx, hc, hh⟩ => ⟨⟨idx, hidx⟩, (hyj ⟨idx, hidx⟩).mpr ⟨hc, hh⟩⟩⟩
          · have hdrop_r : (mu : ℝ) ^ ((2 : ℝ) / 3) ≤ (mu : ℝ) - (mu' : ℝ) := by
              have hsub : ((mu' : ℕ) : ℝ) = (mu : ℝ) - (d : ℝ) := by
                dsimp [mu']; rw [Nat.cast_sub hd_le_mu]
              linarith
            have hsum : ((N + 1 : ℕ) : ℝ) ≤ 1 + (q : ℝ) * diam2H q L mu' := by
              rw [hN]; push_cast
              have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hNj j
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
              linarith
            exact hsum.trans (diam2H_B1 hq hL2 hmu2 hdrop_r)
          · have := hh mu hhj; omega
        | none =>
          cases hB2 : rawB2Vertex q r mu with
          | some v =>
            have hB2s := caseB2_spec (by omega : 1 ≤ q) H hP1 hP2 r hr hR1 hno_emp hdiam hB2
            dsimp only at hB2s
            obtain ⟨aBad, hch_spec, hhom_iff⟩ := hB2s
            set mu' : ℕ := Nat.floor ((mu : ℝ) - (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2))
            have hdrop_r : (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) ≤ (mu : ℝ) - (mu' : ℝ) := by
              have hnn : (0 : ℝ) ≤ (mu : ℝ) - (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) := by
                have hle : (mu : ℝ) ^ ((2 : ℝ) / 3) ≤ (mu : ℝ) := by
                  calc (mu : ℝ) ^ ((2 : ℝ) / 3) ≤ (mu : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmu_pos) (by norm_num)
                    _ = (mu : ℝ) := Real.rpow_one _
                have hq2 : (1 : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by
                  have hq_r : (3 : ℝ) ≤ q := by exact_mod_cast hq
                  nlinarith only [hq_r]
                have hdiv :
                    (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) ≤ (mu : ℝ) ^ ((2 : ℝ) / 3) :=
                  div_le_self (by positivity) hq2
                linarith
              have hfl := Nat.floor_le hnn
              linarith
            have hchild : ∀ j : Fin q,
                ∃ (yj : Bool) (Nj hj : ℕ),
                  R.Eval Inv (childFixOne H r v j.val) yj Nj hj ∧
                  (yj = true ↔ ∃ hc : RawValid q (childFixOne H r v j.val),
                    HasListHomomorphism
                      (rawToFinListGraph (childFixOne H r v j.val) hc).toSimpleGraph H
                      (rawToFinListGraph (childFixOne H r v j.val) hc).listFinset) ∧
                  (Nj : ℝ) ≤ (if j = aBad then diam2H q L (mu - 1) else diam2H q L mu') ∧
                  hj ≤ mu := by
              intro j
              obtain ⟨hrc, hlen, hcase⟩ := hch_spec j.val j.isLt
              rcases hcase with hemp | ⟨hdrop1, hed_eq, hR1c, hgood⟩
              · obtain ⟨he, hiff⟩ := heval_empty _ hrc (hlen.trans hrn) hemp
                refine ⟨false, 1, 0, he, ?_, ?_, Nat.zero_le _⟩
                · simp only [Bool.false_eq_true, false_iff] at hiff ⊢
                  rintro ⟨hc', hh⟩
                  exact hiff ((hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh)
                · split_ifs <;> simpa using diam2H_ge_one q L _
              · obtain ⟨yj, Nj, hj, he, hiff, hN, hh⟩ :=
                  ih (rawVge3Count q (childFixOne H r v j.val)) (by omega) _ hrc (hlen.trans hrn)
                    (hed_eq.le.trans hdiam) hR1c le_rfl
                refine ⟨yj, Nj, hj, he, ?_, ?_, by omega⟩
                · rw [hiff]
                  exact ⟨fun hh => ⟨hrc, hh⟩,
                    fun ⟨hc', hh⟩ => (hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh⟩
                · split_ifs with hjbad
                  · exact hN.trans (diam2H_mono q L (by omega))
                  · have hgv := hgood (fun h => hjbad (Fin.ext h))
                    have hle_fl : rawVge3Count q (childFixOne H r v j.val) ≤ mu' :=
                      Nat.le_floor (by linarith)
                    exact hN.trans (diam2H_mono q L hle_fl)
            choose yj Nj hj heval_j hyj hNj hhj using hchild
            obtain ⟨y, N, h, hloop, hy, hN, hh⟩ :=
              diam2_loop_eval H Inv r q (childFixOne H r v)
                (fun _ j hj => ⟨hnode, le_trans (by nlinarith only [hj, hq]) (le_max_left _ _)⟩)
                (fun acc j hj => by
                  simp only [diam2Scheme_next, diam2Next_B2 H hmu_ne1 hB1 hB2, hj, decide_true,
                    ite_true, Nat.min_eq_right hj.le])
                (fun acc => by
                  simp [diam2Scheme_next, diam2Next_B2 H hmu_ne1 hB1 hB2])
                yj Nj hj heval_j
            refine ⟨y, N + 1, h + 1, Scheme.Eval.call hnode hleaf_f hloop trivial, ?_, ?_, ?_⟩
            · rw [hy, hhom_iff]
              exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, (hyj j).mp hj⟩,
                fun ⟨idx, hidx, hc, hh⟩ => ⟨⟨idx, hidx⟩, (hyj ⟨idx, hidx⟩).mpr ⟨hc, hh⟩⟩⟩
            · have hsum : ((N + 1 : ℕ) : ℝ) ≤
                  1 + diam2H q L (mu - 1) + ((q - 1 : ℕ) : ℝ) * diam2H q L mu' := by
                rw [hN]; push_cast
                have hother : ∑ j ∈ Finset.univ.erase aBad, diam2H q L mu' =
                    ((q - 1 : ℕ) : ℝ) * diam2H q L mu' := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ aBad),
                    Finset.card_fin, nsmul_eq_mul]
                have hsplit : ∑ j : Fin q,
                    (if j = aBad then diam2H q L (mu - 1) else diam2H q L mu') =
                    diam2H q L (mu - 1) + ((q - 1 : ℕ) : ℝ) * diam2H q L mu' := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aBad)]
                  simp only [ite_true]
                  congr 1
                  calc ∑ x ∈ Finset.univ.erase aBad,
                          (if x = aBad then diam2H q L (mu - 1) else diam2H q L mu')
                      = ∑ _x ∈ Finset.univ.erase aBad, diam2H q L mu' :=
                        Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
                    _ = ((q - 1 : ℕ) : ℝ) * diam2H q L mu' := hother
                have hle2 := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hNj j).trans_eq
                  hsplit
                linarith
              have hmu_lt : mu < 2 ^ L := by omega
              have hm_le : q - 1 ≤ q ^ 2 := by
                rw [sq]; have : q ≤ q * q := Nat.le_mul_self q; omega
              exact hsum.trans (diam2H_B2_B3 hq hL2 hmu2 hmu_lt hm_le hdrop_r)
            · have := hh mu hhj; omega
          | none =>
            cases hB3 : rawB3First q r mu with
            | some u =>
              have hup := List.find?_some hB3
              simp only [Bool.and_eq_true] at hup
              obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hup.2
              have hB3s := caseB3_spec H hP1 hP2 hP3 r hr hdiam hB3 hv
              dsimp only at hB3s
              obtain ⟨hcomm_gt, hch_spec, hhom_iff⟩ := hB3s
              set c := rawCommon3Count q r u v
              have hc_le : c ≤ mu := rawCommon3Count_le_rawVge3Count r u v
              set mu' := mu - c
              have hdrop_r :
                  (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) ≤ (mu : ℝ) - (mu' : ℝ) := by
                have hsub : ((mu' : ℕ) : ℝ) = (mu : ℝ) - (c : ℝ) := by
                  dsimp [mu']; rw [Nat.cast_sub hc_le]
                have hq2 : (1 : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by
                  have hq_r : (3 : ℝ) ≤ q := by exact_mod_cast hq
                  nlinarith only [hq_r]
                have hdiv :
                    (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) ≤ (mu : ℝ) ^ ((2 : ℝ) / 3) :=
                  div_le_self (by positivity) hq2
                linarith
              have hchild : ∀ j : Fin (q * q + 1),
                  ∃ (yj : Bool) (Nj hj : ℕ),
                    R.Eval Inv (childB3 H r u v j.val) yj Nj hj ∧
                    (yj = true ↔ ∃ hc : RawValid q (childB3 H r u v j.val),
                      HasListHomomorphism
                        (rawToFinListGraph (childB3 H r u v j.val) hc).toSimpleGraph H
                        (rawToFinListGraph (childB3 H r u v j.val) hc).listFinset) ∧
                    (Nj : ℝ) ≤
                      (if j.val < q * q then diam2H q L mu' else diam2H q L (mu - 1)) ∧
                    hj ≤ mu := by
                intro j
                obtain ⟨hrc, hlen, hcase⟩ := hch_spec j.val j.isLt
                rcases hcase with hemp | ⟨hdrop1, hed, hR1c, hdropC⟩
                · obtain ⟨he, hiff⟩ := heval_empty _ hrc (hlen.trans hrn) hemp
                  refine ⟨false, 1, 0, he, ?_, ?_, Nat.zero_le _⟩
                  · simp only [Bool.false_eq_true, false_iff] at hiff ⊢
                    rintro ⟨hc', hh⟩
                    exact hiff ((hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh)
                  · split_ifs <;> simpa using diam2H_ge_one q L _
                · obtain ⟨yj, Nj, hj, he, hiff, hN, hh⟩ :=
                    ih (rawVge3Count q (childB3 H r u v j.val)) (by omega) _ hrc (hlen.trans hrn)
                      hed hR1c le_rfl
                  refine ⟨yj, Nj, hj, he, ?_, ?_, by omega⟩
                  · rw [hiff]
                    exact ⟨fun hh => ⟨hrc, hh⟩,
                      fun ⟨hc', hh⟩ => (hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh⟩
                  · split_ifs with hlt
                    · have hle := hdropC hlt
                      exact hN.trans (diam2H_mono q L (by omega))
                    · exact hN.trans (diam2H_mono q L (by omega))
              choose yj Nj hj heval_j hyj hNj hhj using hchild
              obtain ⟨y, N, h, hloop, hy, hN, hh⟩ :=
                diam2_loop_eval H Inv r (q * q + 1) (childB3 H r u v)
                  (fun _ j hj => ⟨hnode, le_trans (by omega) (le_max_left _ _)⟩)
                  (fun acc j hj => by
                    simp only [diam2Scheme_next, diam2Next_B3 H hmu_ne1 hB1 hB2 hB3 hv, hj,
                      decide_true, ite_true, Nat.min_eq_right hj.le])
                  (fun acc => by
                    simp [diam2Scheme_next, diam2Next_B3 H hmu_ne1 hB1 hB2 hB3 hv])
                  yj Nj hj heval_j
              refine ⟨y, N + 1, h + 1, Scheme.Eval.call hnode hleaf_f hloop trivial, ?_, ?_, ?_⟩
              · rw [hy, hhom_iff]
                exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, (hyj j).mp hj⟩,
                  fun ⟨idx, hidx, hc, hh⟩ => ⟨⟨idx, hidx⟩, (hyj ⟨idx, hidx⟩).mpr ⟨hc, hh⟩⟩⟩
              · have hsum : ((N + 1 : ℕ) : ℝ) ≤
                    1 + diam2H q L (mu - 1) + ((q ^ 2 : ℕ) : ℝ) * diam2H q L mu' := by
                  rw [hN]; push_cast
                  have hsplit : ∑ j : Fin (q * q + 1),
                      (if j.val < q * q then diam2H q L mu' else diam2H q L (mu - 1)) =
                      diam2H q L (mu - 1) + ((q ^ 2 : ℕ) : ℝ) * diam2H q L mu' := by
                    rw [Fin.sum_univ_castSucc]
                    simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last,
                      lt_self_iff_false, ite_false, Finset.sum_const, Finset.card_fin,
                      nsmul_eq_mul, sq, Nat.cast_mul]
                    ring
                  have hle := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hNj j).trans_eq
                    hsplit
                  push_cast at hle ⊢
                  linarith
                have hmu_lt : mu < 2 ^ L := by omega
                exact hsum.trans (diam2H_B2_B3 hq hL2 hmu2 hmu_lt le_rfl hdrop_r)
              · have := hh mu hhj; omega
            | none =>
              -- Case B4!
              have hB4s := caseB4_spec hq H hP1 hP2 hP3 r hr hmu2 hB1 hB2 hB3
              dsimp only at hB4s
              obtain ⟨hch_spec, hhom_iff⟩ := hB4s
              set B := q * mu + 2
              set k := b4Cap q mu
              set M := B ^ (2 * k + 1)
              have hM_le_n : M ≤ (q * n₀ + 2) ^ (2 * b4Cap q n₀ + 1) := by
                have hB_le : B ≤ q * n₀ + 2 :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left q hmu_le_n) 2
                have hk_le : 2 * k + 1 ≤ 2 * b4Cap q n₀ + 1 :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left 2 (b4Cap_mono hmu_le_n)) 1
                calc B ^ (2 * k + 1)
                    ≤ (q * n₀ + 2) ^ (2 * k + 1) := Nat.pow_le_pow_left hB_le _
                  _ ≤ (q * n₀ + 2) ^ (2 * b4Cap q n₀ + 1) :=
                      Nat.pow_le_pow_right (by omega) hk_le
              have hchild : ∀ j : Fin M,
                  ∃ (yj : Bool) (Nj hj fj : ℕ),
                    R.Eval Inv (childB4 H r mu j.val) yj Nj hj ∧
                    (yj = true ↔ ∃ hc : RawValid q (childB4 H r mu j.val),
                      HasListHomomorphism
                        (rawToFinListGraph (childB4 H r mu j.val) hc).toSimpleGraph H
                        (rawToFinListGraph (childB4 H r mu j.val) hc).listFinset) ∧
                    (fj = 0 ∨ 2 * q * fj ≤ (2 * q - 1) * mu) ∧
                    (Nj : ℝ) ≤ diam2H q L fj ∧ hj ≤ mu := by
                intro j
                obtain ⟨hrc, hlen, hcase⟩ := hch_spec j.val j.isLt
                rcases hcase with hemp | ⟨hdrop2q, hdrop1, hed_eq, hR1c⟩
                · obtain ⟨he, hiff⟩ := heval_empty _ hrc (hlen.trans hrn) hemp
                  refine ⟨false, 1, 0, 0, he, ?_, Or.inl rfl,
                    by simpa using diam2H_ge_one q L 0, Nat.zero_le _⟩
                  simp only [Bool.false_eq_true, false_iff] at hiff ⊢
                  rintro ⟨hc', hh⟩
                  exact hiff ((hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh)
                · have hlt_m : rawVge3Count q (childB4 H r mu j.val) < m := by
                    dsimp only [mu] at hdrop1 ⊢; omega
                  obtain ⟨yj, Nj, hj, he, hiff, hN, hh⟩ :=
                    ih (rawVge3Count q (childB4 H r mu j.val)) hlt_m _ hrc (hlen.trans hrn)
                      (hed_eq.le.trans hdiam) hR1c le_rfl
                  refine ⟨yj, Nj, hj, rawVge3Count q (childB4 H r mu j.val), he, ?_,
                    Or.inr hdrop2q, hN, by dsimp only [mu] at hdrop1 ⊢; omega⟩
                  rw [hiff]
                  exact ⟨fun hh => ⟨hrc, hh⟩,
                    fun ⟨hc', hh⟩ => (hasListHomomorphism_of_raw_eq rfl hc' hrc).mp hh⟩
              choose yj Nj hj fj heval_j hyj hfj hNj hhj using hchild
              obtain ⟨y, N, h, hloop, hy, hN, hh⟩ :=
                diam2_loop_eval H Inv r M (childB4 H r mu)
                  (fun _ j hj => ⟨hnode, le_trans (by omega) (le_max_right _ _)⟩)
                  (fun acc j hj => by
                    have hlt : j < (q * rawVge3Count q r + 2) ^
                        (2 * b4Cap q (rawVge3Count q r) + 1) := hj
                    simp [diam2Scheme_next, diam2Next_B4 H hmu_ne1 hB1 hB2 hB3, mu, hlt])
                  (fun acc => by
                    simp [diam2Scheme_next, diam2Next_B4 H hmu_ne1 hB1 hB2 hB3, B, k, M, mu])
                  yj Nj hj heval_j
              refine ⟨y, N + 1, h + 1, Scheme.Eval.call hnode hleaf_f hloop trivial, ?_, ?_, ?_⟩
              · rw [hy, hhom_iff]
                exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, (hyj j).mp hj⟩,
                  fun ⟨idx, hidx, hc, hh⟩ => ⟨⟨idx, hidx⟩, (hyj ⟨idx, hidx⟩).mpr ⟨hc, hh⟩⟩⟩
              · have hsum : ((N + 1 : ℕ) : ℝ) ≤ 1 + ∑ j : Fin M, diam2H q L (fj j) := by
                  rw [hN]; push_cast
                  have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hNj j
                  linarith
                have hmu_le_L : mu + 2 < 2 ^ L := by omega
                have hmu_sz : mu.size ≤ L := (nat_size_mono hmu_le_n).trans hnsz
                exact hsum.trans (diam2H_B4 hq hL2 hmu2 hmu_le_L hmu_sz fj hfj)
              · have := hh mu hhj; omega

/-! ### Part 3: Native certificate, runtime bound, and headline theorems -/

private theorem diam2_decidableInTimeO {q : ℕ} (hq : 3 ≤ q) (H : LoopGraph (Fin q))
    (hP1 : H.HasPropertyP1) (hP2 : H.HasPropertyP2) (hP3 : H.HasPropertyP3) (exactDiam : Bool) :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO
        (if exactDiam then ListHColoringDiamEq H 2 else ListHColoringDiamLe H 2)
        (FinListGraph.enc q)
        (fun I =>
          2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2)) := by
  classical
  let diamChk : RawInstance → Bool :=
    fun r => if exactDiam then rawCheckDiamEq 2 r else rawCheckDiamLe 2 r
  have hdiamChk : ComputableInPolyTime diamChk encRaw encBool := by
    cases exactDiam
    · exact computableInPolyTime_rawCheckDiamLe 2
    · exact computableInPolyTime_rawCheckDiamEq 2
  let R := diam2Scheme H
  let encA := encPair encBool encNat
  have hR_poly := diam2Scheme_polyTime H
  have hleaf_poly : ComputableInPolyTime R.leaf encRaw encBool :=
    diam2Scheme_leaf_polyTime H
  let cleaf := NativeCertificate.ofPolyTime hleaf_poly
  let fuelFn : RawInstance → ℕ :=
    fun r => if diamChk r then 2 ^ diam2FuelExp q r.1 else 1
  have hfuel_poly : ComputableInPolyTime fuelFn encRaw encNat := by
    unfold fuelFn
    have hE : ComputableInPolyTime (fun r : RawInstance => diam2FuelExp q r.1)
        encRaw encUnary :=
      (computableInPolyTime_diam2FuelExp q).comp
        (ComputableInPolyTime.fst encUnary (encPair encBits encBits))
    exact ComputableInPolyTime.ite' hdiamChk
      (ComputableInPolyTime.binary_two_pow.comp hE) (ComputableInPolyTime.const 1)
  let rootFn : RawInstance → RawInstance :=
    fun r => if diamChk r then rawReduceR1 H r else (0, [], [])
  have hroot_poly : ComputableInPolyTime rootFn encRaw encRaw :=
    ComputableInPolyTime.ite' hdiamChk (computableInPolyTime_rawReduceR1 H)
      (ComputableInPolyTime.const (0, [], []))
  let cfuel := NativeCertificate.ofPolyTime hfuel_poly
  let croot := NativeCertificate.ofPolyTime hroot_poly
  let crun := R.certificate hR_poly cleaf cfuel croot
  let cdiam := NativeCertificate.ofPolyTime hdiamChk
  have hpost_poly : ComputableInPolyTime
      (fun p : Bool × Option Bool => p.1 && p.2.getD false)
      (encPair encBool (encOption encBool)) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.fst encBool (encOption encBool)).prod
        (ComputableInPolyTime.optionGetDWithInput
          (ComputableInPolyTime.snd encBool (encOption encBool))
          (ComputableInPolyTime.const false)))
  let cpost := NativeCertificate.ofPolyTime hpost_poly
  let cfinal : NativeCertificate
      (fun r : RawInstance => diamChk r && (R.run fuelFn rootFn r).getD false)
      encRaw encBool :=
    cpost.comp (cdiam.prod crun)
  obtain ⟨K, hK⟩ := R.certificate_le hR_poly cleaf
  obtain ⟨cL, eL, hPL⟩ := (NativeCertificate.ofPolyTime_isPolynomial hleaf_poly).1.exists_le
  obtain ⟨cLs, eLs, hPLs⟩ := (NativeCertificate.ofPolyTime_isPolynomial hleaf_poly).2.exists_le
  obtain ⟨cF, eF, hPF⟩ := (NativeCertificate.ofPolyTime_isPolynomial hfuel_poly).1.exists_le
  obtain ⟨cR, eR, hPR⟩ := (NativeCertificate.ofPolyTime_isPolynomial hroot_poly).1.exists_le
  obtain ⟨cD, eD, hPD⟩ := (NativeCertificate.ofPolyTime_isPolynomial hdiamChk).1.exists_le
  obtain ⟨cP, eP, hPP⟩ := (NativeCertificate.ofPolyTime_isPolynomial hpost_poly).1.exists_le
  obtain ⟨C0, hC0_pos, hC0⟩ := diam2FuelExp_le_real q
  -- Semantic correctness on `I.toRaw` and evaluation witnesses.
  have hrun_spec : ∀ I : FinListGraph q,
      ((diamChk I.toRaw && (R.run fuelFn rootFn I.toRaw).getD false) = true ↔
        I ∈ (if exactDiam then ListHColoringDiamEq H 2 else ListHColoringDiamLe H 2)) ∧
      ∃ (y : Bool) (N h : ℕ),
        (diamChk I.toRaw = true →
          R.Eval (diam2Inv q I.n) (rootFn I.toRaw) y N h ∧
          2 * N - 1 ≤ fuelFn I.toRaw ∧ h ≤ I.n + 1) ∧
        (diamChk I.toRaw = false →
          R.Eval (diam2Inv q 0) (rootFn I.toRaw) y N h ∧
          2 * N - 1 ≤ fuelFn I.toRaw ∧ h = 0) := by
    intro I
    have hr_val := rawValid_toRaw I
    by_cases hchk : diamChk I.toRaw = true
    · have hdiamI : I.toSimpleGraph.ediam ≤ 2 := by
        cases exactDiam
        · exact (rawCheckDiamLe_eq_true_iff (d := 2) I (by omega)).mp hchk
        · exact ((rawCheckDiamEq_eq_true_iff (d := 2) I (by omega) (by omega)).mp hchk).le
      have hmem_of_hom : HasListHomomorphism (rawToFinListGraph I.toRaw hr_val).toSimpleGraph H
            (rawToFinListGraph I.toRaw hr_val).listFinset ↔
          I ∈ (if exactDiam then ListHColoringDiamEq H 2 else ListHColoringDiamLe H 2) := by
        rw [rawToFinListGraph_toRaw]
        cases exactDiam
        · simp only [Bool.false_eq_true, ite_false, mem_listHColoringDiamLe]
          exact ⟨fun hh => ⟨hdiamI, hh⟩, fun hh => hh.2⟩
        · simp only [ite_true, mem_listHColoringDiamEq]
          exact ⟨fun hh => ⟨(rawCheckDiamEq_eq_true_iff (d := 2) I (by omega) (by omega)).mp hchk,
              hh⟩,
            fun hh => hh.2⟩
      have hdiam_raw : (rawToFinListGraph I.toRaw hr_val).toSimpleGraph.ediam ≤ 2 := by
        rwa [rawToFinListGraph_toRaw]
      obtain ⟨hr1, hG1, _, hhom1, hR1⟩ := rawReduceR1_spec H I.toRaw hr_val
      have hr1_1 : (rawReduceR1 H I.toRaw).1 = I.n := toRaw_fst I
      have hroot_eq : rootFn I.toRaw = rawReduceR1 H I.toRaw := by
        simp only [rootFn, hchk, ite_true]
      set L := max 2 (I.n + 4).size
      have hL2 : 2 ≤ L := le_max_left 2 _
      have hnsz : I.n.size ≤ L :=
        (nat_size_mono (by omega : I.n ≤ I.n + 4)).trans (le_max_right 2 _)
      have hnL : I.n + 2 < 2 ^ L := by
        have h1 : I.n + 4 < 2 ^ (I.n + 4).size := Nat.lt_size_self (I.n + 4)
        have h2 : 2 ^ (I.n + 4).size ≤ 2 ^ L :=
          Nat.pow_le_pow_right (by norm_num) (le_max_right 2 _)
        omega
      have hdiam1 : (rawToFinListGraph (rawReduceR1 H I.toRaw) hr1).toSimpleGraph.ediam ≤ 2 := by
        rw [hG1]; exact hdiam_raw
      obtain ⟨y, N, h, heval, hy_iff, hN_le, hh_le⟩ :=
        diam2Scheme_eval hq H hP1 hP2 hP3 I.n L hL2 hnL hnsz I.n (rawReduceR1 H I.toRaw) hr1
          hr1_1.le hdiam1 hR1 ((rawVge3Count_le q _).trans hr1_1.le)
      have hmu_le_n : rawVge3Count q (rawReduceR1 H I.toRaw) ≤ I.n :=
        (rawVge3Count_le q _).trans hr1_1.le
      have hfuel_ge : 2 * N - 1 ≤ fuelFn I.toRaw := by
        simp only [fuelFn, hchk, ite_true, toRaw_fst]
        have hN_r : (N : ℝ) ≤ diam2H q L I.n := hN_le.trans (diam2H_mono q L hmu_le_n)
        have h2N_r : ((2 * N - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (diam2FuelExp q I.n : ℕ) := by
          have h1 : ((2 * N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
            have : 2 * N - 1 ≤ 2 * N := Nat.sub_le _ _
            have hc : ((2 * N - 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at hc; exact hc
          calc ((2 * N - 1 : ℕ) : ℝ)
              ≤ 2 * diam2H q L I.n := by linarith
            _ ≤ (2 : ℝ) ^ (diam2FuelExp q I.n) := two_mul_diam2H_le_pow_fuelExp q I.n
        exact_mod_cast h2N_r
      have heval_root : R.Eval (diam2Inv q I.n) (rootFn I.toRaw) y N h := by
        rw [hroot_eq]; exact heval
      have hrun_eq : R.run fuelFn rootFn I.toRaw = some y := R.run_eq_some heval_root hfuel_ge
      refine ⟨?_, y, N, h, fun _ => ⟨heval_root, hfuel_ge, by omega⟩,
        fun h => absurd hchk (by simp [h])⟩
      simp only [hchk, Bool.true_and, hrun_eq, Option.getD_some, hy_iff, hhom1]
      exact hmem_of_hom
    · have hchk_f : diamChk I.toRaw = false := Bool.eq_false_iff.mpr hchk
      have hroot_eq : rootFn I.toRaw = (0, [], []) := by simp [rootFn, hchk_f]
      have hval0 : RawValid q (0, [], []) :=
        ⟨by simp, by simp, fun u => absurd u.isLt (by omega), fun u => absurd u.isLt (by omega)⟩
      have hleaf0 : R.isLeaf (0, [], []) = true := by
        simp [R, diam2Scheme_isLeaf, rawHasVge3_of_fst_zero q (r := (0, [], [])) rfl]
      have heval0 : R.Eval (diam2Inv q 0) (rootFn I.toRaw) (R.leaf (0, [], [])) 1 0 := by
        rw [hroot_eq]; exact Scheme.Eval.leaf ⟨hval0, le_rfl⟩ hleaf0 trivial
      refine ⟨?_, R.leaf (0, [], []), 1, 0, fun h => absurd h hchk,
        fun _ => ⟨heval0, by simp [fuelFn, hchk_f], rfl⟩⟩
      simp only [hchk_f, Bool.false_and, Bool.false_eq_true, false_iff]
      cases exactDiam
      · simp only [Bool.false_eq_true, ite_false, mem_listHColoringDiamLe]
        intro hmem; exact hchk ((rawCheckDiamLe_eq_true_iff I (by omega)).mpr hmem.1)
      · simp only [ite_true, mem_listHColoringDiamEq]
        intro hmem; exact hchk ((rawCheckDiamEq_eq_true_iff I (by omega) (by omega)).mpr hmem.1)
  -- Uniform polynomial envelope `Fbound n` of degree `3` in `n + 2`.
  let Cenv : ℕ := 24 * (q + 2) * (technicalConst q + q + 2) + 80
  let Fbound (n : ℕ) : ℕ := Cenv * (n + 2) ^ 3
  have hinv_F : ∀ (n : ℕ),
      (∀ x, (diam2Inv q n).node x → (encRaw x).length ≤ Fbound n) ∧
      (∀ x a, (diam2Inv q n).frame x a → (encPair encRaw encA (x, a)).length ≤ Fbound n) ∧
      (∀ y, (diam2Inv q n).value y → (encBool y).length ≤ Fbound n) := by
    intro n
    have hge1 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    have hge1_3 : 1 ≤ (n + 2) ^ 3 := Nat.pow_pos (by omega)
    have hlin : n + 2 ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_self (n + 2)
    have hsq_le3 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hnode_le : ∀ x : RawInstance, (diam2Inv q n).node x →
        (encRaw x).length ≤ (6 * q + 16) * (n + 2) ^ 2 := by
      intro x hx
      have hrlen : (encRaw x).length ≤ 6 * (x.1 * x.1) + 6 * (q * x.1) + 10 := by
        simpa only [Nat.mul_assoc] using length_encRaw_le x hx.1
      have hx1 : x.1 ≤ n := hx.2
      have h1 : x.1 * x.1 ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : q * x.1 ≤ q * (n + 2) ^ 2 := Nat.mul_le_mul_left q (by omega)
      have hexp : (6 * q + 16) * (n + 2) ^ 2 = 6 * (q * (n + 2) ^ 2) + 16 * (n + 2) ^ 2 := by ring
      omega
    have hCenv_ge : 6 * q + 16 ≤ Cenv := by
      dsimp only [Cenv]
      have h1 : 24 * (q + 2) ≤ 24 * (q + 2) * (technicalConst q + q + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine ⟨fun x hx => (hnode_le x hx).trans (Nat.mul_le_mul hCenv_ge hsq_le3),
      fun x a hfr => ?_, ?_⟩
    swap
    · intro y _
      simp only [encBool_apply, List.length_singleton, Fbound]
      have h1 : 1 ≤ Cenv := by dsimp only [Cenv]; omega
      exact Nat.mul_le_mul h1 hge1_3
    have hn_x := hnode_le x hfr.1
    have hidx_sz : (encNat a.2).length ≤
        (q + 2) * (2 * technicalConst q + 2) * (n + 2) ^ 3 + (q * q + 2) + 4 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have hB_lt : q * n + 2 < 2 ^ (q * n + 2).size := Nat.lt_size_self _
      have hB_sz : (q * n + 2).size ≤ q * n + 2 := nat_size_le_self _
      have hB_sz2 : (q * n + 2).size ≤ (q + 2) * (n + 2) := by
        have : (q + 2) * (n + 2) = q * n + 2 * q + 2 * n + 4 := by ring
        omega
      have hk_le : 2 * b4Cap q n + 1 ≤ (2 * technicalConst q + 2) * (n + 2) ^ 2 := by
        rw [b4Cap_eq]
        have hc : cbrtCeil n ≤ n := cbrtCeil_le_self n
        have hs : n.size ≤ n := nat_size_le_self n
        have h1 : cbrtCeil n * n.size ≤ (n + 2) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have h2 : 2 * (technicalConst q * cbrtCeil n * n.size) ≤
            (2 * technicalConst q) * (n + 2) ^ 2 := by
          rw [show 2 * (technicalConst q * cbrtCeil n * n.size) =
            (2 * technicalConst q) * (cbrtCeil n * n.size) by ring]
          exact Nat.mul_le_mul_left _ h1
        have hexp : (2 * technicalConst q + 2) * (n + 2) ^ 2 =
            2 * technicalConst q * (n + 2) ^ 2 + 2 * (n + 2) ^ 2 := by ring
        omega
      have hprod_sz : (q * n + 2).size * (2 * b4Cap q n + 1) ≤
          (q + 2) * (2 * technicalConst q + 2) * (n + 2) ^ 3 := by
        calc (q * n + 2).size * (2 * b4Cap q n + 1)
            ≤ ((q + 2) * (n + 2)) * ((2 * technicalConst q + 2) * (n + 2) ^ 2) :=
              Nat.mul_le_mul hB_sz2 hk_le
          _ = (q + 2) * (2 * technicalConst q + 2) * (n + 2) ^ 3 := by ring
      have hq2_sz : (q * q + 2).size ≤ q * q + 2 := nat_size_le_self _
      set E := (q + 2) * (2 * technicalConst q + 2) * (n + 2) ^ 3 + (q * q + 2) + 4
      have hmax : a.2 < 2 ^ E := by
        have h1 : q * q + 2 < 2 ^ E :=
          (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2 : (q * n + 2) ^ (2 * b4Cap q n + 1) < 2 ^ E := by
          have hp : (q * n + 2) ^ (2 * b4Cap q n + 1) ≤
              2 ^ ((q * n + 2).size * (2 * b4Cap q n + 1)) := by
            rw [pow_mul]; exact Nat.pow_le_pow_left hB_lt.le _
          exact lt_of_le_of_lt hp (Nat.pow_lt_pow_right (by norm_num) (by omega))
        have := hfr.2
        omega
      exact Nat.size_le.mpr hmax
    have hq2_le : q * q + 2 ≤ (q + 2) * (q + 2) * (n + 2) ^ 3 := by
      have h1 : q * q + 2 ≤ (q + 2) * (q + 2) := by
        have : (q + 2) * (q + 2) = q * q + 4 * q + 4 := by ring
        omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hge1_3)
    have hCenv_ge : 2 * (6 * q + 16) + (q + 2) * (2 * technicalConst q + 2) +
        (q + 2) * (q + 2) + 10 ≤ Cenv := by
      dsimp only [Cenv]
      set P := (q + 2) * (technicalConst q + q + 2)
      have hassoc : 24 * (q + 2) * (technicalConst q + q + 2) = 24 * P := Nat.mul_assoc _ _ _
      have h1 : (q + 2) * (q + 2) ≤ P := Nat.mul_le_mul_left _ (by omega)
      have h2 : (q + 2) * (2 * technicalConst q + 2) ≤ 2 * P := by
        have : 2 * P = (q + 2) * (2 * technicalConst q + 2 * q + 4) := by dsimp [P]; ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      have h3 : q + 2 ≤ P := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hpXA := length_encPair (enc₁ := encRaw) (enc₂ := encA) (x, a)
    have hpA := length_encPair (enc₁ := encBool) (enc₂ := encNat) a
    have hb : (encBool a.1).length = 1 := by simp [encBool_apply]
    rw [hpXA, hpA, hb]
    dsimp only [Fbound]
    change 2 * (encRaw x).length + 1 + (2 * 1 + 1 + (encNat a.2).length) ≤ Cenv * (n + 2) ^ 3
    have hnx3 : 2 * (encRaw x).length ≤ 2 * (6 * q + 16) * (n + 2) ^ 3 := by
      calc 2 * (encRaw x).length ≤ 2 * ((6 * q + 16) * (n + 2) ^ 2) := Nat.mul_le_mul_left 2 hn_x
        _ = 2 * (6 * q + 16) * (n + 2) ^ 2 := by ring
        _ ≤ 2 * (6 * q + 16) * (n + 2) ^ 3 := Nat.mul_le_mul_left _ hsq_le3
    have hsum_c : (2 * (6 * q + 16) + (q + 2) * (2 * technicalConst q + 2) +
        (q + 2) * (q + 2) + 10) * (n + 2) ^ 3 ≤ Cenv * (n + 2) ^ 3 :=
      Nat.mul_le_mul_right _ hCenv_ge
    have hexp_c : (2 * (6 * q + 16) + (q + 2) * (2 * technicalConst q + 2) +
        (q + 2) * (q + 2) + 10) * (n + 2) ^ 3 =
        2 * (6 * q + 16) * (n + 2) ^ 3 +
          (q + 2) * (2 * technicalConst q + 2) * (n + 2) ^ 3 +
          (q + 2) * (q + 2) * (n + 2) ^ 3 + 10 * (n + 2) ^ 3 := by ring
    omega
  -- Combine all polynomial terms into `Mpoly * (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1)`.
  let Epoly : ℕ := max (3 * eF) (max (3 * eR) (max (3 * eD) (max (3 * eL) (4 * K + 6))))
  have hbound_nat : ∃ Mpoly : ℕ, 1 ≤ Mpoly ∧ ∀ I : FinListGraph q,
      cfinal.time I.toRaw ≤ Mpoly * (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1) := by
    have hlen_I : ∀ I : FinListGraph q,
        (encRaw I.toRaw).length ≤ (6 * q + 16) * (I.n + 2) ^ 2 := fun I => by
      have h : (encRaw I.toRaw).length ≤ 6 * (I.n * I.n) + 6 * (q * I.n) + 10 := by
        simpa only [toRaw_fst, Nat.mul_assoc] using length_encRaw_le I.toRaw (rawValid_toRaw I)
      have h1 : I.n * I.n ≤ (I.n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : I.n ≤ (I.n + 2) ^ 2 :=
        (by omega : I.n ≤ I.n + 2).trans (by rw [sq]; exact Nat.le_mul_self (I.n + 2))
      have h2 : q * I.n ≤ q * (I.n + 2) ^ 2 := Nat.mul_le_mul_left q hlin
      have h3 : 1 ≤ (I.n + 2) ^ 2 := Nat.pow_pos (by omega)
      have hexp : (6 * q + 16) * (I.n + 2) ^ 2 = 6 * (q * (I.n + 2) ^ 2) + 16 * (I.n + 2) ^ 2 := by
        ring
      omega
    have hfuel_len : ∀ I : FinListGraph q,
        (encNat (fuelFn I.toRaw)).length ≤ (8 * diam2C q + 4) * (I.n + 2) ^ 3 := by
      intro I
      rw [encNat_apply, Nat.size_eq_bits_len]
      have hge1_3 : 1 ≤ (I.n + 2) ^ 3 := Nat.pow_pos (by omega)
      by_cases hchk : diamChk I.toRaw = true
      · simp only [fuelFn, hchk, ite_true, toRaw_fst]
        have hsz : (2 ^ diam2FuelExp q I.n).size ≤ diam2FuelExp q I.n + 1 :=
          Nat.size_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
        refine hsz.trans ?_
        rw [diam2FuelExp_eq]
        have hc : cbrtCeil I.n ≤ I.n + 2 := (cbrtCeil_le_self I.n).trans (by omega)
        have hL_le : (if 2 ≤ (I.n + 4).size then (I.n + 4).size else 2) ≤ 2 * (I.n + 2) := by
          have hs : (I.n + 4).size ≤ I.n + 4 := nat_size_le_self _
          split_ifs <;> omega
        have hprod : cbrtCeil I.n *
            ((if 2 ≤ (I.n + 4).size then (I.n + 4).size else 2) *
              (if 2 ≤ (I.n + 4).size then (I.n + 4).size else 2)) ≤ 4 * (I.n + 2) ^ 3 := by
          calc _ ≤ (I.n + 2) * ((2 * (I.n + 2)) * (2 * (I.n + 2))) :=
                Nat.mul_le_mul hc (Nat.mul_le_mul hL_le hL_le)
            _ = 4 * (I.n + 2) ^ 3 := by ring
        have h1 : diam2C q * cbrtCeil I.n *
            ((if 2 ≤ (I.n + 4).size then (I.n + 4).size else 2) *
              (if 2 ≤ (I.n + 4).size then (I.n + 4).size else 2)) ≤
            4 * diam2C q * (I.n + 2) ^ 3 := by
          rw [Nat.mul_assoc (diam2C q)]
          calc _ ≤ diam2C q * (4 * (I.n + 2) ^ 3) := Nat.mul_le_mul_left _ hprod
            _ = 4 * diam2C q * (I.n + 2) ^ 3 := by ring
        have hexp : (8 * diam2C q + 4) * (I.n + 2) ^ 3 =
            8 * diam2C q * (I.n + 2) ^ 3 + 4 * (I.n + 2) ^ 3 := by ring
        have : 4 * diam2C q * (I.n + 2) ^ 3 ≤ 8 * diam2C q * (I.n + 2) ^ 3 :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · dsimp only [fuelFn]
        rw [ite_eq_right_iff.mpr fun h => absurd h hchk]
        have : (1 : ℕ).size = 1 := by decide
        have : 1 ≤ 8 * diam2C q + 4 := by omega
        have := Nat.mul_le_mul this hge1_3
        omega
    let A := 6 * q + 16
    let B := Cenv + 1
    let D0 := 8 * diam2C q + 5
    let Mpoly :=
      cP * 11 ^ eP + 1 +
      cD * (A + 1) ^ eD + cF * (A + 1) ^ eF + cR * (A + 1) ^ eR + 2 * A +
      K * (B + 1) ^ K + cL * (B + 1) ^ eL + D0 ^ 2 + 10
    refine ⟨Mpoly, by dsimp [Mpoly]; omega, fun I => ?_⟩
    have hge1_2 : 1 ≤ (I.n + 2) ^ 2 := Nat.pow_pos (by omega)
    have hge1_3 : 1 ≤ (I.n + 2) ^ 3 := Nat.pow_pos (by omega)
    have hpow_le : ∀ e ≤ Epoly, (I.n + 2) ^ e ≤ (I.n + 2) ^ Epoly := fun e he =>
      Nat.pow_le_pow_right (by omega) he
    have hlen_le : (encRaw I.toRaw).length + 1 ≤ (A + 1) * (I.n + 2) ^ 3 := by
      have h := hlen_I I
      have hsq : (I.n + 2) ^ 2 ≤ (I.n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : (encRaw I.toRaw).length ≤ A * (I.n + 2) ^ 3 :=
        h.trans (Nat.mul_le_mul_left A hsq)
      rw [Nat.add_mul, one_mul]; omega
    have hF_le : Fbound I.n + 1 ≤ B * (I.n + 2) ^ 3 := by
      calc Fbound I.n + 1 = Cenv * (I.n + 2) ^ 3 + 1 := rfl
        _ ≤ Cenv * (I.n + 2) ^ 3 + (I.n + 2) ^ 3 := Nat.add_le_add_left hge1_3 _
        _ = B * (I.n + 2) ^ 3 := by dsimp only [B]; ring
    have hpoly_enc : ∀ (c e : ℕ), 3 * e ≤ Epoly →
        c * ((encRaw I.toRaw).length + 1) ^ e ≤ c * (A + 1) ^ e * (I.n + 2) ^ Epoly := by
      intro c e he
      calc c * ((encRaw I.toRaw).length + 1) ^ e
          ≤ c * ((A + 1) * (I.n + 2) ^ 3) ^ e :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen_le e)
        _ = c * (A + 1) ^ e * (I.n + 2) ^ (3 * e) := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
        _ ≤ c * (A + 1) ^ e * (I.n + 2) ^ Epoly := Nat.mul_le_mul_left _ (hpow_le (3 * e) he)
    have hD_t : cdiam.time I.toRaw ≤ cD * (A + 1) ^ eD * (I.n + 2) ^ Epoly :=
      (hPD I.toRaw).trans (hpoly_enc cD eD (by omega))
    have hF_t : cfuel.time I.toRaw ≤ cF * (A + 1) ^ eF * (I.n + 2) ^ Epoly :=
      (hPF I.toRaw).trans (hpoly_enc cF eF (by omega))
    have hR_t : croot.time I.toRaw ≤ cR * (A + 1) ^ eR * (I.n + 2) ^ Epoly :=
      (hPR I.toRaw).trans (hpoly_enc cR eR (by omega))
    have hL_t : cL * (Fbound I.n + 1) ^ eL ≤ cL * (B + 1) ^ eL * (I.n + 2) ^ Epoly := by
      have hB1 : B ≤ B + 1 := Nat.le_succ B
      calc cL * (Fbound I.n + 1) ^ eL
          ≤ cL * ((B + 1) * (I.n + 2) ^ 3) ^ eL :=
            Nat.mul_le_mul_left cL (Nat.pow_le_pow_left
              (hF_le.trans (Nat.mul_le_mul_right _ hB1)) eL)
        _ = cL * (B + 1) ^ eL * (I.n + 2) ^ (3 * eL) := by
            rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
        _ ≤ cL * (B + 1) ^ eL * (I.n + 2) ^ Epoly :=
            Nat.mul_le_mul_left _ (hpow_le (3 * eL) (by omega))
    have hpost_len : ∀ p : Bool × Option Bool,
        (encPair encBool (encOption encBool) p).length ≤ 10 := by
      rintro ⟨b, _ | y⟩ <;> simp [encBool_apply, encOption_none, encOption_some]
    have hP_t : cpost.time (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw) ≤ cP * 11 ^ eP := by
      refine (hPP _).trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left ?_ eP))
      have := hpost_len (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw); omega
    have hfl_sq : ((encNat (fuelFn I.toRaw)).length + 1) ^ 2 ≤ D0 ^ 2 * (I.n + 2) ^ Epoly := by
      have h1 : (encNat (fuelFn I.toRaw)).length + 1 ≤ D0 * (I.n + 2) ^ 3 := by
        have h := hfuel_len I
        have hD0 : D0 = (8 * diam2C q + 4) + 1 := rfl
        rw [hD0, Nat.add_mul, one_mul]; omega
      calc ((encNat (fuelFn I.toRaw)).length + 1) ^ 2
          ≤ (D0 * (I.n + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = D0 ^ 2 * (I.n + 2) ^ 6 := by ring
        _ ≤ D0 ^ 2 * (I.n + 2) ^ Epoly := Nat.mul_le_mul_left _ (hpow_le 6 (by omega))
    obtain ⟨_, y, N, h, hT, hF_br⟩ := hrun_spec I
    have hK_step : ∀ (n' : ℕ), n' ≤ I.n → h ≤ I.n + 1 →
        R.Eval (diam2Inv q n') (rootFn I.toRaw) y N h →
        crun.time I.toRaw ≤
          cfuel.time I.toRaw + croot.time I.toRaw + 2 * (encRaw I.toRaw).length +
            (fuelFn I.toRaw + 1) *
              (K * ((I.n + 2) * (Fbound I.n + 1)) ^ K +
                cL * (Fbound I.n + 1) ^ eL + ((encNat (fuelFn I.toRaw)).length + 1) ^ 2) := by
      intro n' hn' hh_le heval
      have hF_mono : Fbound n' ≤ Fbound I.n :=
        Nat.mul_le_mul_left Cenv (Nat.pow_le_pow_left (by omega) 3)
      obtain ⟨hnF, hfF, hvF⟩ := hinv_F n'
      have hK_app := (hK cfuel croot (diam2Inv q n')
        (Fbound I.n) (cL * (Fbound I.n + 1) ^ eL) (cLs * (Fbound I.n + 1) ^ eLs)
        (fun x hx => ⟨(hnF x hx).trans hF_mono, fun _ =>
          ⟨(hPL x).trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left (by have := (hnF x hx).trans hF_mono; omega) _)),
           (hPLs x).trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left (by have := (hnF x hx).trans hF_mono; omega) _))⟩⟩)
        (fun x a hfr => (hfF x a hfr).trans hF_mono)
        (fun y hy => (hvF y hy).trans hF_mono)
        I.toRaw y N h heval).1
      have hh_pow : ((h + 1) * (Fbound I.n + 1)) ^ K ≤ ((I.n + 2) * (Fbound I.n + 1)) ^ K :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) K
      have hmul := Nat.mul_le_mul_left (fuelFn I.toRaw + 1)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left K hh_pow)
          (cL * (Fbound I.n + 1) ^ eL)) (((encNat (fuelFn I.toRaw)).length + 1) ^ 2))
      exact hK_app.trans (Nat.add_le_add_left hmul _)
    have hcrun_le : crun.time I.toRaw ≤
        cfuel.time I.toRaw + croot.time I.toRaw + 2 * (encRaw I.toRaw).length +
          (fuelFn I.toRaw + 1) *
            (K * ((I.n + 2) * (Fbound I.n + 1)) ^ K +
              cL * (Fbound I.n + 1) ^ eL + ((encNat (fuelFn I.toRaw)).length + 1) ^ 2) := by
      by_cases hchk : diamChk I.toRaw = true
      · obtain ⟨heval, _, hh_le⟩ := hT hchk
        exact hK_step I.n le_rfl hh_le heval
      · have hchk_f := Bool.eq_false_iff.mpr hchk
        obtain ⟨heval, _, hh0⟩ := hF_br hchk_f
        exact hK_step 0 (Nat.zero_le _) (by omega) heval
    have hK_term : K * ((I.n + 2) * (Fbound I.n + 1)) ^ K ≤
        K * (B + 1) ^ K * (I.n + 2) ^ Epoly := by
      have h1 : (I.n + 2) * (Fbound I.n + 1) ≤ (B + 1) * (I.n + 2) ^ 4 := by
        calc (I.n + 2) * (Fbound I.n + 1)
            ≤ (I.n + 2) * ((B + 1) * (I.n + 2) ^ 3) :=
              Nat.mul_le_mul_left _ (hF_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ B)))
          _ = (B + 1) * (I.n + 2) ^ 4 := by ring
      calc K * ((I.n + 2) * (Fbound I.n + 1)) ^ K
          ≤ K * ((B + 1) * (I.n + 2) ^ 4) ^ K :=
            Nat.mul_le_mul_left K (Nat.pow_le_pow_left h1 K)
        _ = K * (B + 1) ^ K * (I.n + 2) ^ (4 * K) := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
        _ ≤ K * (B + 1) ^ K * (I.n + 2) ^ Epoly :=
            Nat.mul_le_mul_left _ (hpow_le (4 * K) (by omega))
    have h2len : 2 * (encRaw I.toRaw).length ≤ 2 * A * (I.n + 2) ^ Epoly :=
      (Nat.mul_le_mul_left 2 (hlen_I I)).trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hpow_le 2 (by omega)))
    have hP_t' : cP * 11 ^ eP ≤ cP * 11 ^ eP * (I.n + 2) ^ Epoly :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have hcfinal_eq : cfinal.time I.toRaw =
        cdiam.time I.toRaw + crun.time I.toRaw +
          cpost.time (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw) := by
      simp [cfinal, NativeCertificate.comp_time, NativeCertificate.prod_time]
    rw [hcfinal_eq]
    have hsum1 : cdiam.time I.toRaw + cfuel.time I.toRaw + croot.time I.toRaw +
        2 * (encRaw I.toRaw).length + cpost.time (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw) ≤
        (cP * 11 ^ eP + cD * (A + 1) ^ eD + cF * (A + 1) ^ eF + cR * (A + 1) ^ eR + 2 * A) *
          (I.n + 2) ^ Epoly := by
      have := hP_t.trans hP_t'
      calc _ ≤ cD * (A + 1) ^ eD * (I.n + 2) ^ Epoly + cF * (A + 1) ^ eF * (I.n + 2) ^ Epoly +
              cR * (A + 1) ^ eR * (I.n + 2) ^ Epoly + 2 * A * (I.n + 2) ^ Epoly +
              cP * 11 ^ eP * (I.n + 2) ^ Epoly := by omega
        _ = _ := by ring
    have hsum2 : K * ((I.n + 2) * (Fbound I.n + 1)) ^ K +
        cL * (Fbound I.n + 1) ^ eL + ((encNat (fuelFn I.toRaw)).length + 1) ^ 2 ≤
        (K * (B + 1) ^ K + cL * (B + 1) ^ eL + D0 ^ 2) * (I.n + 2) ^ Epoly := by
      calc _ ≤ K * (B + 1) ^ K * (I.n + 2) ^ Epoly +
              cL * (B + 1) ^ eL * (I.n + 2) ^ Epoly + D0 ^ 2 * (I.n + 2) ^ Epoly := by omega
        _ = _ := by ring
    have hm1 := hsum1.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < fuelFn I.toRaw + 1))
    have hm2 : (fuelFn I.toRaw + 1) *
        (K * ((I.n + 2) * (Fbound I.n + 1)) ^ K +
          cL * (Fbound I.n + 1) ^ eL + ((encNat (fuelFn I.toRaw)).length + 1) ^ 2) ≤
        (K * (B + 1) ^ K + cL * (B + 1) ^ eL + D0 ^ 2) *
          (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1) := by
      rw [Nat.mul_comm (fuelFn I.toRaw + 1)]
      exact Nat.mul_le_mul_right _ hsum2
    calc cdiam.time I.toRaw + crun.time I.toRaw +
          cpost.time (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw)
        ≤ (cP * 11 ^ eP + cD * (A + 1) ^ eD + cF * (A + 1) ^ eF + cR * (A + 1) ^ eR + 2 * A) *
            (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1) +
          (K * (B + 1) ^ K + cL * (B + 1) ^ eL + D0 ^ 2) * (I.n + 2) ^ Epoly *
            (fuelFn I.toRaw + 1) := by omega
      _ ≤ Mpoly * (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [Mpoly]; omega))
  -- Absorb `Mpoly * (I.n + 2) ^ Epoly * (fuelFn + 1)` into `cSmall * 2 ^ (C * X) + cSmall`.
  obtain ⟨Mpoly, _, hMpoly⟩ := hbound_nat
  let C : ℝ := C0 + 16 * (Epoly : ℝ)
  have hC_pos : 0 < C := by positivity
  let cSmall : ℕ := Mpoly * 3 ^ Epoly * (2 ^ diam2FuelExp q 1 + 2 ^ diam2FuelExp q 0 + 2) +
    2 * Mpoly + 1
  refine ⟨C, hC_pos, ?_⟩
  have hdec0 : DecidableInTimeO
      (if exactDiam then ListHColoringDiamEq H 2 else ListHColoringDiamLe H 2)
      (FinListGraph.enc q) (fun I => (cfinal.time I.toRaw : ℝ)) :=
    decidableInTimeO_of_raw
      (f := fun r => diamChk r && (R.run fuelFn rootFn r).getD false)
      (t := cfinal.time) (s := cfinal.space)
      cfinal.computes (fun I => (hrun_spec I).1.symm) (fun _ => le_rfl)
  refine hdec0.mono cSmall (fun I => ?_) (fun _ => by positivity)
  set X : ℝ := (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2
  have hbase : (cfinal.time I.toRaw : ℝ) ≤
      (Mpoly : ℝ) * ((I.n + 2 : ℕ) : ℝ) ^ Epoly * ((fuelFn I.toRaw + 1 : ℕ) : ℝ) := by
    exact_mod_cast hMpoly I
  by_cases hn2 : 2 ≤ I.n
  · have hE_le := hC0 I.n hn2
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (I.n : ℝ) := by
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact h2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hcbrt_ge1 : (1 : ℝ) ≤ (I.n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ I.n)) (by norm_num)
    have hlog_le_2X : Real.log (I.n : ℝ) ≤ 2 * X := by
      have hsq : Real.log (I.n : ℝ) ≤ 2 * (Real.log (I.n : ℝ)) ^ 2 := by nlinarith only [hlog_ge]
      have hmul : 2 * (Real.log (I.n : ℝ)) ^ 2 ≤ 2 * X := by
        dsimp [X]
        have : (0 : ℝ) ≤ (Real.log (I.n : ℝ)) ^ 2 := sq_nonneg _
        nlinarith only [hcbrt_ge1, this]
      linarith
    have hX_nn : (0 : ℝ) ≤ X := by positivity
    have hfuel_r : ((fuelFn I.toRaw + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (C0 * X) := by
      have h1 : fuelFn I.toRaw ≤ 2 ^ diam2FuelExp q I.n := by
        simp only [fuelFn, toRaw_fst]
        split_ifs
        · exact le_rfl
        · exact Nat.one_le_two_pow
      have h1r : (fuelFn I.toRaw : ℝ) ≤ (2 : ℝ) ^ (diam2FuelExp q I.n : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast h1
      have h2r : (2 : ℝ) ^ (diam2FuelExp q I.n : ℝ) ≤ (2 : ℝ) ^ (C0 * X) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_le
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C0 * X) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      push_cast; linarith
    have hpow_r : ((I.n + 2 : ℕ) : ℝ) ^ Epoly ≤ (2 : ℝ) ^ (16 * (Epoly : ℝ) * X) := by
      have hsz : ((I.n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((I.n + 4).size : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast (by have := Nat.lt_size_self (I.n + 4); omega : I.n + 2 ≤ 2 ^ (I.n + 4).size)
      have hsz_le : (((I.n + 4).size : ℕ) : ℝ) ≤ 16 * X := by
        have h8 := size_add_four_le_eight_log hn2
        linarith
      calc ((I.n + 2 : ℕ) : ℝ) ^ Epoly
          ≤ ((2 : ℝ) ^ ((I.n + 4).size : ℝ)) ^ Epoly :=
            pow_le_pow_left₀ (by positivity) hsz Epoly
        _ = (2 : ℝ) ^ (((I.n + 4).size : ℝ) * (Epoly : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ (16 * (Epoly : ℝ) * X) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hEp : (0 : ℝ) ≤ (Epoly : ℝ) := Nat.cast_nonneg Epoly
            nlinarith only [hsz_le, hEp]
    have hprod : (cfinal.time I.toRaw : ℝ) ≤ (2 * (Mpoly : ℝ)) * (2 : ℝ) ^ (C * X) := by
      have hadd :
          (2 : ℝ) ^ (16 * (Epoly : ℝ) * X) * (2 : ℝ) ^ (C0 * X) = (2 : ℝ) ^ (C * X) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [C]; ring
      calc (cfinal.time I.toRaw : ℝ)
          ≤ (Mpoly : ℝ) * ((I.n + 2 : ℕ) : ℝ) ^ Epoly * ((fuelFn I.toRaw + 1 : ℕ) : ℝ) := hbase
        _ ≤ (Mpoly : ℝ) * (2 : ℝ) ^ (16 * (Epoly : ℝ) * X) * (2 * (2 : ℝ) ^ (C0 * X)) := by gcongr
        _ = (2 * (Mpoly : ℝ)) * ((2 : ℝ) ^ (16 * (Epoly : ℝ) * X) * (2 : ℝ) ^ (C0 * X)) := by ring
        _ = (2 * (Mpoly : ℝ)) * (2 : ℝ) ^ (C * X) := by rw [hadd]
    have hmul_c : (2 * (Mpoly : ℝ)) * (2 : ℝ) ^ (C * X) ≤ (cSmall : ℝ) * (2 : ℝ) ^ (C * X) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by dsimp [cSmall]; omega : 2 * Mpoly ≤ cSmall))
        (by positivity)
    have hmul_eq : C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2 = C * X := by
      dsimp [X]; ring
    rw [hmul_eq]
    linarith [hprod, hmul_c, show (0 : ℝ) ≤ (cSmall : ℝ) by positivity]
  · have hn_small : I.n = 0 ∨ I.n = 1 := by omega
    have hle_cSmall : cfinal.time I.toRaw ≤ cSmall := by
      refine (hMpoly I).trans ?_
      have h1 : (I.n + 2) ^ Epoly ≤ 3 ^ Epoly := Nat.pow_le_pow_left (by omega) Epoly
      have h2 : fuelFn I.toRaw + 1 ≤ 2 ^ diam2FuelExp q 1 + 2 ^ diam2FuelExp q 0 + 2 := by
        have hpos1 : 1 ≤ 2 ^ diam2FuelExp q 1 := Nat.one_le_two_pow
        have hpos0 : 1 ≤ 2 ^ diam2FuelExp q 0 := Nat.one_le_two_pow
        simp only [fuelFn, toRaw_fst]
        rcases hn_small with h0 | h0 <;> rw [h0] <;> split_ifs <;> omega
      calc Mpoly * (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1)
          ≤ Mpoly * 3 ^ Epoly * (2 ^ diam2FuelExp q 1 + 2 ^ diam2FuelExp q 0 + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left Mpoly h1) h2
        _ ≤ cSmall := by dsimp [cSmall]; omega
    have hcast : (cfinal.time I.toRaw : ℝ) ≤ (cSmall : ℝ) := by exact_mod_cast hle_cSmall
    have hnn : (0 : ℝ) ≤ (cSmall : ℝ) *
        (2 : ℝ) ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2) := by positivity
    linarith

/-- General Section 4 subexponential algorithm for `List H-Coloring` on graphs of diameter at
most `2`, for any fixed `H : LoopGraph (Fin q)` (`q ≥ 3`) satisfying `(P1)`, `(P2)`, `(P3)`. -/
theorem thm_diam2_p123_le {q : ℕ} (hq : 3 ≤ q) (H : LoopGraph (Fin q))
    (hP1 : H.HasPropertyP1) (hP2 : H.HasPropertyP2) (hP3 : H.HasPropertyP3) :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListHColoringDiamLe H 2) (FinListGraph.enc q)
        (fun I => 2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2)) := by
  classical
  simpa using diam2_decidableInTimeO hq H hP1 hP2 hP3 false

/-- General Section 4 subexponential algorithm for `List H-Coloring` on graphs of exact diameter
`2`, for any fixed `H : LoopGraph (Fin q)` (`q ≥ 3`) satisfying `(P1)`, `(P2)`, `(P3)`. -/
theorem thm_diam2_p123_eq {q : ℕ} (hq : 3 ≤ q) (H : LoopGraph (Fin q))
    (hP1 : H.HasPropertyP1) (hP2 : H.HasPropertyP2) (hP3 : H.HasPropertyP3) :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListHColoringDiamEq H 2) (FinListGraph.enc q)
        (fun I => 2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2)) := by
  classical
  simpa using diam2_decidableInTimeO hq H hP1 hP2 hP3 true

/-- Main theorem (`thm:main`, `main.tex:370-373, 675`): `List 3-Coloring` on `n`-vertex graphs of
diameter `2` can be solved in time `2 ^ O(n ^ (1/3) * (log n)^2)`. -/
theorem thm_main :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListThreeColoringDiamEq 2) (FinListGraph.enc 3)
        (fun I => 2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2)) := by
  rw [listThreeColoringDiamEq_eq]
  exact thm_diam2_p123_eq le_rfl LoopGraph.K3 LoopGraph.K3_hasPropertyP1
    LoopGraph.K3_hasPropertyP2 LoopGraph.K3_hasPropertyP3

/-- Variant of `thm_main` for graphs of diameter at most `2`. -/
theorem thm_main_le :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListThreeColoringDiamLe 2) (FinListGraph.enc 3)
        (fun I => 2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2)) := by
  rw [listThreeColoringDiamLe_eq]
  exact thm_diam2_p123_le le_rfl LoopGraph.K3 LoopGraph.K3_hasPropertyP1
    LoopGraph.K3_hasPropertyP2 LoopGraph.K3_hasPropertyP3

end Diam2Alg

end Papers.arxiv_2104_13860
