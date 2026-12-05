module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import Papers.arxiv_2102_08476.Sketches
public import Papers.arxiv_2102_08476.ExactAlgorithm
public import Papers.arxiv_2102_08476.TopKKernels
public import Papers.arxiv_2102_08476.MatchingApprox
public import Papers.arxiv_2102_08476.SieveApprox
public import Papers.arxiv_2102_08476.MaxCoverageApprox
public import Papers.arxiv_2102_08476.L0Sampler
public import Papers.arxiv_2102_08476.TurnstileBuckets
public import Papers.arxiv_2102_08476.InsertDeleteExact
public import Papers.arxiv_2102_08476.InsertDeleteApprox
public import Papers.arxiv_2102_08476.LowerBoundExact51
public import Papers.arxiv_2102_08476.ProductHellinger
public import Papers.arxiv_2102_08476.BlackboardDisj
public import Papers.arxiv_2102_08476.LowerBoundDisj52
public import Papers.arxiv_2102_08476.TalagrandCube
public import Papers.arxiv_2102_08476.GramSubspace
public import Papers.arxiv_2102_08476.AntiConcentration53
public import Papers.arxiv_2102_08476.GapHammingInfo53
public import Papers.arxiv_2102_08476.GapHamming53
public import Papers.arxiv_2102_08476.LowerBoundApprox53
import Mathlib.Tactic.NormNum

/-!
# Maximum Coverage in the Data Stream Model: Parameterized and Generalized

Formalization in Lean 4 of Andrew McGregor, David Tench, and Hoa T. Vu,
*"Maximum Coverage in the Data Stream Model: Parameterized and Generalized"*
(`arXiv:2102.08476`, ICDT 2021).

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Module overview

* `Papers.arxiv_2102_08476.Defs`: `Max Coverage` (`MC`), `Max Unique Coverage` (`UC`),
  `Parameterized Set Cover`, streaming relations, and insert-delete (turnstile) streams.
* `Papers.arxiv_2102_08476.Sketches`: `F_0`-sketch approximation (`thm:F0-approximation`),
  `2ℓ`-wise independent universe subsampling (`lem:sampling`), and Section 2.2 trivial subsampling.
* `Papers.arxiv_2102_08476.ExactAlgorithm`: Section 3 deterministic exact streaming algorithm
  (`lem:supsub`, `thm:exact`, `claim:exact`, space lemma, `theorem:exact`) plus compiling
  counterexample `literalExactKernel_counterexample` for the literal `d - |T|` exponent.
* `Papers.arxiv_2102_08476.TopKKernels`: Section 4.2 top-`t` element-wise kernels for `MC` and
  `UC`.
* `Papers.arxiv_2102_08476.MatchingApprox`: Section 4.1 matching-kernel lemmas (`lem:matching`,
  `lem:matching2`) and `(1 + ε)`-approximation algorithms, plus compiling counterexample
  `matchingKernel_space_counterexample`.
* `Papers.arxiv_2102_08476.SieveApprox`: Section 4.3 `SieveStreaming`, Demaine et al. `MC → UC`
  reduction, and `O(log k)`-approximate `UC` (`thm:alg4`).
* `Papers.arxiv_2102_08476.MaxCoverageApprox`: Section 4.2 `(1 + ε)`-approximate `MC` and
  `(2 + ε)`-approximate `UC` (`thm:alg6`), and Section 4.4 `Parameterized Set Cover`.
* `Papers.arxiv_2102_08476.L0Sampler`, `TurnstileBuckets`, `InsertDeleteExact`,
  `InsertDeleteApprox`: Section 6 dynamic insert-delete (turnstile) coloring (`lem:rep`,
  `lem:prob`, `theorem_deletion_coloring`), exact `MC`/`UC` (`theorem:deletion-exact`), and
  approximate `MC` (`thm:alg6` turnstile extension).
* `Papers.arxiv_2102_08476.LowerBoundExact51`: Section 5.1 `Ω(d^k)` / `Ω(r^k)` exact lower bounds.
* `Papers.arxiv_2102_08476.ProductHellinger`, `BlackboardDisj`, `LowerBoundDisj52`: Section 5.2
  multi-party `DISJ` Hellinger/information lower bound, calculus lemma, `thm:lower-bound-1`, plus
  compiling counterexample `hoeffding_exponent_counterexample`.
* `Papers.arxiv_2102_08476.TalagrandCube`, `GramSubspace`, `AntiConcentration53`,
  `GapHammingInfo53`, `GapHamming53`, `LowerBoundApprox53`: Section 5.3 Talagrand cube
  concentration, Sherstov rectangle anti-concentration, `OR_m(GHD_d)` internal-IC direct sum, and
  `Ω(m / (p * ε^2))` lower bounds for `(1 + ε)`-approximate `UC` and `MC`.

## Non-vacuity witnesses

This root module also provides unconditional, non-degenerate joint-hypothesis witnesses inhabiting
the paper's local predicates and structures on non-trivial intended-domain instances.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset

/-- Unconditional non-degenerate witness inhabiting `MultiGuessParams 4` (`n = 4`, `ell = 2`,
`eps = 1 / 2`, prime modulus `q = 5`). -/
theorem witness_multiGuessParams_nonvacuous : Nonempty (MultiGuessParams 4) :=
  ⟨{ ell := 2
     hell := by decide
     eps := 1 / 2
     heps := by norm_num
     heps1 := by norm_num
     q := 5
     hq_prime := by decide
     hq_gt := by decide }⟩

/-- Unconditional non-degenerate witness on a 4-element universe with three distinct size-2 sets
jointly satisfying `StreamSizeLE 2`, `StreamMultLE 2`, and achieving `maxCoverage 2 = 4` and
`maxUniqueCoverage 2 = 4`. -/
theorem witness_insertionStream_nonvacuous :
    ∃ s : List (Finset (Fin 4)),
      s.length = 3 ∧
      StreamSizeLE 2 s ∧
      StreamMultLE 2 s ∧
      maxCoverage 2 s.toFinset = 4 ∧
      maxUniqueCoverage 2 s.toFinset = 4 := by
  let S₁ : Finset (Fin 4) := {0, 1}
  let S₂ : Finset (Fin 4) := {2, 3}
  let S₃ : Finset (Fin 4) := {1, 2}
  refine ⟨[S₁, S₂, S₃], rfl, ?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl <;> decide
  · intro x
    fin_cases x <;> decide
  · apply le_antisymm
    · obtain ⟨C, _, _, hC⟩ := exists_opt_maxCoverage 2 ([S₁, S₂, S₃] : List _).toFinset
      rw [← hC]
      exact (Finset.card_le_univ _).trans (by decide)
    · have hsub : ({S₁, S₂} : Finset (Finset (Fin 4))) ⊆ ([S₁, S₂, S₃] : List _).toFinset := by
        decide
      have hcard : ({S₁, S₂} : Finset (Finset (Fin 4))).card ≤ 2 := by decide
      have hcov : (covered ({S₁, S₂} : Finset (Finset (Fin 4)))).card = 4 := by
        rw [covered_insert, covered_singleton]; decide
      exact hcov.symm.le.trans (card_covered_le_maxCoverage hsub hcard)
  · apply le_antisymm
    · obtain ⟨C, _, _, hC⟩ := exists_opt_maxUniqueCoverage 2 ([S₁, S₂, S₃] : List _).toFinset
      rw [← hC]
      exact (Finset.card_le_univ _).trans (by decide)
    · have hsub : ({S₁, S₂} : Finset (Finset (Fin 4))) ⊆ ([S₁, S₂, S₃] : List _).toFinset := by
        decide
      have hcard : ({S₁, S₂} : Finset (Finset (Fin 4))).card ≤ 2 := by decide
      have hdisj : Disjoint S₁ (covered ({S₂} : Finset (Finset (Fin 4)))) := by
        rw [covered_singleton]; decide
      have huc : (uniquelyCovered ({S₁, S₂} : Finset (Finset (Fin 4)))).card = 4 := by
        rw [card_uniquelyCovered_insert_of_disjoint hdisj, uniquelyCovered_singleton]; decide
      exact huc.symm.le.trans (card_uniquelyCovered_le_maxUniqueCoverage hsub hcard)

/-- Unconditional non-degenerate witness for a dynamic insert-delete (turnstile) stream containing
both insertions and a deletion, jointly satisfying `ValidTurnstileStream`, `TurnstileSizeLE 2`, and
`TurnstileMultLE 2` with two active size-2 sets. -/
theorem witness_turnstileStream_nonvacuous :
    ∃ s : List (StreamUpdate (Fin 4)),
      ValidTurnstileStream s ∧
      TurnstileSizeLE 2 s ∧
      TurnstileMultLE 2 s ∧
      (activeSets s).card = 2 := by
  let S₁ : Finset (Fin 4) := {0, 1}
  let S₂ : Finset (Fin 4) := {2, 3}
  let S₃ : Finset (Fin 4) := {1, 2}
  let s : List (StreamUpdate (Fin 4)) := [(true, S₁), (true, S₃), (true, S₂), (false, S₃)]
  have hnet (S : Finset (Fin 4)) :
      netMultiplicity s S = (if S = S₁ then 1 else 0) + (if S = S₂ then 1 else 0) := by
    simp only [s, netMultiplicity_cons, netMultiplicity_nil]
    by_cases h1 : S₁ = S <;> by_cases h2 : S₂ = S <;> by_cases h3 : S₃ = S <;>
      simp [h1, h2, h3, eq_comm (a := S)]
  have hact : activeSets s = {S₁, S₂} := by
    ext S
    rw [mem_activeSets_iff, hnet]
    simp only [mem_insert, mem_singleton]
    by_cases h1 : S = S₁ <;> by_cases h2 : S = S₂ <;> simp [h1, h2]
    · omega
    · omega
    · omega
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro S
    rw [hnet]
    split_ifs <;> norm_num
  · intro u hu
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> decide
  · intro x
    rw [hact, multiplicity_eq_card_filter]
    fin_cases x <;> decide
  · rw [hact]; decide

/-- Unconditional non-degenerate witness jointly inhabiting `IsMaximalMatching`, `HasColorSet`, and
`IsGoodSet` on a non-trivial 3-set family of size-2 sets over `Fin 4`. -/
theorem witness_matching_and_coloring_nonvacuous :
    ∃ (C M : Finset (Finset (Fin 4))) (S₁ : Finset (Fin 4)) (col : Fin 4 → Fin 4),
      C.card = 3 ∧
      M.card = 2 ∧
      IsMaximalMatching M C ∧
      HasColorSet col S₁ {0, 1} ∧
      IsGoodSet col M S₁ := by
  let S₁ : Finset (Fin 4) := {0, 1}
  let S₂ : Finset (Fin 4) := {2, 3}
  let S₃ : Finset (Fin 4) := {1, 2}
  refine ⟨{S₁, S₂, S₃}, {S₁, S₂}, S₁, id, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_⟩
    · intro A hA B hB hne
      simp only [mem_coe, mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
    · intro S hS hnot
      simp only [mem_insert, mem_singleton] at hS hnot
      push Not at hnot
      rcases hS with rfl | rfl | rfl
      · exact absurd rfl hnot.1
      · exact absurd rfl hnot.2
      · refine ⟨S₁, mem_insert_self _ _, ?_⟩
        decide
  · exact ⟨fun _ _ _ _ h => h, by decide⟩
  · refine ⟨mem_insert_self _ _, fun _ _ _ _ h => h, fun x hx y hy => ?_⟩
    intro hxy
    dsimp only [id] at hxy
    exact (mem_sdiff.mp hy).2 (hxy ▸ hx)

/-- Unconditional non-degenerate witnesses inhabiting both `DisjNO` and `DisjYES` (`k = 3`, `m = 4`)
for the Section 5.2 multi-party set disjointness communication problem. -/
theorem witness_disj_nonvacuous :
    (∃ x : Fin 3 → Fin 4 → Bool, DisjNO x) ∧
    (∃ y : Fin 3 → Fin 4 → Bool, DisjYES y) := by
  refine ⟨⟨fun j t => decide (j.val = t.val), fun t => ?_⟩,
    ⟨fun _ t => decide (t.val = 0), ⟨0, fun _ => rfl, fun t ht => ?_⟩⟩⟩
  · fin_cases t <;> decide
  · fin_cases t
    · exact absurd rfl ht
    · decide
    · decide
    · decide

/-- Unconditional non-degenerate witnesses inhabiting both `TwoSidedGHD_NO` and `TwoSidedGHD_YES`
for every `m ≥ 1` and `d ≥ 1000000` (Section 5.3). -/
theorem witness_twoSidedGHD_nonvacuous {m d : ℕ} (hm : 1 ≤ m) (hd : 1000000 ≤ d) :
    (∃ x y : Fin m → Fin d → Bool, TwoSidedGHD_NO x y) ∧
    (∃ x y : Fin m → Fin d → Bool, TwoSidedGHD_YES x y) := by
  have hd100 : 100000 ≤ d := by omega
  obtain ⟨p₀, hp₀⟩ := (ghdNoDist hd100).support_nonempty
  obtain ⟨p₁, hp₁⟩ := (ghdYesDist hd100).support_nonempty
  have hband : p₀ ∈ bandSet d :=
    mem_bandSet_of_ghdNoDist_ne_zero hd100 ((PMF.mem_support_iff _ _).mp hp₀)
  have hfar : p₁ ∈ farSet d :=
    mem_farSet_of_ghdYesDist_ne_zero hd100 ((PMF.mem_support_iff _ _).mp hp₁)
  exact ⟨⟨fun _ => p₀.1, fun _ => p₀.2, fun _ => hband⟩,
    ⟨fun _ => p₁.1, fun _ => p₁.2, ⟨⟨0, hm⟩, hfar⟩⟩⟩

end Papers.arxiv_2102_08476

end
