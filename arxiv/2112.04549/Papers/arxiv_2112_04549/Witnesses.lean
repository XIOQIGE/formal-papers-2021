module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.BoundedDegree
public import Papers.arxiv_2112_04549.Defs
public import Papers.arxiv_2112_04549.OtherModels
public import Papers.arxiv_2112_04549.RandomRegular
public import Papers.arxiv_2112_04549.SimpleModified
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.NormNum
import Papers.arxiv_2112_04549.TwoRegular

/-!
# Intended-Domain Non-Vacuity Witnesses

Provides unconditional, non-degenerate, intended-domain witnesses certifying that the carriers,
hypotheses, algorithms, and counterexample constructions across `Papers.arxiv_2112_04549` are
jointly inhabited and non-vacuous under standard Lean axioms:

* `witness_cycle6`: the `6`-cycle `C₆` (`ConnectedRegularGraph 6 2`), verifying exact
  reconstruction across `simpleAlgo`, `simpleParallelAlgo`, `allDistancesAlgo`, and
  `parallelModifiedAlgo`, together with `HasNoncommonNeighbor`.
* `witness_K33`: the complete bipartite `3`-regular graph `K_{3,3}` (`ConnectedRegularGraph 6 3`),
  verifying `9` edges and exact reconstruction across all four oracle models (including
  `betweennessReconAlgo`).
* `witness_simpleModified_counterexample_12`: the explicit `12`-vertex `3`-regular counterexample
  (`Δ = 3, s = 1, n = 12`) to the unconditional expectation claim in `\label{lem:variant}`, with
  `singleIterSuccessProb = 0` and `simpleModifiedExpectedIters 12 3 1 = ⊤`.
* `witness_boundedDegree_family`: joint satisfiability of all hypotheses of Theorem 1
  (`\label{thm:general}`, `simpleAlgo_boundedDegree_queryComplexity`) on the non-degenerate family
  of `n`-cycles (`n ≥ 3`).
-/

public section

open Finset Filter
open scoped BigOperators ENNReal

namespace Papers.arxiv_2112_04549

/-! ### Concrete `C₆` (`Δ = 2`) and `K_{3,3}` (`Δ = 3`) witnesses -/

/-- The concrete `6`-cycle `C₆` as a `ConnectedRegularGraph 6 2`. -/
def cycle6Graph : ConnectedRegularGraph 6 2 :=
  cycleConnectedRegularGraph (n := 6) (by omega)

/-- Unconditional intended-domain witness on `C₆`: exact reconstruction in distance, all-distances,
and parallel models, plus `HasNoncommonNeighbor`. -/
theorem witness_cycle6 (S : Fin 2 → Fin 6) :
    (simpleAlgo 6 2 S).eval (DistanceQuery.oracleOf cycle6Graph.graph) = cycle6Graph.edges ∧
    (simpleParallelAlgo 6 2 S).eval cycle6Graph.graph.dist = cycle6Graph.edges ∧
    (simpleParallelAlgo 6 2 S).rounds cycle6Graph.graph.dist = 2 ∧
    (allDistancesAlgo 6 2 2 S).eval (AllDistancesQuery.oracleOf cycle6Graph.graph) =
      cycle6Graph.edges ∧
    (parallelModifiedAlgo 6 2 2 S).eval cycle6Graph.graph.dist = cycle6Graph.edges ∧
    HasNoncommonNeighbor cycle6Graph.graph ∧
    cycle6Graph.edges.card = 6 := by
  classical
  simp only [ConnectedRegularGraph.edges_eq_edgeFinset]
  have hpar := simpleParallelAlgo_spec cycle6Graph.connected S
  refine ⟨simpleAlgo_eval_eq cycle6Graph.connected S, hpar.1, hpar.2.1,
    allDistancesAlgo_eval_eq cycle6Graph S, (parallelModifiedAlgo_spec cycle6Graph S).1,
    (hasNoncommonNeighbor_iff _).mpr fun a b hab ↦
      twoRegular_exists_noncommon_neighbor (by omega) cycle6Graph hab, ?_⟩
  simpa using cycle6Graph.card_edgeFinset

/-- The complete bipartite graph `K_{3,3}` on `Fin 6` (even vertices adjacent to odd vertices). -/
def completeBipartite33 : SimpleGraph (Fin 6) where
  Adj u v := u.1 % 2 ≠ v.1 % 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

instance instDecidableRelCompleteBipartite33 : DecidableRel completeBipartite33.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 % 2 ≠ v.1 % 2))

/-- `K_{3,3}` packaged as a concrete `ConnectedRegularGraph 6 3`. -/
def K33ConnectedRegular : ConnectedRegularGraph 6 3 where
  graph := completeBipartite33
  connected := by
    have hreach0 : ∀ v : Fin 6, completeBipartite33.Reachable 0 v := by
      intro v
      by_cases hv : v.1 % 2 = 0
      · have h01 : completeBipartite33.Adj 0 1 := by decide
        have h1v : completeBipartite33.Adj 1 v := by
          change (1 : Fin 6).1 % 2 ≠ v.1 % 2; omega
        exact h01.reachable.trans h1v.reachable
      · have h0v : completeBipartite33.Adj 0 v := by
          change (0 : Fin 6).1 % 2 ≠ v.1 % 2; omega
        exact h0v.reachable
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  regular := by
    intro v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
    revert v
    decide

/-- Unconditional intended-domain witness on `K_{3,3}` (`Δ = 3`, `n = 6`, `9` edges):
exact reconstruction across all four oracle models (`SIMPLE`, all-distances, betweenness, and
parallel). -/
theorem witness_K33 (S : Fin 2 → Fin 6)
    (Ω : Fin (2 + 6) → BetTape 6 (betSampleCount 3 6)) :
    K33ConnectedRegular.edges.card = 9 ∧
    (simpleAlgo 6 2 S).eval (DistanceQuery.oracleOf K33ConnectedRegular.graph) =
      K33ConnectedRegular.edges ∧
    (allDistancesAlgo 6 3 2 S).eval (AllDistancesQuery.oracleOf K33ConnectedRegular.graph) =
      K33ConnectedRegular.edges ∧
    (betweennessReconAlgo 6 3 2 S Ω).eval
      (BetweennessQuery.oracleOf K33ConnectedRegular.graph) = K33ConnectedRegular.edges ∧
    (parallelModifiedAlgo 6 3 2 S).eval K33ConnectedRegular.graph.dist =
      K33ConnectedRegular.edges := by
  classical
  simp only [ConnectedRegularGraph.edges_eq_edgeFinset]
  refine ⟨by simpa using K33ConnectedRegular.card_edgeFinset,
    simpleAlgo_eval_eq K33ConnectedRegular.connected S,
    allDistancesAlgo_eval_eq K33ConnectedRegular S,
    betweennessReconAlgo_eval_eq K33ConnectedRegular S Ω,
    (parallelModifiedAlgo_spec K33ConnectedRegular S).1⟩

/-! ### Concrete `Δ = 3, s = 1, n = 12` witness for `\label{lem:variant}` counterexample -/

/-- Explicit `12`-vertex `3`-regular counterexample witness to the unconditional expectation claim
in `\label{lem:variant}` (`Δ = 3, s = 1, n = 12`): every `1`-vertex sample leaves strictly more
than `18` candidate edges, `singleIterSuccessProb = 0`, and unconditional expected iterations equal
`⊤`. -/
theorem witness_simpleModified_counterexample_12 :
    ∃ G : ConnectedRegularGraph 12 3,
      (∀ S : Fin 1 → Fin 12, 18 < (candidateEdges G.graph S).card) ∧
      singleIterSuccessProb G 1 = 0 ∧
      have : Nonempty (ConnectedRegularGraph 12 3) := ⟨G⟩
      simpleModifiedExpectedIters 12 3 1 = ⊤ := by
  have h12 : 2 * 3 * (1 + 1) = 12 := rfl
  let G : ConnectedRegularGraph 12 3 :=
    twinCycleConnectedRegular (Δ := 3) (s := 1) (by omega) le_rfl
  have hnt := twinCycleConnectedRegular_nonterminating (Δ := 3) (s := 1) (by omega) le_rfl
  have : Nonempty (ConnectedRegularGraph 12 3) := ⟨G⟩
  refine ⟨G, hnt.1, hnt.2, ?_⟩
  exact simpleModified_unconditional_expected_iters_eq_top (Δ := 3) (s := 1) (by omega) le_rfl

/-! ### Joint hypothesis non-vacuity for Theorem 1 -/

/-- Joint non-vacuity of all hypotheses of Theorem 1 (`\label{thm:general}`,
`simpleAlgo_boundedDegree_queryComplexity`) on the non-degenerate family of `n`-cycles (`n ≥ 3`). -/
theorem witness_boundedDegree_family :
    let Δ : ℕ → ℕ := fun _ ↦ 2
    let G : ∀ n, SimpleGraph (Fin n) := fun n ↦ SimpleGraph.cycleGraph n
    IsPolylog (fun n ↦ (Δ n : ℝ)) ∧
    (∀ᶠ n in atTop, (G n).Connected) ∧
    (∀ᶠ n in atTop, ∀ v : Fin n, (G n).degree v ≤ Δ n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isPolylog_iff]
    refine ⟨0, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards with n
    simp
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    obtain ⟨iso⟩ := connected_twoRegular_iso_cycleGraph hn (cycleConnectedRegularGraph hn)
    exact iso.connected_iff.mp (cycleConnectedRegularGraph hn).connected
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn v
    classical
    obtain ⟨iso⟩ := connected_twoRegular_iso_cycleGraph hn (cycleConnectedRegularGraph hn)
    rw [← iso.symm.degree_eq v]
    exact ((cycleConnectedRegularGraph hn).isRegularOfDegree.degree_eq (iso.symm v)).le

end Papers.arxiv_2112_04549
