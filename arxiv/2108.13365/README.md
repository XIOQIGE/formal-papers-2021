# Representation and Processing of Instantaneous and Durative Temporal Phenomena

Lean 4 (`v4.36.0`) formalization of the temporal phenomena representation language, declarative
semantics, executable stream-processing semantics, and recognition algorithms from Manolis
Pitsikalis, Alexei Lisitsa, and Shan Luo, *"Representation and Processing of Instantaneous and
Durative Temporal Phenomena"* (`arXiv:2108.13365`).

All definitions, semantic invariants, algorithm soundness/completeness and complexity theorems,
sliding-window pruning guarantees, maritime use-case verifications, and discrepancy witnesses live
in `namespace Papers.arxiv_2108_13365` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Representation and Processing of Instantaneous and Durative Temporal Phenomena*
- **Author(s)**: Manolis Pitsikalis, Alexei Lisitsa, Shan Luo
- **Copyright**: Copyright © 2021 Manolis Pitsikalis, Alexei Lisitsa, Shan Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13365 (`arXiv:2108.13365`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

- **`Cslib`**: `Cslib.Logics.Kleene.Basic` (`Cslib.Logic.Kleene.Value`) is reused directly as
  `Papers.arxiv_2108_13365.EvalStatus` for the three-valued (`true` / `false` / `unknown`)
  dynamic-phenomenon evaluation status in Section 4.1.2.
- **`CslibFrontier`**: `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`
  (`Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`, `topologicalSort`,
  `isTopologicalOrder_topologicalSort_iff`, `acyclic_iff_exists_isTopologicalOrder`, `Edge`) is
  reused directly to compute and certify topological evaluation orders on the phenomenon dependency
  graph `G_d` in Section 4.1.1 and Section 3.
- **`Mathlib`**: `ENat` (`ℕ∞`) for finite and open-ended intervals `[ts, te]` / `[ts, ∞)`,
  `Relation.Acyclic` and `Relation.TransGen` for dependency DAG acyclicity, `Finset` and `Set`
  operations, and `LinearOrder` for lexicographic interval ordering.

## Module Structure

| Module | Paper Scope (`main.tex`) | Highlights |
| :--- | :--- | :--- |
| `Papers/arxiv_2108_13365.lean` | Umbrella export | Public re-export of all six submodules |
| `Papers/arxiv_2108_13365/Defs.lean` | Section 2.1–2.3 (lines 185–425) | `TimeInterval` (lexicographic `LinearOrder`), three-sorted AST (`InstantFormula`, `StateFormula`, `DynamicFormula`), EBNF & dependency extraction, declarative model `Model`, and evaluation semantics |
| `Papers/arxiv_2108_13365/Semantics.lean` | Section 2.3 & Figure 2 (lines 191, 290–425, 695–772) | Fundamental disjoint-maximality invariant for states, commonsense law of inertia, coalescing-chain and subinterval equivalences, expressiveness separation (`Φ^=` vs `Φ⁻`), Allen's 13 relations, Figure 2 identities, and discrepancy witnesses 1–3 |
| `Papers/arxiv_2108_13365/StateAlgorithms.lean` | Section 4.2.1–4.2.2 & Appendix A.1–A.2 (lines 684–841) | Window event evaluation, Algorithm 2 (`maxRangeAlg`) correctness & exact `|ST|` step count, Algorithm 3 (`tUnionAlg`) correctness & exact `|SE|` step count, and sweep-line `tInterAlg` / `tDiffAlg` |
| `Papers/arxiv_2108_13365/BeforeAlgorithm.lean` | Section 4.2.3 & Appendix A.3 (lines 773–783, 843–869) | Algorithm 4 (`beforeAlg`) complete & incomplete correctness, linear step bound `≤ 3|φ| + |ψ|`, and discrepancy witness 4 |
| `Papers/arxiv_2108_13365/StreamExecution.lean` | Section 4.1 & Algorithm 1 (lines 468–680) | Phenomenon programs `Program`, `CslibFrontier` topological sort equivalence, exact level stratification, Algorithm 1 single-pass evaluation soundness/uniqueness/well-formedness, stream-extension inertia, Kleene `.unknown` rules, discrepancy witness 5, and pruning soundness |
| `Papers/arxiv_2108_13365/MaritimeUseCase.lean` | Section 3 & Figure 1 (lines 428–467, 512, 518–667) | Maritime definitions (`stop_start`, `stop_end`, `stopped`, `moored`, `fishing_trip`), acyclicity & exact levels `0..4`, end-to-end Figure 1 `ω → ω'` trace & working-memory pruning, and joint non-vacuity witnesses |

## Detailed Source-to-Lean Mapping

| Paper Section / Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2108_13365` |
| :--- | :--- |
| Discrete intervals `I`, lexicographic order (lines 274, 477) | `TimeInterval`, `TimeInterval.instLinearOrder`, `StrictlySeparated`, `IsDisjointMaximal`, `IsMaximalInterval` |
| Three-sorted syntax & EBNF grammar (`eq:ebnf-all`, lines 200–270) | `Term`, `PredSignature`, `Atom`, `InstantFormula`, `StateFormula`, `IntervalFormula`, `TemporalFormula`, `DynamicFormula`, `Phenomenon`, `PhenomenonDef` |
| Declarative model & satisfaction (Section 2.3, lines 277–425) | `Model`, `Model.IsWellFormed`, `evalInstant`, `evalState`, `evalInterval`, `evalDynamic`, `maxRangeSet`, `tUnionSet`, `tInterSet`, `tDiffSet`, `startSet`, `endSet`, `beforeII`/`PI`/`IP`/`PP`, `meetsII`, `overlapsII`, `finishesII`/`PI`, `startsII`/`PI`, `equalsII`, `containsII`/`IP` |
| Disjoint-maximality of state formulae (lines 191, 695) | `isDisjointMaximal_maxRangeSet`, `isDisjointMaximal_tUnionSet`, `isDisjointMaximal_tInterSet`, `isDisjointMaximal_tDiffSet`, `evalState_isDisjointMaximal` |
| Commonsense Law of Inertia (line 305) | `maxRangeSet_inertia_dichotomy` |
| Coalescing-chain & subinterval characterizations (lines 306–318) | `exists_mem_of_subset_pointsOf`, `mem_tInterSet_iff_subinterval`, `mem_tDiffSet_iff_subinterval`, `mem_tUnionSet_finite_iff_coalescingChain` |
| Expressiveness separation `Φ^=` vs `Φ⁻` (line 191) | `exists_evalDynamic_not_isDisjointMaximal` |
| Allen's 13 interval relations & algebraic properties (lines 320–425) | `AllenRel`, `allenRel_exhaustive`, `allenRel_unique`, `equalsII_comm`, `equalsII_assoc`, `meetsII_assoc`, `beforeII_paper_example` |
| Figure 2 (`fig:tempops`, lines 703–772) | `fig2_tUnion`, `fig2_tInter`, `fig2_tDiff` |
| Section 4.2.1 Events in a window (lines 684–691) | `startFinset`, `endFinset`, `evalInstantWindow`, `mem_evalInstantWindow_iff` |
| Algorithm 2 (`alg:initerm`, lines 791–813) | `ScanEntry`, `maxRangeAlg`, `maxRangeAlgSteps_eq_length`, `mem_maxRangeAlg_iff`, `maxRangeAlg_sorted_disjoint` |
| Algorithm 3 (`alg:tunion`, lines 819–841) | `BoundaryEntry`, `tUnionAlg`, `tUnionAlgSteps_eq_length`, `buildBoundaryList`, `boundarySpec_buildBoundaryList`, `mem_tUnionAlg_iff` |
| Section 4.2.2 Sweep-line `⊓` and `\` (lines 695–701) | `sweepPredicateLoop`, `tInterAlg`, `tDiffAlg`, `mem_tInterAlg_iff`, `mem_tDiffAlg_iff` |
| Algorithm 4 (`alg:before`, lines 843–869) | `IncompleteInterval`, `beforeAlg`, `beforeAlg_steps_le`, `mem_beforeAlg_complete_iff`, `beforeAlg_incomplete_correct` |
| Section 4.1.1 Dependency DAG, topological sort & levels (line 484) | `Program`, `Program.isTopologicalOrder_evalOrder_iff`, `Program.topologicalSort_gives_validEvalOrder`, `Program.acyclic_iff_exists_strictEvalOrder`, `Program.levelInOrder_eq_zero_iff`, `Program.levelInOrder_lt_of_dependsOn`, `Program.exists_dep_prev_level` |
| Algorithm 1 (`alg:querying`, lines 488–506) & stream inertia (line 514) | `Program.evalProgramInOrder`, `Program.evalProgramInOrder_satisfies`, `Program.evalProgram_unique`, `Program.evalProgramInOrder_isWellFormed`, `maxRange_stream_extension_inertia`, `pruneWorkingMemory`, `beforeII_pruning_soundness` |
| Three-valued status & incomplete-interval rules (lines 516, 669–678) | `EvalStatus`, `statusOf`, `statusOf_eq_unknown_iff`, `unknownBeforeII`, `unknownContainsII`, `unknownContainsIP`, `unknownOpenBoth`, `unknownOpenLeft`, `propagateBeforePI`, `propagateBeforeIP`, `beforeII_end_ge_add_two` |
| Section 3 Maritime surveillance use case (lines 428–467) | `MaritimeEvent`, `MaritimeState`, `MaritimeDynamic`, `maritimeProgram`, `maritimeProgram_acyclic`, `maritimeProgram_levels`, `maritimeProgram_eval_satisfies_and_wellFormed` |
| Figure 1 (`fig:window-ex`, lines 512, 518–667) | `fig1InputOmega`, `fig1ModelOmega`, `fig1ModelOmega'`, `fig1ModelOmega_eq_evalProgramInOrder`, `fig1_window_omega_eval`, `fig1_window_omega_unknown_and_pruning`, `fig1_window_omega'_eval` |
| Joint non-vacuity witnesses | `witness_scanSpec_maxRangeAlg`, `witness_boundarySpec_tUnionAlg`, `witness_beforeAlg_joint`, `witness_beforeII_pruning_soundness`, `witness_maxRange_stream_extension` |

## Formalization Notes

During formalization of the compiled source (`main.tex`,
`arXiv:2108.13365`), five small formulation discrepancies between literal symbolic equations or
pseudocode lines and the intended semantics (as given in the accompanying prose, figures, and
algorithms) were identified and verified by compiling counterexamples under standard Lean axioms.
In each case, the repaired formulation is used for the main theorems and shown to match the prose,
figures, and algorithms.

1. **Maximal range initiation guard (`main.tex:301`)**:
   Condition 3 of the declarative semantics of `φ ↣ ψ` is written literally as a conjunction
   `∀ ts' ∈ [0, ts), ∃ te' ∈ (ts', ts), M, ts' ⊨ φ ∧ M, te' ⊨ ψ ∧ ¬φ` rather than an implication
   `M, ts' ⊨ φ → ∃ te' ∈ (ts', ts), M, te' ⊨ ψ ∧ ¬φ`. Over discrete time `T = ℕ`, for any
   `ts > 0`, instantiating `ts' = ts - 1` leaves `(ts - 1, ts)` empty, so no interval with
   `ts > 0` can satisfy the literal condition (`Papers.arxiv_2108_13365.maxRangeSetLiteral_not_mem_of_pos`,
   `Papers.arxiv_2108_13365.maxRangeSetLiteral_counterexample`). The formalization uses the
   implication form in `maxRangeSet`, which agrees with the prose explanation (`main.tex:304`) and
   Algorithm 2 (`mem_maxRangeAlg_iff`). (A minor prose transposition on `main.tex:305` also writes
   `φ ∧ ¬ψ` where the terminating condition is `ψ ∧ ¬φ`.)

2. **Temporal union maximality guard (`main.tex:312, 314`)**:
   The declarative clause for `φ ⊔ ψ` excludes every interval `i_γ` satisfying `φ` or `ψ` with
   `ts ∈ i_γ` or `te ∈ i_γ` without requiring `i_γ` to extend strictly outside `[ts, te]`. Choosing
   `i_γ` to be one of the constituent intervals `i₁` or `i_k` itself immediately refutes the guard,
   making the literal relation identically empty
   (`Papers.arxiv_2108_13365.tUnionSetLiteral_eq_empty`,
   `Papers.arxiv_2108_13365.tUnionSetLiteral_counterexample`). The formalization defines
   `tUnionSet` via maximal contiguous intervals (`IsMaximalInterval`), proves equivalence with the
   repaired coalescing-chain formulation (`mem_tUnionSet_finite_iff_coalescingChain`), matches
   Figure 2 (`fig2_tUnion`), and proves full correctness of Algorithm 3 (`mem_tUnionAlg_iff`).
   (In Algorithm 3 pseudocode, `main.tex:832` abbreviates `starting_points, ending_points` as
   `s, e`, and `main.tex:837` writes `started` for `ts`.)

3. **Half-open vs. closed interval boundaries in temporal difference (`main.tex:317` vs. `fig:tempops`, lines 713–735)**:
   The clause for `φ \ ψ` (`main.tex:317`) requires `[ts, te] ∩ [ts_ψ, te_ψ] = ∅`. Under closed
   intervals `[ts, te] = {t | ts ≤ t ≤ te}`, subtracting `[t₁, t₄]` from `{[t₀, t₂], [t₃, t₅]}`
   excludes `[t₀, t₁]` because `t₁` lies in both closed intervals, contradicting Figure 2
   (`Papers.arxiv_2108_13365.tDiffSetClosed_fig2_counterexample`). Interpreting intervals via
   half-open point sets `[ts, te) = {t ∈ ℕ | ts ≤ t < te}` reconciles `⊔`, `⊓`, `\`, Figure 2
   (`fig2_tUnion`, `fig2_tInter`, `fig2_tDiff`), and the sweep-line algorithms
   (`mem_tUnionAlg_iff`, `mem_tInterAlg_iff`, `mem_tDiffAlg_iff`).

4. **Algorithm 4 output endpoint (`main.tex:859`)**:
   Line 859 of Algorithm 4 (`alg:before`) appends `[φ_ints[i].start, φ_ints[i].end]` instead of
   `[φ_ints[i].start, ψ_ints[y].end]`. On `[[1, 3]]` before `[[5, 6]]` (from the example on
   `main.tex:367`), the literal pseudocode outputs `[1, 3]` instead of `[1, 6]`
   (`Papers.arxiv_2108_13365.beforeAlgLiteral_counterexample`). The repaired `beforeAlg` is
   proved sound, complete (`mem_beforeAlg_complete_iff`, `beforeAlg_incomplete_correct`), and
   linear-time (`beforeAlg_steps_le`). (Line 845 prose also writes "later" where line 857 code
   correctly tests `<`.)

5. **Incomplete-interval domain for `before` with an instantaneous right operand (`main.tex:673`)**:
   Rule 1 assigns `D_{t_∘} = [t + 2, ∞)` uniformly for `φ before ψ`. This lower bound is sharp
   whenever `ψ ∈ Φ⁻ ∪ Φ^=` (`Papers.arxiv_2108_13365.beforeII_end_ge_add_two`), because a
   subsequent interval `[b, te]` with `t < b < te` satisfies `t + 2 ≤ te`. When `ψ ∈ Φ^{·}` is
   instantaneous, however, an instant at `t + 1` yields a valid detection `[ts, t + 1]` whose
   endpoint lies outside `[t + 2, ∞)`
   (`Papers.arxiv_2108_13365.beforeIP_instant_domain_discrepancy`, where `[0, 2]` before `3`
   produces `[0, 3]` with `3 ∉ [4, ∞)`). (Additionally, in Figure 1 TikZ `main.tex:641, 643`, the
   label `t_9` appears twice on the time axis; our formalization assigns distinct ordered instants
   `t₉ = 10` and `t₉' = 12` matching the figure's geometry.)
