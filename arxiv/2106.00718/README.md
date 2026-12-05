# Public Goods Games in Directed Networks (`arXiv:2106.00718`)

Lean 4 formalization of *Public Goods Games in Directed Networks* by Christos Papadimitriou and
Binghui Peng (`arXiv:2106.00718`, EC '21), covering every definition, lemma, proposition, and
theorem across Sections 2–6 and Appendix A under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Public Goods Games in Directed Networks*
- **Author(s)**: Christos Papadimitriou, Binghui Peng
- **Copyright**: Copyright (c) 2021 the author(s)
- **Source**: https://arxiv.org/abs/2106.00718 (`arXiv:2106.00718`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Reduction Formulation

All theorems are proved unconditionally under standard Lean axioms. For the four `PPAD`-hardness
theorems (**Theorems 4.1, 4.7/A.2, 5.1, and 5.4**), this formalization proves the exact
polynomial-time total-search reductions (`Cslib.Complexity.SearchReducible`) constructed in the
paper:

* from constant-accuracy generalized circuits (`gcircuitSearch`) to degree-3 threshold games
  (**Theorem 4.7 / A.2**), constant-accuracy indivisible max public goods games (**Theorem 4.1**),
  and constant-accuracy binary-supported divisible best-shot games (**Theorem 5.4**);
* from `{-1, 0}` win-lose bimatrix games (`winLoseWSNESearch`) to inverse-polynomial approximate
  pure Nash equilibria of divisible summation public goods games (**Theorem 5.1**).

Composing these reductions into explicit `SearchHard PPAD` statements awaits upstream formalization
of the external `PPAD`-hardness theorems cited by the paper (Rubinstein 2018 for constant-accuracy
generalized circuits, and Abbott–Kane–Valiant 2005 / Chen–Teng–Valiant 2007 for approximate
equilibria of win-lose bimatrix games).

## Module Overview

Root export: [`Papers/arxiv_2106_00718.lean`](Papers/arxiv_2106_00718/) (all declarations reside in
`namespace Papers.arxiv_2106_00718`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Directed networks, indivisible/divisible public goods games, threshold games, Figure 1 odd-cycle non-existence, Brouwer equilibrium existence, and non-degenerate witness |
| `PureDichotomyBase.lean` | `NP` membership, `P` algorithms for flat/steep/alternating utilities (Lemmas 3.2–3.3), and unified SAT-to-digraph gadget compiler |
| `PureDichotomy.lean` | `NP`-completeness of pure NE for max utilities (Theorem 3.1) and full no-ties dichotomy (Theorem 3.4) |
| `ThresholdEquivalence.lean` | Bidirectional equivalence between max public goods and threshold games (Lemma 4.4, Lemma A.1), rational Taylor poly-time reduction, and Lemma 4.4(2) counterexample + repairs |
| `GeneralizedCircuitGadgets.lean` | Generalized circuits (Definitions 4.5–4.6), elementary and half-gate gadgets (Lemmas A.3–A.4 with counterexample + repair), and all 9 gate soundness proofs |
| `GeneralizedCircuitCompiler.lean` | Polynomial-time degree-3 threshold-graph compiler and in-degree `≤ 3` proof |
| `GeneralizedCircuit.lean` | End-to-end `SearchReducible` reductions for Theorem 4.7 / A.2 and Theorem 4.1 |
| `DivisibleGoods.lean` | Divisible summation public goods: Lemmas 5.2–5.3 and Theorem 5.1 |
| `DivisibleBestShot.lean` | Divisible best-shot (Theorem 5.4, counterexample + repair for `U(s) = max {1, s}`) and weakest-link equilibria |
| `BoundedTreewidthRounding.lean` | Deterministic total-variation and Chernoff randomized rounding (Lemma 6.3 and divisible summation discretization) |
| `BoundedTreewidth.lean` | Underlying treewidth (Definition 6.1), executable bottom-up nice-tree DP (Lemma 6.4), and PTAS results (Theorems 6.2 & 6.5) |

## Formalized Results

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2106_00718.*`) | Notes |
| :--- | :--- | :--- |
| Sec. 2, Fig. 1 (`main.tex:429-458`) | `oddCycle_not_hasPureNash` | Directed `(2k + 3)`-cycles have no pure NE under max utility |
| Sec. 2, Existence | `exists_isThresholdEq`, `exists_isMaxMixedNash`, `exists_isDivisibleSumPureNash` | Proved via Brouwer fixed-point theorem (`CslibFrontier`) |
| Sec. 3, Theorem 3.1 (`main.tex:466-469`) | `maxPublicGoodsPureNELang_npComplete` | `NP`-completeness of pure NE for max utility |
| Sec. 3, Lemma 3.2 (`main.tex:534-540`) | `publicGoodsPureNELang_mem_P_of_isFlat`, `publicGoodsPureNELang_mem_P_of_isSteep` | Polynomial-time decidability for flat and steep utilities |
| Sec. 3, Lemma 3.3 (`main.tex:542-556`) | `publicGoodsPureNELang_mem_P_of_isAlternating` | Reduction to `XORSAT` (`CslibFrontier`) for alternating utilities |
| Sec. 3, Theorem 3.4 (`main.tex:558-563`) | `generalPublicGoodsPureNELang_npHard`, `generalPublicGoodsPureNELang_npComplete` | Full no-ties dichotomy (`P` vs `NP`-complete) |
| Sec. 4.1, Lemma 4.4(1) (`main.tex:675-681`) | `publicToThreshold_isWellSupportedApproxThresholdEq`, `thresholdEqSearch_searchReducible_maxPublicGoodsWSNESearch` | Exact forward equivalence + poly-time rational Taylor reduction |
| Sec. 4.1, Lemma 4.4(2) (`main.tex:675-681, 1181-1196`) | `counterexample_thresholdToPublic_wsne`, `thresholdToPublic_isApproxMaxWSNE`, `thresholdToPublic_isApproxMaxMixedNash` | Counterexample + sharp repairs (see Formalization Notes) |
| Sec. 4.2, Defs. 4.5–4.6 (`main.tex:696-717`) | `GCircuitGateType`, `GCircuitInstance`, `GateSatisfied`, `IsApproxGCircuitSol`, `gcircuitSearch` | Nine generalized-circuit gate types and approximate solutions |
| App. A.2, Lemma A.3 (`main.tex:1357-1369`) | `elementaryGadget_sound`, `elementaryGadget1_sound`, `elementaryGadget2_sound` | Elementary `max(1/2 - ∑ x_j, 0)` threshold gadget |
| App. A.2, Lemma A.4 (`main.tex:1371-1386`) | `counterexample_halfGadget_max_typo`, `halfGadget_sound`, `halfGadget_sound_of_le` | Counterexample + repair for literal `max` typo (see Formalization Notes) |
| Sec. 4.2 & App. A.2, Thm. 4.7 / Thm. A.2 (`main.tex:729-733, 1344-1350`) | `gcircuitSearch_searchReducible_thresholdEqSearch_deg3`, `gcircuitSearch_searchReducible_thresholdEqSearch`, `gcircuitToThresholdGraph_inDeg_le_three` | Degree-3 threshold reduction from generalized circuits |
| Sec. 4, Theorem 4.1 (`main.tex:638-643`) | `gcircuitSearch_searchReducible_maxPublicGoodsWSNESearch` | Constant-accuracy reduction to indivisible max public goods WSNE |
| Sec. 5.1, Lemma 5.2 (`main.tex:804-841`) | `symmetrizeBimatrix_wsne_to_winLose` | Lemke–Howson symmetrization of win-lose bimatrix games |
| Sec. 5.1, Lemma 5.3 (`main.tex:843-876`) | `divisibleSumPureNE_to_symBimatrix_wsne` | Symmetric `{-1, 0}` bimatrix game from divisible summation pure NE |
| Sec. 5.1, Theorem 5.1 (`main.tex:774-876`) | `winLoseWSNESearch_searchReducible_divisibleSumPureNESearch` | Poly-time `SearchReducible` reduction for divisible summation pure NE |
| Sec. 5.2, Theorem 5.4 (`main.tex:879-899`) | `counterexample_bestShot_max_typo`, `isDivisibleBestShotPureNE_zero_or_one`, `oddCycle_not_hasDivisibleBestShotPureNE`, `bestShot_gt_one_strictly_dominated`, `bestShot_Ioo_weakly_dominated_by_binary`, `gcircuitSearch_searchReducible_divisibleBestShotBinarySearch` | Counterexample + repair for literal `U(s) = max {1, s}` typo (see Formalization Notes) |
| Sec. 5.3 (`main.tex:763`) | `isDivisibleWeakestLinkPureNE_const_zero`, `isDivisibleWeakestLinkPureNE_const_c` | Trivial constant equilibria for weakest-link utility |
| Sec. 6, Def. 6.1 (`main.tex:911-921`) | `underlyingGraph`, `digraphTreewidth`, `exists_niceTreeDecomposition_of_treewidth` | Underlying undirected treewidth via `SimpleGraph.TreeDecomposition` |
| Sec. 6, Lemma 6.3 (`main.tex:947-986`) | `exists_discretized_thresholdEq_of_deg`, `exists_discretized_thresholdEq_chernoff`, `exists_discretized_thresholdEq` | Deterministic TV + Chernoff randomized rounding (`CslibFrontier.Probability.Chernoff`) |
| Sec. 6, Lemma 6.4 (`main.tex:1042-1081`) | `dpBottomUp`, `dpSolve`, `dpSteps`, `dpSteps_le`, `dpSolve_sound`, `dpSolve_complete`, `dpSolve_thresholdEq` | Executable bottom-up nice-tree push-DP with exact work bound |
| Sec. 6, Theorem 6.2 (`main.tex:927-931`) | `boundedTreewidth_maxPublicGoods_ptas`, `log_pow_le_poly_of_treewidth_bound` | Bounded-treewidth PTAS for indivisible max public goods games (arbitrary `p ∈ (0, 1)`) |
| Sec. 6, Theorem 6.5 (`main.tex:1086-1090`) | `exists_discretized_divisibleSumPureNE`, `boundedTreewidth_divisibleSum_ptas` | Bounded-treewidth PTAS for divisible summation pure NE |

## Formalization Notes

Three literal statements in the compiled source of `arXiv:2106.00718` require minor repairs to hold
as written; in each case, we formalize a public counterexample under standard Lean axioms alongside
the sharp repaired theorem used by all downstream results.

1. **Lemma 4.4(2) — Approximate threshold equilibria vs. well-supported equilibria
   (`main.tex:675-681, 1181-1196`)**: Under Definition 4.3 (`IsApproxThresholdEq`), a vertex `i`
   with `∑_{j ∈ N_i} x_j > t + ε` is permitted to take any value `x_i ∈ [0, ε]` rather than
   `x_i = 0`. When `x_i = ε > 0` while `∑_{j ∈ N_i} x_j` is large, the mapped probability
   `s_i = 1 - exp(-x_i) > 0` puts positive support on buying despite strictly worse utility than
   free-riding, violating the well-supported Nash condition (`IsApproxMaxWSNE`) for arbitrarily
   large cost gaps.
   * **Counterexample**: `Papers.arxiv_2106_00718.counterexample_thresholdToPublic_wsne`
     constructs an explicit 3-vertex digraph on `Fin 3` (`0 → 1`, `2 → 1`) satisfying
     `IsApproxThresholdEq G (1 / 2) (1 / 100)` whose mapped profile at `p = 1 / 2` violates
     `IsApproxMaxWSNE`.
   * **Repairs**: Strengthening the input to well-supported approximate threshold equilibria
     (`IsWellSupportedApproxThresholdEq`, which Lemma 6.3 and Lemma 4.4(1) already produce) yields
     a `(-4 p log p · ε)`-WSNE (`thresholdToPublic_isApproxMaxWSNE`); alternatively, under standard
     `IsApproxThresholdEq`, the mapped profile is an expected-utility
     `(-4 p log p · ε)`-approximate mixed Nash equilibrium
     (`thresholdToPublic_isApproxMaxMixedNash`).
2. **Lemma A.4 — `max` vs. `min` typo in the half-gate gadget (`main.tex:1371-1386`)**: The
   statement of Lemma A.4 writes `x[v] = (1/2) max{x[v_1], 1/2} ± 5ε`, whereas the gadget enforces
   clipping at `1/2`, i.e., `(1/2) min{x[v_1], 1/2}` (matching the proof at `main.tex:1381-1385`
   and Table 1).
   * **Counterexample**: `Papers.arxiv_2106_00718.counterexample_halfGadget_max_typo` exhibits a
     14-vertex digraph (`Fin 14`, source `0 → 1` feeding the 12-vertex Figure 5 HALF gadget) with
     an exact (`ε = 0`, hence `1/100`-approximate) threshold equilibrium having `x[v_1] = 0` and
     `x[v] = 0`, violating `|x[v] - (1/2) max(0, 1/2)| = 1/4 > 5 * (1/100)`.
   * **Repair**: `Papers.arxiv_2106_00718.halfGadget_sound` proves
     `|xv - (1 / 2) * min x₁ (1 / 2)| ≤ 4 * ε`, and `halfGadget_sound_of_le` specializes it to
     `|xv - (1 / 2) * x₁| ≤ 5 * ε` when `x₁ ≤ 1 / 2 + ε`.
3. **Theorem 5.4 — `U(s) = max {1, s}` vs. `U(s) = min {1, s}` typo (`main.tex:890`)**: The
   statement of Theorem 5.4 prints `U(s) = max {1, s}` instead of the capped valuation
   `U(s) = min {1, s}` used in the dominance argument (`main.tex:893-895`). Under `max {1, s}` with
   `0 < p < 1`, utility grows unboundedly as `(1 - p) s → +∞`, so no finite nonempty digraph admits
   a pure Nash equilibrium.
   * **Counterexample**: `Papers.arxiv_2106_00718.counterexample_bestShot_max_typo` proves
     non-existence of pure Nash equilibria on every finite nonempty digraph for `U(s) = max {1, s}`
     and `0 < p < 1`.
   * **Repair**: Under the intended valuation `U(s) = min {1, s}`,
     `isDivisibleBestShotPureNE_zero_or_one`, `bestShot_gt_one_strictly_dominated`,
     `bestShot_Ioo_weakly_dominated_by_binary`, and
     `gcircuitSearch_searchReducible_divisibleBestShotBinarySearch` formalize the full Section 5.2
     characterization and reduction.

## Implementation Notes

* **Table 1 `G_∨` entry (`main.tex:723`)**: Table 1 prints `1 ± ε` for the `OR` gate, while the
  construction and proof in Appendix A.2 (`main.tex:1488`) produce `1/2 ± 3ε` (matching the
  `[0, 1/2]` scaling of generalized circuits); `orGadget_sound` formalizes the Appendix A.2 proof.
* **Section 5.1 parameter guards**: Lemma 5.2 (`symmetrizeBimatrix_wsne_to_winLose`) makes explicit
  the natural regime `n ≥ 1` and `0 ≤ ε < 1 / (2 n)` needed for the mass lower bound `≥ 1 / (4 n)`,
  and Lemma 5.3 (`divisibleSumPureNE_to_symBimatrix_wsne`) makes explicit `m ≥ 2` and
  `(m + 1) ε ≤ 1 / 3` (which holds automatically in Theorem 5.1).
* **Section 6 rounding & DP details**:
  * In Lemma 6.3 eq. (8) (`main.tex:977`), substituting the upper bound `μ ≤ 2` into
    `2 exp(-ε² / (2 δ μ))` gives `2 exp(-ε² / (4 δ))` rather than `2 exp(-ε / (4 δ))`; accordingly
    `exists_discretized_thresholdEq_chernoff` uses `δ = 1 / K ≤ ε² / (32 log n)` (and
    `ε² / (128 log n)` for divisible summation in Theorem 6.5), which still yields the
    `poly(n) · (1 / ε)^{O(w)}` PTAS bound whenever `w = O(log n / log log n)`
    (`log_pow_le_poly_of_treewidth_bound`).
  * In Lemma 6.4 (`main.tex:992-993, 1061-1070`), the standard nice-tree terminology for
    `Introduce` (`insert v`) and `Forget` (`erase v`) is restored to match
    `SimpleGraph.NiceTree`, and the `Forget` transition updates the capped forgotten-in-neighbor
    accumulator `c'_u = min(c_u + s_v, K)` for every remaining bag vertex `u` with `(v, u) ∈ E`
    while checking `v` against the `1/2 ± ε` thresholds.
