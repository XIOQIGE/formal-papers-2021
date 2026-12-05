# Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines

Lean 4 (`v4.36.0`) formalization of Alberto Larrauri and Roderick Bloem, *"Minimization and
Synthesis of the Tail in Sequential Compositions of Mealy Machines"* (`arXiv:2105.10292v1`), proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s
and zero external axioms or megatheorems.

All compiled definitions, observations, lemmas, propositions, theorems, complexity reductions
(including an unconditional fixed-alphabet proof of Pfleeger's 1973 NP-hardness result from
`Cslib.Complexity.ThreeColoring_npHard`), SAT/Horn-SAT encodings, and Appendix A–G constructions
are formalized under `namespace Papers.arxiv_2105_10292`. As documented in
[Formalization Notes](#formalization-notes), the literal product-size exponent in Theorem 3
(`main.tex:1182`) is refuted by `not_exp_lower_bound_in_product_size` and sharply repaired in
`tail_synthesis_exponential_lower_bound` to an exponential lower bound in $|S_{H_n}| + |S_{M_n}|$.

## Source & Attribution

- **Title**: *Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines*
- **Author(s)**: Alberto Larrauri, Roderick Bloem
- **Copyright**: Copyright (c) 2021 Alberto Larrauri and Roderick Bloem
- **Source**: https://arxiv.org/abs/2105.10292 (`arXiv:2105.10292v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2105_10292.lean` — public umbrella re-exporting all submodules.
- `Papers/arxiv_2105_10292/Machines.lean` — Mealy machines (bridged to
  `Cslib.Automata.Transducer`), cascade composition $T \circ H$, replacements, $n$-replaceability,
  Observation 2, safety NFAs (bridged to `Mathlib.Computability.NFA`), image automaton
  $\mathrm{Im}(H)$, IS Mealy machines, observation machines (OMs), and restriction $T|_A$.
- `Papers/arxiv_2105_10292/Covering.lean` — compatibility $\sim$, Lemma 1, closed covers,
  structural and cardinality claims of Theorem 1 (without formalizing the asymptotic $O(|M||N|)$
  and $O(|M||F|)$ runtime bounds), clique lower bound, Appendix A Horn-SAT encoding (via
  `Cslib.Complexity.HornSAT`), and Appendix C closed-cover SAT encoding with clique symmetry
  breaking (via `Cslib.Logic.PL.CNF`).
- `Papers/arxiv_2105_10292/Synthesis.lean` — subset-construction upper bound
  $|S_T| \le (|S_M| + 1)^{|S_H|}$, Proposition 1 (feasibility characterization), and Proposition 2
  (universal solution OM `solutionOM` of size $\le |S_H| \cdot |S_M|$).
- `Papers/arxiv_2105_10292/LowerBound.lean` — Lemma 2 (`expSpecOM`), Lemma 3 (`splitHead` /
  `splitTarget`), Theorem 3 product-exponent disproof (`not_exp_lower_bound_in_product_size`), and
  Theorem 3 sharp repair (`tail_synthesis_exponential_lower_bound`).
- `Papers/arxiv_2105_10292/Complexity/Encoding.lean` — concrete fixed-alphabet bit-string
  encodings (`FinMealy`, `FinISMealy`, `TailReplaceInstance`, `ISMealyInstance`,
  `TailSynthesisInstance`) over `CslibFrontier` multi-tape Turing-machine encodings.
- `Papers/arxiv_2105_10292/Complexity/Reachability.lean` — polynomial-time BFS reachability,
  concrete cascade construction `finCascade`, Mealy equivalence checker `mealyEquivCheck`, and IS
  implementation checker `isImplCheck`.
- `Papers/arxiv_2105_10292/Complexity/NPAndP.lean` — Observation 1 (`TailNReplaceable ∈ NP`),
  `ISMealyNImplementable ∈ NP`, and Section 6.1 (`TailSynthesisFeasible ∈ P`).
- `Papers/arxiv_2105_10292/Complexity/Pfleeger.lean` — unconditional fixed-alphabet reduction from
  `Cslib.Complexity.ThreeColoring` proving Pfleeger's (1973) NP-hardness and NP-completeness of
  `ISMealyNImplementable kY kZ` for all `2 ≤ kY`, `3 ≤ kZ`.
- `Papers/arxiv_2105_10292/Complexity/Hardness.lean` — Theorem 2 reduction `isMealyToTailReplace`
  and alphabet-padding reduction `padTailReplace`, establishing NP-hardness and NP-completeness of
  `TailNReplaceable kX kY kZ` for all `2 ≤ kX`, `3 ≤ kY`, `4 ≤ kZ`.
- `Papers/arxiv_2105_10292/Feedback.lean` — Section 7 & Appendix G Moore-head feedback composition
  $T \odot H$, polynomial cascade reductions `feedbackMinHead` (minimization reduction) and
  `feedbackSynthHead` (synthesis reduction), and non-degenerate joint-hypothesis witnesses.

## Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2105_10292.*`) | Notes |
| :--- | :--- | :--- |
| Section 2 (`L205-303`): Mealy / IS Mealy machines, cascade $T \circ H$, safety NFA | `MealyMachine`, `MealyMachine.cascade`, `ISMealyMachine`, `SafetyNFA`, `MealyMachine.instCslibTransducer`, `SafetyNFA.toMathlibNFA` | Bridged to `Cslib.Automata.Transducer` and `Mathlib.Computability.NFA` |
| Section 3, Problems 1–4 (`L346-369`): Minimization, synthesis, $n$-replaceability, feasibility | `MealyMachine.IsReplacement`, `MealyMachine.IsNReplaceable`, `TailNReplaceable`, `TailSynthesisFeasiblePred`, `TailSynthesisFeasible` | Fixed-alphabet complexity instances in `Complexity/Encoding.lean` |
| Section 4 (`L372-435`): Observation Machines (OMs), degree, size, consistency | `ObservationMachine`, `ObservationMachine.IsConsistent`, `ObservationMachine.Implements`, `ObservationMachine.IsNImplementable`, `ObservationMachine.degree`, `ObservationMachine.size`, `ISMealyMachine.toOM` | Includes `ISMealyMachine.toOM_implements_iff` |
| Section 5, Observation 1 (`L446-453`): $n$-replaceability is in NP | `tailNReplaceable_mem_NP` | Fixed finite alphabets `Fin kX`, `Fin kY`, `Fin kZ` via `CslibFrontier` |
| Section 5, Observation 2 (`L455-462`): replacement iff agreement on $\mathrm{Out}(H)$ | `MealyMachine.isReplacement_iff_outLang` | Exact bi-implication |
| Section 5.1 (`L548-615`): image automaton $\mathrm{Im}(H)$ and restriction $T\rvert_A$ | `MealyMachine.imageNFA`, `MealyMachine.imageNFA_accepts`, `MealyMachine.restrict`, `MealyMachine.implements_restrict_imageNFA_iff_isReplacement`, `MealyMachine.isNReplaceable_iff_restrict_imageNFA` | Exact reduction from tail replacement to OM implementation |
| Section 5.1, Lemma 1 (`L726-734`): depth-$k$ incompatibility recursion | `ObservationMachine.incompatibleAtDepth_one_iff`, `ObservationMachine.incompatibleAtDepth_step` | Exact base and inductive characterizations |
| Section 5.1, Theorem 1 (`L756-809`; Appendix B, `L1397-1411`): closed-cover reduction & clique bound | `ObservationMachine.exists_closedCover_of_implements`, `ObservationMachine.exists_implements_of_closedCover`, `ObservationMachine.isNImplementable_iff_exists_closedCover`, `ObservationMachine.IsClosedCover.card_ge_of_clique` | Bidirectional structural and cardinality proof + clique lower bound; asymptotic $O(\|M\|\|N\|)$ and $O(\|M\|\|F\|)$ runtime bounds are not formalized |
| Appendix A (`L1363-1395`): Horn CNF for incompatibility | `ObservationMachine.incompatHornCNF`, `ObservationMachine.incompatHornCNF_isHorn`, `ObservationMachine.incompatHornCNF_leastModel_iff` | Verified via `Cslib.Complexity.HornSAT.isLeast_assignment` |
| Appendix C (`L1412-1449`): SAT encoding & clique symmetry breaking | `ObservationMachine.closedCoverCNF`, `ObservationMachine.closedCoverCNF_satisfiable_iff_isNImplementable`, `ObservationMachine.closedCoverCNFWithClique_satisfiable_iff` | Over `Cslib.Logic.PL.CNF` |
| Section 2 / Pfleeger (1973) (`L290-296, 886-889`): IS Mealy $n$-implementability is NP-complete | `isMealyNImplementable_mem_NP`, `polyTimeReducible_threeColoring_isMealy`, `isMealyNImplementable_npHard`, `isMealyNImplementable_npComplete` | Unconditional fixed-alphabet reduction from `ThreeColoring_npHard` (`2 ≤ kY`, `3 ≤ kZ`) |
| Section 5.2, Theorem 2 (`L877-933`): tail $n$-replaceability is NP-hard (and NP-complete) | `isMealyToTailReplace`, `polyTimeReducible_isMealy_tailReplace`, `padTailReplace`, `tailNReplaceable_npHard`, `tailNReplaceable_npComplete` | All fixed alphabets `2 ≤ kX`, `3 ≤ kY`, `4 ≤ kZ` |
| Section 6.1, Proposition 1 (`L1022-1031`; Appendix D, `L1451-1476`): synthesis feasibility & subset bound | `exists_tail_card_le_pow`, `exists_tail_iff_output_determined` | Explicit $(|S_M| + 1)^{|S_H|}$ bound |
| Section 6.1 (`L1032-1077`): feasibility is in P | `feasibleCheck`, `feasibleCheck_eq_true_iff`, `tailSynthesisFeasible_mem_P` | Polynomial-time product-graph reachability |
| Section 6.2, Proposition 2 (`L1078-1165`): universal solution OM | `solutionOM`, `card_reachableProd_le`, `solutionOM_isConsistent`, `solutionOM_definedWords`, `solutionOM_implements_iff` | Size $\le |S_H| \cdot |S_M|$ |
| Section 6.3, Lemma 2 (`L1204-1220`; Appendix E, `L1477-1521`): linear OMs with exponential implementations | `expSpecOM`, `expSpecOM_isConsistent`, `expSpecOM_degree`, `expSpecOM_size_le`, `expSpecOM_impl_card_ge`, `lemma_big_spec` | Degree $2$, $5m + 1$ states, size $\le 17m$, all implementations $\ge 2^m$ |
| Section 6.3, Lemma 3 (`L1223-1277`; Appendix F, `L1522-1582`): splitting an OM into $(H, M)$ | `splitHead`, `splitTarget`, `lemma_split` | State count $|S_N| + 1$, exact characterization of cascade solutions |
| Section 6.3, Theorem 3 (`L1173-1183`): exponential lower bound for tail synthesis | `not_exp_lower_bound_in_product_size` (disproof), `witness_not_exp_lower_bound_in_product_size` (witness), `tail_synthesis_exponential_lower_bound` (sharp repair) | Product exponent refuted; sharp $2^{\Omega(|S_{H_n}| + |S_{M_n}|)}$ repair proved (see [Formalization Notes](#formalization-notes)) |
| Section 7 & Appendix G (`L1293-1303, L1584-1616`): feedback composition $T \odot H$ reductions | `MooreMachine`, `feedbackCompose`, `feedbackMinHead`, `feedbackSynthHead`, `feedback_replacement_iff_cascade`, `feedback_nReplaceable_iff`, `feedback_synth_iff_cascade` | Polynomial reductions (`|S_H| · |S_T|` and `|S_H| · |S_M|` states) |

## Formalization Notes

- **Theorem 1 (Section 5.1, `main.tex:756-809`, `Papers/arxiv_2105_10292/Covering.lean`)**:
  `exists_closedCover_of_implements`, `exists_implements_of_closedCover`, and
  `isNImplementable_iff_exists_closedCover` formalize the structural and cardinality claims of
  Theorem 1 (that an implementation $N$ of $M$ induces a closed cover $F$ with $|F| \le |S_N|$, and
  conversely a closed cover $F$ induces an implementation $N$ with $|S_N| = |F|$), without
  formalizing the asymptotic $O(|M||N|)$ and $O(|M||F|)$ runtime complexity bounds.
- **Theorem 3 (Section 6.3, `main.tex:1173-1183`, `arXiv:2105.10292v1`)**: The literal
  statement of Theorem 3 asserts that there exist fixed finite alphabets $X, Y, Z$ and families
  $\{M_n\}_n, \{H_n\}_n$ of increasingly large feasible instances such that the size of the smallest
  solution $T_n$ to $T_n \circ H_n \equiv M_n$ grows exponentially in the *product*
  $|S_{M_n}| \cdot |S_{H_n}|$ (the text also writes $M_n$ from $X$ to $Y$ and $H_n$ from $X$ to $Z$,
  swapping the codomains relative to $T_n \circ H_n \equiv M_n$). However, by the subset
  construction underlying Proposition 1 (`exists_tail_card_le_pow`), every feasible instance
  $(H, M)$ admits a solution $T$ with $|S_T| \le (|S_M| + 1)^{|S_H|}$. Because
  $(k + 1) / c^k \to 0$ as $k \to \infty$ for any $c > 1$, for every base $c > 1$, constant
  $a > 0$, and family of feasible instances with $|S_{M_n}| \to \infty$, we eventually have
  $(|S_{M_n}| + 1)^{|S_{H_n}|} < a \cdot c^{|S_{M_n}| \cdot |S_{H_n}|}$.
  - **Disproof**: `Papers.arxiv_2105_10292.not_exp_lower_bound_in_product_size` proves under
    standard Lean axioms that no feasible family with $|S_{M_n}| \to \infty$ can satisfy a lower
    bound of the form $a \cdot c^{|S_{M_n}| \cdot |S_{H_n}|} \le |S_{T_n}|$ for any $c > 1, a > 0$.
  - **Standing-hypothesis witness**: `Papers.arxiv_2105_10292.witness_not_exp_lower_bound_in_product_size`
    exhibits an explicit family of feasible binary instances satisfying all hypotheses of the
    disproof.
  - **Sharp repair**: `Papers.arxiv_2105_10292.tail_synthesis_exponential_lower_bound` combines
    Lemma 2 and Lemma 3 to establish the optimal exponential lower bound in the *sum* of machine
    sizes $|S_{H_n}| + |S_{M_n}|$ (specifically $2^{-2/5} \cdot (2^{1/10})^{|S_{H_n}| + |S_{M_n}|}
    \le |S_{T_n}|$, which also gives $2^{\Omega(\sqrt{|S_{M_n}| \cdot |S_{H_n}|})}$ since
    $|S_{H_n}| = |S_{M_n}| = 5(n + 2) + 2$).

## Design & Modeling Notes

- **Fixed alphabets for computational complexity**: Following the paper's convention
  (`main.tex:264, 302`), computational complexity statements (`Observation 1`, `Theorem 2`,
  `Section 6.1`, and `Pfleeger (1973)`) are formalized over fixed finite alphabets `Fin kX`,
  `Fin kY`, `Fin kZ` using `CslibFrontier` multi-tape Turing-machine encodings (`encFinMealy`,
  `encFinISMealy`, unary state tables, and binary state-count bounds `encNat`).
- **Lemma 2 realization**: `expSpecOM m` uses the 3-letter alphabet `Option Bool` (`some false`,
  `some true`, and separator `none`) to realize the bit-recall specification with $5m + 1$ states,
  degree $2$, size $\le 17m$, and exact $2^m$ implementation lower bound, directly proving Lemma 2
  (`lemma_big_spec`) as stated for fixed finite alphabets $Y, Z$.
