# Lean 4 Formalization of arXiv:2107.11623

## Source & Attribution

- **Title**: *On relating one-way classical and quantum communication complexities*
- **Author(s)**: Naresh Goud Boddu, Rahul Jain, Han-Hsuan Lin
- **Copyright**: Copyright © 2021–2023 Naresh Goud Boddu, Rahul Jain, Han-Hsuan Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11623 (`arXiv:2107.11623`, Quantum 2023 accepted source `oneway-rebuttal-fixed.tex`, accepted 2023-04-30); DOI: https://doi.org/10.22331/q-2023-05-22-1010; Quantum 7, 1010 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all compiled definitions, preliminary facts, and main theorems of Boddu,
Jain, and Lin, *On relating one-way classical and quantum communication complexities*
(`arXiv:2107.11623`, compiled source `oneway-rebuttal-fixed.tex`), relating one-way classical and
quantum communication complexity under both product distributions (Theorem 1, via Pretty Good
Measurement optimality and Jain–Radhakrishnan–Sen message compression) and non-product
distributions with bounded column sparsity (Theorem 2, via purification, Naimark dilation,
subspace-truncated projectors, classical shadow trace estimation, and JRS compression).

All reusable textbook-level quantum information theory and one-way communication complexity
results are formalized in six new `PaperLib` leaves, with 1:1 recalls and the two headline
theorems in `Papers.arxiv_2107_11623`.

## Module Structure

### Reusable `PaperLib` Modules

| Module | Contents |
| --- | --- |
| `PaperLib.InformationTheory.Quantum.PauliGroup` | Multi-qubit Pauli group, symplectic inner product, commutation and product identities, stabilizer state projections, and Pauli trace orthogonality. |
| `PaperLib.InformationTheory.Quantum.MaxInformation` | Classical–quantum states, CPTP Kraus channels, `D_max`, `I_max`, Naimark dilation, Berta–Christandl–Renner dimension bound, product-marginal bound, projector Frobenius-rank identity. |
| `PaperLib.InformationTheory.Quantum.PrettyGoodMeasurement` | Ensemble guessing probability, completed PGM POVM, Renes (2017) PGM optimality bound `x² + (1-x)²/(d-1)`, fiber-splitting identity. |
| `PaperLib.InformationTheory.Quantum.StabilizerDesign` | Symplectic Lagrangian subspace counting, stabilizer states and POVM, exact stabilizer 2- and 3-design trace formulas. |
| `PaperLib.InformationTheory.Quantum.ClassicalShadow` | Random stabilizer measurement, single-shot unbiasedness and variance bound (`≤ 3 ‖A‖_F²`), median-of-means trace estimation, support-size bound. |
| `PaperLib.Computability.CommunicationComplexity.OneWay` | One-way deterministic, public-coin, unassisted quantum, and entanglement-assisted quantum protocols, distributional and worst-case-`y` complexities, classical Yao minimax, JRS message compression. |

### Paper Modules (`Papers/arxiv_2107_11623/`)

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2107_11623.Preliminaries` | 1:1 recalls of Section 2 Definitions 1–14 and Facts 1–11 (including `columnSparsity`, `IsMarkovChain`, `fact9_markov_inequality`). |
| `Papers.arxiv_2107_11623.ProductDistribution` | Theorem 1 (`theorem1_entangled_product`, `theorem1_unassisted_product`, `theorem1_entangled_worstY`, `theorem1_unassisted_worstY`) and `theorem1_nonvacuous`. |
| `Papers.arxiv_2107_11623.NonProductDistribution` | Canonical purification, Naimark reduction, subspace-truncated projectors, Theorem 2 (`theorem2_nonproduct_explicit` with `C = 1000`, `theorem2_nonproduct`), and `theorem2_nonvacuous`. |
| `Papers.arxiv_2107_11623` | Top-level export module. |

## Statement Mapping (Compiled Source `oneway-rebuttal-fixed.tex`)

| Paper Item | Source Location | Lean Declaration |
| --- | --- | --- |
| Definition 1 (`def:infoquant`: `‖A‖_F²`, `Δ(ρ, σ)`) | `oneway-rebuttal-fixed.tex:349` | `Papers.arxiv_2107_11623.frobeniusNormSq`, `traceDistance` |
| Definition 2 (`def:entropy`) | `oneway-rebuttal-fixed.tex:372` | `Papers.arxiv_2107_11623.vonNeumannEntropy` |
| Definition 3 (`def:relentropy`) | `oneway-rebuttal-fixed.tex:378` | `Papers.arxiv_2107_11623.relativeEntropy` |
| Definition 4 (`D_max`) | `oneway-rebuttal-fixed.tex:384` | `Papers.arxiv_2107_11623.maxRelativeEntropy` |
| Definition 5 (`def:maxinfo`) | `oneway-rebuttal-fixed.tex:388` | `Papers.arxiv_2107_11623.maxInformation` |
| Definition 6 (`def:mutinfo`) | `oneway-rebuttal-fixed.tex:392` | `Papers.arxiv_2107_11623.quantumMutualInformation`, `classicalCondMutualInfo` |
| Fact 1 (`rhoablessthanrhoaidentity`) | `oneway-rebuttal-fixed.tex:406` | `fact1_cq_le_id_tensor_marginal`, `fact1_cq_le_marginal_tensor_id` |
| Fact 2 (`fact:mono`) | `oneway-rebuttal-fixed.tex:431` | `fact2_imax_monotonicity`, `fact2_imax_le_log_dim` |
| Fact 3 (`fact:naimark`) | `oneway-rebuttal-fixed.tex:454` | `fact3_naimark_dilation` |
| Fact 4 (`fact:imax-dim-bound`) | `oneway-rebuttal-fixed.tex:459` | `fact4_imax_le_two_log_min` |
| Fact 5 (`fact:boundnew`) | `oneway-rebuttal-fixed.tex:463` | `fact5_imax_product_marginal` |
| Definition 7 (`def:ProjHilbert`) | `oneway-rebuttal-fixed.tex:500` | `hilbertProjector` |
| Definition 8 (guessing probability) | `oneway-rebuttal-fixed.tex:505` | `guessingProb`, `optGuessingProb` |
| Definition 9 (PGM) | `oneway-rebuttal-fixed.tex:509` | `pgmPOVM`, `pgmGuessingProb` |
| Fact 6 (`thm:pgm-opt`) | `oneway-rebuttal-fixed.tex:532` | `fact6_pgm_optimality` |
| Definitions 10–11 (`R¹`, `R^{1,μ}`, `R^{1,μ_X}`) | `oneway-rebuttal-fixed.tex:575,584` | `R1`, `R1_dist`, `R1_worstY` |
| Definition 12 (`Q¹`, `Q^{1,*}`, distributional) | `oneway-rebuttal-fixed.tex:601` | `Q1`, `Q1_dist`, `Q1_worstY`, `Q1_star`, `Q1_star_dist`, `Q1_star_worstY` |
| Fact 7 (`yaofact1`) | `oneway-rebuttal-fixed.tex:609` | `fact7_yao_classical`, `fact7_yao_quantum_star_ge` |
| Definition 13 (`def:sparsity`) | `oneway-rebuttal-fixed.tex:615` | `columnSparsity` |
| Definition 14 (`def:mc`) | `oneway-rebuttal-fixed.tex:645` | `IsMarkovChain` |
| Fact 8 (`fact:compress`) | `oneway-rebuttal-fixed.tex:650` | `fact8_jrs_message_compression` |
| Fact 9 (`fact:markov`) | `oneway-rebuttal-fixed.tex:681` | `fact9_markov_inequality` |
| Fact 10 (`factprojfrobrank`) | `oneway-rebuttal-fixed.tex:697` | `fact10_projector_frobenius_sq_eq_rank` |
| Fact 11 (`hk_trace`) | `oneway-rebuttal-fixed.tex:750` | `fact11_classical_shadow` |
| Theorem 1 (`intro:thm1`) | `oneway-rebuttal-fixed.tex:196,810` | `theorem1_entangled_product`, `theorem1_unassisted_product`, `theorem1_entangled_worstY`, `theorem1_unassisted_worstY` |
| Theorem 2 (`intro:thm2`) | `oneway-rebuttal-fixed.tex:206,929` | `theorem2_nonproduct_explicit`, `theorem2_nonproduct` |

## Formalization Notes

- **Compiled vs. suppressed source text**: `oneway-rebuttal-fixed.tex` defines `\newcommand{\suppress}[1]{}` (line 93); all `\suppress{...}` and `\begin{comment}...\end{comment}` blocks are excluded from compilation and are not part of the published paper.
- **Alphabet-size condition in Theorem 1**: The Renes (2017) PGM bound $g(x) = x^2 + (1-x)^2/(d-1)$ requires $d = |Z| \ge 2$ so that $d - 1 > 0$. This standard non-trivial alphabet hypothesis is made explicit in Theorem 1 and Fact 6 (`hd : 2 ≤ Fintype.card Z`).
- **Domain totality in Theorem 1**: Consistent with Footnote 1 of the paper ("a partial function under a product $\mu$ is basically the same as a total function") and the proof in Section 3, Theorem 1 assumes that $f(x, y)$ is defined on the relevant support (`∀ x ∈ μX.support, ∀ y ∈ μY.support, (f x y).isSome` for product $\mu$, and `∀ x ∈ μX.support, ∀ y, (f x y).isSome` for worst-case-$y$).
- **Yao's minimax principle (Fact 7)**: `fact7_yao_classical` establishes the exact equality $\mathsf{R}^1_\varepsilon(f) = \sup_\mu \mathsf{R}^{1,\mu}_\varepsilon(f)$ via finite-game minimax on deterministic protocols. For the entanglement-assisted quantum model, `fact7_yao_quantum_star_ge` establishes the averaging direction $\sup_\mu \mathsf{Q}^{1,\mu,*}_\varepsilon(f) \le \mathsf{Q}^{1,*}_\varepsilon(f)$ (the paper cites `[Yao77]`, which covers the classical model; exact closure of finite-dimensional entanglement-assisted correlations with unbounded ancilla dimension is subtle and not needed for Theorems 1 or 2).
- **Explicit constant in Theorem 2**: `theorem2_nonproduct_explicit` proves the bound with explicit universal constant $C = 1000$ uniformly for all `a : ℕ` (including the edge cases `a = 0` and `columnSparsity f = 0`), directly establishing the paper's $O(\cdot)$ bound. `theorem2_nonproduct` is a direct alias with the identical explicit $C = 1000$ signature (rather than wrapping $C$ in an existential quantifier).
- **Logarithm base in unused Definitions 3 and 6**: While the paper states that logarithms are base 2, the auxiliary definitions `relativeEntropy` (Definition 3) and `quantumMutualInformation` (Definition 6) are defined in nats (natural logarithms) rather than base-2 logarithms. Neither declaration is used in the proofs of Theorems 1 or 2 (which use base-2 logarithms in `maxRelativeEntropy`, `maxInformation`, and communication costs).
- **Integer-$k$ domination in Fact 8**: `fact8_jrs_message_compression` is stated using an integer domination parameter $k \in \mathbb{N}$ (i.e., $P(x, y) \le 2^k P_X(x) Q_Y(y)$), which matches the integer bit/qubit bounds ($2a$, $a$, and $Tn$) used in Theorems 1 and 2.
- **Classical shadow support-size bound in Fact 11**: `Preliminaries.fact11_classical_shadow` recalls the median-of-means trace-estimation accuracy guarantee of Fact 11, while the companion support-size bound $\log |\operatorname{supp}(S)| \le O(T n^2)$ is formalized in `PaperLib.InformationTheory.Quantum.ClassicalShadow` rather than bundled into `Preliminaries.fact11_classical_shadow`.
