# Optimal Construction of Hierarchical Overlap Graphs (`arXiv:2102.02873`)

This package formalizes Shahbaz Khan, *"Optimal Construction of Hierarchical Overlap Graphs"*
(`arXiv:2102.02873`) in Lean 4, including both the mathematical theory of Hierarchical Overlap
Graphs (HOGs) and a fully certified, uniform, width-blind, rand-free standard-basis Word-RAM
construction achieving optimal $O(\|P\|)$ time and space from the Aho–Corasick trie for arbitrary
alphabets.

## Summary of Formalized Results

| Source (`main.tex`) | Mathematical Statement | Lean Declaration(s) |
| --- | --- | --- |
| Def. 1 (`main.tex:102-112`) | Hierarchical Overlap Graph $\mathcal{H}(P)$, Extended HOG $\mathcal{E}(P)$, Aho–Corasick trie $\mathcal{A}(P)$, and bridge to `Cslib.Algorithms.Lean.AhoCorasick` | `OverlapGraph`, `HOG`, `EHOG`, `ACTrie`, `mem_acVertices_iff`, `isSuffixLink_acVertices_iff` |
| Lemma 1 (`main.tex:126-132`) | Characterization of $v = \mathrm{ov}(p_i, p_j)$ in $\mathcal{A}(P)$ and $\mathcal{E}(P)$ as lowest ancestor overlap | `eq_longestOverlap_iff_ac`, `eq_longestOverlap_iff_ehog` |
| Size bound (`main.tex:111, 200`) | $|\mathcal{A}(P)| \le \|P\| + 1$ and $\sum_v |\mathcal{L}_v| \le \|P\|$ | `card_acNodeFinset_le`, `ACTrieRep.Valid.numStates_le`, `sum_length_suffixLists_le` |
| Alg. 1 & Thm. 2 (`main.tex:162-205`) | Computing all suffix lists $\mathcal{L}_v$ and contracting any marked vertex set $\epsilon \in V \subseteq V(\mathcal{A})$ in $O(\|P\|)$ time and space | `suffixListValid_computeSuffixLists`, `isTreeEdge_iff_contractParent`, `isSuffixLink_iff_contractFail`, `thm_mainHOG_wordRAM` |
| Stage 1 (`main.tex:218-228`) | Single-leaf marking of all $\mathrm{ov}(\cdot, v)$ in $O(\|P\|)$ steps | `markSingleLeafTable_spec` |
| Stage 2, Alg. 2 (`main.tex:229-283`) | All-pairs marking `markHQuad` in $O(\|P\| + n^2)$ operations | `markHQuad_correct_and_quad` |
| Stage 3, Alg. 3 (`main.tex:287-362`) | Repaired linear-time marking `markHOpt` ($\le 2\|P\|$ pushes/pops on $\mathcal{S}$, $\le 6\|P\| + 2$ steps) and pure end-to-end HOG construction | `markHOpt_correct_and_linear`, `buildHOGFromTrie_eq_HOG` |
| Thm. 1 (`main.tex:83-86, 361`) | Uniform, width-blind, rand-free standard-basis Word-RAM construction of $\mathcal{H}(P)$ in $O(\|P\|)$ instructions and $O(\|P\|)$ words at width $w = O(\log \|P\|)$ | `thm_HOG_wordRAM`, `thm_HOG_wordRAM_fig1_witness` |
| Fig. 1 (`main.tex:114-121`) | Worked example $P = \{\texttt{aabaa}, \texttt{aadbd}, \texttt{dbdaa}\}$ | `fig1Patterns`, `fig1Trie_valid`, `fig1_hog_internal_iff`, `fig1_ehog_internal_iff`, `fig1_valid_and_hog_witness` |

All declarations live under `namespace Papers.arxiv_2102_02873` and are re-exported from
`Papers/arxiv_2102_02873.lean`.

## Module Structure

- `Papers/arxiv_2102_02873/Defs.lean`: Core definitions (`OverlapGraph`, `HOG`, `EHOG`, `ACTrie`),
  alignment with `Cslib.Algorithms.Lean.AhoCorasick`, Lemma 1, trie size bound, and Figure 1
  overlap classifications.
- `Papers/arxiv_2102_02873/TrieModel.lean`: Finite Aho–Corasick trie representation (`ACTrieRep`),
  explicit construction `ACTrieRep.ofPatterns`, suffix-list specification and bound, Stage 1
  single-leaf marking, explicit DFS Euler tour, and prefix/failure-tree contraction recurrences.
- `Papers/arxiv_2102_02873/MarkH.lean`: Functional verification of Stage 2 (`markHQuad`), repaired
  Stage 3 (`markHOpt`), and complete pure HOG construction (`buildHOGFromTrie_eq_HOG`).
- `Papers/arxiv_2102_02873/Counterexamples.lean`: Explicit verified tries for Figure 1 and
  $\{\texttt{aa}, \texttt{aab}, \texttt{caa}\}$, plus formal counterexamples documenting the two
  pseudocode clarifications in the notes below.
- `Papers/arxiv_2102_02873/WordRAMLayout.lean`: Alphabet-independent Word-RAM input serialization
  `encodeTrie`, contiguous $O(\|P\|)$-word workspace layout, `decodeHOG`, linked-list
  representations, compositional loop combinator `BoundedWhilePrefix`, and tree inversion
  `buildRevAdjProg`.
- `Papers/arxiv_2102_02873/WordRAMBuildL.lean`: Certified Word-RAM suffix-list builder
  `buildLListsProg`.
- `Papers/arxiv_2102_02873/WordRAMContract.lean`: Certified generic rooted-tree DFS contraction
  `contractTreeProg` used for both tree edges $E_1$ and suffix links $E_2$.
- `Papers/arxiv_2102_02873/WordRAMMarkHSteps.lean`, `WordRAMMarkHPop.lean`, `WordRAMMarkH.lean`:
  Certified Word-RAM realization of repaired Algorithm 3 (`markHOptProg`) using arena-allocated
  stacks $S_x$ and candidate list $\mathcal{S}$.
- `Papers/arxiv_2102_02873/WordRAMMain.lean`: Top-level standard-basis Word-RAM theorems
  `thm_mainHOG_wordRAM`, `thm_HOG_wordRAM`, and concrete witness `thm_HOG_wordRAM_fig1_witness`.

## Upstream Libraries Used

- **CSLib**: `Cslib.Algorithms.Lean.AhoCorasick` (`IsNode`, `failure`, `failure_nil`,
  `eq_failure_iff`, `length_failure_lt`, `isSuffix_failure`) for the canonical Aho–Corasick trie
  and failure-link semantics.
- **cslib-frontier**: `CslibFrontier.Computability.WordRAM.*` (`Program .standard r`, `Runs`,
  `Fits`, `InputFits`, `Realizes`, `stripRand`, `exists_standard_basis_init_program_state_from_words`,
  `boundedWhile`, `iterate`, `Memory.Prog`, `word_enc_structure`, and the `realize` tactic).
- **Mathlib**: `Mathlib.Data.List.Infix`, `Mathlib.Data.Finset.*`, `Mathlib.Data.Nat.*`.

## Formalization Notes

During formalization of `arXiv:2102.02873`, we identified and documented four subtle points in the
source pseudocode, exposition, and Word-RAM interface, resolving each cleanly without weakening the
main theorems:

1. **Empty-stack guard when draining $\mathcal{S}$ in Algorithm 3 (`main.tex:324-340, 358`):**
   When exiting an internal node $v$, Algorithm 3 pops $v$ from each $S_x$ ($x \in \mathcal{L}_v$)
   without removing $x$ from $\mathcal{S}$ when $S_x$ becomes empty. Even on the paper's own
   prefix-free, uniform-length Figure 1 input $P = \{\texttt{aabaa}, \texttt{aadbd}, \texttt{dbdaa}\}$,
   the DFS reaches leaf $\texttt{dbdaa}$ with an empty stack $S_x = []$ still present in
   $\mathcal{S}$, so the prose invariant at `main.tex:358` (*"we maintain a list $\mathcal{S}$ of
   non-empty stacks whose tops are not marked"*) does not hold literally and `Top of S_x` at
   `main.tex:334` is undefined without an empty-stack check. We formalize this counterexample on
   standard Lean axioms in `literalAlg3_empty_stack_in_calS_counterexample`. Guarding the drain
   step (`optDrainStep` and `drainCalSStep`) by checking `S_x ≠ []` before marking `Top(S_x)` (while
   still clearing `inS[x]`) restores full correctness and the $O(\|P\|)$ bound.
2. **Non-prefix-free inputs (`main.tex:97, 111, 174, 264, 332`):**
   Although Section 2 states only that $P$ is a finite set of nonempty strings (`main.tex:97`),
   the prose and pseudocode treat all strings of $P$ as leaves of $\mathcal{A}(P)$ (`main.tex:111,
   174, 264, 332`). When one string in $P$ is a proper prefix of another, it corresponds to an
   internal node of $\mathcal{A}(P)$, so tracing suffix paths and draining $\mathcal{S}$ only at
   leaves misses genuine longest overlaps. We formalize this in
   `leafOnly_misses_overlap_nonPrefixFree_counterexample` on $P = \{\texttt{aa}, \texttt{aab},
   \texttt{caa}\}$, where $\texttt{a} = \mathrm{ov}(\texttt{caa}, \texttt{aa}) \in V(\mathcal{H})$
   is missed by leaf-only execution. Our formalized algorithms (`computeSuffixLists`, `markHQuad`,
   `markHOpt`, `buildLListsProg`, and `markHOptProg`) instead trace suffix paths from every pattern
   node (`T.isPat u = true`) and drain $\mathcal{S}$ on entering any pattern node *before* pushing
   that node onto stacks $S_x$ ($x \in \mathcal{L}_v$), handling arbitrary nonempty string sets
   without requiring prefix-freeness.
3. **Minor typographical slip in Figure 1 prose (`main.tex:114`):**
   The parenthetical list of internal nodes of $\mathcal{E}(\{\texttt{aabaa}, \texttt{aadbd},
   \texttt{dbdaa}\})$ at `main.tex:114` writes $\{a, aa, db, dbd\}$ with `db` in
   place of `d`; `"db"` is not a suffix of any string in $P$, whereas `"d"` is an overlap of
   `("aadbd", "dbdaa")`. We verify the exact internal-node set $\{a, aa, d, dbd\}$ in
   `fig1_ehog_internal_iff` and `fig1_db_not_mem_ehog`.
4. **Input convention for Word-RAM alphabet independence (`main.tex:83-86, 152-160`):**
   Matching the paper's architecture (which builds $\mathcal{H}(P)$ from the Aho–Corasick trie
   $\mathcal{A}(P)$ without touching alphabet symbols), `thm_mainHOG_wordRAM` and `thm_HOG_wordRAM`
   take the verified Aho–Corasick trie `ACTrieRep α` serialized as integer parent, failure-link,
   and pattern-indicator arrays (`encodeTrie T (totalLen P)`), yielding an alphabet-independent
   $O(\|P\|)$-time and $O(\|P\|)$-space Word-RAM construction over arbitrary `[DecidableEq α]`.

## Source & Attribution

- **Title**: *Optimal Construction of Hierarchical Overlap Graphs*
- **Author(s)**: Shahbaz Khan
- **Copyright**: Copyright © 2021 Shahbaz Khan
- **Source**: https://arxiv.org/abs/2102.02873v1 (`arXiv:2102.02873`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
