# On Coding for an Abstracted Nanopore Channel for DNA Storage

Formalization of **On Coding for an Abstracted Nanopore Channel for DNA Storage** by Reyna Hulett,
Shubham Chandak, and Mary Wootters (`arXiv:2102.01839v1`).

## Formalization Notes

1. **Theorem 6 preprocessing bound (`writeup.tex:395, 414`, `arXiv:2102.01839v1`)**:
   In the proof of Theorem 6 (`writeup.tex:410, 414`), the block length is chosen as
   $\ell = \Theta_f(1/\epsilon)$ (specifically $\ell \ge \max(\ell_0, (C_f (k - 1) - \log_2 C)/\epsilon)$),
   and the total preprocessing time $O(\ell \cdot 4^\ell)$ for enumerating all $4^\ell$ DNA strands
   of length $\ell$ is rewritten as $O(\frac{1}{\epsilon} \cdot 4^{1/\epsilon})$ with $O(\cdot)$
   hiding constants that depend only on $f$. Because the $f$-dependent factor
   $c_f = C_f (k - 1)$ sits in the exponent of $4^\ell$, the multiplicative factor hidden in
   $O(\cdot)$ cannot absorb $4^{(c_f - 1)/\epsilon}$ as $\epsilon \to 0^+$ whenever $c_f > 1$.

   - **Counterexample**: For the balanced mapping
     `f = Papers.arxiv_2102_01839.bestCaseMapGeFour 2 4` ($k = 2$, $b = 4$, $C_f = 2$,
     non-vacuity proved in `Papers.arxiv_2102_01839.isBalanced_bestCaseMapGeFour_two_four`),
     every block length $\ell \ge 2$ achieving block rate $C_f(\ell) \ge C_f - \epsilon$ must
     satisfy $\ell \ge 2/\epsilon$ (`Papers.arxiv_2102_01839.block_len_ge_two_div_eps_of_bestCaseMapGeFour`).
     Consequently, both $\ell \cdot 4^\ell$ and the tracked preprocessing evaluation count
     `(buildBlockTable f hkl).windowEvals = (ℓ - 1) * 4^ℓ` grow at least as
     $\Omega((1/\epsilon) \cdot 4^{2/\epsilon})$ and are not bounded by any constant multiple of
     $(1/\epsilon) \cdot 4^{1/\epsilon}$ over $\epsilon \in (0, 1]$
     (`Papers.arxiv_2102_01839.block_preprocessing_not_bigO_four_pow_inv_eps`).
   - **Formalization**: Choosing $\ell = \max(k, \lceil c_f / \epsilon \rceil)$ with $c_f = C_f (k - 1)$
     yields a computable block coding scheme achieving rate $C_f(\ell) \ge C_f - \epsilon$, linear
     encoding and decoding time, and sharp preprocessing bound
     $O_f((1/\epsilon) \cdot 4^{c_f / \epsilon})$ — explicitly at most
     $(k + c_f + 1) \cdot 4^{k + 1} \cdot (1/\epsilon) \cdot 4^{c_f / \epsilon}$ for $\epsilon \le 1$
     (`Papers.arxiv_2102_01839.exists_block_coding_scheme`). Whenever $c_f \le 1$ (for instance
     $k = 2, C_f \le 1$, including the worked example $k = 2, b = 2$), this specializes to
     $O_f((1/\epsilon) \cdot 4^{1/\epsilon})$
     (`Papers.arxiv_2102_01839.block_preprocessing_le_four_pow_inv_eps_of_le_one`).

## Source & Attribution

- **Title**: *On Coding for an Abstracted Nanopore Channel for DNA Storage*
- **Author(s)**: Reyna Hulett, Shubham Chandak, Mary Wootters
- **Copyright**: Copyright © 2021 Reyna Hulett, Shubham Chandak, Mary Wootters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01839 (`arXiv:2102.01839v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lemmas, theorems, and worked analytical examples from Sections 2–5 of
`arXiv:2102.01839v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). For Theorem 6 (Section 5.1), the sharp block-encoding preprocessing bound
$O_f((1/\epsilon) \cdot 4^{c_f / \epsilon})$ with $c_f = C_f (k - 1)$ is proved together with a
counterexample showing that the literal $O_f((1/\epsilon) \cdot 4^{1/\epsilon})$ bound fails when
$c_f > 1$ (see [Formalization Notes](#formalization-notes)). In Figure 3 (Section 4), the analytical bounds from Figure 2 and the
exact boundary regimes $b = 1$ ($C_f = 0$) and $b = 4^k$ ($C_f = 2$ for balanced mappings) are
proved; the numeric exhaustive-enumeration plot coordinates in Figure 3 for $k = 2, b \in \{2, 4, 8\}$
are empirical plot points and not theorem claims.

## Module Structure

- `Papers/arxiv_2102_01839.lean`: Top-level umbrella module.
- `Papers/arxiv_2102_01839/Defs.lean`: Section 2 — DNA nucleotide alphabet `DNABase`, `KMer`,
  `Strand`, `Readout`, abstract nanopore channel `feval` / `fevalOfLen` (Definition 1), achievable
  readout sets `achievableReadouts` / `achievableReadoutsOfLen` and counts `readoutCount`,
  submultiplicativity and Fekete convergence of channel capacity `capacity` (Definition 2, equation
  (1)), injective communication observation (`card_image_feval_eq_of_injOn`), and balanced mappings
  (`IsBalanced`).
- `Papers/arxiv_2102_01839/ComputeCapacity.lean`: Section 3 — Nondeterministic automaton
  `nanoporeNFA` on `{A,C,G,T}^{k-1}`, subset-construction deterministic automaton `nanoporeDFA`,
  Lemma 1 (Transfer Matrix Method minor identity `transferMatrixMethod_generatingFunction`, proved
  via the Neumann series on `|z| * |Σ| < 1`), state count `2^{4^{k-1}}` (`card_nanoporeDFA_states`),
  and Lemma 3 (`capacity_eq_logb_iff_every_readout_achievable` /
  `capacity_eq_logb_iff_of_two_or_four` / `capacity_eq_logb_iff_nanoporeNFA_accepts_eq_top`).
- `Papers/arxiv_2102_01839/Algorithm1.lean`: Section 3 — Algorithm 1 (`algorithm1TransferMatrix`,
  `algorithm1ReducedNum`, `algorithm1ReducedDenom`, `algorithm1Root`, `algorithm1Output`), generating
  series radius of convergence (`smallestPosSingularity_eq`), and Theorem 2
  (`algorithm1Output_eq_capacity`, `algorithm1Root_eq_smallestPosSingularity`,
  `tendsto_dfaAcceptedCount_nanoporeDFA_algorithm1Output`).
- `Papers/arxiv_2102_01839/CapacityBounds.lean`: Section 4 — Lemma 5 best-case capacity
  $\max_f C_f = \min(\log_2 b, 2)$ (`capacity_le_min_logb_two`, `exists_capacity_eq_min_logb_two`,
  `iSup_capacity_eq_min_logb_two`, `iSup_balanced_capacity_eq_min_logb_two`), worst-case lower bound
  $\min_f C_f \ge (\log_2 b)/k$ (`logb_div_le_capacity_of_surjective`,
  `logb_div_le_capacity_of_isBalanced`, `logb_div_le_iInf_balanced_capacity`), worst-case upper bound
  $\min_f C_f \le 1$ for $b \le 2^k$ (`capacity_collapsedMap_le_one`,
  `exists_balanced_capacity_le_one`, `exists_surjective_capacity_le_one`,
  `iInf_balanced_capacity_le_one`), and boundary values at $b = 1$ and $b = 4^k$.
- `Papers/arxiv_2102_01839/BlockCoding.lean`: Section 5.1 ("Block" Encoding) — Computable strand
  enumeration `allStrands`, preprocessing table `BlockCodeTable` / `buildBlockTable`, block alphabet
  `IsBlockAlphabet` / `blockAlphabet`, finite-block rate `blockRate` and convergence
  `tendsto_blockRate`, step-counted linear-time encoder/decoder `blockEncodeWithSteps` /
  `blockDecodeWithSteps` with round-trip recovery `blockDecode_feval_blockEncode`, Theorem 6
  (`exists_block_coding_scheme`, `block_preprocessing_le_four_pow_inv_eps_of_le_one`), worked
  example $k=2, b=2, \epsilon=0.1 \implies \ell=10$ (`worked_example_block_len`,
  `worked_example_block_len_bestCaseMapTwo`), and counterexample
  `block_preprocessing_not_bigO_four_pow_inv_eps` (see [Formalization Notes](#formalization-notes)).
- `Papers/arxiv_2102_01839/GreedyAnalysis.lean`: Section 5.2 ("Greedy" Encoding analysis) —
  `hasPrefix`, `IsGreedyCompatible`, asymptotic rate `tendsto_greedyRate`, Lemma 7 probability
  lower bound `1 - 4^\ell \cdot 2 \cdot (1/2)^{4^{k-\ell}}` for uniformly random mappings
  (`greedyCompatible_probability_ge`) and uniformly random balanced mappings
  (`greedyCompatible_probability_balanced_ge`), and executable step-counted decision/search
  procedures for Lemma 7(1)–(2) (`checkGreedyWithSteps`, `maxGreedyLenWithSteps`).
- `Papers/arxiv_2102_01839/GreedyCoding.lean`: Section 5.2 ("Greedy" Encoding trie implementation)
  — Constructive 4-ary tries `DNATrie`, `GreedyTrieScheme` / `buildGreedyTrieScheme`
  ($\le 3 k 4^k$ preprocessing steps), step-counted linear-time encoder/decoder
  `greedyEncodeWithSteps` / `greedyDecodeWithSteps` with exact round-trip recovery
  (`greedy_trie_scheme_spec`, Lemma 7(3)), and worked example $k=6, \ell=4$ achieving rate $1/2$
  with probability at least $1 - 1/128$ (`worked_example_greedy_bound`,
  `worked_example_greedy_bound_balanced`).
