# Position Heaps for Cartesian-tree Matching on Strings and Tries (`arXiv:2106.01595v1`)

Lean 4 (`v4.36.0`) formalization of Akio Nishimoto, Noriki Fujisato, Yuto Nakashima, and Shunsuke
Inenaga, *"Position Heaps for Cartesian-tree Matching on Strings and Tries"* (`arXiv:2106.01595v1`),
covering Cartesian trees, parent-distance (`PD`) and front-pointer (`FP`) encodings, sequence hash
trees, right-to-left online construction of Cartesian-tree position heaps (`CPH`) on strings,
reversed-trie fingerprint compression (`T_FP`), `O(1)` Bender–Farach-Colton level ancestor queries,
random-access `PD` queries on reversed tries, and Cartesian-tree pattern matching on both strings
and reversed tries.

## Source & Attribution

- **Title**: *Position Heaps for Cartesian-tree Matching on Strings and Tries*
- **Author(s)**: Akio Nishimoto, Noriki Fujisato, Yuto Nakashima, Shunsuke Inenaga
- **Copyright**: Copyright © 2021 Akio Nishimoto, Noriki Fujisato, Yuto Nakashima, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01595v1 (`arXiv:2106.01595v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & 1:1 Claim Mapping

Every compiled Problem, Lemma, Corollary, and Theorem in `arXiv:2106.01595v1` (`main.tex`)
is mapped below to its Lean 4 declaration(s) inside `namespace Papers.arxiv_2106_01595`:

| Paper Claim (`main.tex`) | Lean 4 Declaration(s) | Module | Scope / Notes |
| :--- | :--- | :--- | :--- |
| **Lemma 1** (`lem:CT-PD`, `main.tex:371`) | `cartesianTree_eq_iff_pd_eq`, `cartesianTree_eq_iff_pd_eq_of_length_eq`, `ctMatch_iff_pd_eq` | `CartesianTree.lean` | Exact bijection between `CT(S)` and `PD(S)` |
| **Problem 1** (`prob:string`, `main.tex:396`) | `stringOccurrences`, `mem_stringOccurrences_iff`, `nodup_stringOccurrences` | `CartesianTree.lean` | String CT-matching specification |
| **Problem 2** (`prob:trie`, `main.tex:407`) | `trieOccurrences`, `mem_trieOccurrences_iff`, `nodup_trieOccurrences` | `TrieDefs.lean` | Reversed-trie CT-matching specification |
| **Lemma 2** (`lem:number_of_zeros`, `main.tex:515`) | `length_zeroPositions_pd_le` | `CartesianTree.lean` | `\|Zero(PD(S))\| ≤ σ_S` |
| **Lemma 3** (`lem:online_PD`, `main.tex:528`) | `onlinePDBuild_spec`, `onlinePDRunFrom_spec` | `OnlinePD.lean` | Right-to-left online `PD`, `≤ 4n` steps, `≤ σ_S` workspace |
| **Lemma 4** (`lem:upper_bound_a`, `main.tex:597`) | `rslink_label_le_alphabetSize` | `SequenceHashTree.lean` | `rslink(v, a) = u → a ≤ σ_S` |
| **Lemma 5** (`lem:monotonicity`, `main.tex:644`) | `rslink_label_monotonicity` | `SequenceHashTree.lean` | `a' ≤ a ≤ a' + 1` along parent edges |
| **Lemma 6** (`lem:FP_PD`, `main.tex:716`) | `ctMatch_iff_fp_eq` | `CartesianTree.lean` | `S₁ ≈ S₂ ↔ FP(S₁) = FP(S₂)` |
| **Theorem 1** (`lem:construction_cph_string`, `main.tex:760`) | `buildStringCPH_spec` | `StringConstruction.lean` | Algorithm 1: `O(n log(σ_S + 1))` steps, `O(n)` space |
| **Lemma 7** (`lem:many_branches`, `main.tex:796`) | `exists_binary_string_sqrt_outEdges`, `outEdges_branchCore_ge` | `SequenceHashTree.lean` | Binary string of length `n` with `≥ ⌊√(n-1)⌋` outgoing edges |
| **Theorem 2** (`main.tex:818`) | `buildStringIndex_spec` | `StringIndex.lean` | Edge-sorted `CPH(S)` + `mrp` + Euler tour in `O(n log(σ_S + 1))` steps, `O(n)` space |
| **Lemma 8** (`lem:nearest_ancestor`, `main.tex:910`) | `buildPDRandomAccess_spec`, `nearestAncestor_literal_counterexample` | `TrieRandomAccess.lean` | `O(N(σ_T + 1))` space/build, `O(σ_T + 1)` query; literal `na(x,a)` counterexample + induced-tree repair |
| **Theorem 3** (`main.tex:961`) | `buildTrieIndex_spec`, `cphTrie_not_slink_closed`, `cphTrie_parent_not_rslink` | `TrieConstruction.lean`, `TrieCounterexamples.lean` | `O(N(σ_T + 1))` space, deterministic `O(N(h+1)(σ_T + log(h+2)))` build; counterexamples to `slink`/`rslink` proof invariants (see Notes) |
| **Lemma 9** (`lem:number_of_branches`, `main.tex:1080`) | `outEdges_cph_le_length_add_one`, `outEdges_sht_le_length_add_one`, `outEdges_cphTrie_le_length_add_one`, `outEdges_cph_sharp`, `outEdges_cph_literal_bound_false` | `SequenceHashTree.lean`, `FPTrie.lean` | Sharp bound `≤ \|v\| + 1` + tightness + counterexample to literal `≤ \|v\|` (see Notes) |
| **Corollary 1** (`main.tex:1096`) | `factorizePattern_spec` | `Factorization.lean` | Greedy `fact(P)` in `O(m log(min{m, h} + 1))` steps |
| **Lemma 10** (`lemma:decendant_condition`, `main.tex:1104`) | `cph_descendant_condition`, `sht_descendant_condition`, `cphTrie_descendant_condition` | `SequenceHashTree.lean`, `FPTrie.lean` | Exact ancestor characterization via `cphNode` / `cphMrp` (strings & tries) |
| **Theorem 4** (`main.tex:1181`) | `matchString_spec` | `StringMatching.lean` | Exact string CT-matching in `O(m(σ_P + log(min{m, h} + 1)) + occ)` steps, `O(n)` space |
| **Theorem 5** (`main.tex:1204`) | `matchTrie_spec` | `TrieMatching.lean` | Exact trie CT-matching in `O(m(σ_P σ_T + log(min{m, h} + 1)) + occ)` steps, `O(N(σ_T + 1))` space |

## Upstream Dependencies

This formalization builds directly on `Mathlib` and the following upstream `CslibFrontier`
modules (no speculative single-paper extractions were added to `PaperLib` or `CslibFrontier`):

- `CslibFrontier.DataStructure.AVLTree.Basic` (`Cslib.DataStructure.AVLTree`, `AVLTree.Valid`,
  `AVLTree.insert`, `AVLTree.contains`, height bounds) — wrapped in `AVLMap.lean` for `O(log k)`
  balanced key-value maps used in Theorems 1, 2, 3, and 5.
- `CslibFrontier.Algorithms.Sorting.Counting` (`CountingSort`) — reused in `CountingSortEuler.lean`
  for linear-time stable counting/radix edge sorting in `sortTreeEdges`, `FPTrie.lean`, and
  `TrieRandomAccess.lean`.
- `CslibFrontier.Algorithms.Lean.Query.BinarySearch` (`Cslib.Query.lowerBoundQ`) — reused in
  `Factorization.lean` (`findChildEdge`) for `O(log deg(v))` binary search over sorted child edges.

## Formalization Notes

1. **Lemma 9 (`lem:number_of_branches`, `main.tex:1080-1093`, `arXiv:2106.01595v1`)**:
   The source states that any node `v` in `CPH(S)` has at most `|v|` outgoing edges, noting that
   outgoing edge labels `c` satisfy `0 ≤ c ≤ |v|` (in `0`-indexed coordinates,
   `0 ≤ PD(S')[|v|] ≤ |v|`). Because `0` is a valid edge label, `{0, 1, ..., |v|}` contains
   `|v| + 1` distinct labels rather than `|v|`. `Papers.arxiv_2106_01595.outEdges_cph_literal_bound_false`
   gives a concrete non-root counterexample (`S = [1, 0, 0]`, `v = [0]`, which has outgoing edges
   `0` and `1`), `Papers.arxiv_2106_01595.outEdges_cph_le_length_add_one` (along with
   `outEdges_sht_le_length_add_one` and `outEdges_cphTrie_le_length_add_one`) proves the sharp
   repaired upper bound `≤ |v| + 1`, and `Papers.arxiv_2106_01595.outEdges_cph_sharp` constructs
   a binary string attaining `|v| + 1` outgoing edges at every depth `k : ℕ`. All downstream
   asymptotic bounds (Corollary 1, Theorem 4, Theorem 5) hold unchanged.

2. **Lemma 8 (`lem:nearest_ancestor`, `main.tex:910-956`, `arXiv:2106.01595v1`)**:
   The theorem statement (`O(N σ_T)` space and `O(σ_T)` query time for random-access queries to
   `PD((T[x..])[1..ℓ])[ℓ]`) is true and proved unconditionally in
   `Papers.arxiv_2106_01595.buildPDRandomAccess_spec`. However, the query routine given in the
   source proof (`main.tex:927-936`) evaluates only `na(x, a)`, the deepest `a`-labeled ancestor of
   `x`. When label `a` appears more than once strictly below `z' = anc(x, ℓ - 1)`, `na(x, a)` finds
   the deepest occurrence (largest distance from `z'`) rather than the shallowest occurrence
   (smallest distance from `z'`). `Papers.arxiv_2106_01595.nearestAncestor_literal_counterexample`
   verifies this on a 5-node reversed path (`triePathStr T 4 = [1, 2, 1, 2]`, `ℓ = 4`), where the
   literal `na(x, a)` query returns `2` while `pdAt [1, 2, 1, 2] 3 = 1`. Our verified construction
   (`PDRandomAccessDS`, `buildPDRandomAccess_spec`) achieves the exact stated `O(N(σ_T + 1))`
   space, `O(N(σ_T + 1))` preprocessing time, and `O(σ_T + 1)` query time by equipping `T` and each
   induced per-character tree `T_a` with our `O(1)`-query Bender–Farach-Colton level ancestor
   structure (`LevelAncestor.lean`), jumping in `T_a` from `na(x, a)` to the child of `na(z', a)`
   to recover the exact shallowest `a`-edge strictly below `z'` in `O(1)` time per character.

3. **Theorem 3 (`main.tex:961-1043`, `arXiv:2106.01595v1`)**:
   The proof of Theorem 3 (`main.tex:969-1038`) extends the string construction by maintaining
   reversed suffix links `rslink(v, a)` on `CPH(T)` and locating each new node's parent via an
   `rslink` from an ancestor of the `T_FP`-parent's CPH node. Unlike string position heaps, a
   reversed-trie position heap `CPH(T)` need neither be closed under `slink` nor have every parent
   reachable by `rslink` from an ancestor of `u(parent_{T_FP}(w))`:
   - `Papers.arxiv_2106_01595.cphTrie_not_slink_closed` proves on a 6-node binary reversed trie
     (`σ_T = 2`) that `[0, 1, 1, 0] ∈ cphTrie T` while `slink [0, 1, 1, 0] = [0, 1, 0] ∉ cphTrie T`.
   - `Papers.arxiv_2106_01595.cphTrie_parent_not_rslink` proves on an 8-node ternary reversed trie
     (`σ_T = 3`) that at insertion step 7, the parent `par = [0, 1, 1, 3]` in `CPH_6` has
     `slink par = [0, 1, 0] ∉ CPH_6` (so no `v ∈ CPH_6` satisfies `IsRslink v a par`) and depth
     `4 > |u(parent_{T_FP}(w))| + 1 = 3`.
   Accordingly, `Papers.arxiv_2106_01595.buildTrieIndex_spec` constructs the complete edge-sorted
   `CPH(T)` index (together with `T_FP`, `O(1)` level ancestors on `T_FP`, `PDRandomAccessDS`,
   Euler-tour ancestor tables, and maximal reach pointers) unconditionally by direct root-to-leaf
   insertion using `PDRandomAccessDS` and per-node `AVLNatMap`s. This achieves the exact
   `O(N(σ_T + 1))` index space bound and supports Theorem 5 in full, with a deterministic
   `O(N(h + 1)(σ_T + log(h + 2)))` construction-time bound (where `h = shtHeight (cphTrie T) ≤ N`)
   rather than the paper's claimed `O(N σ_T)` preprocessing bound from the disproved `rslink`
   argument.

4. **Theorem 5 (`main.tex:1204-1212`, `arXiv:2106.01595v1`)**:
   In the multi-block case (`k ≥ 2`) on a reversed trie, selecting a minimum-length block and
   stepping downward in `T_FP` is not single-valued because trie nodes can branch downward, whereas
   level-ancestor jumps upward in `T_FP` are unique and `O(1)`. `matchTrie` (`TrieMatching.lean`
   and `TrieMatchingCore.lean`) therefore runs a bottom-up suffix dynamic program from `block_{k-1}`
   back to `block_0` using `laQuery` upward in `T_FP`, `O(1)` Euler-tour checks in `CPH(T)`, and
   `O(σ_T + 1)` random-access `PD` checks (`PDRandomAccessDS`), proving exact duplicate-free
   matching in the full stated `O(m(σ_P σ_T + log(min{m, h} + 1)) + occ)` time and `O(N(σ_T + 1))`
   index space (`Papers.arxiv_2106_01595.matchTrie_spec`).

5. **Indexing and degenerate-parameter conventions**:
   Sequences are `0`-indexed in Lean (`0 ≤ i < n`, `pdAt S 0 = 0`, `0 ≤ pdAt S i ≤ i`). Complexity
   bounds use `σ_S + 1`, `σ_T + 1`, and `Nat.log 2 (· + 1)` so all theorems hold uniformly across
   empty strings, unary alphabets (`σ = 1`), single-node tries (`N = 1`), and arbitrary `LinearOrder`
   alphabets without extra side conditions.

## Concrete Non-Vacuity Witnesses

`Witnesses.lean` provides unconditional non-degenerate joint witnesses under standard Lean axioms:

- `fig1_ctMatch_witness`: verifies `ctMatch`, `pd`, and `fp` equality on the distinct length-9
  Figure 1 strings `S₁ = [3, 1, 6, 4, 8, 6, 7, 5, 9]` and `S₂ = [7, 1, 3, 2, 8, 6, 9, 4, 5]`.
- `string_pipeline_nonvacuous_witness`: jointly witnesses `buildStringIndex_spec`,
  `factorizePattern_spec` (`≥ 2` blocks), and `matchString_spec` (non-empty and multi-occurrence
  queries) on `fig1S1`.
- `rslink_nonvacuous_witness`: jointly witnesses Lemmas 4 and 5 on a sharp parent–child reversed
  suffix link pair in `cph [1, 2, 1, 2]`.
- `trie_pipeline_nonvacuous_witness`: jointly witnesses `buildTrieIndex_spec`, strict `T_FP`
  compression (`numFPNodes ≤ 5 < 8 = numNodes` with merged equivalence class `{5, 6}`),
  `buildPDRandomAccess_spec`, `factorizePattern_spec` (`≥ 2` blocks), and `matchTrie_spec`
  returning both merged nodes `5` and `6` (and exercising the multi-block DP path on `[10, 30, 10, 20]`).

## Module Inventory

| Module | Contents |
| :--- | :--- |
| `CartesianTree.lean` | Cartesian trees, `pd`, `ctMatch`, `zeroPositions`, `frontPointers`, `slink`, `fp`, Problem 1, Lemmas 1, 2, 6 |
| `OnlinePD.lean` | Right-to-left online `PD` computation, Lemma 3 |
| `SequenceHashTree.lean` | Sequence hash trees, `cph`, `IsRslink`, Lemmas 4, 5, 7, 9 (sharp + counterexample), 10 |
| `AVLMap.lean` | Balanced key-value map (`AVLNatMap`) over `CslibFrontier` `AVLTree` and sliding-window trimming |
| `StringConstruction.lean` | Right-to-left online `CPH(S)` construction (Algorithm 1), Theorem 1 |
| `CountingSortEuler.lean` | Stable linear-time counting/radix edge sort (`CslibFrontier`) and iterative Euler tour |
| `StringIndex.lean` | Complete edge-sorted `CPH(S)` + `mrp` + Euler-tour index, Theorem 2 |
| `Factorization.lean` | `ValidCPHTree`, binary-search child lookup (`CslibFrontier`), greedy `factorizePattern` (Corollary 1), block-gluing lemmas |
| `StringMatching.lean` | String CT-matching algorithm (`matchString`) and Theorem 4 |
| `LevelAncestorCore.lean` | Bender–Farach-Colton `O(N)`/`O(1)` level ancestor Phases 1–2 (ladders & macro jumps) |
| `LevelAncestor.lean` | Complete Bender–Farach-Colton `LevelAncestorDS` (`O(N)` space/build, `O(1)` query) |
| `TrieDefs.lean` | `RevTrie`, `triePathStr`, `trieAlphabet`, Problem 2 (`trieOccurrences`) |
| `FPTrie.lean` | Fingerprint-compressed trie `T_FP`, `cphTrie`, Lemmas 9 & 10 for tries |
| `TrieRandomAccessCore.lean` | `naTable`, induced per-character trees `T_a`, and shallowest-edge lemma |
| `TrieRandomAccess.lean` | Repaired Lemma 8 (`PDRandomAccessDS`) + literal `na(x,a)` counterexample |
| `TrieCounterexamples.lean` | Counterexamples to `slink`-closure and `rslink`-parent invariants in Theorem 3's proof |
| `TrieConstruction.lean` | Complete edge-sorted `CPH(T)` index (`buildTrieIndex`) and Theorem 3 |
| `TrieMatchingCore.lean` | Equivalence-class expansion, reversed check precomputation, and bottom-up suffix DP |
| `TrieMatching.lean` | Reversed-trie CT-matching algorithm (`matchTrie`) and Theorem 5 |
| `Witnesses.lean` | Concrete non-degenerate joint non-vacuity witnesses across strings and tries |
