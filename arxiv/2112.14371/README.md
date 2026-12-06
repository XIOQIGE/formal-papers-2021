# Formalization of `arXiv:2112.14371`: *Structural properties of Toeplitz graphs*

**Authors**: Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang Cheon, Suh-Ryung Kim, and Bumtle Kang
**Source**: `Subgraph_characterizations_of_Toeplitz_graphs_R2_.tex`

## Formalization Notes

**Paper**: S. A. Mojallal, J.-H. Jung, G.-S. Cheon, S.-R. Kim, and B. Kang,
*Structural properties of Toeplitz graphs* (`arXiv:2112.14371`).

---

### Note 1 — Edge Clique Cover Number Formula When $k = 1$ and $t < n < 2t$

1. **Exact source location**:
   `Subgraph_characterizations_of_Toeplitz_graphs_R2_.tex`,
   Section 2, Theorem 2.9 (`\label{thm:toecc}`, lines 418–428; claim at line 419, proof step at
   line 424).

   Original statement (lines 418–421):
   > Let $G = G_n\langle t, 2t, \ldots, kt \rangle$. Then $\theta_E(G) = \max\{t, n - kt\}$.
   > Moreover, for $H := G_n\langle s_1, s_2, \ldots, s_k \rangle$ with $s_1 = t$ and $s_k = kt$,
   > $\theta_E(G) \le \theta_E(H)$.

2. **Counterexample and root cause**:
   Under the paper's standing Toeplitz graph convention $1 \le t_1 < \cdots < t_k < n$ (line 220)
   and edge clique cover definition (line 273: a set of cliques covering every edge of $G$ at least
   once), take $(n, t, k) = (3, 2, 1)$, so $G = G_3\langle 2 \rangle$:
   - All standing parameters hold: $t = 2 \ge 1$, $k = 1 \ge 1$, and $1 \le kt = 2 < 3 = n$ (note
     also that line 439 of the paper's proof explicitly includes $k \le 2$).
   - On `Fin 3` (1-indexed $\{1, 2, 3\}$), $G_3\langle 2 \rangle$ has a single edge $\{0, 2\}$
     ($\{1, 3\}$ in 1-indexed notation), while vertex `1` ($2$ in 1-indexed notation) is isolated.
   - The single-clique family $\{\{0, 2\}\}$ covers every edge of $G_3\langle 2 \rangle$, and since
     $G_3\langle 2 \rangle$ is not edgeless, $\theta_E(G_3\langle 2 \rangle) = 1$.
   - However, $\max\{t, n - kt\} = \max\{2, 3 - 1 \cdot 2\} = 2 \ne 1$.

   In line 424 of the proof, the authors argue: "By Proposition `\ref{Toeplitz-chordal-2}`, $G$ has
   $t$ components and so $\theta_E(G) \ge t$." An isolated-vertex component (`1` vertex, `0` edges)
   requires `0` cliques in an edge clique cover. Every component $H_i$ ($1 \le i \le t$) has size
   $\lfloor (n - i)/t \rfloor + 1 \ge 2$ (hence at least one edge) if and only if $2t \le n$ (which
   holds automatically whenever $k \ge 2$ and $kt < n$, failing precisely when $k = 1$ and
   $t < n < 2t$).

3. **Lean 4 counterexample and formalization**:
   In `Papers/arxiv_2112_14371/CliqueCover.lean`:
   - `SimpleGraph.edgeCliqueCoverNum_toeplitzGraph_three_two`:
     `(toeplitzGraph 3 ({2} : Set ℕ)).edgeCliqueCoverNum = 1`
   - `SimpleGraph.edgeCliqueCoverNum_toeplitzGraph_mul_counterexample`:
     verifies $1 \le t$, $1 \le k$, $kt < n$ for $(n, t, k) = (3, 2, 1)$ together with
     `(toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).edgeCliqueCoverNum ≠ max t (n - k * t)`.

4. **Sharp amended theorem and unconditional exact formula**:
   In `Papers/arxiv_2112_14371/CliqueCover.lean`:
   - **Exact unconditional formula** (`SimpleGraph.edgeCliqueCoverNum_toeplitzGraph_mul_eq_min`):
     for all $n \in \mathbb{N}$ and $t, k \ge 1$,
     $$\theta_E(G_n\langle t, 2t, \ldots, kt \rangle) = \min\{\max\{t, n - kt\}, n - t\}.$$
   - **Sharp amended theorem** (`SimpleGraph.edgeCliqueCoverNum_toeplitzGraph_mul`):
     adding the minimal necessary and sufficient hypothesis $2t \le n$ yields
     $$\theta_E(G_n\langle t, 2t, \ldots, kt \rangle) = \max\{t, n - kt\}.$$
   - **Automatic $k \ge 2$ corollary** (`SimpleGraph.edgeCliqueCoverNum_toeplitzGraph_mul_of_two_le`):
     for $t \ge 1$, $k \ge 2$, and $kt < n$, $2t \le n$ holds automatically and
     $\theta_E(G_n\langle t, 2t, \ldots, kt \rangle) = \max\{t, n - kt\}$ with zero additional
     hypotheses.
   - **Unconditional "Moreover" comparison** (`SimpleGraph.edgeCliqueCoverNum_toeplitzGraph_mul_le_range`):
     $\theta_E(G) \le \theta_E(H)$ holds unconditionally for all $t, k \ge 1$ and strictly
     increasing $s_1 < \cdots < s_k < n$ with $s_1 = t$ and $s_k = kt$ (since $G = H$ when
     $k \in \{1, 2\}$).

## Source & Attribution

- **Title**: *Structural properties of Toeplitz graphs*
- **Author(s)**: Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang Cheon, Suh-Ryung Kim, and Bumtle Kang
- **Copyright**: Copyright © 2021 Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang Cheon, Suh-Ryung Kim, Bumtle Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14371 (`arXiv:2112.14371`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Paper Formalization (`Papers/arxiv_2112_14371/`)
1. **`IntervalGraph.lean`** (Section 1 & Section 3 support):
   - Real interval representations (`SimpleGraph.IsIntervalRepr`), closed-interval representations
     (`SimpleGraph.IsClosedIntervalRepr`, `SimpleGraph.isClosedIntervalRepr_iff_max_le_min`), real
     interval graphs (`SimpleGraph.IsIntervalGraph`), and chordality of interval graphs
     (`SimpleGraph.IsIntervalGraph.isChordal`).
2. **`EdgeCliqueCover.lean`** (Section 1 & Section 2 support):
   - Vertex clique covers (`SimpleGraph.IsVertexCliqueCover`, `SimpleGraph.IsCliqueCoverable`),
     intrinsic finite vertex clique cover number (`SimpleGraph.vertexCliqueCoverNum`,
     `SimpleGraph.cliqueCoverNumber`), complement chromatic duality $\theta_v(G) = \chi(\overline{G})$
     (`\label{equ3}`), edge clique covers (`SimpleGraph.IsEdgeCliqueCover`,
     `SimpleGraph.IsEdgeCliqueCoverable`, `SimpleGraph.edgeCliqueCoverNum`), pairwise
     clique-incompatible edge lower bounds, and connected-component additivity.
3. **`Basic.lean`** (Sections 1–2):
   - Finite and infinite Toeplitz graphs (`SimpleGraph.toeplitzGraph`, `SimpleGraph.IsToeplitzGraph`,
     `SimpleGraph.toeplitzJumpSet`, `SimpleGraph.infiniteToeplitzGraph`), weakly perfect graphs
     (`SimpleGraph.IsWeaklyPerfect`), and circulant graphs (`SimpleGraph.IsCirculantGraph`,
     `Matrix.isToeplitz_circulant`, `SimpleGraph.IsCirculantGraph.isRegular`).
   - Adjacency (`\label{prop:adj}`), reachability (`\label{lem:path}`), connected-component count
     and explicit residue-class isomorphisms (`\label{Toeplitz-chordal-2}`), translation of maximum
     cliques to vertex `0` (`\label{thm11}`), $K_q$-free and triangle-free characterizations
     (`\label{thm12}`), arithmetic-progression jump rigidity (`\label{lem:consecutive}`), and
     $\omega(G) \le k + 1$ with equality iff $t_i = i t_1$ (`\label{thm15}` /
     `\label{thm:toecliquesize}`).
4. **`CliqueCover.lean`** (Sections 1–2):
   - Complement chromatic duality (`\label{equ3}`), exact unconditional edge clique cover formula
     $\theta_E(G_n\langle t, 2t, \ldots, kt \rangle) = \min\{\max\{t, n - kt\}, n - t\}$, Note 1
     disproof on $G_3\langle 2 \rangle$, sharp repaired $\max\{t, n - kt\}$ theorem under $2t \le n$
     (and unconditionally when $k \ge 2$ and $kt < n$), unconditional comparison
     $\theta_E(G) \le \theta_E(H)$ (`\label{thm:toecc}`), and the exact vertex clique cover formula
     for $G_n\langle t, 2t, \ldots, kt \rangle$ in `ℕ`, `ℚ`-ceiling/floor, and `ℕ∞` forms.
5. **`ChordalPerfect.lean`** (Sections 3 & 5):
   - Closed-interval representations and chordality of $G_n\langle t, 2t, \ldots, kt \rangle$
     (`\label{prop:chord}`), explicit induced $(t_1 + t_2)/\gcd(t_1, t_2)$-holes in
     $G_n\langle t_1, t_2 \rangle$ when $t_2 \ne 2t_1$ (`\label{lem:k2cycle}`), four-way `List.TFAE`
     characterization of chordal/interval Toeplitz graphs when $n \ge t_{k-1} + t_k$
     (`\label{thm:chordequiv}`), perfection of chordal/cograph/bipartite graphs (`\label{thm22}`),
     $\chi(G_n\langle t, 2t, \ldots, kt \rangle) = k + 1$, standard Lean axioms four-way `List.TFAE`
     perfection/weak-perfection characterization of $G_n\langle t_1, t_2 \rangle$
     (`\label{theorem:perfectgraph}`), and standard Lean axioms perfection characterization of $(n - 3)$-jump
     Toeplitz complements.
6. **`DegreeSequence.lean`** (Section 4):
   - Monotone nonincreasing degree sequences (`SimpleGraph.degreeSeq`), prefix jump counts $\ell_G$
     (`SimpleGraph.toeplitzJumpCount`, `\label{eq:ellj}`), closed-form vertex degrees
     (`\label{thm:ineqdeg}`), reversal symmetry and odd-order midpoint parity (`\label{cor:deg1}`),
     consecutive degree differences (`\label{lem:deg}`), Homoon Ryu's counterexample
     $(4, 3, 3, 2, 2, 1, 1)$ and its $(4m - 1)$-vertex infinite family, the four-condition
     characterization of Toeplitz degree sequences (`\label{degree:Toep}`), jump-set symmetry of
     circulant Toeplitz graphs (`\label{lem:cir}`), and equivalence of regularity and circulancy for
     Toeplitz graphs (`\label{thm16}`).

## Proof Notes

- **Background perfection/Berge citations (`\label{thm21}`, `\label{lem:WPGT}`)**: The general
  Strong Perfect Graph Theorem and Weak Perfect Graph Theorem cited in Section 3 reside in
  `PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph`
  (`PaperLib.SimpleGraph.isPerfect_iff_isBerge` and `PaperLib.SimpleGraph.isPerfect_compl_iff`);
  for Toeplitz graphs, both Theorem 3.7 (`\label{theorem:perfectgraph}`) and Corollary 3.9
  (complements of two-jump Toeplitz graphs) are proved directly and unconditionally under standard
  Lean axioms via explicit `2`-colorings, chordality, Hajnal–Surányi simplicial elimination, and
  König–Hall bipartite clique covering.

## Axioms

All declarations in `Papers.arxiv_2112_14371` depend strictly on Lean's standard foundational
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and
zero `@[megatheorem]` axioms used (verified via `lake exe axioms --root Papers`).

