# Path-Based Conditions for Local Network Identifiability -- Full Version

Formalization in Lean 4 of Antoine Legat and Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability -- Full Version* (`arXiv:2110.00126v1`, 2021-09-30).

## Scope

- **Scope**: Formalizes every compiled mathematical definition, lemma, proposition, theorem, corollary, and worked example in `arXiv:2110.00126v1` (`1-intro.tex`, `2-local-identif.tex`, `3-decoup-identif.tex`, `4-conditions.tex`, `7-appendix.tex`). Three formalization notes in `4-conditions.tex` and `7-appendix.tex` are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

### Paper Formalization (`namespace Papers.arxiv_2110_00126`)

- [`Network.lean`](Papers/arxiv_2110_00126/Network.lean): Dynamical network topology (`NetworkTopology`), excitation/measurement selection matrices $B, C$, known/unknown edge decomposition $E^0, E^\Delta$, network matrix $G = G^0 + G^\Delta$, well-posedness (`IsWellPosed`), transfer resolvent $T(G) = (I - G)^{-1}$, and closed-loop input-output matrix $C T(G) B$ (`Eq. (1)`).
- [`Identifiability.lean`](Papers/arxiv_2110_00126/Identifiability.lean): Generic properties (`AlmostAllOn`, `IsGenericProperty`), global and local identifiability (`IsIdentifiableAt`, `IsLocallyIdentifiableAt`, `IsGenericallyIdentifiable`, `IsGenericallyLocallyIdentifiable`; `Definitions 1–2`, `Eqs. (2)–(3)`), and concrete `Fin 2` witnesses.
- [`RankCharacterization.lean`](Papers/arxiv_2110_00126/RankCharacterization.lean): Unknown-edge selector $I_{G^\Delta}$ (`unknownEdgeSelector`), identifiability Jacobian $K(G) = (B^\top T(G)^\top \otimes C T(G)) I_{G^\Delta}$ (`identifiabilityMatrix`, `Eqs. (4)–(5)`), algebraic full-column-rank criterion (`Eq. (6)`), and generic rank dichotomy (`Proposition II.1`).
- [`DecoupledIdentifiability.lean`](Papers/arxiv_2110_00126/DecoupledIdentifiability.lean): Duplicated network $\hat{G}$ (`decoupledNetwork`, `Definition 3`), decoupled identifiability (`IsDecoupledIdentifiableAt`, `IsGenericallyDecoupledIdentifiable`, `Definition 4`, `Eq. (7)`), bilinear Jacobian $\hat{K}(G, G')$ (`decoupledIdentifiabilityMatrix`, `Proposition III.1`), necessity of generic decoupled identifiability for generic local identifiability (`Proposition III.2`), equivalence with generic identifiability of the duplicated network (`Proposition III.3`), and worked `Figure 2` example (`Example III.1`).
- [`SignatureFactorization.lean`](Papers/arxiv_2110_00126/SignatureFactorization.lean): Balanced excitation/measurement assignations (`IsBalancedFirst`, `IsBalancedSecond`), repaired one-sided fiberwise permutation sign decompositions (`sign_trans_symm_eq_prod_fiberMeas`, `sign_trans_symm_eq_prod_fiberExc`; `Lemma B.1`), commutative-ring determinant groupings (`det_entryMul_eq_sum_balancedFirst`, `det_entryMul_eq_sum_balancedSecond`; `Eqs. (12)–(15)`), and a counterexample on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ to the literal global-ordering identity (`sign_fiberwise_naive_counterexample`).
- [`PathConditions.lean`](Papers/arxiv_2110_00126/PathConditions.lean): Square decoupled Jacobian determinant dichotomy (`Corollary IV.1`), Leibniz expansion (`Eq. (9)`), generic rank of transfer submatrices via Menger vertex-disjoint paths (`Lemma IV.1`, `Eq. (10)`), weak path-based condition (`Proposition IV.1`), excitation and measurement vertex-disjoint path conditions (`Lemma IV.2`), and strong path-based condition (`Theorem IV.1`).
- [`ErrataWitnesses.lean`](Papers/arxiv_2110_00126/ErrataWitnesses.lean): Concrete finite-network counterexamples (`serialZeroKnownNetwork`, `detourWalkNetwork`) for the two Section IV formalization notes recorded in `## Formalization Notes`.

### Reusable Library Foundations (`PaperLib/`)

- `PaperLib/AlgebraicGeometry/Variety/ComplexZeroSet.lean`: Complex multivariate polynomial zero sets have Lebesgue measure zero and empty interior (`MvPolynomial.volume_setOf_eval_complex_eq_zero`, `MvPolynomial.interior_setOf_eval_eq_zero_eq_empty`).
- `PaperLib/AlgebraicGeometry/Variety/RationalFiberDim.lean`: Jacobian rank bounds for rational maps on complex affine spaces (`MvPolynomial.rationalNumJacobiAt`).
- `PaperLib/AlgebraicGeometry/Variety/ComplexRationalFiber.lean`: Non-isolation of fibers of complex rational maps whose Jacobian has submaximal rank (`MvPolynomial.exists_ne_norm_sub_lt_eval_div_eq_of_rank_rationalNumJacobiAt_lt`).
- `PaperLib/LinearAlgebra/Matrix/InverseSubmatrixNullity.lean`: Complementary-minor nullity identity relating $(I - G)^{-1}_{C, B}$ and $(I - G)_{V \setminus B, V \setminus C}$.
- `PaperLib/Combinatorics/Digraph/TransferMatrixRank.lean`: Menger vertex-disjoint path upper bound on the rank of submatrices of $(I - G)^{-1}$ (`Digraph.rank_inv_one_sub_submatrix_le`, `Digraph.rank_inv_one_sub_submatrix_embedding_le`).
- `PaperLib/Combinatorics/Digraph/TransferGenericRank.lean`: Generic achievability of the Menger vertex-disjoint path rank bound over polynomial edge weights (`Digraph.exists_poly_ne_zero_rank_inv_one_sub_eq`, `Digraph.exists_poly_ne_zero_rank_inv_one_sub_embedding_eq`).

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing Antoine Legat and Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability -- Full Version* (`arXiv:2110.00126v1`, 2021-09-30), together with machine-checked counterexamples and adjusted formulations.

---

### 1. Omitted generic-$G^0$ hypothesis in sufficiency clauses of Proposition IV.1, Lemma IV.2, and Theorem IV.1

- **Compiled location**: `4-conditions.tex`, Proposition IV.1 (lines 112–118), Lemma IV.2 (lines 128–136), and Theorem IV.1 (lines 144–154).
- **Note**: Earlier in the same section (`4-conditions.tex`, lines 103–105, following Lemma IV.1), the authors explicitly note that generic rank conditions hold for almost all known edge weights $G^0$ as well as almost all unknown edge weights $G^\Delta$ (since specific nonzero or zero values of $G^0$ can cause cancellations). However, the subsequent sufficiency statements of Proposition IV.1, Lemma IV.2, and Theorem IV.1 omit the qualifier that $G^0$ is generic. When $G^0$ is fixed to $0$, graph-level path connectivity does not imply generic decoupled identifiability because transfer paths relying on known edges vanish identically.
- **Counterexample**: Consider `serialZeroKnownNetwork` (`Papers/arxiv_2110_00126/ErrataWitnesses.lean`), the 3-node serial network $0 \xrightarrow{E^\Delta} 1 \xrightarrow{E^0} 2$ with $B = \{0\}$ and $C = \{2\}$. There is a unique bijective assignation $\sigma : E^\Delta \simeq B \times C$ mapping $(0, 1) \mapsto (0, 0)$, and it is connected via the path $0 \to 1 \to 2$ in the total graph, satisfying all topological hypotheses of Proposition IV.1, Lemma IV.2, and Theorem IV.1. Yet for fixed $G^0 = 0$, $T(G)_{2, 1} = 0$ for all $x$, so $\hat{K}(G, G') = 0$ identically and the network is not generically decoupled-identifiable. This is proved in `Papers.arxiv_2110_00126.fixed_known_zero_unique_assignation_not_decoupledIdentifiable`.
- **Formalization**: State the sufficiency conclusions of Proposition IV.1, Lemma IV.2, and Theorem IV.1 for almost all known edge weights $g_0 : E^0 \to \mathbb{C}$ (`AlmostAllOn fun g0 ↦ IsGenericallyDecoupledIdentifiable N g0`), formalized in `weak_condition_sufficient_generic_known`, `excitation_assignation_sufficient_generic_known`, `measurement_assignation_sufficient_generic_known`, and `strong_condition_sufficient_generic_known` (`Papers/arxiv_2110_00126/PathConditions.lean`).

---

### 2. Directed walks vs. simple paths in connected assignations

- **Compiled location**: `4-conditions.tex`, definition of connected assignation (line 108), and `7-appendix.tex`, proof of Proposition IV.1 (lines 74–76).
- **Note**: At `4-conditions.tex:108`, an assignation $\sigma$ is called connected if for every unknown edge $\alpha = (j, i) \in E^\Delta$ there is a path from $\sigma_B(\alpha)$ to $\sigma_C(\alpha)$ in which $\alpha$ is included, whereas at `7-appendix.tex:74–76` the proof derives separate paths from $b = \sigma_B(\alpha)$ to $j$ and from $i$ to $c = \sigma_C(\alpha)$ from $T'_{\alpha, b} \neq 0$ and $T_{c, \alpha} \neq 0$. If "path" is interpreted as a simple (elementary, vertex-disjoint) path, a network can be generically decoupled-identifiable via a non-simple directed walk traversing $\alpha$ without possessing any simple path from $b$ to $c$ through $\alpha$.
- **Counterexample**: Consider `detourWalkNetwork` (`Papers/arxiv_2110_00126/ErrataWitnesses.lean`), the 4-node network on $\{0, 1, 2, 3\}$ with $B = \{0\}$, $C = \{3\}$, known edges $0 \to 1$, $1 \to 3$, $2 \to 1$, and single unknown edge $\alpha = (1, 2)$. At $G^0 = 1$ and $G^\Delta = 0$, $T(G)_{1, 0} T(G)_{3, 2} = 1 \cdot 1 = 1 \neq 0$ (for general $G^\Delta = x$, the product is $(1 - x)^{-2}$), so the network is generically decoupled-identifiable and admits the directed walk $0 \to 1 \to 2 \to 1 \to 3$ traversing $\alpha$, yet every simple path from $0$ to $3$ is $0 \to 1 \to 3$ and avoids vertex $2$ (hence cannot traverse $\alpha$). This is proved in `Papers.arxiv_2110_00126.walk_through_edge_not_simple_path_witness`.
- **Formalization**: Define connectivity of an assignation $\sigma(\alpha) = (b, c)$ by the existence of directed walks in the total digraph from $b$ to $j$ and from $i$ to $c$ (equivalently $T(G)_{j, b} \not\equiv 0$ and $T(G)_{c, i} \not\equiv 0$ for generic weights), as formalized in `IsConnectedBijectiveAssignation` (`Papers/arxiv_2110_00126/PathConditions.lean`).

---

### 3. Global ordering sign identity in Lemma B.1

- **Compiled location**: `7-appendix.tex`, Lemma B.1 (statement at lines 87–93, proof at lines 97–128).
- **Note**: Lemma B.1 asserts that if $E$ is equipped with a fixed global ordering inducing linear orders on each fiber $\sigma_B^{-1}(b)$ and $\sigma_C^{-1}(c)$ and on $B \times C$, then for every bijection $\sigma : E \to B \times C$,
  $$\mathrm{sgn}(\sigma) = \Big(\prod_{c \in C} \mathrm{sgn}(\sigma_{B, c})\Big)\Big(\prod_{b \in B} \mathrm{sgn}(\sigma_{C, b})\Big).$$
  Because the global ordering on $E$ does not generally place all elements of $\sigma_B^{-1}(b)$ in contiguous blocks aligned with the lexicographic order on $B \times C$, a permutation can permute fiber representatives across $B \times C$ while remaining order-preserving on every individual fiber.
- **Counterexample**: Let $E = \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with product order and $B = C = \mathrm{Fin}\,2$, and let $\sigma$ be the transposition swapping $(0, 1)$ and $(1, 0)$ while fixing $(0, 0)$ and $(1, 1)$. Then $\mathrm{sgn}(\sigma) = -1$, whereas on every fiber $\sigma_B^{-1}(b)$ and $\sigma_C^{-1}(c)$ the induced map is strictly order-preserving (hence has sign $+1$), so the right-hand side equals $+1 \neq -1$. This is proved in `Papers.arxiv_2110_00126.sign_fiberwise_naive_counterexample` (`Papers/arxiv_2110_00126/SignatureFactorization.lean`).
- **Formalization**: Fix a canonical reference bijection $\sigma_{\mathrm{ref}}(\sigma_B) : E \simeq B \times C$ adapted to the excitation projection $\sigma_B$ (and dually $\sigma_{\mathrm{ref}}(\sigma_C)$ adapted to $\sigma_C$). Every bijection $\sigma$ with first projection $\sigma_B$ factors as $\sigma_{\mathrm{ref}}(\sigma_B)$ composed with fiberwise permutations on $\sigma_B^{-1}(b) \simeq C$, yielding the exact one-sided sign factorization `sign_trans_symm_eq_prod_fiberMeas` (and `sign_trans_symm_eq_prod_fiberExc`), which suffices for the determinant groupings `det_entryMul_eq_sum_balancedFirst` and `det_entryMul_eq_sum_balancedSecond` (`Papers/arxiv_2110_00126/SignatureFactorization.lean`).

## Source & Attribution

- **Title**: *Path-Based Conditions for Local Network Identifiability -- Full Version*
- **Authors / Creators**: Antoine Legat and Julien M. Hendrickx
- **Copyright**: Copyright © 2021 Antoine Legat and Julien M. Hendrickx
- **Source e-print**: `arXiv:2110.00126v1` (`math.OC`, submitted 2021-09-30), <https://arxiv.org/abs/2110.00126>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode#s5>), the original work and this adaptation are provided "as-is" without warranties or representations of any kind.
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX source (`arXiv:2110.00126v1`), translating definitions, statements, and proofs into machine-checked Lean 4 code and documenting three minor source discrepancies in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement of this formalization by Antoine Legat, Julien M. Hendrickx, or Creative Commons is implied.
