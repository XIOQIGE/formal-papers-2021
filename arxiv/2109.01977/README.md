# Formalization of *A weak type estimate for regular fractional sparse operators*

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2109.01977v1`), together with compiling Lean counterexamples on canonical Euclidean carriers (`EuclideanSpace ℝ (Fin d)` with `standardDyadicGrid d`) and the amended formulations formalized in `Papers/arxiv_2109_01977/`.

### 1. Eq. (2.1): Improper Subcubes and Reciprocal Sparsity Constant (`main.tex` line 200)

- **Source statement (`main.tex` line 200)**: A dyadic collection $\mathcal{S}$ is called sparse if there exists $\Lambda_0 \in (0, 1)$ such that
  $$\left|\bigcup_{P \in \mathbb{P}(Q) \cap \mathcal{S}} P\right| \le \frac{1}{\Lambda_0} |Q|,$$
  where $\mathbb{P}(Q)$ denotes all dyadic subcubes of $Q$.
- **Note**: Because $1 / \Lambda_0 > 1$ for $\Lambda_0 \in (0, 1)$ and $\mathbb{P}(Q)$ includes $Q$ itself, every collection $\mathcal{S} \subseteq \mathcal{D}$ trivially satisfies this inequality (`isLiteralEq21Sparse_self` in `DyadicSparse.lean`), including the entire dyadic grid $\mathcal{D} = \mathrm{standardDyadicGrid}\; d$, which is not sparse in positive dimension (`not_isSparseCollection_standardDyadicGrid`).
- **Formalization**: Formalized via the standard Carleson proper-subcube sparsity condition `IsSparseCollectionWith d 𝒟 𝒮 Λ₀`: $\Lambda_0 \in (0, 1)$ and for all $Q \in \mathcal{S}$,
  $$\left|\bigcup_{P \in \mathbb{P}_{\mathrm{prop}}(Q) \cap \mathcal{S}} P\right| \le \Lambda_0 |Q|.$$

### 2. Maximal-Operator Notation and Dimensional Cube-to-Ball Constant (`main.tex` lines 226, 231, 297)

- **Source statement (`main.tex` lines 226, 231)**: Line 226 defines $\varepsilon := \{\Lambda_1 < \mathcal{A}^{\mathcal{S}}_{\alpha, \nu} f \le 2\Lambda_1\} \setminus \{Mf > \Lambda_1^{-1}\}$, whereas line 231 writes $\{M_\alpha f > \Lambda_1^{-1}\}$ to eliminate cubes with $\langle f \rangle_{\alpha, Q} > \Lambda_1^{-1}$.
- **Discrepancy & repair**: Only the fractional maximal function $M_\alpha f$ dominates $\langle f \rangle_{\alpha, Q}$ (up to the dimensional Euclidean cube-to-ball factor `cubeBallDomConst d α`). `weakType_at_three_of_lt_top` (`LayerDecomposition.lean`) uses the exceptional set $E_{\mathrm{bad}} = \{x : M_\alpha f(x) > (\Lambda_1 \cdot \mathrm{cubeBallDomConst}\; d\; \alpha)^{-1}\}$ together with `fractionalCubeAvg_le_fractionalMaximalFunction` and the Fefferman–Stein weighted weak-type $(1,1)$ inequality for $M_\alpha$ (`mul_withDensity_enorm_lt_fractionalMaximalFunction_le_orlicz` in `YoungOrliczMaximal.lean`).

### 3. Unbounded Layer Depth Without Scale Truncation (`main.tex` lines 252, 272)

- **Source statement (`main.tex` lines 252, 272)**: Partitioning a level slice $\mathcal{S}_k$ into maximal layers $\mathcal{S}_{k,v}$ ($v = 0, 1, \dots$), line 252 states that we may assume $\mathcal{S}_{k,v} = \varnothing$ for $v > 4^{k+1}$, and line 272 truncates the outer layer sum at $\Lambda_1^{k+2}$.
- **Counterexample (`Counterexamples.lean`)**: On the infinite $1$-regular $(1/4)$-sparse origin tower `standardDyadicTower 2` in $\mathbb{R}^2$ with $\alpha = 1$, $\Lambda_1 = 3$, and $k = 1$, the nonnegative compactly supported $L^1$ function `towerCounterFn` (`integrable_towerCounterFn`, `hasCompactSupport_towerCounterFn`) places every cube `standardDyadicCube 2 (1 - v) 0` ($v \in \mathbb{N}$) into `sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1`. Consequently `layerSet (sparseSlice ...) v` is nonempty for *every* $v \in \mathbb{N}$ (`nonempty_layerSet_sparseSlice_towerCounterFn`), in particular at $v = 4^{1+1} + 1$ and $v = 3^{1+2} + 1$ (`errata_layerSet_nonempty_beyond_bounds`).
- **Formalization**: Truncate $\mathcal{S}_k$ to dyadic scales $[-K, K]$ via `scaleTruncatedSparse` (which preserves both sparsity and $N$-regularity and forces `layerSet_eq_empty_of_gt` for $v > 2K$), prove the slice bound uniformly in $K$ (`lintegral_fractionalSparseOp_scaleTruncatedSparse_le`), and pass $K \to \infty$ by monotone convergence (`lintegral_fractionalSparseOp_sparseSlice_le`). Note also the exponent sign in line 263 (`|Q_u| \le \Lambda_0^{-u}|Q|` should read `|Q_u| \le \Lambda_0^u |Q|`, proved in `volume_layerBottom_le`) and the implicit condition $\Lambda_0 \le 1/2$ needed in line 297 (`1 / \psi^{-1}(2^{2^k})`).

### 4. Missing $N^{\alpha / d}$ Branching Factor in the Remainder Lower Bound (`main.tex` lines 288–293, Eq. (3.3))

- **Source statement (`main.tex` lines 288–293, 315–316)**: For $Q \in \mathcal{S}_{k,v}$ with $N$-regularity, lines 290–291 bound
  $$\langle f \chi_{E_Q} \rangle_{\alpha, Q} \gtrsim \langle f \rangle_{\alpha, Q} - \Lambda_1^{-k} \left(\sum_{P \in \mathrm{Ch}_{\mathcal{S}_{k,v+1}}(Q)} \frac{|P|}{|Q|}\right)^{1-\alpha/d} > \left(1 - \Lambda_1 \Lambda_0^{1-\alpha/d}\right)\langle f \rangle_{\alpha, Q},$$
  omitting the Hölder factor $(\#\mathrm{Ch}(Q))^{\alpha/d} \le N^{\alpha/d}$ in both lines 290–291 and the threshold condition Eq. (3.3) ($\Lambda_1 \Lambda_0^{1-\alpha/d} < 1$, line 316).
- **Counterexample (`Counterexamples.lean`)**: Take $d = 2$, $\alpha = 1$, $N = 4$, $\Lambda_0 = 1/16$, $\Lambda_1 = 3$, and $k = 1$. The collection `fourChildSparse` consists of `fourChildQ = standardDyadicCube 2 3 0` and $4$ disjoint subcubes `fourChildP i` of scale $0$, so it is $4$-regular (`isRegularSparse_fourChildSparse`), $(1/16)$-sparse (`isSparseCollectionWith_fourChildSparse`), and satisfies Eq. (3.3) (`fourChild_eq33_conditions`, where $\Lambda_1 \Lambda_0^{1-\alpha/d} = 3/4 < 1$). For the integrable function `fourChildFn` supported on the union of the $4$ children, every cube of `fourChildSparse` lies in `sparseSlice 2 fourChildSparse 1 fourChildFn 3 1`, yet `errata_fourChild_remainder_lower_bound_false` proves that the dense remainder $E_Q$ carries zero integral of `fourChildFn` while $(1 - 3 (1/16)^{1 - 1/2})\langle \mathrm{fourChildFn} \rangle_{1, Q} > 0$.
- **Formalization**: The sharp antichain Hölder bound (`tsum_rpow_volume_div_le_of_isRegularSparse`) carries the factor $N^{\alpha/d}$, yielding the corrected contractive parameter $\Lambda_1 N^{\alpha/d}\Lambda_0^{1-\alpha/d} < 1$ in `fractionalCubeAvg_le_const_mul_layerRem` and `lintegral_fractionalSparseOp_sparseSlice_le`.

### 5. Scope of the Small-Sparsity Reduction for $0 < \alpha < d$ (`main.tex` lines 126–136, 318)

- **Source statement (`main.tex` line 318)**: After imposing Eq. (3.3), line 318 writes that one is free to assume $\Lambda_0$ is small enough so that the contractive conditions hold for suitable $\Lambda_1 > 2$.
- **Discrepancy & counterexample (`CantorCounterexample.lean`)**:
  - When $\alpha = 0$ (`1 ≤ d`), $(N : \mathbb{R})^{0/d} \Lambda_0^{1 - 0/d} = \Lambda_0 < 1$, so modulo-$m$ layer splitting replaces $(N, \Lambda_0)$ by $(N^m, \Lambda_0^m)$ and drives $\Lambda_0^m$ arbitrarily close to $0$, proving Theorem 1.1 unconditionally for all $N$ and $\Lambda_0 \in (0, 1)$ (`weakType_fractionalSparseOp_alpha_zero`).
  - When $0 < \alpha < d$, modulo-$m$ layer splitting transforms $\gamma := N^{\alpha/d}\Lambda_0^{1-\alpha/d}$ into $(N^m)^{\alpha/d}(\Lambda_0^m)^{1-\alpha/d} = \gamma^m$, which proves Theorem 1.1 throughout the sharp contractive regime $N^{\alpha/d}\Lambda_0^{1-\alpha/d} < 1$ (`weakType_fractionalSparseOp`).
  - However, when $0 < \alpha < d$ and $N^{\alpha/d}\Lambda_0^{1-\alpha/d} \ge 1$, the $3$-regular $(3/4)$-sparse ternary Cantor tree `ternaryCantorTree` in $\mathbb{R}^2$ (`α = 1`, where $3^{1/2}(3/4)^{1-1/2} = 3/2 > 1$) admits *no* finite decomposition `ternaryCantorTree = ⋃ j : Fin m, 𝒮_fin j` into contractive subfamilies (`errata_cantor_ternary_no_finite_contractive_split`) or into $N_j$-regular $\Lambda_j$-sparse subfamilies with $N_j^{1/2}\Lambda_j^{1-1/2} \le 1$ (`errata_cantor_ternary_no_finite_regular_sparse_split`). Thus Theorem 1.1 is formally proved under the contractive hypothesis $N^{\alpha/d}\Lambda_0^{1-\alpha/d} < 1$ (`weakType_fractionalSparseOp`).

## Source & Attribution

- **Title**: *A weak type estimate for regular fractional sparse operators*
- **Author(s)**: Ji Li, Chung-Wei Liang, Chun-Yen Shen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.01977 (`arXiv:2109.01977v1`, submitted 2021-09-04); arXiv math.CA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, and Theorem 1.1 of `main.tex` (`arXiv:2109.01977v1`) on `EuclideanSpace ℝ (Fin d)` equipped with Lebesgue volume, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no `admit`, no custom axioms, and no external theorem pillars.

- **Exact main-theorem scope**:
  - When $\alpha = 0$ and $1 \le d$ (`weakType_fractionalSparseOp_alpha_zero`), the endpoint weighted weak-type $(1,1)$ inequality holds unconditionally for every $N$-regular, $\Lambda_0$-sparse collection with $\Lambda_0 \in (0, 1)$, every $\nu \ge 1$, every superlinear Young function $\varphi$, and every locally integrable weight $w$.
  - When $0 \le \alpha < d$ (`weakType_fractionalSparseOp`), the endpoint weak-type $(1,1)$ inequality holds throughout the contractive regime
    $$N^{\alpha / d} \Lambda_0^{1 - \alpha / d} < 1$$
    via modulo-$m$ layer subcollection splitting (`layerModSub`), extending the small-sparsity regime ($\Lambda_0 \le 1/2$ and $N^{\alpha/d}\Lambda_0^{1-\alpha/d} < 1/3$, proved in `weakType_fractionalSparseOp_of_small`).
  - As documented in `## Formalization Notes` and proved in `Counterexamples.lean` and `CantorCounterexample.lean`, the source paper's statement that one can reduce an arbitrary $N$-regular sparse family with $0 < \alpha < d$ to arbitrarily small sparsity omits the Hölder branching factor $N^{\alpha/d}$, and when $N^{\alpha/d}\Lambda_0^{1-\alpha/d} \ge 1$ the $3$-regular $(3/4)$-sparse ternary Cantor tree cannot be finitely partitioned into contractive or small-sparsity regular sparse subfamilies.
- **Intended-domain benchmarks**: `weakType_standardDyadicTower_dim3_benchmark` instantiates the infinite $1$-regular $(1/8)$-sparse dyadic tower in $\mathbb{R}^3$ at $\alpha = 1$, $\varphi(s) = s^2$, and locally integrable non-$L^1$ weight $w \equiv 1$; `weakType_quinaryCantorSparse_dim3_benchmark` instantiates the infinite $5$-regular $(5/8)$-sparse quinary Cantor tree in $\mathbb{R}^3$ at $\alpha = 1/2$, $\varphi(s) = s^2$, and $w \equiv 1$ (where $\Lambda_0 = 5/8 > 1/2$ and $N^{\alpha/d}\Lambda_0^{1-\alpha/d} \in (1/3, 1)$).

## Section-to-Module Mapping

| Source location (`main.tex`) | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| §1 (lines 119–124, 151–153); §3 (lines 217–231, 295–298) | Superlinear Young functions, Legendre–Fenchel conjugate, $c_\varphi$, $M_\varphi$, Fefferman–Stein bound for $M_\alpha$, cube-to-Orlicz domination | `YoungOrliczMaximal` | `IsPaperYoungFunction`, `complementaryYoung`, `youngInv`, `youngDoubleExpConst`, `orliczMaximalFunction`, `mul_withDensity_enorm_lt_fractionalMaximalFunction_le_orlicz`, `rpow_volume_mul_setLIntegral_div_le_fractionalMaximalFunction` |
| §2 (lines 168–211); §3 (lines 231, 271–273, 288–293) | Euclidean dyadic grids, immediate children, $\Lambda_0$-sparse and $N$-regular sparse collections, $\mathcal{A}^{\mathcal{S}}_{\alpha,\nu}$, scale truncations, inductive antichain Hölder bound | `DyadicSparse` | `IsEuclideanCube`, `IsDyadicGrid`, `standardDyadicGrid`, `dyadicChildren`, `IsSparseCollectionWith`, `IsRegularSparse`, `fractionalCubeAvg`, `fractionalSparseOp`, `scaleTruncatedSparse`, `tsum_rpow_volume_div_le_of_isRegularSparse` |
| §3 (lines 221–319): Lemma 3.1 & small-sparsity Theorem 1.1 | Level slicing $\mathcal{S}_k$, inductive layers $\mathcal{S}_{k,v}$, disjoint remainders $E_Q$, bottom sets $Q_u$, Lemma 3.1 ($K \to \infty$), Theorem 1.1 for $\Lambda_0 \le 1/2$ and $N^{\alpha/d}\Lambda_0^{1-\alpha/d} < 1/3$ | `LayerDecomposition` | `sparseSlice`, `maximalCubes`, `layerSet`, `layerRem`, `layerBottom`, `volume_layerBottom_le`, `lintegral_fractionalSparseOp_sparseSlice_le`, `weakType_fractionalSparseOp_of_small`, `weakType_standardDyadicTower_dim3_benchmark` |
| §1 Theorem 1.1 (lines 126–136) & §3 (line 318) | Modulo-$m$ layer splitting, full contractive weak-type $(1,1)$ theorem, unconditional $\alpha = 0$ endpoint, quinary Cantor benchmark | `MainTheorem` | `layerModSub`, `IsSparseCollectionWith.layerModSub`, `IsRegularSparse.layerModSub`, `weakTypeStep`, `weakTypeConst`, `weakType_fractionalSparseOp`, `weakType_fractionalSparseOp_alpha_zero`, `quinaryCantorSparse`, `weakType_quinaryCantorSparse_dim3_benchmark` |
| §3 (lines 252, 272, 288–293, Eq. (3.3)) | Counterexamples to literal finite-layer termination on un-truncated $\mathcal{S}_k$ and un-rescaled remainder lower bound | `Counterexamples` | `towerCounterFn`, `errata_layerSet_nonempty_beyond_bounds`, `fourChildSparse`, `fourChildFn`, `errata_fourChild_remainder_lower_bound_false` |
| §3 (line 318) | Ternary Cantor tree obstructing finite small-sparsity or contractive decompositions for $0 < \alpha < d$ when $N^{\alpha/d}\Lambda_0^{1-\alpha/d} \ge 1$ | `CantorCounterexample` | `ternaryCantorTree`, `isSparseCollectionWith_ternaryCantorTree`, `isRegularSparse_ternaryCantorTree`, `errata_cantor_ternary_no_finite_contractive_split`, `errata_cantor_ternary_no_finite_regular_sparse_split` |
