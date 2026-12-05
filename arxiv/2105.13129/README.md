# A New Generalization of Rhoades' Condition (`arXiv:2105.13129v1`)

Lean 4 formalization of Nihal Taş and Nihal Özgür, *A New Generalization of Rhoades' Condition* (`arXiv:2105.13129v1`). All theorems and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of Nihal Taş and Nihal Özgür, *A New Generalization of Rhoades' Condition* (`arXiv:2105.13129v1`, `snormedspaces_son.tex`), together with compiling counterexamples on genuine reflexive $S$-Banach spaces and the corresponding sharp amended statements.

### 1. Subadditivity and Boundedness Hypotheses in Proposition 3.1

- **Source location**: `snormedspaces_son.tex`, lines 1022–1030 (Proposition 3.1, `arXiv:2105.13129v1`).
- **Note**: Proposition 3.1 states that if $X$ is a reflexive $S$-Banach space and $A \subseteq X$ is nonempty, closed, and convex, then its $S$-Chebyshev center $C^s(A) = \{u \in A : r_u^s(A) = r^s(A)\}$ is nonempty, closed, and convex. First, $A$ must be $S$-bounded for $r_u^s(A)$ to be finite. Second, even when $A$ is nonempty, $S$-closed, $S$-bounded, and convex in a reflexive $S$-Banach space $X$, the $S$-norm axioms $(\mathbf{NS1})$–$(\mathbf{NS3})$ only guarantee the quasi-triangle inequality $\Vert 0, x + y, -(x + y) \Vert \le 2\Vert 0, x, -x \Vert + \Vert 0, y, -y \Vert$ rather than subadditivity $\Vert 0, x + y, -(x + y) \Vert \le \Vert 0, x, -x \Vert + \Vert 0, y, -y \Vert$. Without subadditivity of the symmetric gauge $x \mapsto \Vert 0, x, -x \Vert$, the relative $S$-radius $u \mapsto r_u^s(A)$ need not be quasiconvex, so $C^s(A)$ can fail to be convex even in finite dimensions ($\mathbb{R}^2$) and can be empty in infinite dimensions ($\ell^2(\mathbb{N})$).
- **Lean counterexamples** (in [`Counterexamples.lean`](Papers/arxiv_2105_13129/Counterexamples.lean)):
  1. *Non-convexity in $\mathbb{R}^2$*: On `Plane2 := EuclideanSpace ℝ (Fin 2)` equipped with the genuine reflexive $S$-Banach structure `S_nc` (`S_nc_isReflexiveSBanach`), the compact convex hexagon `hexA` is nonempty (`hexA_nonempty`), $S$-closed (`hexA_isSClosed`), $S$-bounded (`hexA_isSBounded`), and convex (`hexA_convex`), yet `¬ Convex ℝ (S_nc.sChebyshevCenter hexA)` (`not_convex_sChebyshevCenter_hexA`).
  2. *Emptiness in $\ell^2(\mathbb{N})$*: On `L2 := lp (fun _ : ℕ ↦ ℝ) 2` equipped with the genuine reflexive $S$-Banach structure `S_emp` (`S_emp_isReflexiveSBanach`), the subset `A_emp` is nonempty (`A_emp_nonempty`), $S$-closed (`A_emp_isSClosed`), $S$-bounded (`A_emp_isSBounded`), and convex (`A_emp_convex`), yet `S_emp.sChebyshevCenter A_emp = ∅` (`sChebyshevCenter_A_emp_eq_empty`).
- **Amended statement** (in [`SmulianAndChebyshev.lean`](Papers/arxiv_2105_13129/SmulianAndChebyshev.lean)): Adding the explicit hypotheses `S.IsSBounded A` and `S.IsSubadditiveSymmetricGauge` (`∀ x y : X, S.symmGauge (x + y) ≤ S.symmGauge x + S.symmGauge y`), theorem `SNormedSpace.sChebyshevCenter_nonempty_isSClosed_convex` proves that $C^s(A)$ is nonempty, $S$-closed, and convex.

### 2. Subadditivity Hypothesis in Theorem 3.1

- **Source location**: `snormedspaces_son.tex`, lines 1081–1759 (Theorem 3.1, in particular lines 1110, 1161, 1221, 1312, 1465, 1560, `arXiv:2105.13129v1`).
- **Note**: The proof of Theorem 3.1 invokes Proposition 3.1 at line 1110 and uses $\delta^s(\mathrm{conv}(F_m \cup TF_m)) = \delta^s(F_m \cup TF_m)$ at line 1161 together with convexity of $z \mapsto \Vert 0, z - Ty, Ty - z \Vert$ at lines 1221, 1312, 1465, and 1560. Each of these steps relies on subadditivity of the symmetric gauge $x \mapsto \Vert 0, x, -x \Vert$. Without subadditivity, $\delta^s(\mathrm{conv}(B))$ can strictly exceed $\delta^s(B)$.
- **Lean counterexample** (in [`Counterexamples.lean`](Papers/arxiv_2105_13129/Counterexamples.lean)): For the three-point set `B_diam = {vec2 0 0, vec2 1 (2 / 5), vec2 1 (-(2 / 5))}` in the reflexive $S$-Banach space `(Plane2, S_nc)`, theorem `sDiam_B_diam_lt_sDiam_convexHull` proves `S_nc.sDiam B_diam < S_nc.sDiam (convexHull ℝ B_diam)`.
- **Amended statement** (in [`FixedPoint.lean`](Papers/arxiv_2105_13129/FixedPoint.lean)): Under the additional hypothesis `S.IsSubadditiveSymmetricGauge` (which holds for every norm-generated $S$-norm, every $G$-norm, and non-norm-generated $S$-norms such as `twistedSNorm`), theorem `SNormedSpace.existsUnique_fixedPoint_of_ns25` proves the existence and uniqueness of a fixed point of $T$ in $A$.

### 3. Numerical Evaluation Typo in Example 2.5

- **Source location**: `snormedspaces_son.tex`, lines 660–662 (Example 2.5, `arXiv:2105.13129v1`).
- **Note**: For $X = \mathbb{R}$, $\Vert x, y, z \Vert = |x - 2y - 2z| + |y - 2x - 2z| + |z - 2y - 2x|$, and $(x, y, z) = (1, 5, 0)$, the text writes $\Vert 1, 5, 0 \Vert = 23$, whereas $|1 - 10| + |5 - 2| + |0 - 10 - 2| = 9 + 3 + 12 = 24$. The conclusion $24 < 30 = \Vert 1 + 5, 0, 0 \Vert$ (showing failure of $(\mathbf{NG5})$) remains valid (`twistedSNorm_real_one_five_zero` and `not_isGNorm_twistedSNorm_real` in [`Examples.lean`](Papers/arxiv_2105_13129/Examples.lean)).

## Source & Attribution

- **Title**: *A New Generalization of Rhoades' Condition*
- **Author(s)**: Nihal TaŞ, Nihal Özgür
- **Copyright**: Copyright © 2021 Nihal TaŞ, Nihal Özgür (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13129 (`arXiv:2105.13129v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Scope**: Every compiled definition, example, lemma, proposition, theorem, and corollary from Sections 1–4 of `snormedspaces_son.tex` (`arXiv:2105.13129v1`) is formalized under standard Lean axioms.
- **Refinements in Section 3**: In Section 3 (Proposition 3.1 and Theorem 3.1), the source preprint implicitly assumes that the subset $A$ is $S$-bounded and that the induced symmetric gauge $x \mapsto \Vert 0, x, -x \Vert$ is subadditive. Without subadditivity of $x \mapsto \Vert 0, x, -x \Vert$, the $S$-Chebyshev center $C^s(A)$ can fail to be convex even in $\mathbb{R}^2$ and can be empty in $\ell^2(\mathbb{N})$, and $\delta^s(\mathrm{conv}(B))$ can strictly exceed $\delta^s(B)$ (see `## Formalization Notes` and `Counterexamples.lean`). Adding the explicit hypotheses `S.IsSBounded A` and `S.IsSubadditiveSymmetricGauge` (which holds automatically for every norm-generated $S$-norm, every $G$-norm, and non-norm-generated $S$-norms such as `twistedSNorm`) makes both Proposition 3.1 and Theorem 3.1 valid as stated.

## Module Structure

- [`Defs.lean`](Papers/arxiv_2105_13129/Defs.lean): Rhoades' contractive conditions $(\mathbf{R25})$, $(\mathbf{S25})$, $(\mathbf{NR25})$, and $(\mathbf{NS25})$ (Sections 1, 3, 4); $S$-normed spaces (Definition 2.1), generated $S$-metrics (Proposition 2.1, eq. (2.1), Corollary 2.1, Lemma 2.1, Lemma 2.2), $S$-norms generated by norms (Proposition 2.2, eq. (2.2)), norms generated by $S$-norms (Proposition 2.3), Khan's $G$-norms (Definition 2.2, Proposition 2.4), open and closed $S$-balls (Definition 2.3), sequential convergence, Cauchy sequences, and $S$-Banach spaces (Definition 2.4, Proposition 2.5), $S$-closure, $S$-boundedness, $S$-diameter, $S$-Chebyshev radius/center, and $S$-normal structure (Definitions 3.1–3.7), and the canonical equivalent Banach norm (`canonicalNormedAddCommGroup`).
- [`Examples.lean`](Papers/arxiv_2105_13129/Examples.lean): All eight Section 2 examples (Examples 2.1–2.8), including the non-norm-generated $S$-norm `twistedSNorm` (Example 2.4), non-$G$-norm separation (Example 2.5), planar open $S$-balls (Example 2.6, eq. (2.3), Example 2.7, eq. (2.4)), and incompleteness of $(0, 1)$ (Example 2.8).
- [`SmulianAndChebyshev.lean`](Papers/arxiv_2105_13129/SmulianAndChebyshev.lean): Equivalence of $S$-norm convergence, Cauchyness, completeness, closedness, boundedness, and continuity with the canonical Banach space structure; Šmulian's theorem for Banach and $S$-Banach spaces (Lemmas 3.1 and 3.2); directed intersections for Zorn's lemma; diameter preservation under convex hulls and closures; and the repaired $S$-Chebyshev center theorem (Proposition 3.1).
- [`FixedPoint.lean`](Papers/arxiv_2105_13129/FixedPoint.lean): Uniqueness of fixed points under $(\mathbf{NS25})$ and the main fixed point theorem (Theorem 3.1, `SNormedSpace.existsUnique_fixedPoint_of_ns25`).
- [`Comparisons.lean`](Papers/arxiv_2105_13129/Comparisons.lean): Implications $(\mathbf{NS25}) \implies (\mathbf{S25})$ (Proposition 4.1) and $(\mathbf{NR25}) \implies (\mathbf{NS25})$ (Proposition 4.2), Paula Oliveira's fixed point theorem (Theorem 4.1, `existsUnique_fixedPoint_of_nr25`) deduced from Theorem 3.1, and an explicit instantiation of Theorem 3.1 on the closed unit ball of $(\mathbb{R}^2, \text{twistedSNorm})$.
- [`Counterexamples.lean`](Papers/arxiv_2105_13129/Counterexamples.lean): Counterexamples on genuine reflexive $S$-Banach spaces ($\mathbb{R}^2$ and $\ell^2(\mathbb{N})$) accompanying `## Formalization Notes`.
