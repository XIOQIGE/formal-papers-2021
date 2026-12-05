# Separation and Symmetry on Two-Dimensional Manifolds (`arXiv:2112.09945v1`)

## Formalization Notes

Reference: Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional manifolds*, `arXiv:2112.09945v1` (`main.tex`).

### 1. Complex-Valued First-Order Homogeneous Operators vs. Real Vector Fields (`main.tex`, lines 136 and 350–362)

- **Source statement**: Section 2 (`main.tex`, lines 86–97) defines $DO(M)$ as the ring of $\mathbb{C}$-linear differential operators on $C^\infty(M, \mathbb{C})$, and the remark at `main.tex`, line 136 states that *"first order homogeneous operators [are] those first order operators whose homogeneous component of degree zero vanishes. These are actually vector fields on the manifold."* Theorem 3 (`main.tex`, lines 350–362) assumes only that $L \in DO(M)$ is a first-order homogeneous simple symmetry operator of $D$ not generating $D$, and invokes the local flow of $L$ and a perpendicular vector field with respect to a local Riemannian metric (`main.tex`, lines 357–362).
- **Note**: Because $DO(M)$ acts on complex-valued functions $C^\infty(M, \mathbb{C})$, a first-order homogeneous operator $L \in DO(M)$ is a $\mathbb{C}$-derivation of $C^\infty(M, \mathbb{C})$ (of the form $X + i Y$ for two real vector fields $X, Y$), not necessarily a real vector field. Multiplying a real vector field by $i \in \mathbb{C}$ preserves order $\le 1$, $L(1) = 0$, commutation with $D$, and non-generation of $D$, while failing to preserve real-valued functions $C^\infty(M, \mathbb{R})$ or arise from any real tangent vector field on $M$.
- **Compiling counterexample (`Papers/arxiv-2112.09945/Errata.lean`)**: On $M = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with the Helmholtz operator $D = \partial_x^2 + \partial_y^2 + w^2$ (`helmholtzOp w`), the operator
  $$L = i(x\partial_y - y\partial_x) \quad (\texttt{complexRotSymmetryOp})$$
  is proven in `Papers.arxiv_2112_09945.complexRotSymmetryOp_counterexample` to satisfy `IsFirstOrderHomogeneous L`, `L ≠ 0`, `IsSimpleSymmetryOp (helmholtzOp w) L`, and `¬ GeneratesOp L (helmholtzOp w)`, while violating `IsRealPreserving L` (at $(1, 0)$, $(L y)(1, 0) = i \notin \mathbb{R}$) and satisfying `L ≠ vectorFieldDiffOp X` for every smooth real vector field $X$ on $\mathbb{R}^2$.
- **Formalization repair**: `exists_vectorFieldDiffOp_of_isFirstOrderHomogeneous` (`DifferentialOperators.lean`) and `theorem3_separation` (`SeparationTheorem.lean`) include the explicit hypothesis `IsRealPreserving L` (`∀ u : C^∞⟮𝓡 n, M; ℝ⟯, (L.1 (ContMDiffMap.ofReal u)).im = 0`), which characterizes the real vector fields inside the $\mathbb{C}$-derivations of $C^\infty(M, \mathbb{C})$.

## Source & Attribution

- **Title**: *Separation and symmetry on two dimensional manifolds*
- **Author(s)**: Štěpán Hudeček, Svatopluk Krýsl
- **Copyright**: Copyright © 2021 Štěpán Hudeček, Svatopluk Krýsl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09945 (`arXiv:2112.09945v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, remarks, and examples in Sections 1–3 of Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional manifolds* (`arXiv:2112.09945v1`, `main.tex` lines 1–504). Because $DO(M)$ is defined over $\mathbb{C}$ ($C^\infty(M, \mathbb{C})$), `theorem3_separation` includes the explicit hypothesis `IsRealPreserving L` (see `## Formalization Notes` and [Errata.lean](Papers/arxiv_2112_09945/Errata.lean)). All declarations live inside `namespace Papers.arxiv_2112_09945` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2112_09945.*`) |
|:--- |:--- |:--- |
| §2, Theorem 3 ODE reduction (lines 390–394, 410–415) | [LinearODE.lean](Papers/arxiv_2112_09945/LinearODE.lean) | `complexLinearODEOp`, `exists_contDiffOn_sol_complexLinearODEOp`, `exists_nonconstant_sol_complexLinearODEOp`, `complexLinearODEOp_cexp`, `eq_zero_on_of_complexLinearODEOp_zero_one` |
| §2, Differential operators & vector fields (lines 86–142) | [DifferentialOperators.lean](Papers/arxiv_2112_09945/DifferentialOperators.lean) | `SmoothCFun`, `DiffOp`, `smulDiffOp`, `IsFirstOrderHomogeneous`, `IsRealPreserving`, `vectorFieldDiffOp`, `exists_vectorFieldDiffOp_of_isFirstOrderHomogeneous`, `coordDiffOp_eq_zero_iff` |
| §2, Chart ball representation (lines 125–142) | [ChartCoordRepresentation.lean](Papers/arxiv_2112_09945/ChartCoordRepresentation.lean) | `restrOpen_mem_maximalAtlas`, `restrictChartFun`, `coordDiffOp_restrictChartFun`, `exists_ball_eq_coordDiffOp` |
| §2, Definitions 1, 2, 4, Lemma 2, Remarks (lines 147–184, 289–340) | [ChartSeparation.lean](Papers/arxiv_2112_09945/ChartSeparation.lean) | `NotChartDependFirst`, `NotChartDependLast`, `IsChartInvariantFirst`, `IsChartInvariantLast`, `lemma2_exp_chartInvariant`, `IsChartSeparated`, `IsChartSeparatedSolution`, `not_isChartSeparated_of_dim_one` |
| §2, Definition 3 & Lemma 1 (lines 225–283) | [DifferentialOperators.lean](Papers/arxiv_2112_09945/DifferentialOperators.lean) | `IsSymmetryOp`, `IsSimpleSymmetryOp`, `GeneratesOp`, `symmetryOp_mapsTo_ker` |
| §2, Theorem 3 & Remark (lines 350–415) | [SeparationTheorem.lean](Papers/arxiv_2112_09945/SeparationTheorem.lean) | `theorem3_separation_of_vectorField`, `theorem3_separation`, `theorem3_remark2_nonconstant_factors` |
| §2 Example 1 & §3 Polar Helmholtz analysis (lines 197–201, 421–443) | [PolarCoordinates.lean](Papers/arxiv_2112_09945/PolarCoordinates.lean) | `laplacianOp`, `helmholtzOp`, `rotSymmetryOp`, `rotSymmetryOp_isSimpleSymmetry_helmholtzOp`, `polarChart`, `restrictDiffOp_rotSymmetryOp_eq_coordPartial`, `restrictDiffOp_helmholtzOp_eq_polar`, `not_generatesOp_rotSymmetryOp_helmholtzOp` |
| §2 Example 1 & §3 Bessel separation (lines 195–216, 444–458) | [Helmholtz.lean](Papers/arxiv_2112_09945/Helmholtz.lean) | `polarExpTheta`, `polarReducedOp`, `example1_laplacian_exp_chartInvariant`, `example1_helmholtz_exp_chartInvariant`, `example1_reducedOp_nonunique`, `polarBesselRadialFun`, `helmholtzBesselFun`, `helmholtz_bessel_separated_solution`, `helmholtz_bessel_zero_order_nonconstant` |
| §2, Complex vs. real vector fields (lines 136, 357–362) | [Errata.lean](Papers/arxiv_2112_09945/Errata.lean) | `complexRotSymmetryOp`, `complexRotSymmetryOp_isFirstOrderHomogeneous`, `not_isRealPreserving_complexRotSymmetryOp`, `complexRotSymmetryOp_ne_vectorFieldDiffOp`, `complexRotSymmetryOp_counterexample` |
