# Cantilevered, Rectangular Plate Dynamics by Finite Difference Methods (`arXiv:2110.03503`)

## Formalization Notes

The following typographical discrepancies appear in the displayed ghost-node formulas of Benjamin
Brown, *Cantilevered, Rectangular Plate Dynamics by Finite Difference Methods* (`arXiv:2110.03503`,
`main.tex`). Each discrepancy is verified by an explicit
counterexample theorem showing that the printed formula does not satisfy the governing finite-difference
boundary equation stated immediately preceding it in the preprint, and the formalization uses the
exact algebraic solution of the governing boundary equations.

1. **First-row free-edge ghost formula (`main.tex:219-220`, Section 2.2.1)**:
   Solving the discrete bending-moment equation
   $$\frac{\nu (W - 2O + E)}{dx^2} + \frac{N - 2O + S}{dy^2} = g_1(x, y)$$
   for the southern ghost value $S$ yields $+ g_1(x, y)\,dy^2$, whereas the displayed formula omits
   the mesh-spacing factor $dy^2$ and writes $+ g_1(x, y)$.
   - Formalized repair: `Papers.arxiv_2110_03503.freeEdgeFirstGhostS` and
     `Papers.arxiv_2110_03503.freeEdgeMomentResidualNS_eq_zero_iff_S`.
   - Counterexample: `Papers.arxiv_2110_03503.freeEdgeFirstGhostS_ne_paper` (for any $g \neq 0$
     and $dy^2 \neq 1$).

2. **Second-row free-edge ghost formula (`main.tex:237-239`, Section 2.2.2)**:
   Solving the discrete Kelvin-Kirchhoff shear equation
   $$\frac{SS - 2S + 2N - NN}{2\,dy^3} + \frac{(2 - \nu)(SE - NE - 2S + 2N + SW - NW)}{2\,dx^2\,dy} = h_1(x, y)$$
   for the second-row southern ghost value $SS$ yields $+ 2\,dy^3\,h_1(x, y)$, whereas the
   displayed formula omits the factor $2\,dy^3$ and writes $+ h_1(x, y)$.
   - Formalized repair: `Papers.arxiv_2110_03503.freeEdgeSecondGhostSS` and
     `Papers.arxiv_2110_03503.freeEdgeShearResidualNS_eq_zero_iff_SS`.
   - Counterexample: `Papers.arxiv_2110_03503.freeEdgeSecondGhostSS_ne_paper` (for any $h \neq 0$
     and $2\,dy^3 \neq 1$).

3. **Free-free corner formula for $SEE$ (`main.tex:274`, Section 2.2.3; repeated in `main.tex:319` and `main.tex:351`)**:
   In the closed-form solution of the seven-equation free-free corner system (``),
   the homogeneous part of $SEE$ is printed as
   $$\frac{(\nu - 2)(2O - W - 2SE + 2SW + 2SSE - SSW)\,dy^2}{dx^2} + (2SWW + 2SE - 2SW),$$
   with $-W$, $+2SSE$, inverted grid-spacing ratio $dy^2 / dx^2$, and $2SWW$ in place of $-2W$,
   $+SSE$, $dx^2 / dy^2$, and $SWW$.
   - Formalized repair: `Papers.arxiv_2110_03503.solveCornerGhost` and
     `Papers.arxiv_2110_03503.isCornerGhostSolution_iff_eq_solveCornerGhost`.
   - Counterexample: `Papers.arxiv_2110_03503.not_isCornerGhostSolution_paperReportedSEE0`.

4. **Pure-shear free-free corner formula for $NN$ (`main.tex:349`, Section 3)**:
   In the pure-shear corner system (``), the shear load term in $NN$ is printed as
   $- 2 H\,dx^3$ instead of $- 2 H\,dy^3$.
   - Formalized repair: `Papers.arxiv_2110_03503.solveCornerGhost_pureShear_eq`.
   - Counterexample: `Papers.arxiv_2110_03503.not_isCornerGhostSolution_paperReportedNNH`
     (for $H = 1$, $dx = 1/5$, $dy = 1/7$).

5. **Pure-shear free-free corner formula for $NNW$ (`main.tex:350`, Section 3)**:
   In the pure-shear corner system (``), the shear load term in $NNW$ is printed as
   $- 2 H\,dx^3$ instead of $- 2 H\,dy^3$.
   - Formalized repair: `Papers.arxiv_2110_03503.solveCornerGhost_pureShear_eq`.
   - Counterexample: `Papers.arxiv_2110_03503.not_isCornerGhostSolution_paperReportedNNWH`
     (for $H = 1$, $dx = 1/5$, $dy = 1/7$).

## Source & Attribution

- **Title**: *Cantilevered, Rectangular Plate Dynamics by Finite Difference Methods*
- **Author(s)**: Benjamin Brown
- **Copyright**: Copyright © 2021 Benjamin Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.03503 (`arXiv:2110.03503`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the finite-difference spatial discretization,
ghost-node boundary systems, first-order ODE reduction, and variational energy identities from
Benjamin Brown, *Cantilevered, Rectangular Plate Dynamics by Finite Difference Methods*
(`arXiv:2110.03503`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

- [`Papers/arxiv_2110_03503.lean`](Papers/arxiv_2110_03503/): Root module re-exporting all
  formalized components.
- [`FiniteDifferenceStencil.lean`](Papers/arxiv_2110_03503/FiniteDifferenceStencil.lean):
  - Rectangular grid parameters (`RectGrid`, `RectGrid.IsValid`, `RectGrid.dx`, `RectGrid.dy`,
    `RectGrid.nodeCoord`) from Section 1.2 and Section 6 (`Table 1`).
  - 13-point cardinal biharmonic stencil (`Stencil13`, `discreteLaplacian2D`,
    `discreteBiharmonic13`, `stencil13Biharmonic`, isotropic stencil weights `(20, -8, 2, 1)`,
    and exact polynomial consistency up to degree 4) from Section 1.2 (`fig:stencil`).
  - Clamped western boundary condition `E = W` (`clampedGhostResidual_eq_zero_iff`) from
    Section 2.1.
  - First-row and second-row free-edge ghost-node equations and exact solved formulas away from
    corners (`freeEdgeMomentResidualNS_eq_zero_iff_S`, `freeEdgeMomentResidualNS_eq_zero_iff_N`,
    `freeEdgeMomentResidualE_eq_zero_iff_E`, `freeEdgeShearResidualNS_eq_zero_iff_SS`,
    `freeEdgeShearResidualNS_eq_zero_iff_NN`, `freeEdgeShearResidualE_eq_zero_iff_EE`) from
    Sections 2.2.1–2.2.2.
- [`CornerGhostSystem.lean`](Papers/arxiv_2110_03503/CornerGhostSystem.lean):
  - Coupled $7 \times 7$ linear system (`IsCornerGhostSolution`, `cornerSystemMatrix`,
    `cornerSystemRhs`, `isCornerGhostSolution_iff_mulVec`) at the north-east free-free corner
    from Section 2.2.3 (``, `fig:nodeorder`) and Section 3 (``,
    ``).
  - Closed-form determinant $\det M = (1 - \nu^2) / (16\,dx^8\,dy^8)$ (`det_cornerSystemMatrix`)
    and non-singularity for $\nu \in (0, 1/2)$ (`det_cornerSystemMatrix_ne_zero`).
  - Exact closed-form solver (`solveCornerGhost`), uniqueness
    (`isCornerGhostSolution_iff_eq_solveCornerGhost`), specializations to zero, pure-moment, and
    pure-shear edge loads (`solveCornerGhost_zero_eq`, `solveCornerGhost_pureMoment_eq`,
    `solveCornerGhost_pureShear_eq`), and affine superposition (`solveCornerGhost_superposition`).
  - North-south reflection equivalence mapping the south-east free-free corner onto the
    north-east corner (`isSECornerGhostSolution_iff_reflect`,
    `isSECornerGhostSolution_iff_eq_solveSECornerGhost`).
- [`PlateDynamicsODE.lean`](Papers/arxiv_2110_03503/PlateDynamicsODE.lean):
  - Physical plate parameters (`CantileverPlate`, `CantileverPlate.Admissible`,
    `CantileverPlate.IsConservative`), time grid (`TimePartition`), and initial-condition grid
    sampling (`sampleGridInit`, `benchWInit`, `benchVInit`) from Section 1.2 and Section 6.
  - Continuous fourth-order cantilevered plate PDE (`plateInteriorResidual`,
    `SatisfiesCantileveredBC`) and pointwise equivalence with the first-order `(w, v)` system
    (`plateInteriorResidual_eq_zero_iff_firstOrder`) from Section 1.2 (``) and
    Section 4.
  - Full two-stage cantilevered ghost-node extension (`extendCantileveredGhost`) and affine
    superposition (`extendCantileveredGhost_add`, `extendCantileveredGhost_smul`).
  - Semi-discrete first-order ODE system on `2 * N` state coordinates (`N = (Nx - 1) * Ny`),
    affine superposition (`plateODEField_affine`), and equivalence with the second-order
    semi-discrete plate dynamics (`semiDiscreteSecondOrder_iff_firstOrderODE`) from Section 4.
- [`PlateEnergy.lean`](Papers/arxiv_2110_03503/PlateEnergy.lean):
  - Rectangular $L^2(\Omega)$ inner product (`rectInner`) and Kirchhoff-Love plate bilinear form
    `a(u, v)` (`plateBilinForm`), symmetry, coercivity (`plateBilinForm_ge_hessian`), and
    non-negativity (`plateBilinForm_nonneg`) from Section 5 (``).
  - Bending potential energy `U(w)`, kinetic energy `K(v)`, total mechanical energy `E(w, v)`,
    and exact evaluation `E(0, x) = Lx^3 Ly / 6` at the benchmark initial condition
    (`totalEnergy_benchInit`).
  - Kirchhoff-Love Green's integration-by-parts identity (`rectInner_biharmonic2D_eq_plateBilinForm`),
    energy balance rate formula (`hasDerivAt_totalEnergy`), exact energy conservation when
    $k_0 = k_1 = a_1 = a_2 = 0$ (`totalEnergy_conserved`), and monotone energy decay under
    frictional damping $k_0 \ge 0$ (`totalEnergy_antitone_damped`).
  - Discrete spatial grid energy functionals (`discretePotentialEnergy`, `discreteKineticEnergy`,
    `discreteTotalEnergy`) and non-negativity.

## Scope & Formalization Notes

- All mathematical definitions, finite-difference stencils, ghost-node linear systems,
  superposition principles, first-order ODE reductions, and energy conservation/dissipation
  theorems from `arXiv:2110.03503` are formalized and proved under standard Lean axioms.
- Appendix A (`sec:appendix`) references an external MATLAB script `plate2dCF.m` (not included in
  the arXiv TeX source bundle) invoking MATLAB's numerical `ode15s` integrator to produce the
  illustrative time-series plots in Figures 3–4; numerical time-stepping runs and figures are
  outside the scope of the formal mathematical theorems.
- Minor typographical scaling and index slips in five displayed ghost-node formulas in Sections 2
  and 3 of `arXiv:2110.03503` are documented with explicit counterexamples in
  `## Formalization Notes`.
