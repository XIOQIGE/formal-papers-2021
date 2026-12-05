# Effective Thermal Equilibria in Stochastically Switching Langevin Systems

Lean 4 formalization of the mathematical theory, numerical optimization geometry, and physical
benchmark systems from Benjamin L. Walker and Katherine Newhall, *"Numerical computation of
effective thermal equilibrium in Stochastically Switching Langevin Systems"* (`arXiv:2104.13271v1`,
*Physical Review E* **105**, 064113, 2022), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Benjamin L. Walker and Katherine Newhall, *"Numerical computation of
effective thermal equilibrium in Stochastically Switching Langevin Systems"*, `arXiv:2104.13271v1`
(`DOI: 10.1103/PhysRevE.105.064113`):

None.

## Source & Attribution

- **Title**: *Numerical computation of effective thermal equilibrium in Stochastically Switching Langevin Systems*
- **Author(s)**: Benjamin L. Walker, Katherine Newhall
- **Copyright**: Copyright © 2021 Benjamin L. Walker, Katherine Newhall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13271 (`arXiv:2104.13271v1`); DOI: https://doi.org/10.1103/PhysRevE.105.064113; arXiv cond-mat.stat-mech (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, and proofs are formalized inside `namespace Papers.arxiv_2104_13271`
and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
custom axioms or `sorry`s.

- **Formalized mathematical content**: WKB asymptotic expansion of the coupled steady-state
  Fokker-Planck system (`O(1/ε)` pencil equation `M(x, p) u = 0`); Metzler and spectral-abscissa
  characterization of the switching-diffusion Hamiltonian `H(x, p)`; deterministic fixed-point
  structure `H(x, 0) = 0`, global coercivity lower bound `H(x, p) ≥ ‖p‖² + p · v̄(x)`, and Magnus
  first-order derivative `∇_p H(x, 0) = v̄(x)`; global convexity of `p ↦ H(x, p)` and its zero
  sublevel set; action path integrals and monotonicity along most-probable paths; climbing-string
  endpoint update decomposition, centered finite-difference tangent invariance, and equal-arclength
  discretization; exact 1D two-state analytical benchmark and strict momentum inequality
  `p(x) < -v̄(x)`; and the 2D three-bead polymer model (confinement, Gaussian excluded-volume
  repulsion, linear harmonic (Hookean) bonding, collinear invariant manifold, and censored
  exponential maximum-likelihood transition rate estimator).
- **Unformalized empirical/numerical content**: Floating-point PDE grid simulations, Monte Carlo
  trajectory sampling experiments, runtime benchmarks, and empirical plot data in Sections III–IV
  and Appendix A are outside the scope of deductive proof.

## Module Map

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2104_13271/WKBHamiltonian.lean` | Sec. II.A–B, App. B.1 | `fokkerPlanckSteadyOp`, `wkbAnsatz`, `pencilMatrix`, `switchingHamiltonian`, `wkbAnsatz_fokkerPlanck_expansion`, `tendsto_eps_mul_exp_fokkerPlanck_wkb`, `pencilMatrix_isMetzler`, `switchingHamiltonian_isDominantEigenvalue`, `det_pencilMatrix_eq_zero_of_switchingHamiltonian_eq_zero` |
| `Papers/arxiv_2104_13271/DeterministicEquilibria.lean` | Sec. II.B, App. B.2–B.3, App. C.1 | `deterministicDrift`, `IsDeterministicFixedPoint`, `switchingHamiltonian_zero`, `switchingHamiltonian_ge_normSq_add_dotProduct`, `switchingHamiltonian_eq_zero_iff_of_isDeterministicFixedPoint`, `magnusFirstOrderEigDeriv_pencilMatrix_zero_eq_deterministicDrift`, `hasDerivAt_switchingHamiltonian_zero_eq_deterministicDrift`, `projectedFallbackStep`, `newtonLagrangeStep`, `newtonLagrangeStep_quadApprox_eq_zero` |
| `Papers/arxiv_2104_13271/StringAndConvexity.lean` | Sec. II.B, Sec. II.D, App. C.2 | `convexOn_switchingHamiltonian`, `convex_sublevel_switchingHamiltonian`, `quasipotential_eq_pathIntegral`, `quasipotential_nonneg_along_mpp`, `climbingStringUpdate`, `climbingStringUpdate_orth`, `climbingStringUpdate_parallel`, `centeredDiffTangent`, `collinear_centeredDiffTangent_iff`, `stringEqualArcLength`, `stringEqualArcLength_linearInterp` |
| `Papers/arxiv_2104_13271/OneDimSwitching.lean` | Sec. III | `oneDimDriftOff`, `oneDimDriftOn`, `oneDimRateMatrix`, `oneDimStationaryDist`, `oneDimDeterministicDrift`, `det_oneDimPencilMatrix_eq`, `oneDim_quasipotentialMomentum_lt_deterministicMomentum`, `benchmark_quasipotentialMomentum_lt_deterministicMomentum_half` |
| `Papers/arxiv_2104_13271/ThreeBeadSystem.lean` | Sec. IV, App. A | `confinementForce`, `excludedVolumeForce`, `bondingForce`, `threeBeadDrift`, `threeBeadRateMatrix`, `threeBeadStationaryDist`, `threeBeadDrift_collinear_invariant`, `censoredExpMLE`, `censoredExpLogLikelihood_le_censoredExpMLE` |
