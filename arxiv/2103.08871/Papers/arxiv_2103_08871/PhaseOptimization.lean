module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.PhaseOptimization.Defs
public import Papers.arxiv_2103_08871.PhaseOptimization.Quantization
public import Papers.arxiv_2103_08871.PhaseOptimization.ParticleSwarm

/-!
# RIS Phase-Shift Optimization and Adaptive Particle Swarm Optimization

Umbrella module re-exporting the Section IV (`arXiv:2103.08871v2`, Eq. (24), Algorithms 1–2)
and Section V RIS phase-shift optimization and adaptive particle swarm optimization modules:

* `Papers.arxiv_2103_08871.PhaseOptimization.Defs` — continuous/half-open/discrete phase sets,
  PSO minimization fitness `psoFitness`, adaptive inertia state `AdaptiveInertiaRule`,
  `adjustAdaptiveInertia`, `clampedAdaptiveInertia`, `risContinuousBox`, `boxProjectPhase`,
  `clampVelocity`, `paperMaxVelocity`, and `paperSwarmCoeffs`.
* `Papers.arxiv_2103_08871.PhaseOptimization.Quantization` — feasible-set geometry,
  bit-width monotonicity (`discretePhaseSet_mono`, discrete-vs-continuous global optimum bounds),
  Euclidean and wrapped circle-metric phase quantization, and optimizer equivalence.
* `Papers.arxiv_2103_08871.PhaseOptimization.ParticleSwarm` — Hilbert-projected PSO,
  velocity-clamped PSO, literal unclamped Algorithm 2 (`unclampedAdaptivePSOStep`,
  `unclampedAdaptivePSOTrajectory`), `[0.1, 1.1]`-clamped adaptive PSO (`adaptivePSOTrajectory`),
  monotone sum-rate ascent, and quantized PSO phase extraction.

## References

* Jianxin Dai, Yuanyuan Wang, Cunhua Pan, Kangda Zhi, Hong Ren, and Kezhi Wang,
  "Reconfigurable Intelligent Surface aided Massive MIMO Systems with Low-Resolution DACs",
  `arXiv:2103.08871v2` (2021), Section IV and Section V.
-/
