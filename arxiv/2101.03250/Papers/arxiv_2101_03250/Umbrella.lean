module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_03250.Assumptions
public import Papers.arxiv_2101_03250.ConvergenceRates
public import Papers.arxiv_2101_03250.ErrataCounterexamples
public import Papers.arxiv_2101_03250.JumpPaths
public import Papers.arxiv_2101_03250.LambertAppendix
public import Papers.arxiv_2101_03250.LampertiSDE
public import Papers.arxiv_2101_03250.LampertiTransform
public import Papers.arxiv_2101_03250.PathwiseConstruction
public import Papers.arxiv_2101_03250.PoissonTail
public import Papers.arxiv_2101_03250.RegimeSwitchingIto
public import Papers.arxiv_2101_03250.Regularity
public import Papers.arxiv_2101_03250.SpacetimeIto
public import Papers.arxiv_2101_03250.StieltjesIntegral
public import Papers.arxiv_2101_03250.WongZakaiApprox

/-!
# Wong--Zakai Approximations with Convergence Rate for Regime-Switching SDEs

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Giang T. Nguyen and Oscar Peralta, *Wong--Zakai approximations with convergence
rate for stochastic differential equations with regime switching* (`arXiv:2101.03250v1`),
following `On_Wong_Zakai_approximations_for_MMSDE.tex`.

## Mathematical Scope

* All definitions, assumptions, lemmas, propositions, theorems, and remarks from Sections 1--6
  (including the Appendix) are proved unconditionally from `Mathlib`, `TauCeti`, and `PaperLib`
  under standard Lean axioms.
* **Stochastic calculus & Lamperti reduction (Sections 2--3.1)**: half-plane `[0, ∞) × ℝ`
  regularity (`Regularity.lean`), Riemann--Stieltjes bounded-variation calculus
  (`StieltjesIntegral.lean`), space-time `𝒞^{1,2}` Itô formulas (`SpacetimeIto.lean`),
  regime-switching Itô formulas and the Stratonovich integral limit (`RegimeSwitchingIto.lean`),
  uniform ellipticity/Lipschitz/growth analysis of `h_i`, `h_i^{-1}`, `∂₁^+ h_i`, `μ_i / σ_i`, and
  `μ_i^*` (`LampertiTransform.lean`), and the Lamperti SDE transformation (`LampertiSDE.lean`).
* **Pathwise construction & Wong--Zakai approximations (Sections 3.2--4.1)**: global ODE solver,
  càdlàg jump-epoch concatenation `S_t`, and pathwise uniqueness (`PathwiseConstruction.lean`),
  together with continuity and unique ODE / bounded-variation Stieltjes characterization of `X^λ_t`
  (`WongZakaiApprox.lean`).
* **Strong convergence rates, Theorem 1.1 & MMBM application (Sections 1, 4.2, 5, 6)**:
  Poisson-dominated super-exponential jump-tail bounds (`PoissonTail.lean`), Lambert-$W$ rate
  inversion (`LambertAppendix.lean`), inter-jump Grönwall stability, geometric jump-epoch error
  propagation, solution-coupled Theorem 1.1 (`wongZakai_mmsde_sol_convergence_rate`,
  `wongZakai_mmsde_sol_ae_tendsto`, `wongZakai_mmsde_sol_ae_tendsto_seq`), and the Section 6
  Markov-modulated Brownian motion / telegraph process specialization (`ConvergenceRates.lean`).
* **Statement discrepancies (`README.md#formalization-notes`, `ErrataCounterexamples.lean`)**: five
  statement
  discrepancies in `arXiv:2101.03250v1` are paired with compiling counterexamples on genuine
  carriers and sharp repaired statements.

## Module Map

* `Regularity.lean` (Section 2, lines 296--407): `partial1Within`, `partial1`, `partial2`,
  `partial22`, `IsC00HalfPlane`, `IsC11HalfPlane`, `IsC12HalfPlane`, `halfPlaneReflect`, linear
  growth, and Lipschitz classes.
* `Assumptions.lean` (Sections 2 & 3.1, lines 409--445): `HasSigmaBounds`, `RegimeSDEAssump1`,
  `RegimeSDEAssump2`, Stratonovich drift regularity/growth, and witnesses.
* `JumpPaths.lean` (Sections 2--4): `IsCadlagJumpPath`, `jumpTimesFinset`, `jumpEpoch`,
  `supNormOn`, and stopping times.
* `StieltjesIntegral.lean` (Sections 2 & 4.1): `riemannStieltjesBVIntegral`, Jordan decomposition
  continuity, and chain rule.
* `SpacetimeIto.lean` (Section 2, Theorem 2.1, lines 302--316): space-time `IsC12` Itô formula
  for `IsItoProcess` and bounded-variation paths.
* `RegimeSwitchingIto.lean` (Section 2, lines 318--376): Theorem 2.2 (`th:itoRS1`) and Remark 2.3
  Stratonovich integral limit (`eq:RSSI01`).
* `LampertiTransform.lean` (Sections 3.1 & 6.1): `lampertiH`, `lampertiHInv`, `lampertiDrift`,
  Lemma 6.1, Lemma 3.2, Assumption 3, and Lemma 4.2.
* `LampertiSDE.lean` (Sections 3.1 & 4.1): Theorem 3.1 (`th:Lamperti1`), Remark 3.1
  (`rem:Lamperti1`), and Eq. (4.3) (`eq:approx`).
* `PathwiseConstruction.lean` (Section 3.2, lines 544--608): global ODE solver, `lampertiFlowY`,
  `lampertiJumpSol`, Theorem 3.3 (`th:pathofL`), and SDE pathwise uniqueness.
* `PoissonTail.lean` (Section 3.1, lines 715--741): Assumption 4 (`ass:tailN`) and Lemma 3.2
  (`th:Poissonnlog1`) via canonical `ProbabilityTheory.IsStochasticallyDominated`.
* `LambertAppendix.lean` (Section 6.2, lines 1221--1269): Lemma 6.2 (`lem:Lambert1`) and
  Section 3.2 Lambert-$W$ cutoff asymptotics.
* `WongZakaiApprox.lean` (Section 4.1, lines 610--665): `wongZakaiApproxX`, continuity,
  Proposition 4.1 (`theo:Xlambda`), and `IsWongZakaiSDESol` uniqueness.
* `ConvergenceRates.lean` (Sections 1, 4.2, 5, 6): Lemma 4.4, Theorems 4.5--4.6, Prop 5.1,
  Theorem 1.1, telegraph process, and Section 6 MMBM convergence.
* `ErrataCounterexamples.lean` (Discrepancies 1--5): genuine-carrier counterexamples and sharp
  repairs for `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2101_03250

end Papers.arxiv_2101_03250
