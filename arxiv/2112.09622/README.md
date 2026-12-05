# On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization and Simulation of Regulating Valves in Gas Networks

Lean 4 formalization of `arXiv:2112.09622v1` (2021-12-17) inside `namespace Papers.arxiv_2112_09622`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional conjecture hypotheses.

## Source & Attribution

- **Title**: *On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization and Simulation of Regulating Valves in Gas Networks*
- **Author(s)**: Felix Hennings, Milena Petkovic, Tom Streubel
- **Copyright**: Copyright © 2021 Felix Hennings, Milena Petkovic, Tom Streubel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09622 (`arXiv:2112.09622v1`); arXiv math.OC (2021-12-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All mathematical definitions, differential/algebraic models, assumptions, observations, theorems, and structural claims in Sections 2–5 of `main_arxiv.tex` (together with the benchmark pipe-regulator-pipe path network parameters of Section 6, Figure 3) are formalized under standard Lean axioms. Empirical solver/SIMONE trajectory plots and error tables in Section 6 (as well as band-regulator and compressor extensions explicitly designated out of scope in Sections 3.3, 3.4, and 7) are numerical comparisons rather than theorem statements.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers.arxiv_2112_09622.PipePDE` | Sections 2.1, 2.3, 3.1 | `GasPipe`, Nikuradse friction & cross-section area (`PaperLib.Analysis.PipeFlow.Momentum`), real-gas state & velocity substitution, `bracketTerm` positivity for constant/AGA-linear/Papay gas factors, isothermal Euler PDE (`χ = 0, 1`) & velocity linearization, LR/trapezoidal/space-continuous discretizations & flow-pressure sensitivities |
| `Papers.arxiv_2112_09622.PipeNetwork` | Sections 2.2, 3.1 (Fig. 1), 6 (Fig. 3) | Kirchhoff nodal flow balance & pressure continuity on finite `Digraph`s, global mass conservation, `IsGasNetworkSolutionOn`, 3-element regulator sub-network `IsRegulatorSubnetworkSolOn` & inlet/outlet pressure-flow tendencies, 4-node benchmark path network witnesses |
| `Papers.arxiv_2112_09622.TargetValues` | Sections 3.2, 3.3, 5.2 (Obs. 5.2) | `ControlDirection`, `RegulatorMode`, `TargetValueType` (Table 1 priorities & directions), `OperationPoint`, extended-real (`WithTop ℝ`) & weak MILP satisfaction/violation/`ε`-tightness, canonical open/closed forcing, infinite `minQ` equivalence, `HasControllableTargetValues`, `IsPushingTargetValue`, Observation 5.2 (`exists_isPushingTargetValue_of_minQ_top`) |
| `Papers.arxiv_2112_09622.PrototypeODE` | Section 4 (`(4)`) | Prototype chasing ODE `IsPrototypeSolOn`, integrating-factor integral solution `prototypeSol`, ODE existence & uniqueness, constant-target exponential convergence, and `α → +∞` high-gain limit |
| `Papers.arxiv_2112_09622.SimulationModel` | Section 4 (`(5)`–`(7.ii)`) | `SimTargetValues`, nested `max`-`min` regulator vector fields (`stageOneRHS`, `stageTwoRHS`, `fullRegulatorRHS`), `IsSimRegulatorSolOn`, `IsSimRegulatorCoupledSolOn`, `IsLimitRegulatorState`, sharp Lipschitz constant `2`, check-valve forward flow invariance (`0 ≤ q(t)`), and complete steady-state mode characterization (`isLimitRegulatorState_iff`) |
| `Papers.arxiv_2112_09622.StablePushing` | Sections 5.1, 5.2 (Ass. 5.1, Thm. 5.3) | Big-M indicator reformulations (`indicator_one_le_iff_bigM`, `indicator_zero_le_iff_bigM`), `BasicRegulatorPoint`, `IsBasicRegulatorFeasible`, continuous monotone `RegulatorResponse`, `IsPerfectlyAdjusted`, Theorem 5.3 (`regulatorStateCharacterization_of_not_checkValve` & boundary-mode corollary), and concrete `p_ℓ < p_r` check-valve counterexample |
| `Papers.arxiv_2112_09622.ActiveModeReduction` | Sections 5.2 (Table 2), 5.3 (Thm. 5.4) | `StaPushCombi`, `staPushActive` (`9`), `staPushOpen` (`3`), `staPushClosed` (`3`), `staPushAll` (`15`), Table 2 completeness (`exists_staPushAll_of_perfectlyAdjusted`), `CombiTVConstraints`, Theorem 5.4 (`exists_open_closed_combi_of_active`), basic-regulator mode-covering corollaries, and `ε > 0` failure sharpness (`not_exists_open_closed_combi_of_pos_eps`) |
| `Papers.arxiv_2112_09622.MILPModel` | Section 5.3 (`(9a)`–`(9e)`) | Existing-subset combination sets `staPush*On`, single-step MILP feasibility `IsMILPStepFeasible` & exact one-hot `CombiTVConstraints` equivalence (`isMILPStepFeasible_iff_combi`), operating-range pressure bounds (`minPin_lb_le_mul`, `minPin_lb_le`, `le_maxPout_ub`), multi-step horizon `IsMILPHorizonFeasible`, and minimal target-value change count (`exists_min_delta_isMILPHorizonFeasible`) |
| `Papers.arxiv_2112_09622.LimitEquivalence` | Sections 4 & 5.2 | Bidirectional steady-state equivalence between the `α → +∞` simulation limit equation `(7.ii)` and `ε = 0` MILP feasibility (`isLimitRegulatorState_iff_exists_milpStepFeasible`), direct algebraic proof of Theorem 5.3 from `IsLimitRegulatorState` (`IsLimitRegulatorState.regulatorStateCharacterization`), and model-independent `p_ℓ < p_r` counterexample (`limitRegulatorState_lt_counterexample`) |
| `Papers.arxiv_2112_09622.NoRemoteAccess` | Section 5.3 | Bidirectional target-value embedding and zero-tolerance MILP mode characterization/covering (`noRemote_isPushing_characterization`, `noRemote_milpStepFeasible_modes`, `noRemote_exists_isMILPStepFeasible`) for regulators without remote access, plus joint multi-step horizon and tolerance witnesses (`milpHorizon_witness`) |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for the check-valve inequality direction note on Theorem 5.3 (`main_arxiv.tex`, line 551).

Source: Felix Hennings, Milena Petkovic, and Tom Streubel, *On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization and Simulation of Regulating Valves in Gas Networks*, `arXiv:2112.09622v1` (2021-12-17), `main_arxiv.tex`.

### 1. Theorem 5.3 (`main_arxiv.tex`, line 551): Reversed Check-Valve Inequality

- **Compiled statement (`main_arxiv.tex`, lines 550–557)**:
  > *"If a regulator $a$ is not closed due to its check valve, i.e., $p_\ell < p_r$, one of the following statements hold: 1) There is at least one target value $\tau$, called the stable target value, with higher priority than the pushing target value as well as opposing direction in terms of change in case of violation, such that $\tau$ is equal to its corresponding operation point quantity. 2) The regulator $a$ is fully open, i.e., in open mode, and the pushing target value is an opening target value. 3) The regulator $a$ [is] fully closed, i.e., in closed mode, and the pushing target value is a closing target value."*
- **Comparison with Section 3.3 (`main_arxiv.tex`, lines 418–421)**:
  Section 3.3 defines the check-valve condition as: *"automatically closes the regulator in case the right pressure rises above the left one, i.e. $p_\ell < p_r$. This action has a higher priority than all the target values and therefore happens independently of these. If the regulator is not closed by the check valve, $p_\ell \ge p_r$ holds."* Thus the parenthetical formula *"i.e., $p_\ell < p_r$"* in Theorem 5.3 reverses the intended inequality $p_\ell \ge p_r$.
- **Counterexample under $p_\ell < p_r$**:
  When $p_\ell < p_r$ (`OperationPoint.IsCheckValveClosed`), the check valve forces $q = 0$ independently of all target values. At the physical operation point $s = (40, 50, 0)$ with target values $\tau_{\mathrm{minPin}} = 35$, $\tau_{\mathrm{maxPout}} = 55$, $\tau_{\mathrm{maxPin}} = 100$, $\tau_{\mathrm{minPout}} = 40$, $\tau_{\mathrm{maxQ}} = 10$, and $\tau_{\mathrm{minQ}} = \infty$, the regulator is closed by its check valve ($40 < 50$, $q = 0$), $\mathrm{minQ}$ (an opening target value) is the unique violated and pushing target value, yet no higher-priority target value equals its operation-point quantity ($40 \ne 35, 100$; $50 \ne 55, 40$; $0 \ne 10$), the regulator is not in open mode ($p_\ell = 40 \ne 50 = p_r$, $o_0 = 0 \ne 1$), and the pushing target value is opening rather than closing. This counterexample is verified both on continuous monotone response curves (`Papers.arxiv_2112_09622.regulatorStateCharacterization_lt_counterexample` in `StablePushing.lean`) and directly on the algebraic $\alpha \to \infty$ simulation limit equation `(7.ii)` (`Papers.arxiv_2112_09622.limitRegulatorState_lt_counterexample` in `LimitEquivalence.lean`).
- **Formalized repair**:
  Replacing $p_\ell < p_r$ by the intended non-check-valve condition $p_\ell \ge p_r$ (`OperationPoint.IsNotCheckValveClosed`, matching the verbal phrase *"not closed due to its check valve"* and Section 3.3, line 421), Theorem 5.3 is proved both along continuous monotone response curves (`Papers.arxiv_2112_09622.regulatorStateCharacterization_of_not_checkValve` and `regulatorStateCharacterization_modes_of_not_checkValve` in `StablePushing.lean`) and directly from the algebraic limit equation `(7.ii)` (`Papers.arxiv_2112_09622.IsLimitRegulatorState.regulatorStateCharacterization` in `LimitEquivalence.lean`).
