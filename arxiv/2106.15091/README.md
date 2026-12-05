# Formalization of *The Effect of Sensor Fusion on Data-Driven Learning of Koopman Operators* (`arXiv:2106.15091`)

## Formalization Notes

All citations refer to the compiled LaTeX source of *The Effect of Sensor Fusion on Data-Driven Learning of Koopman Operators* (`arXiv:2106.15091`, submitted/updated `2021-06-29`), traceable from `main.tex`.

---

### 1. Remark 1 and Case `(ii)` Rank Inequality in Theorem 1 (`theorems/theorem_category_1_output_alone.tex`)

#### 1a. Missing dictionary-independence hypothesis in Remark 1 (lines 62–64)

- **Printed statement**: Following Theorem 1, Remark 1 states:
  > *"The $\mathrm{rank}(W_h)\geq p$ only if $h(x)$ is linearly independent $\forall x \in \mathcal{M}$."*
- **Note**: As stated, the "only if" direction (`p ≤ rank(W_h) → LinearIndependent h` on `M`) does not hold without assuming that the lifting observables `ψ₁, ..., ψ_{nL}` are linearly independent on `M`. If `ψ` has linearly dependent components on `M`, `W_h` can have full row rank `p` even while the resulting output components `h = W_h ψ` are linearly dependent on `M`.
- **Lean counterexample**: `Papers.arxiv_2106_15091.remark1_counterexample` (`OutputSpan.lean`) constructs an analytic, nontrivial 1D system on `M = Set.univ : Set (Fin 1 → ℝ)` with `f = id`, `h(x) = ![x 0, 0]`, `ψ(x) = ![x 0, 0]`, `K = 1`, and `W_h = 1`. Here `R.Wh.rank = 2 ≥ p = 2` and `h(![1]) ≠ 0`, yet `{h₁, h₂}` is linearly dependent (`h₂ = 0`).
- **Formalized statements**:
  - Unconditional converse (`LinearIndependent h → rank(W_h) = p` and `p ≤ rank(W_h)`): `rank_eq_of_linearIndependent_output` and `le_rank_of_linearIndependent_output` (`OutputSpan.lean`).
  - Repaired forward direction assuming `LinearIndependent ℝ (fun j (x : M) ↦ R.ψ x.1 j)`: `linearIndependent_output_of_rank_eq_of_linearIndependent_psi` (`OutputSpan.lean`).

#### 1b. Typographical inequality flip in Case `(ii)` proof of Theorem 1 (line 54)

- **Printed statement**: In the proof of Case `(ii)` of Theorem 1, the text writes *"$W_{h\psi}$ has a full column rank $r>p$"*.
- **Formalization note**: Since $W_{h\psi} \in \mathbb{R}^{p \times r}$ with $r = \mathrm{rank}(W_h) \le \min(p, n_L)$, the full column rank satisfies `r ≤ p` (as used in `outputs_span_subspace_of_rank_lt` and `output_leakage_of_fullSVD` in `OutputSpan.lean`).

---

### 2. Corollary 5 (Full `K` vs. Observable Block `K_o`) and Remark 2 Stack Dimension Notation (`theorems/theorem_category.tex`)

#### 2a. Use of `K` instead of `K_o` in Corollary 5 (lines 67–76)

- **Printed statement**: Corollary 5 (the second corollary following Theorem 2) specializes $N = 0$ (where `ψ_o` is spanned by the instantaneous outputs `y_k = W_{ho} ψ_o(x_k)`) and writes:
  $$y_{k+1} = \begin{cases} W_{ho} K (W_{ho}^T W_{ho})^{-1} W_{ho}^T y_k, & p > n_o, \\ W_{ho} K W_{ho}^{-1} y_k, & p = n_o. \end{cases}$$
- **Note**: In the Kalman observable decomposition of Theorem 2, `W_{ho} ∈ ℝ^{p × n_o}` acts on the `n_o`-dimensional observable coordinates `ψ_o(x_{k+1}) = K_o ψ_o(x_k)`, where `K_o ∈ ℝ^{n_o × n_o}` is the top-left observable block of `T⁻¹ K T` (`K ∈ ℝ^{n_L × n_L}`).
  1. When `n_o < n_L`, the matrix product `W_{ho} K` is not conformable (`p × n_o` vs. `n_L × n_L`).
  2. Even when `n_o = n_L`, `W_{ho} = W_h T` and `K_o = T⁻¹ K T`, so `W_{ho} K W_{ho}⁻¹ = W_h T K T⁻¹ W_h⁻¹` differs from the true output update `W_{ho} K_o W_{ho}⁻¹ = W_h K W_h⁻¹` whenever `T` does not commute with `K` (likewise for the Moore–Penrose projection when `p > n_o`).
  3. The reduction also requires `rank(W_{ho}) = n_o` (so `W_{ho}ᵀ W_{ho}` is invertible; this holds automatically when `N = 0` suffices in the observable decomposition, i.e., `rank(W_h) = n_o`).
- **Lean counterexamples**:
  - `Papers.arxiv_2106_15091.corollary2_printed_K_counterexample` (`Observability.lean`, `p = n_o = 2`): constructs a completely observable 2D linear system (`K = diag(1, 2)`, `W_h = I₂`) and valid similarity transform `T = [[0, 1], [1, 0]]` (`K_o = diag(2, 1)`, `W_{ho} = T`) where the amended formula holds everywhere while `(W_{ho} * R.K * W_{ho}⁻¹) *ᵥ h(x₀) ≠ h(f(x₀))` at `x₀ = ![1, 0]`.
  - `Papers.arxiv_2106_15091.corollary2_printed_K_counterexample_gt` (`Observability.lean`, `p = 3 > n_o = 2`): constructs the corresponding `p > n_o` counterexample with `W_h = [I₂; 0]` where the printed `W_{ho} * R.K * (W_{ho}ᵀ * W_{ho})⁻¹ * W_{ho}ᵀ` fails at `x₀ = ![1, 0]` while replacing `R.K` by `K_o` holds everywhere.
- **Amended statements**: `output_dynamics_horizon_zero` (general `p ≥ n_o`), `output_dynamics_horizon_zero_eq` (`p = n_o`), and `ockoopman_output_dynamics_horizon_zero` (`Observability.lean`).

#### 2b. Stacked output dimension `Np` vs. `(N + 1)p` in Theorem 2 and Remark 2 (lines 35, 40, 58)

- **Printed statement**: While line 7 of `theorems/theorem_category.tex` correctly writes $W_\psi \in \mathbb{R}^{n_o \times (N+1)p}$ for the `N + 1` time steps `[y_k^T, y_{k+1}^T, ..., y_{k+N}^T]^T`, lines 35, 40, and 58 (Theorem 2 proof and Remark 2) write $Np$ in place of $(N+1)p$ for the row count of $\mathcal{O}$ and ambient dimension of the delay vector.
- **Formalization note**: `delayEmbeddedOutput`, `horizonObservabilityMatrix`, and `delayEmbedding_dim_obstruction` in `Observability.lean` consistently use `(N + 1) * p`.

---

### 3. Sign Discrepancies in Affine Scaling Equations (Proposition 3, Equations (34)–(35), `theorems/theorem_scaling.tex`)

- **Printed statement**: In Proposition 3, under invertible affine transformations $\tilde{x} = P x + b$ and $\tilde{y} = Q y + c$, Equations (34) and (35) print:
  $$\tilde{K} = \begin{bmatrix} P K_{11} P^{-1} & P K_{12} & (\mathbb{I} - P K_{11} P^{-1}) b \\ K_{21} P^{-1} & K_{22} & K_{21} P^{-1} b \\ 0 & 0 & 1 \end{bmatrix}, \qquad \tilde{W}_h = \begin{bmatrix} Q W_{h1} P^{-1} & Q W_{h2} & (Q W_{h1} P^{-1} b + c) \end{bmatrix}.$$
- **Note**: Substituting $x_k = P^{-1}\tilde{x}_k - P^{-1}b$ into $\varphi(x_{k+1}) = K_{21} x_k + K_{22} \varphi(x_k)$ and $\tilde{y}_k = Q (W_{h1} x_k + W_{h2} \varphi(x_k)) + c$ introduces a **minus** sign on the $P^{-1} b$ shift in both the `(2, 3)` block of $\tilde{K}$ and the third block of $\tilde{W}_h$:
  $$\tilde{K}_{2,3} = -K_{21} P^{-1} b, \qquad \tilde{W}_{h,3} = -Q W_{h1} P^{-1} b + c.$$
- **Lean counterexample**: `Papers.arxiv_2106_15091.prop3_printed_sign_counterexample` (`ExamplesAndErrata.lean`) constructs an explicit 2D coupled nonlinear OC-KO (`f(x) = ![2 x₀, x₁ + x₀²]`, `h(x) = ![2 x₀ + x₁ + x₀²]`, `φ(x) = ![x₀ + x₀²]`) with `K₂₁ ≠ 0`, `Wh₁ ≠ 0`, invertible diagonal `P, Q`, and nonzero shifts `b, c`. At `z₀ = 0`, both printed `+`-sign formulas fail (`prop3ScaledK 1` and `prop3ScaledWh 1`), while the repaired `-`-sign formulas (`prop3ScaledK (-1)` and `prop3ScaledWh (-1)`) satisfy the OC-KO equations everywhere on the transformed domain.
- **Amended statements**: `repairedScaledOCKoopmanRep` (`ExamplesAndErrata.lean`) and `affine_scaling_ockoopman` (`AffineScaling.lean`).

---

### 4. Modeling Scope Notes

#### 4a. Exact zero-residual linear-subspace formulation of Theorem 3 (`EquivalenceAndScaling.lean`)

- While the paper states Theorem 3 in terms of the equivalence of the direct and sequential OC-DMD optimization problems (Equations (28) and (29)), its proof assumes an exact zero-residual minimal state-inclusive OC-KO realization and constructs linear coordinate transformations between the lifted dictionaries.
- Accordingly, our formalization (`directOCDMDLoss_eq_seqOCDMDLoss_add`, `direct_ocKoopmanRep_step1_state_split`, `direct_ocKoopmanRep_step2_output_split`, `direct_ocKoopmanRep_to_seqOCKoopmanRep`, and `equivalence_direct_sequential_ocdmd`) establishes the Frobenius-loss splitting identity together with the exact zero-residual equivalence for state-inclusive OC-KO realizations given pre-specified linear sub-dictionaries $\varphi_x = T_{11}\varphi_{y^*}$ and $\varphi_y = L\varphi_{y^*}$ (with full-row-rank stacked matrix $\begin{bmatrix} T_{11} \\ L \end{bmatrix}$), rather than general nonzero-residual optimization problems (28)–(29).

#### 4b. Vector-field and forward-Euler discretization in Examples 2 and 3 (`ExamplesAndErrata.lean`)

- In Section 6, the nonlinear MEMS resonator (Example 2) and two-state activator–repressor oscillator (Example 3) are specified as continuous-time ODEs sampled numerically at $\Delta t = 0.5\,\text{s}$.
- In `ExamplesAndErrata.lean`, Proposition 1 (`analytic_exists_stateInclusive_ocKoopman`) is applied to the real-analytic continuous-time ODE vector fields (`memsVectorField`, `actRepVectorField`) and their 1-step forward Euler maps (`memsEulerMap`, `actRepEulerMap`), rather than to the exact sampled continuous-time ODE flow map at $\Delta t = 0.5\,\text{s}$.

## Source & Attribution

- **Title**: *The Effect of Sensor Fusion on Data-Driven Learning of Koopman Operators*
- **Author(s)**: Shara Balakrishnan, Aqib Hasnain, Rob Egbert, Enoch Yeung
- **Copyright**: Copyright © 2021 Shara Balakrishnan, Aqib Hasnain, Rob Egbert, Enoch Yeung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15091 (`arXiv:2106.15091`, submitted/updated `2021-06-29`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `arXiv:2106.15091`, together with the governing dynamical/output equations, analyticity and OC-KO existence theorems, exact finite-closure OC-KO constructions, modal decompositions, causal-jump time-delay OC-KO liftings, and intended-domain non-vacuity witnesses for all three systems in Section 6, are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or custom axioms.

The empirical computational experiments reported in Section 6 — synthetic trajectory generation, neural-network training in TensorFlow with the Adagrad optimizer and ELU activations, hyperparameter grid search, and numerical $r^2$ / Pearson correlation evaluation tables and figures (the numerical examples table and Figures 1–7) — are outside the scope of formal deductive verification in Lean.

Three statement discrepancies discovered in the compiled preprint, together with two modeling scope notes, are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Overview & Section Mapping

| Module | Source sections / `.tex` files | Contents & main declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2106_15091/Defs.lean) | `sections/2_BasicIdea.tex`, `sections/3_MathematicalPreliminaries.tex`, `sections/5_ocdeepDMD.tex` | State/output trajectories (`stateTrajectory`, `outputTrajectory`), `KoopmanRep`, `OCKoopmanRep`, state-inclusive dictionaries (`stateInclusiveObs`, `IsStateInclusive`), `koopmanCompositionOp`, `IsKoopmanEigenfunctionOn`, modal decomposition (`koopman_modal_decomposition`, `koopman_matrix_modal_decomposition`), factor and smooth conjugacy (`IsFactorConjugate`, `eigenfunctionEquivOfDiffeoConjugate`), OC-DMD Frobenius objectives (`directOCDMDLoss`, `seqOCDMDStateLoss`, `seqOCDMDOutputLoss`, `seqOCDMDClosureLoss`), and `SeqOCKoopmanRep`. |
| [`OutputSpan.lean`](Papers/arxiv_2106_15091/OutputSpan.lean) | `sections/4_ocKoopman.tex`, `theorems/theorem_category_1_output_alone.tex` | Theorem 1 (`outputs_span_lifting_of_full_col_rank`, `outputs_span_subspace_of_rank_lt`, `output_leakage_of_fullSVD`, `outputs_span_lifting_dichotomy`); Remark 1 (`rank_eq_of_linearIndependent_output`, `linearIndependent_output_of_rank_eq_of_linearIndependent_psi`, `remark1_counterexample`); Corollaries 1 & 2 on projected/square output smooth conjugacies (`projectedOutput_diffeo_conjugate`, `squareOutput_diffeo_conjugate`); Corollary 3 on strict admissibility inclusion `K_{f,h} ⊂ K_f` (`admissibleKOs`, `admissibleOCKOs`, `admissibleOCKOs_ssubset_admissibleKOs`, `IsKoopmanEigenfunctionOn.mul`, `product_eigenfunction_not_in_admissibleOCKOs`). |
| [`Observability.lean`](Papers/arxiv_2106_15091/Observability.lean) | `sections/4_ocKoopman.tex`, `theorems/theorem_category.tex` | Theorem 2 finite-horizon observability matrices, delay embeddings (`delayEmbeddedOutput`, `horizonObservabilityMatrix`), and Kalman observable decomposition smooth conjugacy (`ockoopman_observable_decomp_diffeo`); Remark 2 on dimension obstruction (`delayEmbedding_dim_obstruction`); Corollary 4 full-observability basis recovery (`observable_full_basis_of_observabilityRank_eq`); and amended Corollary 5 horizon-zero output dynamics (`output_dynamics_horizon_zero`, `output_dynamics_horizon_zero_eq`, `ockoopman_output_dynamics_horizon_zero`, `corollary2_printed_K_counterexample`, `corollary2_printed_K_counterexample_gt`). |
| [`AnalyticExistence.lean`](Papers/arxiv_2106_15091/AnalyticExistence.lean) | `sections/4_ocKoopman.tex`, `theorems/lemma_invariant_dictionary.tex`, `theorems/theorem_existence_of_Kx_Wh_f_analytic.tex` | Lemma 1 invariant monomial dictionary (`monomialDictionary`, `monomialDictionary_mul_mem`, `monomialDictionary_finset_prod_mem`), infinite-dimensional state-inclusive OC-KO representations (`InfStateInclusiveOCKoopmanRep`), Proposition 1 existence for real-analytic `(f, h)` via multivariable Cauchy–Taylor expansions (`analytic_exists_stateInclusive_ocKoopman`, `analytic_exists_stateInclusive_ocKoopman_zero`), and a non-polynomial rational benchmark witness (`exists_infStateInclusiveOCKoopmanRep_rational`). |
| [`EquivalenceAndScaling.lean`](Papers/arxiv_2106_15091/EquivalenceAndScaling.lean) | `sections/5_ocdeepDMD.tex`, `theorems/theorem_split_optimization.tex` | Proposition 2 coordinate chart completion on $C^r$ manifolds and Euclidean domains via the Inverse Function Theorem (`coordinate_chart_completion_manifold`, `coordinate_chart_completion_euclid`); Theorem 3 Frobenius loss splitting (`directOCDMDLoss_eq_seqOCDMDLoss_add`), two-step block decoupling (`direct_ocKoopmanRep_step1_state_split`, `direct_ocKoopmanRep_step2_output_split`), and full equivalence (`direct_ocKoopmanRep_to_seqOCKoopmanRep`, `equivalence_direct_sequential_ocdmd`). |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2106_15091/ExamplesAndErrata.lean) | `sections/6_SimulatedResults.tex`, `example_systems/*.tex`, `theorems/theorem_scaling.tex` | Example 1 finite-closure system (`ex1Dyn`, `ex1Output`, `ex1StateKoopmanRep`, `ex1_no_three_dim_ockoopman`, `ex1SeqOCKoopmanRep`, `ex1_matrix_modal_decomp`, `ex1_benchmark_modal_decomp`, `ex1_nonvacuity_theorems1_2`), Example 2 MEMS resonator (`memsVectorField`, `memsEulerMap`, `memsOutput`, `mems_exists_infStateInclusiveOCKoopmanRep`), Example 3 activator-repressor clock and causal-jump delay OC-KO (`actRepVectorField`, `actRepOutput`, `actRep_exists_infStateInclusiveOCKoopmanRep`, `OCKoopmanRep.liftCausalJump`, `OCKoopmanRep.liftCausalJumpStacked`, `causalJump6_ockoopman_spec`), and repaired affine scaling + sign counterexample (`repairedScaledOCKoopmanRep`, `prop3_printed_sign_counterexample`). |
| [`AffineScaling.lean`](Papers/arxiv_2106_15091/AffineScaling.lean) | `sections/5_ocdeepDMD.tex`, `theorems/theorem_scaling.tex`, `example_systems/system_theoretical_closure.tex` | Affine smooth diffeomorphic conjugacy (`prop3AffineDiffeo`, `prop3StateAffineDiffeo_isSmoothConjugacy`), unit eigenvalue theorem (`prop3ScaledK_det_one_sub_eq_zero`, `prop3ScaledK_exists_fixed_eigenvector`, `prop3ScaledK_hasEigenvalue_one`), full Proposition 3 theorem (`affine_scaling_ockoopman`), and joint intended-domain non-vacuity witnesses on Example 1 for Proposition 2 (`ex1_prop2_coordinate_chart_nonvacuity`), Theorem 3 (`ex1_thm3_equivalence_nonvacuity`), and Proposition 3 (`ex1_prop3_scaled_nonvacuity`). |
| `Papers.arxiv_2106_15091` | All sections | Root umbrella module (`Papers/arxiv_2106_15091.lean`) re-exporting all seven submodules under `Papers.arxiv_2106_15091`. |

## Highlights & Non-Vacuity Coverage

- **Canonical carriers throughout**: Koopman operators act via `Dynamics.Semigroup.discreteKoopmanLinearMap`, smooth conjugacies use `Diffeomorph.IsSmoothConjugacy` on Banach/Euclidean manifolds, SVD reductions use `Matrix.FullSVD`, observability decompositions build on `Matrix.exists_kalman_observable_decomposition` and `Matrix.unobservableSubmodule`, and analytic existence uses `AnalyticOnNhd` and multivariable `Complex.hasSum_holomorphicTaylorCoeff`.
- **Joint intended-domain non-vacuity**: Every major theorem is instantiated on explicit non-degenerate systems satisfying all hypotheses simultaneously:
  - Output-span dichotomy, strict inclusion `K_{f,h} ⊂ K_f`, eigenfunction-product separation, and observable decomposition conjugacy on Example 1 (`ex1_nonvacuity_theorems1_2`).
  - Coordinate chart completion around `![1, 1]` for `h(x) = x₀ x₁` (`ex1_prop2_coordinate_chart_nonvacuity`).
  - Sheared non-block-triangular 5D direct OC-KO equivalence to sequential OC-KO with zero direct and sequential OC-DMD losses (`ex1_thm3_equivalence_nonvacuity`).
  - Affine standardization of Example 1 with nontrivial `P`, `b`, `Q`, `c` producing a 6D OC-KO with unit eigenvalue `λ = 1` (`ex1_prop3_scaled_nonvacuity`).
  - Non-polynomial real-analytic OC-KO existence on a rational system (`exists_infStateInclusiveOCKoopmanRep_rational`), the MEMS capacitive actuator (`memsBenchmark_exists_infStateInclusiveOCKoopmanRep`), and the activator-repressor oscillator (`actRepBenchmark_exists_infStateInclusiveOCKoopmanRep`) with 6-step causal-jump delay lifting (`causalJump6_ockoopman_spec`).
