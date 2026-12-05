# Geometric Methods for Efficient Planar Swimming of Copepod Nauplii (`arXiv:2104.09610v1`)

## Formalization Notes

### Proposition 3.5 typographical discrepancies

Two typographical discrepancies appear in Proposition 3.5 (lines 554–588 of `copepod_draft_v.arxiv.afterreviews.tex` in `arXiv:2104.09610v1`):

1. **Printed fifth-coordinate coefficient `-102 c₂` in `p¹(t)` (`copepod_draft_v.arxiv.afterreviews.tex`, line 570)**:
   - *Source statement*: For the singular abnormal extremal family `(q¹(t), p¹(t))` on `S₁`, the fifth coordinate of `p¹(t)` is printed as
     `p₅¹(t) = (1/36) [(-10 c₁ - 5 c₂) cos((2/5)t + φ₀) + (5 c₁ - 102 c₂) sin((2/5)t + φ₀)]`.
   - *Discrepancy*: With the coefficient `-102 c₂`, `(q¹₊(t), p¹(t))` satisfies neither the abnormal orthogonality condition `⟪p, F₂(q)⟫ = 0` (Eq. (16)) nor Hamilton's adjoint equation `ṗ₅ = -∂H_a/∂θ₂` when `c₂ ≠ 0`. In [`ErrataCounterexamples.lean`](Papers/arxiv_2104_09610/ErrataCounterexamples.lean), [`printedAbnormalP1_violates_abnormal2`](Papers/arxiv_2104_09610/ErrataCounterexamples.lean) shows that for `n = 0`, `x₀ = y₀ = φ₀ = 0`, `(c₁, c₂) = (0, 1) ≠ (0, 0)` at `t = 5π / 4`, `⟪p¹(5π/4), F₂(q¹₊(5π/4))⟫ = -23 / 9 ≠ 0`, and [`printedAbnormalP1_violates_adjoint_ode`](Papers/arxiv_2104_09610/ErrataCounterexamples.lean) shows that at `t = 0`, `ṗ₅¹(0) = -17 / 15 ≠ -1 / 9 = -∂H_a/∂θ₂`.
   - *Repair*: Replacing `-102 c₂` with `-10 c₂` (so that `p₄¹ + p₅¹ = p₃¹`) restores both `⟪p, F₂(q)⟫ = 0` and all five components of Hamilton's adjoint system for all `(c₁, c₂) ≠ (0, 0)`, `n ∈ ℤ`, and `t ∈ ℝ`, as proved in [`abnormalCostateP1Plus`](Papers/arxiv_2104_09610/AbnormalExtremals.lean) and [`abnormalCurveQ1_plus_isAbnormal`](Papers/arxiv_2104_09610/AbnormalExtremals.lean).

2. **Single printed costate `p¹(t)` applied to both branches `θ₂ = t ± 2 arctan 2 - 2π n` (`copepod_draft_v.arxiv.afterreviews.tex`, lines 557–571)**:
   - *Source statement*: Proposition 3.5 writes `q¹(t)` with both signs `±` (`θ₂ = t ± 2 arctan 2 - 2π n`) while listing a single costate formula `p¹(t)` for both branches.
   - *Discrepancy*: Even after correcting `-102 c₂` to `-10 c₂`, `p¹(t)` satisfies `⟪p, F₁(q)⟫ = 0` (Eq. (15)) and `⟪p, F₂(q)⟫ = 0` (Eq. (16)) only along the `+` branch `θ₂ = t + 2 arctan 2 - 2π n`. Along the `-` branch `θ₂ = t - 2 arctan 2 - 2π n`, [`printedAbnormalP1_violates_minus_branch`](Papers/arxiv_2104_09610/ErrataCounterexamples.lean) shows that for `n = 0`, `x₀ = y₀ = φ₀ = 0`, `(c₁, c₂) = (1, 0) ≠ (0, 0)` at `t = 0`, `⟪p¹(0), F₁(q¹₋(0))⟫ = 4 / 45 ≠ 0`.
   - *Repair*: Along the `-` branch, the paired abnormal costate has `s = -1` sign flips in the `c₁`-cos and `c₂`-sin terms (`abnormalCostateP1Minus` in [`AbnormalExtremals.lean`](Papers/arxiv_2104_09610/AbnormalExtremals.lean)), which satisfies all abnormal extremal equations identically as proved in [`abnormalCurveQ1_minus_isAbnormal`](Papers/arxiv_2104_09610/AbnormalExtremals.lean).

### Modeling and domain conventions

3. **Positive definiteness of the `n`-leg resistance matrix `M` in Eq. (3) (Section 2.2)**:
   - Section 2.2 displays the `n`-leg resistance matrix `M` (Eq. (3)) with constant bottom-right entry `M_{3,3} = 2` and remarks that `M` is symmetric and positive definite. With `M_{3,3} = 2`, `M` is indeed symmetric and positive definite for `1 ≤ n ≤ 2` (covering both the one-legged model of Theorem 3.1 and the two-legged model analyzed throughout the paper), but fails positive definiteness for `n = 0` (where the upper-left `2 × 2` block is zero) and for `n ≥ 4` (including `n = 6`, e.g., when all `αᵢ = 0`, the `(2, 3)` principal minor is `2 · (2n) - n² = n(4 - n) ≤ 0`). In [`Model.lean`](Papers/arxiv_2104_09610/Model.lean), `resistanceMatrix_posDef` therefore explicitly restricts to `1 ≤ n ≤ 2`.

4. **Compact control domain, time normalization, and fixed-horizon formulation in Theorem 2.1**:
   - Theorem 2.1 is stated in the paper for unbounded controls `u : [t₀, t_f] → ℝ²`, endpoint manifolds `M₀, M₁ ⊆ ℝ⁵`, and pointwise Hamiltonian conditions, with a remark that the fixed-horizon problem on `[0, 2π]` satisfies `H|_* = -p₆*` (constant).
   - In [`MaximumPrinciple.lean`](Papers/arxiv_2104_09610/MaximumPrinciple.lean), `copepod_pontryagin_maximum_principle_freeHorizon` and `copepod_pontryagin_maximum_principle_fixedHorizon` lift the 5D system to a 6D augmented system and invoke the nonlinear Pontryagin Maximum Principle for measurable controls: (a) admissible controls take values in an arbitrary compact ball `Metric.closedBall 0 R` (`R > 0`); (b) the initial time is normalized to `t₀ = 0` (matching the paper's transversality notation `p*(0) ⊥ T_{q*(t₀)} M₀`); (c) endpoint constraints generalize `M₀ × M₁` to a closed set `C₅ ⊆ ℝ⁵ × ℝ⁵` via the Mordukhovich inner limiting normal cone; (d) Hamiltonian maximization and (in the free-horizon case) Hamiltonian vanishing hold almost everywhere (`∀ᵐ t`); and (e) the fixed-horizon `[0, 2π]` theorem establishes the adjoint ODE, transversality, and a.e. Hamiltonian maximization without asserting the remark's constancy identity `H = const`.

5. **Explicit reparametrization scaling and constraint-manifold hypotheses in Proposition 3.9**:
   - Proposition 3.9 introduces the control-free reduced abnormal Hamiltonian `H̃_a(q, p) = ⟪p, F₁⟫ ⟪p, F₅⟫ - ⟪p, F₂⟫ ⟪p, F₄⟫` off the singular set `S` by scaling `H_a`.
   - In [`AbnormalHamiltonian.lean`](Papers/arxiv_2104_09610/AbnormalHamiltonian.lean), the forward results (`off_singular_abnormal_reduced_hamiltonian`, `off_singular_abnormal_reduced_hamiltonian_of_F5`, `off_singular_abnormal_reduced_hamiltonian_exists_scaling`) make explicit the pointwise reparametrization scaling factor relating the original abnormal trajectory to the Hamiltonian system of `H̃_a`. In the converse (`abnormalExtremal_of_reducedAbnormalHamiltonian`), the formalization makes explicit the constraint-manifold hypotheses required for a Hamiltonian trajectory of `H̃_a` to be an abnormal extremal: `p ≠ 0` and `⟪p, F₁⟫ = ⟪p, F₂⟫ = ⟪p, F₃⟫ = 0`.

## Source & Attribution

- **Title**: *Geometric methods for efficient planar swimming of copepod nauplii*
- **Author(s)**: Jonas Balisacan, Monique Chyba, Corey Shanbrom, George Wilkens
- **Copyright**: Copyright © 2021 Jonas Balisacan, Monique Chyba, Corey Shanbrom, George Wilkens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.09610 (`arXiv:2104.09610v1`); DOI: https://doi.org/10.3390/mi12060706; Micromachines 12 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, equations, theorems, propositions, corollaries, and explicit examples in `copepod_draft_v.arxiv.afterreviews.tex` (`arXiv:2104.09610v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Slender-Body Stokes Model & Control Vector Fields (`Model.lean`)**: Configuration states `(x, y, φ, θ₁, θ₂)` in `EuclideanSpace ℝ (Fin 5)`, non-overlap angular constraints (Eqs. (1) and (13)), `3 × 3` resistance matrix `M` (Eq. (3)) and force vectors `K_i` (Eqs. (2) and (5)), positive definiteness of `M` for `1 ≤ n ≤ 2`, explicit two-legged control vector fields `F₁, F₂` (Eqs. (9) and (10)), `C^∞` smoothness, leg-exchange symmetry, translation invariance, `SE(2)` rotational equivariance, and time-reversibility.
- **One-Leg No-Go Theorem & Triangular Stroke (`OneLegAndTriangle.lean`)**: Theorem 3.1 proving that any periodic stroke (`θ(0) = θ(T)`) of a one-legged copepod yields zero net rotation and zero net planar displacement, while a two-legged copepod achieves nonzero rotation; Example 3.2 constructing the piecewise-linear triangular stroke with closed-form orientation `φ(t)`, net rotation `φ(2π) - φ(0) = -π / 6`, and mechanical energy `6π`.
- **Iterated Lie Brackets & Singular Locus (`LieBrackets.lean`)**: Bisector-frame calculus for `F₃ = [F₁, F₂]` through `F₁₀ = [F₁, F₆]`, closed-form `5 × 5` determinant formula (Eq. (14)), decomposition into the singular strata `S₁` (`cos²(ψ/2) = 1/5`) and `S₂` (`sin(ψ/2) = 0`), rank-5 bracket nondegeneracy on `S₁` and `S₂`, and `4 × 4` top-coordinate nondegeneracy of `(F₁, F₃, F₄, F₆)` for `sin ψ ≠ 0`.
- **Small Growth Vectors & Controllability (`Controllability.lean`)**: Theorem 3.3 classifying small growth vectors as `(2, 3, 5)` on the regular locus `Sᶜ`, `(2, 3, 4, 5)` on `S₁`, and `(2, 2, 3, 4, 5)` on `S₂`; Corollary 3.4 establishing global Chow–Rashevskii smooth horizontal controllability and flow reachability on `EuclideanSpace ℝ (Fin 5)` and degree of non-holonomy `3`, `4`, and `5`.
- **Pontryagin Maximum Principle & Normal Sub-Riemannian Extremals (`MaximumPrinciple.lean`)**: Mechanical energy functional (Eq. (11)), Pontryagin Hamiltonian (Eq. (12)), free-horizon and fixed-horizon `[0, 2π]` Pontryagin Maximum Principle (Theorem 2.1 and Section 2.4), Legendre–Fenchel maximization linking the normal Hamiltonian `H_n` to the sub-Riemannian Hamiltonian `H_{sR} = (1/2)(P₁² + P₂²)`, energy conservation along normal extremals, and zero-displacement pure rotation along the hypotenuse of the rotation triangle `𝒯` (Section 3.3).
- **Abnormal Extremals (`AbnormalHamiltonian.lean`, `AbnormalExtremals.lean`)**: Abnormal Hamiltonian `H_a`, abnormal orthogonality equations (Eqs. (15)–(18)), explicit circular-motion abnormal extremal families `(q¹, p¹±)` on `S₁` and `(q², p²)` on `S₂` (Proposition 3.5), no-net-rotation/displacement theorem for singular abnormal strokes (Corollary 3.6), nonvanishing of controls along non-stationary abnormal extremals (Proposition 3.7), non-abnormality of Example 3.2 and the constraint-box boundary edges (Corollary 3.8), and control-free reduced abnormal Hamiltonian `H̃_a` off `S` (Proposition 3.9).
- **Proposition 3.5 Counterexamples (`ErrataCounterexamples.lean`)**: Genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 5)` documenting two typographical discrepancies in Proposition 3.5 (see `## Formalization Notes`).

Numerical trajectories generated with the `Bocop` optimization solver in Section 3.3 (Figures 7–9 and Table 1) are numerical experiments rather than mathematical theorems and are outside the theorem scope.

## File Map

- [`Model.lean`](Papers/arxiv_2104_09610/Model.lean): configuration states, resistance matrix `M`, force vectors `K_i`, constraints, and vector fields `F₁, F₂`.
- [`OneLegAndTriangle.lean`](Papers/arxiv_2104_09610/OneLegAndTriangle.lean): Theorem 3.1 and Example 3.2.
- [`LieBrackets.lean`](Papers/arxiv_2104_09610/LieBrackets.lean): iterated Lie brackets `F₃, …, F₁₀` and `5 × 5` / `4 × 4` determinant identities.
- [`Controllability.lean`](Papers/arxiv_2104_09610/Controllability.lean): Theorem 3.3 and Corollary 3.4 (Chow–Rashevskii controllability).
- [`MaximumPrinciple.lean`](Papers/arxiv_2104_09610/MaximumPrinciple.lean): Theorem 2.1, fixed-time PMP, `H_{sR}`, and hypotenuse pure rotation.
- [`AbnormalHamiltonian.lean`](Papers/arxiv_2104_09610/AbnormalHamiltonian.lean): abnormal equations, Proposition 3.7, Corollary 3.8, and Proposition 3.9.
- [`AbnormalExtremals.lean`](Papers/arxiv_2104_09610/AbnormalExtremals.lean): Proposition 3.5 and Corollary 3.6.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2104_09610/ErrataCounterexamples.lean): counterexamples to the two printed discrepancies in Proposition 3.5.
- `## Formalization Notes`: detailed record of statement discrepancies and modeling conventions in `arXiv:2104.09610v1`.
