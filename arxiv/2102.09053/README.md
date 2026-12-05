# Estimating The Proportion of Signal Variables Under Arbitrary Covariance Dependence (`arXiv:2102.09053v1`)

Lean 4 formalization of X. Jessie Jeng (2021), *Estimating The Proportion of Signal Variables Under Arbitrary Covariance Dependence* (`arXiv:2102.09053v1`, compiled source `Proportion.tex`), using canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

All declarations compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Sound definitions, sharp/repaired versions of the main theorems (`thm:general_MR`, `lemma:Z^0(tau)`, `lemma:Var(bar_W)`, `thm:discrete_0.5` on `(0, 1 / 2]` with grid reachability, `thm:discrete_1`, and the Section 2.3 adaptive estimator results), and five counterexample theorems under standard Lean axioms are included. Two literal regimes of `thm:discrete_0.5` Part 2 (`θ = 0` and unguarded `θ ∈ (0, 2 / 5]` on the bounded logarithmic grid without reachability) are refuted in Lean (see `## Refuted Key Results` and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Estimating The Proportion of Signal Variables Under Arbitrary Covariance Dependence*
- **Author(s)**: X. Jessie Jeng
- **Copyright**: Copyright © 2021 X. Jessie Jeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09053 (`arXiv:2102.09053v1`); arXiv stat.ME (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 2.2 Part 2 at `θ = 0`** (`thm:discrete_0.5`, `Proportion.tex:253-268`, `arXiv:2102.09053v1`): Disproved by `Papers.arxiv_2102_09053.erratum_discreteHalf_theta_zero` (see [Formalization Notes](#formalization-notes)). For `θ = 0` (`δ(t) = 1`), no bounding sequence satisfying Property `(b)` yields upper-bound consistency under equicorrelated Gaussian dependence as `π_n → 0`. The finite-sample lower bound holds for all `θ ∈ [0, 1 / 2]` (`discreteHalf_lower_bound`), while the upper-bound theory is restricted to `θ ∈ (0, 1 / 2]` (`discreteHalf_upper_bound`).
- **Theorem 2.2 Part 2 for `θ ∈ (0, 2 / 5]` without grid reachability** (`thm:discrete_0.5`, `Proportion.tex:253-268`, `arXiv:2102.09053v1`): Disproved by `Papers.arxiv_2102_09053.erratum_discreteHalf_super_sparse` (see [Formalization Notes](#formalization-notes)). On the finite logarithmic grid `𝕋 = [1, √(5 log p)] ∩ ℕ`, every literal hypothesis of `thm:discrete_0.5` holds at `θ = 1 / 10`, `π_n = p_n^{-9 / 10}`, and `A_n = p_n → ∞`, yet no bounding sequence satisfying Property `(b)` achieves upper-bound consistency. Adding the grid-reachability hypothesis (`hgrid`) repairs `θ ∈ (0, 1 / 2]` (`discreteHalf_upper_bound`), and `θ ∈ (2 / 5, 1 / 2]` reaches the grid automatically (`discreteHalf_upper_bound_of_gt_two_fifths`).
**Downstream results not formalized (depend on refuted `thm:discrete_0.5` literal boundary/super-sparse regimes)**: None — Section 2.3 analyzes `θ ∈ {1 / 2, 1}`, and all remaining parameter regimes of `thm:discrete_0.5` (`θ ∈ (0, 1 / 2]` with grid reachability and `θ ∈ (2 / 5, 1 / 2]` unconditionally), `thm:discrete_1`, `thm:general_MR`, and Section 2.3 are formally proved.

## Module Map

- [`Papers/arxiv_2102_09053.lean`](Papers/arxiv_2102_09053/): root module importing all 11 leaf modules.
- [`Defs.lean`](Papers/arxiv_2102_09053/Defs.lean): signal proportion `signalProp`, two-component mixture model `IsSignalMixtureModel` (`def:modelZ`), empirical tail proportion `empTailProp`, null supremum statistic `nullStat` (`def:Vp`), lower-bound estimator `hatPiDelta` (`def:MR`), MAC `meanAbsCorr` (`def:bar_rho`), discretized grid/statistics `discreteGrid`, `discreteNullStat`, `discretePiHat` (`def:Vp*`, `def:pi*`), power-tail bounding function `thetaBoundingFun`, and adaptive estimator `adapPiHat` (`def:adap_pi`).
- [`GaussianVariance.lean`](Papers/arxiv_2102_09053/GaussianVariance.lean): submatrix monotonicity of `meanAbsCorr`, empirical tail variance bound `variance_empTailProp_le` (`lemma:Var(bar_W)`), sparse signal mean `signalMean` and Gaussian centering `hasLaw_sub_signalMean`, lower bound `1 / p ≤ π`, and automatic grid reachability `discreteGrid_reachability_of_gt_two_fifths` for `θ > 2 / 5`.
- [`GeneralFamily.lean`](Papers/arxiv_2102_09053/GeneralFamily.lean): general-family coverage without monotonicity (`generalMR_lower_bound_le`), strict coverage with monotonicity (`generalMR_lower_bound`, `thm:general_MR` Part 1), repaired Lemma 5.1 (`null_empirical_dev_tendsto_zero`, `lemma:Z^0(tau)`), repaired upper-bound consistency and two-sided consistency (`generalMR_upper_bound`, `generalMR_upper_bound_of_no_atom`, `generalMR_consistent`), Section 2.3 adaptive estimator bounds and MAC threshold equivalence (`adapPiHat_lower_bound`, `adapPiHat_upper_bound_of_half`, `adapPiHat_upper_bound_of_one`, `stdGaussianSurvInv_half_le_one_iff`, `stdGaussianSurvInv_one_lt_half_iff`), and 4D Gaussian non-vacuity witness (`exists_signalMixtureModel_nonvacuous`).
- [`DiscreteOne.lean`](Papers/arxiv_2102_09053/DiscreteOne.lean): `thm:discrete_1` for `θ ∈ (1 / 2, 1]` (`discreteOneBound`, `discreteOneBound_eq_O`, Properties `(a)`–`(b)`, `discreteOne_lower_bound`, `discreteOne_lower_bound_jointNormal`, `discreteOne_upper_bound`, `discreteOne_upper_bound_poly`).
- [`DiscreteHalf.lean`](Papers/arxiv_2102_09053/DiscreteHalf.lean): `thm:discrete_0.5` for `θ ∈ [0, 1 / 2]` (`discreteHalfBound`, `discreteHalfBound_eq_O`, Properties `(a)`–`(b)`, `discreteHalf_lower_bound`, `discreteHalf_lower_bound_jointNormal`) and repaired upper-bound consistency on `θ ∈ (0, 1 / 2]` (`discreteHalf_upper_bound`, `discreteHalf_upper_bound_jointNormal`).
- [`DiscreteHalfCorollaries.lean`](Papers/arxiv_2102_09053/DiscreteHalfCorollaries.lean): specializations of `thm:discrete_0.5` to `θ ∈ (2 / 5, 1 / 2]` (`discreteHalf_upper_bound_of_gt_two_fifths`), independent coordinates `S = I` (`discreteHalf_upper_bound_indep`), and polynomial sparsity `π_n = p_n^{-γ}` (`discreteHalf_upper_bound_poly`).
- [`ErrataCoupling.lean`](Papers/arxiv_2102_09053/ErrataCoupling.lean): shared `Uniform(0, 1)` measure `μU`, standard normal quantile transform `stdNormQuantile`, stratified coupling `stratCoord`, and Gaussian tail estimates used across counterexample proofs.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2102_09053/ErrataCounterexamples.lean): counterexample `erratum_lemma1_and_generalMR_fixed_alpha` for fixed-`α` `lemma:Z^0(tau)` and `thm:general_MR` Part 2.
- [`GeneralStrictErratum.lean`](Papers/arxiv_2102_09053/GeneralStrictErratum.lean): counterexample `erratum_generalMR_strict_without_antitone` for strict `< π` in `thm:general_MR` Part 1 without monotonicity of `δ`.
- [`GeneralNegAtomErratum.lean`](Papers/arxiv_2102_09053/GeneralNegAtomErratum.lean): counterexample `erratum_generalMR_upper_of_atom_at_neg_tau` for the `G_p(-τ_p) → 1` branch of `thm:general_MR` Part 2 with a point mass at `-τ_p`.
- [`DiscreteErrata.lean`](Papers/arxiv_2102_09053/DiscreteErrata.lean): counterexamples `erratum_discreteHalf_theta_zero` and `erratum_discreteHalf_super_sparse` for literal `thm:discrete_0.5` Part 2.

Shared foundational results used by this formalization reside in `PaperLib.Probability.Distributions.GaussianTail` (standard normal survival function, Mill's ratio bounds, and survival inverse) and `PaperLib.Probability.Distributions.BivariateGaussian.Comparison` (Plackett's identity and the Li–Shao bivariate normal two-sided tail covariance bound).

## Scope Notes

- **Inverse-normal transformation (`Proportion.tex:153-156`)**: The paper introduces `X_j ~ F_0 · 1_{j ∈ I_0} + F_1 · 1_{j ∈ I_1}` and immediately transforms to `Z_j = Φ⁻¹(F_0(X_j))` in `def:modelZ`. The formalization starts directly at `def:modelZ` (`IsSignalMixtureModel`), assuming the null marginals are `N(0, 1)`.
- **Numerical implementation, simulations, data analysis, and discussion (`Proportion.tex:318-595`)**: Section 2.3's numerical implementation paragraph (`lines 318-324`), Section 3 (`sec:simulation`, Tables 1–3, Figures 1–7), Section 4 (`sec:application`, Figures 8–11), and Section 5 (`sec:conclusion`) present Monte Carlo studies, genetic association data analyses (HapMap chromosome 21 SNPs and bacillus subtilis riboflavin microarray data), and qualitative discussion; they contain no mathematical theorems or proofs beyond Section 2.

## Formalization Notes

This file logs discrepancies identified while formalizing X. Jessie Jeng (2021), *Estimating The Proportion of Signal Variables Under Arbitrary Covariance Dependence* (`Proportion.tex`, `arXiv:2102.09053v1`), together with machine-checked counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Monotonicity of `δ` in Theorem 2.1 Part 1 (`thm:general_MR`) — Repairable

- **Source location**: `Proportion.tex:193-197` and Appendix `Proportion.tex:620-628` (`arXiv:2102.09053v1`).
- **Discrepancy**: Although the paragraph preceding Theorem 2.1 (`Proportion.tex:191`) introduces a monotonicity constraint on `δ`, the statement of Theorem 2.1 Part 1 (`Proportion.tex:194-197`) omits monotonicity of `δ`, writing `P(π̂_δ < π) ≥ 1 - α` for an arbitrary positive bounding function `δ`. Without monotonicity of `δ`, the infimum/supremum over `t > 0` in `def:MR` can satisfy `π̂_δ = π` on an event of probability exceeding `α` when `δ` has a downward spike near a threshold `t₀`.
- **Counterexample**: [`Papers.arxiv_2102_09053.erratum_generalMR_strict_without_antitone`](Papers/arxiv_2102_09053/GeneralStrictErratum.lean) constructs a 4-variable coupling on `(0, 1)` (`p = 4`, `I₁ = {2, 3}`, `π = 1 / 2`, `α = 1 / 2`, `c₀ = 8`, `c = 9`, `δ(t₀) = 1` at `t₀ = Φ̄⁻¹(1 / 4)` and `δ(t) = min |t - t₀| 1` elsewhere) satisfying `IsSignalMixtureModel`, `0 < π < 1`, `δ > 0`, and Properties `(a)` and `(b)`, yet `P(π̂_δ < π) < 1 - 1 / 2`.
- **Repair**: Non-strict coverage `P(π̂_δ ≤ π) ≥ 1 - α` holds unconditionally without monotonicity (`Papers.arxiv_2102_09053.generalMR_lower_bound_le`), and strict coverage `P(π̂_δ < π) ≥ 1 - α` holds once `AntitoneOn δ (Set.Ioi 0)` is included (`Papers.arxiv_2102_09053.generalMR_lower_bound`, `Papers.arxiv_2102_09053.generalMR_lower_bound_self`).

---

### 2. Degenerating `α_p → 0` in Lemma 5.1 (`lemma:Z^0(tau)`) and Theorem 2.1 Part 2 (`thm:general_MR`) — Repairable

- **Source location**: `Proportion.tex:169`, `Proportion.tex:198-203`, and Appendix `Proportion.tex:648-668`, `Proportion.tex:671-699` (`arXiv:2102.09053v1`).
- **Discrepancy**: Property `(b)` (`Proportion.tex:173`) introduces `α` as a fixed control level, and Theorem 2.1 Part 2 (`Proportion.tex:198-203`) as well as Lemma 5.1 (`Proportion.tex:648-653`) assert asymptotic `o_p(1)` / probability-`1` convergence without assuming `α = α_p → 0` (which is only mentioned after Theorem 2.1 at `Proportion.tex:205`). For any fixed `α ∈ (0, 1)`, Property `(b)` only bounds the tail deviation event with probability at least `1 - α`, leaving a constant-probability bad event on which both Lemma 5.1 and `P(π̂_δ > (1 - ε) π) → 1` fail.
- **Counterexample**: [`Papers.arxiv_2102_09053.erratum_lemma1_and_generalMR_fixed_alpha`](Papers/arxiv_2102_09053/ErrataCounterexamples.lean) constructs an explicit sequence of stratified models (`α = 1 / 10`, `p_n = (n + 2) ^ 3`, `I₁` of size `n + 2`, `π_n = (n + 2)⁻² → 0`, `δ(t) = [Φ̄(t)]^(1 / 2)`, `c_n = 60 / √p_n`, `τ_n = √(5 / 2 log(n + 2)) → ∞`, `G_n = N(√(3 log(n + 2)), 1)`) satisfying `IsSignalMixtureModel`, `δ` positive and antitone, Properties `(a)` and `(b)` at `α = 1 / 10`, `c_n δ(τ_n) / π_n → 0`, and `G_n(τ_n) → 0`, while both the Lemma 5.1 normalized null deviation convergence and `P(π̂_δ > (1 - 1 / 2) π_n) → 1` fail.
- **Repair**: Requiring `Tendsto α atTop (𝓝 0)` repairs both Lemma 5.1 (`Papers.arxiv_2102_09053.null_empirical_dev_tendsto_zero`) and Theorem 2.1 Part 2 (`Papers.arxiv_2102_09053.generalMR_upper_bound`, `Papers.arxiv_2102_09053.generalMR_consistent`).

---

### 3. Point Mass at `-τ_p` in the Negative-Tail Branch of Theorem 2.1 Part 2 (`thm:general_MR`) — Repairable

- **Source location**: `Proportion.tex:198` and Appendix `Proportion.tex:661-664` (`arXiv:2102.09053v1`).
- **Discrepancy**: Theorem 2.1 Part 2 (`Proportion.tex:198`) states the signal concentration assumption as `G_p(τ) → 0 or G_p(-τ) → 1`, and Appendix `Proportion.tex:661-662` writes `1 - P(|Z_j^1| > τ) = G(τ) - G(-τ)`. Because `F̄_p(t)` counts strict exceedances `|Z_j| > t` (`Proportion.tex:183`), `1 - P(|Z_j^1| > τ) = G(τ) - G((-∞, -τ))` rather than `G(τ) - G(-τ)` whenever `G` assigns positive mass to `-τ`.
- **Counterexample**: [`Papers.arxiv_2102_09053.erratum_generalMR_upper_of_atom_at_neg_tau`](Papers/arxiv_2102_09053/GeneralNegAtomErratum.lean) constructs a sequence of mixture models with `G_n = Measure.dirac (-(n + 15))`, `τ_n = n + 15 → ∞`, positive antitone `δ(t) = √(Φ̄(⌊t⌋₊))`, `α_n = 3 / (n + 2) → 0`, `π_n → 0`, Properties `(a)` and `(b)`, `c_n δ(τ_n) / π_n → 0`, and `G_n((-∞, -τ_n]) = 1`, yet `P(π̂_δ > (1 - 1 / 2) π_n) → 1` fails.
- **Repair**: Replacing `G_p(-τ_p) → 1` with the open-ray condition `1 - G_p((-∞, -τ_p)) → 0` (`Papers.arxiv_2102_09053.generalMR_upper_bound`) or adding `(G_p).real {-τ_p} = 0` (`Papers.arxiv_2102_09053.generalMR_upper_bound_of_no_atom`) makes the proof valid.

---

### 4. Boundary Endpoint `θ = 0` in Theorem 2.2 (`thm:discrete_0.5`) — Refuted Regime

- **Source location**: `Proportion.tex:253-268` and `Proportion.tex:271` (`arXiv:2102.09053v1`).
- **Discrepancy**: Theorem 2.2 states `θ ∈ [0, 1 / 2]`. At the endpoint `θ = 0`, `δ(t) = 1`, the exponent `1 / (2 θ)` in `cond:theta_05` (`Proportion.tex:261`) is undefined, and in the sparse regime `0 < π ≪ 1` (`Proportion.tex:258`), any bounding sequence `c*_n` satisfying Property `(b)` remains bounded away from zero, forcing `c*_n δ(k) = c*_n ≫ π_n` across the entire grid `𝕋` and trapping `π̂*_δ ≤ 0` with non-vanishing probability even when `A_n → ∞`.
- **Counterexample**: [`Papers.arxiv_2102_09053.erratum_discreteHalf_theta_zero`](Papers/arxiv_2102_09053/DiscreteErrata.lean) exhibits the equicorrelated Gaussian model (`S_ij = 1`, `p_n = (n + 2) ^ 2`, `π_n = p_n⁻¹ → 0`, `A_n = n + 2 → ∞`) and proves that for *any* nonnegative sequence `c_n` satisfying Property `(b)` at `α = 1 / 10`, `P(π̂*_δ > (1 - 1 / 2) π_n) → 1` fails at `θ = 0`.
- **Formalization scope**: The finite-sample lower bound holds on the full closed interval `θ ∈ [0, 1 / 2]` (`Papers.arxiv_2102_09053.discreteHalf_lower_bound`, `Papers.arxiv_2102_09053.discreteHalf_lower_bound_jointNormal`), while upper-bound consistency is formalized on `θ ∈ (0, 1 / 2]` (`Papers.arxiv_2102_09053.discreteHalf_upper_bound`).

---

### 5. Grid Reachability and Sparsity Range for `θ ∈ (0, 2 / 5]` in Theorem 2.2 (`thm:discrete_0.5`) — Refuted Literal Regime / Repaired (`hgrid`)

- **Source location**: `Proportion.tex:253-268`, `Proportion.tex:271`, and Appendix `Proportion.tex:752-765` (`arXiv:2102.09053v1`).
- **Discrepancy**: The discretized estimator `π̂*_δ` optimizes only over `𝕋 = [1, √(5 log p)] ∩ ℕ` (`Proportion.tex:240`), whose maximum threshold `M = ⌊√(5 log p)⌋` yields `[Φ̄(M)]^θ = p^{-5 θ / 2 + o(1)}`. When `θ > 2 / 5`, `I₁.Nonempty` gives `π ≥ 1 / p`, so `c*_p [Φ̄(M)]^θ / π → 0` holds automatically (`Papers.arxiv_2102_09053.discreteGrid_reachability_of_gt_two_fifths`). However, when `θ ∈ (0, 2 / 5]` and `π` decays faster than `p^{-5 θ / 2}` (for example `π = p^{-γ}` with `γ ∈ [5 θ / 2, 1)`), `c*_p [Φ̄(k)]^θ / π_p` diverges for every `k ∈ 𝕋`, even if `A_p → ∞` satisfies `cond:theta_05`. In addition, the remark at `Proportion.tex:271` implicitly notes that the argument of `Φ̄⁻¹` in `cond:theta_05` must lie below `1` (`π < √(ρ̄_Σ (log p)^{θ + 1 / 2})`), with only `A_p → ∞` needed otherwise.
- **Counterexample**: [`Papers.arxiv_2102_09053.erratum_discreteHalf_super_sparse`](Papers/arxiv_2102_09053/DiscreteErrata.lean) exhibits the equicorrelated Gaussian model (`θ = 1 / 10`, `p_n = (n + 2) ^ 10`, `π_n = p_n^{-9 / 10} → 0`, `A_n = p_n → ∞`, `S_ij = 1`) satisfying every literal hypothesis of `thm:discrete_0.5` including `0 < π_n < 1`, `π_n < √(ρ̄_S (log p_n)^{θ + 1 / 2})`, and `cond:theta_05`, yet proves that *no* nonnegative bounding sequence `c_n` satisfying Property `(b)` at `α = 1 / 10` achieves `P(π̂*_δ > (1 - 1 / 2) π_n) → 1`.
- **Repair**: `Papers.arxiv_2102_09053.discreteHalf_upper_bound` and `discreteHalf_upper_bound_jointNormal` include the explicit grid-reachability hypothesis `hgrid` and the two-branch condition `hcond` corresponding to `Proportion.tex:271`; `Papers.arxiv_2102_09053.discreteHalf_upper_bound_of_gt_two_fifths` discharges `hgrid` automatically for `θ ∈ (2 / 5, 1 / 2]`, and `Papers.arxiv_2102_09053.discreteHalf_upper_bound_poly` establishes consistency for `π_n = p_n^{-γ}` whenever `0 < γ < min 1 (5 θ / 2)`. No analogous grid issue arises in Theorem 2.3 (`thm:discrete_1`, [`DiscreteOne.lean`](Papers/arxiv_2102_09053/DiscreteOne.lean)), where `θ ∈ (1 / 2, 1]` implies `θ > 2 / 5` and `I₁.Nonempty` guarantees `1 / p ≤ π`.
