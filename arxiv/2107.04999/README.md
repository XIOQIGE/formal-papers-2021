# On the Classification of Stable Solutions of Some Elliptic Equations in Half-Space

Lean 4 formalization of **Foued Mtiri, Abdelbaki Selmi, and Cherif Zaidi**, *On the Classification of Stable Solutions of some elliptic equations in half-space* (`arXiv:2107.04999`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Every definition, remark, lemma, proposition, and theorem in the paper is formalized in full under standard Lean axioms with zero `sorry`s and zero external axioms:

- **Mixed nonlinear boundary value problems (Eqs. (1.2)–(1.3))**: classical $C^2(\overline{\mathbb{R}^N_+})$ solutions of $-\Delta u + \lambda u = |u|^{p-1} u$ in $\mathbb{R}^N_+$ ($N \ge 2$, $p > 1$, $\lambda > 0$) with $\frac{\partial u}{\partial \nu} = |u|^{q-1} u$ on $\Sigma_1 = \{x_N = 0, x_1 > 0\}$ ($q > 1$) and either $\frac{\partial u}{\partial \nu} = 0$ or $u = 0$ on $\Sigma_2 = \{x_N = 0, x_1 < 0\}$.
- **Stability, Morse index, and Remarks 1.1–1.3 (Definition 1.1, Eqs. (1.4) and (1.7))**: linearized quadratic form $Q_u(\varphi)$, equivalence between stability and Morse index $0$ (Remark 1.1(i)), exterior stability for finite Morse index solutions (Remark 1.1(ii)), supercritical exponent observations (Remark 1.2), and Liouville rigidity under doubling $L^2$ half-ball growth Eq. (1.7) (Remark 1.3).
- **A priori integral estimates (Proposition 1.1, Eqs. (1.5)–(1.6))**: annular $R^{-2}\int_{A_R^+} u^2$ and power-law $R^{N - 2\frac{p+1}{p-1}}$ bounds for solutions that are stable or stable outside a compact set.
- **Monotonicity formula and supercritical blow-down (Proposition 1.2, Eqs. (1.8)–(1.9))**: differentiation formula for $E(u, \tau)$, monotonicity for $2q - p - 1 \ge 0$, and blow-down uniqueness for $p > \frac{N+2}{N-2}$.
- **Half-ball and half-space Pohozaev and energy identities (Lemma 4.1, Eqs. (4.1) and (4.5)–(4.7))**: local half-ball identities and global passage to $R_n \to \infty$ under finite energy.
- **Main classification theorems (Theorems 1.1, 1.2, and 1.3)**: nonexistence of nontrivial globally stable solutions ($N = 2$ for all $p, q > 1$, and $N \ge 3$ for $1 < p \le \frac{N+2}{N-2}$ with $q > 1$ or $p > \frac{N+2}{N-2}$ with $2q - p - 1 \ge 0$), subcritical solutions stable outside a compact set under the $L^\infty(\mathbb{R}^N_+)$ smallness threshold, and critical/supercritical solutions stable outside a compact set for $N \ge 3$, $p \ge \frac{N+2}{N-2}$, and $2q - p - 1 \ge 0$.

## Section-to-Module Map

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.2)–(1.3), Definition 1.1, Eqs. (1.4) and (1.8)) | [`Defs.lean`](Papers/arxiv_2107_04999/Defs.lean) | `IsMixedNeumannSol`, `IsMixedDirichletSol`, `IsHalfSpaceMixedSol`, `stabilityForm`, `IsStableSol`, `IsStableOutsideCompact`, `HasMorseIndexEq`, `rescaledSol`, `monotonicityEnergy`, `bulkMonotonicityEnergy` |
| Section 1 Remark 1.1 (i)–(ii) & Section 2 Dirichlet cutoff | [`StabilityForm.lean`](Papers/arxiv_2107_04999/StabilityForm.lean) | `isStableSol_iff_hasMorseIndexEq_zero`, `HasMorseIndexEq.exists_isStableOutsideCompact`, `halfBall_weak_identity`, `stabilityForm_nonneg_of_isMixedDirichletSol` |
| Section 2 Proposition 1.1 (Eqs. (1.5)–(1.6)) & Section 1 Remark 1.3 (Eq. (1.7)) | [`EnergyEstimates.lean`](Papers/arxiv_2107_04999/EnergyEstimates.lean) | `integral_estimate_annulus_of_isStableOutsideCompact`, `integral_estimate_radius_of_isStableOutsideCompact`, `integral_estimate_annulus_of_isStableSol`, `integral_estimate_radius_of_isStableSol`, `bounded_stable_eq_zero` |
| Section 2 Proposition 1.2 (Eqs. (1.8)–(1.9)) | [`Monotonicity.lean`](Papers/arxiv_2107_04999/Monotonicity.lean) | `rescaledSol_pde`, `hasDerivAt_rescaledSol`, `hasDerivAt_monotonicityEnergy`, `monotoneOn_monotonicityEnergy`, `monotonicityEnergy_nonneg` |
| Section 3 Case 3 & Section 4.2 Step 2 (Eqs. (3.1)–(3.4)) | [`SupercriticalBlowdown.lean`](Papers/arxiv_2107_04999/SupercriticalBlowdown.lean) | `eq_zero_of_supercritical_integral_estimates` |
| Section 4 Lemma 4.1 (Eqs. (4.1) and (4.5)–(4.7)) | [`Pohozaev.lean`](Papers/arxiv_2107_04999/Pohozaev.lean) | `pohozaev_halfBall_identity`, `energy_halfBall_identity`, `pohozaev_halfSpace_identity`, `energy_halfSpace_identity`, `combined_pohozaev_energy_identity` |
| Sections 1, 3, and 4: Theorems 1.1–1.3 & Remark 1.2 | [`LiouvilleTheorems.lean`](Papers/arxiv_2107_04999/LiouvilleTheorems.lean) | `stable_eq_zero`, `two_q_sub_p_sub_one_nonneg_of_le`, `q_gt_critical_trace_of_supercritical`, `subcritical_stableOutsideCompact_eq_zero`, `supercritical_stableOutsideCompact_eq_zero` |

## Formalization Notes

- **Section 4 dimension hypothesis on Lemma 4.1 (`pohozaev_halfBall_identity`)**: Consistent with the Section 4 setting of the paper (where Theorems 1.2 and 1.3 assume $N \ge 3$ and the boundary sphere term on $\partial B_R \cap \Sigma_1$ is integrated with respect to $(N - 2)$-dimensional Hausdorff measure), `pohozaev_halfBall_identity` and the accompanying Section 4 global identities explicitly include the hypothesis $3 \le N$.
- **$L^2$-doubling hypothesis in Remark 1.3 (`bounded_stable_eq_zero`)**: Following the argument in Remark 1.3, `bounded_stable_eq_zero` takes the $L^2$-doubling sequence hypothesis Eq. (1.7) directly, which is strictly more general than $L^\infty$-boundedness (since bounded solutions satisfy Eq. (1.7) via $O(R^N)$ volume growth).
- **Standing parameter and domain conventions**: Proposition 1.1 explicitly carries the standing hypotheses $p > 1$, $q > 1$, $\lambda > 0$ and integrates the boundary term over $\Sigma_1 \cap B_R$ (`sigmaOneBall`). In Remark 1.1(ii), the compact set $\mathcal{K}$ is taken in $\mathbb{R}^N$ so that compactly supported test functions on $\overline{\mathbb{R}^N_+}$ are cleanly excluded from $\mathcal{K}$.

## Source & Attribution

- **Title**: *On the Classification of Stable Solutions of some elliptic equations in half-space*
- **Author(s)**: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi
- **Copyright**: Copyright © 2021 Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04999 (`arXiv:2107.04999`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
