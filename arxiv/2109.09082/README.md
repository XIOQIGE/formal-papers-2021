# Inertial-Like Proximal Point Methods for Null-Point Problems (`arXiv:2109.09082`)

Lean 4 formalization of Yan Tang and Shiqing Zhang, *"On the convergence and applications of the inertial-like method for null-point problems"* (`arXiv:2109.09082`).

## Formalization Notes

All line citations below refer to `the_inertial_like_method_for_null_point_problems.tex` (`arXiv:2109.09082`, submitted 2021-09-19).

### 1. Theorem 3.1: Boundary Case $\theta_n = 0$

- **Source location**: `the_inertial_like_method_for_null_point_problems.tex`, lines 365–374 (Algorithm 3.1) and lines 420–567 (Theorem 3.1).
- **Note**: Theorem 3.1 states weak convergence of Algorithm 3.1 under $\theta_n \in [0, 1]$ without excluding $\theta_n = 0$. When $\theta_n \equiv 0$, the update reduces to $x_{n+1} = J_{\tau_n}^A(I - \tau_n B)x_{n-1}$, which decouples the even and odd subsequences. If $\Omega = (A + B)^{-1}(0)$ is not a singleton, the sequence can oscillate between two distinct solutions and fail to converge weakly.
- **Counterexample**: Formalized in [`theorem3_5_counterexample_theta_zero`](Papers/arxiv_2109_09082/WeakConvergence.lean) (`Papers/arxiv_2109_09082/WeakConvergence.lean`). On $H = \mathbb{R}$ with $A = N_{[0, 1]}$, $B = 0$ ($\gamma = 1$), $\tau_n \equiv 1$, $\theta_n \equiv 0$, $x_0 = 0$, and $x_1 = 1$, all hypotheses of Theorem 3.1 hold ($\Omega = [0, 1]$), while $x_{2k} = 0$ and $x_{2k+1} = 1$ for every $k \in \mathbb{N}$.
- **Resolution**: Formalized in [`alg1Seq_tendsto_toWeakSpace`](Papers/arxiv_2109_09082/WeakConvergence.lean) under the sharp condition $\exists \delta > 0,\ \forall^\infty n,\ \delta \le \theta_n$ (which allows $\theta_n = 1$ and excludes $\theta_n = 0$ infinitely often).

### 2. Theorem 3.2, Case (II): Parity Non-Summability When $\theta_n \equiv 0$

- **Source location**: `the_inertial_like_method_for_null_point_problems.tex`, lines 386–399 (Algorithm 3.2), lines 572–575 (Theorem 3.2), and lines 803–897 (Case (II)).
- **Note**: In Case (II) ($\theta_n \equiv 0$), Algorithm 3.2 becomes $x_{n+1} = (1 - \alpha_n - \beta_n)x_{n-1} + \alpha_n J_{\tau_n}^A(I - \tau_n B)x_{n-1}$, which again updates even and odd indices independently: $x_{2k+1}$ uses only $\beta_{2j+2}$ while $x_{2k}$ uses only $\beta_{2j+1}$. Assuming only $\sum_{n=0}^\infty \beta_n = \infty$ allows $\sum_{j=0}^\infty \beta_{2j+2} < \infty$, preventing the odd subsequence from contracting toward $P_\Omega(0)$.
- **Counterexample**: Formalized in [`theorem3_6_caseII_counterexample`](Papers/arxiv_2109_09082/Theorem36Cases.lean) (`Papers/arxiv_2109_09082/Theorem36Cases.lean`). On $H = \mathbb{R}$ with $A = N_{\mathbb{R}} = \{0\}$, $B = 0$ ($\gamma = 1$), $\tau_n \equiv 1$, $\theta_n \equiv 0$, $\alpha_n = \frac{1}{2}$, $\beta_{2k+1} = \frac{1}{2k+3}$, $\beta_{2k+2} = (1/2)^{2k+4}$ (with $\beta_0 = \frac{1}{4}$), $x_0 = 0$, and $x_1 = 1$, we have $\sum_{n=0}^\infty \beta_n = \infty$ and $\Omega = \mathbb{R}$ with $P_\Omega(0) = 0$, yet $x_{2k+1} = \prod_{j=0}^{k-1}(1 - \beta_{2j+2}) \ge \frac{1}{2}$ for all $k \in \mathbb{N}$.
- **Resolution**: Formalized in [`alg2Seq_tendsto_caseII`](Papers/arxiv_2109_09082/Theorem36Cases.lean) and [`alg2Seq_tendsto_nearestPointProj`](Papers/arxiv_2109_09082/Theorem36.lean) by requiring both $\sum_{k=0}^\infty \beta_{2k+1} = \infty$ and $\sum_{k=0}^\infty \beta_{2k+2} = \infty$ in Case (II) (and also proving [`alg2Seq_tendsto_caseII_of_antitone`](Papers/arxiv_2109_09082/Theorem36Cases.lean), which recovers this automatically whenever $\beta_n$ is eventually nonincreasing). We also use the global guard $\forall n,\ \alpha_n + \beta_n < 1$ (which holds after finitely many steps under $\limsup \alpha_n < 1$ and $\beta_n \to 0$).
- **Proof-step note**: In lines 754, 777, 878, and 894, the proof of Theorem 3.2 applies Maingé's lemma (Lemma 2.6) directly to $\Gamma_n = \|x_n - z\|^2$ and substitutes $\|x_{\sigma(n)-1} - z\|^2 \le \|x_{\sigma(n)} - z\|^2$, whereas Maingé's lemma only guarantees $\Gamma_{\sigma(n)} < \Gamma_{\sigma(n)+1}$. Applying Maingé's lemma instead to the two-step maximum $\Psi_n = \max(\Gamma_{n+1}, \Gamma_n)$ yields $\max(\Gamma_{\sigma(n)+1}, \Gamma_{\sigma(n)}) < \max(\Gamma_{\sigma(n)+2}, \Gamma_{\sigma(n)+1}) = \Gamma_{\sigma(n)+2}$, which bounds both $\Gamma_{\sigma(n)}$ and $\Gamma_{\sigma(n)+1}$ by $\Gamma_{\sigma(n)+2}$ as formalized in [`alg2Seq_tendsto_caseI`](Papers/arxiv_2109_09082/Theorem36.lean) and [`alg2Seq_tendsto_caseII`](Papers/arxiv_2109_09082/Theorem36Cases.lean).

### 3. Section 4.1, Eq. (4.1): Subdifferential Domain Notation

- **Source location**: `the_inertial_like_method_for_null_point_problems.tex`, lines 960–962.
- **Note**: Equation (4.1) defines the subdifferential of $f$ at $x$ as $\{x^* \in C : f(y) - f(x) \ge \langle y - x, x^* \rangle,\, \forall y \in H\}$, placing the constraint $x^* \in C$ on the subgradient rather than $x \in C$ on the base point of $f + \iota_C$.
- **Resolution**: Formalized via the indicator-extended proper convex potential $f_{\mathrm{ext}}(z) = f(z)$ for $z \in C$ and $+\infty$ for $z \notin C$, using `TauCeti.subdifferential (innerₗ H) f_ext` in [`mem_nullPointSet_subdifferential_ite_iff`](Papers/arxiv_2109_09082/Applications.lean), [`convexOpt_alg1Seq_tendsto_toWeakSpace`](Papers/arxiv_2109_09082/Applications.lean), and [`convexOpt_alg2Seq_tendsto_nearestPointProj`](Papers/arxiv_2109_09082/Applications.lean).

### 4. Section 5, Example 5.2: Index Shift and Inertial Cases

- **Source location**: `the_inertial_like_method_for_null_point_problems.tex`, lines 1054–1063 (Example 5.2).
- **Note**: In [`example5_2_strong_convergence`](Papers/arxiv_2109_09082/Applications.lean) (`Papers/arxiv_2109_09082/Applications.lean`), the parameter sequences $\alpha_n = \frac{1}{2} - \frac{1}{10(n+1)+2}$ and $\beta_n = \frac{1}{n+2}$ are shifted by $+1$ relative to the paper's $n \ge 1$ indexing so that $\alpha_0 + \beta_0 < 1$ holds at $n = 0$. Additionally, `example5_2_strong_convergence` restricts `hθ_cases` to Cases (I) and (III), omitting Case (II) ($\theta_n \equiv 0$), though [`alg2Seq_tendsto_caseII_of_antitone`](Papers/arxiv_2109_09082/Theorem36Cases.lean) applies directly since $\beta_n = \frac{1}{n+2}$ is antitone.

## Source & Attribution

- **Title**: *On the convergence and applications of the inertial-like method for null-point problems*
- **Author(s)**: Yan Tang, Shiqing Zhang
- **Copyright**: Copyright © 2021 Yan Tang, Shiqing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09082 (`arXiv:2109.09082`, submitted 2021-09-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formalized in Lean 4 on a general real Hilbert space `H` using canonical monotone-operator, proximal-calculus, convex-gradient, variational-inequality, and weak-topology interfaces, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - **Sections 1–2**: The null-point problem $0 \in (A + B)x^*$ for a maximally monotone set-valued operator $A : H \to \mathcal{P}(H)$ and a $\gamma$-cocoercive single-valued operator $B : H \to H$, resolvent firm nonexpansiveness and fixed-point characterization, closedness and convexity of $\Omega = (A + B)^{-1}(0)$, Hilbert-space norm identities, metric projection characterization, weak cluster sets, Xu's recurrence lemma, Opial's weak convergence lemma, and Maingé's nondecreasing-index lemma.
  - **Section 3**: Algorithm 3.1 (`alg1Seq`) and its weak convergence theorem (Theorem 3.1), Algorithm 3.2 (`alg2Seq`) and its strong convergence theorem to the minimum-norm solution $P_\Omega(0)$ across Cases (I), (II), and (III) (Theorem 3.2), together with the sharp boundary hypotheses required in Theorem 3.1 and Theorem 3.2 Case (II) (detailed in `## Formalization Notes`).
  - **Section 4**: Applications to constrained convex composite optimization $\min_{x \in C} \{f(x) + g(x)\}$ via proximal-gradient splitting (Section 4.1, Theorems 4.1–4.2) and to Stampacchia variational inequalities $\langle Bx^*, z - x^* \rangle \ge 0$ via metric projection (Section 4.2, Theorems 4.3–4.4).
  - **Section 5**: Analytical convergence statements for the three examples of Section 5 (Example 5.1 on $\mathbb{R}^3$, Example 5.2 on $L^2([0,1])$, and Example 5.3 for $\ell^1$-constrained least squares / LASSO on $\mathbb{R}^n$).
- **Excluded**:
  - Empirical MATLAB iteration counts, CPU timings, and randomized Gaussian simulation plots in Section 5 (Tables 1–2 and Figures 1–8) are numerical experiments rather than mathematical theorems and are not formalized.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2109_09082.lean`](Papers/arxiv_2109_09082/) | Root export | Re-exports all modules in `Papers.arxiv_2109_09082` |
| [`Preliminaries.lean`](Papers/arxiv_2109_09082/Preliminaries.lean) | Sections 1–2 (Eq. (1.1), Eq. (2.1), Remark 2.2, Eq. (2.6), Lemmas 2.4–2.6) | `nullPointSet`, `resolvent_firmlyNonexpansive`, `mem_nullPointSet_iff_resolvent_eq`, `isClosed_nullPointSet`, `convex_nullPointSet`, `norm_sq_three_combo`, `eq_nearestPointProj_iff`, `weakClusterSet`, `xu_seq_tendsto_zero`, `opial_weak_convergence`, `maingeIndex_bounds` |
| [`WeakConvergence.lean`](Papers/arxiv_2109_09082/WeakConvergence.lean) | Section 3 (Algorithm 3.1, Eqs. (3.3)–(3.9), Theorem 3.1) | `alg1Seq`, `alg1W`, `mem_nullPointSet_of_alg1W_eq_alg1Seq_succ`, `alg1Seq_one_step_bound`, `sub_resolvent_mem_opAdd`, `alg1Seq_tendsto_toWeakSpace`, `theorem3_5_counterexample_theta_zero` |
| [`StrongConvergence.lean`](Papers/arxiv_2109_09082/StrongConvergence.lean) | Section 3 (Algorithm 3.2, Eqs. (3.10)–(3.15)) | `alg2Seq`, `alg2W`, `alg2Z`, `alg2Seq_norm_sub_le_max`, `alg2Seq_one_step_norm_sq_bound`, `alg2Seq_one_step_inner_bound`, `weakClusterSet_subset_of_tendsto_alg2`, `limsup_alg2_rhs_le_zero` |
| [`Theorem36Cases.lean`](Papers/arxiv_2109_09082/Theorem36Cases.lean) | Section 3 (Theorem 3.2 Cases (II) & (III), Eqs. (3.20)–(3.21)) | `alg2Seq_tendsto_caseIII`, `alg2Seq_tendsto_caseII`, `alg2Seq_tendsto_caseII_of_antitone`, `theorem3_6_caseII_counterexample` |
| [`Theorem36.lean`](Papers/arxiv_2109_09082/Theorem36.lean) | Section 3 (Theorem 3.2 Case (I) & unified theorem, Eqs. (3.16)–(3.19)) | `alg2Seq_tendsto_caseI`, `alg2Seq_tendsto_nearestPointProj` |
| [`Applications.lean`](Papers/arxiv_2109_09082/Applications.lean) | Sections 4.1, 4.2, and 5 (Eq. (4.1)–Theorem 4.4, Examples 5.1–5.3) | `mem_nullPointSet_subdifferential_ite_iff`, `convexOpt_alg1Seq_tendsto_toWeakSpace`, `convexOpt_alg2Seq_tendsto_nearestPointProj`, `isVariationalInequalitySol_iff_mem_nullPointSet`, `vi_alg1Seq_tendsto_toWeakSpace`, `vi_alg2Seq_tendsto_nearestPointProj`, `example5_1_strong_convergence`, `example5_2_strong_convergence`, `example5_3_lasso_strong_convergence` |
