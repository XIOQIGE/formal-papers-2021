# Formalization of `arXiv:2106.01724`: Liouville Theorems for Elliptic Differential Inequalities on the Heisenberg Group

## Formalization Notes

### 1. Sign-Definiteness ($u, v \ge 0$) in Lemma 2.2: Whole-Space Theorem 1.1 Holds Sign-Changing, Half-Space Theorems 1.2 & 1.3 Fail Without $u, v \ge 0$

- **Source Location**: `main.tex` (`arXiv:2106.01724`), Section 1 (Theorems 1.1–1.3, lines 160–203) and Section 2, Lemma 2.2 (Eq. (2.5)–Eq. (2.9), lines 322–395).
- **Description**: In Section 1 (line 161), the paper states that it removes the positivity assumption on $(u, v)$ for general exponents $m_1, m_2 > 0$, and states Theorems 1.1–1.3 and Lemma 2.2 without a sign restriction on $u$ or $v$ (interpreting $u^{m_1}, v^{m_2}$ via the odd-signed power $\mathrm{signedRpow}(x, m) = \mathrm{sign}(x)\,|x|^m$). However, in the proof of Lemma 2.2 (Eq. (2.7)–Eq. (2.8), lines 343–363), the pointwise lower bound
  $$
  \Delta_{\mathbf{H}}(f_i \varphi^b) \ge b f_i \varphi^{b-1}\Delta_{\mathbf{H}}\varphi + 2b\varphi^{b-1}\nabla_{\mathbf{H}} f_i \cdot \nabla_{\mathbf{H}}\varphi
  $$
  (obtained by dropping the nonnegative terms $b(b-1)f_i\varphi^{b-2}|\nabla_{\mathbf{H}}\varphi|^2 + \varphi^b\Delta_{\mathbf{H}} f_i \ge 0$) is multiplied by $-u^{m_1}$ (and $-v^{m_2}$) to deduce
  $$
  -\int_{D_i} u^{m_1}\Delta_{\mathbf{H}}(f_i\varphi^b)\,d\eta \le b\int_{D_i} |u|^{m_1} f_i \varphi^{b-1}|\Delta_{\mathbf{H}}\varphi|\,d\eta + 2b\int_{D_i} |u|^{m_1}\varphi^{b-1}|\nabla_{\mathbf{H}} f_i|\,|\nabla_{\mathbf{H}}\varphi|\,d\eta.
  $$
  When $u < 0$, $-u^{m_1} > 0$, which reverses the inequality and gives the dropped terms $b(b-1)f_i\varphi^{b-2}|\nabla_{\mathbf{H}}\varphi|^2 + \varphi^b\Delta_{\mathbf{H}} f_i$ a strictly positive contribution on the left-hand side:
  - **Whole space $\Omega_1 = \mathbf{H}_N$ (Theorem 1.1 IS TRUE for sign-changing solutions)**: Since $f_1 \equiv 1$ has $\nabla_{\mathbf{H}} f_1 = 0$ and $\Delta_{\mathbf{H}} f_1 = 0$, retaining *both* terms of $\Delta_{\mathbf{H}}(\varphi^b) = b(b-1)\varphi^{b-2}|\nabla_{\mathbf{H}}\varphi|^2 + b\varphi^{b-1}\Delta_{\mathbf{H}}\varphi$ with $b \ge 2\max(\lambda_1, \lambda_2) + 3$ and $|u^{m_1}| = |u|^{m_1}$ allows $b(b-1)|u|^{m_1}\varphi^{b-2}|\nabla_{\mathbf{H}}\varphi|^2$ to be estimated by Hölder's inequality with the exact same scaling exponent as $b|u|^{m_1}\varphi^{b-1}|\Delta_{\mathbf{H}}\varphi|$. Thus Theorem 1.1 holds in full sign-changing generality without `hu_nonneg` or `hv_nonneg`.
  - **Half-spaces $\Omega_2 = \{x_1 > 0\}$ and $\Omega_3 = \{\tau > 0\}$ (Theorems 1.2 and 1.3 ARE FALSE without $u, v \ge 0$)**: On half-spaces, the boundary weight $f_i = w_+^\alpha$ satisfies $\Delta_{\mathbf{H}}(w_+^\alpha) = \alpha(\alpha - 1)w_+^{\alpha-2}|\nabla_{\mathbf{H}} w|^2 > 0$ throughout the interior, and strictly negative smooth profiles $(u, v) < 0$ satisfy the weak differential inequalities for exponents well below the claimed critical thresholds $\Lambda - \alpha$ and $\Lambda - 2\alpha$.
- **Formal Counterexamples ([`Examples.lean`](Papers/arxiv_2106_01724/Examples.lean))**:
  1. **Pointwise Lemma 2.2 step (`lemma22_sign_definiteness_counterexample`)**: On $\Omega_2 = \{x_1 > 0\} \subset \mathbf{H}_1$ with $m_1 = 1$, $u \equiv -1$, $\alpha = 2$, $f_2(\eta) = (\max(x_1, 0))^2$, and $\varphi = \mathrm{quarticCutoff}\;2$, at $\eta_0 = \langle e_1, 0, 0\rangle$ we have $-u(\eta_0)^{m_1}\Delta_{\mathbf{H}}(f_2\varphi^4)(\eta_0) = 2 > 0$ while Lemma 2.2's right-hand integrand evaluates to $0$.
  2. **Theorem 1.2 weak-solution counterexample (`theorem1_2_sign_changing_counterexample`, `not_liouville_firstCoordHalfSpace_without_nonneg`)**: On $\Omega_2 = \{x_1 > 0\} \subset \mathbf{H}_1$ ($Q = 4$) with $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (5/4, 5/4, 1, 1, 0, 0)$, all hypotheses of Theorem 1.2 hold ($\gamma_1 = \gamma_2 = 0 > -1$, $\alpha = 5$, $\Lambda = 10$, $Q = 4 \le 5 = \Lambda - \alpha$), yet the smooth negative pair agreeing on $\Omega_2$ with $u(\eta) = v(\eta) = -(x_1 + 1)^{-8} < 0$ satisfies `IsWeakSolution (firstCoordHalfSpace 1 le_rfl) (5/4) (5/4) 1 1 0 0 u v` ($\Delta_{\mathbf{H}} u + |v|^{5/4} = -71(x_1 + 1)^{-10} \le 0$ on $\Omega_2$) and is nonzero everywhere.
  3. **Theorem 1.3 weak-solution counterexample (`theorem1_3_sign_changing_counterexample`, `not_liouville_verticalHalfSpace_without_nonneg`)**: On $\Omega_3 = \{\tau > 0\} \subset \mathbf{H}_2$ ($Q = 6$) with $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (9/8, 9/8, 1, 1, 1, 1)$, all hypotheses of Theorem 1.3 hold ($\gamma_1 = \gamma_2 = 1 > 0$, $\alpha = 9$, $\Lambda = 26$, $Q = 6 \le 8 = \Lambda - 2\alpha$), yet the smooth negative pair agreeing on $\Omega_3$ with $u(\eta) = v(\eta) = -(\tau + 1 + (1 + \|x\|^2 + \|y\|^2)^{-1/2})^{-20} < 0$ satisfies `IsWeakSolution (verticalHalfSpace 2) (9/8) (9/8) 1 1 1 1 u v` and is nonzero everywhere.
- **Resolution in Formalization**:
  - Whole-space Theorem 1.1 (`aPriori_wholeDomain` in [`APrioriEstimates.lean`](Papers/arxiv_2106_01724/APrioriEstimates.lean); `liouville_wholeDomain`, `liouville_wholeDomain_with_gamma_hyp`, `liouville_wholeDomain_of_continuous`, `liouville_wholeDomain_of_quarticCutoff`, `liouville_wholeDomain_of_cesaroDyadicCutoff` in [`WholeSpaceLiouville.lean`](Papers/arxiv_2106_01724/WholeSpaceLiouville.lean); `liouville_wholeDomain_of_radialDecayCutoff` in [`WholeSpaceRadialLiouville.lean`](Papers/arxiv_2106_01724/WholeSpaceRadialLiouville.lean)) is proved **without** any nonnegativity assumption on $u$ or $v$.
  - Half-space Theorems 1.2, 1.3, and Remark 1.4 (`liouville_firstCoordHalfSpace`, `liouville_verticalHalfSpace`, `liouville_horizontalHalfSpace`, `liouville_tiltedVerticalHalfSpace`, `aPriori_firstCoordHalfSpace`, and `aPriori_verticalHalfSpace` in [`HalfSpaceLiouville.lean`](Papers/arxiv_2106_01724/HalfSpaceLiouville.lean), and `aPriori_decoupled_I`, `aPriori_decoupled_J` in [`APrioriEstimates.lean`](Papers/arxiv_2106_01724/APrioriEstimates.lean)) include the necessary explicit nonnegativity hypotheses `hu_nonneg` and `hv_nonneg`.

### 2. Missing Individual Dyadic Exponent Hypotheses ($\beta_1, \beta_2 \le 0$) in Section 3, Third Proof (Eq. (3.22))

- **Source Location**: `main.tex` (`arXiv:2106.01724`), Section 3, third proof of Theorem 1.1 (Eq. (3.22), lines 656–658).
- **Description**: For the Cesàro dyadic sum cutoff $\varphi^{(3)}_n(\eta) = \frac{1}{n}\sum_{k=n+1}^{2n}\varphi_{2^{k-1}}(\eta)$, Eq. (3.22) estimates the disjoint-annulus sum of dyadic integrals by claiming
  $$
  \sum_{k=n+1}^{2n} 2^{k\beta_j} \lesssim n \cdot 2^{n\beta_j}, \qquad \beta_j := (1 - \lambda_j)\gamma_j - 2\lambda_j + Q \quad (j = 1, 2).
  $$
  However, $\sum_{k=n+1}^{2n} 2^{k\beta_j} \lesssim n \cdot 2^{n\beta_j}$ (and likewise $\sum_{k=n+1}^{2n} 2^{(k-1)\beta_j} \lesssim n \cdot 2^{n\beta_j}$) holds if and only if $\beta_j \le 0$: when $\beta_j > 0$, the geometric sum grows like $2^{2n\beta_j}$, exceeding $n \cdot 2^{n\beta_j}$ by the unbounded factor $2^{n\beta_j}/n \to \infty$. While the Theorem 1.1 dimension condition $Q \le \Lambda$ guarantees that a coupled linear combination of $\beta_1/\lambda_1$ and $\beta_2/\lambda_2$ is nonpositive ($\sigma_{I_1} \le 0$ or $\sigma_{J_1} \le 0$), for asymmetric exponents one of $\beta_1, \beta_2$ can be strictly positive even when $Q \le \Lambda$.
- **Formal Counterexample ([`Examples.lean`](Papers/arxiv_2106_01724/Examples.lean))**: In `cesaroDyadic_sum_bound_counterexample`, taking $N = 1$ ($Q = 4$) and $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (2, 3, 1, 1, 4, 0)$ satisfies all hypotheses of Theorem 1.1 ($0 < m_1 < q$, $0 < m_2 < p$, $\gamma_1, \gamma_2 > -2$, and $Q = 4 \le 6 = \Lambda$) with $\beta_1 = -4 \le 0$, yet $\lambda_2 = 3/2$ gives $\beta_2 = 1 > 0$, and no constant $C > 0$ satisfies $\sum_{k=n+1}^{2n} 2^{(k-1)\beta_2} \le C n 2^{n\beta_2}$ or $\sum_{k=n+1}^{2n} 2^{k\beta_2} \le C n 2^{n\beta_2}$ for all $n \ge 1$.
- **Amended Statements**: `cesaroDyadicCutoff_K_le` and `cesaroDyadicCutoff_M_le` in [`CesaroDyadicCutoff.lean`](Papers/arxiv_2106_01724/CesaroDyadicCutoff.lean) and `liouville_wholeDomain_of_cesaroDyadicCutoff` in [`WholeSpaceLiouville.lean`](Papers/arxiv_2106_01724/WholeSpaceLiouville.lean) add the explicit individual exponent hypotheses `hβ₁ : (1 - conjugateExp1 p m₂) * γ₁ - 2 * conjugateExp1 p m₂ + homDim N ≤ 0` and `hβ₂ : (1 - conjugateExp2 q m₁) * γ₂ - 2 * conjugateExp2 q m₁ + homDim N ≤ 0`. Note that Theorem 1.1 itself (`liouville_wholeDomain`, proved via Proof 1 `liouville_wholeDomain_of_quarticCutoff` and Proof 2 `liouville_wholeDomain_of_radialDecayCutoff`) requires **no** extra $\beta_j \le 0$ hypothesis beyond $Q \le \Lambda$.

## Source & Attribution

- **Title**: *Liouville theorems to system of elliptic differential inequalities on the Heisenberg group*
- **Author(s)**: Yadong Zheng
- **Copyright**: Copyright © 2021 Yadong Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01724 (`arXiv:2106.01724`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes in Lean 4 (`namespace Papers.arxiv_2106_01724`) the Liouville-type nonexistence results of Yadong Zheng (`arXiv:2106.01724`) for the quasilinear elliptic system
$$
\begin{cases}
  \Delta_{\mathbf{H}} u^{m_1} + |\eta|_{\mathbf{H}}^{\gamma_1} |v|^p \le 0 & \text{in } \Omega, \\
  \Delta_{\mathbf{H}} v^{m_2} + |\eta|_{\mathbf{H}}^{\gamma_2} |u|^q \le 0 & \text{in } \Omega
\end{cases}
$$
on the Heisenberg group $\mathbf{H}_N = (\mathbb{R}^N \times \mathbb{R}^N \times \mathbb{R}, \circ)$ (`PaperLib.Analysis.HeisenbergHeat.Group`, `HeisenbergGroupN N`) of homogeneous dimension $Q = 2N + 2$, with $p > m_2 > 0$, $q > m_1 > 0$, $\lambda_1 = \frac{p}{p - m_2}$, $\lambda_2 = \frac{q}{q - m_1}$, $\alpha = \max\{\lambda_1, \lambda_2\}$, and critical exponent
$$
\Lambda = 2 + \max\left\{
  \frac{m_1\bigl(m_2(\gamma_1 + 2) + p(\gamma_2 + 2)\bigr)}{pq - m_1 m_2},
  \frac{m_2\bigl(m_1(\gamma_2 + 2) + q(\gamma_1 + 2)\bigr)}{pq - m_1 m_2}
\right\}.
$$

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Whole space $\Omega_1 = \mathbf{H}_N$ (`Theorem 1.1`, $Q \le \Lambda$, full sign-changing generality)**: Proved without any nonnegativity restriction on $(u, v)$ across all three Section 3 test-function families — smooth quartic radial cutoffs (`liouville_wholeDomain_of_quarticCutoff`), radial power-decay cutoffs (`liouville_wholeDomain_of_radialDecayCutoff`), and Cesàro averages of dyadic radial cutoffs (`liouville_wholeDomain_of_cesaroDyadicCutoff`, under the repaired dyadic exponents $\beta_1, \beta_2 \le 0$; see `## Formalization Notes`).
- **Horizontal half-spaces (`Theorem 1.2` on $\Omega_2 = \{x_1 > 0\}$ and `Remark 1.4` on $\{\langle a, x\rangle + \langle b, y\rangle + d > 0\}$, $Q \le \Lambda - \alpha$)**: Proved for nonnegative weak solutions in `liouville_firstCoordHalfSpace` and `liouville_horizontalHalfSpace`, paired with a formal `IsWeakSolution` counterexample (`theorem1_2_sign_changing_counterexample`) refuting the literal sign-changing statement.
- **Non-horizontal / vertical half-spaces (`Theorem 1.3` on $\Omega_3 = \{\tau > 0\}$ and `Remark 1.4` on $\{\langle a, x\rangle + \langle b, y\rangle + c\tau + d > 0\}$, $Q \le \Lambda - 2\alpha$)**: Proved for nonnegative weak solutions in `liouville_verticalHalfSpace` and `liouville_tiltedVerticalHalfSpace`, paired with a formal `IsWeakSolution` counterexample (`theorem1_3_sign_changing_counterexample`) refuting the literal sign-changing statement.
- **Formalization notes (`## Formalization Notes`)**: Documents (1) why whole-space Theorem 1.1 holds for sign-changing solutions while half-space Theorems 1.2 & 1.3 require $u, v \ge 0$ (`hu_nonneg`, `hv_nonneg`), and (2) why the Cesàro dyadic geometric sum in Eq. (3.22) requires $\beta_1, \beta_2 \le 0$ (`cesaroDyadic_sum_bound_counterexample`).

## Module Structure

| Module | Role |
|:--- |:--- |
| [`Papers/arxiv_2106_01724.lean`](Papers/arxiv_2106_01724/) | Root export module re-exporting all 13 paper modules. |
| [`Definitions.lean`](Papers/arxiv_2106_01724/Definitions.lean) | Exponents ($\lambda_1, \lambda_2, \alpha, \Lambda, \sigma_{I_k}, \sigma_{J_k}$), domains ($\Omega_1, \Omega_2, \Omega_3$, general half-spaces), horizontal gradient, $W_{\mathrm{loc}}^{1,p}(\Omega)$, admissible test functions, and `IsWeakSolution` (Definition 2.1). |
| [`SubLaplacianCalculus.lean`](Papers/arxiv_2106_01724/SubLaplacianCalculus.lean) | Horizontal product and power rules for $\Delta_{\mathrm{H}}$, affine half-space weights $w_+^\alpha$, and admissibility of $\varphi^b$ on $\mathbf{H}_N$. |
| [`HalfSpaceTestAdmissibility.lean`](Papers/arxiv_2106_01724/HalfSpaceTestAdmissibility.lean) | Admissibility (`IsAdmissibleTest`) of weighted half-space cutoffs $w_+^\alpha \varphi^b$ on general half-spaces $\{w > 0\}$. |
| [`APrioriEstimates.lean`](Papers/arxiv_2106_01724/APrioriEstimates.lean) | Lemma 2.2 (Eq. (2.4), Eq. (2.5)–Eq. (2.9)): sign-changing whole-space a priori bounds (`aPriori_wholeDomain`) and general nonnegative decoupled bounds (`aPriori_decoupled_I`, `aPriori_decoupled_J`). |
| [`TestFunctions.lean`](Papers/arxiv_2106_01724/TestFunctions.lean) | Section 3 & Section 4 first test family: smooth quartic radial cutoffs $\varphi_R$ (Eq. (3.2)–Eq. (3.4), Eq. (4.2)–Eq. (4.4), Eq. (4.7)–Eq. (4.8)). |
| [`CesaroDyadicCutoff.lean`](Papers/arxiv_2106_01724/CesaroDyadicCutoff.lean) | Section 3 third test family: Cesàro averages $\frac{1}{n}\sum_{k=n+1}^{2n} \varphi_k$ of dyadic radial cutoffs (Eq. (3.22)). |
| [`RadialDecayCutoff.lean`](Papers/arxiv_2106_01724/RadialDecayCutoff.lean) | Section 3 second test family: radial power-decay cutoffs $\omega(\eta)\xi_k(\eta)$ (Eq. (3.8)–Eq. (3.17)). |
| [`ExhaustionTools.lean`](Papers/arxiv_2106_01724/ExhaustionTools.lean) | Monotone ball exhaustion, dominated convergence annulus decay, smooth global integration by parts, and local integrability bridges for weak solutions. |
| [`WholeSpaceRadialLiouville.lean`](Papers/arxiv_2106_01724/WholeSpaceRadialLiouville.lean) | Second proof of sign-changing Theorem 1.1 on $\mathbf{H}_N$ via radial power-decay cutoffs. |
| [`WholeSpaceLiouville.lean`](Papers/arxiv_2106_01724/WholeSpaceLiouville.lean) | First and third proofs of sign-changing Theorem 1.1 on $\mathbf{H}_N$ via quartic and Cesàro dyadic cutoffs, plus continuous pointwise corollaries. |
| [`HalfSpaceLiouville.lean`](Papers/arxiv_2106_01724/HalfSpaceLiouville.lean) | Proofs of Theorem 1.2, Theorem 1.3, Remark 1.4, and half-space a priori bounds (`aPriori_affineHalfSpace`, `aPriori_firstCoordHalfSpace`, `aPriori_verticalHalfSpace`) on horizontal and non-horizontal half-spaces. |
| [`HalfSpaceCounterexampleTools.lean`](Papers/arxiv_2106_01724/HalfSpaceCounterexampleTools.lean) | Classical-to-weak subsolution bridge (`isWeakSolution_of_smooth_subsolution_affineHalfSpace`), smooth positive shift, and sub-Laplacian power chain rule for half-space counterexamples. |
| [`Examples.lean`](Papers/arxiv_2106_01724/Examples.lean) | Non-vacuity witnesses, supercritical sharpness ($Q > \Lambda$), and formal counterexamples for Lemma 2.2, sign-changing Theorems 1.2 & 1.3, and Eq. (3.22). |

## Source Correspondence

| Source Ref | Source Statement | Lean Name | Lean Signature | File | Key Diffs | Status |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 1, Eq. (1.5) | Critical exponent $\Lambda$ and $\alpha$ | `criticalExp`, `weightExp` | `(p q m₁ m₂ γ₁ γ₂ : ℝ) → ℝ` | `Definitions.lean` | Exact closed-form formulas | Proved |
| Sec. 2, Def. 2.1 | Weak solution $(u, v)$ on $\Omega$ (Eq. (2.2)–Eq. (2.3)) | `IsWeakSolution` | `(Ω : Set (HeisenbergGroupN N)) (p q m₁ m₂ γ₁ γ₂ : ℝ) (u v : HeisenbergGroupN N → ℝ) : Prop` | `Definitions.lean` | Uses `signedRpow` for $u^{m_1}, v^{m_2}$ and globally $C^1$ `IsAdmissibleTest Ω ψ` | Proved |
| Sec. 2, Lem. 2.2 | A priori integral bounds (Eq. (2.4), Eq. (2.5)–Eq. (2.9)) | `aPriori_wholeDomain`, `aPriori_decoupled_I`, `aPriori_decoupled_J`, `aPriori_affineHalfSpace`, `aPriori_firstCoordHalfSpace`, `aPriori_verticalHalfSpace` | `IsWeakSolution ... → ... → I ^ (1 - m₁*m₂/(p*q)) ≤ ... ∧ J ^ (1 - m₁*m₂/(p*q)) ≤ ...` | `APrioriEstimates.lean`; `HalfSpaceLiouville.lean` | Whole-space bound holds sign-changing; half-space bounds require `hu_nonneg`, `hv_nonneg` (`## Formalization Notes` §1) | Proved |
| Sec. 1 & 3, Thm. 1.1 | Whole-space Liouville theorem on $\Omega_1 = \mathbf{H}_N$ for $Q \le \Lambda$ (Eq. (1.5)) | `liouville_wholeDomain`, `liouville_wholeDomain_of_quarticCutoff`, `liouville_wholeDomain_of_radialDecayCutoff`, `liouville_wholeDomain_of_cesaroDyadicCutoff` | `IsWeakSolution (wholeDomain N) ... → homDim N ≤ criticalExp ... → u =ᵐ 0 ∧ v =ᵐ 0` | `WholeSpaceLiouville.lean`; `WholeSpaceRadialLiouville.lean` | Proved in full sign-changing generality; Proof 3 adds `hβ₁, hβ₂ ≤ 0` (`## Formalization Notes` §2) | Proved |
| Sec. 1 & 4, Thm. 1.2 | Horizontal half-space Liouville theorem on $\Omega_2 = \{x_1 > 0\}$ for $Q \le \Lambda - \alpha$ (Eq. (1.6)) | `liouville_firstCoordHalfSpace`, `theorem1_2_sign_changing_counterexample` | `IsWeakSolution (firstCoordHalfSpace N hN) ... → ... → (∀ η ∈ ..., 0 ≤ u η) → (∀ η ∈ ..., 0 ≤ v η) → u =ᵐ 0 ∧ v =ᵐ 0` | `HalfSpaceLiouville.lean`; `Examples.lean` | Explicit `hu_nonneg`, `hv_nonneg` paired with formal `IsWeakSolution` counterexample (`## Formalization Notes` §1) | Proved |
| Sec. 1 & 4, Thm. 1.3 | Vertical half-space Liouville theorem on $\Omega_3 = \{\tau > 0\}$ for $Q \le \Lambda - 2\alpha$ (Eq. (1.7)) | `liouville_verticalHalfSpace`, `theorem1_3_sign_changing_counterexample` | `IsWeakSolution (verticalHalfSpace N) ... → ... → (∀ η ∈ ..., 0 ≤ u η) → (∀ η ∈ ..., 0 ≤ v η) → u =ᵐ 0 ∧ v =ᵐ 0` | `HalfSpaceLiouville.lean`; `Examples.lean` | Explicit `hu_nonneg`, `hv_nonneg` paired with formal `IsWeakSolution` counterexample (`## Formalization Notes` §1) | Proved |
| Sec. 1 & 4, Rem. 1.4 | General horizontal and non-horizontal half-spaces $\{\langle a, x\rangle + \langle b, y\rangle + d > 0\}$ and $\{\langle a, x\rangle + \langle b, y\rangle + c\tau + d > 0\}$ | `liouville_horizontalHalfSpace`, `liouville_tiltedVerticalHalfSpace` | `IsWeakSolution (horizontalHalfSpace N a b d) ... → ...` and `IsWeakSolution (tiltedVerticalHalfSpace N a b c d) ... → ...` | `HalfSpaceLiouville.lean` | Covers arbitrary $(a, b, c, d)$ including degenerate constant weights | Proved |
