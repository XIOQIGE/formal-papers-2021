# Formalization of `arXiv:2106.00902`

- **Title**: On the necessary and sufficient conditions for Peng's law of large numbers under sublinear expectations
- **Authors**: Xinpeng Li, Gaofeng Zong
- **Source**: `arXiv:2106.00902v1` (`https://arxiv.org/abs/2106.00902`, `main.tex`)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, `SOURCE_LICENSE.txt`)
- **Axioms**: Proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Exponent Scaling in `Example 4.7` (`main.tex` lines 365–371)

- **Source location**: `main.tex` (`arXiv:2106.00902v1`), Section 4, `Example 4.7`, lines 365–371.
- **Note**: In `Example 4.7`, the authors define $\Omega = \mathbb{N}$, $X(j) = j$, and $\mathcal{P} = \{P_m : m \in \mathbb{N}\}$ with $P_1(\{1\}) = 1$ and, for $m \geq 2$,
  $$P_m(\{1\}) = 1 - \frac{1}{m^2}, \qquad P_m(\{km\}) = \frac{1}{m^3} \quad (k = 1, 2, \dots, m),$$
  and claim that $\lim_{n \to \infty} \mathbb{E}^{\mathcal{P}}[\psi_n(X)] = 0$ while $\lim_{\lambda \to \infty} \mathbb{E}^{\mathcal{P}}[(|X| - \lambda)^+] = \frac{1}{2} \neq 0$.
  With the polynomial atom positions $km$ and weights $1/m^3$, evaluating at $n = m^2$ ($m \geq 2$) gives $km \geq m^2$ for $k = m$ (and more generally $km \geq m^2 - 1$ for $k = m$), so
  $$\mathbb{E}^{\mathcal{P}}[\psi_{m^2}(X)] \geq E_{P_m}[\psi_{m^2}(X)] \geq \frac{1}{m^3} \cdot m^2 = \frac{1}{m},$$
  and in fact taking $m$ with $m^2 \geq n$ gives $\sup_{m \geq 2} E_{P_m}[\psi_n(X)] \geq \frac{1}{16}$ along $n = m^2$ (as formalized in `example47Orig_upperExpectation_psiCutoff_sq_ge`), so $\lim_{n \to \infty} \mathbb{E}^{\mathcal{P}}[\psi_n(X)] \neq 0$.
- **Lean counterexample**: [`Papers.arxiv_2106_00902.example47Orig_upperExpectation_psiCutoff_sq_ge`](Papers/arxiv_2106_00902/Examples.lean) and [`Papers.arxiv_2106_00902.not_tendsto_example47Orig_psiCutoff`](Papers/arxiv_2106_00902/Examples.lean).
- **Formalized statement**: Replacing the polynomial support/weights with dyadic atoms $2^k$ ($k = 1, \dots, M$, $M = m + 1 \geq 2$) carrying weights $P_m(\{2^k\}) = \frac{1}{2 M \cdot 2^k}$ and $P_m(\{1\}) = 1 - \sum_{k=1}^M \frac{1}{2 M \cdot 2^k}$ preserves both conclusions of `Example 4.7`:
  $$\lim_{n \to \infty} \mathbb{E}^{\mathcal{P}}[\psi_n(X)] = 0 \qquad \text{and} \qquad \lim_{\lambda \to \infty} \mathbb{E}^{\mathcal{P}}[(|X| - \lambda)^+] = \frac{1}{2} \neq 0,$$
  formalized in [`Papers.arxiv_2106_00902.tendsto_example47_upperExpectation_psiCutoff`](Papers/arxiv_2106_00902/Examples.lean) and [`Papers.arxiv_2106_00902.tendsto_example47_upperExpectation_tailExcess`](Papers/arxiv_2106_00902/Examples.lean).

### 2. Explicit Tightness Hypothesis in Eq. `(4.1)` and `Theorem 4.6` (`main.tex`, Section 4)

- **Source location**: `main.tex` (`arXiv:2106.00902v1`), Section 4, eq. `(4.1)` and `Theorem 4.6` (eq. `(4.3)`).
- **Note**: In Section 4, eq. `(4.1)` invokes the Hu–Li / Li–Lin representation theorem to represent the sublinear distribution of $X_1$ on $C_{b,\mathrm{Lip}}(\mathbb{R})$ by a weakly compact, convex family $\mathcal{P}_0$ of Borel probability measures on $\mathbb{R}$. For a general sublinear expectation on $C_{b,\mathrm{Lip}}(\mathbb{R})$, existence of a Borel probability representation (with no mass escaping to infinity in the one-point compactification) requires tightness of the sublinear distribution of $X_1$.
- **Formalized statement**: The formalization makes this standing tightness assumption explicit via [`Papers.arxiv_2106_00902.IsTightDist`](Papers/arxiv_2106_00902/CredalRepresentation.lean) in both [`Papers.arxiv_2106_00902.exists_weaklyCompact_convex_credal_rep`](Papers/arxiv_2106_00902/CredalRepresentation.lean) (eq. `(4.1)`) and [`Papers.arxiv_2106_00902.tendsto_exp_comp_sum_div_iff`](Papers/arxiv_2106_00902/SublinearLLN.lean) (`Theorem 4.6`, eq. `(4.3)`). As established in [`Papers.arxiv_2106_00902.IsTightDist.of_psiCutoff_tendsto`](Papers/arxiv_2106_00902/CredalRepresentation.lean), condition `(i)` of `Theorem 4.6` ($\mathbb{E}[\psi_n(X_1)] \to 0$) automatically implies `IsTightDist S (X 0)` (and convergence of $\mathbb{E}[\varphi(S_n/n)]$ likewise implies tightness of $X_0$); carrying `IsTightDist S (X 0)` explicitly follows the paper's reduction via eq. `(4.1)` and `Proposition 4.4`.

### 3. Test-Function Class $C_{b,\mathrm{Lip}}(\mathbb{R})$ in `Theorem 4.6` (`main.tex`, Section 4)

- **Source location**: `main.tex` (`arXiv:2106.00902v1`), Section 4, `Definition 4.1` and `Theorem 4.6` (eq. `(4.3)`).
- **Note**: `Theorem 4.6` (eq. `(4.3)`) is written in the source preprint for all $\varphi \in C_b(\mathbb{R})$, whereas `Definition 4.1` only requires the random-variable space $\mathcal{H}$ to be closed under compositions $\varphi(X_1, \dots, X_n)$ for $\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R}^n)$, so $\varphi(S_n / n) \in \mathcal{H}$ is in general guaranteed only for $\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R})$.
- **Formalized statement**: [`Papers.arxiv_2106_00902.tendsto_exp_comp_sum_div_iff`](Papers/arxiv_2106_00902/SublinearLLN.lean) states eq. `(4.3)` for all $\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R})$ (`IsBoundedLip`). On the canonical space, [`Papers.arxiv_2106_00902.tendsto_upperExpectation_canonicalPartialSum_div_iff`](Papers/arxiv_2106_00902/CanonicalPengLLN.lean) and [`Papers.arxiv_2106_00902.tendsto_upperExpectation_canonicalPartialSum_div_iff_boundedLip`](Papers/arxiv_2106_00902/CanonicalPengLLN.lean) (`Theorem 3.2`, eq. `(3.3)`) show that convergence for all $\varphi \in C_b(\mathbb{R})$ and for all $\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R})$ are equivalent.

## Source & Attribution

- **Title**: *On the necessary and sufficient conditions for Peng's law of large numbers under sublinear expectations*
- **Author(s)**: Xinpeng Li, Gaofeng Zong
- **Copyright**: Copyright © 2021 Xinpeng Li, Gaofeng Zong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00902 (`arXiv:2106.00902`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, and examples in the compiled text of `arXiv:2106.00902v1` (Sections 2–4 and Section 5 proofs):

1. **Canonical kernel-generated credal model (`Section 2`)**:
   - Canonical sample space $\Omega = \mathbb{R}^{\mathbb{N}}$, coordinate random variables $X_i(\omega) = \omega_i$, partial sums $S_n = \sum_{i < n} X_i$, and natural filtration $\{\mathcal{F}_n\}_{n \in \mathbb{N}}$.
   - Kernel-generated credal families $\mathcal{P}$ constructed via the Ionescu–Tulcea trajectory measure (`Kernel.trajMeasure`, eq. `(2.1)`), including i.i.d. product realizations.
   - Two-sided conditional expectation bounds $-\mathbb{E}^{\mathcal{P}}[-\varphi(X_i)] \leq E_P[\varphi(X_i) \mid \mathcal{F}_{i-1}] \leq \mathbb{E}^{\mathcal{P}}[\varphi(X_i)]$ (`Proposition 2.1`, eq. `(2.2)`).
   - Ottaviani's maximal inequality (`Proposition 2.3`) and its shifted-block form on canonical i.i.d. credal families.
2. **Laws of large numbers on canonical space (`Section 3`)**:
   - Weak law of large numbers with moving interval $[\underline{\mu}_n, \overline{\mu}_n]$ (`Theorem 3.1`, equations `(3.1)` and `(3.2)`), proved via truncated martingale differences, Chebyshev's inequality, layer-cake second-moment estimates, and convex-compact realization of intermediate means.
   - Necessary and sufficient conditions for Peng's law of large numbers on canonical space (`Theorem 3.2`, equation `(3.3)`): convergence of $\mathbb{E}^{\mathcal{P}}[\varphi(S_n / n)]$ to $\max_{\underline{\mu} \leq \mu \leq \overline{\mu}} \varphi(\mu)$ for all $\varphi \in C_b(\mathbb{R})$ holds if and only if $n V(|X_0| \geq n) \to 0$, $\overline{\mu}_n \to \overline{\mu}$, and $\underline{\mu}_n \to \underline{\mu}$.
3. **Laws of large numbers on general sublinear expectation spaces (`Section 4`)**:
   - Peng's axiomatic sublinear expectation spaces $(\Omega, \mathcal{H}, \mathbb{E})$ over $C_{b,\mathrm{Lip}}$ (`Definition 4.1`), sublinear distributions, identical distribution (`Definition 4.2`), and sequential Peng independence (`Definition 4.3`).
   - Tightness (`IsTightDist`) and the compact-convex Borel credal representation `(4.1)` via one-point compactification and the Riesz–Markov–Kakutani representation theorem.
   - Canonical reduction of finite-dimensional $C_{b,\mathrm{Lip}}$ expectations of an i.i.d. sequence on $(\Omega, \mathcal{H}, \mathbb{E})$ to `canonicalIIDLawSet` (`Proposition 4.4`) via finite-grid piecewise step kernels.
   - Smooth-ramp truncation cutoff $\psi_n(x) = \max(0, \min(n, n(|x| - (n - 1))))$, variational sup-convolution formula `(4.2)`, and indicator sandwich (`Proposition 4.5`).
   - Necessary and sufficient conditions for Peng's law of large numbers on general sublinear expectation spaces (`Theorem 4.6`, equation `(4.3)`).
   - Separating examples (`Examples 4.7` and `4.8`), including a repaired realization of `Example 4.7` alongside a formal counterexample for the literal polynomial exponents in `arXiv:2106.00902v1` (see `## Formalization Notes`).

## Section-to-Module Map

| Source Reference (`main.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2, eq. `(2.1)`, `Proposition 2.1` (eq. `(2.2)`) | [`Papers/arxiv_2106_00902/CanonicalSpace.lean`](Papers/arxiv_2106_00902/CanonicalSpace.lean) | `CanonicalSpace`, `canonicalRV`, `canonicalPartialSum`, `canonicalFiltration`, `canonicalLawSet`, `canonicalIIDLawSet`, `productMeasure_mem_canonicalIIDLawSet`, `condExp_canonicalRV_le_upperExpectation`, `neg_upperExpectation_neg_le_condExp_canonicalRV` |
| Section 2, `Proposition 2.3` | [`Papers/arxiv_2106_00902/Ottaviani.lean`](Papers/arxiv_2106_00902/Ottaviani.lean) | `ottaviani_inequality`, `ottaviani_inequality_sup'`, `ottaviani_inequality_iSup`, `ottaviani_inequality_shift` |
| Section 3, `Theorem 3.1` (truncated means & realization) | [`Papers/arxiv_2106_00902/CanonicalTruncMean.lean`](Papers/arxiv_2106_00902/CanonicalTruncMean.lean) | `truncRV`, `upperTruncMean`, `lowerTruncMean`, `lowerTruncMean_le_upperTruncMean`, `exists_mem_canonicalIIDLawSet_integral_truncRV_eq` |
| Section 3, `Theorem 3.1` (martingale Chebyshev & layer-cake) | [`Papers/arxiv_2106_00902/CanonicalMartingaleChebyshev.lean`](Papers/arxiv_2106_00902/CanonicalMartingaleChebyshev.lean) | `truncMartingaleDiff`, `measureReal_abs_sum_truncMartingaleDiff_div_ge_le`, `measureReal_canonicalPartialSum_ne_trunc_le`, `tendsto_div_mul_upperExpectation_truncRV_sq` |
| Section 3, `Theorem 3.1` (eqs. `(3.1)` and `(3.2)`) | [`Papers/arxiv_2106_00902/CanonicalWLLN.lean`](Papers/arxiv_2106_00902/CanonicalWLLN.lean) | `tendsto_lowerProb_canonicalPartialSum_div_mem_Icc`, `tendsto_upperExpectation_canonicalPartialSum_div_sub_max` |
| Section 3, `Theorem 3.2` (eq. `(3.3)`) | [`Papers/arxiv_2106_00902/CanonicalPengLLN.lean`](Papers/arxiv_2106_00902/CanonicalPengLLN.lean) | `tendsto_upperExpectation_canonicalPartialSum_div_iff`, `tendsto_upperExpectation_canonicalPartialSum_div_iff_boundedLip` |
| Section 4, `Definitions 4.1–4.3` | [`Papers/arxiv_2106_00902/SublinearSpace.lean`](Papers/arxiv_2106_00902/SublinearSpace.lean) | `IsBoundedLip`, `SublinearExpectationSpace`, `sublinearDistSpace`, `IsIdenticallyDistributed`, `IsIndepNext`, `IsIndepSeq`, `IsIIDSeq`, `IsBoundedLip.exp_snoc` |
| Section 4, eq. `(4.1)` credal representation | [`Papers/arxiv_2106_00902/CredalRepresentation.lean`](Papers/arxiv_2106_00902/CredalRepresentation.lean) | `IsTightDist`, `IsTightDist.of_psiCutoff_tendsto`, `exists_weaklyCompact_convex_credal_rep` |
| Section 4, `Proposition 4.5` (eq. `(4.2)`) | [`Papers/arxiv_2106_00902/TruncationCutoff.lean`](Papers/arxiv_2106_00902/TruncationCutoff.lean) | `psiCutoff`, `psiCutoff_eq_sSup`, `psiCutoff_isBoundedLip`, `indicator_le_psiCutoff_le_indicator` |
| Section 4, `Proposition 4.4`, `Theorem 4.6` (eq. `(4.3)`) | [`Papers/arxiv_2106_00902/SublinearLLN.lean`](Papers/arxiv_2106_00902/SublinearLLN.lean) | `iid_sublinear_eq_canonical_upperExpectation`, `tendsto_exp_comp_sum_div_iff` |
| Section 4, `Examples 4.7` and `4.8` | [`Papers/arxiv_2106_00902/Examples.lean`](Papers/arxiv_2106_00902/Examples.lean) | `tendsto_example47_upperExpectation_psiCutoff`, `tendsto_example47_upperExpectation_tailExcess`, `example47Orig_upperExpectation_psiCutoff_sq_ge`, `not_tendsto_example47Orig_psiCutoff`, `example48_upperExpectation_testFun_partialSum`, `not_tendsto_example48_pengLLN` |
