# Instability of the Betti Sequence for Persistent Homology and a Stabilized Version of the Betti Sequence

Lean 4 formalization of the mathematical definitions, theorems, examples, and stability bounds of
Megan Johnson and Jae-Hun Jung, *Instability of the Betti Sequence for Persistent Homology and a
Stabilized Version of the Betti Sequence* (`arXiv:2109.09218v1`).

## Formalization Notes

Notes on statement boundary conventions and hypotheses in the compiled preprint
`Betti_Sequence_arXiv.tex` (`arXiv:2109.09218v1`).

### 1. Boundary Conventions in the Persistence-Diagram Region $D_i = K_i \setminus C_i$

- **Source location**: `Betti_Sequence_arXiv.tex`, Section 2.2 and Definition 2.3,
  lines 340–356 (`arXiv:2109.09218v1`).
- **Note**: Section 2.2 characterizes the set of birth-death points $(b, d)$ whose bar
  intersects $(\tau_{i-1}, \tau_i)$ as $D_i = K_i \setminus C_i$, where
  $K_i = \{(b, d) \in \mathbb{R}^2 \mid 0 < b < \tau_i,\; d > \tau_{i-1}\}$ and
  $C_i = \{(b, d) \in \mathbb{R}^2 \mid \tau_{i-1} \le b \le \tau_i,\; \tau_{i-1} < d < b\}$.
  For strictly positive off-diagonal points ($0 < b < d$), membership $(b, d) \in D_i$ is indeed
  equivalent to $(b, d) \cap (\tau_{i-1}, \tau_i) \neq \emptyset$
  (`mem_diagramRegion_iff_inter_nonempty_of_pos_of_lt` in
  `Papers/arxiv-2109.09218/BettiSequence.lean`). However, two boundary cases differ from the
  interval-intersection condition:
  1. **Zero-birth bars**: For $b = 0$ and $d > \tau_{i-1}$ (with $\tau_{\max} > 0$), the interval
     $(0, d)$ meets $(\tau_{i-1}, \tau_i)$, yet $(0, d) \notin K_i$ because $K_i$ uses the strict
     inequality $0 < b$ instead of $0 \le b$.
  2. **Diagonal points**: For $b = d = t$ with $\tau_{i-1} < t < \tau_i$, the interval $(t, t)$ is
     empty, yet $(t, t) \in K_i \setminus C_i$ because $C_i$ excludes only $d < b$ rather than
     $d \le b$ (Definition 2.3 avoids counting diagonal points by restricting $v_i = |D_i \cap B|$
     to off-diagonal points of $B$).
- **Lean witness & amended statement**:
  - Boundary witnesses: `zero_birth_notMem_diagramRegion_yet_inter_nonempty` and
    `diagonal_mem_diagramRegion_yet_inter_empty` in `Papers/arxiv-2109.09218/BettiSequence.lean`.
  - Repaired region: `diagramRegionClosedZeroOffDiag` ($0 \le b < d$, $b < \tau_{i+1}$,
    $\tau_i < d$), which satisfies
    `mem_diagramRegionClosedZeroOffDiag_iff_inter_nonempty` for all $0 \le b$ and agrees with
    $D_i$ on $\{0 < b < d\}$ (`diagramRegion_inter_offDiag_pos_eq`).

### 2. Diagonal-Matching Hypothesis in Theorem 3.3

- **Source location**: `Betti_Sequence_arXiv.tex`, Section 3,
  Definition 3.1 (lines 477–499) and Theorem 3.3 (lines 507–537)
  (`arXiv:2109.09218v1`).
- **Note**: Definition 3.1 defines the stable Betti sequence $\vec{v}^s(B)$ by summing
  the strictly positive 2D Gaussian density $p_i(x_j \mid \mu_i, \Sigma_i)$ over the off-diagonal
  points of $B$. In the proof of Theorem 3.3, an optimal $1$-Wasserstein
  partial matching $\eta : B \to B'$ is treated as a bijection between the off-diagonal points of
  $B$ and $B'$, without accounting for off-diagonal points matched to the diagonal $\Delta$
  (where $p_i(\pi_\Delta(x) \mid \mu_i, \Sigma_i) > 0$, whereas diagonal points contribute $0$ to
  $\vec{v}^s$). When $B = \emptyset$ and $B' = \{(\varepsilon, 2\varepsilon)\}$ with
  $\varepsilon > 0$, $W_1(B, B') \le \varepsilon / 2 \to 0$ as $\varepsilon \to 0^+$, while
  $\|\vec{v}^s(B) - \vec{v}^s(B')\|_\infty \to \max_i w_i p_i((0, 0) \mid \mu_i, \Sigma_i) > 0$,
  so no uniform Lipschitz constant $C \ge 0$ exists with respect to unrestricted $W_1$ across
  variable-cardinality diagrams.
- **Lean counterexample & amended statement**:
  - Counterexample: `not_stableBettiSequence_lipschitz_wasserstein` in
    `Papers/arxiv-2109.09218/StableBettiSequence.lean`.
  - Amended theorems: `stableBettiSequence_dist_le_bijectionWasserstein` and its isotropic
    specialization `isotropicStableBettiSequence_dist_le_bijectionWasserstein` in
    `Papers/arxiv-2109.09218/StableBettiSequence.lean`, establishing
    $\|\vec{v}^s(B) - \vec{v}^s(B')\|_\infty \le C \cdot W_{1,\mathrm{bij}}(B, B')$ for equal-size
    off-diagonal diagrams under the bijective $1$-Wasserstein distance $W_{1,\mathrm{bij}}$ with
    explicit non-negative constant $C = \max_i w_i L_i$.

### 3. Display Formula Clarifications in Definition 3.1 and Example 3.4

- **Source location**: `Betti_Sequence_arXiv.tex`, Section 3,
  Definition 3.1 (line 494) and Example 3.4 (lines 541–727, Figures 4–6)
  (`arXiv:2109.09218v1`).
- **Note**:
  1. **Squared Euclidean norm in Definition 3.1**: In the isotropic specialization
     ($\Sigma_i = \Delta\tau \cdot I_2$) of the 2D Gaussian density at line 494, the display
     writes $\exp(-\frac{1}{2\Delta\tau}\|x_j - \mu_i\|_2)$ omitting the square on the Euclidean
     norm, whereas the general quadratic form
     $-\frac{1}{2}(x_j - \mu_i)^T\Sigma_i^{-1}(x_j - \mu_i)$ on the preceding line and the
     explicit computations in Example 3.4 use $-\frac{1}{2\Delta\tau}\|x_j - \mu_i\|_2^2$.
  2. **Intermediate display adjustments in Example 3.4**: With $\tau_{\max} = 1$, $N = 2$,
     $\Delta\tau = 0.5$, $\mu_1 = (0, 0.5)$, and $\mu_2 = (0.5, 1)$, three typographical slips
     occur in the intermediate displayed formulas of Example 3.4:
     - *Point $x_2$ in $B$*: line 544 prints $x_2 = (0.75, 0.85)$, whereas Figure 4 (diagram and
       caption), $y_2 = (0.75, 0.8)$ in $B'$ (line 619 and Figure 5), and the common $v_2^S$
       exponent $-41/400 = -((0.75 - 0.5)^2 + (0.8 - 1)^2)$ (lines 618 and 694) all use
       $x_2 = (0.75, 0.8)$.
     - *Second exponential in $v_1^S(B)$ and $v_1^S(B')$*: evaluating
       $-\|x_2 - \mu_1\|_2^2 / (2\Delta\tau) = -((0.75 - 0)^2 + (0.8 - 0.5)^2)$ yields
       $-261/400$ rather than $-549/400$ (lines 617 and 693); this term cancels identically in
       $v_1^S(B) - v_1^S(B') = 0$.
     - *First exponential in $v_2^S(B)$ and $\vec{v}^S(B) - \vec{v}^S(B')$*: evaluating
       $-\|x_1 - \mu_2\|_2^2 / (2\Delta\tau)$ at $x_1 = (0.25, 0.5 - \varepsilon/2)$ yields
       $-\frac{5}{16} - \frac{\varepsilon}{2} - \frac{\varepsilon^2}{4}$ rather than
       $-\frac{1}{16} - \frac{\varepsilon^2}{4}$ carried over from $v_1^S(B)$ (lines 618, 699,
       and 705; compare the matching term $-\frac{5}{16} + \frac{\varepsilon}{2} -
       \frac{\varepsilon^2}{4}$ for $y_1$ at line 694). Using this corrected exponent yields
       $\lim_{\varepsilon \to 0^+} \varepsilon^{-1}\|\vec{v}^S(B) - \vec{v}^S(B')\|_\infty =
       (2\pi)^{-1}e^{-5/16} \approx 0.116440243790144$, matching the paper's stated value
       (line 721) and its stability bound $\|\vec{v}^S(B) - \vec{v}^S(B')\|_\infty \le 0.2\,\varepsilon$
       (line 723; proved in Lean for $0 < \varepsilon < 0.5$, where $x_1$ stays strictly above the
       diagonal).
- **Lean declarations**:
  - `gaussianKernel2D_isotropicCovariance2D` and `isotropicStableBettiSequence_apply` in
    `Papers/arxiv-2109.09218/StableBettiSequence.lean`.
  - `example34BaseDiagram`, `example34PerturbedDiagram`,
    `isotropicStableBettiSequence_example34Base`,
    `isotropicStableBettiSequence_example34Perturbed`,
    `isotropicStableBettiSequence_example34_sub`, and `seqLInfDist_example34_le` in
    `Papers/arxiv-2109.09218/StableBettiSequence.lean`.

## Source & Attribution

- **Title**: Instability of the Betti Sequence for Persistent Homology and a Stabilized Version of the Betti Sequence
- **Authors**: Megan Johnson, Jae-Hun Jung
- **Copyright**: Copyright © 2021 Megan Johnson and Jae-Hun Jung (retained under the source license)
- **Source**: <https://arxiv.org/abs/2109.09218> (`arXiv:2109.09218v1`, `math.AT`, 2021-09-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the
  CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2109.09218.lean` and
  `Papers/arxiv-2109.09218/*.lean`) and documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint. Mathematical statements and proofs
  were translated and formalized in Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, theorems, counterexamples, and repaired stability bounds
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4
point-cloud simulation plots (Figures 7–10) are empirical numerical illustrations, while the
analytical formulas in Section 4—the boundary-extended region $\tilde{D}_i = D_i \cup X_i$, the
truncated-Gaussian Betti sequence $\vec{v}^{\mathrm{new}}(B)$, the recursive cumulative Betti
sequence $\vec{v}^{\mathrm{cum}}(B)$, the normalized cumulative Betti sequence
$\hat{v}^{\mathrm{cum}}(B)$, and its $0 \leftrightarrow 0.5$ boundary-shift jump—are formalized
in full.

## Section-to-Module Mapping

| Paper Section (`arXiv:2109.09218v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Definitions 2.1–2.2: pointwise & subinterval barcode Betti sequences) | `Papers/arxiv-2109.09218/BettiSequence.lean` | `filtrationStep`, `filtrationNode`, `pointwiseBettiSequence`, `barcodeBettiSequence`, `pointwiseBettiSequence_le_barcodeBettiSequence`, `exists_bar_missed_by_pointwiseBettiSequence`, `tendsto_mean_barcodeBettiSequence_sub_pointwiseBettiSequence` |
| Section 2.2 (Definition 2.3: diagram regions $K_i, C_i, D_i$, four subregions, $\vec{v}(B)$) | `Papers/arxiv-2109.09218/BettiSequence.lean` | `diagramBoxRegion`, `diagramCornerCutout`, `diagramRegion`, `diagramRedSubregion`, `diagramOrangeSubregion`, `diagramGreenSubregion`, `diagramBlueSubregion`, `diagramRegionClosedZeroOffDiag`, `diagramBettiSequence`, `planarDiagramBettiSequence`, `diagramBettiSequence_eq_barcodeBettiSequence` |
| Section 2.3 (Definition 2.4, Theorem 2.5, Remark 2.6: $W_p$ / bottleneck instability of $\vec{v}(B)$) | `Papers/arxiv-2109.09218/Instability.lean` | `instabilityDiagramBase`, `instabilityDiagramPerturbed`, `seqLInfDist_instabilityDiagrams`, `diagramWassersteinDist_one_instabilityDiagrams`, `not_diagramBettiSequence_lipschitz_wasserstein`, `not_planarDiagramBettiSequence_lipschitz_wasserstein`, `not_diagramBettiSequence_lipschitz_wasserstein_rpow`, `not_diagramBettiSequence_lipschitz_bottleneck` |
| Section 3 (Definition 3.1, Theorem 3.3, Example 3.4: Gaussian-smoothed stable Betti sequence) | `Papers/arxiv-2109.09218/StableBettiSequence.lean` | `stableBettiSequence`, `isotropicStableBettiSequence`, `not_stableBettiSequence_lipschitz_wasserstein`, `stableBettiSequence_dist_le_bijectionWasserstein`, `isotropicStableBettiSequence_dist_le_bijectionWasserstein`, `isotropicStableBettiSequence_example34_sub`, `seqLInfDist_example34_le` |
| Section 4 (Truncated boundary extension & normalized cumulative Betti sequence) | `Papers/arxiv-2109.09218/StableBettiSequence.lean` | `boundaryExtensionSet`, `extendedDiagramRegion`, `defaultBoundaryGamma`, `extendedBettiSequence`, `cumulativeBettiSequence`, `normalizedCumulativeBettiSequence`, `normalizedCumulativeBettiSequence_boundary_jump` |
