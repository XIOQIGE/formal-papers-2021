# Scalar Gaussian Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving Distribution

Formalization in Lean 4 of **`arXiv:2109.01566v1`** by **Luca Barletta** and **Alex Dytso** (2021).

## Source & Attribution

- **Title**: *Scalar Gaussian Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving Distribution*
- **Author(s)**: Luca Barletta, Alex Dytso
- **Copyright**: Copyright © 2021 Luca Barletta, Alex Dytso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.01566 (`arXiv:2109.01566v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical results of `arXiv:2109.01566v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), establishing finiteness and explicit
$O(\mathsf{A}^2 / \sigma_1^2)$ upper bounds — together with the Section IV discrete-entropy and
entropy-power lower bounds — on the support cardinality $|\mathsf{supp}(P_{X^\star})|$ of a
secrecy-capacity-achieving input distribution $P_{X^\star}$ for the degraded amplitude-constrained
scalar Gaussian wiretap channel ($Y_1 = X + N_1$, $Y_2 = X + N_2$ with
$N_i \sim \mathcal{N}(0, \sigma_i^2)$, $0 < \sigma_1 < \sigma_2$, and $|X| \le \mathsf{A}$), as well
as $C_s(\sigma_1, \sigma_2, \mathsf{A}) = 0$ in the non-degraded regime $0 < \sigma_2 \le \sigma_1$.

## Formalization Notes

Four statement adjustments and typographical discrepancies between the compiled source
`arxiv.tex` (`arXiv:2109.01566v1`) and the verified mathematical
statements are recorded and formalized below (with explicit counterexamples and repaired bounds
proved under standard Lean axioms):

1. **Lemma 5 (eqs. (63)–(66), `arxiv.tex:496-507`) and Theorem 1, Part 2
   (eq. (19), `arxiv.tex:315-320`, and Section III-B, eqs. (80)–(84), `arxiv.tex:630-648`)
   — Complex Smoothing Exponential Growth Factor**:
   - *Source discrepancy*: By eq. (50) (`arxiv.tex:458-459`),
     $$h(y) = \frac{\sigma_1^2}{\sigma_2^2} f_{Y_1}(y) \int_{-\infty}^{\infty} \phi_{\sqrt{\sigma_2^2 - \sigma_1^2}}(u - y) \mathbb{E}[X^\star \mid Y_2 = u]\,\mathrm{d}u + \left(1 - \frac{\sigma_1^2}{\sigma_2^2}\right) y f_{Y_1}(y) - \int_{[-\mathsf{A}, \mathsf{A}]} x \phi_{\sigma_1}(y - x)\,\mathrm{d}P_{X^\star}(x).$$
     For the unique entire complex analytic extension $\breve{h} : \mathbb{C} \to \mathbb{C}$, the
     complex Gaussian smoothing kernel satisfies
     $$\left|\phi_{\sqrt{\sigma_2^2 - \sigma_1^2}}(u - z)\right| = \exp\left(\frac{z_I^2}{2(\sigma_2^2 - \sigma_1^2)}\right) \phi_{\sqrt{\sigma_2^2 - \sigma_1^2}}(u - z_R) \le \exp\left(\frac{\mathsf{B}^2}{2(\sigma_2^2 - \sigma_1^2)}\right) \phi_{\sqrt{\sigma_2^2 - \sigma_1^2}}(u - z_R),$$
     and because $\mathbb{E}[X^\star \mid Y_2 = u] = u + \sigma_2^2 \frac{f'_{Y_2}(u)}{f_{Y_2}(u)}$ has poles in $\mathbb{C}$ at the complex zeros of $f_{Y_2}(u)$, the product with $f_{Y_1}(z)$ grows with combined exponential factor
     $$\exp\left(\frac{\mathsf{B}^2}{2\sigma_1^2} + \frac{\mathsf{B}^2}{2(\sigma_2^2 - \sigma_1^2)}\right) = \exp\left(\frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} \frac{\mathsf{B}^2}{2\sigma_1^2}\right)$$
     rather than $\exp(\mathsf{B}^2 / (2\sigma_1^2))$.
   - *Counterexample*: `Papers.arxiv_2109_01566.not_lemma4_unrepaired_on_binaryAntipodalMeasure`
     and `Papers.arxiv_2109_01566.not_lemma4_unrepaired_for_any_entire_extension` prove that for
     every $0 < \sigma_1 < \sigma_2$ and $0 < \mathsf{A} \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$,
     the secrecy-capacity-achieving binary antipodal distribution
     $P_{\mathsf{A}} = \frac{1}{2}\delta_{-\mathsf{A}} + \frac{1}{2}\delta_{\mathsf{A}}$
     (`Papers.arxiv_2109_01566.isSecrecyCapacityAchieving_binaryAntipodalMeasure`) satisfies all
     standing assumptions of the paper while admitting $\mathsf{B} \ge \mathsf{A}$ and
     $|z| \le \mathsf{B}$ exceeding the un-repaired Lemma 5 bound for every entire analytic
     extension of $h$.
   - *Repaired formalization*: `Papers.arxiv_2109_01566.lemma4_modulus_upper_bound_repaired` and
     `Papers.arxiv_2109_01566.lemma4_sSup_modulus_upper_bound_repaired` establish the bound with
     exponential factor $\exp(\mathsf{B}^2 / (2\sigma_1^2) + \mathsf{B}^2 / (2(\sigma_2^2 - \sigma_1^2)))$,
     and `Papers.arxiv_2109_01566.theorem1_part2_explicit_nonasymptotic_bound`,
     `Papers.arxiv_2109_01566.theorem1_part2_support_explicit_bound`,
     `Papers.arxiv_2109_01566.theorem1_part2_uniform_log_bound`,
     `Papers.arxiv_2109_01566.theorem1_part2_isBigO_bound`, and
     `Papers.arxiv_2109_01566.theorem1_part2_support_isBigO_bound` propagate it into Theorem 1
     with leading quadratic coefficient
     $$\tilde{\rho} = (2\mathrm{e} + 1)^2 \frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} \left(\frac{\sigma_2 + \sigma_1}{\sigma_2 - \sigma_1}\right)^2 + \left(\frac{\sigma_2 + \sigma_1}{\sigma_2 - \sigma_1} + 1\right)^2$$
     (`Papers.arxiv_2109_01566.repairedExplicitRho`).

2. **Lemma 6 (eqs. (67)–(68), `arxiv.tex:575-587`) — Boundary Equality Positivity**:
   - *Source discrepancy*: Under non-strict $\mathsf{B} \ge \mathsf{A} \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$ (eq. (67)), eq. (68) writes strict positivity `> 0` for
     $(c_1 \mathsf{B} - c_2 \mathsf{A}) \frac{\exp(-(\mathsf{B} + \mathsf{A})^2 / (2\sigma_1^2))}{\sqrt{2\pi\sigma_1^2}}$
     where $c_1 = 1 - \sigma_1^2 / \sigma_2^2$ and $c_2 = 1 + \sigma_1^2 / \sigma_2^2$. At exact
     boundary equality $\mathsf{B} = \mathsf{A} \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$,
     $c_1 \mathsf{B} - c_2 \mathsf{A} = 0$.
   - *Formalized resolution*: `Papers.arxiv_2109_01566.lemma5_lower_bound_eq_zero_at_threshold`
     verifies exact vanishing at equality; `Papers.arxiv_2109_01566.lemma5_modulus_lower_bound`
     proves the non-strict bound under $\mathsf{B} \ge \mathsf{A} \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$;
     and `Papers.arxiv_2109_01566.lemma5_modulus_lower_bound_pos` plus
     `Papers.arxiv_2109_01566.exists_complexAuxFunctionH_ne_zero_on_closedBall` prove strict
     positivity `> 0` under strict inequality $\mathsf{B} > \mathsf{A} \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$
     (which holds at $\mathsf{B} = R$ in Theorem 1 via `Papers.arxiv_2109_01566.threshold_lt_zeroConcentrationRadius`).

3. **Section IV, Eqs. (103)–(104) (`arxiv.tex:682-691`) — Logarithm Quotient Term**:
   - *Source discrepancy*: Subtracting $I(U; Y_2) \le \frac{1}{2}\log(1 + \mathsf{A}^2 / (3\sigma_2^2)) \le \frac{1}{2}\log(1 + \mathsf{A}^2 / \sigma_2^2)$ from $I(U; Y_1) \ge \frac{1}{2}\log(1 + \frac{2\mathsf{A}^2}{\pi \mathrm{e} \sigma_1^2})$ for $U \sim \mathrm{Unif}([-\mathsf{A}, \mathsf{A}])$ yields
     $$\frac{1}{2}\log\left(\frac{1 + \frac{2\mathsf{A}^2}{\pi \mathrm{e} \sigma_1^2}}{1 + \frac{\mathsf{A}^2}{\sigma_2^2}}\right) = \frac{1}{2}\log\left(1 + \frac{\frac{2\mathsf{A}^2}{\pi \mathrm{e} \sigma_1^2} - \frac{\mathsf{A}^2}{\sigma_2^2}}{1 + \frac{\mathsf{A}^2}{\sigma_2^2}}\right)$$
     rather than $\frac{1}{2}\log\left(1 + \frac{2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 / \sigma_2^2}\right)$, which exceeds the average-power capacity upper bound $\bar{C}_s$ whenever $\mathsf{A} > 0$ and $(\pi \mathrm{e} - 2)\sigma_2^2 < \pi \mathrm{e}\sigma_1^2$.
   - *Counterexample*: `Papers.arxiv_2109_01566.secrecyCapacity_lt_epiSecrecyCapacityLowerBound`,
     `Papers.arxiv_2109_01566.not_epiSecrecyCapacityLowerBound_le_secrecyCapacity_on_binaryAntipodalMeasure`,
     and `Papers.arxiv_2109_01566.exists_counterexample_epiSecrecyCapacityLowerBound` prove that at
     $\sigma_1 = 1$, $\sigma_2 = 11 / 10$, $\mathsf{A} = 1 / 4$, `binaryAntipodalMeasure (1 / 4)`
     achieves secrecy capacity while $C_s(\sigma_1, \sigma_2, \mathsf{A})$ is strictly smaller than
     the printed eq. (103) expression.
   - *Repaired formalization*: `Papers.arxiv_2109_01566.repairedEpiSecrecyCapacityLowerBound_le_secrecyCapacity`,
     `Papers.arxiv_2109_01566.sharpUniformSecrecyCapacityLowerBound_le_secrecyCapacity`,
     `Papers.arxiv_2109_01566.support_ncard_ge_repaired`,
     `Papers.arxiv_2109_01566.support_ncard_ge_sharp_uniform`,
     `Papers.arxiv_2109_01566.support_ncard_ge_repaired_unconditional`, and
     `Papers.arxiv_2109_01566.support_ncard_ge_repaired_unconditional_epi` prove the repaired
     secrecy-capacity and support-size lower bounds via `uniformIntervalMeasure A` and the 1D Stam
     isoperimetric inequality.

4. **Abstract Scaling Typo (`arxiv.tex:218`)**:
   - The abstract prose states an upper bound of order $\mathsf{A} / \sigma_1^2$, whereas Theorem 1
     (eq. (19), `arxiv.tex:317`) and Section III-B (eq. (84), `arxiv.tex:640`) state and prove
     quadratic scaling $\rho\,\mathsf{A}^2 / \sigma_1^2 + O(\log(\mathsf{A}))$, matching
     `Papers.arxiv_2109_01566.theorem1_part2_explicit_nonasymptotic_bound` and
     `Papers.arxiv_2109_01566.theorem1_part2_support_isBigO_bound` with leading coefficient
     `repairedExplicitRho`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| **Section I**: Channel model, amplitude constraint, topological support (eq. (5)), Markov-kernel equivalence (eqs. (1)–(4)), secrecy capacity (eqs. (3)–(4)), degenerate regime $\sigma_1^2 \ge \sigma_2^2$ | `ChannelModel.lean`, `SupportLowerBounds.lean` | `support_eq_setOf_forall_isOpen`, `IsAmplitudeConstrained`, `gaussianPDF`, `wiretapOutputPDF`, `condOutputKL`, `channelMutualInfoGaussian`, `secrecyRate`, `secrecyCapacity`, `IsSecrecyCapacityAchieving`, `wiretap_degraded_secrecyRate_eq_toReal_condMutualInfoRV`, `secrecyCapacity_eq_zero_of_ge` |
| **Section II, Lemma 1**: Auxiliary function $g$, Gaussian degradation DPI, KKT optimality conditions, conditional expectation representation (eqs. (6)–(15), (47)) | `KKTConditions.lean` | `auxFunctionG`, `kktFunctionXi`, `wiretapOutputKL`, `wiretapOutputKL_le_of_lt`, `kktFunctionXi_eq_expectation_auxFunctionG`, `support_subset_kkt_zero_set`, `isSecrecyCapacityAchieving_iff_kkt` |
| **Small-Amplitude Witness**: Capacity-achieving binary antipodal input $P_A = \frac{1}{2}\delta_{-A} + \frac{1}{2}\delta_A$ for non-vacuity and counterexamples | `BinaryAntipodalWitness.lean` | `binaryAntipodalMeasure`, `support_ncard_binaryAntipodalMeasure`, `isAmplitudeConstrained_binaryAntipodalMeasure`, `wiretapOutputPDF_binaryAntipodalMeasure_of_pos`, `condOutputKL_binaryAntipodalMeasure_of_pos`, `isSecrecyCapacityAchieving_binaryAntipodalMeasure` |
| **Section II, Theorem 1**: Implicit and explicit support-size upper bounds (eqs. (16)–(19)) and joint non-vacuity | `MainTheorem.lean` | `theorem1_part1_implicit_support_upper_bound`, `paperExplicitRho`, `repairedExplicitRho`, `theorem1_part2_explicit_nonasymptotic_bound`, `theorem1_part2_support_explicit_bound`, `theorem1_part2_uniform_log_bound`, `theorem1_part2_isBigO_bound`, `theorem1_part2_support_isBigO_bound`, `theorem1_nonvacuity_binaryAntipodalMeasure` |
| **Section III-A, Lemma 2**: Average-power secrecy-capacity bound $C_s \le \bar{C}_s$ and zero concentration on $[-R, R]$ (eqs. (20)–(38)) | `ZeroConcentration.lean`, `MainTheorem.lean` | `avgPowerSecrecyCapacityBound`, `secrecyCapacity_le_avgPowerSecrecyCapacityBound`, `kktThresholdKappa1`, `radiusCoeffD1`, `radiusConstD2`, `radiusConstD2Bar`, `zeroConcentrationRadius`, `auxFunctionG_ge_quadratic`, `zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_eq_Icc`, `lemma2_zero_concentration_unconditional` |
| **Section III-A, Definition 1 & Theorem 2**: Sign changes, strictly totally positive Gaussian kernel, and Karlin's Oscillation Theorem (eqs. (39)–(47)) | `OscillationAndTijdeman.lean`, `PaperLib.Analysis.TotalPositivity.{Basic,Oscillation}` | `zeroCountOn_add_const_Icc_le_deriv_add_one`, `signChangesOn_le_zeroCountOn_of_continuousOn`, `signChanges_le_zeroCountOn_univ`, `isTotallyPositive_gaussianPDFReal`, `isTotallyPositive_gaussianExp`, `zeroCountOn_integral_gaussianPDFReal_le_signChanges` (on `Real.zeroCountOn`, `Function.signChanges`, `Matrix.IsTotallyPositive`) |
| **Section III-B, Lemma 3**: Tijdeman's Number of Zeros Lemma (eq. (48)) | `PaperLib.Analysis.Complex.EntireFunction.TijdemanZeroBound`, `OscillationAndTijdeman.lean`, `MainTheorem.lean` | `Complex.finite_zeroSet_closedBall`, `Complex.tijdeman_zeroSet_ncard_le`, `Complex.tijdeman_zeroSet_ncard_le_ball`, `finite_zeroSet_complexAuxFunctionH`, `zeroCountOn_auxFunctionH_Icc_le_encard_complex_closedBall`, `complex_closedBall_ncard_complexAuxFunctionH_le_inserting_R` |
| **Section III-B, Lemma 4** (lines 451–492): Tweedie and Stein representations of $h(y) = \sigma_1^2 f_{Y_1}(y) g'(y)$ and Rolle reduction (eqs. (49)–(62)) | `TweedieAndStein.lean`, `MainTheorem.lean` | `posteriorMeanX`, `posteriorMeanX_eq_tiltedPosteriorMean`, `posteriorMeanX_eq_add_sq_mul_deriv_log`, `integral_deriv_log_wiretapOutputPDF_eq_stein`, `auxFunctionH`, `auxFunctionH_div_eq_tweedie`, `auxFunctionH_div_eq_stein`, `zeroCountOn_auxFunctionH_eq`, `support_encard_le_zeroCountOn_auxFunctionH_add_one`, `lemma_support_encard_le_zeroCountOn_auxFunctionH_add_one` |
| **Section III-B, Lemma 5**: Complex extension $\breve{h}$ and disk modulus upper bound (eqs. (63)–(66)) | `ComplexExtension.lean`, `ComplexModulusBounds.lean` | `complexAuxFunctionH`, `complexAuxFunctionH_ofReal`, `differentiable_complexAuxFunctionH`, `analyticOnNhd_complexAuxFunctionH`, `modulusUpperCoeffA1`, `modulusUpperCoeffA2`, `modulusUpperCoeffA3`, `lemma4_modulus_upper_bound_repaired`, `lemma4_sSup_modulus_upper_bound_repaired`, `not_lemma4_unrepaired_on_binaryAntipodalMeasure`, `not_lemma4_unrepaired_for_any_entire_extension` |
| **Section III-B, Lemma 6**: Disk modulus lower bound (eqs. (67)–(76)) | `ComplexModulusBounds.lean` | `modulusLowerCoeffC1`, `modulusLowerCoeffC2`, `wiretapOutputPDF_ge_of_nonneg`, `norm_complexAuxFunctionH_ofReal_ge`, `lemma5_modulus_lower_bound`, `lemma5_modulus_lower_bound_pos`, `lemma5_lower_bound_eq_zero_at_threshold`, `exists_complexAuxFunctionH_ne_zero_on_closedBall` |
| **Section IV**: Discrete-entropy and entropy-power support-size lower bounds (eqs. (100)–(104)) | `SupportLowerBounds.lean` | `secrecyCapacity_le_shannonEntropy_sub_mutualInfo`, `secrecyCapacity_le_log_support_ncard_sub_mutualInfo`, `epiSecrecyCapacityLowerBound`, `not_epiSecrecyCapacityLowerBound_le_secrecyCapacity_on_binaryAntipodalMeasure`, `uniformIntervalMeasure`, `repairedEpiSecrecyCapacityLowerBound_le_secrecyCapacity`, `sharpUniformSecrecyCapacityLowerBound_le_secrecyCapacity`, `support_ncard_ge_repaired`, `support_ncard_ge_sharp_uniform`, `support_ncard_ge_repaired_unconditional`, `support_ncard_ge_repaired_unconditional_epi` |
