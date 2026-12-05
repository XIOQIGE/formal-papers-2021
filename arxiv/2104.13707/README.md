# Optimal Transport between Gaussian Random Fields (`arXiv:2104.13707`)

Lean 4 formalization of **Mattia Zorzi**, *"Optimal Transport between Gaussian random fields"*, `arXiv:2104.13707` (https://arxiv.org/abs/2104.13707).

## Formalization Notes

- **Paper**: Mattia Zorzi, *"Optimal Transport between Gaussian random fields"*, `arXiv:2104.13707` (`optMEDF.tex`).

### 1. Filter weight matrix order in Sections I and II (`optMEDF.tex:226, 286`)

- **Compiled statement (`optMEDF.tex:221-226`, `optMEDF.tex:281-286`)**: For a left-acting filter
  $(h \star (x - y))_t = \sum_s H_s (x - y)_{t-s}$ (and circular convolution
  $(h \ast (x - y))_t = \sum_s H_{t-s} (x - y)_s$) with multidimensional Fourier transform $H$,
  the paper rewrites the filtered discrepancy variance
  $\mathbb{E}[\|h \star (x - y)_t\|^2]$ (respectively $\mathbb{E}[\|h \ast (x - y)_t\|^2]$) as
  the weighted spectral trace with weight $\Omega = H H^*$.
- **Mathematical discrepancy (Case 1 — repairable)**: Left filtering a discrepancy random field
  with power spectral density $\Phi_e = \Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*$ produces
  filtered power spectral density $H \Phi_e H^*$ (proved for periodic circular convolution in
  `Papers.arxiv_2104_13707.periodicPSD_circularFilteredCov`), whose trace is
  $\mathrm{tr}(H \Phi_e H^*) = \mathrm{tr}((H^* H)\Phi_e)$ by trace cyclicity. For $m \ge 2$,
  $H H^*$ and $H^* H$ do not coincide in general, so $\mathrm{tr}((H H^*)\Phi_e)$ need not equal
  $\mathrm{tr}(H \Phi_e H^*)$.
- **Formal counterexample (standard Lean axioms)**:
  `Papers.arxiv_2104_13707.paper_literal_filter_weight_counterexample` constructs an invertible
  real matrix $H = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ and positive-definite spectral
  densities $\Phi_x = \mathrm{diag}(2, 1)$, $\Phi_y = I_2$ (with admissible $\Phi_{xy} = 0$) for
  which $\mathrm{Re}\,\mathrm{tr}(H(\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*)H^*) = 7$ whereas
  $\mathrm{Re}\,\mathrm{tr}((H H^*)(\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*)) = 8$.
- **Adjusted formulation and downstream preservation**: Setting $\Omega = H^* H$
  (`Papers.arxiv_2104_13707.filterWeightMatrix`) restores exact equality in both the aperiodic
  and periodic settings (`Papers.arxiv_2104_13707.filtered_discrepancy_trace_eq_matrixWeightedOtpCost`,
  `Papers.arxiv_2104_13707.periodic_circularFilteredCov_zero_trace_eq`, and
  `Papers.arxiv_2104_13707.periodic_filtered_variance_eq_periodicWeightedOtpCost`). All
  downstream results — Propositions 2 and 4 (``, ``), the
  Section III spectral morphing geodesic (``, ``), Section IV example,
  and Section V elliptical extension — hold verbatim for any positive-definite weight $\Omega$.

### Minor typographical slips noted in `optMEDF.tex`

Several non-substantive LaTeX typographical slips in intermediate displays were normalized to the
intended expressions used in the paper's numbered propositions:
- `optMEDF.tex:210, 225, 265, 267, 285`: $\Phi_x + \Phi_x$ printed for $\Phi_x + \Phi_y$
  (compare `optMEDF.tex:212, 215, 230, 270, 288`).
- `optMEDF.tex:262`: $\xi_{\ell_i} = e^{\frac{2\pi}{N_i}\ell_i}$ missing the imaginary unit $j$
  in the DFT root of unity.
- `optMEDF.tex:296`: $\Omega\Phi_0 + \Phi_1$ missing $\Omega$ before $\Phi_1$ (compare
  `optMEDF.tex:230, 297`).
- `optMEDF.tex:312`: $\Omega(e^{j\vartheta})$ printed inside the periodic $U_\Omega(\zeta_\ell)$
  display for $\Omega(\zeta_\ell)$.
- `optMEDF.tex:314, 317, 318`: $W_1, W_2$ for $W_0, W_1$; `jpi/2` for `j\pi/2`; and
  $\bar\alpha_1 z_1^{-1} + \bar\alpha_1 z_2^{-1}$ for
  $\bar\alpha_1 z_1^{-1} + \bar\alpha_2 z_2^{-1}$.

## Source & Attribution

- **Title**: *Optimal Transport between Gaussian random fields*
- **Author(s)**: Mattia Zorzi
- **Copyright**: Copyright © 2021 Mattia Zorzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13707 (`arXiv:2104.13707`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2104_13707` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization operates at the covariance-sequence and power-spectral-density level (Sections I–V of `optMEDF.tex`) rather than constructing Kolmogorov probability measures for Gaussian or elliptical random fields on $(\mathbb{R}^m)^{\mathbb{Z}^d}$, with one minor Case-1 matrix-order repair $\Omega = H^* H$ for the filter weight in `optMEDF.tex:226, 286`, witnessed by a formal counterexample and documented in `## Formalization Notes`:

1. **Section I (`` — Optimal transport between aperiodic random fields)**:
   - Matrix norms $\|A\| = \sqrt{\mathrm{tr}(A^* A)}$ and $\|A\|_W = \sqrt{\mathrm{tr}(A^* W A)}$ (`matrixNorm`, `matrixWeightedNorm`), continuous frequency torus $\mathbb{T}^d = [0, 2\pi]^d$ with normalized Haar integral $\mathrm{d}\mu(\vartheta) = (2\pi)^{-d}\prod_{k=1}^d \mathrm{d}\vartheta_k$ (`TorusBox`, `torusIntegral`), and bounded coercive power spectral densities $\mathcal{S}_m^+(\mathbb{T}^d)$ (`IsBoundedCoercivePSD`).
   - Multidimensional Fourier character orthogonality, lag-zero inversion, and Parseval discrepancy variance identity on $\mathbb{T}^d$ (`integral_torusBox_fourierChar`, `torusIntegral_fourierSeriesZd_trace_re`, `aperiodic_discrepancy_variance_eq_aperiodicOtpCost`).
   - Schur-complement characterization and reformulation of block positive-semidefiniteness (`isAdmissibleCrossPSD_iff_schur`, `isAdmissibleAperiodicCrossPSD_iff_schur`, `aperiodicOtpCost_sInf_eq_schur_sInf`, `aperiodicWeightedOtpCost_sInf_eq_schur_sInf`).
   - Internal proof of Hellinger integrand integrability from $\mathcal{S}_m^+(\mathbb{T}^d)$ (`integrableOn_matrixWeightedHellingerDistSq_of_isBoundedCoercivePSD`, `integrableOn_matrixHellingerDistSq_of_isBoundedCoercivePSD`).
   - **Proposition 1 (``, ``)**: exact Hellinger distance formula and variational `IsLeast` attainment for bounded coercive densities $\Phi_x, \Phi_y \in \mathcal{S}_m^+(\mathbb{T}^d)$ (`prop_1_hellinger_classical`, `isLeast_aperiodicOtpCost`).
   - Repaired filtered discrepancy trace identity with $\Omega = H^* H$ (`filtered_discrepancy_trace_eq_matrixWeightedOtpCost`) together with the counterexample to literal $\Omega = H H^*$ (`paper_literal_filter_weight_counterexample`).
   - **Proposition 2 (``)**: exact weighted Hellinger distance formula and variational `IsLeast` attainment for bounded coercive densities $\Omega, \Phi_x, \Phi_y \in \mathcal{S}_m^+(\mathbb{T}^d)$ (`prop_2_hellinger_weighted`, `isLeast_aperiodicWeightedOtpCost`).
2. **Section II (`` — Optimal transport between periodic random fields)**:
   - Periodic index grid $\mathbb{Z}_{\mathbf{N}}^d$ (`PeriodicGrid`), cardinality $|\mathbf{N}| = \prod_{l=1}^d N_l$ (`gridVolume`, `card_periodicGrid`), multidimensional discrete Fourier characters and power spectral densities (`dftChar`, `periodicPSD`), and circular discrete convolution (`circularConv`, `circularFilteredCov`).
   - Orthogonality and multiplicativity of multidimensional DFT characters (`sum_dftChar_eq`, `dftChar_add`, `dftChar_neg`), lag-zero Fourier inversion (`sum_periodicPSD_eq_gridVolume_smul_zero`, `periodicAverage_trace_periodicPSD_eq`), Parseval discrepancy variance identity (`periodic_discrepancy_variance_eq_periodicOtpCost`), and circular convolution spectral theorem (`periodicPSD_circularFilteredCov`, `periodic_circularFilteredCov_zero_trace_eq`, `periodic_filtered_variance_eq_periodicWeightedOtpCost`).
   - **Proposition 3 (``)**: Hellinger distance solution for periodic Gaussian random fields on $\mathbb{Z}_{\mathbf{N}}^d$ (`prop_3_periodic_hellinger`, `isLeast_periodicOtpCost`, `periodicOtpCost_sInf_eq_schur_sInf`).
   - **Proposition 4 (``)**: weighted Hellinger distance solution for filtered periodic Gaussian random fields on $\mathbb{Z}_{\mathbf{N}}^d$ (`prop_4_periodic_hellinger_weighted`, `isLeast_periodicWeightedOtpCost`).
3. **Section III (`` — Spectral morphing)**:
   - All-pass unitary factor $U_\Omega$ (`allPassFactor`) and unweighted factor $U_I$ (`unweightedAllPassFactor`), unitarity $U_\Omega U_\Omega^* = I$ and $U_\Omega^* U_\Omega = I$ (`allPassFactor_mul_conjTranspose`, `conjTranspose_mul_allPassFactor`, `allPassFactor_mem_unitaryGroup`), and weighted Euclidean representation (``: `matrixWeightedNormSq_sub_mul_allPassFactor`, `aperiodicWeightedHellingerDistSq_eq_torusIntegral_normSq`, `periodicWeightedHellingerDistSq_eq_periodicAverage_normSq`).
   - Spectral morphing geodesic $\Phi_\tau$ (``: `spectralGeodesicFactor`, `spectralGeodesic`, `spectralGeodesic_zero`, `spectralGeodesic_one`, `posSemidef_spectralGeodesic`, `posDef_spectralGeodesic`, `matrixWeightedNorm_spectralGeodesicFactor_sub`).
   - Univariate ($m = 1$) invariance $U_\Omega = U_I = I$ and coincidence of weighted and unweighted geodesics (`allPassFactor_fin_one_eq_one`, `allPassFactor_fin_one_eq_unweightedAllPassFactor`, `spectralGeodesic_fin_one_eq_unweighted`).
4. **Section IV (`` — Two-dimensional bivariate example)**:
   - Rational spectral factors $W_0(e^{j\vartheta}), W_1(e^{j\vartheta})$ (`exampleW0`, `exampleW1`), spectral densities $\Phi_0 = W_0 W_0^*, \Phi_1 = W_1 W_1^*$ (`examplePhi0`, `examplePhi1`), weight matrix $\Omega = \begin{bmatrix} 1 & -0.99 \\ -0.99 & 1 \end{bmatrix}$ (`exampleOmega`), proofs of positive definiteness, membership of $\Omega, \Phi_0, \Phi_1$ in $\mathcal{S}_2^+(\mathbb{T}^2)$, and integrability (`posDef_exampleOmega`, `isBoundedCoercivePSD_exampleOmega`, `posDef_examplePhi0`, `posDef_examplePhi1`, `isBoundedCoercivePSD_examplePhi0`, `isBoundedCoercivePSD_examplePhi1`, `integrableOn_example_weightedHellinger`, `section_4_example_geodesic_properties`, `section_4_example_aperiodic_nonvacuity`). Numerical plots in Figure 1 are descriptive illustrations only.
5. **Section V (`` — The general elliptical case)**:
   - Extension of the optimal transport characterization to zero-mean elliptical stationary random fields with bounded and coercive joint power spectral densities $\Phi \in \mathcal{S}_{2m}^+(\mathbb{T}^d)$ (aperiodic) and strictly positive-definite joint PSDs (periodic), proved via interior convex-combination approximations $(1 - \varepsilon)\Phi_{xy}^\star$ as $\varepsilon \to 0^+$ (`IsEllipticalAperiodicJointPSD`, `IsEllipticalPeriodicJointPSD`, `elliptical_aperiodic_weighted_otp_eq_hellinger`, `elliptical_aperiodic_otp_eq_hellinger`, `elliptical_periodic_weighted_otp_eq_hellinger`, `elliptical_periodic_otp_eq_hellinger`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2104_13707/Defs.lean` | Matrix square-root API, Frobenius & weighted norms, pointwise OTP cost & Hellinger integrands, filter weight $\Omega = H^* H$, spectral factor density $W W^*$, continuous torus $\mathbb{T}^d$, periodic grid $\mathbb{Z}_{\mathbf{N}}^d$, DFT & circular convolution |
| `Papers/arxiv_2104_13707/AperiodicOTP.lean` | Matrix variational Hellinger theorem, aperiodic Fourier inversion & Parseval identity, filter-weight counterexample, Section I aperiodic OTP, Proposition 1 (``), and Proposition 2 (``) |
| `Papers/arxiv_2104_13707/PeriodicOTP.lean` | Multidimensional DFT character orthogonality & multiplicativity, lag-zero inversion, circular convolution spectral theorem, Section II periodic OTP, Proposition 3 (``), and Proposition 4 (``) |
| `Papers/arxiv_2104_13707/SpectralMorphing.lean` | Section III all-pass factor $U_\Omega$, weighted Euclidean representation (``), geodesic $\Phi_\tau$ (``) and its positive definiteness, and univariate ($m = 1$) invariance |
| `Papers/arxiv_2104_13707/ExampleAndElliptical.lean` | Section IV $d = 2, m = 2$ rational spectral factor example, $\mathcal{S}_2^+(\mathbb{T}^2)$ & integrability non-vacuity witnesses, and Section V general elliptical extension |
| `Papers/arxiv_2104_13707.lean` | Top-level umbrella module re-exporting all submodules |
