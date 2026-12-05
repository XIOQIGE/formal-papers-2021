# Formalization of `arXiv:2111.00908v1` (`Papers.arxiv_2111_00908`)

Lean 4 (`v4.36.0`) formalization of Tor Jonas Sjöstrand and Ferdi Aryasetiawan,
*"Magnon-phonon coupling from a crossing symmetric screened interaction"*,
[`arXiv:2111.00908v1`](https://arxiv.org/abs/2111.00908)
(`PaperFinalMagPho.tex`).

## Source & Attribution

- **Title**: *Magnon-phonon coupling from a crossing symmetric screened interaction*
- **Author(s)**: Tor Jonas Sjöstrand, Ferdi Aryasetiawan
- **Copyright**: Copyright © 2021 Tor Jonas Sjöstrand, Ferdi Aryasetiawan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00908 (`arXiv:2111.00908v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) for the Lean 4 formalization code.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate derivations, and main theorems across Sections II, III, and IV of
  `PaperFinalMagPho.tex` (sequentially numbered Eqs. (1)–(82) via `\counterwithout{equation}{section}`)
  are formalized inside `namespace Papers.arxiv_2111_00908` with zero `sorry`s and **under standard
  Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, using zero external megatheorems.
- Three local clarifications in Section IV.B (`PaperFinalMagPho.tex` lines 654, 668, and 670)—covering
  a typographical energy value, a spin-index convention, and spectral regularization and magnetization
  normalization conventions—are formalized with `0-sorry` theorems under standard Lean axioms and
  paired with sharp mathematical formulations; see [Formalization Notes](#formalization-notes) for
  details.
- Shared reusable mathematical prerequisites introduced for finite-temperature Matsubara sums and
  two-pole Baym–Mermin analytic continuation live in
  `PaperLib.Analysis.SpecialFunctions.MatsubaraSum`
  (`PaperLib/Analysis/SpecialFunctions/MatsubaraSum.lean`).

## Module Overview

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2111_00908/Defs.lean) | Sec. II.B–C, II.D | `Spin`, `pauliFour` (`TauCeti.pauli`), `coulombWannierIntegral`, `crossingInteraction`, Fock space (`TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates`), Heisenberg commutator (Eq. (9)), `TwoPointField`, `FourPointKernel` |
| [`Propagators.lean`](Papers/arxiv_2111_00908/Propagators.lean) | Sec. II.C–F, III.A–D | `IsSpinDiagonal`, `inducedFieldFromScreening`, `correlatedInducedField`, `hubbardSpinVertex`, `avgLocalGreen`, `renormSusceptRatio`, `spinFlipSelfEnergyMatsubara`, `retardedMagnonPhononCoupling` |
| [`SchwingerFormalTheory.lean`](Papers/arxiv_2111_00908/SchwingerFormalTheory.lean) | Sec. II.C | Fock-space Dirac picture, `thermalGreenFreeSource` (equal-time jump, KMS antiperiodicity, EOM), `schwingerGreen`, Schwinger source identity (Eq. (13)), `greenOfTotalField`, `jacobianFourPoint` |
| [`FourVecScreening.lean`](Papers/arxiv_2111_00908/FourVecScreening.lean) | Sec. II.D | `fieldFourVecEquiv`, `densityFourVecEquiv`, Pauli chain rules (Eqs. (20)–(21)), macroscopic Maxwell potentials, `invRelDielectric`, `relPermeability`, four-vector induced field (Eq. (27)) |
| [`BetheSalpeter.lean`](Papers/arxiv_2111_00908/BetheSalpeter.lean) | Sec. II.C, II.E–F | Dyson variation (Eq. (16)), `collectiveFourPointVertex`, `screenedCollectiveInteraction`, crossing equivalence (Eq. (42)), `interactingSusceptibility`, spin-flip BSE (Eq. (46)) |
| [`LowEnergyHubbard.lean`](Papers/arxiv_2111_00908/LowEnergyHubbard.lean) | Sec. III.A | `hubbardLocalKernel` crossing symmetry, spin-flip induced potential (Eq. (49)), Fréchet derivative formula (Eq. (50)) |
| [`IterativeSpinFlipBasic.lean`](Papers/arxiv_2111_00908/IterativeSpinFlipBasic.lean) | Sec. III.B, Fig. 1 | `firstIterTwoPoint` (Eq. (51)), `fderiv_twoPointScreenedInteraction` (Eqs. (53)–(54)), `crossingCorrAnsatz` (Eq. (52)), `secondIterSpinFlipVertex`, `isSpinConservingTwoPoint_dysonInverse` |
| [`IterativeSpinFlip.lean`](Papers/arxiv_2111_00908/IterativeSpinFlip.lean) | Sec. III.B, Fig. 1 | Exact Fréchet derivative derivation of `secondIterSpinFlipVertex` (Eq. (55)) including particle-particle remainder and Dyson matrix inverse specialization |
| [`TwoPointSusceptibility.lean`](Papers/arxiv_2111_00908/TwoPointSusceptibility.lean) | Sec. III.C | BZ/imaginary-time averages (Eqs. (56)–(59)), KMS cancellation, Eqs. (60)–(62), contraction to Eqs. (63)–(65), two-point BSE (Eqs. (66)–(67)), `AddChar.dft` & Matsubara reductions (Eqs. (68)–(69)) |
| [`MagnonPhononCoupling.lean`](Papers/arxiv_2111_00908/MagnonPhononCoupling.lean) | Sec. III.D | Phonon dressing (Eq. (70)), Wannier force vertex (Eq. (73)), Hubbard contractions, Matsubara sum and Baym–Mermin continuation (Eq. (80)), $T \to 0$ emission limit, Goldstone shift |
| [`IsotropicModel.lean`](Papers/arxiv_2111_00908/IsotropicModel.lean) | Sec. IV.A–B, Figs. 2–5 | 3D radial BZ reduction (`EuclideanSpace ℝ (Fin 3)`), `modelMagnonDispersion`, $T \to 0$ limit, singular-locus intervals, spectral functions & sum rules, Sec. IV.B lines 654, 668, and 670 clarifications |
| [`MagnetizationScaling.lean`](Papers/arxiv_2111_00908/MagnetizationScaling.lean) | Sec. IV.B (L670), Fig. 6 | Sharp $\eta \to 0^+$ Bose-weighted cutoff limit, `fockSpinMagnetization`, line-670 $V_u$/$g\mu_B$ normalization clarification, unique $T_c$, exact $\Gamma(3/2)\zeta(3/2)$ parabolic integral, Bloch $T^{3/2}$ scaling |

## Inspected Figures & Source Notes

All six figures referenced in `PaperFinalMagPho.tex` were inspected:

- **Fig. 1 (`DiagramPlot.png`)**: illustrates the four simultaneous spin-charge fluctuation terms
  in Eq. (55) and the spin-sector conservation of $\mathcal{W}^\bullet$, formalized in
  `Papers.arxiv_2111_00908.isSpinConservingTwoPoint_dysonInverse` and
  `Papers.arxiv_2111_00908.fderiv_secondIterSpinFlipVertex_of_dysonInverse`.
- **Figs. 2–5 (`intplotbothtemp.png`, `betterboth2.png`, `DOShmm.png`, `occDOS2.png`)**: confirm
  the continuum emission/absorption intervals $[0.05, 0.15]\,\mathrm{eV}$ and $[-0.05, 0.15]\,\mathrm{eV}$,
  the positive sign of $\mathrm{Im}\,\Delta^r_{\mathrm{MP}}(\omega) > \eta$ near
  $-0.05\,\mathrm{eV}$ at $T = 300\,\mathrm{K}$ (which induces negative **renormalized** spectral
  values $A^{\mathrm{M}}(k,\omega)$ / $A^{\mathrm{M}}(\omega)$ on $(-0.05, 0)$, masked by
  $|A^{\mathrm{M}}(k,\omega)|$ in Fig. 3 and yielding positive $n_B^\beta(\omega) A^{\mathrm{M}}(\omega)$
  in Fig. 5, whereas Fig. 4 plots only $\omega \in [0, 0.25]\,\mathrm{eV}$ and bare Fock spectra
  remain strictly positive everywhere for $\eta > 0$), and the use of
  ${\mathcal{R}^r}^{\downarrow\uparrow}_{\downarrow\uparrow}$ /
  ${r^r}^{\downarrow\uparrow}_{\downarrow\uparrow}$ on Fig. 5 (note `PaperFinalMagPho.tex:658` writes
  `OCCdos2.png` while the staged image file on disk is `occDOS2.png`).
- **Fig. 6 (`magn.png`)**: plots the normalized spin magnetization
  $m / (g\mu_B V_u^{-1})$ starting at $0.5$ at $T = 0$ and vanishing at $T_c(\mathcal{A})$,
  corroborating the $V_u^{-1}$ normalization in `MagnetizationScaling.lean` and
  [Formalization Notes](#formalization-notes).

## Verification

Verified on Lean `v4.36.0` with `lake build` and
`PaperLib.Analysis.SpecialFunctions.MatsubaraSum`, `lake exe runLinter --no-build`, scoped
`lake exe module-system`, `lake exe axioms --module`, and static hygiene checks; all results
depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

These notes document local typographical, spin-index convention, and regularization/normalization
clarifications encountered while formalizing Tor Jonas Sjöstrand and Ferdi Aryasetiawan,
*"Magnon-phonon coupling from a crossing symmetric screened interaction"*, `arXiv:2111.00908v1`
(`PaperFinalMagPho.tex`, with sequential equation numbering Eqs. (1)–(82)).
All corresponding theorems below are proved with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2111_00908`.

### 1. Typographical Note: Absorption Resonance Energy Scale (`PaperFinalMagPho.tex:654`, `arXiv:2111.00908v1`)

- **Source prose**: In Section IV.B (`PaperFinalMagPho.tex:654`), describing the
  phonon-absorption peak of ${\Delta_{\mathrm{MP}}^r}(\omega)$ at $\pm 0.05\,\mathrm{eV}$, the prose
  writes that the first term in Eq. (81) becomes large *"either for FM energies close to $0$, where
  the Bose occupation is large, or for FM energies close to $0.01\operatorname{eV}$, with large
  spectral weight"*.
- **Typographical note**: In Section IV.A (`PaperFinalMagPho.tex:647`), the model Fock magnon band
  is parametrized as $\omega^{\mathrm{M}}_q = 0.1 \sin^2(\frac{q\pi}{2K})\,\mathrm{eV}$ with flat
  optical phonon energy $\omega^{\mathrm{P}} = 0.05\,\mathrm{eV}$, so the Fock spectral weight peaks
  at the band maximum $\omega^{\mathrm{M}}_K = 0.1\,\mathrm{eV}$ (not $0.01\,\mathrm{eV}$), as also
  shown in Fig. 4 (`DOShmm.png`) and noted in the very next sentence of line 654. Evaluating the
  phonon-absorption denominator $\omega + \omega^{\mathrm{P}} - \omega^{\mathrm{M}} + i\eta$ at
  $\omega^{\mathrm{M}} = 0.01\,\mathrm{eV}$ places the pole at $\omega = -0.04\,\mathrm{eV} \neq
  \pm 0.05\,\mathrm{eV}$, whereas at the band maximum $\omega^{\mathrm{M}}_K = 0.1\,\mathrm{eV}$ it
  lies at $+0.05\,\mathrm{eV}$.
- **Formalization** ([`IsotropicModel.lean`](Papers/arxiv_2111_00908/IsotropicModel.lean)):
  - `Papers.arxiv_2111_00908.errata_line654_resonance_mismatch` proves for every $K \neq 0$ and
    all $\omega, \eta \in \mathbb{R}$ that $\mathrm{Re}(\omega + 0.05 - 0.01 + i\eta) = 0 \iff
    \omega = -0.04$ (with $-0.04 \neq \pm 0.05$), whereas at `modelMagnonDispersion K K = 0.1`
    the real part vanishes if and only if $\omega = 0.05$.
  - `Papers.arxiv_2111_00908.absorption_pole_locus` and
    `Papers.arxiv_2111_00908.finiteTemp_pole_locus_union` characterize the exact absorption pole
    interval $[-0.05, 0.05]\,\mathrm{eV}$ and full finite-temperature singular locus $[-0.05, 0.15]\,\mathrm{eV}$.

### 2. Spin-Index Convention Note: Magnon Spectral Function (`PaperFinalMagPho.tex:668`, `arXiv:2111.00908v1`)

- **Source prose**: Section IV.B (`PaperFinalMagPho.tex:668`) prints the renormalized magnon
  spectral function with spin indices $\uparrow\downarrow, \uparrow\downarrow$:
  $$A^{\mathrm{M}}(k, \omega) = -\frac{1}{\pi} \operatorname{Im} {\mathcal{R}^r}^{\uparrow\downarrow}_{\uparrow\downarrow}(k, \omega).$$
- **Convention note**: Throughout Sections II.F–IV.A and the captions/legends of Figs. 4 and 5, the
  magnon propagator with majority spin $\uparrow$ is the $(\downarrow\uparrow, \downarrow\uparrow)$
  component ${r^r}^{\downarrow\uparrow}_{\downarrow\uparrow}(\omega) = (\omega - \omega^{\mathrm{M}} + i\eta)^{-1}$
  and ${\mathcal{R}^r}^{\downarrow\uparrow}_{\downarrow\uparrow}(\omega)$. By the inversion relation
  ${\mathcal{R}}^{\uparrow\downarrow}_{\uparrow\downarrow}(\omega) = {\mathcal{R}}^{\downarrow\uparrow}_{\downarrow\uparrow}(-\omega)$
  stated at `PaperFinalMagPho.tex:391`, evaluating the retarded $(\uparrow\downarrow, \uparrow\downarrow)$
  component yields `invertedSpinRetardedFockMagnon ωM ω η` $= (-(\omega + i\eta) - \omega^{\mathrm{M}})^{-1}$,
  whose $-\frac{1}{\pi}\operatorname{Im}$ is strictly negative everywhere for $\eta > 0$ and peaks in
  magnitude at $-\omega^{\mathrm{M}}$ rather than $+\omega^{\mathrm{M}}$. (Figs. 3 and 4 plot $|A^{\mathrm{M}}|$,
  and Fig. 5 explicitly labels the spectra with ${r^r}^{\downarrow\uparrow}_{\downarrow\uparrow}$
  and ${\mathcal{R}^r}^{\downarrow\uparrow}_{\downarrow\uparrow}$.)
- **Formalization** ([`IsotropicModel.lean`](Papers/arxiv_2111_00908/IsotropicModel.lean)):
  - `Papers.arxiv_2111_00908.errata_line668_inverted_spin_spectral_neg` documents for all
    $\omega^{\mathrm{M}}, \omega \in \mathbb{R}$ and $\eta > 0$ that
    $-\frac{1}{\pi}\mathrm{Im}$ of `invertedSpinRetardedFockMagnon ωM ω η` equals
    $-\frac{1}{\pi}\frac{\eta}{(\omega + \omega^{\mathrm{M}})^2 + \eta^2} < 0$, with global magnitude
    maximum at $\omega = -\omega^{\mathrm{M}}$.
  - `Papers.arxiv_2111_00908.magnonSpectralFn` formalizes the positive $(\downarrow\uparrow, \downarrow\uparrow)$
    spectral function matching Eqs. (46), (68), (79) and Figs. 4–5, with Lorentzian evaluation
    `magnonSpectralFn_eq`, positivity `magnonSpectralFn_pos_of_im_lt` / `fockSpectralFn_pos`, and
    exact sum rules `integral_fockSpectralFn` and `integral_fockTotalSpectral`.

### 3. Regularization and Normalization Note: Bose-Weighted Spectrum and Spin Magnetization (`PaperFinalMagPho.tex:670`, `arXiv:2111.00908v1`)

- **Source prose**: Section IV.B (`PaperFinalMagPho.tex:670`) writes that:
  1. the product $n_B^\beta(\omega) A^{\mathrm{M}}(\omega)$ *"is strictly positive"* and *"the
     frequency-integral of this product precisely yields the temperature-induced reduction of the
     spin magnetization, after dividing by the unit cell volume $V_u$ and the product $g\mu_B = 1$"*;
  2. *"Assuming that the spin magnetization per unit volume at $T=0$ is $0.5 g \mu_B$, the
     temperature-dependent magnetization is shown in Fig. 6"*.
- **Regularization and normalization notes**:
  1. **Order of $\eta \to 0^+$ and infrared cutoff limits**: For any fixed positive broadening
     $\eta > 0$ (such as $\eta = 0.3\,\mathrm{meV}$ used numerically in Sec. IV.B), $n_B^\beta(\omega) =
     (e^{\beta\omega} - 1)^{-1} < 0$ for $\omega < 0$ while $A^{\mathrm{FM}}(\omega) > 0$, making
     $n_B^\beta(\omega) A^{\mathrm{FM}}(\omega)$ strictly negative on $\omega < 0$ (and likewise
     $n_B^\beta(\omega) A^{\mathrm{M}}(\omega) < 0$ wherever $\mathrm{Im}\,\Delta^r(\omega) < \eta$
     for $\omega < 0$, e.g. at $T = 0\,\mathrm{K}$ or away from the finite-$T$ absorption peak near
     $-0.05\,\mathrm{eV}$ in Figs. 2 and 5). Moreover, because $n_B^\beta(\omega) \sim (\beta\omega)^{-1}$
     as $\omega \to 0^+$ while $A^{\mathrm{FM}}(0) > 0$ for fixed $\eta > 0$, the fixed-$\eta$
     integrand has a $1/\omega$ singularity at $\omega = 0^+$. Making the implicit $\eta \to 0^+$
     limit before removing a positive lower cutoff $a \to 0^+$ explicit
     ($\lim_{a \to 0^+} \lim_{\eta \to 0^+} \int_a^\infty n_B^\beta(\omega) A^{\mathrm{FM}}(\omega;\eta)\,d\omega$)
     recovers the exact convergent 3D Bose-Einstein magnon-reduction integral `fockMagnonReduction`.
  2. **Unit-cell volume and $g\mu_B$ factors**: Each magnon lowers total spin per unit cell by $1$,
     giving a magnetization reduction per unit volume of $g\mu_B V_u^{-1} \Delta n$ (multiplying by
     $g\mu_B$, which equals dividing by $g\mu_B$ numerically when $g\mu_B = 1$). Correspondingly,
     for one half-spin per unit cell, the $T = 0$ magnetization per unit volume is
     $m(0) = 0.5\, g\mu_B V_u^{-1}$, consistent with the normalized vertical axis
     $m / (g\mu_B V_u^{-1})$ starting at $0.5$ in Fig. 6 (`magn.png`); for the model parameter
     $K = \pi / 7$ at line 647, $V_u = (2\pi)^3 / (\frac{4\pi}{3}K^3) = 6 \cdot 7^3 / \pi \neq 1$.
- **Formalization** ([`IsotropicModel.lean`](Papers/arxiv_2111_00908/IsotropicModel.lean), [`MagnetizationScaling.lean`](Papers/arxiv_2111_00908/MagnetizationScaling.lean)):
  - `Papers.arxiv_2111_00908.errata_line670_bose_mul_fockTotalSpectral_neg`,
    `Papers.arxiv_2111_00908.errata_line670_bose_mul_totalSpectralFn_neg`, and
    `Papers.arxiv_2111_00908.errata_line670_not_integrable_bose_mul_fockTotalSpectral` formalize the
    fixed-$\eta$ negative sign on $\omega < 0$ and the $1/\omega$ pole at $0^+$ for $\beta, \eta, K,
    \Omega_{\mathrm{BZ}} > 0$.
  - `Papers.arxiv_2111_00908.tendsto_integral_Ioi_bose_mul_fockSpectralFn`,
    `Papers.arxiv_2111_00908.tendsto_integral_Ioi_bose_mul_fockTotalSpectral_model`, and
    `Papers.arxiv_2111_00908.tendsto_fockMagnonReduction_cutoff_at_zero_model` establish the
    iterated $\lim_{a \to 0^+} \lim_{\eta \to 0^+} \int_a^\infty n_B^\beta(\omega) A^{\mathrm{FM}}(\omega;\eta)\,d\omega$
    limit recovering `fockMagnonReduction`, together with the unique Curie temperature
    (`existsUnique_fockCurieTemp`), exact parabolic integral (`bloch_parabolic_integral_eq`), and
    asymptotic Bloch $T^{3/2}$ scaling law (`tendsto_fockMagnonReduction_bloch_t_rpow`).
  - `Papers.arxiv_2111_00908.errata_line670_normalization_mismatch` and
    `Papers.arxiv_2111_00908.fockSpinMagnetization` record the $V_u^{-1}$ and $g\mu_B$ factors
    matching Fig. 6 and $K = \pi / 7$.
