module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Czornik, Evgenii Makarov, Michal
   Niezabitowski, Svetlana Popova, Vasilii Zaitsev, "Lyapunov spectra behavior for linear
   discrete-time systems under small perturbations", arXiv:2106.14691 (v1),
   https://arxiv.org/abs/2106.14691, DOI: https://doi.org/10.1109/ACCESS.2022.3189566. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LyapunovSpectrum.Basic
public import PaperLib.Dynamics.LyapunovSpectrum.Perturbation
public import PaperLib.Dynamics.LyapunovSpectrum.Spectrum
public import PaperLib.Dynamics.LyapunovSpectrum.SubspaceAngle
public import Papers.arxiv_2106_14691.Examples
public import Papers.arxiv_2106_14691.MainTheorem
public import Papers.arxiv_2106_14691.Splitness

/-!
# Lyapunov Spectra Behavior for Linear Discrete-Time Systems Under Small Perturbations

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Adam Czornik, Evgenii Makarov, Michal Niezabitowski, Svetlana Popova, and Vasilii Zaitsev,
*"Lyapunov spectra behavior for linear discrete-time systems under small perturbations"*,
`arXiv:2106.14691v1` (`math.DS`, DOI `10.1109/ACCESS.2022.3189566`).

## Scope and Architecture

All definitions, lemmas, theorems, corollaries, remarks, and concrete examples in Sections 2–7 of
`arXiv:2106.14691v1` are formalized unconditionally under standard Lean axioms across four
modules:

- `PaperLib.Dynamics.LyapunovSpectrum` (`.SubspaceAngle`, `.Basic`, `.Spectrum`,
  `.Perturbation`): vector-to-subspace angles, invertible condition-number angle distortion,
  oblique hyperplane projection operator norms, convex Lipschitz `limsup` envelopes, discrete-time
  Lyapunov sequences, two-sided transition matrices, fundamental systems of solutions (FSS), upper
  Lyapunov exponents, normal and incompressible FSS, Gaishun's equivalence and existence theorems,
  well-definedness of the Lyapunov spectrum, admissible additive and multiplicative perturbations,
  spectral stability, openness, local assignability, and Lyapunov transformations.
- `Papers.arxiv_2106_14691.Splitness`: complementary solution subspaces $V_i(n)$, angles
  $\varphi_i(n)$, frequency functions $g_i^\gamma(k; \sigma)$, exponential averages
  $f_i(k; \sigma)$, realizing sequences, $\sigma$-broken-away solutions and $\sigma$-splitted FSS,
  step-size independence, Lyapunov-transformation invariance, diagonal and diagonalizable systems,
  and the unipotent $2 \times 2$ shear non-splitted example.
- `Papers.arxiv_2106_14691.MainTheorem`: the main multiplicative perturbation theorem shifting
  Lyapunov exponents of any splitted FSS
  (`Papers.arxiv_2106_14691.exists_multPert_lyapExp_eq_add`), spectral instability of systems with
  a non-normal splitted FSS
  (`Papers.arxiv_2106_14691.not_isLyapSpectrumStable_of_isSplittedFSS_not_normal`), normality of
  every splitted FSS for spectrally stable systems
  (`Papers.arxiv_2106_14691.isNormalFSS_of_isLyapSpectrumStable_of_isSplittedFSS`), spectral
  openness (`Papers.arxiv_2106_14691.isLyapSpectrumOpen_of_isSplitted_of_strictMono`), and local
  assignability
  (`Papers.arxiv_2106_14691.isLyapSpectrumLocallyAssignable_of_isSplitted_of_strictMono`) for
  splitted systems with non-multiple Lyapunov spectrum.
- `Papers.arxiv_2106_14691.Examples`: oscillatory trigonometric limit identities, the oscillatory
  diagonal system `oscDiagSeq` admitting a splitted non-normal FSS (and hence an unstable Lyapunov
  spectrum, `Papers.arxiv_2106_14691.not_isLyapSpectrumStable_oscDiagSeq`), and the autonomous
  system `diag(1, 2)` having a stable Lyapunov spectrum whose non-normal FSSs are never splitted.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.14691v1`), Sections 2–7.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_14691

/-- The oscillatory diagonal system `oscDiagSeq` admits a splitted non-normal fundamental system
of solutions and therefore does not have a stable Lyapunov spectrum. -/
theorem not_isLyapSpectrumStable_oscDiagSeq :
    ¬ Dynamics.IsLyapSpectrumStable oscDiagSeq :=
  not_isLyapSpectrumStable_of_isSplittedFSS_not_normal
    isLyapunovSeq_oscDiagSeq isFSS_oscNonNormalFSS
    isSplittedFSS_oscNonNormalFSS not_isNormalFSS_oscNonNormalFSS

end Papers.arxiv_2106_14691
