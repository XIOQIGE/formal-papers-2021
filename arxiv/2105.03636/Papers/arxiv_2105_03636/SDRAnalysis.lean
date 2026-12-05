module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.SDRAnalysis.ObjectiveAndEpigraph
public import Papers.arxiv_2105_03636.SDRAnalysis.GaussianRandomization
public import Papers.arxiv_2105_03636.SDRAnalysis.BenchmarkAndInclination

/-!
# Semidefinite Relaxation Analysis, Gaussian Randomization, and Benchmark Consistency

Umbrella module re-exporting all semidefinite relaxation, complex Gaussian randomization,
inclined correlation, victim spatial distribution, and benchmark consistency modules for
`arXiv:2105.03636v1`:

- `Papers.arxiv_2105_03636.SDRAnalysis.ObjectiveAndEpigraph`
- `Papers.arxiv_2105_03636.SDRAnalysis.GaussianRandomization`
- `Papers.arxiv_2105_03636.SDRAnalysis.BenchmarkAndInclination`

## Main declarations

See the submodules above for the full declaration inventory.

## Source correspondence

- Sections III–VI & Appendix A.1 of `arXiv:2105.03636v1`.

## Formalization Notes

See `Papers/arxiv_2105_03636/README.md` (`## Formalization Notes`).
-/
