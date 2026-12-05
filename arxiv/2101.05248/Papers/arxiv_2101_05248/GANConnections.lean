module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_05248.GAN.VanillaGAN
public import Papers.arxiv_2101_05248.GAN.FGAN
public import Papers.arxiv_2101_05248.GAN.FGANNonRealizable
public import Papers.arxiv_2101_05248.GAN.WassersteinGAN

/-!
# Appendix D.1: Connecting GANs and Hidden Convex-Concave Games Umbrella

Umbrella module publicly re-exporting all operator-space GAN min-max and max-min
characterizations from Appendix D.1 (`appendix/gan_connections.tex`) of Flokas,
Vlatakis-Gkaragkounis, and Piliouras (`arXiv:2101.05248v1`):

* `Papers.«arxiv-2101.05248».GAN.VanillaGAN`: Appendix D.1.1 Vanilla GAN best-response,
  min-max, max-min, and non-realizable minimax equilibrium lemmas
  (Lemmas 4–8).
* `Papers.«arxiv-2101.05248».GAN.FGAN`: Appendix D.1.2 $f$-GAN best-response,
  Csiszár $f$-divergence bridge (`InformationTheory.fDiv`), realizable min-max, and
  max-min lemmas (Lemmas 9–12).
* `Papers.«arxiv-2101.05248».GAN.FGANNonRealizable`: Appendix D.1.2 non-realizable
  $f$-GAN Kneser–Fan minimax equilibrium (Lemma 13), full-support
  saddle-point specialization, and `Fin 2` squared Hellinger witness.
* `Papers.«arxiv-2101.05248».GAN.WassersteinGAN`: Appendix D.1.3 Wasserstein GAN
  Kantorovich–Rubinstein duality, best-response, min-max, and max-min lemmas
  (Lemmas 14–17).

## Source correspondence

Anchored to `arXiv:2101.05248v1` (`appendix/gan_connections.tex`, lines 1–419).

## Formalization notes

See `Papers/arxiv-2101.05248/README.md` (`## Formalization Notes`) for details on the full-support
positivity guards, the boundary support case in Lemma 13, and minor cross-reference/sign typos in
the Appendix D.1.2 proofs.
-/
