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

public import Papers.arxiv_2101_05248.Background.Conjugacy
public import Papers.arxiv_2101_05248.Background.ConvexMinimax

/-!
# Appendix A Background: Stability, Conjugacy, Convexity, and Minimax Theory

Umbrella module publicly re-exporting all Appendix A formalizations for Flokas,
Vlatakis-Gkaragkounis, and Piliouras (`arXiv:2101.05248v1`):

- `Papers.«arxiv-2101.05248».Background.Dynamical`: paper-local aliases and recalls from
  `PaperLib.Analysis.ODE.DomainStability` for equilibrium, invariance, compact trapping,
  Lyapunov stability (Theorem 8), Krasovskii–LaSalle invariance (Theorem 9),
  and Bhat–Bernstein pointwise convergence (Theorem 10).
- `Papers.«arxiv-2101.05248».Background.Conjugacy`: paper-local aliases and recalls from
  `PaperLib.Analysis.ODE.StabilityConjugacy` for `OpenPartialHomeomorph`, open-domain `C¹`
  diffeomorphic conjugacy, global `Homeomorph` conjugacy, and `TauCeti` `Flow` conjugacy.
- `Papers.«arxiv-2101.05248».Background.ConvexMinimax`: first- and second-order convexity and
  `μ`-strong convexity/concavity (`appendix/background_convex.tex`, Nesterov p. 65), together with
  Fan and Sion minimax recalls (`appendix/background_games.tex:8, Fan's minimax theorem`)
  delegating to `PaperLib.Optimization.Minimax.{FanMinimax,SionMinimax}`.
-/
