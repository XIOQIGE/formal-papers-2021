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

public import Papers.arxiv_2101_05248.Stability.Lyapunov
public import Papers.arxiv_2101_05248.Stability.HiddenStability

/-!
# Section 3.1: General Hidden Convex-Concave Stability Umbrella

Umbrella module publicly re-exporting all Section 3.1 and Appendix C.1 stability results for
Flokas, Vlatakis-Gkaragkounis, and Piliouras (`arXiv:2101.05248v1`):

* `Papers.«arxiv-2101.05248».Stability.Lyapunov`: operator-space Lyapunov potential
  `hccLyapunov` (`\label{eq:lyuapunov-hamiltonian}`), monotonicity (`lemma_lyapunov_function`,
  `\label{lemma:lyapunov-function}`), sublevel compactness and interior containment
  (`claim_omega_interior`, `\label{claim:omega:interior}`), global `[0, ∞)` GDA trajectory
  existence and uniqueness from safe initializations, operator-space stability
  (`th_conv_conc_transformed`, `\label{th:conv-conc-transformed}`), sigmoid parameter-space
  stability (`th_stability_sigmoid_main`, `\label{th:stability_sigmoid_main}`), and non-hidden
  game reductions.
* `Papers.«arxiv-2101.05248».Stability.HiddenStability`: regular values (`IsRegularValue`),
  operator-output squared distance (`outputSqDist`), Hidden Stability Theorem
  (`th_hidden_meta_stability`, `\label{th:hidden_meta_stability}`), and concrete non-vacuity
  verification.

## Source correspondence

Anchored to `arXiv:2101.05248v1` (`contents/convex.tex`, `appendix/convex.tex`).

## Formalization notes

None.
-/
