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

public import Papers.arxiv_2101_05248.Defs.Sigmoid
public import Papers.arxiv_2101_05248.Defs.Games
public import Papers.arxiv_2101_05248.Defs.Reparam
public import Papers.arxiv_2101_05248.Defs.Transformed
public import Papers.arxiv_2101_05248.Defs.Instances

/-!
# Hidden Convex-Concave Games: Definitions Umbrella

Umbrella module publicly re-exporting all definitions, reparametrization
theorems, safety conditions, and concrete game instantiations for
arXiv:2101.05248v1:

* `Papers.«arxiv-2101.05248».Defs.Sigmoid`: sigmoid/logit diffeomorphism,
  convex-concave / strictly convex-concave predicates, and von Neumann
  solutions.
* `Papers.«arxiv-2101.05248».Defs.Games`: separable `HiddenGame`,
  `HiddenBilinearGame`, GDA vector fields, blockwise gradient chain rules,
  and `C¹` / locally Lipschitz regularity.
* `Papers.«arxiv-2101.05248».Defs.Reparam`: complete gradient flows,
  `lemma_reparametrization`, `gradFlowRange`, `gradFlowTime`, and `reparamMap`.
* `Papers.«arxiv-2101.05248».Defs.Transformed`: induced transformed operator
  system `transformedVec`, `theorem_reparametrization`, and `IsSafeInit`.
* `Papers.«arxiv-2101.05248».Defs.Instances`: `evalHiddenGame`,
  `sigmoidHiddenGame`, `wganHiddenGame`, `rpsMatrix`, and
  `rpsHiddenBilinearGame`.

## Source correspondence

Anchored to `arXiv:2101.05248v1` (`contents/preliminaries.tex`,
`contents/insights.tex`, `appendix/RockPaperScissor.tex`).

## Formalization notes

See `Papers/arxiv-2101.05248/README.md` (`## Formalization Notes`) for the omitted
gradient-flow completeness (`HasCompleteGradFlow`) hypothesis in Lemma 1
(`contents/theorems/lemma_reparam.tex`) and Theorem 1
(`contents/theorems/th_reparam.tex`), together with the machine-checked finite-time blowup
counterexamples in `Papers/arxiv-2101.05248/BlowupCounterexample.lean`.
-/
