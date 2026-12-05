module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Ardakov, Peter Schneider, "The
   Bernstein center in natural characteristic", arXiv:2105.06128,
   https://arxiv.org/abs/2105.06128. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06128.UniversalEndomorphism.CompactInduction
public import Papers.arxiv_2105_06128.UniversalEndomorphism.Mackey
public import Papers.arxiv_2105_06128.UniversalEndomorphism.OmegaMap
public import Papers.arxiv_2105_06128.UniversalEndomorphism.TwistedEndomorphisms

/-!
# The Universal Endomorphism Ring

This module re-exports the formalization of Section 4 of Ardakov and Schneider, *The Bernstein
center in natural characteristic* (`arXiv:2105.06128`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».indLeftSubmodule`, `Papers.«arxiv-2105.06128».indLeftRep`,
  `Papers.«arxiv-2105.06128».indLeftObj`, `Papers.«arxiv-2105.06128».indLeftEquivCompactSmoothInd`:
  left compact smooth induction `ind_{U_ℓ}^{G_ℓ}(W)` from an open subgroup `U ≤ G`.
* `Papers.«arxiv-2105.06128».transIndIso`, `Papers.«arxiv-2105.06128».indRightAction`,
  `Papers.«arxiv-2105.06128».indLeftBiObj`, `Papers.«arxiv-2105.06128».indLeftGUObj`,
  `Papers.«arxiv-2105.06128».transIndBiIso`: transitivity of induction and transported `G_r`-action.
* `Papers.«arxiv-2105.06128».frobIota`, `Papers.«arxiv-2105.06128».frobRecFirstEquiv`:
  first Frobenius reciprocity and preservation of `U_r`-equivariance.
* `Papers.«arxiv-2105.06128».IsDoubleCosetTransversal`,
  `Papers.«arxiv-2105.06128».exists_doubleCosetTransversal`,
  `Papers.«arxiv-2105.06128».conjInterOpenSubgroup`, `Papers.«arxiv-2105.06128».conjHom`,
  `Papers.«arxiv-2105.06128».conjTwistRep`, `Papers.«arxiv-2105.06128».indDoubleCosetEquiv`,
  `Papers.«arxiv-2105.06128».mackeyLinearEquiv`, `Papers.«arxiv-2105.06128».mackeyIso`:
  Mackey decomposition across double cosets.
* `Papers.«arxiv-2105.06128».frobEvalOne`, `Papers.«arxiv-2105.06128».frobRecSecondEquiv`:
  second Frobenius reciprocity and `U_r`-equivariance.
* `Papers.«arxiv-2105.06128».omegaMap`, `Papers.«arxiv-2105.06128».completedGroupAlgebraLeftAct`,
  `Papers.«arxiv-2105.06128».completedGroupAlgebraEquivEndRight`,
  `Papers.«arxiv-2105.06128».twistedCompletedSubmodule`, `Papers.«arxiv-2105.06128».omegaUMap`,
  `Papers.«arxiv-2105.06128».mem_range_omegaUMap_iff`:
  universal endomorphism ring embedding `Ω_U` and exact range characterization.

## Source correspondence

* `main.tex`:
  * Section 4: `indLeftObj`, `transIndIso` (`f:trans-ind`), `indRightAction` (`f:Gr`, `f:Ur`),
    `frobIota`, `frobRecFirstEquiv` (`f:frob-rec`), `indDoubleCosetEquiv`, `mackeyIso`
    (`f:mackey`), `frobEvalOne`, `frobRecSecondEquiv` (`f:frob2`, `f:frob2iso`), `omegaMap`
    (`f:mapchain`, `f:Omega`, `f:imOmega`), `completedGroupAlgebraEquivEndRight`,
    `twistedCompletedSubmodule` (`f:twisted0`, `f:twisted`), `omegaUMap` (`f:OmegaU`),
    `mem_range_omegaUMap_iff` (`f:imOmegaU`).

## Formalization notes

None.
-/
