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

public import Papers.arxiv_2105_06128.TwistedActions.Bridge
public import Papers.arxiv_2105_06128.TwistedActions.MainTheorem

/-!
# Twisted Actions and the Main Bernstein Center Isomorphism

This module re-exports the formalization of Section 6 (part 1) and the main results in Section 1
of Ardakov and Schneider, *The Bernstein center in natural characteristic* (`arXiv:2105.06128`),
proved unconditionally in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».TwistedConjSpace`,
  `Papers.«arxiv-2105.06128».twistedCompletedConj`,
  `Papers.«arxiv-2105.06128».denseRange_twistedOrbitSum`: identification of `k[[U]]_w` with
  `U_w`-invariants of the profinite permutation module and density of finite-orbit sums
  (`prop:Ard`).
* `Papers.«arxiv-2105.06128».HasNoProperOpenCentralizers`,
  `Papers.«arxiv-2105.06128».finite_twistedOrbit_iff_isOpen_centralizer`,
  `Papers.«arxiv-2105.06128».center_openSubgroup_eq_comap`,
  `Papers.«arxiv-2105.06128».mem_finiteOrbitPoints_twisted_iff`,
  `Papers.«arxiv-2105.06128».finiteOrbitPoints_twisted_eq_center`,
  `Papers.«arxiv-2105.06128».finiteOrbitPoints_twisted_eq_empty`,
  `Papers.«arxiv-2105.06128».centerToTwistedCompletedEquiv`: explicit computation of `k[[U]]_w`
  (`lem:centraliser`, `rem:centers`, `prop:twistedDelta`, `cor:CalcTwDelta`, `prop-Ard2`).
* `Papers.«arxiv-2105.06128».resIndPsi`,
  `Papers.«arxiv-2105.06128».omegaUProj_phiIndBiAlgHom_eq_omegaZProj_phiIndZAlgEquiv`:
  restriction diagram `f:ResFI` and commutativity `lem:DiagComm`.
* `Papers.«arxiv-2105.06128».phiIndBiAlgEquiv`, `Papers.«arxiv-2105.06128».phiBiRegularAlgEquiv`,
  `Papers.«arxiv-2105.06128».phiAlgEquiv`,
  `Papers.«arxiv-2105.06128».centerToBernsteinCenterAlgEquiv`: main Bernstein center
  isomorphisms (`prop:Main`, `thm:Main`, `thm:MainIntro`, `cor:Main`).

## Source correspondence

* `main.tex`:
  * Section 1: `phiAlgEquiv` (`thm:MainIntro`), `centerToBernsteinCenterAlgEquiv` (Intro
    Corollary).
  * Section 6 (lines 537–685): `Bridge` (`prop:Ard`, `lem:centraliser`, `rem:centers`,
    `prop:twistedDelta`, `cor:CalcTwDelta`, `prop-Ard2`) and `MainTheorem` (`f:ResFI`,
    `f:ResRes`, `lem:DiagComm`, `prop:Main`, `thm:Main`, `cor:Main`).

## Formalization notes

None.
-/
