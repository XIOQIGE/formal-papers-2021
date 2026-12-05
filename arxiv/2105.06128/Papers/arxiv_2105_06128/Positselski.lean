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

public import Papers.arxiv_2105_06128.Positselski.SmoothFunctions
public import Papers.arxiv_2105_06128.Positselski.PositselskiTheorem

/-!
# Smooth Compactly Supported Functions, Positselski's Theorem, and the Bernstein Center

This module re-exports the formalization of Section 2 (first part) and the Appendix
(Positselski's Theorem) of Ardakov and Schneider, *The Bernstein center in natural
characteristic* (`arXiv:2105.06128`), proved unconditionally in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».SmoothCompactlySupported`, `Papers.«arxiv-2105.06128».ModG`,
  `Papers.«arxiv-2105.06128».leftRegularRep`, `Papers.«arxiv-2105.06128».rightRegularRep`,
  `Papers.«arxiv-2105.06128».biRegularRep`: smooth compactly supported functions `C_c^∞(G, k)`
  and their smooth regular representations.
* `Papers.«arxiv-2105.06128».ccCosetSubrep`, `Papers.«arxiv-2105.06128».ccCosetObj`,
  `Papers.«arxiv-2105.06128».frobeniusCosetEquiv`: coset subrepresentations `C_c(G/U, k)` and
  Frobenius reciprocity.
* `Papers.«arxiv-2105.06128».bernsteinCenter`, `Papers.«arxiv-2105.06128».forgetfulEndAlgebra`,
  `Papers.«arxiv-2105.06128».thetaAlgHom`: the Bernstein center `𝔷(G)`, forgetful endomorphism
  algebra `𝔄(G)`, and evaluation map `Θ`.
* `Papers.«arxiv-2105.06128».thetaAlgEquiv`,
  `Papers.«arxiv-2105.06128».bernsteinCenterEquivEndBiRegular`: Positselski's isomorphism and the
  bi-equivariant Bernstein center theorem.

## Source correspondence

* `main.tex`:
  * Section 1: `SmoothFunctions`.
  * Section 2 (first part): `SmoothFunctions`, `PositselskiTheorem` (`prop:Pos`, `cor:B`).
  * Section 7 (Appendix): `PositselskiTheorem` (`lem:A1`, `lem:A2`, Steps 1–6).

-/
