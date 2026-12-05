module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikramaditya Sahu, "A characterization of
   the planes meeting a hyperbolic quadric of $\PG(3,q)$ in a conic", arXiv:2102.03813,
   https://arxiv.org/abs/2102.03813. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03813.Characterization

/-!
# Characterization of Planes Meeting a Hyperbolic Quadric of $\mathrm{PG}(3, q)$ in a Conic

Complete Lean 4 formalization of `arXiv:2102.03813v1` (*A characterization of the planes meeting
a hyperbolic quadric of $\mathrm{PG}(3,q)$ in a conic*, Bikramaditya Sahu), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all finite fields (including
characteristic `2`).

## Module Structure

- `Papers.arxiv_2102_03813.Defs`: projective planes, lines, point/line plane pencils, `(P1)`,
  `(P2)`, black and white points, tangent planes, black lines, `planeBlackMultiplicity`, secant
  planes, and finite $\mathrm{PG}(3, q)$ incidence/cardinality lemmas.
- `Papers.arxiv_2102_03813.PointPlaneCounting`: Section 2 double-counting equations (1)–(5),
  divisibility of `|B|`, constancy of `|π ∩ B|`, bounds `1 ≤ r ≤ q - 1`, exact evaluation
  `r = 1`, `|𝒮| = q^3 - q`, `|B| = (q + 1)^2`, `|(tangentPlanes 𝒮)| = (q + 1)^2`, tangent-plane
  duality along lines, and line intersection sizes `{0, 1, 2, q + 1}`.
- `Papers.arxiv_2102_03813.HyperbolicSecantPlanes`: Section 1 introductory properties of
  secant and tangent planes of a hyperbolic quadric `𝒬` in $\mathrm{PG}(3, q)$, verifying `(P1)`
  and `(P2)` and instantiating concrete witnesses over `ZMod 2` and `ZMod 3`.
- `Papers.arxiv_2102_03813.BlackLines`: Section 3 decomposition of tangent-plane
  intersections into two intersecting black lines and proof that every black point lies on
  precisely two black lines.
- `Papers.arxiv_2102_03813.Characterization`: Section 4 generalized quadrangle structure
  `GQ(q, 1)` on `(blackPoints 𝒮, blackLines 𝒮)`, identification of `blackPoints 𝒮` as a
  hyperbolic quadric via the Payne–Thas theorem, identification `𝒮 = secantPlanes (blackPoints 𝒮)`,
  Theorem 1.1 (`planes_meeting_hyperbolicQuadric_in_conic`), quadratic-form formulation, full
  bidirectional equivalence, and uniqueness.

## Source correspondence

- `main.tex` (`arXiv:2102.03813v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_03813

end Papers.arxiv_2102_03813
