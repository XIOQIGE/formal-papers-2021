module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16763.CyclicFibers
public import Papers.arxiv_2103_16763.Defs
public import Papers.arxiv_2103_16763.Dim4Classification
public import Papers.arxiv_2103_16763.Dim4MinDist
public import Papers.arxiv_2103_16763.Dim4Unimodular
public import Papers.arxiv_2103_16763.Dim5Classification
public import Papers.arxiv_2103_16763.Dim5MinDist
public import Papers.arxiv_2103_16763.Dim5Polytope21Class
public import Papers.arxiv_2103_16763.Dim5Polytope32Char
public import Papers.arxiv_2103_16763.Dim5Polytope32Class
public import Papers.arxiv_2103_16763.Dim5Polytope32MinDist
public import Papers.arxiv_2103_16763.Dim5UnitsRat
public import Papers.arxiv_2103_16763.ExceptionalTriangle
public import Papers.arxiv_2103_16763.PlanarFourMinDist

/-!
# Classifying Toric 3-Fold Codes of Dimensions 4 and 5 (`arXiv:2103.16763`)

Root module re-exporting the complete formalization of Tori Braun, James Carzon, Jenna Gorham,
and Kelly Jabbusch, *"Classifying toric 3-fold codes of dimensions 4 and 5"* (`arXiv:2103.16763`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2103_16763.Defs`: toric codes on $(\mathbb{F}_q^*)^d$, generator matrices,
  monomial equivalence (`def:moneq`), unimodular affine invariance (`[LSchwarz, Theorem 4]`),
  minimum distance via zero counts (`eq:mindist`), unit-pyramid scaling (`[SS2, Theorem 2.3]`),
  and lattice polytope families $P^{(4)}_k$, $T(s, t)$, $P^{(2,1)}(s, t)$, $P^{(2,2)}$,
  $P^{(3,1)}$, $P^{(3,2)}(s, t)$, and width-$2$ polytopes (`eq:affdep`, `tab:1width`,
  `tab:2width`).
* `Papers.arxiv_2103_16763.CyclicFibers`: cyclic unit-group power fibers, Bézout torus zero
  counts, and the modular sign-inverse relation $\pm s_1 \equiv s_2 \pmod{\gcd(t, q - 1)}$.
* `Papers.arxiv_2103_16763.ExceptionalTriangle`: Hasse--Weil curve-genus bound
  $Z(f) < 1 + q + 2\sqrt{q}$ for the exceptional $4$-point triangle $P^{(4)}_4$ (`sec. 2`).
* `Papers.arxiv_2103_16763.PlanarFourMinDist`: minimum distances of $4$-point planar toric
  codes embedded in $\mathbb{R}^3$ (`sec. 2`, `eq:mindistP0`--`ineq:mindistP4`).
* `Papers.arxiv_2103_16763.Dim4MinDist`: minimum distance formula
  $d(C_{T(s, t)}) = (q - 1)^3 - (q - 1)^2$ for empty tetrahedra (`thm:mindist4`, `sec. 2.1`).
* `Papers.arxiv_2103_16763.Dim4Unimodular`: right-parameter classification (`thm:class1`) and
  unimodular $\mathrm{GL}(3, \mathbb{Z})$ equivalences on $T(s, t)$ (`sec. 3`).
* `Papers.arxiv_2103_16763.Dim4Classification`: sharp left-parameter classification
  (`thm:class2`), coprime corollary (`Corollary 3.3`), and $\mathbb{F}_{13}$ counterexample
  (`not_paper_thm_class2_zmod13`, Erratum 1).
* `Papers.arxiv_2103_16763.Dim5MinDist`: alternating affine dependence signatures
  (`tab:1width`, `tab:2width`) and minimum distances for $P^{(2,1)}(s, t)$, $P^{(2,2)}$, and
  $P^{(3,1)}$ (`thm:mindist5`, `eq:mindist21`--`ineq:mindist31`).
* `Papers.arxiv_2103_16763.Dim5Polytope32MinDist`: lower and upper minimum distance bounds for
  $P^{(3,2)}(s, t)$ (`thm:mindist5`, `ineq:mindist32down`--`ineq:mindist32up`).
* `Papers.arxiv_2103_16763.Dim5UnitsRat`: column-image cardinality invariant (`prop:521`) and
  rational Laurent units lemmas (`sec. 4.2`).
* `Papers.arxiv_2103_16763.Dim5Polytope21Class`: sharp fixed-$t$ classification of
  $P^{(2,1)}(s, t)$ (`sec. 4.2`, Proposition 2) and $\mathbb{F}_{13}$ counterexample
  (`not_paper_prop_522_zmod13`, Erratum 2).
* `Papers.arxiv_2103_16763.Dim5Polytope32Char`: nowhere-zero codeword monomial theorem and
  modulo-$(q - 1)$ character-relation invariant for $P^{(3,2)}(s, t)$.
* `Papers.arxiv_2103_16763.Dim5Polytope32Class`: unimodular $S_3 \times S_2$ symmetries,
  boundary torus inversion, sharp `iff` classification of $P^{(3,2)}(s, t)$ (`sec. 4.2`,
  Proposition 3), and counterexamples over $\mathbb{F}_{13}$ and $\mathbb{F}_8$ (Erratum 3).
* `Papers.arxiv_2103_16763.Dim5Classification`: sharp signature separation across all six pairs
  of distinct width-$1$ signatures (`sec. 4.2`, Proposition 4), together with the $q = 4$
  $(2, 1)$-vs-$(3, 1)$ counterexample (Erratum 4) and the universal $(s, t) = (1, q - 2)$
  $(2, 2)$-vs-$(3, 2)$ counterexample and characterization (Erratum 5).
-/

namespace Papers.arxiv_2103_16763

end Papers.arxiv_2103_16763
