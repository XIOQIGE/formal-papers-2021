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

public import Papers.arxiv_2105_06128.BernsteinCenter.CompletedCenterAlgebra
public import Papers.arxiv_2105_06128.BernsteinCenter.CenterAction

/-!
# Completed Center Algebra and the Bernstein Center Homomorphism

This module re-exports the formalization of the second half of Section 3 and the restriction lemma
in Section 6 of Ardakov and Schneider, *The Bernstein center in natural characteristic*
(`arXiv:2105.06128`), proved unconditionally in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».CompactOpenSubgroup`: the poset and inf-semilattice `Op_c(G)` of
  compact open subgroups of a topological group `G`.
* `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebra`: the completed group algebra
  `k̂[Z] = lim_{Z' ∈ Op_c(Z)} k[Z / Z']` of a commutative topological group `Z`.
* `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebra_decomp_equiv`,
  `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebra_decomp_tensorEquiv`,
  `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebraLocalFieldUnitsEquiv`: explicit
  descriptions for `Z = A × Z₀` and `Z = Fˣ` over a nonarchimedean local field `F`.
* `Papers.«arxiv-2105.06128».phiObj`, `Papers.«arxiv-2105.06128».phiAlgHom`,
  `Papers.«arxiv-2105.06128».phiBiRegularAlgHom`: natural action of `k̂[Z(G)]` on smooth
  representations and injective `k`-algebra homomorphism `Φ : k̂[Z(G)] → 𝔷(G)`.
* `Papers.«arxiv-2105.06128».phiCommAlgEquiv`, `Papers.«arxiv-2105.06128».phiCommEndEquiv`,
  `Papers.«arxiv-2105.06128».centerToBernsteinCenterAlgHom`: calculation of `𝔷(Z)` for commutative
  locally profinite groups `Z` and injective map `𝔷(Z(G)) → 𝔷(G)`.
* `Papers.«arxiv-2105.06128».resClosedSubgroup`, `Papers.«arxiv-2105.06128».resCenter`,
  `Papers.«arxiv-2105.06128».resCenter_phiObj`: surjective restriction
  `Res^G_Z : C_c^∞(G, k) → C_c^∞(Z(G), k)` and its `k̂[Z(G)]`-equivariance.

## Source correspondence

* `main.tex`:
  * Section 2: `CompactOpenSubgroup` (`Op_c(G)`).
  * Section 3 (lines 142–215): `completedAbelianGroupAlgebra`, `rem:hkZdesc`, local field `Fˣ`
    example, `lem:k[[ZG]]action`, `lem:PhiMap`, `prop:Phi_C`, `prop:commutative`, `cor:Z-G`.
  * Section 6 (lines 609–610): `resClosedSubgroup_surjective`, `resCenter_surjective`,
    `resCenter_phiObj` (`lem:ResSurj`).

-/
