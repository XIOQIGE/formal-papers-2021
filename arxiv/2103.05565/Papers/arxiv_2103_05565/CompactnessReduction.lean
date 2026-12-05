module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel McGinnis and Shira Zerbib, "Line transversals in families of connected sets in the plane",
arXiv:2103.05565 (2021-03-09), https://arxiv.org/abs/2103.05565. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2103_05565.Defs

/-!
# Compactness Reduction for Planar Line Piercing

Reduces `Papers.arxiv_2103_05565.IsPiercedByLines k F` for a family `F` of compact subsets of
`EuclideanSpace ℝ (Fin 2)` to finite subfamilies `G ⊆ F`, delegating to the canonical
compactness-reduction theorem `Convex.isPiercedByLines_of_forall_finset` in
`PaperLib.Geometry.Convex.Transversal.LinePiercing`.

## Main declarations

- `Papers.arxiv_2103_05565.isPiercedByLines_of_forall_finset`: compactness reduction from finite
  subfamilies to arbitrary families of compact sets in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `main.tex` (`arXiv:2103.05565`, 2021-03-09):
  - Section 2, paragraph 2 (citing Eckhoff 1993): compactness reduction allowing the assumption
    that each family $\mathcal{F}_j$ of compact sets is finite.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_05565

/-- Compactness reduction for planar line piercing: if every member of `F` is compact and every
finite subfamily `G ⊆ F` can be pierced by `k` affine lines, then all of `F` is pierced by `k`
affine lines. -/
theorem isPiercedByLines_of_forall_finset {k : ℕ}
    {F : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hF : ∀ S ∈ F, IsCompact S)
    (hfin : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ F →
        IsPiercedByLines k (G : Set (Set (EuclideanSpace ℝ (Fin 2))))) :
    IsPiercedByLines k F :=
  Convex.isPiercedByLines_of_forall_finset hF hfin

end Papers.arxiv_2103_05565
