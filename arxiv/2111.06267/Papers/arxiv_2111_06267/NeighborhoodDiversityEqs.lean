module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.NeighborhoodDiversity

/-!
# Equation Lemmas for Neighborhood Diversity Helpers

Public equation lemmas for `classMinThrList` and `classAlphaList` exported outside
`NeighborhoodDiversity.lean`.
-/

public section

namespace Papers.arxiv_2111_06267

/-- Equation lemma for `classMinThrList`. -/
theorem classMinThrList_def (x : HarmlessSetInstance) (C : List ℕ) :
    classMinThrList x C =
      ((List.range (x.graph.distinctVertices.length + 1)).find? fun thr =>
        C.any fun u => decide (tCap x u = thr)).getD 0 := rfl

/-- Equation lemma for `classAlphaList`. -/
theorem classAlphaList_def (x : HarmlessSetInstance) (C : List ℕ) :
    classAlphaList x C =
      (C.filter fun u => decide (tCap x u = classMinThrList x C)).length := rfl

end Papers.arxiv_2111_06267
