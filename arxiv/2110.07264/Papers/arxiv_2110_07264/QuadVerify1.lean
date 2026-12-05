module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.QuadTree1B
public import Papers.arxiv_2110_07264.SubTrees03
public import Papers.arxiv_2110_07264.SubTrees04
public import Papers.arxiv_2110_07264.SubTrees05

/-!
# Verification of 15-slice sum tree 1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadTree1Expr`. -/
def quadTree1Expr : NatTree :=
  NatTree.merge 14
    (NatTree.merge 14
      (NatTree.merge 14 subTree15Val (NatTree.merge 14 subTree16Val subTree17Val))
      (NatTree.merge 14 (NatTree.merge 14 subTree18Val subTree19Val)
        (NatTree.merge 14 subTree20Val subTree21Val)))
    (NatTree.merge 14 (NatTree.merge 14 subTree22Val subTree23Val)
      (NatTree.merge 14 (NatTree.merge 14 subTree24Val subTree25Val)
        (NatTree.merge 14 (NatTree.merge 14 subTree26Val subTree27Val)
          (NatTree.merge 14 subTree28Val subTree29Val))))

theorem quadTree1_eq : quadTree1Expr = quadTree1Val := by decide

theorem quadTree1Expr_def :
    quadTree1Expr =
      NatTree.merge 14
        (NatTree.merge 14
          (NatTree.merge 14 subTree15Val (NatTree.merge 14 subTree16Val subTree17Val))
          (NatTree.merge 14 (NatTree.merge 14 subTree18Val subTree19Val)
            (NatTree.merge 14 subTree20Val subTree21Val)))
        (NatTree.merge 14 (NatTree.merge 14 subTree22Val subTree23Val)
          (NatTree.merge 14 (NatTree.merge 14 subTree24Val subTree25Val)
            (NatTree.merge 14 (NatTree.merge 14 subTree26Val subTree27Val)
              (NatTree.merge 14 subTree28Val subTree29Val)))) := rfl

end Papers.arxiv_2110_07264
