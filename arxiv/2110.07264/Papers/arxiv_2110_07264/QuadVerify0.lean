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

public import Papers.arxiv_2110_07264.QuadTree0B
public import Papers.arxiv_2110_07264.SubTrees00
public import Papers.arxiv_2110_07264.SubTrees01
public import Papers.arxiv_2110_07264.SubTrees02

/-!
# Verification of 15-slice sum tree 0
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadTree0Expr`. -/
def quadTree0Expr : NatTree :=
  NatTree.merge 14
    (NatTree.merge 14 (NatTree.merge 14 subTree0Val (NatTree.merge 14 subTree1Val subTree2Val))
      (NatTree.merge 14 (NatTree.merge 14 subTree3Val subTree4Val)
        (NatTree.merge 14 subTree5Val subTree6Val)))
    (NatTree.merge 14 (NatTree.merge 14 subTree7Val subTree8Val)
      (NatTree.merge 14 (NatTree.merge 14 subTree9Val subTree10Val)
        (NatTree.merge 14 (NatTree.merge 14 subTree11Val subTree12Val)
          (NatTree.merge 14 subTree13Val subTree14Val))))

theorem quadTree0_eq : quadTree0Expr = quadTree0Val := by decide

theorem quadTree0Expr_def :
    quadTree0Expr =
      NatTree.merge 14
        (NatTree.merge 14 (NatTree.merge 14 subTree0Val (NatTree.merge 14 subTree1Val subTree2Val))
          (NatTree.merge 14 (NatTree.merge 14 subTree3Val subTree4Val)
            (NatTree.merge 14 subTree5Val subTree6Val)))
        (NatTree.merge 14 (NatTree.merge 14 subTree7Val subTree8Val)
          (NatTree.merge 14 (NatTree.merge 14 subTree9Val subTree10Val)
            (NatTree.merge 14 (NatTree.merge 14 subTree11Val subTree12Val)
              (NatTree.merge 14 subTree13Val subTree14Val)))) := rfl

end Papers.arxiv_2110_07264
