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

public import Papers.arxiv_2110_07264.QuadTree2B
public import Papers.arxiv_2110_07264.SubTrees06
public import Papers.arxiv_2110_07264.SubTrees07
public import Papers.arxiv_2110_07264.SubTrees08

/-!
# Verification of 15-slice sum tree 2
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadTree2Expr`. -/
def quadTree2Expr : NatTree :=
  NatTree.merge 14
    (NatTree.merge 14
      (NatTree.merge 14 subTree30Val (NatTree.merge 14 subTree31Val subTree32Val))
      (NatTree.merge 14 (NatTree.merge 14 subTree33Val subTree34Val)
        (NatTree.merge 14 subTree35Val subTree36Val)))
    (NatTree.merge 14 (NatTree.merge 14 subTree37Val subTree38Val)
      (NatTree.merge 14 (NatTree.merge 14 subTree39Val subTree40Val)
        (NatTree.merge 14 (NatTree.merge 14 subTree41Val subTree42Val)
          (NatTree.merge 14 subTree43Val subTree44Val))))

theorem quadTree2_eq : quadTree2Expr = quadTree2Val := by decide

theorem quadTree2Expr_def :
    quadTree2Expr =
      NatTree.merge 14
        (NatTree.merge 14
          (NatTree.merge 14 subTree30Val (NatTree.merge 14 subTree31Val subTree32Val))
          (NatTree.merge 14 (NatTree.merge 14 subTree33Val subTree34Val)
            (NatTree.merge 14 subTree35Val subTree36Val)))
        (NatTree.merge 14 (NatTree.merge 14 subTree37Val subTree38Val)
          (NatTree.merge 14 (NatTree.merge 14 subTree39Val subTree40Val)
            (NatTree.merge 14 (NatTree.merge 14 subTree41Val subTree42Val)
              (NatTree.merge 14 subTree43Val subTree44Val)))) := rfl

end Papers.arxiv_2110_07264
