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

public import Papers.arxiv_2110_07264.QuadTree3B
public import Papers.arxiv_2110_07264.SubTrees09
public import Papers.arxiv_2110_07264.SubTrees10
public import Papers.arxiv_2110_07264.SubTrees11

/-!
# Verification of 15-slice sum tree 3
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadTree3Expr`. -/
def quadTree3Expr : NatTree :=
  NatTree.merge 14
    (NatTree.merge 14
      (NatTree.merge 14 subTree45Val (NatTree.merge 14 subTree46Val subTree47Val))
      (NatTree.merge 14 (NatTree.merge 14 subTree48Val subTree49Val)
        (NatTree.merge 14 subTree50Val subTree51Val)))
    (NatTree.merge 14 (NatTree.merge 14 subTree52Val subTree53Val)
      (NatTree.merge 14 (NatTree.merge 14 subTree54Val subTree55Val)
        (NatTree.merge 14 (NatTree.merge 14 subTree56Val subTree57Val)
          (NatTree.merge 14 subTree58Val subTree59Val))))

theorem quadTree3_eq : quadTree3Expr = quadTree3Val := by decide

theorem quadTree3Expr_def :
    quadTree3Expr =
      NatTree.merge 14
        (NatTree.merge 14
          (NatTree.merge 14 subTree45Val (NatTree.merge 14 subTree46Val subTree47Val))
          (NatTree.merge 14 (NatTree.merge 14 subTree48Val subTree49Val)
            (NatTree.merge 14 subTree50Val subTree51Val)))
        (NatTree.merge 14 (NatTree.merge 14 subTree52Val subTree53Val)
          (NatTree.merge 14 (NatTree.merge 14 subTree54Val subTree55Val)
            (NatTree.merge 14 (NatTree.merge 14 subTree56Val subTree57Val)
              (NatTree.merge 14 subTree58Val subTree59Val)))) := rfl

end Papers.arxiv_2110_07264
