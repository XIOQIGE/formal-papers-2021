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

public import Papers.arxiv_2110_07264.MergedTree00
public import Papers.arxiv_2110_07264.MergedTree01
public import Papers.arxiv_2110_07264.MergedTree10
public import Papers.arxiv_2110_07264.MergedTree11
public import Papers.arxiv_2110_07264.QuadVerify0
public import Papers.arxiv_2110_07264.QuadVerify1
public import Papers.arxiv_2110_07264.QuadVerify2
public import Papers.arxiv_2110_07264.QuadVerify3

/-!
# Verification that the 4 quadrant sums merge to `mergedIncomingVal`
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `mergedIncomingVal`. -/
def mergedIncomingVal : NatTree :=
  .node (.node mergedTree00 mergedTree01) (.node mergedTree10 mergedTree11)

/-- Certificate definition `mergedQuadExpr`. -/
def mergedQuadExpr : NatTree :=
  NatTree.merge 14 (NatTree.merge 14 quadTree0Val quadTree1Val)
    (NatTree.merge 14 quadTree2Val quadTree3Val)

theorem mergedSub_eq_0 :
    NatTree.merge 11 (NatTree.merge 11 quadSub0_0 quadSub1_0)
      (NatTree.merge 11 quadSub2_0 quadSub3_0) =
    .node (.node mergedSub00_0 mergedSub00_1) (.node mergedSub00_2 mergedSub00_3) := by decide

theorem mergedSub_eq_1 :
    NatTree.merge 11 (NatTree.merge 11 quadSub0_1 quadSub1_1)
      (NatTree.merge 11 quadSub2_1 quadSub3_1) =
    .node (.node mergedSub00_4 mergedSub00_5) (.node mergedSub00_6 mergedSub00_7) := by decide

theorem mergedSub_eq_2 :
    NatTree.merge 11 (NatTree.merge 11 quadSub0_2 quadSub1_2)
      (NatTree.merge 11 quadSub2_2 quadSub3_2) =
    .node (.node mergedSub01_0 mergedSub01_1) (.node mergedSub01_2 mergedSub01_3) := by decide

theorem mergedSub_eq_3 :
    NatTree.merge 11 (NatTree.merge 11 quadSub0_3 quadSub1_3)
      (NatTree.merge 11 quadSub2_3 quadSub3_3) =
    .node (.node mergedSub01_4 mergedSub01_5) (.node mergedSub01_6 mergedSub01_7) := by decide

theorem mergedSub_eq_4 :
    NatTree.merge 11 (NatTree.merge 11 quadSub0_4 quadSub1_4)
      (NatTree.merge 11 quadSub2_4 quadSub3_4) =
    .node (.node mergedSub10_0 mergedSub10_1) (.node mergedSub10_2 mergedSub10_3) := by decide

theorem mergedSub_eq_5 :
    NatTree.merge 11 (NatTree.merge 11 quadSub0_5 quadSub1_5)
      (NatTree.merge 11 quadSub2_5 quadSub3_5) =
    .node (.node mergedSub10_4 mergedSub10_5) (.node mergedSub10_6 mergedSub10_7) := by decide

theorem mergedSub_eq_6 :
    NatTree.merge 11 (NatTree.merge 11 quadSub0_6 quadSub1_6)
      (NatTree.merge 11 quadSub2_6 quadSub3_6) =
    .node (.node mergedSub11_0 mergedSub11_1) (.node mergedSub11_2 mergedSub11_3) := by decide

theorem mergedSub_eq_7 :
    NatTree.merge 11 (NatTree.merge 11 quadSub0_7 quadSub1_7)
      (NatTree.merge 11 quadSub2_7 quadSub3_7) =
    .node (.node mergedSub11_4 mergedSub11_5) (.node mergedSub11_6 mergedSub11_7) := by decide

theorem mergedQuadExpr_def :
    mergedQuadExpr =
      NatTree.merge 14 (NatTree.merge 14 quadTree0Val quadTree1Val)
        (NatTree.merge 14 quadTree2Val quadTree3Val) := rfl

theorem mergedIncomingVal_def :
    mergedIncomingVal =
      .node (.node mergedTree00 mergedTree01) (.node mergedTree10 mergedTree11) := rfl

theorem mergedQuad_eq : mergedQuadExpr = mergedIncomingVal := by
  simp only [mergedQuadExpr_def, quadTree0Val_def, quadTree1Val_def, quadTree2Val_def,
    quadTree3Val_def, mergedIncomingVal_def, mergedTree00_def, mergedTree01_def,
    mergedTree10_def, mergedTree11_def, NatTree.merge_def.2.2.2]
  rw [mergedSub_eq_0, mergedSub_eq_1, mergedSub_eq_2, mergedSub_eq_3,
    mergedSub_eq_4, mergedSub_eq_5, mergedSub_eq_6, mergedSub_eq_7]

end Papers.arxiv_2110_07264
