module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08943.UpperBounds

import Papers.arxiv_2110_08943.TransferAutomaton

/-!
# Exact `2`-Limited Broadcast Domination on Three-, Four-, and Five-Row Tori and Cylinders

Exact $2$-limited broadcast domination numbers on the torus graphs $C_3 \mathbin{\square} C_n$
($n \ge 3$), $C_4 \mathbin{\square} C_n$ ($n \ge 4$), and $C_5 \mathbin{\square} C_n$ ($n \ge 5$),
together with the induced exact formulas and sharp two-value bounds on the cylinder graphs
$P_m \mathbin{\square} C_3$, $P_m \mathbin{\square} C_4$, and $P_m \mathbin{\square} C_5$
($m \ge 3$) from `arXiv:2110.08943`, proved under standard
Lean axioms inside `namespace Papers.arxiv_2110_08943`.

Each torus lower bound is established for all $n \ge 1$ via a finite decision-trie potential or
modular slack-congruence certificate verified by `TransferAutomaton.lean` and combined with the
constructive upper bounds from `UpperBounds.lean`.

## Main declarations

- **$C_3 \mathbin{\square} C_n$ and $P_m \mathbin{\square} C_3$**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_three`.
- **$C_4 \mathbin{\square} C_n$ and $P_m \mathbin{\square} C_4$**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_four_boxProd_cycleGraph`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_bounds`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_of_mod`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_eq_or`.
- **$C_5 \mathbin{\square} C_n$ and $P_m \mathbin{\square} C_5$**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_five_boxProd_cycleGraph`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_five_bounds`.
- **Concrete evaluations**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_three_boxProd_seventeen`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_four_boxProd_nineteen`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_five_boxProd_nineteen`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943`,
``):
- ``, ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_three_boxProd_seventeen`.
- ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_three`.
- ``, ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_four_boxProd_cycleGraph`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_four_boxProd_nineteen`.
- ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_bounds`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_of_mod`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_eq_or`.
- ``, ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_five_boxProd_cycleGraph`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_five_boxProd_nineteen`.
- ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_five_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 0. Shared Certificate Constructors and Five-Row Masks -/

private def lf (p1 p2 u2 u1 : Mask6) (phi lvl th : Nat) : StateTrie :=
  .leaf ⟨⟨p1, p2, u2, u1⟩, phi, lvl, th⟩

private def br (bit : Nat) (l r : StateTrie) : StateTrie := .branch bit l r

private def cycleAdjBool (m i j : Nat) : Bool :=
  Nat.blt i m && Nat.blt j m && (((i + 1) % m == j) || ((j + 1) % m == i))

private def m00 : Mask6 := ⟨false, false, false, false, false, false⟩
private def m01 : Mask6 := ⟨true, false, false, false, false, false⟩
private def m02 : Mask6 := ⟨false, true, false, false, false, false⟩
private def m03 : Mask6 := ⟨true, true, false, false, false, false⟩
private def m04 : Mask6 := ⟨false, false, true, false, false, false⟩
private def m05 : Mask6 := ⟨true, false, true, false, false, false⟩
private def m06 : Mask6 := ⟨false, true, true, false, false, false⟩
private def m07 : Mask6 := ⟨true, true, true, false, false, false⟩
private def m08 : Mask6 := ⟨false, false, false, true, false, false⟩
private def m09 : Mask6 := ⟨true, false, false, true, false, false⟩
private def m10 : Mask6 := ⟨false, true, false, true, false, false⟩
private def m11 : Mask6 := ⟨true, true, false, true, false, false⟩
private def m12 : Mask6 := ⟨false, false, true, true, false, false⟩
private def m13 : Mask6 := ⟨true, false, true, true, false, false⟩
private def m14 : Mask6 := ⟨false, true, true, true, false, false⟩
private def m15 : Mask6 := ⟨true, true, true, true, false, false⟩
private def m16 : Mask6 := ⟨false, false, false, false, true, false⟩
private def m17 : Mask6 := ⟨true, false, false, false, true, false⟩
private def m18 : Mask6 := ⟨false, true, false, false, true, false⟩
private def m19 : Mask6 := ⟨true, true, false, false, true, false⟩
private def m20 : Mask6 := ⟨false, false, true, false, true, false⟩
private def m21 : Mask6 := ⟨true, false, true, false, true, false⟩
private def m22 : Mask6 := ⟨false, true, true, false, true, false⟩
private def m23 : Mask6 := ⟨true, true, true, false, true, false⟩
private def m24 : Mask6 := ⟨false, false, false, true, true, false⟩
private def m25 : Mask6 := ⟨true, false, false, true, true, false⟩
private def m26 : Mask6 := ⟨false, true, false, true, true, false⟩
private def m27 : Mask6 := ⟨true, true, false, true, true, false⟩
private def m28 : Mask6 := ⟨false, false, true, true, true, false⟩
private def m29 : Mask6 := ⟨true, false, true, true, true, false⟩
private def m30 : Mask6 := ⟨false, true, true, true, true, false⟩
private def m31 : Mask6 := ⟨true, true, true, true, true, false⟩

/-! ### 1. Exact Values for $C_3 \mathbin{\square} C_n$ and $P_m \mathbin{\square} C_3$ -/

private def c3Perms : List Perm6 :=
  [⟨0, 2, 1, 3, 4, 5⟩, ⟨1, 0, 2, 3, 4, 5⟩, ⟨1, 2, 0, 3, 4, 5⟩, ⟨2, 0, 1, 3, 4, 5⟩,
   ⟨2, 1, 0, 3, 4, 5⟩]

private def c3Moves : List ColMove :=
  [⟨m00, m00, m00, 0⟩, ⟨m07, m04, m00, 1⟩, ⟨m07, m07, m04, 2⟩, ⟨m07, m02, m00, 1⟩,
   ⟨m07, m07, m02, 2⟩, ⟨m07, m07, m06, 4⟩, ⟨m07, m01, m00, 1⟩, ⟨m07, m07, m01, 2⟩,
   ⟨m07, m07, m05, 4⟩, ⟨m07, m07, m03, 4⟩, ⟨m07, m07, m07, 6⟩]

private lemma c3_adj_ok : checkAdjMatch (cycleGraph 3) (cycleAdjBool 3) = true := by decide
private lemma c3_p0 : checkParetoCoversAllCols 3 (cycleAdjBool 3) c3Moves 0 = true := by decide
private lemma c3_p1 : checkParetoCoversAllCols 3 (cycleAdjBool 3) c3Moves 1 = true := by decide
private lemma c3_p2 : checkParetoCoversAllCols 3 (cycleAdjBool 3) c3Moves 2 = true := by decide
private lemma c3_grp_ok : checkGroupAndMoves 3 c3Perms c3Moves = true := by decide

private def c3Trie : StateTrie :=
  br 2
    (br 14
      (br 19
        (br 20 (lf m00 m00 m00 m00 4 0 0) (lf m00 m00 m00 m04 4 0 0))
        (br 18 (lf m00 m00 m00 m06 2 0 0) (lf m00 m00 m00 m07 2 0 0)))
      (br 12
        (br 13 (lf m00 m00 m04 m07 2 0 0) (lf m00 m00 m06 m07 0 0 0))
        (lf m00 m00 m07 m07 0 0 0)))
    (br 0
      (br 13
        (br 1 (lf m04 m00 m00 m00 4 0 0) (lf m06 m00 m00 m00 6 0 0))
        (br 12 (lf m04 m00 m02 m00 3 0 0) (lf m04 m00 m03 m00 3 0 0)))
      (br 7
        (br 8 (lf m07 m00 m00 m00 6 0 0) (lf m07 m04 m00 m00 6 0 0))
        (br 6 (lf m07 m06 m00 m00 8 0 0) (lf m07 m07 m00 m00 8 0 0))))

private lemma c3_trans_ok :
    c3Trie.all (checkAutoTransPure 3 3 2 c3Perms c3Moves c3Trie) = true := by decide
private lemma c3_root_ok : checkAutoRoot 3 c3Perms c3Trie = true := by decide

private lemma c3_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 * n + 2) / 3 ≤ (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2 := by
  have h := automaton_cost_mul_ge (by decide) (by decide) hn c3_adj_ok
    (forall_checkParetoCoversAllCols c3_p0 c3_p1 c3_p2) c3_grp_ok c3_root_ok c3_trans_ok
  omega

/-- For every `3 ≤ n`, the `2`-limited broadcast domination number of
`cycleGraph 3 □ cycleGraph n` equals `⌈2n / 3⌉ = (2 * n + 2) / 3`. -/
theorem limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2 = (2 * n + 2) / 3 :=
  le_antisymm (limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph_le hn)
    (c3_lower_bound (by omega))

/-- For every `3 ≤ m`, the `2`-limited broadcast domination number of
`pathGraph m □ cycleGraph 3` equals `⌈2m / 3⌉ = (2 * m + 2) / 3`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_three {m : ℕ} (hm : 3 ≤ m) :
    (pathGraph m □ cycleGraph 3).limitedBroadcastDomNum 2 = (2 * m + 2) / 3 := by
  refine le_antisymm (limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_three_le hm) ?_
  calc (2 * m + 2) / 3
      = (cycleGraph 3 □ cycleGraph m).limitedBroadcastDomNum 2 :=
        (limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph hm).symm
    _ = (cycleGraph m □ cycleGraph 3).limitedBroadcastDomNum 2 :=
        limitedBroadcastDomNum_boxProd_comm (cycleGraph 3) (cycleGraph m) 2
    _ ≤ (pathGraph m □ cycleGraph 3).limitedBroadcastDomNum 2 :=
        limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_left m (cycleGraph 3) 2

/-! ### 2. Exact Values and Bounds for Four-Row Tori and Cylinders -/

private def c4Perms : List Perm6 :=
  []

private def c4Moves : List ColMove :=
  [⟨m00, m00, m00, 0⟩, ⟨m13, m08, m00, 1⟩, ⟨m15, m13, m08, 2⟩, ⟨m14, m04, m00, 1⟩,
   ⟨m15, m14, m04, 2⟩, ⟨m15, m15, m12, 4⟩, ⟨m07, m02, m00, 1⟩, ⟨m15, m15, m08, 3⟩,
   ⟨m15, m07, m02, 2⟩, ⟨m15, m15, m02, 3⟩, ⟨m15, m15, m10, 4⟩, ⟨m15, m15, m06, 4⟩,
   ⟨m15, m15, m14, 6⟩, ⟨m11, m01, m00, 1⟩, ⟨m15, m15, m04, 3⟩, ⟨m15, m11, m01, 2⟩,
   ⟨m15, m15, m09, 4⟩, ⟨m15, m15, m01, 3⟩, ⟨m15, m15, m05, 4⟩, ⟨m15, m15, m13, 6⟩,
   ⟨m15, m15, m03, 4⟩, ⟨m15, m15, m11, 6⟩, ⟨m15, m15, m07, 6⟩, ⟨m15, m15, m15, 8⟩]

private lemma c4_adj_ok : checkAdjMatch (cycleGraph 4) (cycleAdjBool 4) = true := by decide
private lemma c4_p0 : checkParetoCoversAllCols 4 (cycleAdjBool 4) c4Moves 0 = true := by decide
private lemma c4_p1 : checkParetoCoversAllCols 4 (cycleAdjBool 4) c4Moves 1 = true := by decide
private lemma c4_p2 : checkParetoCoversAllCols 4 (cycleAdjBool 4) c4Moves 2 = true := by decide
private lemma c4_grp_ok : checkGroupAndMoves 4 c4Perms c4Moves = true := by decide

private def c4Sub0 : StateTrie :=
  br 1
    (br 3
      (br 19
        (br 20
          (br 2
            (br 21 (lf m00 m00 m00 m00 4 44 0) (lf m00 m00 m00 m08 4 84 0))
            (lf m04 m00 m00 m00 6 39 2))
          (br 21 (lf m00 m00 m00 m04 4 80 0) (lf m00 m00 m00 m12 4 76 0)))
        (br 20
          (br 21 (lf m00 m00 m00 m02 4 72 0) (lf m00 m00 m00 m10 4 68 0))
          (br 14
            (br 21 (lf m00 m00 m00 m06 4 64 0) (lf m00 m00 m00 m14 4 39 0))
            (lf m00 m00 m04 m14 3 39 2))))
      (br 12
        (br 13
          (br 19
            (br 2 (lf m08 m00 m00 m00 6 20 2) (lf m12 m00 m00 m00 6 49 0))
            (br 14 (lf m08 m00 m00 m02 5 20 4) (lf m08 m00 m04 m02 5 36 0)))
          (br 14 (lf m08 m00 m02 m02 5 9 0) (lf m08 m00 m06 m02 5 33 0)))
        (br 13
          (br 14 (lf m08 m00 m01 m02 5 29 0) (lf m08 m00 m05 m02 5 12 0))
          (br 14 (lf m08 m00 m03 m02 5 26 0) (lf m08 m00 m07 m02 3 1 0)))))
    (br 21
      (br 2
        (br 3 (lf m02 m00 m00 m00 6 20 5) (lf m10 m00 m00 m00 6 53 0))
        (br 8
          (br 3 (lf m06 m00 m00 m00 6 57 0) (lf m14 m00 m00 m00 6 61 0))
          (br 12 (lf m14 m04 m00 m00 7 39 3) (lf m14 m04 m01 m00 6 4 0))))
      (br 12
        (br 14
          (br 15 (lf m02 m00 m00 m08 5 20 1) (lf m02 m00 m08 m08 5 17 0))
          (br 15 (lf m02 m00 m04 m08 5 37 0) (lf m02 m00 m12 m08 5 35 0)))
        (br 14
          (br 15 (lf m02 m00 m01 m08 5 31 0) (lf m02 m00 m09 m08 5 27 0))
          (br 15 (lf m02 m00 m05 m08 5 8 0) (lf m02 m00 m13 m08 3 5 0)))))

private def c4Sub1 : StateTrie :=
  br 12
    (br 19
      (br 2
        (br 20
          (br 21 (lf m00 m00 m00 m01 4 60 0) (lf m00 m00 m00 m09 4 56 0))
          (br 15
            (br 21 (lf m00 m00 m00 m05 4 52 0) (lf m00 m00 m00 m13 4 20 0))
            (lf m00 m00 m08 m13 3 20 2)))
        (br 13
          (br 15 (lf m04 m00 m00 m01 5 39 4) (lf m04 m00 m08 m01 5 16 0))
          (br 15 (lf m04 m00 m02 m01 5 10 0) (lf m04 m00 m10 m01 5 34 0))))
      (br 13
        (br 14
          (br 20
            (br 21 (lf m00 m00 m00 m03 4 48 0) (lf m00 m00 m00 m11 4 39 3))
            (br 15
              (br 21 (lf m00 m00 m00 m07 4 20 3) (lf m00 m00 m00 m15 2 43 0))
              (lf m00 m00 m08 m15 2 83 0)))
          (br 15 (lf m00 m00 m04 m15 2 79 0) (lf m00 m00 m12 m15 2 75 0)))
        (br 14
          (br 15
            (br 21 (lf m00 m00 m02 m07 3 20 5) (lf m00 m00 m02 m15 2 71 0))
            (lf m00 m00 m10 m15 2 67 0))
          (br 15 (lf m00 m00 m06 m15 2 63 0) (lf m00 m00 m14 m15 2 32 0)))))
    (br 13
      (br 15
        (br 20
          (br 2 (lf m00 m00 m01 m11 3 39 5) (lf m04 m00 m01 m01 5 30 0))
          (br 14 (lf m00 m00 m01 m15 2 59 0) (lf m00 m00 m05 m15 2 51 0)))
        (br 2
          (br 14 (lf m00 m00 m09 m15 2 55 0) (lf m00 m00 m13 m15 2 11 0))
          (lf m04 m00 m09 m01 5 13 0)))
      (br 15
        (br 2
          (br 14 (lf m00 m00 m03 m15 2 47 0) (lf m00 m00 m07 m15 2 6 0))
          (lf m04 m00 m03 m01 5 7 0))
        (br 2
          (br 14 (lf m00 m00 m11 m15 2 25 0) (lf m00 m00 m15 m15 0 0 0))
          (lf m04 m00 m11 m01 3 3 0))))

private def c4Sub2 : StateTrie :=
  br 1
    (br 20
      (br 2
        (br 3 (lf m01 m00 m00 m00 6 39 5) (lf m09 m00 m00 m00 6 65 0))
        (br 9
          (br 3 (lf m05 m00 m00 m00 6 69 0) (lf m13 m00 m00 m00 6 73 0))
          (br 13 (lf m13 m08 m00 m00 7 20 3) (lf m13 m08 m02 m00 6 2 0))))
      (br 13
        (br 14
          (br 15 (lf m01 m00 m00 m04 5 39 1) (lf m01 m00 m08 m04 5 18 0))
          (br 15 (lf m01 m00 m04 m04 5 38 0) (lf m01 m00 m12 m04 5 14 0)))
        (br 14
          (br 15 (lf m01 m00 m02 m04 5 15 0) (lf m01 m00 m10 m04 5 28 0))
          (br 15 (lf m01 m00 m06 m04 5 19 0) (lf m01 m00 m14 m04 3 24 0)))))
    (br 6
      (br 7
        (br 2
          (br 3 (lf m03 m00 m00 m00 6 77 0) (lf m11 m00 m00 m00 6 81 0))
          (br 8
            (br 3
              (lf m07 m00 m00 m00 6 85 0)
              (br 9 (lf m15 m00 m00 m00 6 45 0) (lf m15 m08 m00 m00 8 21 0)))
            (br 9 (lf m15 m04 m00 m00 8 40 0) (lf m15 m12 m00 m00 8 50 0))))
        (br 3
          (br 15 (lf m07 m02 m00 m00 7 20 0) (lf m07 m02 m08 m00 6 22 0))
          (br 8
            (br 9 (lf m15 m02 m00 m00 8 23 0) (lf m15 m10 m00 m00 8 54 0))
            (br 9 (lf m15 m06 m00 m00 8 58 0) (lf m15 m14 m00 m00 8 62 0)))))
      (br 7
        (br 2
          (br 14 (lf m11 m01 m00 m00 7 39 0) (lf m11 m01 m04 m00 6 41 0))
          (br 8
            (br 9 (lf m15 m01 m00 m00 8 42 0) (lf m15 m09 m00 m00 8 66 0))
            (br 9 (lf m15 m05 m00 m00 8 70 0) (lf m15 m13 m00 m00 8 74 0))))
        (br 8
          (br 9 (lf m15 m03 m00 m00 8 78 0) (lf m15 m11 m00 m00 8 82 0))
          (br 9 (lf m15 m07 m00 m00 8 86 0) (lf m15 m15 m00 m00 8 46 0)))))

private def c4Trie : StateTrie :=
  .branch 0 (.branch 18 c4Sub0 c4Sub1) c4Sub2

private lemma c4_trans_0 :
    c4Sub0.all (checkAutoTrans 4 3 2 1 6 2 c4Perms c4Moves c4Trie) = true := by decide
private lemma c4_trans_1 :
    c4Sub1.all (checkAutoTrans 4 3 2 1 6 2 c4Perms c4Moves c4Trie) = true := by decide
private lemma c4_trans_2 :
    c4Sub2.all (checkAutoTrans 4 3 2 1 6 2 c4Perms c4Moves c4Trie) = true := by decide
private lemma c4_trans_ok :
    c4Trie.all (checkAutoTrans 4 3 2 1 6 2 c4Perms c4Moves c4Trie) = true :=
  StateTrie.all_branch_of_eq_true
    (StateTrie.all_branch_of_eq_true c4_trans_0 c4_trans_1)
    c4_trans_2
private lemma c4_root_ok : checkAutoRoot 4 c4Perms c4Trie = true := by decide

private lemma c4_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    4 * (n / 6) + cycleFourRes (n % 6) ≤
      (cycleGraph 4 □ cycleGraph n).limitedBroadcastDomNum 2 := by
  obtain ⟨c, sl, hc, h3c, hmod⟩ :=
    exists_automaton_slack_congr (by decide) (by decide) hn (by decide) c4_adj_ok
      (forall_checkParetoCoversAllCols c4_p0 c4_p1 c4_p2) c4_grp_ok c4_root_ok c4_trans_ok
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h
  · rw [h, cycleFourRes_zero]; omega
  · rw [h, cycleFourRes_one]
    by_contra hlt
    have h6 := hmod (by omega); omega
  · rw [h, cycleFourRes_two]; omega
  · rw [h, cycleFourRes_three]
    by_contra hlt
    have h6 := hmod (by omega); omega
  · rw [h, cycleFourRes_four]; omega
  · rw [h, cycleFourRes_five]; omega

/-- For every `4 ≤ n`, the `2`-limited broadcast domination number of
`cycleGraph 4 □ cycleGraph n` equals `4 * (n / 6) + cycleFourRes (n % 6)`. -/
theorem limitedBroadcastDomNum_cycleGraph_four_boxProd_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph 4 □ cycleGraph n).limitedBroadcastDomNum 2 =
      4 * (n / 6) + cycleFourRes (n % 6) :=
  le_antisymm (limitedBroadcastDomNum_cycleGraph_four_boxProd_cycleGraph_le hn)
    (c4_lower_bound (by omega))

/-- Lower and upper bounds on `(pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2`
for every `3 ≤ m`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_bounds {m : ℕ} (hm : 3 ≤ m) :
    4 * (m / 6) + cycleFourRes (m % 6) ≤ (pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2 ∧
      (pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2 ≤
        4 * (m / 6) + pathCycleFourUpperRes (m % 6) :=
  ⟨(c4_lower_bound (by omega)).trans
      ((limitedBroadcastDomNum_boxProd_comm (cycleGraph 4) (cycleGraph m) 2).trans_le
        (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_left m (cycleGraph 4) 2)),
    limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_le hm⟩

/-- Exact value of `(pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2` for `3 ≤ m` when
`m % 6 ∈ {1, 2, 3, 5}`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_of_mod {m : ℕ} (hm : 3 ≤ m)
    (hmod : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 5) :
    (pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2 =
      4 * (m / 6) + cycleFourRes (m % 6) := by
  obtain ⟨hlo, hhi⟩ := limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_bounds hm
  rcases hmod with h | h | h | h <;> simp only [h, cycleFourRes_one, cycleFourRes_two,
    cycleFourRes_three, cycleFourRes_five, pathCycleFourUpperRes_one, pathCycleFourUpperRes_two,
    pathCycleFourUpperRes_three, pathCycleFourUpperRes_five] at hlo hhi ⊢ <;> omega

/-- Two-value characterization of `(pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2` for
`3 ≤ m` when `m % 6 ∈ {0, 4}`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_eq_or {m : ℕ} (hm : 3 ≤ m)
    (hmod : m % 6 = 0 ∨ m % 6 = 4) :
    (pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2 =
        4 * (m / 6) + cycleFourRes (m % 6) ∨
      (pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2 =
        4 * (m / 6) + cycleFourRes (m % 6) + 1 := by
  obtain ⟨hlo, hhi⟩ := limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_bounds hm
  rcases hmod with h | h <;> simp only [h, cycleFourRes_zero, cycleFourRes_four,
    pathCycleFourUpperRes_zero, pathCycleFourUpperRes_four] at hlo hhi ⊢ <;> omega

/-! ### 3. Exact Values and Bounds for Five-Row Tori and Cylinders -/

private def c5Perms : List Perm6 :=
  [⟨0, 4, 3, 2, 1, 5⟩, ⟨1, 0, 4, 3, 2, 5⟩, ⟨1, 2, 3, 4, 0, 5⟩, ⟨2, 1, 0, 4, 3, 5⟩,
   ⟨2, 3, 4, 0, 1, 5⟩, ⟨3, 2, 1, 0, 4, 5⟩, ⟨3, 4, 0, 1, 2, 5⟩, ⟨4, 0, 1, 2, 3, 5⟩,
   ⟨4, 3, 2, 1, 0, 5⟩]

private def c5Moves : List ColMove :=
  [⟨m00, m00, m00, 0⟩, ⟨m25, m16, m00, 1⟩, ⟨m31, m25, m16, 2⟩, ⟨m28, m08, m00, 1⟩,
   ⟨m31, m28, m08, 2⟩, ⟨m31, m29, m24, 4⟩, ⟨m14, m04, m00, 1⟩, ⟨m31, m29, m16, 3⟩,
   ⟨m31, m14, m04, 2⟩, ⟨m31, m30, m04, 3⟩, ⟨m31, m31, m20, 4⟩, ⟨m31, m30, m12, 4⟩,
   ⟨m31, m31, m28, 6⟩, ⟨m07, m02, m00, 1⟩, ⟨m31, m27, m16, 3⟩, ⟨m31, m30, m08, 3⟩,
   ⟨m31, m31, m24, 5⟩, ⟨m31, m07, m02, 2⟩, ⟨m31, m23, m02, 3⟩, ⟨m31, m31, m18, 4⟩,
   ⟨m31, m15, m02, 3⟩, ⟨m31, m31, m10, 4⟩, ⟨m31, m31, m26, 6⟩, ⟨m31, m15, m06, 4⟩,
   ⟨m31, m31, m06, 5⟩, ⟨m31, m31, m22, 6⟩, ⟨m31, m31, m14, 6⟩, ⟨m31, m31, m30, 8⟩,
   ⟨m19, m01, m00, 1⟩, ⟨m31, m29, m08, 3⟩, ⟨m31, m15, m04, 3⟩, ⟨m31, m31, m12, 5⟩,
   ⟨m31, m19, m01, 2⟩, ⟨m31, m27, m17, 4⟩, ⟨m31, m27, m01, 3⟩, ⟨m31, m31, m09, 4⟩,
   ⟨m31, m31, m25, 6⟩, ⟨m31, m23, m01, 3⟩, ⟨m31, m31, m17, 5⟩, ⟨m31, m31, m05, 4⟩,
   ⟨m31, m31, m21, 6⟩, ⟨m31, m31, m13, 6⟩, ⟨m31, m31, m29, 8⟩, ⟨m31, m23, m03, 4⟩,
   ⟨m31, m31, m19, 6⟩, ⟨m31, m31, m03, 5⟩, ⟨m31, m31, m11, 6⟩, ⟨m31, m31, m27, 8⟩,
   ⟨m31, m31, m07, 6⟩, ⟨m31, m31, m23, 8⟩, ⟨m31, m31, m15, 8⟩, ⟨m31, m31, m31, 10⟩]

private lemma c5_adj_ok : checkAdjMatch (cycleGraph 5) (cycleAdjBool 5) = true := by decide
private lemma c5_p0 : checkParetoCoversAllCols 5 (cycleAdjBool 5) c5Moves 0 = true := by decide
private lemma c5_p1 : checkParetoCoversAllCols 5 (cycleAdjBool 5) c5Moves 1 = true := by decide
private lemma c5_p2 : checkParetoCoversAllCols 5 (cycleAdjBool 5) c5Moves 2 = true := by decide
private lemma c5_grp_ok : checkGroupAndMoves 5 c5Perms c5Moves = true := by decide

private def c5Sub0a : StateTrie :=
  br 21
    (br 4
      (br 22 (lf m00 m00 m00 m00 2 0 0) (lf m00 m00 m00 m16 2 0 0))
      (br 2 (lf m16 m00 m00 m00 3 0 0) (lf m20 m00 m00 m00 3 0 0)))
    (br 16
      (br 19 (lf m00 m00 m00 m24 2 0 0) (lf m00 m00 m00 m26 2 0 0))
      (lf m00 m00 m16 m25 2 0 0))

private def c5Sub0b : StateTrie :=
  br 9
    (br 2
      (br 19 (lf m24 m00 m00 m00 3 0 0) (lf m24 m00 m00 m02 3 0 0))
      (lf m28 m00 m00 m00 3 0 0))
    (br 12
      (br 13 (lf m28 m08 m00 m00 3 0 0) (lf m28 m08 m02 m00 3 0 0))
      (lf m28 m08 m03 m00 2 0 0))

private def c5Sub1a : StateTrie :=
  br 9
    (br 0
      (br 2 (lf m26 m00 m00 m00 3 0 0) (lf m30 m00 m00 m00 3 0 0))
      (lf m31 m00 m00 m00 3 0 0))
    (br 8
      (br 12 (lf m30 m08 m00 m00 4 0 0) (lf m30 m08 m01 m00 3 0 0))
      (br 12 (lf m30 m12 m00 m00 4 0 0) (lf m30 m12 m01 m00 4 0 0)))

private def c5Sub1b : StateTrie :=
  br 7
    (br 8
      (br 9 (lf m31 m16 m00 m00 4 0 0) (lf m31 m24 m00 m00 4 0 0))
      (br 9 (lf m31 m20 m00 m00 4 0 0) (lf m31 m28 m00 m00 4 0 0)))
    (br 6
      (br 8 (lf m31 m26 m00 m00 4 0 0) (lf m31 m30 m00 m00 4 0 0))
      (lf m31 m31 m00 m00 4 0 0))

private def c5Sub2 : StateTrie :=
  br 15
    (br 16
      (br 19
        (br 21 (lf m00 m00 m00 m20 2 0 0) (lf m00 m00 m00 m28 2 0 0))
        (br 18 (lf m00 m00 m00 m30 2 0 0) (lf m00 m00 m00 m31 1 0 0)))
      (br 14
        (br 19 (lf m00 m00 m16 m29 2 0 0) (lf m00 m00 m16 m31 1 0 0))
        (lf m00 m00 m20 m31 1 0 0)))
    (br 13
      (br 14
        (br 19 (lf m00 m00 m24 m29 1 0 0) (lf m00 m00 m24 m31 1 0 0))
        (lf m00 m00 m28 m31 1 0 0))
      (br 12
        (br 14 (lf m00 m00 m26 m31 1 0 0) (lf m00 m00 m30 m31 1 0 0))
        (lf m00 m00 m31 m31 0 0 0)))

private def c5Sub3 : StateTrie :=
  br 14
    (br 15
      (br 19 (lf m16 m00 m00 m04 3 0 0) (lf m16 m00 m00 m06 2 0 0))
      (br 12
        (br 13
          (br 19 (lf m16 m00 m08 m04 2 0 0) (lf m16 m00 m08 m06 2 0 0))
          (lf m16 m00 m10 m06 2 0 0))
        (lf m16 m00 m09 m06 2 0 0)))
    (br 13
      (br 12
        (br 15 (lf m16 m00 m04 m06 2 0 0) (lf m16 m00 m12 m06 2 0 0))
        (lf m16 m00 m13 m06 2 0 0))
      (br 12
        (br 15 (lf m16 m00 m06 m06 2 0 0) (lf m16 m00 m14 m06 2 0 0))
        (lf m16 m00 m15 m06 1 0 0)))

private def c5Trie : StateTrie :=
  .branch 20
    (.branch 1 (.branch 3 c5Sub0a c5Sub0b) (.branch 10 c5Sub1a c5Sub1b))
    (.branch 4 c5Sub2 c5Sub3)

private lemma c5_trans_0a :
    c5Sub0a.all (checkAutoTransPure 5 1 1 c5Perms c5Moves c5Trie) = true := by decide
private lemma c5_trans_0b :
    c5Sub0b.all (checkAutoTransPure 5 1 1 c5Perms c5Moves c5Trie) = true := by decide
private lemma c5_trans_1a :
    c5Sub1a.all (checkAutoTransPure 5 1 1 c5Perms c5Moves c5Trie) = true := by decide
private lemma c5_trans_1b :
    c5Sub1b.all (checkAutoTransPure 5 1 1 c5Perms c5Moves c5Trie) = true := by decide
private lemma c5_trans_2 :
    c5Sub2.all (checkAutoTransPure 5 1 1 c5Perms c5Moves c5Trie) = true := by decide
private lemma c5_trans_3 :
    c5Sub3.all (checkAutoTransPure 5 1 1 c5Perms c5Moves c5Trie) = true := by decide
private lemma c5_trans_ok :
    c5Trie.all (checkAutoTransPure 5 1 1 c5Perms c5Moves c5Trie) = true :=
  StateTrie.all_branch_of_eq_true
    (StateTrie.all_branch_of_eq_true
      (StateTrie.all_branch_of_eq_true c5_trans_0a c5_trans_0b)
      (StateTrie.all_branch_of_eq_true c5_trans_1a c5_trans_1b))
    (StateTrie.all_branch_of_eq_true c5_trans_2 c5_trans_3)
private lemma c5_root_ok : checkAutoRoot 5 c5Perms c5Trie = true := by decide

private lemma c5_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    n ≤ (cycleGraph 5 □ cycleGraph n).limitedBroadcastDomNum 2 := by
  have h := automaton_cost_mul_ge (by decide) (by decide) hn c5_adj_ok
    (forall_checkParetoCoversAllCols c5_p0 c5_p1 c5_p2) c5_grp_ok c5_root_ok c5_trans_ok
  omega

/-- For every `5 ≤ n`, the `2`-limited broadcast domination number of
`cycleGraph 5 □ cycleGraph n` equals `n`. -/
theorem limitedBroadcastDomNum_cycleGraph_five_boxProd_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph 5 □ cycleGraph n).limitedBroadcastDomNum 2 = n :=
  le_antisymm (limitedBroadcastDomNum_cycleGraph_five_boxProd_cycleGraph_le hn)
    (c5_lower_bound (by omega))

/-- Lower and upper bounds `m ≤ (pathGraph m □ cycleGraph 5).limitedBroadcastDomNum 2 ≤ m + 1`
for every `3 ≤ m`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_five_bounds {m : ℕ} (hm : 3 ≤ m) :
    m ≤ (pathGraph m □ cycleGraph 5).limitedBroadcastDomNum 2 ∧
      (pathGraph m □ cycleGraph 5).limitedBroadcastDomNum 2 ≤ m + 1 :=
  ⟨(c5_lower_bound (by omega)).trans
      ((limitedBroadcastDomNum_boxProd_comm (cycleGraph 5) (cycleGraph m) 2).trans_le
        (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_left m (cycleGraph 5) 2)),
    limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_five_le hm⟩

/-! ### 4. Concrete Intended-Domain Evaluations -/

/-- Exact evaluation $\gamma_{b,2}(C_3 \mathbin{\square} C_{17}) = 12$. -/
theorem limitedBroadcastDomNum_cycleGraph_three_boxProd_seventeen :
    (cycleGraph 3 □ cycleGraph 17).limitedBroadcastDomNum 2 = 12 := by
  rw [limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph (by decide)]

/-- Exact evaluation $\gamma_{b,2}(C_4 \mathbin{\square} C_{19}) = 14$. -/
theorem limitedBroadcastDomNum_cycleGraph_four_boxProd_nineteen :
    (cycleGraph 4 □ cycleGraph 19).limitedBroadcastDomNum 2 = 14 := by
  rw [limitedBroadcastDomNum_cycleGraph_four_boxProd_cycleGraph (by decide)]; rfl

/-- Exact evaluation $\gamma_{b,2}(C_5 \mathbin{\square} C_{19}) = 19$. -/
theorem limitedBroadcastDomNum_cycleGraph_five_boxProd_nineteen :
    (cycleGraph 5 □ cycleGraph 19).limitedBroadcastDomNum 2 = 19 :=
  limitedBroadcastDomNum_cycleGraph_five_boxProd_cycleGraph (by decide)

end Papers.arxiv_2110_08943
