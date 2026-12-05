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
# Exact Values and Periodic Bounds for `pathGraph 4` and `pathGraph 5` Grid Products

Establishes exact `2`-limited broadcast domination formulas for the cylinder graphs
$P_4 \mathbin{\square} C_n$ (`3 ≤ n`) and $P_5 \mathbin{\square} C_n$ (`3 ≤ n`) together with
matching lower bounds, sandwich bounds, and periodically optimal exact values on the planar grids
$P_4 \mathbin{\square} P_n$ (`4 ≤ n`) and $P_5 \mathbin{\square} P_n$ (`5 ≤ n`) in
`arXiv:2110.08943`, proved under standard Lean axioms inside
`namespace Papers.arxiv_2110_08943`.

Lower bounds on $P_4 \mathbin{\square} C_n$ and $P_5 \mathbin{\square} C_n$ are proved by
instantiating the certified transfer-automaton and modular slack-congruence engine
(`Papers.arxiv_2110_08943.exists_automaton_slack_congr` from
`Papers.arxiv_2110_08943.TransferAutomaton`) over `146`-state and `457`-state binary decision
tries, respectively, and combining with the constructive upper bounds from
`Papers.arxiv_2110_08943.UpperBounds` and spanning-subgraph monotonicity
(`pathGraph n ≤ cycleGraph n`).

## Main declarations

- **Four-row cylinders and grids ($P_4 \mathbin{\square} C_n$ and $P_4 \mathbin{\square} P_n$)**:
  - `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph`:
    $\gamma_{b,2}(P_4 \mathbin{\square} C_n) = 8 \lfloor n / 10 \rfloor + c(n \bmod 10)$ for all
    `3 ≤ n`.
  - `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_ge`:
    $8 \lfloor n / 10 \rfloor + c(n \bmod 10) \le \gamma_{b,2}(P_4 \mathbin{\square} P_n)$ for all
    `4 ≤ n`.
  - `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_bounds`:
    lower and upper sandwich bounds on $\gamma_{b,2}(P_4 \mathbin{\square} P_n)$ for all `4 ≤ n`.
  - `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_of_mod`:
    exact formula
    $\gamma_{b,2}(P_4 \mathbin{\square} P_n) = 8 \lfloor n / 10 \rfloor + c(n \bmod 10)$ for all
    `4 ≤ n` with $n \equiv 1, 4, 5, 9 \pmod{10}$.
- **Five-row cylinders and grids ($P_5 \mathbin{\square} C_n$ and $P_5 \mathbin{\square} P_n$)**:
  - `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph`:
    $\gamma_{b,2}(P_5 \mathbin{\square} C_n) = n + (n \bmod 2)$ for all `3 ≤ n`.
  - `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_bounds`:
    $n + (n \bmod 2) \le \gamma_{b,2}(P_5 \mathbin{\square} P_n) \le n + 1$ for all `5 ≤ n`.
  - `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_of_odd`:
    $\gamma_{b,2}(P_5 \mathbin{\square} P_n) = n + 1$ for all odd `5 ≤ n`.
  - `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_of_even`:
    $\gamma_{b,2}(P_5 \mathbin{\square} P_n) \in \{n, n + 1\}$ for all even `5 ≤ n`.
- **Concrete evaluations**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph_twentyOne`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_twentyOne`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_twentyFive`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_twentyTwo`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_twentyThree`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_twentyThree`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943`):
- `` and ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph`.
- `` and ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_ge`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_bounds`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_of_mod`.
- ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph`.
- ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_bounds`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_of_odd`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_of_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Compact Certificate Builders and Path-Adjacency Helper -/

private def maskOfNat (k : Nat) : Mask6 :=
  ⟨k % 2 == 1, (k / 2) % 2 == 1, (k / 4) % 2 == 1,
   (k / 8) % 2 == 1, (k / 16) % 2 == 1, (k / 32) % 2 == 1⟩

private def mkMv (c0 c1 c2 cost : Nat) : ColMove :=
  ⟨maskOfNat c0, maskOfNat c1, maskOfNat c2, cost⟩

private def mkSt (p1 p2 u2 u1 phi lvl th : Nat) : StateTrie :=
  .leaf ⟨⟨maskOfNat p1, maskOfNat p2, maskOfNat u2, maskOfNat u1⟩, phi, lvl, th⟩

private abbrev mkBr : Nat → StateTrie → StateTrie → StateTrie := StateTrie.branch

private def pathAdjB (m i j : Nat) : Bool :=
  Nat.blt i m && Nat.blt j m && ((i + 1 == j) || (j + 1 == i))

/-! ### 2. Transfer-Automaton Certificates for `pathGraph 4` and `pathGraph 5` -/

private def p4Moves : List ColMove :=
  [mkMv 0 0 0 0, mkMv 3 1 0 1, mkMv 7 2 0 1, mkMv 12 8 0 1, mkMv 14 4 0 1, mkMv 7 3 1 2,
   mkMv 14 12 8 2, mkMv 15 7 2 2, mkMv 15 9 0 2, mkMv 15 14 4 2, mkMv 15 7 1 3, mkMv 15 11 1 3,
   mkMv 15 13 8 3, mkMv 15 14 8 3, mkMv 15 15 2 3, mkMv 15 15 4 3, mkMv 15 7 3 4, mkMv 15 14 12 4,
   mkMv 15 15 5 4, mkMv 15 15 6 4, mkMv 15 15 9 4, mkMv 15 15 10 4, mkMv 15 15 3 5,
   mkMv 15 15 12 5, mkMv 15 15 7 6, mkMv 15 15 11 6, mkMv 15 15 13 6, mkMv 15 15 14 6,
   mkMv 15 15 15 8]

private def p4Sub0 : StateTrie :=
  mkBr 2 (mkBr 1 (mkBr 18 (mkBr 20 (mkBr 3 (mkBr 21 (mkSt 0 0 0 0 8 2 0) (mkSt 0 0 0 8 4 31 0))
  (mkSt 8 0 0 0 8 73 0)) (mkBr 15 (mkBr 21 (mkSt 0 0 0 4 5 21 0) (mkSt 0 0 0 12 4 37 0)) (mkSt 0 0 8
  12 1 53 0))) (mkBr 20 (mkBr 3 (mkBr 21 (mkSt 0 0 0 1 4 13 0) (mkSt 0 0 0 9 4 33 0)) (mkSt 8 0 0 1
  6 11 5)) (mkBr 15 (mkBr 21 (mkSt 0 0 0 5 4 23 0) (mkSt 0 0 0 13 4 9 0)) (mkSt 0 0 8 13 0 11 9))))
  (mkBr 12 (mkBr 14 (mkBr 21 (mkBr 3 (mkSt 2 0 0 0 8 10 0) (mkSt 10 0 0 0 8 41 0)) (mkBr 15 (mkSt 2
  0 0 8 5 11 4) (mkSt 2 0 8 8 1 69 0))) (mkBr 15 (mkSt 2 0 4 8 3 67 0) (mkSt 2 0 12 8 0 71 0)))
  (mkBr 14 (mkBr 21 (mkBr 3 (mkSt 2 0 1 0 1 65 0) (mkSt 10 0 1 0 2 104 0)) (mkBr 15 (mkSt 2 0 1 8 0
  66 0) (mkSt 2 0 9 8 0 70 0))) (mkBr 15 (mkSt 2 0 5 8 0 68 0) (mkSt 2 0 13 8 0 72 0))))) (mkBr 18
  (mkBr 9 (mkBr 1 (mkBr 3 (mkBr 15 (mkSt 4 0 0 0 8 7 0) (mkSt 4 0 8 0 1 81 0)) (mkSt 12 0 0 0 8 107
  0)) (mkBr 8 (mkBr 3 (mkSt 6 0 0 0 8 87 0) (mkSt 14 0 0 0 8 113 0)) (mkBr 12 (mkSt 14 4 0 0 9 11 8)
  (mkSt 14 4 1 0 4 114 0)))) (mkBr 8 (mkBr 1 (mkSt 12 8 0 0 8 42 0) (mkBr 12 (mkSt 14 8 0 0 10 55 0)
  (mkSt 14 8 1 0 5 115 0))) (mkBr 12 (mkSt 14 12 0 0 11 116 0) (mkSt 14 12 1 0 6 118 0)))) (mkBr 12
  (mkBr 3 (mkBr 13 (mkBr 15 (mkSt 4 0 0 1 5 11 9) (mkSt 4 0 8 1 0 82 0)) (mkBr 15 (mkSt 4 0 2 1 3 79
  0) (mkSt 4 0 10 1 0 84 0))) (mkBr 9 (mkSt 12 0 0 1 7 108 0) (mkBr 13 (mkSt 12 8 0 1 7 52 0) (mkSt
  12 8 2 1 6 54 0)))) (mkBr 3 (mkBr 13 (mkBr 15 (mkSt 4 0 1 1 1 78 0) (mkSt 4 0 9 1 0 83 0)) (mkBr
  15 (mkSt 4 0 3 1 0 80 0) (mkSt 4 0 11 1 0 85 0))) (mkBr 9 (mkSt 12 0 1 1 2 109 0) (mkBr 13 (mkSt
  12 8 1 1 5 11 4) (mkSt 12 8 3 1 0 110 0))))))

private def p4Sub1 : StateTrie :=
  mkBr 21 (mkBr 3 (mkBr 12 (mkBr 18 (mkBr 20 (mkSt 0 0 0 2 5 16 0) (mkSt 0 0 0 6 4 25 0)) (mkBr 13
  (mkBr 20 (mkSt 0 0 0 3 4 18 0) (mkSt 0 0 0 7 4 27 0)) (mkSt 0 0 2 7 3 11 2))) (mkBr 13 (mkBr 20
  (mkSt 0 0 1 3 1 45 0) (mkSt 0 0 1 7 0 48 0)) (mkSt 0 0 3 7 0 29 0))) (mkBr 14 (mkBr 12 (mkBr 13
  (mkBr 18 (mkSt 8 0 0 2 7 11 1) (mkSt 8 0 0 3 4 30 0)) (mkSt 8 0 2 3 3 94 0)) (mkBr 13 (mkSt 8 0 1
  3 2 51 0) (mkSt 8 0 3 3 0 95 0))) (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 8 0 4 2 3 96 0) (mkSt 8 0 4 3 1
  97 0)) (mkSt 8 0 6 3 0 99 0)) (mkBr 13 (mkSt 8 0 5 3 0 98 0) (mkSt 8 0 7 3 0 100 0))))) (mkBr 14
  (mkBr 12 (mkBr 15 (mkBr 18 (mkBr 20 (mkSt 0 0 0 10 4 35 0) (mkSt 0 0 0 14 4 39 0)) (mkBr 13 (mkBr
  20 (mkSt 0 0 0 11 4 6 0) (mkSt 0 0 0 15 4 1 0)) (mkSt 0 0 2 15 1 15 0))) (mkBr 13 (mkBr 18 (mkSt 0
  0 8 14 0 56 0) (mkSt 0 0 8 15 0 28 0)) (mkSt 0 0 10 15 0 34 0))) (mkBr 13 (mkBr 15 (mkBr 20 (mkSt
  0 0 1 11 0 11 4) (mkSt 0 0 1 15 0 3 0)) (mkSt 0 0 9 15 0 32 0)) (mkBr 15 (mkSt 0 0 3 15 0 17 0)
  (mkSt 0 0 11 15 0 5 0)))) (mkBr 15 (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 0 0 4 14 3 11 7) (mkSt 0 0 4
  15 1 20 0)) (mkSt 0 0 6 15 0 24 0)) (mkBr 13 (mkSt 0 0 5 15 0 22 0) (mkSt 0 0 7 15 0 26 0))) (mkBr
  12 (mkBr 13 (mkBr 18 (mkSt 0 0 12 14 0 4 0) (mkSt 0 0 12 15 0 36 0)) (mkSt 0 0 14 15 0 38 0))
  (mkBr 13 (mkSt 0 0 13 15 0 8 0) (mkSt 0 0 15 15 0 0 0)))))

private def p4Sub2 : StateTrie :=
  mkBr 21 (mkBr 1 (mkBr 3 (mkBr 13 (mkBr 20 (mkSt 1 0 0 0 8 57 0) (mkSt 1 0 0 4 7 11 6)) (mkSt 1 0 2
  4 3 58 0)) (mkBr 13 (mkBr 14 (mkSt 9 0 0 0 8 40 0) (mkSt 9 0 4 0 3 102 0)) (mkBr 14 (mkSt 9 0 2 0
  3 101 0) (mkSt 9 0 6 0 0 103 0)))) (mkBr 3 (mkBr 6 (mkSt 3 0 0 0 8 74 0) (mkSt 3 1 0 0 8 50 0))
  (mkBr 6 (mkSt 11 0 0 0 9 105 0) (mkBr 14 (mkSt 11 1 0 0 11 11 5) (mkSt 11 1 4 0 6 106 0))))) (mkBr
  15 (mkBr 20 (mkBr 6 (mkBr 1 (mkSt 1 0 0 8 6 11 0) (mkSt 3 0 0 8 7 75 0)) (mkBr 14 (mkSt 3 1 0 8 7
  44 0) (mkSt 3 1 4 8 6 46 0))) (mkBr 13 (mkBr 14 (mkSt 1 0 0 12 4 12 0) (mkSt 1 0 4 12 3 60 0))
  (mkBr 14 (mkSt 1 0 2 12 1 59 0) (mkSt 1 0 6 12 0 61 0)))) (mkBr 1 (mkBr 13 (mkBr 14 (mkSt 1 0 8 12
  2 43 0) (mkSt 1 0 12 12 0 63 0)) (mkBr 14 (mkSt 1 0 10 12 0 62 0) (mkSt 1 0 14 12 0 64 0))) (mkBr
  6 (mkSt 3 0 8 8 2 76 0) (mkBr 14 (mkSt 3 1 8 8 5 11 9) (mkSt 3 1 12 8 0 77 0)))))

private def p4Sub3 : StateTrie :=
  mkBr 6 (mkBr 7 (mkBr 1 (mkBr 3 (mkBr 15 (mkSt 5 0 0 0 8 49 0) (mkSt 5 0 8 0 2 86 0)) (mkBr 9 (mkSt
  13 0 0 0 9 111 0) (mkBr 13 (mkSt 13 8 0 0 11 11 0) (mkSt 13 8 2 0 6 112 0)))) (mkBr 8 (mkBr 3
  (mkSt 7 0 0 0 8 88 0) (mkBr 9 (mkSt 15 0 0 0 12 119 0) (mkSt 15 8 0 0 12 92 0))) (mkBr 9 (mkSt 15
  4 0 0 12 19 0) (mkSt 15 12 0 0 12 127 0)))) (mkBr 3 (mkBr 15 (mkSt 7 2 0 0 9 11 3) (mkSt 7 2 8 0 4
  90 0)) (mkBr 8 (mkBr 9 (mkSt 15 2 0 0 12 14 0) (mkSt 15 10 0 0 12 125 0)) (mkBr 9 (mkSt 15 6 0 0
  12 122 0) (mkSt 15 14 0 0 12 129 0))))) (mkBr 7 (mkBr 3 (mkBr 15 (mkSt 7 1 0 0 10 47 0) (mkSt 7 1
  8 0 5 89 0)) (mkBr 8 (mkBr 9 (mkSt 15 1 0 0 12 117 0) (mkSt 15 9 0 0 12 124 0)) (mkBr 9 (mkSt 15 5
  0 0 12 121 0) (mkSt 15 13 0 0 13 128 0)))) (mkBr 3 (mkBr 15 (mkSt 7 3 0 0 11 91 0) (mkSt 7 3 8 0 6
  93 0)) (mkBr 8 (mkBr 9 (mkSt 15 3 0 0 12 120 0) (mkSt 15 11 0 0 13 126 0)) (mkBr 9 (mkSt 15 7 0 0
  12 123 0) (mkSt 15 15 0 0 16 130 0)))))

private def p4Trie : StateTrie :=
  .branch 0 (.branch 19 p4Sub0 p4Sub1) (.branch 2 p4Sub2 p4Sub3)

private def p5Moves : List ColMove :=
  [mkMv 0 0 0 0, mkMv 3 1 0 1, mkMv 7 2 0 1, mkMv 14 4 0 1, mkMv 24 16 0 1, mkMv 28 8 0 1,
   mkMv 7 3 1 2, mkMv 15 7 2 2, mkMv 27 17 0 2, mkMv 28 24 16 2, mkMv 30 28 8 2, mkMv 31 9 0 2,
   mkMv 31 14 4 2, mkMv 31 18 0 2, mkMv 15 7 1 3, mkMv 30 28 16 3, mkMv 31 11 1 3, mkMv 31 15 2 3,
   mkMv 31 15 4 3, mkMv 31 19 1 3, mkMv 31 23 2 3, mkMv 31 25 16 3, mkMv 31 26 16 3,
   mkMv 31 29 8 3, mkMv 31 30 4 3, mkMv 31 30 8 3, mkMv 15 7 3 4, mkMv 30 28 24 4, mkMv 31 15 5 4,
   mkMv 31 15 6 4, mkMv 31 27 17 4, mkMv 31 30 12 4, mkMv 31 30 20 4, mkMv 31 31 4 4,
   mkMv 31 31 9 4, mkMv 31 31 10 4, mkMv 31 31 18 4, mkMv 31 15 3 5, mkMv 31 23 3 5,
   mkMv 31 29 24 5, mkMv 31 30 24 5, mkMv 31 31 5 5, mkMv 31 31 6 5, mkMv 31 31 12 5,
   mkMv 31 31 17 5, mkMv 31 31 20 5, mkMv 31 15 7 6, mkMv 31 30 28 6, mkMv 31 31 11 6,
   mkMv 31 31 13 6, mkMv 31 31 14 6, mkMv 31 31 19 6, mkMv 31 31 21 6, mkMv 31 31 22 6,
   mkMv 31 31 25 6, mkMv 31 31 26 6, mkMv 31 31 7 7, mkMv 31 31 28 7, mkMv 31 31 15 8,
   mkMv 31 31 23 8, mkMv 31 31 27 8, mkMv 31 31 29 8, mkMv 31 31 30 8, mkMv 31 31 31 10]

private def p5Sub0L : StateTrie :=
  mkBr 18 (mkBr 20 (mkBr 3 (mkBr 21 (mkBr 4 (mkBr 22 (mkSt 0 0 0 0 2 2 0) (mkSt 0 0 0 16 1
  56 0)) (mkSt 16 0 0 0 2 249 0)) (mkBr 16 (mkBr 22 (mkSt 0 0 0 8 1 42 0) (mkSt 0 0 0 24 1 68 0))
  (mkSt 0 0 16 24 0 155 0))) (mkBr 4 (mkBr 16 (mkSt 8 0 0 0 2 104 0) (mkSt 8 0 16 0 0 274 0)) (mkBr
  10 (mkSt 24 0 0 0 2 263 0) (mkSt 24 16 0 0 2 206 0)))) (mkBr 21 (mkBr 4 (mkBr 22 (mkSt 0 0 0 4 1
  33 0) (mkSt 0 0 0 20 1 64 0)) (mkBr 15 (mkSt 16 0 0 4 1 205 0) (mkSt 16 0 8 4 1 208 0))) (mkBr 15
  (mkBr 16 (mkBr 22 (mkSt 0 0 0 12 1 50 0) (mkSt 0 0 0 28 1 74 0)) (mkSt 0 0 16 28 0 161 0)) (mkBr
  16 (mkSt 0 0 8 28 1 103 0) (mkSt 0 0 24 28 0 163 0))))) (mkBr 20 (mkBr 3 (mkBr 21 (mkBr 4 (mkBr 22
  (mkSt 0 0 0 1 1 23 0) (mkSt 0 0 0 17 1 58 0)) (mkSt 16 0 0 1 1 246 0)) (mkBr 16 (mkBr 22 (mkSt 0 0
  0 9 1 44 0) (mkSt 0 0 0 25 1 70 0)) (mkSt 0 0 16 25 0 157 0))) (mkBr 4 (mkBr 16 (mkSt 8 0 0 1 1
  102 0) (mkSt 8 0 16 1 0 275 0)) (mkBr 10 (mkSt 24 0 0 1 1 360 0) (mkSt 24 16 0 1 2 21 1)))) (mkBr
  21 (mkBr 4 (mkBr 22 (mkSt 0 0 0 5 1 35 0) (mkSt 0 0 0 21 1 15 0)) (mkBr 15 (mkSt 16 0 0 5 1 93 0)
  (mkSt 16 0 8 5 0 325 0))) (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 0 0 0 13 1 12 0) (mkSt 0 0 0 29 1 76
  0)) (mkSt 0 0 16 29 0 107 0)) (mkBr 16 (mkSt 0 0 8 29 0 110 0) (mkSt 0 0 24 29 0 10 0)))))

private def p5Sub0R : StateTrie :=
  mkBr 12 (mkBr 21 (mkBr 3 (mkBr 4 (mkBr 22 (mkSt 2 0 0 0 2 88 0) (mkSt 2 0 0 16 1 108 0))
  (mkBr 14 (mkBr 15 (mkSt 18 0 0 0 2 13 0) (mkSt 18 0 8 0 1 343 0)) (mkBr 15 (mkSt 18 0 4 0 1 341 0)
  (mkSt 18 0 12 0 0 345 0)))) (mkBr 4 (mkBr 16 (mkSt 10 0 0 0 2 16 0) (mkSt 10 0 16 0 1 293 0))
  (mkBr 10 (mkSt 26 0 0 0 2 376 0) (mkBr 14 (mkSt 26 16 0 0 2 94 0) (mkSt 26 16 4 0 1 379 0)))))
  (mkBr 14 (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 2 0 0 8 1 110 1) (mkSt 2 0 0 24 1 21 0))
  (mkSt 2 0 16 24 1 21 0)) (mkBr 16 (mkSt 2 0 8 24 1 41 0) (mkSt 2 0 24 24 0 200 0))) (mkBr 15
  (mkBr 16 (mkBr 22 (mkSt 2 0 4 8 1 83 0) (mkSt 2 0 4 24 0 191 0)) (mkSt 2 0 20 24 0 198 0))
  (mkBr 16 (mkSt 2 0 12 24 0 195 0) (mkSt 2 0 28 24 0 202 0))))) (mkBr 21 (mkBr 3 (mkBr 4 (mkBr 22
  (mkSt 2 0 1 0 0 187 0) (mkSt 2 0 1 16 0 189 0)) (mkBr 14 (mkBr 15 (mkSt 18 0 1 0 1 153 0)
  (mkSt 18 0 9 0 0 344 0)) (mkBr 15 (mkSt 18 0 5 0 0 342 0) (mkSt 18 0 13 0 0 346 0)))) (mkBr 10
  (mkBr 4 (mkSt 10 0 1 0 1 292 0) (mkSt 26 0 1 0 1 377 0)) (mkBr 14 (mkSt 26 16 1 0 1 378 0)
  (mkSt 26 16 5 0 0 380 0)))) (mkBr 14 (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 2 0 1 8 0 188 0)
  (mkSt 2 0 1 24 0 190 0)) (mkSt 2 0 17 24 0 197 0)) (mkBr 16 (mkSt 2 0 9 24 0 194 0)
  (mkSt 2 0 25 24 0 201 0))) (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 2 0 5 8 0 192 0)
  (mkSt 2 0 5 24 0 193 0)) (mkSt 2 0 21 24 0 199 0)) (mkBr 16 (mkSt 2 0 13 24 0 196 0)
  (mkSt 2 0 29 24 0 203 0)))))

private def p5Sub0 : StateTrie := mkBr 1 p5Sub0L p5Sub0R

private def p5Sub1L : StateTrie :=
  mkBr 18 (mkBr 1 (mkBr 15 (mkBr 22 (mkBr 3 (mkSt 4 0 0 0 2 20 0) (mkSt 12 0 0 0 2 109 0))
  (mkBr 16 (mkSt 4 0 0 16 1 138 0) (mkSt 4 0 16 16 0 231 0))) (mkBr 16 (mkSt 4 0 8 16 1 115 0) (mkSt
  4 0 24 16 0 236 0))) (mkBr 8 (mkBr 22 (mkBr 3 (mkSt 6 0 0 0 2 106 0) (mkSt 14 0 0 0 2 301 0))
  (mkBr 16 (mkSt 6 0 0 16 1 247 0) (mkSt 6 0 16 16 1 248 0))) (mkBr 12 (mkBr 16 (mkSt 14 4 0 0 2 21
  0) (mkSt 14 4 16 0 1 142 0)) (mkBr 16 (mkSt 14 4 1 0 1 135 0) (mkSt 14 4 17 0 0 303 0))))) (mkBr
  12 (mkBr 13 (mkBr 15 (mkBr 22 (mkBr 3 (mkSt 4 0 0 1 1 145 0) (mkSt 12 0 0 1 1 298 0)) (mkBr 16
  (mkSt 4 0 0 17 1 21 1) (mkSt 4 0 16 17 0 232 0))) (mkBr 16 (mkSt 4 0 8 17 0 227 0) (mkSt 4 0 24 17
  0 237 0))) (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 4 0 2 1 1 84 0) (mkSt 4 0 2 17 0 224 0)) (mkSt 4 0 18
  17 0 234 0)) (mkBr 16 (mkSt 4 0 10 17 0 229 0) (mkSt 4 0 26 17 0 239 0)))) (mkBr 13 (mkBr 15 (mkBr
  22 (mkBr 3 (mkSt 4 0 1 1 0 222 0) (mkSt 12 0 1 1 1 299 0)) (mkBr 16 (mkSt 4 0 1 17 0 223 0) (mkSt
  4 0 17 17 0 233 0))) (mkBr 16 (mkSt 4 0 9 17 0 228 0) (mkSt 4 0 25 17 0 238 0))) (mkBr 15 (mkBr 16
  (mkBr 22 (mkSt 4 0 3 1 0 225 0) (mkSt 4 0 3 17 0 226 0)) (mkSt 4 0 19 17 0 235 0)) (mkBr 16 (mkSt
  4 0 11 17 0 230 0) (mkSt 4 0 27 17 0 240 0)))))

private def p5Sub1R : StateTrie :=
  mkBr 9 (mkBr 18 (mkBr 8 (mkBr 1 (mkBr 3 (mkSt 20 0 0 0 2 86 0) (mkBr 10 (mkSt 28 0 0 0 2 384 0)
  (mkSt 28 16 0 0 2 179 0))) (mkBr 3 (mkSt 22 0 0 0 2 314 0) (mkBr 10 (mkSt 30 0 0 0 2 401 0)
  (mkSt 30 16 0 0 2 316 0)))) (mkBr 10 (mkBr 12 (mkSt 30 4 0 0 2 146 0) (mkSt 30 4 1 0 1 402 0))
  (mkBr 12 (mkSt 30 20 0 0 2 406 0) (mkSt 30 20 1 0 1 407 0)))) (mkBr 12 (mkBr 3 (mkBr 13
  (mkSt 20 0 0 1 1 351 0) (mkSt 20 0 2 1 1 353 0)) (mkBr 10 (mkSt 28 0 0 1 2 385 0) (mkBr 13
  (mkSt 28 16 0 1 2 141 0) (mkSt 28 16 2 1 1 389 0)))) (mkBr 3 (mkBr 13 (mkSt 20 0 1 1 1 352 0)
  (mkSt 20 0 3 1 0 354 0)) (mkBr 10 (mkSt 28 0 1 1 1 386 0) (mkBr 13 (mkSt 28 16 1 1 1 388 0)
  (mkSt 28 16 3 1 0 390 0)))))) (mkBr 10 (mkBr 1 (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 28 8 0 0 2 21 1)
  (mkSt 28 8 0 1 2 21 1)) (mkSt 28 8 2 1 1 149 0)) (mkBr 13 (mkSt 28 8 1 1 1 100 0)
  (mkSt 28 8 3 1 0 387 0))) (mkBr 8 (mkBr 12 (mkSt 30 8 0 0 2 129 0) (mkSt 30 8 1 0 1 403 0))
  (mkBr 12 (mkSt 30 12 0 0 2 404 0) (mkSt 30 12 1 0 1 405 0)))) (mkBr 1 (mkBr 12 (mkBr 13 (mkBr 18
  (mkSt 28 24 0 0 2 391 0) (mkSt 28 24 0 1 2 392 0)) (mkSt 28 24 2 1 2 395 0)) (mkBr 13
  (mkSt 28 24 1 1 1 394 0) (mkSt 28 24 3 1 0 397 0))) (mkBr 8 (mkBr 12 (mkSt 30 24 0 0 2 408 0)
  (mkSt 30 24 1 0 1 409 0)) (mkBr 12 (mkSt 30 28 0 0 3 410 0) (mkSt 30 28 1 0 2 411 0)))))

private def p5Sub1 : StateTrie := mkBr 4 p5Sub1L p5Sub1R

private def p5Sub2 : StateTrie :=
  mkBr 4 (mkBr 3 (mkBr 22 (mkBr 12 (mkBr 18 (mkBr 20 (mkSt 0 0 0 2 1 28 0) (mkSt 0 0 0 6 1 37 0))
  (mkBr 13 (mkBr 20 (mkSt 0 0 0 3 1 30 0) (mkSt 0 0 0 7 1 39 0)) (mkSt 0 0 2 7 1 87 0))) (mkBr 13
  (mkBr 20 (mkSt 0 0 1 3 0 120 0) (mkSt 0 0 1 7 0 122 0)) (mkSt 0 0 3 7 0 133 0))) (mkBr 12 (mkBr 18
  (mkBr 20 (mkSt 0 0 0 18 1 60 0) (mkSt 0 0 0 22 1 4 0)) (mkBr 13 (mkBr 20 (mkSt 0 0 0 19 1 62 0)
  (mkSt 0 0 0 23 1 66 0)) (mkSt 0 0 2 23 0 110 1))) (mkBr 13 (mkBr 20 (mkSt 0 0 1 19 0 127 0) (mkSt
  0 0 1 23 0 101 0)) (mkSt 0 0 3 23 0 9 0)))) (mkBr 14 (mkBr 16 (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 8 0
  0 2 1 110 0) (mkSt 8 0 0 3 1 21 0)) (mkSt 8 0 2 3 1 27 0)) (mkBr 13 (mkSt 8 0 1 3 1 21 0) (mkSt 8
  0 3 3 0 269 0))) (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 8 0 16 2 0 276 0) (mkSt 8 0 16 3 0 277 0)) (mkSt
  8 0 18 3 0 279 0)) (mkBr 13 (mkSt 8 0 17 3 0 278 0) (mkSt 8 0 19 3 0 280 0)))) (mkBr 16 (mkBr 12
  (mkBr 13 (mkBr 18 (mkSt 8 0 4 2 1 116 0) (mkSt 8 0 4 3 0 270 0)) (mkSt 8 0 6 3 0 272 0)) (mkBr 13
  (mkSt 8 0 5 3 0 271 0) (mkSt 8 0 7 3 0 273 0))) (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 8 0 20 2 0 281 0)
  (mkSt 8 0 20 3 0 282 0)) (mkSt 8 0 22 3 0 284 0)) (mkBr 13 (mkSt 8 0 21 3 0 283 0) (mkSt 8 0 23 3
  0 285 0)))))) (mkBr 20 (mkBr 10 (mkBr 3 (mkBr 12 (mkBr 18 (mkSt 16 0 0 2 1 241 0) (mkSt 16 0 0 3 1
  137 0)) (mkSt 16 0 1 3 1 21 0)) (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 24 0 0 2 2 89 0) (mkSt 24 0 0 3 1
  361 0)) (mkSt 24 0 2 3 1 363 0)) (mkBr 13 (mkSt 24 0 1 3 1 362 0) (mkSt 24 0 3 3 0 364 0)))) (mkBr
  14 (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 24 16 0 2 2 21 1) (mkSt 24 16 0 3 1 154 0)) (mkSt 24 16 2 3 1
  158 0)) (mkBr 13 (mkSt 24 16 1 3 1 156 0) (mkSt 24 16 3 3 0 365 0))) (mkBr 12 (mkBr 13 (mkBr 18
  (mkSt 24 16 4 2 1 178 0) (mkSt 24 16 4 3 1 160 0)) (mkSt 24 16 6 3 0 369 0)) (mkBr 13 (mkSt 24 16
  5 3 0 367 0) (mkSt 24 16 7 3 0 370 0))))) (mkBr 14 (mkBr 15 (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 16 0
  0 6 1 85 0) (mkSt 16 0 0 7 1 55 0)) (mkSt 16 0 2 7 1 21 0)) (mkBr 13 (mkSt 16 0 1 7 0 320 0) (mkSt
  16 0 3 7 0 151 0))) (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 16 0 8 6 0 326 0) (mkSt 16 0 8 7 0 327 0))
  (mkSt 16 0 10 7 0 329 0)) (mkBr 13 (mkSt 16 0 9 7 0 328 0) (mkSt 16 0 11 7 0 330 0)))) (mkBr 15
  (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 16 0 4 6 1 97 0) (mkSt 16 0 4 7 0 321 0)) (mkSt 16 0 6 7 0 323
  0)) (mkBr 13 (mkSt 16 0 5 7 0 322 0) (mkSt 16 0 7 7 0 324 0))) (mkBr 12 (mkBr 13 (mkBr 18 (mkSt 16
  0 12 6 0 331 0) (mkSt 16 0 12 7 0 332 0)) (mkSt 16 0 14 7 0 334 0)) (mkBr 13 (mkSt 16 0 13 7 0 333
  0) (mkSt 16 0 15 7 0 335 0))))))

private def p5Sub3 : StateTrie :=
  mkBr 14 (mkBr 12 (mkBr 16 (mkBr 18 (mkBr 20 (mkBr 22 (mkSt 0 0 0 10 1 46 0) (mkSt 0 0 0 26 1 72
  0)) (mkBr 15 (mkBr 22 (mkSt 0 0 0 14 1 21 1) (mkSt 0 0 0 30 1 78 0)) (mkSt 0 0 8 30 0 150 0)))
  (mkBr 13 (mkBr 20 (mkBr 22 (mkSt 0 0 0 11 1 48 0) (mkSt 0 0 0 27 1 19 0)) (mkBr 15 (mkBr 22 (mkSt
  0 0 0 15 1 52 0) (mkSt 0 0 0 31 1 1 0)) (mkSt 0 0 8 31 0 40 0))) (mkBr 15 (mkBr 22 (mkSt 0 0 2 15
  0 132 0) (mkSt 0 0 2 31 0 26 0)) (mkSt 0 0 10 31 0 45 0)))) (mkBr 15 (mkBr 18 (mkBr 20 (mkSt 0 0
  16 26 0 159 0) (mkSt 0 0 16 30 0 162 0)) (mkBr 13 (mkBr 20 (mkSt 0 0 16 27 0 136 0) (mkSt 0 0 16
  31 0 53 0)) (mkSt 0 0 18 31 0 59 0))) (mkBr 13 (mkBr 18 (mkSt 0 0 24 30 0 143 0) (mkSt 0 0 24 31 0
  67 0)) (mkSt 0 0 26 31 0 71 0)))) (mkBr 13 (mkBr 16 (mkBr 20 (mkBr 22 (mkSt 0 0 1 11 0 124 0)
  (mkSt 0 0 1 27 0 128 0)) (mkBr 15 (mkBr 22 (mkSt 0 0 1 15 0 125 0) (mkSt 0 0 1 31 0 7 0)) (mkSt 0
  0 9 31 0 43 0))) (mkBr 15 (mkBr 20 (mkSt 0 0 17 27 0 21 0) (mkSt 0 0 17 31 0 57 0)) (mkSt 0 0 25
  31 0 69 0))) (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 0 0 3 15 0 134 0) (mkSt 0 0 3 31 0 29 0)) (mkSt 0 0
  19 31 0 61 0)) (mkBr 16 (mkSt 0 0 11 31 0 47 0) (mkSt 0 0 27 31 0 18 0))))) (mkBr 12 (mkBr 15
  (mkBr 13 (mkBr 18 (mkBr 16 (mkBr 22 (mkSt 0 0 4 14 1 21 1) (mkSt 0 0 4 30 0 147 0)) (mkSt 0 0 20
  30 0 96 0)) (mkBr 16 (mkBr 22 (mkSt 0 0 4 15 0 140 0) (mkSt 0 0 4 31 0 32 0)) (mkSt 0 0 20 31 0 63
  0))) (mkBr 16 (mkBr 22 (mkSt 0 0 6 15 0 82 0) (mkSt 0 0 6 31 0 36 0)) (mkSt 0 0 22 31 0 3 0)))
  (mkBr 16 (mkBr 13 (mkBr 18 (mkSt 0 0 12 30 0 114 0) (mkSt 0 0 12 31 0 49 0)) (mkSt 0 0 14 31 0 17
  0)) (mkBr 13 (mkBr 18 (mkSt 0 0 28 30 0 8 0) (mkSt 0 0 28 31 0 73 0)) (mkSt 0 0 30 31 0 77 0))))
  (mkBr 13 (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 0 0 5 15 0 91 0) (mkSt 0 0 5 31 0 34 0)) (mkSt 0 0 21 31
  0 14 0)) (mkBr 16 (mkSt 0 0 13 31 0 11 0) (mkSt 0 0 29 31 0 75 0))) (mkBr 15 (mkBr 16 (mkBr 22
  (mkSt 0 0 7 15 0 54 0) (mkSt 0 0 7 31 0 38 0)) (mkSt 0 0 23 31 0 65 0)) (mkBr 16 (mkSt 0 0 15 31 0
  51 0) (mkSt 0 0 31 31 0 0 0)))))

private def p5Sub4 : StateTrie :=
  mkBr 3 (mkBr 20 (mkBr 4 (mkBr 22 (mkBr 1 (mkSt 1 0 0 0 2 164 0) (mkBr 6 (mkSt 3 0 0 0 2 204 0)
  (mkSt 3 1 0 0 2 213 0))) (mkBr 1 (mkSt 1 0 0 16 1 167 0) (mkBr 6 (mkSt 3 0 0 16 1 207 0) (mkSt 3 1
  0 16 2 21 1)))) (mkBr 6 (mkBr 1 (mkSt 17 0 0 0 2 21 0) (mkBr 15 (mkSt 19 0 0 0 2 258 0) (mkSt 19 0
  8 0 1 347 0))) (mkBr 14 (mkBr 15 (mkSt 19 1 0 0 2 119 0) (mkSt 19 1 8 0 1 349 0)) (mkBr 15 (mkSt
  19 1 4 0 1 348 0) (mkSt 19 1 12 0 0 350 0))))) (mkBr 13 (mkBr 4 (mkBr 22 (mkSt 1 0 0 4 1 165 0)
  (mkSt 1 0 0 20 1 98 0)) (mkBr 14 (mkBr 15 (mkSt 17 0 0 4 2 21 0) (mkSt 17 0 8 4 1 80 0)) (mkBr 15
  (mkSt 17 0 4 4 1 336 0) (mkSt 17 0 12 4 0 339 0)))) (mkBr 4 (mkBr 22 (mkSt 1 0 2 4 1 168 0) (mkSt
  1 0 2 20 0 170 0)) (mkBr 14 (mkBr 15 (mkSt 17 0 2 4 1 152 0) (mkSt 17 0 10 4 0 338 0)) (mkBr 15
  (mkSt 17 0 6 4 0 337 0) (mkSt 17 0 14 4 0 340 0)))))) (mkBr 1 (mkBr 13 (mkBr 4 (mkBr 14 (mkBr 16
  (mkSt 9 0 0 0 2 5 0) (mkSt 9 0 16 0 1 81 0)) (mkBr 16 (mkSt 9 0 4 0 1 287 0) (mkSt 9 0 20 0 0 290
  0))) (mkBr 10 (mkSt 25 0 0 0 2 371 0) (mkBr 14 (mkSt 25 16 0 0 2 90 0) (mkSt 25 16 4 0 1 374 0))))
  (mkBr 4 (mkBr 14 (mkBr 16 (mkSt 9 0 2 0 1 286 0) (mkSt 9 0 18 0 0 289 0)) (mkBr 16 (mkSt 9 0 6 0 0
  288 0) (mkSt 9 0 22 0 0 291 0))) (mkBr 10 (mkSt 25 0 2 0 1 372 0) (mkBr 14 (mkSt 25 16 2 0 1 373
  0) (mkSt 25 16 6 0 0 375 0))))) (mkBr 4 (mkBr 16 (mkBr 6 (mkSt 11 0 0 0 2 259 0) (mkBr 14 (mkSt 11
  1 0 0 2 99 0) (mkSt 11 1 4 0 1 295 0))) (mkBr 6 (mkSt 11 0 16 0 1 294 0) (mkBr 14 (mkSt 11 1 16 0
  1 296 0) (mkSt 11 1 20 0 0 297 0)))) (mkBr 6 (mkBr 10 (mkSt 27 0 0 0 2 381 0) (mkSt 27 16 0 0 2
  264 0)) (mkBr 10 (mkSt 27 1 0 0 2 382 0) (mkBr 14 (mkSt 27 17 0 0 3 21 1) (mkSt 27 17 4 0 2 383
  0))))))

private def p5Sub5 : StateTrie :=
  mkBr 20 (mkBr 6 (mkBr 1 (mkBr 16 (mkBr 22 (mkSt 1 0 0 8 1 166 0) (mkSt 1 0 0 24 1 144 0)) (mkSt 1
  0 16 24 1 21 0)) (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 3 0 0 8 2 105 0) (mkSt 3 0 0 24 1 209 0)) (mkSt
  3 0 16 24 1 211 0)) (mkBr 16 (mkSt 3 0 8 24 1 210 0) (mkSt 3 0 24 24 0 212 0)))) (mkBr 14 (mkBr 15
  (mkBr 16 (mkBr 22 (mkSt 3 1 0 8 2 21 1) (mkSt 3 1 0 24 1 112 0)) (mkSt 3 1 16 24 1 126 0)) (mkBr
  16 (mkSt 3 1 8 24 1 123 0) (mkSt 3 1 24 24 0 220 0))) (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 3 1 4 8 1
  214 0) (mkSt 3 1 4 24 1 121 0)) (mkSt 3 1 20 24 0 218 0)) (mkBr 16 (mkSt 3 1 12 24 0 216 0) (mkSt
  3 1 28 24 0 221 0))))) (mkBr 13 (mkBr 14 (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 1 0 0 12 1 117 0) (mkSt
  1 0 0 28 1 22 0)) (mkSt 1 0 16 28 0 180 0)) (mkBr 16 (mkSt 1 0 8 28 1 21 0) (mkSt 1 0 24 28 0 79
  0))) (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 1 0 4 12 1 92 0) (mkSt 1 0 4 28 0 172 0)) (mkSt 1 0 20 28 0
  182 0)) (mkBr 16 (mkSt 1 0 12 28 0 176 0) (mkSt 1 0 28 28 0 185 0)))) (mkBr 14 (mkBr 15 (mkBr 16
  (mkBr 22 (mkSt 1 0 2 12 0 169 0) (mkSt 1 0 2 28 0 171 0)) (mkSt 1 0 18 28 0 181 0)) (mkBr 16 (mkSt
  1 0 10 28 0 175 0) (mkSt 1 0 26 28 0 184 0))) (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 1 0 6 12 0 173 0)
  (mkSt 1 0 6 28 0 174 0)) (mkSt 1 0 22 28 0 183 0)) (mkBr 16 (mkSt 1 0 14 28 0 177 0) (mkSt 1 0 30
  28 0 186 0)))))

private def p5Sub6 : StateTrie :=
  mkBr 7 (mkBr 22 (mkBr 6 (mkBr 1 (mkBr 3 (mkSt 5 0 0 0 2 118 0) (mkSt 13 0 0 0 2 300 0)) (mkBr 8
  (mkBr 3 (mkSt 7 0 0 0 2 250 0) (mkSt 15 0 0 0 2 304 0)) (mkBr 16 (mkSt 15 4 0 0 2 139 0) (mkSt 15
  4 16 0 1 309 0)))) (mkBr 8 (mkBr 3 (mkSt 7 1 0 0 2 253 0) (mkSt 15 1 0 0 2 305 0)) (mkBr 16 (mkSt
  15 5 0 0 2 311 0) (mkSt 15 5 16 0 1 313 0)))) (mkBr 16 (mkBr 1 (mkBr 15 (mkSt 5 0 0 16 1 242 0)
  (mkSt 5 0 8 16 1 243 0)) (mkBr 6 (mkSt 7 0 0 16 2 251 0) (mkBr 15 (mkSt 7 1 0 16 2 113 0) (mkSt 7
  1 8 16 1 254 0)))) (mkBr 1 (mkBr 15 (mkSt 5 0 16 16 1 244 0) (mkSt 5 0 24 16 0 245 0)) (mkBr 6
  (mkSt 7 0 16 16 1 252 0) (mkBr 15 (mkSt 7 1 16 16 1 255 0) (mkSt 7 1 24 16 0 256 0)))))) (mkBr 6
  (mkBr 3 (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 7 2 0 0 2 21 1) (mkSt 7 2 0 16 2 21 1)) (mkSt 7 2 16 16 1
  95 0)) (mkBr 16 (mkSt 7 2 8 16 1 130 0) (mkSt 7 2 24 16 0 257 0))) (mkBr 8 (mkBr 16 (mkSt 15 2 0 0
  2 131 0) (mkSt 15 2 16 0 1 306 0)) (mkBr 16 (mkSt 15 6 0 0 2 315 0) (mkSt 15 6 16 0 1 317 0))))
  (mkBr 3 (mkBr 15 (mkBr 16 (mkBr 22 (mkSt 7 3 0 0 2 260 0) (mkSt 7 3 0 16 2 261 0)) (mkSt 7 3 16 16
  1 266 0)) (mkBr 16 (mkSt 7 3 8 16 2 262 0) (mkSt 7 3 24 16 0 268 0))) (mkBr 8 (mkBr 16 (mkSt 15 3
  0 0 2 307 0) (mkSt 15 3 16 0 1 308 0)) (mkBr 16 (mkSt 15 7 0 0 3 318 0) (mkSt 15 7 16 0 2 319
  0)))))

private def p5Sub7L : StateTrie :=
  mkBr 9 (mkBr 6 (mkBr 1 (mkBr 3 (mkSt 21 0 0 0 2 310 0) (mkBr 10 (mkSt 29 0 0 0 2 398 0)
  (mkSt 29 16 0 0 2 312 0))) (mkBr 8 (mkBr 3 (mkSt 23 0 0 0 2 355 0) (mkBr 10 (mkSt 31 0 0 0 3 412
  0) (mkSt 31 16 0 0 3 265 0))) (mkBr 10 (mkSt 31 4 0 0 3 31 0) (mkSt 31 20 0 0 3 217 0)))) (mkBr 8
  (mkBr 3 (mkSt 23 1 0 0 2 356 0) (mkBr 10 (mkSt 31 1 0 0 3 393 0) (mkSt 31 17 0 0 3 302 0))) (mkBr
  10 (mkSt 31 5 0 0 3 366 0) (mkSt 31 21 0 0 3 419 0)))) (mkBr 10 (mkBr 1 (mkBr 13 (mkSt 29 8 0 0 2
  110 1) (mkSt 29 8 2 0 1 399 0)) (mkBr 6 (mkBr 8 (mkSt 31 8 0 0 3 111 0) (mkSt 31 12 0 0 3 215 0))
  (mkBr 8 (mkSt 31 9 0 0 3 6 0) (mkSt 31 13 0 0 3 415 0)))) (mkBr 1 (mkBr 13 (mkSt 29 24 0 0 3 219
  0) (mkSt 29 24 2 0 2 400 0)) (mkBr 6 (mkBr 8 (mkSt 31 24 0 0 3 267 0) (mkSt 31 28 0 0 3 425 0))
  (mkBr 8 (mkSt 31 25 0 0 3 422 0) (mkSt 31 29 0 0 3 426 0)))))

private def p5Sub7R : StateTrie :=
  mkBr 6 (mkBr 8 (mkBr 3 (mkBr 15 (mkSt 23 2 0 0 2 110 0) (mkSt 23 2 8 0 1 357 0)) (mkBr 9 (mkBr 10
  (mkSt 31 2 0 0 3 148 0) (mkSt 31 18 0 0 3 25 0)) (mkBr 10 (mkSt 31 10 0 0 3 24 0)
  (mkSt 31 26 0 0 3 423 0)))) (mkBr 9 (mkBr 10 (mkSt 31 6 0 0 3 368 0) (mkSt 31 22 0 0 3 420 0))
  (mkBr 10 (mkSt 31 14 0 0 3 416 0) (mkSt 31 30 0 0 3 427 0)))) (mkBr 8 (mkBr 3 (mkBr 15
  (mkSt 23 3 0 0 3 358 0) (mkSt 23 3 8 0 2 359 0)) (mkBr 9 (mkBr 10 (mkSt 31 3 0 0 3 396 0)
  (mkSt 31 19 0 0 3 418 0)) (mkBr 10 (mkSt 31 11 0 0 3 414 0) (mkSt 31 27 0 0 3 424 0)))) (mkBr 9
  (mkBr 10 (mkSt 31 7 0 0 3 413 0) (mkSt 31 23 0 0 3 421 0)) (mkBr 10 (mkSt 31 15 0 0 3 417 0)
  (mkSt 31 31 0 0 4 428 0))))

private def p5Sub7 : StateTrie := mkBr 7 p5Sub7L p5Sub7R

private def p5Trie : StateTrie :=
  .branch 0
    (.branch 19 (.branch 2 p5Sub0 p5Sub1) (.branch 21 p5Sub2 p5Sub3))
    (.branch 2 (.branch 21 p5Sub4 p5Sub5) (.branch 4 p5Sub6 p5Sub7))

/-! ### 3. Four-Row Cylinder and Grid Theorems (`pathGraph 4`) -/

private lemma p4_adj_ok : checkAdjMatch (pathGraph 4) (pathAdjB 4) = true := by decide
private lemma p4_pareto_0 : checkParetoCoversAllCols 4 (pathAdjB 4) p4Moves 0 = true := by decide
private lemma p4_pareto_1 : checkParetoCoversAllCols 4 (pathAdjB 4) p4Moves 1 = true := by decide
private lemma p4_pareto_2 : checkParetoCoversAllCols 4 (pathAdjB 4) p4Moves 2 = true := by decide
private lemma p4_grp_ok : checkGroupAndMoves 4 [] p4Moves = true := by decide
private lemma p4_root_ok : checkAutoRoot 4 [] p4Trie = true := by decide

private lemma p4_sub0_ok :
    p4Sub0.all (checkAutoTrans 4 5 4 1 10 4 [] p4Moves p4Trie) = true := by decide
private lemma p4_sub1_ok :
    p4Sub1.all (checkAutoTrans 4 5 4 1 10 4 [] p4Moves p4Trie) = true := by decide
private lemma p4_sub2_ok :
    p4Sub2.all (checkAutoTrans 4 5 4 1 10 4 [] p4Moves p4Trie) = true := by decide
private lemma p4_sub3_ok :
    p4Sub3.all (checkAutoTrans 4 5 4 1 10 4 [] p4Moves p4Trie) = true := by decide

private lemma p4_trans_ok :
    p4Trie.all (checkAutoTrans 4 5 4 1 10 4 [] p4Moves p4Trie) = true :=
  StateTrie.all_branch_of_eq_true
    (StateTrie.all_branch_of_eq_true p4_sub0_ok p4_sub1_ok)
    (StateTrie.all_branch_of_eq_true p4_sub2_ok p4_sub3_ok)

private theorem limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph_ge {n : ℕ}
    (hn : 3 ≤ n) :
    8 * (n / 10) + pathFourCycleRes (n % 10) ≤
      (pathGraph 4 □ cycleGraph n).limitedBroadcastDomNum 2 := by
  obtain ⟨c, sl, hc_le, h5c, hcongr⟩ :=
    exists_automaton_slack_congr (by decide) (by decide) (by omega : 1 ≤ n) (by decide)
      p4_adj_ok (forall_checkParetoCoversAllCols p4_pareto_0 p4_pareto_1 p4_pareto_2)
      p4_grp_ok p4_root_ok p4_trans_ok
  have hmod : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
      n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0, pathFourCycleRes_zero]; omega
  · rw [h1, pathFourCycleRes_one]
    have hsl2 : 2 ≤ sl := by
      by_contra hlt
      have hmod0 := hcongr (by omega)
      omega
    omega
  · rw [h2, pathFourCycleRes_two]; omega
  · rw [h3, pathFourCycleRes_three]; omega
  · rw [h4, pathFourCycleRes_four]; omega
  · rw [h5, pathFourCycleRes_five]
    have hsl1 : 1 ≤ sl := by
      by_contra hlt
      have hmod0 := hcongr (by omega)
      omega
    omega
  · rw [h6, pathFourCycleRes_six]; omega
  · rw [h7, pathFourCycleRes_seven]; omega
  · rw [h8, pathFourCycleRes_eight]; omega
  · rw [h9, pathFourCycleRes_nine]; omega

/-- For every `3 ≤ n`, the `2`-limited broadcast domination number of `pathGraph 4 □ cycleGraph n`
equals `8 * (n / 10) + pathFourCycleRes (n % 10)`. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph 4 □ cycleGraph n).limitedBroadcastDomNum 2 =
      8 * (n / 10) + pathFourCycleRes (n % 10) :=
  le_antisymm
    (limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph_le hn)
    (limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph_ge hn)

/-- For every `4 ≤ n`, `8 * (n / 10) + pathFourCycleRes (n % 10)` is a lower bound on the
`2`-limited broadcast domination number of `pathGraph 4 □ pathGraph n`. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_ge {n : ℕ} (hn : 4 ≤ n) :
    8 * (n / 10) + pathFourCycleRes (n % 10) ≤
      (pathGraph 4 □ pathGraph n).limitedBroadcastDomNum 2 :=
  (limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph (by omega : 3 ≤ n)).symm.trans_le
    (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right (pathGraph 4) n 2)

/-- Lower and upper bounds sandwiching `(pathGraph 4 □ pathGraph n).limitedBroadcastDomNum 2`
between `8 * (n / 10) + pathFourCycleRes (n % 10)` and `8 * (n / 10) + pathFourPathRes (n % 10)`
for all `4 ≤ n`. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_bounds {n : ℕ} (hn : 4 ≤ n) :
    8 * (n / 10) + pathFourCycleRes (n % 10) ≤
        (pathGraph 4 □ pathGraph n).limitedBroadcastDomNum 2 ∧
      (pathGraph 4 □ pathGraph n).limitedBroadcastDomNum 2 ≤
        8 * (n / 10) + pathFourPathRes (n % 10) :=
  ⟨limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_ge hn,
    limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_le hn⟩

/-- Periodically optimal exact values on `pathGraph 4 □ pathGraph n`: for all `4 ≤ n` with
`n % 10 ∈ {1, 4, 5, 9}`, the `2`-limited broadcast domination number equals
`8 * (n / 10) + pathFourCycleRes (n % 10)`. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_of_mod {n : ℕ} (hn : 4 ≤ n)
    (hmod : n % 10 = 1 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 9) :
    (pathGraph 4 □ pathGraph n).limitedBroadcastDomNum 2 =
      8 * (n / 10) + pathFourCycleRes (n % 10) := by
  obtain ⟨hge, hle⟩ := limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_bounds hn
  refine le_antisymm ?_ hge
  rcases hmod with h1 | h4 | h5 | h9
  · simpa [h1] using hle
  · simpa [h4] using hle
  · simpa [h5] using hle
  · simpa [h9] using hle

/-! ### 4. Five-Row Cylinder and Grid Theorems (`pathGraph 5`) -/

private lemma p5_adj_ok : checkAdjMatch (pathGraph 5) (pathAdjB 5) = true := by decide
private lemma p5_pareto_0 : checkParetoCoversAllCols 5 (pathAdjB 5) p5Moves 0 = true := by decide
private lemma p5_pareto_1 : checkParetoCoversAllCols 5 (pathAdjB 5) p5Moves 1 = true := by decide
private lemma p5_pareto_2 : checkParetoCoversAllCols 5 (pathAdjB 5) p5Moves 2 = true := by decide
private lemma p5_grp_ok : checkGroupAndMoves 5 [] p5Moves = true := by decide
private lemma p5_root_ok : checkAutoRoot 5 [] p5Trie = true := by decide

private lemma p5_sub0L_ok :
    p5Sub0L.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub0R_ok :
    p5Sub0R.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub0_ok :
    p5Sub0.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true :=
  StateTrie.all_branch_of_eq_true p5_sub0L_ok p5_sub0R_ok

private lemma p5_sub1L_ok :
    p5Sub1L.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub1R_ok :
    p5Sub1R.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub1_ok :
    p5Sub1.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true :=
  StateTrie.all_branch_of_eq_true p5_sub1L_ok p5_sub1R_ok

private lemma p5_sub2_ok :
    p5Sub2.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub3_ok :
    p5Sub3.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub4_ok :
    p5Sub4.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub5_ok :
    p5Sub5.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub6_ok :
    p5Sub6.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide

private lemma p5_sub7L_ok :
    p5Sub7L.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub7R_ok :
    p5Sub7R.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true := by decide
private lemma p5_sub7_ok :
    p5Sub7.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true :=
  StateTrie.all_branch_of_eq_true p5_sub7L_ok p5_sub7R_ok

private lemma p5_trans_ok :
    p5Trie.all (checkAutoTrans 5 1 1 0 2 0 [] p5Moves p5Trie) = true :=
  StateTrie.all_branch_of_eq_true
    (StateTrie.all_branch_of_eq_true
      (StateTrie.all_branch_of_eq_true p5_sub0_ok p5_sub1_ok)
      (StateTrie.all_branch_of_eq_true p5_sub2_ok p5_sub3_ok))
    (StateTrie.all_branch_of_eq_true
      (StateTrie.all_branch_of_eq_true p5_sub4_ok p5_sub5_ok)
      (StateTrie.all_branch_of_eq_true p5_sub6_ok p5_sub7_ok))

private theorem limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_ge {n : ℕ}
    (hn : 3 ≤ n) :
    n + n % 2 ≤ (pathGraph 5 □ cycleGraph n).limitedBroadcastDomNum 2 := by
  obtain ⟨c, sl, hc_le, h1c, hcongr⟩ :=
    exists_automaton_slack_congr (by decide) (by decide) (by omega : 1 ≤ n) (by decide)
      p5_adj_ok (forall_checkParetoCoversAllCols p5_pareto_0 p5_pareto_1 p5_pareto_2)
      p5_grp_ok p5_root_ok p5_trans_ok
  have hmod2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod2 with h0 | h1
  · omega
  · have hsl1 : 1 ≤ sl := by
      by_contra hlt
      have hmod0 := hcongr (by omega)
      omega
    omega

/-- For every `3 ≤ n`, the `2`-limited broadcast domination number of `pathGraph 5 □ cycleGraph n`
equals `n + n % 2`. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph 5 □ cycleGraph n).limitedBroadcastDomNum 2 = n + n % 2 :=
  le_antisymm
    (limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_le hn)
    (limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_ge hn)

/-- For every `5 ≤ n`, the `2`-limited broadcast domination number of `pathGraph 5 □ pathGraph n`
satisfies `n + n % 2 ≤ (pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2 ≤ n + 1`. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_bounds {n : ℕ} (hn : 5 ≤ n) :
    n + n % 2 ≤ (pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2 ∧
      (pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2 ≤ n + 1 :=
  ⟨(limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph (by omega : 3 ≤ n)).symm.trans_le
      (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right (pathGraph 5) n 2),
    limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_le (by omega)⟩

/-- For every odd `5 ≤ n`, `(pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2 = n + 1`. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_of_odd {n : ℕ} (hn : 5 ≤ n)
    (hodd : n % 2 = 1) :
    (pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2 = n + 1 := by
  obtain ⟨hge, hle⟩ := limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_bounds hn
  omega

/-- For every even `5 ≤ n`, `(pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2` equals either
`n` or `n + 1`. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_of_even {n : ℕ} (hn : 5 ≤ n)
    (heven : n % 2 = 0) :
    (pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2 = n ∨
      (pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2 = n + 1 := by
  obtain ⟨hge, hle⟩ := limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_bounds hn
  omega

/-! ### 5. Concrete Evaluations on Non-Degenerate Grids and Cylinders -/

/-- Exact evaluation $\gamma_{b,2}(P_4 \mathbin{\square} C_{21}) = 18$. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph_twentyOne :
    (pathGraph 4 □ cycleGraph 21).limitedBroadcastDomNum 2 = 18 := by
  rw [limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph (by decide)]; rfl

/-- Exact evaluation $\gamma_{b,2}(P_4 \mathbin{\square} P_{21}) = 18$. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_twentyOne :
    (pathGraph 4 □ pathGraph 21).limitedBroadcastDomNum 2 = 18 := by
  rw [limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_of_mod (by decide) (by decide)]; rfl

/-- Exact evaluation $\gamma_{b,2}(P_4 \mathbin{\square} P_{25}) = 21$. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_twentyFive :
    (pathGraph 4 □ pathGraph 25).limitedBroadcastDomNum 2 = 21 := by
  rw [limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_of_mod (by decide) (by decide)]; rfl

/-- Exact evaluation $\gamma_{b,2}(P_5 \mathbin{\square} C_{22}) = 22$. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_twentyTwo :
    (pathGraph 5 □ cycleGraph 22).limitedBroadcastDomNum 2 = 22 := by
  rw [limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph (by decide)]

/-- Exact evaluation $\gamma_{b,2}(P_5 \mathbin{\square} C_{23}) = 24$. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_twentyThree :
    (pathGraph 5 □ cycleGraph 23).limitedBroadcastDomNum 2 = 24 := by
  rw [limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph (by decide)]

/-- Exact evaluation $\gamma_{b,2}(P_5 \mathbin{\square} P_{23}) = 24$. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_twentyThree :
    (pathGraph 5 □ pathGraph 23).limitedBroadcastDomNum 2 = 24 :=
  limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_of_odd (by decide) (by decide)

end Papers.arxiv_2110_08943
