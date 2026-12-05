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

public import Papers.arxiv_2110_08943.Defs

import Papers.arxiv_2110_08943.PeriodicTilings

/-!
# Constructive Upper Bounds for `2`-Limited Broadcast Domination on Grid Graphs

Constructs explicit periodic and spliced `2`-limited dominating broadcasts and proves all twelve
constructive upper bounds on planar grid, cylinder, and torus graphs in `arXiv:2110.08943`
(`arXiv:2110.08943`), under standard Lean axioms inside
`namespace Papers.arxiv_2110_08943`:
$P_m \mathbin{\square} C_3$, $C_3 \mathbin{\square} C_n$, $P_m \mathbin{\square} C_4$,
$C_4 \mathbin{\square} C_n$, $P_m \mathbin{\square} C_5$, $C_5 \mathbin{\square} C_n$,
$P_m \mathbin{\square} C_6$, $C_6 \mathbin{\square} C_n$, $P_4 \mathbin{\square} P_n$,
$P_4 \mathbin{\square} C_n$, $P_5 \mathbin{\square} P_n$, and $P_5 \mathbin{\square} C_n$.

## Main declarations

- **Cylinder and torus upper bounds**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_three_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_four_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_five_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_five_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph_le`.
- **Four-row and five-row grid and cylinder upper bounds**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_le`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943`):
- ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_le`.
- ``, `` (upper bounds):
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_three_le`.
- ``, `` (upper bounds):
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_four_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_le`.
- ``, `` (upper bounds):
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_five_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_five_le`.
- ``, `` (upper bounds):
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_le`.
- ``, ``, ``,
  `` (upper bounds):
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_le`.
- ``, `` (upper bounds):
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_le`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Three-Row and Four-Row Cylinder and Torus Upper Bounds -/

/-- Constructive upper bound $\gamma_{b,2}(P_m \mathbin{\square} C_3) \le \lceil 2m / 3 \rceil$
for all `3 ≤ m`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_three_le {m : ℕ} (hm : 3 ≤ m) :
    (pathGraph m □ cycleGraph 3).limitedBroadcastDomNum 2 ≤ (2 * m + 2) / 3 := by
  rw [limitedBroadcastDomNum_boxProd_comm]
  change (rowGraph true 3 □ pathGraph m).limitedBroadcastDomNum 2 ≤ (2 * m + 2) / 3
  let q := (m - 3) / 3
  have hmod : (m - 3) % 3 = 0 ∨ (m - 3) % 3 = 1 ∨ (m - 3) % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact path_tile_bound (L_len := 0) (P := 3) (R_len := 3) (q := q)
      (L := []) (T := [(0, 1, 2)]) (R := [(0, 1, 2)]) (by decide)
      (by dsimp [q]; omega) (by change 0 + q * 2 + 2 ≤ _; dsimp [q]; omega)
  · exact path_tile_bound (L_len := 0) (P := 3) (R_len := 4) (q := q)
      (L := []) (T := [(0, 1, 2)]) (R := [(0, 1, 2), (0, 3, 1)]) (by decide)
      (by dsimp [q]; omega) (by change 0 + q * 2 + 3 ≤ _; dsimp [q]; omega)
  · exact path_tile_bound (L_len := 0) (P := 3) (R_len := 5) (q := q)
      (L := []) (T := [(0, 1, 2)]) (R := [(0, 1, 2), (0, 3, 2)]) (by decide)
      (by dsimp [q]; omega) (by change 0 + q * 2 + 4 ≤ _; dsimp [q]; omega)

/-- Constructive upper bound $\gamma_{b,2}(C_3 \mathbin{\square} C_n) \le \lceil 2n / 3 \rceil$
for all `3 ≤ n`. -/
theorem limitedBroadcastDomNum_cycleGraph_three_boxProd_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2 ≤ (2 * n + 2) / 3 :=
  (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right (cycleGraph 3) n 2).trans
    ((limitedBroadcastDomNum_boxProd_comm (cycleGraph 3) (pathGraph n) 2).trans_le
      (limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_three_le hn))

/-- Constructive upper bound for $\gamma_{b,2}(P_m \mathbin{\square} C_4)$ for all `3 ≤ m`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_le {m : ℕ} (hm : 3 ≤ m) :
    (pathGraph m □ cycleGraph 4).limitedBroadcastDomNum 2 ≤
      4 * (m / 6) + pathCycleFourUpperRes (m % 6) := by
  rw [limitedBroadcastDomNum_boxProd_comm]
  change (rowGraph true 4 □ pathGraph m).limitedBroadcastDomNum 2 ≤
    4 * (m / 6) + pathCycleFourUpperRes (m % 6)
  let q := (m - 3) / 6
  let L : List BPt := [(0, 0, 1)]
  let T : List BPt := [(2, 1, 2), (0, 4, 2)]
  have hmod : (m - 3) % 6 = 0 ∨ (m - 3) % 6 = 1 ∨ (m - 3) % 6 = 2 ∨
      (m - 3) % 6 = 3 ∨ (m - 3) % 6 = 4 ∨ (m - 3) % 6 = 5 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
  · have hm6 : m % 6 = 3 := by omega
    rw [hm6, pathCycleFourUpperRes_three]
    exact path_tile_bound (L_len := 1) (P := 6) (R_len := 2) (q := q)
      (L := L) (T := T) (R := [(2, 1, 2)]) (by decide)
      (by dsimp [q]; omega) (by change 1 + q * 4 + 2 ≤ _; dsimp [q]; omega)
  · have hm6 : m % 6 = 4 := by omega
    rw [hm6, pathCycleFourUpperRes_four]
    exact path_tile_bound (L_len := 1) (P := 6) (R_len := 3) (q := q)
      (L := L) (T := T) (R := [(2, 1, 2), (0, 2, 1)]) (by decide)
      (by dsimp [q]; omega) (by change 1 + q * 4 + 3 ≤ _; dsimp [q]; omega)
  · have hm6 : m % 6 = 5 := by omega
    rw [hm6, pathCycleFourUpperRes_five]
    exact path_tile_bound (L_len := 1) (P := 6) (R_len := 4) (q := q)
      (L := L) (T := T) (R := [(2, 1, 2), (0, 3, 1)]) (by decide)
      (by dsimp [q]; omega) (by change 1 + q * 4 + 3 ≤ _; dsimp [q]; omega)
  · have hm6 : m % 6 = 0 := by omega
    rw [hm6, pathCycleFourUpperRes_zero]
    exact path_tile_bound (L_len := 1) (P := 6) (R_len := 5) (q := q)
      (L := L) (T := T) (R := [(2, 1, 2), (0, 4, 2)]) (by decide)
      (by dsimp [q]; omega) (by change 1 + q * 4 + 4 ≤ _; dsimp [q]; omega)
  · have hm6 : m % 6 = 1 := by omega
    rw [hm6, pathCycleFourUpperRes_one]
    exact path_tile_bound (L_len := 1) (P := 6) (R_len := 6) (q := q)
      (L := L) (T := T) (R := [(2, 1, 2), (0, 4, 2), (2, 5, 1)]) (by decide)
      (by dsimp [q]; omega) (by change 1 + q * 4 + 5 ≤ _; dsimp [q]; omega)
  · have hm6 : m % 6 = 2 := by omega
    rw [hm6, pathCycleFourUpperRes_two]
    exact path_tile_bound (L_len := 1) (P := 6) (R_len := 7) (q := q)
      (L := L) (T := T) (R := [(2, 1, 2), (0, 4, 2), (2, 6, 1)]) (by decide)
      (by dsimp [q]; omega) (by change 1 + q * 4 + 5 ≤ _; dsimp [q]; omega)

/-- Constructive upper bound for $\gamma_{b,2}(C_4 \mathbin{\square} C_n)$ for all `4 ≤ n`. -/
theorem limitedBroadcastDomNum_cycleGraph_four_boxProd_cycleGraph_le {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph 4 □ cycleGraph n).limitedBroadcastDomNum 2 ≤
      4 * (n / 6) + cycleFourRes (n % 6) := by
  have hsub := (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right (cycleGraph 4) n 2)
    |>.trans ((limitedBroadcastDomNum_boxProd_comm (cycleGraph 4) (pathGraph n) 2).trans_le
      (limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_four_le (by omega)))
  have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
  · rw [h0, cycleFourRes_zero]
    let q := (n - 6) / 6
    let T : List BPt := [(0, 0, 2), (2, 3, 2)]
    exact cycle_splice_bound (isCycle := true) (S_len := 6) (P := 6) (q := q)
      (S := T) (T := T) (by decide) (by dsimp [q]; omega)
      (by change 4 + q * 4 ≤ _; dsimp [q]; omega)
  · simpa [h1] using hsub
  · simpa [h2] using hsub
  · simpa [h3] using hsub
  · by_cases hn4 : n = 4
    · subst hn4
      exact domNum_le_of_coversCycleFixedB (isCycle := true) (m := 4) (n := 4)
        (pts := [(0, 0, 2), (2, 2, 1)]) (by decide)
    · rw [h4, cycleFourRes_four]
      let q := (n - 10) / 6
      exact cycle_splice_bound (isCycle := true) (S_len := 10) (P := 6) (q := q)
        (S := [(0, 0, 2), (2, 3, 2), (0, 5, 1), (2, 7, 2)])
        (T := [(0, 0, 2), (2, 3, 2)]) (by decide) (by dsimp [q]; omega)
        (by change 7 + q * 4 ≤ _; dsimp [q]; omega)
  · simpa [h5] using hsub

/-! ### 2. Five-Row and Six-Row Cylinder and Torus Upper Bounds -/

/-- Constructive upper bound $\gamma_{b,2}(P_m \mathbin{\square} C_5) \le m + 1$ for all
`3 ≤ m`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_five_le {m : ℕ} (hm : 3 ≤ m) :
    (pathGraph m □ cycleGraph 5).limitedBroadcastDomNum 2 ≤ m + 1 := by
  rw [limitedBroadcastDomNum_boxProd_comm]
  change (rowGraph true 5 □ pathGraph m).limitedBroadcastDomNum 2 ≤ m + 1
  by_cases hm8 : m < 8
  · have hcases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact domNum_le_of_coversPathFixedB (isCycle := true) (m := 5) (n := 3)
        (pts := [(0, 1, 2), (2, 1, 1), (3, 1, 1)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := true) (m := 5) (n := 4)
        (pts := [(1, 0, 2), (3, 2, 1), (4, 2, 1), (1, 3, 1)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := true) (m := 5) (n := 5)
        (pts := [(2, 0, 1), (4, 1, 2), (1, 3, 1), (2, 3, 1), (4, 4, 1)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := true) (m := 5) (n := 6)
        (pts := [(2, 0, 1), (4, 1, 2), (1, 3, 1), (2, 3, 1), (4, 5, 2)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := true) (m := 5) (n := 7)
        (pts := [(2, 0, 1), (4, 1, 2), (1, 3, 1), (2, 3, 1), (4, 5, 2), (2, 6, 1)]) (by decide)
  · let q := (m - 8) / 4
    let L : List BPt := [(4, 0, 1), (1, 1, 1), (2, 2, 2)]
    let T : List BPt := [(0, 0, 2), (2, 2, 2)]
    have hmod : (m - 8) % 4 = 0 ∨ (m - 8) % 4 = 1 ∨ (m - 8) % 4 = 2 ∨ (m - 8) % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · exact path_tile_bound (L_len := 4) (P := 4) (R_len := 4) (q := q)
        (L := L) (T := T) (R := [(0, 1, 2), (4, 1, 2), (2, 3, 1)]) (by decide)
        (by dsimp [q]; omega) (by change 4 + q * 4 + 5 ≤ _; dsimp [q]; omega)
    · exact path_tile_bound (L_len := 4) (P := 4) (R_len := 5) (q := q)
        (L := L) (T := T) (R := [(0, 1, 2), (4, 1, 2), (2, 4, 2)]) (by decide)
        (by dsimp [q]; omega) (by change 4 + q * 4 + 6 ≤ _; dsimp [q]; omega)
    · exact path_tile_bound (L_len := 4) (P := 4) (R_len := 6) (q := q)
        (L := L) (T := T) (R := [(0, 1, 2), (4, 1, 2), (2, 4, 2), (4, 5, 1)]) (by decide)
        (by dsimp [q]; omega) (by change 4 + q * 4 + 7 ≤ _; dsimp [q]; omega)
    · exact path_tile_bound (L_len := 4) (P := 4) (R_len := 7) (q := q)
        (L := L) (T := T) (R := [(0, 1, 2), (4, 1, 2), (2, 4, 2), (4, 6, 2)]) (by decide)
        (by dsimp [q]; omega) (by change 4 + q * 4 + 8 ≤ _; dsimp [q]; omega)

/-- Constructive upper bound $\gamma_{b,2}(C_5 \mathbin{\square} C_n) \le n$ for all `5 ≤ n`. -/
theorem limitedBroadcastDomNum_cycleGraph_five_boxProd_cycleGraph_le {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph 5 □ cycleGraph n).limitedBroadcastDomNum 2 ≤ n := by
  let T : List BPt := [(0, 0, 2), (2, 2, 2)]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · let q := (n - 4) / 4
    exact cycle_splice_bound (isCycle := true) (S_len := 4) (P := 4) (q := q)
      (S := T) (T := T) (by decide) (by dsimp [q]; omega)
      (by change 4 + q * 4 ≤ _; dsimp [q]; omega)
  · let q := (n - 5) / 4
    exact cycle_splice_bound (isCycle := true) (S_len := 5) (P := 4) (q := q)
      (S := [(4, 0, 1), (0, 1, 2), (2, 3, 2)]) (T := T) (by decide) (by dsimp [q]; omega)
      (by change 5 + q * 4 ≤ _; dsimp [q]; omega)
  · let q := (n - 6) / 4
    exact cycle_splice_bound (isCycle := true) (S_len := 6) (P := 4) (q := q)
      (S := [(0, 1, 2), (4, 1, 2), (2, 4, 2)]) (T := T) (by decide) (by dsimp [q]; omega)
      (by change 6 + q * 4 ≤ _; dsimp [q]; omega)
  · by_cases hn7 : n = 7
    · subst hn7
      exact domNum_le_of_coversCycleFixedB (isCycle := true) (m := 5) (n := 7)
        (pts := [(4, 1, 1), (2, 2, 1), (0, 3, 1), (3, 5, 2), (1, 6, 2)]) (by decide)
    · let q := (n - 11) / 4
      exact cycle_splice_bound (isCycle := true) (S_len := 11) (P := 4) (q := q)
        (S := [(4, 0, 1), (0, 1, 2), (2, 3, 2), (0, 6, 2), (4, 6, 2), (2, 9, 2)]) (T := T)
        (by decide) (by dsimp [q]; omega) (by change 11 + q * 4 ≤ _; dsimp [q]; omega)

/-- Constructive upper bound $\gamma_{b,2}(P_m \mathbin{\square} C_6) \le m + 1$ for all
`3 ≤ m`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_le {m : ℕ} (hm : 3 ≤ m) :
    (pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2 ≤ m + 1 := by
  rw [limitedBroadcastDomNum_boxProd_comm]
  change (rowGraph true 6 □ pathGraph m).limitedBroadcastDomNum 2 ≤ m + 1
  let q := (m - 3) / 4
  let T : List BPt := [(0, 0, 2), (3, 2, 2)]
  have hmod : (m - 3) % 4 = 0 ∨ (m - 3) % 4 = 1 ∨ (m - 3) % 4 = 2 ∨ (m - 3) % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · exact path_tile_bound (L_len := 0) (P := 4) (R_len := 3) (q := q)
      (L := []) (T := T) (R := [(0, 0, 2), (3, 2, 2)]) (by decide)
      (by dsimp [q]; omega) (by change 0 + q * 4 + 4 ≤ _; dsimp [q]; omega)
  · exact path_tile_bound (L_len := 0) (P := 4) (R_len := 4) (q := q)
      (L := []) (T := T) (R := [(0, 0, 2), (3, 2, 2), (0, 3, 1)]) (by decide)
      (by dsimp [q]; omega) (by change 0 + q * 4 + 5 ≤ _; dsimp [q]; omega)
  · exact path_tile_bound (L_len := 0) (P := 4) (R_len := 5) (q := q)
      (L := []) (T := T) (R := [(0, 0, 2), (3, 2, 2), (0, 4, 2)]) (by decide)
      (by dsimp [q]; omega) (by change 0 + q * 4 + 6 ≤ _; dsimp [q]; omega)
  · exact path_tile_bound (L_len := 0) (P := 4) (R_len := 6) (q := q)
      (L := []) (T := T) (R := [(0, 0, 2), (3, 2, 2), (0, 4, 2), (3, 5, 1)]) (by decide)
      (by dsimp [q]; omega) (by change 0 + q * 4 + 7 ≤ _; dsimp [q]; omega)

/-- Constructive upper bound for $\gamma_{b,2}(C_6 \mathbin{\square} C_n)$ for all `6 ≤ n`. -/
theorem limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph_le {n : ℕ} (hn : 6 ≤ n) :
    (cycleGraph 6 □ cycleGraph n).limitedBroadcastDomNum 2 ≤
      n + if n % 4 = 0 then 0 else 1 := by
  split_ifs with h0
  · rw [Nat.add_zero]
    let q := (n - 4) / 4
    let T : List BPt := [(0, 0, 2), (3, 2, 2)]
    exact cycle_splice_bound (isCycle := true) (S_len := 4) (P := 4) (q := q)
      (S := T) (T := T) (by decide) (by dsimp [q]; omega)
      (by change 4 + q * 4 ≤ _; dsimp [q]; omega)
  · exact (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right (cycleGraph 6) n 2).trans
      ((limitedBroadcastDomNum_boxProd_comm (cycleGraph 6) (pathGraph n) 2).trans_le
        (limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_le (by omega)))

/-! ### 3. Four-Row and Five-Row Grid and Cylinder Upper Bounds -/

private def p4Tile : List BPt :=
  [(1, 0, 2), (3, 2, 1), (0, 3, 1), (2, 5, 2), (0, 7, 1), (3, 8, 1)]

private def p4LeftCap : List BPt := [(2, 0, 1), (0, 1, 1), (3, 2, 1)]

/-- Constructive upper bound for $\gamma_{b,2}(P_4 \mathbin{\square} P_n)$ for all `4 ≤ n`. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_le {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph 4 □ pathGraph n).limitedBroadcastDomNum 2 ≤
      8 * (n / 10) + pathFourPathRes (n % 10) := by
  change (rowGraph false 4 □ pathGraph n).limitedBroadcastDomNum 2 ≤ _
  by_cases hn10 : n < 10
  · have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact domNum_le_of_coversPathFixedB (isCycle := false) (m := 4) (n := 4)
        (pts := [(1, 0, 1), (3, 1, 1), (0, 2, 1), (2, 3, 1)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := false) (m := 4) (n := 5)
        (pts := [(2, 0, 1), (0, 2, 2), (3, 2, 1), (2, 4, 1)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := false) (m := 4) (n := 6)
        (pts := [(2, 1, 2), (0, 2, 2), (3, 4, 1), (1, 5, 1)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := false) (m := 4) (n := 7)
        (pts := [(1, 0, 1), (3, 1, 1), (0, 2, 1), (2, 4, 2), (1, 6, 2)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := false) (m := 4) (n := 8)
        (pts := [(1, 0, 1), (3, 1, 1), (0, 2, 1), (2, 4, 2), (1, 6, 2), (3, 7, 1)]) (by decide)
    · exact domNum_le_of_coversPathFixedB (isCycle := false) (m := 4) (n := 9)
        (pts := [(1, 0, 1), (3, 1, 1), (0, 2, 1), (2, 4, 2), (0, 6, 1), (3, 7, 1), (1, 8, 1)])
        (by decide)
  · let q := (n - 10) / 10
    have hmod : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
        n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
    rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · rw [h0, pathFourPathRes_zero]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 6) (q := q) (L := p4LeftCap)
        (T := p4Tile) (R := [(1, 0, 2), (0, 3, 1), (3, 3, 2), (1, 5, 1)]) (by decide)
        (by dsimp [q]; omega) (by change 3 + q * 8 + 6 ≤ _; dsimp [q]; omega)
    · rw [h1, pathFourPathRes_one]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 7) (q := q) (L := p4LeftCap)
        (T := p4Tile) (R := [(1, 0, 2), (3, 3, 2), (0, 4, 2), (2, 6, 1)]) (by decide)
        (by dsimp [q]; omega) (by change 3 + q * 8 + 7 ≤ _; dsimp [q]; omega)
    · rw [h2, pathFourPathRes_two]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 8) (q := q) (L := p4LeftCap)
        (T := p4Tile) (R := [(1, 0, 2), (3, 3, 2), (0, 4, 2), (2, 7, 2)]) (by decide)
        (by dsimp [q]; omega) (by change 3 + q * 8 + 8 ≤ _; dsimp [q]; omega)
    · rw [h3, pathFourPathRes_three]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 9) (q := q) (L := p4LeftCap)
        (T := p4Tile) (R := [(1, 0, 2), (3, 3, 2), (0, 4, 2), (2, 7, 2), (1, 8, 1)]) (by decide)
        (by dsimp [q]; omega) (by change 3 + q * 8 + 9 ≤ _; dsimp [q]; omega)
    · rw [h4, pathFourPathRes_four]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 10) (q := q) (L := p4LeftCap)
        (T := p4Tile)
        (R := [(1, 0, 2), (3, 2, 1), (0, 3, 1), (2, 5, 2), (0, 7, 1), (3, 8, 1), (1, 9, 1)])
        (by decide) (by dsimp [q]; omega) (by change 3 + q * 8 + 9 ≤ _; dsimp [q]; omega)
    · rw [h5, pathFourPathRes_five]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 11) (q := q) (L := p4LeftCap)
        (T := p4Tile)
        (R := [(1, 0, 2), (0, 3, 1), (3, 3, 2), (1, 6, 2), (3, 8, 1), (0, 9, 1), (2, 10, 1)])
        (by decide) (by dsimp [q]; omega) (by change 3 + q * 8 + 10 ≤ _; dsimp [q]; omega)
    · rw [h6, pathFourPathRes_six]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 12) (q := q) (L := p4LeftCap)
        (T := p4Tile)
        (R := [(1, 0, 2), (3, 3, 2), (0, 4, 2), (2, 7, 2), (0, 9, 1), (3, 10, 1), (1, 11, 1)])
        (by decide) (by dsimp [q]; omega) (by change 3 + q * 8 + 11 ≤ _; dsimp [q]; omega)
    · rw [h7, pathFourPathRes_seven]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 13) (q := q) (L := p4LeftCap)
        (T := p4Tile)
        (R := [(1, 0, 2), (3, 3, 2), (0, 4, 2), (2, 7, 2), (0, 10, 2), (3, 10, 1), (2, 12, 1)])
        (by decide) (by dsimp [q]; omega) (by change 3 + q * 8 + 12 ≤ _; dsimp [q]; omega)
    · rw [h8, pathFourPathRes_eight]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 14) (q := q) (L := p4LeftCap)
        (T := p4Tile)
        (R := [(1, 0, 2), (3, 3, 2), (0, 4, 2), (2, 7, 2), (0, 10, 2), (3, 11, 2), (1, 13, 1)])
        (by decide) (by dsimp [q]; omega) (by change 3 + q * 8 + 13 ≤ _; dsimp [q]; omega)
    · rw [h9, pathFourPathRes_nine]
      exact path_tile_bound (L_len := 4) (P := 10) (R_len := 15) (q := q) (L := p4LeftCap)
        (T := p4Tile)
        (R := [(1, 0, 2), (3, 2, 1), (0, 3, 1), (2, 5, 2), (0, 7, 1), (3, 8, 1),
          (1, 10, 2), (3, 12, 1), (0, 13, 1), (2, 14, 1)])
        (by decide) (by dsimp [q]; omega) (by change 3 + q * 8 + 13 ≤ _; dsimp [q]; omega)

/-- Constructive upper bound for $\gamma_{b,2}(P_4 \mathbin{\square} C_n)$ for all `3 ≤ n`. -/
theorem limitedBroadcastDomNum_pathGraph_four_boxProd_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph 4 □ cycleGraph n).limitedBroadcastDomNum 2 ≤
      8 * (n / 10) + pathFourCycleRes (n % 10) := by
  have hpath : 4 ≤ n →
      (pathGraph 4 □ cycleGraph n).limitedBroadcastDomNum 2 ≤
        8 * (n / 10) + pathFourPathRes (n % 10) := fun hn4 ↦
    (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right (pathGraph 4) n 2).trans
      (limitedBroadcastDomNum_pathGraph_four_boxProd_pathGraph_le hn4)
  have hmod : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
      n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0, pathFourCycleRes_zero]
    let q := (n - 10) / 10
    exact cycle_splice_bound (isCycle := false) (S_len := 10) (P := 10) (q := q)
      (S := p4Tile) (T := p4Tile) (by decide) (by dsimp [q]; omega)
      (by change 8 + q * 8 ≤ _; dsimp [q]; omega)
  · simpa [h1] using hpath (by omega)
  · rw [h2, pathFourCycleRes_two]
    let q := (n - 12) / 10
    exact cycle_splice_bound (isCycle := false) (S_len := 12) (P := 10) (q := q)
      (S := [(1, 0, 2), (3, 3, 2), (0, 4, 2), (2, 7, 2), (0, 9, 1), (3, 10, 1)])
      (T := p4Tile) (by decide) (by dsimp [q]; omega)
      (by change 10 + q * 8 ≤ _; dsimp [q]; omega)
  · by_cases hn3 : n = 3
    · subst hn3
      exact domNum_le_of_coversCycleFixedB (isCycle := false) (m := 4) (n := 3)
        (pts := [(0, 0, 1), (2, 0, 2)]) (by decide)
    · rw [h3, pathFourCycleRes_three]
      let q := (n - 13) / 10
      exact cycle_splice_bound (isCycle := false) (S_len := 13) (P := 10) (q := q)
        (S := [(1, 0, 2), (0, 3, 1), (3, 3, 2), (1, 6, 2), (2, 8, 2), (0, 10, 1), (3, 11, 1)])
        (T := p4Tile) (by decide) (by dsimp [q]; omega)
        (by change 11 + q * 8 ≤ _; dsimp [q]; omega)
  · simpa [h4] using hpath (by omega)
  · simpa [h5] using hpath (by omega)
  · by_cases hn6 : n = 6
    · subst hn6
      exact domNum_le_of_coversCycleFixedB (isCycle := false) (m := 4) (n := 6)
        (pts := [(0, 0, 2), (3, 0, 1), (2, 3, 2)]) (by decide)
    · rw [h6, pathFourCycleRes_six]
      let q := (n - 16) / 10
      exact cycle_splice_bound (isCycle := false) (S_len := 16) (P := 10) (q := q)
        (S := [(1, 0, 2), (3, 2, 1), (0, 3, 1), (2, 5, 2), (0, 8, 2), (3, 8, 1),
          (2, 11, 2), (0, 13, 1), (3, 14, 1)]) (T := p4Tile) (by decide)
        (by dsimp [q]; omega) (by change 13 + q * 8 ≤ _; dsimp [q]; omega)
  · by_cases hn7 : n = 7
    · subst hn7
      exact domNum_le_of_coversCycleFixedB (isCycle := false) (m := 4) (n := 7)
        (pts := [(1, 0, 2), (2, 2, 2), (0, 4, 1), (3, 5, 1)]) (by decide)
    · rw [h7, pathFourCycleRes_seven]
      let q := (n - 17) / 10
      exact cycle_splice_bound (isCycle := false) (S_len := 17) (P := 10) (q := q)
        (S := [(1, 0, 2), (3, 2, 1), (0, 3, 1), (2, 5, 2), (0, 7, 1), (3, 8, 1),
          (1, 10, 2), (2, 12, 2), (0, 14, 1), (3, 15, 1)]) (T := p4Tile) (by decide)
        (by dsimp [q]; omega) (by change 14 + q * 8 ≤ _; dsimp [q]; omega)
  · by_cases hn8 : n = 8
    · subst hn8
      exact domNum_le_of_coversCycleFixedB (isCycle := false) (m := 4) (n := 8)
        (pts := [(0, 1, 1), (2, 3, 2), (0, 5, 1), (1, 7, 1), (3, 7, 2)]) (by decide)
    · rw [h8, pathFourCycleRes_eight]
      let q := (n - 18) / 10
      exact cycle_splice_bound (isCycle := false) (S_len := 18) (P := 10) (q := q)
        (S := [(1, 0, 2), (3, 3, 2), (0, 4, 2), (2, 7, 2), (0, 10, 2), (3, 10, 1),
          (2, 13, 2), (0, 15, 1), (3, 16, 1)]) (T := p4Tile) (by decide)
        (by dsimp [q]; omega) (by change 15 + q * 8 ≤ _; dsimp [q]; omega)
  · simpa [h9] using hpath (by omega)

/-- Constructive upper bound $\gamma_{b,2}(P_5 \mathbin{\square} P_n) \le n + 1$ for all
`3 ≤ n`. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph 5 □ pathGraph n).limitedBroadcastDomNum 2 ≤ n + 1 := by
  change (rowGraph false 5 □ pathGraph n).limitedBroadcastDomNum 2 ≤ n + 1
  by_cases hn3 : n = 3
  · subst hn3
    exact domNum_le_of_coversPathFixedB (isCycle := false) (m := 5) (n := 3)
      (pts := [(0, 1, 1), (2, 1, 2), (4, 1, 1)]) (by decide)
  · let q := (n - 4) / 4
    let T : List BPt := [(2, 0, 2), (0, 2, 1), (4, 2, 1)]
    have hmod : (n - 4) % 4 = 0 ∨ (n - 4) % 4 = 1 ∨ (n - 4) % 4 = 2 ∨ (n - 4) % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · exact path_tile_bound (L_len := 0) (P := 4) (R_len := 4) (q := q)
        (L := []) (T := T) (R := [(2, 0, 2), (0, 2, 1), (4, 2, 1), (2, 3, 1)]) (by decide)
        (by dsimp [q]; omega) (by change 0 + q * 4 + 5 ≤ _; dsimp [q]; omega)
    · exact path_tile_bound (L_len := 0) (P := 4) (R_len := 5) (q := q)
        (L := []) (T := T) (R := [(2, 0, 2), (4, 2, 1), (0, 3, 2), (3, 4, 1)]) (by decide)
        (by dsimp [q]; omega) (by change 0 + q * 4 + 6 ≤ _; dsimp [q]; omega)
    · exact path_tile_bound (L_len := 0) (P := 4) (R_len := 6) (q := q)
        (L := []) (T := T) (R := [(2, 0, 2), (4, 2, 1), (0, 3, 2), (3, 5, 2)]) (by decide)
        (by dsimp [q]; omega) (by change 0 + q * 4 + 7 ≤ _; dsimp [q]; omega)
    · exact path_tile_bound (L_len := 0) (P := 4) (R_len := 7) (q := q)
        (L := []) (T := T) (R := [(2, 0, 2), (0, 3, 2), (4, 3, 2), (2, 6, 2)]) (by decide)
        (by dsimp [q]; omega) (by change 0 + q * 4 + 8 ≤ _; dsimp [q]; omega)

/-- Constructive upper bound $\gamma_{b,2}(P_5 \mathbin{\square} C_n) \le n + (n \bmod 2)$ for all
`3 ≤ n`. -/
theorem limitedBroadcastDomNum_pathGraph_five_boxProd_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph 5 □ cycleGraph n).limitedBroadcastDomNum 2 ≤ n + n % 2 := by
  have hmod2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod2 with h0 | h1
  · rw [h0, Nat.add_zero]
    let T : List BPt := [(2, 0, 2), (0, 2, 1), (4, 2, 1)]
    have hmod4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
    rcases hmod4 with h40 | h42
    · let q := (n - 4) / 4
      exact cycle_splice_bound (isCycle := false) (S_len := 4) (P := 4) (q := q)
        (S := T) (T := T) (by decide) (by dsimp [q]; omega)
        (by change 4 + q * 4 ≤ _; dsimp [q]; omega)
    · let q := (n - 6) / 4
      exact cycle_splice_bound (isCycle := false) (S_len := 6) (P := 4) (q := q)
        (S := [(2, 0, 2), (0, 3, 2), (4, 3, 2)]) (T := T) (by decide) (by dsimp [q]; omega)
        (by change 6 + q * 4 ≤ _; dsimp [q]; omega)
  · rw [h1]
    exact (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right (pathGraph 5) n 2).trans
      (limitedBroadcastDomNum_pathGraph_five_boxProd_pathGraph_le hn)

end Papers.arxiv_2110_08943
