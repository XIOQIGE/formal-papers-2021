module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tricia Muldoon Brown, "Maximum arrangements
   of nonattacking kings on the $2n\times 2n$ chessboard", arXiv:2111.10331 (v1),
   https://arxiv.org/abs/2111.10331. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10331.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Maximum Nonattacking King Arrangements and Odd-Board Uniqueness (`arXiv:2111.10331v1`)

Upper bounds from $2 \times 2$ square cliques, exact independence numbers for rectangular and
square chessboards via alternating odd-coordinate placements, uniqueness of maximum nonattacking
king arrangements on odd-side square boards, and concrete witnesses on $6 \times 6$, $7 \times 7$,
and $8 \times 8$ boards for Tricia Muldoon Brown, *Maximum arrangements of nonattacking kings on
the $2n \times 2n$ chessboard* (`arXiv:2111.10331v1`), formalized under standard Lean axioms on
canonical `Combinatorics.Chessboard` and `SimpleGraph` carriers.

## Main declarations

- `Papers.arxiv_2111_10331.twoByTwoSquare`,
  `Papers.arxiv_2111_10331.isClique_kingGraph_twoByTwoSquare`: every $2 \times 2$ square on a
  board forms a clique in `kingGraph`, so any independent set meets it in at most one cell.
- `Papers.arxiv_2111_10331.card_le_of_isIndepSet_kingGraph_rectBoard`,
  `Papers.arxiv_2111_10331.card_le_of_isIndepSet_kingGraph_squareBoard`: any nonattacking king
  set on `rectBoard p q` has size at most $\lceil p / 2 \rceil \lceil q / 2 \rceil$, and on
  `squareBoard N` at most $\lceil N / 2 \rceil^2$.
- `Papers.arxiv_2111_10331.alternatingKingsRect`,
  `Papers.arxiv_2111_10331.indepNum_kingGraph_rectBoard`,
  `Papers.arxiv_2111_10331.indepNum_kingGraph_squareBoard`,
  `Papers.arxiv_2111_10331.isMaximumIndepSet_kingGraph_rectBoard_iff`,
  `Papers.arxiv_2111_10331.isMaximumIndepSet_kingGraph_squareBoard_iff`: alternating
  odd-coordinate placements achieve the upper bound, pinning down `indepNum` and characterizing
  `IsMaximumIndepSet`.
- `Papers.arxiv_2111_10331.odd_fst_of_isMaximumIndepSet_kingGraph_strip_odd`,
  `Papers.arxiv_2111_10331.eq_alternatingKings_of_isMaximumIndepSet_odd`,
  `Papers.arxiv_2111_10331.indepSetCount_kingGraph_squareBoard_odd`: on odd-length $2 \times N$
  strips every maximum arrangement places kings exclusively in odd columns, and on odd
  $N \times N$ boards `alternatingKings N` is the unique maximum independent set, so
  `indepSetCount` equals $1$.
- `Papers.arxiv_2111_10331.nonAlternatingSixBoardKings`,
  `Papers.arxiv_2111_10331.two_le_indepSetCount_kingGraph_squareBoard_six`: concrete witnesses
  for $7 \times 7$ ($16$ kings, unique), $8 \times 8$ ($16$ kings), and a non-alternating $9$-king
  maximum arrangement on $6 \times 6$ demonstrating non-uniqueness on even boards.

## Source correspondence

- `KingsProblem.tex` (`arXiv:2111.10331v1`):
  - Section 1, Table 1 (``, lines 64–83): maximum king count
    $\lceil n / 2 \rceil^2$ and uniqueness ($1$ arrangement) when $n$ is odd.
  - Section 1 (line 85) & Figure 1 (``, lines 87–109): $2 \times 2$
    square clique bound, alternating placements, and $16$-king solutions on $7 \times 7$ and
    $8 \times 8$ boards.
  - Section 1 (lines 111–112): $2 \times n$ and $n \times 2$ strip argument, four-corner
    occupancy, and uniqueness of `alternatingKings N` for odd $N$.
  - Section 1, Figure 2 (``, lines 113–150): non-alternating maximum king
    arrangement on the $6 \times 6$ chessboard (`a3, a6, b1, c4, c6, d2, e5, f1, f3`).
-/

public section

namespace Papers.arxiv_2111_10331

open Combinatorics.Chessboard SimpleGraph

/-! ### $2 \times 2$ square cliques and upper bounds -/

/-- The $2 \times 2$ integer grid square $\{a, a + 1\} \times \{b, b + 1\}$ with lower-left corner
$(a, b) \in \mathbb{Z} \times \mathbb{Z}$. -/
def twoByTwoSquare (a b : ℤ) : Set (ℤ × ℤ) :=
  Set.Icc a (a + 1) ×ˢ Set.Icc b (b + 1)

/-- Explicit set definition of `twoByTwoSquare`. -/
theorem twoByTwoSquare_def (a b : ℤ) :
    twoByTwoSquare a b = Set.Icc a (a + 1) ×ˢ Set.Icc b (b + 1) := by rfl

/-- Membership coordinate inequalities for `twoByTwoSquare`. -/
@[simp, grind =]
theorem mem_twoByTwoSquare_iff {a b : ℤ} {z : ℤ × ℤ} :
    z ∈ twoByTwoSquare a b ↔ a ≤ z.1 ∧ z.1 ≤ a + 1 ∧ b ≤ z.2 ∧ z.2 ≤ b + 1 := by
  simp only [twoByTwoSquare_def, Set.mem_prod, Set.mem_Icc, and_assoc]

/-- Computable decidability of membership in `twoByTwoSquare a b`. -/
instance instDecidableMemTwoByTwoSquare (a b : ℤ) (z : ℤ × ℤ) :
    Decidable (z ∈ twoByTwoSquare a b) :=
  decidable_of_iff _ mem_twoByTwoSquare_iff.symm

/-- Every $2 \times 2$ square induces a clique in `kingGraph B`. -/
theorem isClique_kingGraph_twoByTwoSquare {B : Set (ℤ × ℤ)} (a b : ℤ) :
    (kingGraph B).IsClique {u : B | u.1 ∈ twoByTwoSquare a b} := by
  intro u hu v hv huv
  rw [kingGraph_adj, kingAdj_def, abs_le, abs_le]
  have hu' := mem_twoByTwoSquare_iff.mp hu
  have hv' := mem_twoByTwoSquare_iff.mp hv
  have hval : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  refine ⟨hval, ?_, ?_⟩ <;> omega

/-- Any nonattacking king arrangement contains at most one king in any $2 \times 2$ square. -/
theorem card_filter_twoByTwoSquare_le_one {B : Set (ℤ × ℤ)} {S : Finset B}
    (hS : (kingGraph B).IsIndepSet (S : Set B)) (a b : ℤ) :
    (S.filter (fun u : B ↦ u.1 ∈ twoByTwoSquare a b)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  by_contra huv
  have huS := (Finset.mem_filter.mp hu).1
  have hvS := (Finset.mem_filter.mp hv).1
  have huSq := (Finset.mem_filter.mp hu).2
  have hvSq := (Finset.mem_filter.mp hv).2
  exact hS huS hvS huv (isClique_kingGraph_twoByTwoSquare a b huSq hvSq huv)

private def twoByTwoBlockIndex {p q : ℕ} (u : rectBoard p q) :
    Fin ((p + 1) / 2) × Fin ((q + 1) / 2) :=
  have hu := mem_rectBoard_iff.mp u.2
  (⟨(u.1.1 - 1).toNat / 2, by omega⟩, ⟨(u.1.2 - 1).toNat / 2, by omega⟩)

private theorem mem_twoByTwoSquare_twoByTwoBlockIndex {p q : ℕ} (u : rectBoard p q) :
    u.1 ∈ twoByTwoSquare (2 * ((twoByTwoBlockIndex u).1.1 : ℤ) + 1)
      (2 * ((twoByTwoBlockIndex u).2.1 : ℤ) + 1) := by
  have hu := mem_rectBoard_iff.mp u.2
  rw [mem_twoByTwoSquare_iff]
  dsimp [twoByTwoBlockIndex]
  omega

/-- Every independent set of kings on `rectBoard p q` has cardinality at most
$\lceil p / 2 \rceil \cdot \lceil q / 2 \rceil = ((p + 1) / 2) \cdot ((q + 1) / 2)$. -/
theorem card_le_of_isIndepSet_kingGraph_rectBoard {p q : ℕ} {S : Finset (rectBoard p q)}
    (hS : (kingGraph (rectBoard p q)).IsIndepSet (S : Set (rectBoard p q))) :
    S.card ≤ ((p + 1) / 2) * ((q + 1) / 2) := by
  have hinj : Set.InjOn (twoByTwoBlockIndex (p := p) (q := q)) (S : Set (rectBoard p q)) := by
    intro u hu v hv hEq
    by_contra huv
    have huSq := mem_twoByTwoSquare_twoByTwoBlockIndex u
    have hvSq := mem_twoByTwoSquare_twoByTwoBlockIndex v
    rw [hEq] at huSq
    exact hS hu hv huv (isClique_kingGraph_twoByTwoSquare _ _ huSq hvSq huv)
  calc S.card
      = (S.image twoByTwoBlockIndex).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin ((p + 1) / 2) × Fin ((q + 1) / 2))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = ((p + 1) / 2) * ((q + 1) / 2) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Every independent set of kings on `squareBoard N` has cardinality at most
$\lceil N / 2 \rceil^2 = ((N + 1) / 2)^2$. -/
theorem card_le_of_isIndepSet_kingGraph_squareBoard {N : ℕ} {S : Finset (squareBoard N)}
    (hS : (kingGraph (squareBoard N)).IsIndepSet (S : Set (squareBoard N))) :
    S.card ≤ ((N + 1) / 2) ^ 2 := by
  rw [sq]
  exact card_le_of_isIndepSet_kingGraph_rectBoard (p := N) (q := N) hS

/-! ### Alternating odd-coordinate arrangements and exact independence numbers -/

/-- Alternating king placement on `rectBoard p q`, placing kings on all cells $(x, y)$ where both
$x$ and $y$ are odd integers in $\{1, \ldots, p\} \times \{1, \ldots, q\}$. -/
def alternatingKingsRect (p q : ℕ) : Finset (rectBoard p q) :=
  Finset.univ.filter (fun u : rectBoard p q ↦ u.1.1 % 2 = 1 ∧ u.1.2 % 2 = 1)

/-- Explicit finset filter definition of `alternatingKingsRect`. -/
theorem alternatingKingsRect_def (p q : ℕ) :
    alternatingKingsRect p q =
      Finset.univ.filter (fun u : rectBoard p q ↦ u.1.1 % 2 = 1 ∧ u.1.2 % 2 = 1) := by rfl

/-- Membership characterization for `alternatingKingsRect`. -/
@[simp, grind =]
theorem mem_alternatingKingsRect_iff {p q : ℕ} {u : rectBoard p q} :
    u ∈ alternatingKingsRect p q ↔ u.1.1 % 2 = 1 ∧ u.1.2 % 2 = 1 := by
  simp [alternatingKingsRect_def]

/-- The alternating odd-coordinate arrangement on `rectBoard p q` is an independent set in
`kingGraph (rectBoard p q)`. -/
theorem isIndepSet_alternatingKingsRect (p q : ℕ) :
    (kingGraph (rectBoard p q)).IsIndepSet (alternatingKingsRect p q : Set (rectBoard p q)) := by
  intro u hu v hv huv hadj
  rw [Finset.mem_coe, mem_alternatingKingsRect_iff] at hu hv
  rw [kingGraph_adj, kingAdj_def, abs_le, abs_le] at hadj
  have hx : u.1.1 = v.1.1 := by omega
  have hy : u.1.2 = v.1.2 := by omega
  exact huv (Subtype.ext (Prod.ext hx hy))

/-- The alternating odd-coordinate arrangement on `rectBoard p q` contains
$((p + 1) / 2) \cdot ((q + 1) / 2)$ kings. -/
@[simp]
theorem card_alternatingKingsRect (p q : ℕ) :
    (alternatingKingsRect p q).card = ((p + 1) / 2) * ((q + 1) / 2) := by
  have hcard :
      (Finset.univ : Finset (Fin ((p + 1) / 2) × Fin ((q + 1) / 2))).card =
        (alternatingKingsRect p q).card := by
    refine Finset.card_bij
      (fun ij _ ↦ ⟨(2 * (ij.1.1 : ℤ) + 1, 2 * (ij.2.1 : ℤ) + 1), by
        rw [mem_rectBoard_iff]
        have hi := ij.1.2
        have hj := ij.2.2
        omega⟩)
      ?_ ?_ ?_
    · intro ij _
      rw [mem_alternatingKingsRect_iff]
      dsimp
      omega
    · intro ij₁ _ ij₂ _ h
      have h1 := congr_arg (fun z : rectBoard p q ↦ z.1.1) h
      have h2 := congr_arg (fun z : rectBoard p q ↦ z.1.2) h
      dsimp at h1 h2
      ext <;> omega
    · intro u hu
      have huB := mem_rectBoard_iff.mp u.2
      have huOdd := mem_alternatingKingsRect_iff.mp hu
      refine ⟨(⟨(u.1.1 - 1).toNat / 2, by omega⟩, ⟨(u.1.2 - 1).toNat / 2, by omega⟩),
        Finset.mem_univ _, ?_⟩
      ext <;> dsimp <;> omega
  rw [← hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- `alternatingKingsRect p q` is a $(((p + 1) / 2) \cdot ((q + 1) / 2))$-independent set in
`kingGraph (rectBoard p q)`. -/
theorem isNIndepSet_alternatingKingsRect (p q : ℕ) :
    (kingGraph (rectBoard p q)).IsNIndepSet (((p + 1) / 2) * ((q + 1) / 2))
      (alternatingKingsRect p q) :=
  ⟨isIndepSet_alternatingKingsRect p q, card_alternatingKingsRect p q⟩

/-- `alternatingKingsRect p q` is a maximum independent set in `kingGraph (rectBoard p q)`. -/
theorem isMaximumIndepSet_alternatingKingsRect (p q : ℕ) :
    (kingGraph (rectBoard p q)).IsMaximumIndepSet (alternatingKingsRect p q) :=
  ⟨isIndepSet_alternatingKingsRect p q, fun _ ht ↦
    (card_le_of_isIndepSet_kingGraph_rectBoard ht).trans_eq (card_alternatingKingsRect p q).symm⟩

/-- The alternating odd-coordinate arrangement on `squareBoard N` is an independent set in
`kingGraph (squareBoard N)`. -/
theorem isIndepSet_alternatingKings (N : ℕ) :
    (kingGraph (squareBoard N)).IsIndepSet (alternatingKings N : Set (squareBoard N)) := by
  intro u hu v hv huv hadj
  rw [Finset.mem_coe, mem_alternatingKings_iff] at hu hv
  rw [kingGraph_adj, kingAdj_def, abs_le, abs_le] at hadj
  have hx : u.1.1 = v.1.1 := by omega
  have hy : u.1.2 = v.1.2 := by omega
  exact huv (Subtype.ext (Prod.ext hx hy))

/-- The alternating odd-coordinate arrangement on `squareBoard N` contains $((N + 1) / 2)^2$
kings. -/
@[simp]
theorem card_alternatingKings (N : ℕ) :
    (alternatingKings N).card = ((N + 1) / 2) ^ 2 := by
  have hcard :
      (Finset.univ : Finset (Fin ((N + 1) / 2) × Fin ((N + 1) / 2))).card =
        (alternatingKings N).card := by
    refine Finset.card_bij
      (fun ij _ ↦ ⟨(2 * (ij.1.1 : ℤ) + 1, 2 * (ij.2.1 : ℤ) + 1), by
        rw [mem_squareBoard_iff]
        have hi := ij.1.2
        have hj := ij.2.2
        omega⟩)
      ?_ ?_ ?_
    · intro ij _
      rw [mem_alternatingKings_iff]
      dsimp
      omega
    · intro ij₁ _ ij₂ _ h
      have h1 := congr_arg (fun z : squareBoard N ↦ z.1.1) h
      have h2 := congr_arg (fun z : squareBoard N ↦ z.1.2) h
      dsimp at h1 h2
      ext <;> omega
    · intro u hu
      have huB := mem_squareBoard_iff.mp u.2
      have huOdd := mem_alternatingKings_iff.mp hu
      refine ⟨(⟨(u.1.1 - 1).toNat / 2, by omega⟩, ⟨(u.1.2 - 1).toNat / 2, by omega⟩),
        Finset.mem_univ _, ?_⟩
      ext <;> dsimp <;> omega
  rw [← hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- `alternatingKings N` is an $(((N + 1) / 2)^2)$-independent set in `kingGraph (squareBoard N)`.
-/
theorem isNIndepSet_alternatingKings (N : ℕ) :
    (kingGraph (squareBoard N)).IsNIndepSet (((N + 1) / 2) ^ 2) (alternatingKings N) :=
  ⟨isIndepSet_alternatingKings N, card_alternatingKings N⟩

/-- `alternatingKings N` is a maximum independent set in `kingGraph (squareBoard N)`. -/
theorem isMaximumIndepSet_alternatingKings (N : ℕ) :
    (kingGraph (squareBoard N)).IsMaximumIndepSet (alternatingKings N) :=
  ⟨isIndepSet_alternatingKings N, fun _ ht ↦
    (card_le_of_isIndepSet_kingGraph_squareBoard ht).trans_eq (card_alternatingKings N).symm⟩

/-- Exact independence number of `kingGraph (rectBoard p q)`. -/
@[simp]
theorem indepNum_kingGraph_rectBoard (p q : ℕ) :
    (kingGraph (rectBoard p q)).indepNum = ((p + 1) / 2) * ((q + 1) / 2) :=
  ((kingGraph (rectBoard p q)).maximumIndepSet_card_eq_indepNum (alternatingKingsRect p q)
    (isMaximumIndepSet_alternatingKingsRect p q)).symm.trans (card_alternatingKingsRect p q)

/-- Exact independence number of `kingGraph (squareBoard N)`. -/
@[simp]
theorem indepNum_kingGraph_squareBoard (N : ℕ) :
    (kingGraph (squareBoard N)).indepNum = ((N + 1) / 2) ^ 2 := by
  rw [squareBoard_eq_rectBoard, indepNum_kingGraph_rectBoard, sq]

/-- Exact independence number $n \cdot m$ of `kingGraph` on an even rectangular board
`rectBoard (2 * n) (2 * m)`. -/
theorem indepNum_kingGraph_rectBoard_even (n m : ℕ) :
    (kingGraph (rectBoard (2 * n) (2 * m))).indepNum = n * m := by
  rw [indepNum_kingGraph_rectBoard]
  have hn : (2 * n + 1) / 2 = n := by omega
  have hm : (2 * m + 1) / 2 = m := by omega
  rw [hn, hm]

/-- Exact independence number $n^2$ of `kingGraph` on an even square board `squareBoard (2 * n)`.
-/
theorem indepNum_kingGraph_squareBoard_even (n : ℕ) :
    (kingGraph (squareBoard (2 * n))).indepNum = n ^ 2 := by
  rw [indepNum_kingGraph_squareBoard]
  have hn : (2 * n + 1) / 2 = n := by omega
  rw [hn]

/-- A set of cells on `rectBoard p q` is a maximum independent set in `kingGraph (rectBoard p q)`
if and only if it is an independent set of cardinality $((p + 1) / 2) \cdot ((q + 1) / 2)$. -/
theorem isMaximumIndepSet_kingGraph_rectBoard_iff (p q : ℕ) (S : Finset (rectBoard p q)) :
    (kingGraph (rectBoard p q)).IsMaximumIndepSet S ↔
      (kingGraph (rectBoard p q)).IsNIndepSet (((p + 1) / 2) * ((q + 1) / 2)) S := by
  constructor
  · intro hS
    exact ⟨hS.isIndepSet,
      ((kingGraph (rectBoard p q)).maximumIndepSet_card_eq_indepNum S hS).trans
        (indepNum_kingGraph_rectBoard p q)⟩
  · intro hS
    exact ⟨hS.isIndepSet, fun _ ht ↦
      (card_le_of_isIndepSet_kingGraph_rectBoard ht).trans_eq hS.card_eq.symm⟩

/-- A set of cells on `squareBoard N` is a maximum independent set in `kingGraph (squareBoard N)`
if and only if it is an independent set of cardinality $((N + 1) / 2)^2$. -/
theorem isMaximumIndepSet_kingGraph_squareBoard_iff (N : ℕ) (S : Finset (squareBoard N)) :
    (kingGraph (squareBoard N)).IsMaximumIndepSet S ↔
      (kingGraph (squareBoard N)).IsNIndepSet (((N + 1) / 2) ^ 2) S := by
  rw [sq]
  exact isMaximumIndepSet_kingGraph_rectBoard_iff N N S

/-- On an even rectangular board `rectBoard (2 * n) (2 * m)`, maximum independent sets are
precisely the $(n \cdot m)$-independent sets. -/
theorem isMaximumIndepSet_kingGraph_rectBoard_even_iff (n m : ℕ)
    (S : Finset (rectBoard (2 * n) (2 * m))) :
    (kingGraph (rectBoard (2 * n) (2 * m))).IsMaximumIndepSet S ↔
      (kingGraph (rectBoard (2 * n) (2 * m))).IsNIndepSet (n * m) S := by
  rw [isMaximumIndepSet_kingGraph_rectBoard_iff]
  have hn : (2 * n + 1) / 2 = n := by omega
  have hm : (2 * m + 1) / 2 = m := by omega
  rw [hn, hm]

/-- On an even square board `squareBoard (2 * n)`, maximum independent sets are precisely the
$n^2$-independent sets. -/
theorem isMaximumIndepSet_kingGraph_squareBoard_even_iff (n : ℕ)
    (S : Finset (squareBoard (2 * n))) :
    (kingGraph (squareBoard (2 * n))).IsMaximumIndepSet S ↔
      (kingGraph (squareBoard (2 * n))).IsNIndepSet (n ^ 2) S := by
  rw [isMaximumIndepSet_kingGraph_squareBoard_iff]
  have hn : (2 * n + 1) / 2 = n := by omega
  rw [hn]

/-! ### Odd-length strip forced columns and odd-board uniqueness -/

/-- Auxiliary interval partition index on $\{1, \ldots, 2k + 1\}$ around the odd singleton
$2j + 1$, pairing $\{1, 2\}, \ldots, \{2j - 1, 2j\}$ to the left and
$\{2j + 2, 2j + 3\}, \ldots, \{2k, 2k + 1\}$ to the right. -/
private def oddSplitIndex (j nx : ℕ) : ℕ :=
  if nx ≤ 2 * j then (nx - 1) / 2 else nx / 2

private theorem oddSplitIndex_lt {k j nx : ℕ} (hj : j < k + 1) (hx1 : 1 ≤ nx)
    (hx2 : nx ≤ 2 * k + 1) : oddSplitIndex j nx < k + 1 := by
  dsimp [oddSplitIndex]
  split_ifs <;> omega

private theorem dist_le_one_of_oddSplitIndex_eq {j nx ny : ℕ} (hx1 : 1 ≤ nx) (hy1 : 1 ≤ ny)
    (h : oddSplitIndex j nx = oddSplitIndex j ny) :
    nx ≤ ny + 1 ∧ ny ≤ nx + 1 := by
  dsimp [oddSplitIndex] at h
  split_ifs at h <;> omega

private theorem eq_two_mul_add_one_of_oddSplitIndex_eq {j nx : ℕ} (hx1 : 1 ≤ nx)
    (h : oddSplitIndex j nx = j) : nx = 2 * j + 1 := by
  dsimp [oddSplitIndex] at h
  split_ifs at h <;> omega

/-- On a $2 \times N$ strip `rectBoard N 2` of odd width $N$, any independent set of maximum size
$(N + 1) / 2$ contains a king in every odd column $2j + 1$ ($0 \le j < (N + 1) / 2$). -/
theorem exists_mem_odd_col_of_isNIndepSet_strip_odd {N : ℕ} (hN : Odd N)
    {T : Finset (rectBoard N 2)} (hT : (kingGraph (rectBoard N 2)).IsNIndepSet ((N + 1) / 2) T)
    {j : ℕ} (hj : j < (N + 1) / 2) :
    ∃ u ∈ T, u.1.1 = 2 * (j : ℤ) + 1 := by
  obtain ⟨k, rfl⟩ := hN
  have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hk] at hj
  let f : rectBoard (2 * k + 1) 2 → Fin (k + 1) := fun u ↦
    ⟨oddSplitIndex j u.1.1.toNat, by
      have hu := mem_rectBoard_iff.mp u.2
      exact oddSplitIndex_lt hj (by omega) (by omega)⟩
  have hinj : Set.InjOn f (T : Set (rectBoard (2 * k + 1) 2)) := by
    intro u hu v hv hEq
    by_contra huv
    have huB := mem_rectBoard_iff.mp u.2
    have hvB := mem_rectBoard_iff.mp v.2
    have hidx : oddSplitIndex j u.1.1.toNat = oddSplitIndex j v.1.1.toNat :=
      congr_arg Fin.val hEq
    have hdist := dist_le_one_of_oddSplitIndex_eq (by omega) (by omega) hidx
    have hadj : (kingGraph (rectBoard (2 * k + 1) 2)).Adj u v := by
      rw [kingGraph_adj, kingAdj_def, abs_le, abs_le]
      have hu_eq : (u.1.1.toNat : ℤ) = u.1.1 := Int.toNat_of_nonneg (by omega)
      have hv_eq : (v.1.1.toNat : ℤ) = v.1.1 := Int.toNat_of_nonneg (by omega)
      refine ⟨fun h ↦ huv (Subtype.ext h), ?_, ?_⟩ <;> omega
    exact hT.isIndepSet hu hv huv hadj
  have himg_card : (T.image f).card = Fintype.card (Fin (k + 1)) := by
    rw [Finset.card_image_of_injOn hinj, hT.card_eq, hk, Fintype.card_fin]
  have huniv : T.image f = Finset.univ := Finset.eq_univ_of_card _ himg_card
  have hmem : (⟨j, hj⟩ : Fin (k + 1)) ∈ T.image f := by
    rw [huniv]
    exact Finset.mem_univ _
  obtain ⟨u, huT, hfu⟩ := Finset.mem_image.mp hmem
  have huB := mem_rectBoard_iff.mp u.2
  have hnx : u.1.1.toNat = 2 * j + 1 :=
    eq_two_mul_add_one_of_oddSplitIndex_eq (by omega) (congr_arg Fin.val hfu)
  exact ⟨u, huT, by omega⟩

/-- On a $2 \times N$ strip `rectBoard N 2` of odd width $N$, every king in an independent set of
maximum size $(N + 1) / 2$ lies in an odd column ($x \bmod 2 = 1$). -/
theorem odd_fst_of_isNIndepSet_kingGraph_strip_odd {N : ℕ} (hN : Odd N)
    {T : Finset (rectBoard N 2)} (hT : (kingGraph (rectBoard N 2)).IsNIndepSet ((N + 1) / 2) T)
    {u : rectBoard N 2} (hu : u ∈ T) : u.1.1 % 2 = 1 := by
  let Todd := T.filter (fun v : rectBoard N 2 ↦ v.1.1 % 2 = 1)
  let oddCols : Finset ℤ := (Finset.range ((N + 1) / 2)).image (fun j : ℕ ↦ 2 * (j : ℤ) + 1)
  have hsub : oddCols ⊆ Todd.image (fun v : rectBoard N 2 ↦ v.1.1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hvT, hvx⟩ := exists_mem_odd_col_of_isNIndepSet_strip_odd hN hT
      (Finset.mem_range.mp hj)
    refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvT, ?_⟩, hvx⟩
    omega
  have hoddCols_card : oddCols.card = (N + 1) / 2 := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by omega), Finset.card_range]
  have hle : (N + 1) / 2 ≤ Todd.card := by
    calc (N + 1) / 2
        = oddCols.card := hoddCols_card.symm
      _ ≤ (Todd.image (fun v : rectBoard N 2 ↦ v.1.1)).card := Finset.card_le_card hsub
      _ ≤ Todd.card := Finset.card_image_le
  have hEq : Todd = T :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ T) (hT.card_eq.trans_le hle)
  rw [← hEq] at hu
  exact (Finset.mem_filter.mp hu).2

/-- On a $2 \times N$ strip `rectBoard N 2` of odd width $N$, every king in a maximum independent
arrangement lies in an odd column ($x \bmod 2 = 1$). -/
theorem odd_fst_of_isMaximumIndepSet_kingGraph_strip_odd {N : ℕ} (hN : Odd N)
    {T : Finset (rectBoard N 2)} (hT : (kingGraph (rectBoard N 2)).IsMaximumIndepSet T)
    {u : rectBoard N 2} (hu : u ∈ T) : u.1.1 % 2 = 1 := by
  have hNIndep := (isMaximumIndepSet_kingGraph_rectBoard_iff N 2 T).mp hT
  have h2 : ((2 + 1) / 2) = 1 := by decide
  rw [h2, mul_one] at hNIndep
  exact odd_fst_of_isNIndepSet_kingGraph_strip_odd hN hNIndep hu

/-- When $N$ is odd, every maximum independent king arrangement on `squareBoard N` equals
`alternatingKings N`. -/
theorem eq_alternatingKings_of_isMaximumIndepSet_odd {N : ℕ} (hN : Odd N)
    {S : Finset (squareBoard N)} (hS : (kingGraph (squareBoard N)).IsMaximumIndepSet S) :
    S = alternatingKings N := by
  have hSN := (isMaximumIndepSet_kingGraph_squareBoard_iff N S).mp hS
  obtain ⟨k, rfl⟩ := hN
  have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hsub : alternatingKings (2 * k + 1) ⊆ S := by
    intro u hu
    have huB := mem_squareBoard_iff.mp u.2
    have huOdd := mem_alternatingKings_iff.mp hu
    let i : ℕ := (u.1.1.toNat - 1) / 2
    let j : ℕ := (u.1.2.toNat - 1) / 2
    have hi : i < k + 1 := by omega
    have hj : j < k + 1 := by omega
    let g : squareBoard (2 * k + 1) → Fin (k + 1) × Fin (k + 1) := fun v ↦
      have hv := mem_squareBoard_iff.mp v.2
      (⟨oddSplitIndex i v.1.1.toNat, oddSplitIndex_lt hi (by omega) (by omega)⟩,
       ⟨oddSplitIndex j v.1.2.toNat, oddSplitIndex_lt hj (by omega) (by omega)⟩)
    have hinj : Set.InjOn g (S : Set (squareBoard (2 * k + 1))) := by
      intro v₁ hv₁ v₂ hv₂ hEq
      by_contra hv12
      have hv₁B := mem_squareBoard_iff.mp v₁.2
      have hv₂B := mem_squareBoard_iff.mp v₂.2
      have hxEq : oddSplitIndex i v₁.1.1.toNat = oddSplitIndex i v₂.1.1.toNat :=
        congr_arg (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1.1) hEq
      have hyEq : oddSplitIndex j v₁.1.2.toNat = oddSplitIndex j v₂.1.2.toNat :=
        congr_arg (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.2.1) hEq
      have hdx := dist_le_one_of_oddSplitIndex_eq (by omega) (by omega) hxEq
      have hdy := dist_le_one_of_oddSplitIndex_eq (by omega) (by omega) hyEq
      have hv₁x : (v₁.1.1.toNat : ℤ) = v₁.1.1 := Int.toNat_of_nonneg (by omega)
      have hv₂x : (v₂.1.1.toNat : ℤ) = v₂.1.1 := Int.toNat_of_nonneg (by omega)
      have hv₁y : (v₁.1.2.toNat : ℤ) = v₁.1.2 := Int.toNat_of_nonneg (by omega)
      have hv₂y : (v₂.1.2.toNat : ℤ) = v₂.1.2 := Int.toNat_of_nonneg (by omega)
      have hadj : (kingGraph (squareBoard (2 * k + 1))).Adj v₁ v₂ := by
        rw [kingGraph_adj, kingAdj_def, abs_le, abs_le]
        refine ⟨fun h ↦ hv12 (Subtype.ext h), ?_, ?_⟩ <;> omega
      exact hSN.isIndepSet hv₁ hv₂ hv12 hadj
    have himg_card : (S.image g).card = Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
      rw [Finset.card_image_of_injOn hinj, hSN.card_eq, hk, sq, Fintype.card_prod,
        Fintype.card_fin]
    have huniv : S.image g = Finset.univ := Finset.eq_univ_of_card _ himg_card
    have hmem : ((⟨i, hi⟩, ⟨j, hj⟩) : Fin (k + 1) × Fin (k + 1)) ∈ S.image g := by
      rw [huniv]
      exact Finset.mem_univ _
    obtain ⟨w, hwS, hgw⟩ := Finset.mem_image.mp hmem
    have hwB := mem_squareBoard_iff.mp w.2
    have hwx : w.1.1.toNat = 2 * i + 1 :=
      eq_two_mul_add_one_of_oddSplitIndex_eq (by omega)
        (congr_arg (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1.1) hgw)
    have hwy : w.1.2.toNat = 2 * j + 1 :=
      eq_two_mul_add_one_of_oddSplitIndex_eq (by omega)
        (congr_arg (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.2.1) hgw)
    have hwu : w = u := by
      ext
      · dsimp [i] at hwx; omega
      · dsimp [j] at hwy; omega
    rwa [← hwu]
  exact (Finset.eq_of_subset_of_card_le hsub
    (hSN.card_eq.trans (card_alternatingKings (2 * k + 1)).symm).le).symm

/-- On an odd $N \times N$ board, every horizontal $2 \times N$ strip $\{1, \ldots, N\} \times
\{b, b + 1\}$ ($1 \le b,\; b + 1 \le N$) in a maximum arrangement contains exactly $(N + 1) / 2$
kings, all in odd columns. -/
theorem card_horizStrip_of_isMaximumIndepSet_odd {N : ℕ} (hN : Odd N)
    {S : Finset (squareBoard N)} (hS : (kingGraph (squareBoard N)).IsMaximumIndepSet S)
    {b : ℤ} (hb1 : 1 ≤ b) (hbN : b + 1 ≤ (N : ℤ)) :
    (S.filter (fun u : squareBoard N ↦ b ≤ u.1.2 ∧ u.1.2 ≤ b + 1)).card = (N + 1) / 2 := by
  rw [eq_alternatingKings_of_isMaximumIndepSet_odd hN hS]
  let y₀ : ℤ := if b % 2 = 1 then b else b + 1
  have hy₀_odd : y₀ % 2 = 1 := by dsimp [y₀]; split_ifs <;> omega
  have hy₀_bounds : 1 ≤ y₀ ∧ y₀ ≤ (N : ℤ) := by dsimp [y₀]; split_ifs <;> omega
  refine (Finset.card_bij
    (fun (j : Fin ((N + 1) / 2)) _ ↦
      (⟨(2 * (j.1 : ℤ) + 1, y₀), by
        rw [mem_squareBoard_iff]
        have hj := j.2
        omega⟩ : squareBoard N))
    ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
  · intro j _
    rw [Finset.mem_filter, mem_alternatingKings_iff]
    dsimp [y₀]
    split_ifs <;> omega
  · intro j₁ _ j₂ _ h
    have h1 := congr_arg (fun z : squareBoard N ↦ z.1.1) h
    dsimp at h1
    ext
    omega
  · intro u hu
    rw [Finset.mem_filter, mem_alternatingKings_iff] at hu
    have huB := mem_squareBoard_iff.mp u.2
    refine ⟨⟨(u.1.1 - 1).toNat / 2, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    · dsimp; omega
    · dsimp [y₀]; split_ifs <;> omega

/-- On an odd $N \times N$ board, every vertical $N \times 2$ strip $\{a, a + 1\} \times
\{1, \ldots, N\}$ ($1 \le a,\; a + 1 \le N$) in a maximum arrangement contains $(N + 1) / 2$
kings. -/
theorem card_vertStrip_of_isMaximumIndepSet_odd {N : ℕ} (hN : Odd N)
    {S : Finset (squareBoard N)} (hS : (kingGraph (squareBoard N)).IsMaximumIndepSet S)
    {a : ℤ} (ha1 : 1 ≤ a) (haN : a + 1 ≤ (N : ℤ)) :
    (S.filter (fun u : squareBoard N ↦ a ≤ u.1.1 ∧ u.1.1 ≤ a + 1)).card = (N + 1) / 2 := by
  rw [eq_alternatingKings_of_isMaximumIndepSet_odd hN hS]
  let x₀ : ℤ := if a % 2 = 1 then a else a + 1
  refine (Finset.card_bij
    (fun (j : Fin ((N + 1) / 2)) _ ↦
      (⟨(x₀, 2 * (j.1 : ℤ) + 1), by
        rw [mem_squareBoard_iff]
        have hj := j.2
        dsimp [x₀]
        split_ifs <;> omega⟩ : squareBoard N))
    ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
  · intro j _
    rw [Finset.mem_filter, mem_alternatingKings_iff]
    dsimp [x₀]
    split_ifs <;> omega
  · intro j₁ _ j₂ _ h
    have h2 := congr_arg (fun z : squareBoard N ↦ z.1.2) h
    dsimp at h2
    ext
    omega
  · intro u hu
    rw [Finset.mem_filter, mem_alternatingKings_iff] at hu
    have huB := mem_squareBoard_iff.mp u.2
    refine ⟨⟨(u.1.2 - 1).toNat / 2, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    · dsimp [x₀]; split_ifs <;> omega
    · dsimp; omega

/-- On an odd $N \times N$ board, all four corner cells $(1, 1)$, $(1, N)$, $(N, 1)$, and $(N, N)$
are occupied in every maximum independent king arrangement. -/
theorem corners_mem_of_isMaximumIndepSet_odd {N : ℕ} (hN : Odd N)
    {S : Finset (squareBoard N)} (hS : (kingGraph (squareBoard N)).IsMaximumIndepSet S) :
    (⟨(1, 1), mem_squareBoard_iff.mpr
      ⟨le_rfl, Nat.one_le_cast.mpr hN.pos, le_rfl, Nat.one_le_cast.mpr hN.pos⟩⟩ :
        squareBoard N) ∈ S ∧
    (⟨(1, N), mem_squareBoard_iff.mpr
      ⟨le_rfl, Nat.one_le_cast.mpr hN.pos, Nat.one_le_cast.mpr hN.pos, le_rfl⟩⟩ :
        squareBoard N) ∈ S ∧
    (⟨(N, 1), mem_squareBoard_iff.mpr
      ⟨Nat.one_le_cast.mpr hN.pos, le_rfl, le_rfl, Nat.one_le_cast.mpr hN.pos⟩⟩ :
        squareBoard N) ∈ S ∧
    (⟨(N, N), mem_squareBoard_iff.mpr
      ⟨Nat.one_le_cast.mpr hN.pos, le_rfl, Nat.one_le_cast.mpr hN.pos, le_rfl⟩⟩ :
        squareBoard N) ∈ S := by
  rw [eq_alternatingKings_of_isMaximumIndepSet_odd hN hS]
  obtain ⟨k, rfl⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_alternatingKings_iff] <;> dsimp <;> omega

/-- When $N$ is odd, the number of maximum independent king arrangements on `squareBoard N` is
uniquely $1$. -/
theorem indepSetCount_kingGraph_squareBoard_odd {N : ℕ} (hN : Odd N) :
    (kingGraph (squareBoard N)).indepSetCount (((N + 1) / 2) ^ 2) = 1 := by
  rw [indepSetCount_def]
  have hUnique :
      Unique {S : Finset (squareBoard N) //
        (kingGraph (squareBoard N)).IsNIndepSet (((N + 1) / 2) ^ 2) S} :=
    { default := ⟨alternatingKings N, isNIndepSet_alternatingKings N⟩
      uniq := fun ⟨S, hS⟩ ↦ Subtype.ext
        (eq_alternatingKings_of_isMaximumIndepSet_odd hN
          ((isMaximumIndepSet_kingGraph_squareBoard_iff N S).mpr hS)) }
  exact Nat.card_unique

/-! ### Concrete witnesses for $N = 6$, $N = 7$, and $N = 8$ -/

/-- On the $7 \times 7$ chessboard, the maximum number of nonattacking kings is $16$. -/
theorem indepNum_kingGraph_squareBoard_seven :
    (kingGraph (squareBoard 7)).indepNum = 16 := by
  rw [indepNum_kingGraph_squareBoard]
  decide

/-- `alternatingKings 7` is a $16$-king independent arrangement on `squareBoard 7`. -/
theorem isNIndepSet_alternatingKings_seven :
    (kingGraph (squareBoard 7)).IsNIndepSet 16 (alternatingKings 7) :=
  isNIndepSet_alternatingKings 7

/-- On the $7 \times 7$ chessboard, there is a unique maximum arrangement of $16$ nonattacking
kings. -/
theorem indepSetCount_kingGraph_squareBoard_seven :
    (kingGraph (squareBoard 7)).indepSetCount 16 = 1 :=
  indepSetCount_kingGraph_squareBoard_odd (N := 7) ⟨3, rfl⟩

/-- On the $8 \times 8$ chessboard, the maximum number of nonattacking kings is $16$. -/
theorem indepNum_kingGraph_squareBoard_eight :
    (kingGraph (squareBoard 8)).indepNum = 16 := by
  rw [indepNum_kingGraph_squareBoard]
  decide

/-- `alternatingKings 8` is a $16$-king independent arrangement on `squareBoard 8`. -/
theorem isNIndepSet_alternatingKings_eight :
    (kingGraph (squareBoard 8)).IsNIndepSet 16 (alternatingKings 8) :=
  isNIndepSet_alternatingKings 8

/-- On the $6 \times 6$ chessboard, the maximum number of nonattacking kings is $9$. -/
theorem indepNum_kingGraph_squareBoard_six :
    (kingGraph (squareBoard 6)).indepNum = 9 := by
  rw [indepNum_kingGraph_squareBoard]
  decide

/-- Explicit non-alternating $9$-king arrangement
$\{(1, 3), (1, 6), (2, 1), (3, 4), (3, 6), (4, 2), (5, 5), (6, 1), (6, 3)\}$ on `squareBoard 6`.
-/
def nonAlternatingSixBoardKings : Finset (squareBoard 6) :=
  {⟨(1, 3), by rw [mem_squareBoard_iff]; omega⟩,
   ⟨(1, 6), by rw [mem_squareBoard_iff]; omega⟩,
   ⟨(2, 1), by rw [mem_squareBoard_iff]; omega⟩,
   ⟨(3, 4), by rw [mem_squareBoard_iff]; omega⟩,
   ⟨(3, 6), by rw [mem_squareBoard_iff]; omega⟩,
   ⟨(4, 2), by rw [mem_squareBoard_iff]; omega⟩,
   ⟨(5, 5), by rw [mem_squareBoard_iff]; omega⟩,
   ⟨(6, 1), by rw [mem_squareBoard_iff]; omega⟩,
   ⟨(6, 3), by rw [mem_squareBoard_iff]; omega⟩}

/-- Explicit 9-element finset definition of `nonAlternatingSixBoardKings`. -/
theorem nonAlternatingSixBoardKings_def :
    nonAlternatingSixBoardKings =
      {⟨(1, 3), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(1, 6), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(2, 1), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(3, 4), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(3, 6), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(4, 2), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(5, 5), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(6, 1), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(6, 3), by rw [mem_squareBoard_iff]; omega⟩} := by rfl

/-- `nonAlternatingSixBoardKings` contains $9$ kings. -/
@[simp]
theorem card_nonAlternatingSixBoardKings : nonAlternatingSixBoardKings.card = 9 := by
  decide

/-- `nonAlternatingSixBoardKings` is a $9$-independent set in `kingGraph (squareBoard 6)`. -/
theorem isNIndepSet_nonAlternatingSixBoardKings :
    (kingGraph (squareBoard 6)).IsNIndepSet 9 nonAlternatingSixBoardKings := by
  decide

/-- `nonAlternatingSixBoardKings` is a maximum independent set in `kingGraph (squareBoard 6)`. -/
theorem isMaximumIndepSet_nonAlternatingSixBoardKings :
    (kingGraph (squareBoard 6)).IsMaximumIndepSet nonAlternatingSixBoardKings :=
  (isMaximumIndepSet_kingGraph_squareBoard_iff 6 nonAlternatingSixBoardKings).mpr
    isNIndepSet_nonAlternatingSixBoardKings

/-- `nonAlternatingSixBoardKings` is distinct from `alternatingKings 6`, witnessing non-uniqueness
of maximum king arrangements on even-side boards. -/
theorem nonAlternatingSixBoardKings_ne_alternatingKings :
    nonAlternatingSixBoardKings ≠ alternatingKings 6 := by
  intro h
  have hmem : (⟨(1, 6), by rw [mem_squareBoard_iff]; omega⟩ : squareBoard 6) ∈
      nonAlternatingSixBoardKings := by
    rw [nonAlternatingSixBoardKings_def]
    simp
  rw [h, mem_alternatingKings_iff] at hmem
  dsimp at hmem
  omega

/-- The $6 \times 6$ chessboard admits at least two distinct maximum arrangements of $9$
nonattacking kings. -/
theorem two_le_indepSetCount_kingGraph_squareBoard_six :
    2 ≤ (kingGraph (squareBoard 6)).indepSetCount 9 := by
  rw [indepSetCount_def]
  let w₁ : {I : Finset (squareBoard 6) // (kingGraph (squareBoard 6)).IsNIndepSet 9 I} :=
    ⟨alternatingKings 6, isNIndepSet_alternatingKings 6⟩
  let w₂ : {I : Finset (squareBoard 6) // (kingGraph (squareBoard 6)).IsNIndepSet 9 I} :=
    ⟨nonAlternatingSixBoardKings, isNIndepSet_nonAlternatingSixBoardKings⟩
  have hw : w₂ ≠ w₁ := fun h ↦
    nonAlternatingSixBoardKings_ne_alternatingKings (congr_arg Subtype.val h)
  have hinj : Function.Injective (fun b : Bool ↦ if b then w₁ else w₂) := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> simp_all
  have hfin : Finite {I : Finset (squareBoard 6) //
      (kingGraph (squareBoard 6)).IsNIndepSet 9 I} := Subtype.finite
  simpa using Nat.card_le_card_of_injective (fun b : Bool ↦ if b then w₁ else w₂) hinj

end Papers.arxiv_2111_10331
