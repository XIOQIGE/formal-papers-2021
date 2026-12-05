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

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Definitions and Matrix Recurrence for Nonattacking Kings (`arXiv:2111.10331v1`)

Core index types, $2 \times 2n$ strip arrangements, vertical strip concatenation, column bound
functions, and recursive enumeration matrices for Tricia Muldoon Brown, *Maximum arrangements of
nonattacking kings on the $2n \times 2n$ chessboard* (`arXiv:2111.10331v1`), formalized under
standard Lean axioms on canonical `Combinatorics.Chessboard` and `SimpleGraph` carriers.

## Main declarations

- `Papers.arxiv_2111_10331.TopRowSubset`: row index type $\{A : \mathrm{Finset}\,\mathbb{N}
  \mid A \subseteq [1, n]\}$ of cardinality $2^n$.
- `Papers.arxiv_2111_10331.ColIndex`: column index type $\{k : \mathbb{N} \mid 1 \le k \le n+1\}$
  of cardinality $n + 1$.
- `Papers.arxiv_2111_10331.stripSquareKing`, `Papers.arxiv_2111_10331.stripArrangement`,
  `Papers.arxiv_2111_10331.stripMatrix`: $n$-king arrangements on `rectBoard (2 * n) 2` and the
  $2^n \times (n + 1)$ matrix $M_{2n}$.
- `Papers.arxiv_2111_10331.shiftStripVert`, `Papers.arxiv_2111_10331.concatTwoStrips`:
  vertical shift of a $2 \times 2n$ strip to rows $\{2r + 1, 2r + 2\}$ and vertical concatenation
  of an upper strip above a lower strip on `rectBoard (2 * n) 4`.
- `Papers.arxiv_2111_10331.lowerColBound`, `Papers.arxiv_2111_10331.upperColBound`: the lower
  and upper column bound functions $p(A, B, k)$ and $q(A, B, k)$.
- `Papers.arxiv_2111_10331.kingCountMatrix`, `Papers.arxiv_2111_10331.rectBoardKingCount`,
  `Papers.arxiv_2111_10331.evenBoardKingCount`, `Papers.arxiv_2111_10331.kingCountAlgorithm`:
  recursive counting matrices $M^\ell$, total counts $K(n, m)$ and $K(n)$, and the explicit
  dynamic-programming algorithm.
- `Papers.arxiv_2111_10331.alternatingKings`: alternating odd-coordinate king placement on
  `squareBoard N`.

## Source correspondence

- `KingsProblem.tex` (`arXiv:2111.10331v1`):
  - Section 1 (lines 85–112): alternating king arrangement on `squareBoard N`.
  - Section 2 (line 157, ``): $2 \times 2n$ strip encoding $(A, k)$ and matrix
    $M_{2n}$.
  - Section 2, Definition 1 (lines 370–375): $p(A, B, k)$ and $q(A, B, k)$.
  - Section 2, Theorem 1 (``, lines 492–498) & Corollary 1 (lines 548–551):
    matrices $M^\ell$, $K(n)$, and $K(n, m)$.
  - Section 2, Algorithm 1 (``, lines 555–562) & reflection operation (line 564):
    `kingCountAlgorithm`, `reflectSubset`, `reflectCol`.

## Formalization notes

See `Papers/arxiv_2111_10331/README.md` (`## Formalization Notes`) for notes on Example 1
(`n = 8` vs `n = 7` in `A = {1, 2, 5, 7, 8}`) and horizontal reflection symmetry
(`(reflectSubset n A, n + 2 - k)` vs row-fixed column equality).
-/

public section

namespace Papers.arxiv_2111_10331

open Combinatorics.Chessboard SimpleGraph

/-! ### Row and column index types for $M_{2n}$ -/

/-- The finite set `(Finset.Icc 1 n).powerset` of subsets $A \subseteq \{1, \ldots, n\}$ indexing
the rows of $M_{2n}$. -/
def topRowPowerset (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset

theorem topRowPowerset_def (n : ℕ) : topRowPowerset n = (Finset.Icc 1 n).powerset := by rfl

@[simp, grind =]
theorem mem_topRowPowerset_iff {n : ℕ} {A : Finset ℕ} :
    A ∈ topRowPowerset n ↔ A ⊆ Finset.Icc 1 n :=
  Finset.mem_powerset

@[simp]
theorem card_topRowPowerset (n : ℕ) : (topRowPowerset n).card = 2 ^ n := by
  rw [topRowPowerset_def, Finset.card_powerset, Nat.card_Icc]
  simp

/-- Row index type $\{A : \mathrm{Finset}\,\mathbb{N} \mid A \subseteq \{1, \ldots, n\}\}$ of the
$2^n \times (n + 1)$ matrix $M_{2n}$. -/
abbrev TopRowSubset (n : ℕ) : Type := {A : Finset ℕ // A ∈ topRowPowerset n}

/-- Cardinality of `TopRowSubset n` is $2^n$. -/
theorem card_topRowSubset (n : ℕ) : Fintype.card (TopRowSubset n) = 2 ^ n := by
  rw [Fintype.card_coe, card_topRowPowerset]

/-- Column index finset `Finset.Icc 1 (n + 1)` indexing the columns $1 \le k \le n + 1$ of
$M_{2n}$. -/
def colIndexFinset (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 (n + 1)

theorem colIndexFinset_def (n : ℕ) : colIndexFinset n = Finset.Icc 1 (n + 1) := by rfl

@[simp, grind =]
theorem mem_colIndexFinset_iff {n k : ℕ} :
    k ∈ colIndexFinset n ↔ 1 ≤ k ∧ k ≤ n + 1 :=
  Finset.mem_Icc

@[simp]
theorem card_colIndexFinset (n : ℕ) : (colIndexFinset n).card = n + 1 := by
  rw [colIndexFinset_def, Nat.card_Icc]
  omega

/-- Column index type $\{k : \mathbb{N} \mid 1 \le k \le n + 1\}$ of the $2^n \times (n + 1)$
matrix $M_{2n}$. -/
abbrev ColIndex (n : ℕ) : Type := {k : ℕ // k ∈ colIndexFinset n}

/-- Cardinality of `ColIndex n` is $n + 1$. -/
theorem card_colIndex (n : ℕ) : Fintype.card (ColIndex n) = n + 1 := by
  rw [Fintype.card_coe, card_colIndexFinset]

/-! ### Alternating arrangement on an $N \times N$ board -/

/-- Alternating king placement on `squareBoard N`, placing kings on all cells $(x, y)$ where both
$x$ and $y$ are odd integers in $\{1, \ldots, N\}$. -/
def alternatingKings (N : ℕ) : Finset (squareBoard N) :=
  Finset.univ.filter (fun u : squareBoard N ↦ u.1.1 % 2 = 1 ∧ u.1.2 % 2 = 1)

theorem alternatingKings_def (N : ℕ) :
    alternatingKings N =
      Finset.univ.filter (fun u : squareBoard N ↦ u.1.1 % 2 = 1 ∧ u.1.2 % 2 = 1) := by rfl

@[simp, grind =]
theorem mem_alternatingKings_iff {N : ℕ} {u : squareBoard N} :
    u ∈ alternatingKings N ↔ u.1.1 % 2 = 1 ∧ u.1.2 % 2 = 1 := by
  simp [alternatingKings_def]

/-! ### $2 \times 2n$ strip arrangements and the matrix $M_{2n}$ -/

/-- Coordinates $(x, y) \in \mathbb{Z} \times \mathbb{Z}$ of the king in the $j$-th $2 \times 2$
square ($1 \le j \le n$) of the $2 \times 2n$ strip indexed by $(A, k)$: column $2j - 1$ (left) if
$j < k$ and $2j$ (right) if $k \le j$; row $2$ (top) if $j \in A$ and $1$ (bottom) if $j \notin A$.
-/
def stripSquareCoord (A : Finset ℕ) (k j : ℕ) : ℤ × ℤ :=
  (if j < k then (2 * (j : ℤ) - 1) else (2 * (j : ℤ)),
   if j ∈ A then 2 else 1)

theorem stripSquareCoord_def (A : Finset ℕ) (k j : ℕ) :
    stripSquareCoord A k j =
      (if j < k then (2 * (j : ℤ) - 1) else (2 * (j : ℤ)),
       if j ∈ A then 2 else 1) := by rfl

@[simp]
theorem stripSquareCoord_fst (A : Finset ℕ) (k j : ℕ) :
    (stripSquareCoord A k j).1 = if j < k then (2 * (j : ℤ) - 1) else (2 * (j : ℤ)) := by rfl

@[simp]
theorem stripSquareCoord_snd (A : Finset ℕ) (k j : ℕ) :
    (stripSquareCoord A k j).2 = if j ∈ A then 2 else 1 := by rfl

/-- For $1 \le j \le n$, `stripSquareCoord A k j` lies in the $2 \times 2n$ board
`rectBoard (2 * n) 2`. -/
theorem stripSquareCoord_mem_rectBoard {n : ℕ} (A : Finset ℕ) (k : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    stripSquareCoord A k j ∈ rectBoard (2 * n) 2 := by
  rw [mem_rectBoard_iff, stripSquareCoord_fst, stripSquareCoord_snd]
  split_ifs <;> omega

/-- The king placed in the $j$-th $2 \times 2$ square of `rectBoard (2 * n) 2` for $j \in [1, n]$.
-/
def stripSquareKing {n : ℕ} (A : Finset ℕ) (k : ℕ) (j : {j : ℕ // j ∈ Finset.Icc 1 n}) :
    rectBoard (2 * n) 2 :=
  ⟨stripSquareCoord A k j.1,
    stripSquareCoord_mem_rectBoard A k (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2⟩

@[simp]
theorem coe_stripSquareKing {n : ℕ} (A : Finset ℕ) (k : ℕ)
    (j : {j : ℕ // j ∈ Finset.Icc 1 n}) :
    (stripSquareKing A k j : ℤ × ℤ) = stripSquareCoord A k j.1 := by rfl

/-- Placing the king in each of the $n$ squares $j \in [1, n]$ is injective. -/
theorem stripSquareKing_injective {n : ℕ} (A : Finset ℕ) (k : ℕ) :
    Function.Injective (stripSquareKing (n := n) A k) := by
  intro j₁ j₂ h
  have h1 : (stripSquareCoord A k j₁.1).1 = (stripSquareCoord A k j₂.1).1 :=
    congr_arg (fun u : rectBoard (2 * n) 2 ↦ u.1.1) h
  simp only [stripSquareCoord_fst] at h1
  ext
  split_ifs at h1 <;> omega

/-- The $2 \times 2n$ strip arrangement of $n$ kings on `rectBoard (2 * n) 2` associated with
subset $A \subseteq \{1, \ldots, n\}$ and column index $k$. -/
def stripArrangement (n : ℕ) (A : Finset ℕ) (k : ℕ) : Finset (rectBoard (2 * n) 2) :=
  (Finset.Icc 1 n).attach.map ⟨stripSquareKing A k, stripSquareKing_injective A k⟩

theorem stripArrangement_def (n : ℕ) (A : Finset ℕ) (k : ℕ) :
    stripArrangement n A k =
      (Finset.Icc 1 n).attach.map ⟨stripSquareKing A k, stripSquareKing_injective A k⟩ := by rfl

@[simp]
theorem card_stripArrangement (n : ℕ) (A : Finset ℕ) (k : ℕ) :
    (stripArrangement n A k).card = n := by
  rw [stripArrangement_def, Finset.card_map, Finset.card_attach, Nat.card_Icc]
  omega

@[simp, grind =]
theorem mem_stripArrangement_iff {n : ℕ} {A : Finset ℕ} {k : ℕ} {u : rectBoard (2 * n) 2} :
    u ∈ stripArrangement n A k ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ u.1 = stripSquareCoord A k j := by
  rw [stripArrangement_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨j, hj⟩, -, rfl⟩
    exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, rfl⟩
  · rintro ⟨j, hj1, hjn, hu⟩
    refine ⟨⟨j, Finset.mem_Icc.mpr ⟨hj1, hjn⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext hu.symm

/-- The $2^n \times (n + 1)$ matrix $M_{2n}$ whose $(A, k)$-entry is the $n$-king arrangement
`stripArrangement n A.1 k.1` on `rectBoard (2 * n) 2`. -/
def stripMatrix (n : ℕ) :
    Matrix (TopRowSubset n) (ColIndex n) (Finset (rectBoard (2 * n) 2)) :=
  Matrix.of fun A k ↦ stripArrangement n A.1 k.1

theorem stripMatrix_def (n : ℕ) :
    stripMatrix n = Matrix.of fun A k ↦ stripArrangement n A.1 k.1 := by rfl

@[simp, grind =]
theorem stripMatrix_apply (n : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    stripMatrix n A k = stripArrangement n A.1 k.1 := by rfl

/-! ### Vertical strip shifting and concatenation -/

private theorem shiftVert_mem_rectBoard {w m r : ℕ} (hr : r < m) (u : rectBoard w 2) :
    (u.1.1, u.1.2 + 2 * (r : ℤ)) ∈ rectBoard w (2 * m) := by
  have hu := mem_rectBoard_iff.mp u.2
  rw [mem_rectBoard_iff]
  omega

/-- Embeds a cell of `rectBoard w 2` into strip band $r < m$ (rows $\{2r + 1, 2r + 2\}$) of
`rectBoard w (2 * m)`. -/
def shiftCellVert {w m r : ℕ} (hr : r < m) : rectBoard w 2 ↪ rectBoard w (2 * m) where
  toFun u := ⟨(u.1.1, u.1.2 + 2 * (r : ℤ)), shiftVert_mem_rectBoard hr u⟩
  inj' u₁ u₂ h := by
    have h1 := congr_arg (fun z : rectBoard w (2 * m) ↦ z.1.1) h
    have h2 := congr_arg (fun z : rectBoard w (2 * m) ↦ z.1.2) h
    dsimp at h1 h2
    ext <;> omega

@[simp]
theorem coe_shiftCellVert {w m r : ℕ} (hr : r < m) (u : rectBoard w 2) :
    (shiftCellVert hr u : ℤ × ℤ) = (u.1.1, u.1.2 + 2 * (r : ℤ)) := by rfl

/-- Shifts an arrangement on `rectBoard w 2` vertically to rows $\{2r + 1, 2r + 2\}$ of
`rectBoard w (2 * m)`. -/
def shiftStripVert {w m r : ℕ} (hr : r < m) (S : Finset (rectBoard w 2)) :
    Finset (rectBoard w (2 * m)) :=
  S.map (shiftCellVert hr)

theorem shiftStripVert_def {w m r : ℕ} (hr : r < m) (S : Finset (rectBoard w 2)) :
    shiftStripVert hr S = S.map (shiftCellVert hr) := by rfl

@[simp]
theorem card_shiftStripVert {w m r : ℕ} (hr : r < m) (S : Finset (rectBoard w 2)) :
    (shiftStripVert hr S).card = S.card :=
  Finset.card_map _

@[simp, grind =]
theorem mem_shiftStripVert_iff {w m r : ℕ} (hr : r < m) {S : Finset (rectBoard w 2)}
    {v : rectBoard w (2 * m)} :
    v ∈ shiftStripVert hr S ↔
      ∃ u ∈ S, v.1 = (u.1.1, u.1.2 + 2 * (r : ℤ)) := by
  rw [shiftStripVert_def, Finset.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨u, hu, Subtype.ext hv.symm⟩

/-- Vertically concatenates an upper $2 \times 2n$ strip arrangement `upper` (placed on rows
$\{3, 4\}$) above a lower $2 \times 2n$ strip arrangement `lower` (placed on rows $\{1, 2\}$)
inside `rectBoard (2 * n) 4`. -/
def concatTwoStrips {n : ℕ} (upper lower : Finset (rectBoard (2 * n) 2)) :
    Finset (rectBoard (2 * n) 4) :=
  shiftStripVert (m := 2) (r := 1) (by omega) upper ∪
    shiftStripVert (m := 2) (r := 0) (by omega) lower

theorem concatTwoStrips_def {n : ℕ} (upper lower : Finset (rectBoard (2 * n) 2)) :
    concatTwoStrips upper lower =
      shiftStripVert (m := 2) (r := 1) (by omega) upper ∪
        shiftStripVert (m := 2) (r := 0) (by omega) lower := by rfl

@[simp, grind =]
theorem mem_concatTwoStrips_iff {n : ℕ} {upper lower : Finset (rectBoard (2 * n) 2)}
    {v : rectBoard (2 * n) 4} :
    v ∈ concatTwoStrips upper lower ↔
      (∃ u ∈ upper, v.1 = (u.1.1, u.1.2 + 2)) ∨
        (∃ u ∈ lower, v.1 = u.1) := by
  rw [concatTwoStrips_def, Finset.mem_union, mem_shiftStripVert_iff, mem_shiftStripVert_iff]
  simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero, Prod.mk.eta]

/-! ### Column bound functions $p(A, B, k)$ and $q(A, B, k)$ (Definition 1) -/

/-- Lower column bound $p(A, B, k) = \max (\{i \in [1, n + 1] \mid i < k,\; i \notin A,\;
i - 1 \in B\} \cup \{1\})$ for independently concatenating a strip in row $B$ below $(A, k)$. -/
def lowerColBound (n : ℕ) (A B : Finset ℕ) (k : ℕ) : ℕ :=
  (insert 1 ((Finset.Icc 1 (n + 1)).filter (fun i ↦ i < k ∧ i ∉ A ∧ i - 1 ∈ B))).max'
    (Finset.insert_nonempty _ _)

theorem lowerColBound_def (n : ℕ) (A B : Finset ℕ) (k : ℕ) :
    lowerColBound n A B k =
      (insert 1 ((Finset.Icc 1 (n + 1)).filter (fun i ↦ i < k ∧ i ∉ A ∧ i - 1 ∈ B))).max'
        (Finset.insert_nonempty _ _) := by rfl

/-- Upper column bound $q(A, B, k) = \min (\{i \in [1, n + 1] \mid k < i,\; i \in B,\;
i - 1 \notin A\} \cup \{n + 1\})$ for independently concatenating a strip in row $B$ below
$(A, k)$. -/
def upperColBound (n : ℕ) (A B : Finset ℕ) (k : ℕ) : ℕ :=
  (insert (n + 1) ((Finset.Icc 1 (n + 1)).filter (fun i ↦ k < i ∧ i ∈ B ∧ i - 1 ∉ A))).min'
    (Finset.insert_nonempty _ _)

theorem upperColBound_def (n : ℕ) (A B : Finset ℕ) (k : ℕ) :
    upperColBound n A B k =
      (insert (n + 1) ((Finset.Icc 1 (n + 1)).filter (fun i ↦ k < i ∧ i ∈ B ∧ i - 1 ∉ A))).min'
        (Finset.insert_nonempty _ _) := by rfl

theorem one_le_lowerColBound (n : ℕ) (A B : Finset ℕ) (k : ℕ) :
    1 ≤ lowerColBound n A B k :=
  Finset.le_max' _ 1 (Finset.mem_insert_self _ _)

theorem lowerColBound_le_succ (n : ℕ) (A B : Finset ℕ) (k : ℕ) :
    lowerColBound n A B k ≤ n + 1 := by
  rw [lowerColBound_def, Finset.max'_le_iff]
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · omega
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2

theorem lowerColBound_le_of_le {n : ℕ} (A B : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    lowerColBound n A B k ≤ k := by
  rw [lowerColBound_def, Finset.max'_le_iff]
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hk
  · exact le_of_lt (Finset.mem_filter.mp hi).2.1

theorem one_le_upperColBound (n : ℕ) (A B : Finset ℕ) (k : ℕ) :
    1 ≤ upperColBound n A B k := by
  rw [upperColBound_def, Finset.le_min'_iff]
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · omega
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1

theorem upperColBound_le_succ (n : ℕ) (A B : Finset ℕ) (k : ℕ) :
    upperColBound n A B k ≤ n + 1 :=
  Finset.min'_le _ (n + 1) (Finset.mem_insert_self _ _)

theorem le_upperColBound_of_le {n : ℕ} (A B : Finset ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    k ≤ upperColBound n A B k := by
  rw [upperColBound_def, Finset.le_min'_iff]
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hk
  · exact le_of_lt (Finset.mem_filter.mp hi).2.1

/-- For $1 \le k \le n + 1$, $p(A, B, k) \le k \le q(A, B, k)$, so the valid column interval is
always nonempty when $B \subseteq A$. -/
theorem lowerColBound_le_upperColBound {n : ℕ} (A B : Finset ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    lowerColBound n A B k ≤ upperColBound n A B k :=
  (lowerColBound_le_of_le A B hk1).trans (le_upperColBound_of_le A B hkn)

@[simp, grind =]
theorem lowerColBound_le_iff {n : ℕ} {A B : Finset ℕ} {k i : ℕ} :
    lowerColBound n A B k ≤ i ↔
      1 ≤ i ∧ ∀ j ∈ Finset.Icc 1 (n + 1), j < k → j ∉ A → j - 1 ∈ B → j ≤ i := by
  rw [lowerColBound_def, Finset.max'_le_iff]
  constructor
  · intro h
    refine ⟨h 1 (Finset.mem_insert_self _ _), fun j hj hjk hjA hjB ↦ ?_⟩
    exact h j (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hjk, hjA, hjB⟩))
  · rintro ⟨hi1, h⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi1
    · obtain ⟨hjIcc, hjk, hjA, hjB⟩ := Finset.mem_filter.mp hj
      exact h j hjIcc hjk hjA hjB

@[simp, grind =]
theorem le_upperColBound_iff {n : ℕ} {A B : Finset ℕ} {k i : ℕ} :
    i ≤ upperColBound n A B k ↔
      i ≤ n + 1 ∧ ∀ j ∈ Finset.Icc 1 (n + 1), k < j → j ∈ B → j - 1 ∉ A → i ≤ j := by
  rw [upperColBound_def, Finset.le_min'_iff]
  constructor
  · intro h
    refine ⟨h (n + 1) (Finset.mem_insert_self _ _), fun j hj hkj hjB hjA ↦ ?_⟩
    exact h j (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hkj, hjB, hjA⟩))
  · rintro ⟨hin, h⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hin
    · obtain ⟨hjIcc, hkj, hjB, hjA⟩ := Finset.mem_filter.mp hj
      exact h j hjIcc hkj hjB hjA

/-! ### Recursive counting matrices $M^\ell$, board counts $K(n, m)$ and $K(n)$, and Algorithm 1 -/

/-- Auxiliary zero-indexed dynamic-programming step: `kingCountStep n d` represents $M^{d + 1}$ for
$d \ge 0$, with $M^1_{A, k} = 1$ and
$M^{d + 2}_{A, k} = \sum_{B \subseteq A} \sum_{i = p(A,B,k)}^{q(A,B,k)} M^{d + 1}_{B, i}$. -/
def kingCountStep (n : ℕ) : ℕ → Matrix (TopRowSubset n) (ColIndex n) ℕ
  | 0 => Matrix.of fun _ _ ↦ 1
  | d + 1 =>
    Matrix.of fun A k ↦
      ∑ B ∈ (topRowPowerset n).attach.filter (fun B ↦ B.1 ⊆ A.1),
        ∑ i ∈ (colIndexFinset n).attach.filter
            (fun i ↦ lowerColBound n A.1 B.1 k.1 ≤ i.1 ∧ i.1 ≤ upperColBound n A.1 B.1 k.1),
          kingCountStep n d B i

/-- Sequence of $2^n \times (n + 1)$ matrices $M^\ell$ ($\ell \ge 1$):
for $\ell = 0$ we set all entries to $0$, for $\ell = 1$ all entries to $1$, and for $\ell \ge 2$
they satisfy the subset-interval double sum recurrence. -/
def kingCountMatrix (n ℓ : ℕ) : Matrix (TopRowSubset n) (ColIndex n) ℕ :=
  match ℓ with
  | 0 => 0
  | d + 1 => kingCountStep n d

theorem kingCountMatrix_def (n ℓ : ℕ) :
    kingCountMatrix n ℓ =
      match ℓ with
      | 0 => 0
      | d + 1 => kingCountStep n d := by rfl

@[simp]
theorem kingCountMatrix_zero (n : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    kingCountMatrix n 0 A k = 0 := by rfl

@[simp, grind =]
theorem kingCountMatrix_one (n : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    kingCountMatrix n 1 A k = 1 := by rfl

/-- Recurrence relation for $m^\ell_{A, k}$ for $\ell \ge 2$:
$m^\ell_{A, k} = \sum_{B \subseteq A} \sum_{i = p(A,B,k)}^{q(A,B,k)} m^{\ell - 1}_{B, i}$. -/
theorem kingCountMatrix_succ_succ (n d : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    kingCountMatrix n (d + 2) A k =
      ∑ B ∈ (topRowPowerset n).attach.filter (fun B ↦ B.1 ⊆ A.1),
        ∑ i ∈ (colIndexFinset n).attach.filter
            (fun i ↦ lowerColBound n A.1 B.1 k.1 ≤ i.1 ∧ i.1 ≤ upperColBound n A.1 B.1 k.1),
          kingCountMatrix n (d + 1) B i := by rfl

/-- Alternative natural-indexed sum form of the recurrence for $\ell > 1$, summing over
$B \in A.\mathrm{powerset}$ and $i \in \mathrm{Finset.Icc}\,(p(A,B,k))\,(q(A,B,k))$. -/
theorem kingCountMatrix_gt_one {n ℓ : ℕ} (hℓ : 1 < ℓ) (A : TopRowSubset n) (k : ColIndex n) :
    kingCountMatrix n ℓ A k =
      ∑ B ∈ A.1.powerset.attach,
        ∑ i ∈ (Finset.Icc (lowerColBound n A.1 B.1 k.1) (upperColBound n A.1 B.1 k.1)).attach,
          kingCountMatrix n (ℓ - 1)
            ⟨B.1, mem_topRowPowerset_iff.mpr
              ((Finset.mem_powerset.mp B.2).trans (mem_topRowPowerset_iff.mp A.2))⟩
            ⟨i.1, mem_colIndexFinset_iff.mpr
              ⟨(one_le_lowerColBound n A.1 B.1 k.1).trans (Finset.mem_Icc.mp i.2).1,
               (Finset.mem_Icc.mp i.2).2.trans (upperColBound_le_succ n A.1 B.1 k.1)⟩⟩ := by
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 2 := ⟨ℓ - 2, by omega⟩
  rw [kingCountMatrix_succ_succ]
  refine Finset.sum_bij
    (fun B hB ↦ ⟨B.1, Finset.mem_powerset.mpr (Finset.mem_filter.mp hB).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_attach _ _
  · intro B₁ _ B₂ _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro B _
    refine ⟨⟨B.1, mem_topRowPowerset_iff.mpr
      ((Finset.mem_powerset.mp B.2).trans (mem_topRowPowerset_iff.mp A.2))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.mem_powerset.mp B.2⟩, rfl⟩
  · intro B _
    refine Finset.sum_bij
      (fun i hi ↦ ⟨i.1, Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro i₁ _ i₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro i _
      refine ⟨⟨i.1, mem_colIndexFinset_iff.mpr
        ⟨(one_le_lowerColBound n A.1 B.1 k.1).trans (Finset.mem_Icc.mp i.2).1,
         (Finset.mem_Icc.mp i.2).2.trans (upperColBound_le_succ n A.1 B.1 k.1)⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.mem_Icc.mp i.2⟩, rfl⟩
    · intro _ _; rfl

/-- Rectangular enumeration formula $K(n, m) = \sum_{A \subseteq [n]} \sum_{k=1}^{n+1} m^m_{A, k}$
for a $2n \times 2m$ board (with $K(n, 0) = 1$ for the empty $2n \times 0$ board). -/
def rectBoardKingCount (n m : ℕ) : ℕ :=
  if m = 0 then 1
  else ∑ A : TopRowSubset n, ∑ k : ColIndex n, kingCountMatrix n m A k

theorem rectBoardKingCount_def (n m : ℕ) :
    rectBoardKingCount n m =
      if m = 0 then 1
      else ∑ A : TopRowSubset n, ∑ k : ColIndex n, kingCountMatrix n m A k := by rfl

@[simp]
theorem rectBoardKingCount_zero (n : ℕ) : rectBoardKingCount n 0 = 1 := by rfl

theorem rectBoardKingCount_of_pos {n m : ℕ} (hm : 1 ≤ m) :
    rectBoardKingCount n m =
      ∑ A : TopRowSubset n, ∑ k : ColIndex n, kingCountMatrix n m A k := by
  rw [rectBoardKingCount_def, ite_eq_right_iff]
  intro h
  omega

/-- Square $2n \times 2n$ chessboard enumeration formula
$K(n) = \sum_{A \subseteq [n]} \sum_{k=1}^{n+1} m^n_{A, k}$ (with $K(0) = 1$). -/
def evenBoardKingCount (n : ℕ) : ℕ :=
  rectBoardKingCount n n

theorem evenBoardKingCount_def (n : ℕ) :
    evenBoardKingCount n = rectBoardKingCount n n := by rfl

@[simp]
theorem evenBoardKingCount_zero : evenBoardKingCount 0 = 1 := by rfl

theorem evenBoardKingCount_of_pos {n : ℕ} (hn : 1 ≤ n) :
    evenBoardKingCount n =
      ∑ A : TopRowSubset n, ∑ k : ColIndex n, kingCountMatrix n n A k :=
  rectBoardKingCount_of_pos hn

/-- Explicit 4-step dynamic-programming procedure precomputing the bound
pair $(p(A, B, k), q(A, B, k))$ for all $B \subseteq A \subseteq [n]$ and $1 \le k \le n + 1$,
iterating from the all-ones matrix $M^1$ up to $M^n$, and summing all entries of $M^n$. -/
def kingCountAlgorithm (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    let bounds : Finset ℕ → Finset ℕ → ℕ → ℕ × ℕ :=
      fun A B k ↦ (lowerColBound n A B k, upperColBound n A B k)
    let step (prev : Finset ℕ → ℕ → ℕ) : Finset ℕ → ℕ → ℕ :=
      fun A k ↦
        ∑ B ∈ A.powerset,
          let pq := bounds A B k
          ∑ i ∈ Finset.Icc pq.1 pq.2, prev B i
    let mFinal := Nat.iterate step (n - 1) (fun _ _ ↦ 1)
    ∑ A ∈ topRowPowerset n, ∑ k ∈ colIndexFinset n, mFinal A k

theorem kingCountAlgorithm_def (n : ℕ) :
    kingCountAlgorithm n =
      if n = 0 then 1
      else
        let bounds : Finset ℕ → Finset ℕ → ℕ → ℕ × ℕ :=
          fun A B k ↦ (lowerColBound n A B k, upperColBound n A B k)
        let step (prev : Finset ℕ → ℕ → ℕ) : Finset ℕ → ℕ → ℕ :=
          fun A k ↦
            ∑ B ∈ A.powerset,
              let pq := bounds A B k
              ∑ i ∈ Finset.Icc pq.1 pq.2, prev B i
        let mFinal := Nat.iterate step (n - 1) (fun _ _ ↦ 1)
        ∑ A ∈ topRowPowerset n, ∑ k ∈ colIndexFinset n, mFinal A k := by rfl

/-! ### Horizontal reflection on strip indices -/

/-- Horizontal reflection of a subset $A \subseteq \{1, \ldots, n\}$, mapping square index $j$ to
$n + 1 - j$. -/
def reflectSubset (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun j ↦ n + 1 - j ∈ A)

theorem reflectSubset_def (n : ℕ) (A : Finset ℕ) :
    reflectSubset n A = (Finset.Icc 1 n).filter (fun j ↦ n + 1 - j ∈ A) := by rfl

@[simp, grind =]
theorem mem_reflectSubset_iff {n j : ℕ} {A : Finset ℕ} :
    j ∈ reflectSubset n A ↔ (1 ≤ j ∧ j ≤ n) ∧ n + 1 - j ∈ A := by
  rw [reflectSubset_def, Finset.mem_filter, Finset.mem_Icc]

theorem reflectSubset_subset_Icc (n : ℕ) (A : Finset ℕ) :
    reflectSubset n A ⊆ Finset.Icc 1 n :=
  Finset.filter_subset _ _

@[simp]
theorem reflectSubset_involutive {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    reflectSubset n (reflectSubset n A) = A := by
  ext j
  rw [mem_reflectSubset_iff, mem_reflectSubset_iff]
  constructor
  · rintro ⟨hj, -, hmem⟩
    have hsub : n + 1 - (n + 1 - j) = j := by omega
    rwa [hsub] at hmem
  · intro hjA
    have hj := Finset.mem_Icc.mp (hA hjA)
    refine ⟨hj, ⟨by omega, by omega⟩, ?_⟩
    have hsub : n + 1 - (n + 1 - j) = j := by omega
    rwa [hsub]

/-- Bundled horizontal reflection on `TopRowSubset n`. -/
def reflectTopRow (n : ℕ) (A : TopRowSubset n) : TopRowSubset n :=
  ⟨reflectSubset n A.1, mem_topRowPowerset_iff.mpr (reflectSubset_subset_Icc n A.1)⟩

@[simp]
theorem coe_reflectTopRow (n : ℕ) (A : TopRowSubset n) :
    (reflectTopRow n A).1 = reflectSubset n A.1 := by rfl

@[simp]
theorem reflectTopRow_involutive (n : ℕ) (A : TopRowSubset n) :
    reflectTopRow n (reflectTopRow n A) = A :=
  Subtype.ext (reflectSubset_involutive (mem_topRowPowerset_iff.mp A.2))

/-- Bundled horizontal reflection on `ColIndex n`, mapping $k \in [1, n + 1]$ to $n + 2 - k$. -/
def reflectCol (n : ℕ) (k : ColIndex n) : ColIndex n :=
  ⟨n + 2 - k.1, by
    have hk := mem_colIndexFinset_iff.mp k.2
    rw [mem_colIndexFinset_iff]
    omega⟩

@[simp]
theorem coe_reflectCol (n : ℕ) (k : ColIndex n) :
    (reflectCol n k).1 = n + 2 - k.1 := by rfl

@[simp]
theorem reflectCol_involutive (n : ℕ) (k : ColIndex n) :
    reflectCol n (reflectCol n k) = k := by
  have hk := mem_colIndexFinset_iff.mp k.2
  ext
  simp only [coe_reflectCol]
  omega

/-! ### Concrete computations for $n = 1, 2, 3, 7, 8$ -/

/-- Bound computation for $A = \{1, 2, 5, 7, 8\}$, $B = \{1, 2, 5, 7\}$, and $k = 4$ on $n = 8$
and $n = 7$: $p(A, B, 4) = 3$ and $q(A, B, 4) = 5$. -/
theorem example1_bounds_eval :
    lowerColBound 8 ({1, 2, 5, 7, 8} : Finset ℕ) ({1, 2, 5, 7} : Finset ℕ) 4 = 3 ∧
    upperColBound 8 ({1, 2, 5, 7, 8} : Finset ℕ) ({1, 2, 5, 7} : Finset ℕ) 4 = 5 ∧
    lowerColBound 7 ({1, 2, 5, 7, 8} : Finset ℕ) ({1, 2, 5, 7} : Finset ℕ) 4 = 3 ∧
    upperColBound 7 ({1, 2, 5, 7, 8} : Finset ℕ) ({1, 2, 5, 7} : Finset ℕ) 4 = 5 ∧
    lowerColBound 7 ({1, 2, 5, 7} : Finset ℕ) ({1, 2, 5, 7} : Finset ℕ) 4 = 3 ∧
    upperColBound 7 ({1, 2, 5, 7} : Finset ℕ) ({1, 2, 5, 7} : Finset ℕ) 4 = 5 := by
  decide

/-- In Example 1 (`KingsProblem.tex:440`), $A = \{1, 2, 5, 7, 8\}$ is not a subset of $[1, 7]$
(whereas $A \subseteq [1, 8]$, matching the $16 \times 2$ strips of Figure 5). -/
theorem example1_subset_mem_powerset_iff :
    ¬ ({1, 2, 5, 7, 8} : Finset ℕ) ∈ topRowPowerset 7 ∧
      ({1, 2, 5, 7, 8} : Finset ℕ) ∈ topRowPowerset 8 := by
  decide

/-- The eight row subsets of $\{1, 2, 3\}$ ordered as
$\{1, 2, 3\}, \{2, 3\}, \{1, 3\}, \{1, 2\}, \{3\}, \{2\}, \{1\}, \emptyset$. -/
def example2Rows : Fin 8 → TopRowSubset 3
  | 0 => ⟨{1, 2, 3}, by decide⟩
  | 1 => ⟨{2, 3}, by decide⟩
  | 2 => ⟨{1, 3}, by decide⟩
  | 3 => ⟨{1, 2}, by decide⟩
  | 4 => ⟨{3}, by decide⟩
  | 5 => ⟨{2}, by decide⟩
  | 6 => ⟨{1}, by decide⟩
  | 7 => ⟨∅, by decide⟩

/-- The four column indices $1, 2, 3, 4$ for $n = 3$. -/
def example2Cols (j : Fin 4) : ColIndex 3 :=
  ⟨j.1 + 1, by rw [mem_colIndexFinset_iff]; omega⟩

/-- Exact $8 \times 4$ matrix entries of $M^2$ for $n = 3$. -/
theorem example2_matrix2_entries :
    List.ofFn (fun r : Fin 8 ↦ List.ofFn (fun c : Fin 4 ↦
      kingCountMatrix 3 2 (example2Rows r) (example2Cols c))) =
      [[32, 32, 32, 32],
       [12, 16, 16, 16],
       [14, 14, 14, 14],
       [16, 16, 16, 12],
       [7, 7, 8, 8],
       [6, 8, 8, 6],
       [8, 8, 7, 7],
       [4, 4, 4, 4]] := by
  decide

/-- Exact $8 \times 4$ matrix entries of $M^3$ for $n = 3$. -/
theorem example2_matrix3_entries :
    List.ofFn (fun r : Fin 8 ↦ List.ofFn (fun c : Fin 4 ↦
      kingCountMatrix 3 3 (example2Rows r) (example2Cols c))) =
      [[408, 408, 408, 408],
       [88, 134, 134, 134],
       [110, 110, 110, 110],
       [134, 134, 134, 88],
       [38, 38, 46, 46],
       [30, 44, 44, 30],
       [46, 46, 38, 38],
       [16, 16, 16, 16]] := by
  decide

/-- Small-board values $K(1) = 4$, $K(2) = 79$, and $K(3) = 3600$, together with algorithm
evaluations `kingCountAlgorithm 1 = 4`, `kingCountAlgorithm 2 = 79`, and
`kingCountAlgorithm 3 = 3600`. -/
theorem evenBoardKingCount_small_values :
    evenBoardKingCount 1 = 4 ∧
    evenBoardKingCount 2 = 79 ∧
    evenBoardKingCount 3 = 3600 ∧
    kingCountAlgorithm 1 = 4 ∧
    kingCountAlgorithm 2 = 79 ∧
    kingCountAlgorithm 3 = 3600 := by
  decide

/-- Rectangular board count $K(3, 2) = 408$ for a $4 \times 6$ chessboard. -/
theorem rectBoardKingCount_three_two : rectBoardKingCount 3 2 = 408 := by
  decide

/-- The row subset $A = \{1, 3\} \subseteq [1, 3]$ is fixed under horizontal reflection. -/
theorem reflectTopRow_example2Row_two : reflectTopRow 3 (example2Rows 2) = example2Rows 2 := by
  decide

/-- Row-fixed counterexample for horizontal column reflection: in $M^2$ for $n = 3$ and the
non-palindromic row $A = \{2, 3\}$, column $1$ ($12$) does not equal column $3 + 2 - 1 = 4$ ($16$).
-/
theorem kingCountMatrix_col_one_ne_col_four_row_two_three :
    kingCountMatrix 3 2 (example2Rows 1) (example2Cols 0) ≠
      kingCountMatrix 3 2 (example2Rows 1) (example2Cols 3) := by
  decide

end Papers.arxiv_2111_10331
