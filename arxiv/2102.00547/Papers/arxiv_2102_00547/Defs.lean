module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marbarisha M. Kharkongor and
   Joseph Varghese Kureethara, "Maximum Number of Non-Intersecting Diagonals in Square Arrays",
   arXiv:2102.00547, https://arxiv.org/abs/2102.00547 (International Journal of Mathematical
   Archive, Vol. 11, no. 2, pp. 13-21, 2020). Original paper copyright (c) 2020-2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat

/-!
# Positive Diagonals and Non-Intersecting Arrangements in Square Arrays

Core definitions and APIs for positive diagonals of length $l$ in $n \times n$ square arrays,
non-intersecting diagonal arrangements, and the maximum number $D_l(n)$ of non-intersecting
$l$-diagonals.

## Main declarations

- **Unit squares and positive $1$-diagonals**: `Papers.arxiv_2102_00547.unitSquareCorners`,
  `Papers.arxiv_2102_00547.PosUnitDiag`, `Papers.arxiv_2102_00547.PosUnitDiag.latticePoints`,
  `Papers.arxiv_2102_00547.PosUnitDiag.Intersects`.
- **Positive $l$-diagonals and chain equivalence**: `Papers.arxiv_2102_00547.PosDiagonal`,
  `Papers.arxiv_2102_00547.PosDiagonal.unitDiags`,
  `Papers.arxiv_2102_00547.PosDiagonal.unitSquares`,
  `Papers.arxiv_2102_00547.PosDiagonal.latticePoints`,
  `Papers.arxiv_2102_00547.PosDiagonal.diagIndex`,
  `Papers.arxiv_2102_00547.IsPosDiagonalChain`,
  `Papers.arxiv_2102_00547.posDiagonalEquivChain`.
- **Intersection, arrangements, and $D_l(n)$**:
  `Papers.arxiv_2102_00547.PosDiagonal.Intersects`,
  `Papers.arxiv_2102_00547.IsNonIntersectingArrangement`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals`, and concrete positive/negative
  intersection sanity checks.

## Source correspondence

Read against `main.tex`:
- Unit squares, positive $1$-diagonals, and $1$-diagonal intersection (`lines 65–70`):
  `unitSquareCorners`, `PosUnitDiag`, `PosUnitDiag.latticePoints`, `PosUnitDiag.Intersects`.
- Definition 1 (`lines 71–74`) and lattice-point representation (`lines 670–674`):
  `PosDiagonal`, `PosDiagonal.unitDiags`, `PosDiagonal.unitSquares`,
  `PosDiagonal.latticePoints`, `PosDiagonal.diagIndex`, `IsPosDiagonalChain`,
  `posDiagonalEquivChain`, `PosDiagonal.Intersects`.
- Non-intersecting arrangements and $D_l(n)$ (`lines 436–438`):
  `IsNonIntersectingArrangement`, `maxNonIntersectingDiagonals`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00547

/-! ### 1. Unit Squares and Positive $1$-Diagonals -/

section UnitSquaresAndOneDiagonals

/-- The four lattice corner points of the unit square with bottom-left corner `s = (s.1, s.2)`. -/
@[expose]
def unitSquareCorners (s : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(s.1, s.2), (s.1 + 1, s.2), (s.1, s.2 + 1), (s.1 + 1, s.2 + 1)}

/-- Definitional unfolding of `Papers.arxiv_2102_00547.unitSquareCorners`. -/
theorem unitSquareCorners_def (s : ℕ × ℕ) :
    unitSquareCorners s = {(s.1, s.2), (s.1 + 1, s.2), (s.1, s.2 + 1), (s.1 + 1, s.2 + 1)} := rfl

/-- Membership characterization for `Papers.arxiv_2102_00547.unitSquareCorners`. -/
@[simp, grind =]
theorem mem_unitSquareCorners {s p : ℕ × ℕ} :
    p ∈ unitSquareCorners s ↔
      p = (s.1, s.2) ∨ p = (s.1 + 1, s.2) ∨ p = (s.1, s.2 + 1) ∨ p = (s.1 + 1, s.2 + 1) := by
  simp only [unitSquareCorners_def, Finset.mem_insert, Finset.mem_singleton]

/-- Stepping diagonally by `(1, 1)` from unit square `(x, y)` to `(x + 1, y + 1)` leaves
`(x + 1, y + 1)` as the unique shared lattice corner. -/
theorem inter_unitSquareCorners_diag_step (x y : ℕ) :
    unitSquareCorners (x, y) ∩ unitSquareCorners (x + 1, y + 1) = {(x + 1, y + 1)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_inter, mem_unitSquareCorners, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- A positive $1$-diagonal in an $n \times n$ array, identified with the unit square `(col, row)`
whose bottom-left corner `(col, row)` is joined to `(col + 1, row + 1)`. -/
@[ext]
structure PosUnitDiag (n : ℕ) where
  /-- Column index of the unit square in `Fin n`. -/
  col : Fin n
  /-- Row index of the unit square in `Fin n`. -/
  row : Fin n
  deriving DecidableEq

/-- Fintype instance on `Papers.arxiv_2102_00547.PosUnitDiag n` via `Fin n × Fin n`. -/
instance instFintypePosUnitDiag (n : ℕ) : Fintype (PosUnitDiag n) :=
  Fintype.ofEquiv (Fin n × Fin n)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun u ↦ (u.col, u.row), fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace PosUnitDiag

/-- The two endpoint lattice points `(col, row)` and `(col + 1, row + 1)` of a positive
$1$-diagonal `u` in the $(n + 1) \times (n + 1)$ lattice grid. -/
@[expose]
def latticePoints {n : ℕ} (u : PosUnitDiag n) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  {(u.col.castSucc, u.row.castSucc), (u.col.succ, u.row.succ)}

/-- Definitional unfolding of `Papers.arxiv_2102_00547.PosUnitDiag.latticePoints`. -/
theorem latticePoints_def {n : ℕ} (u : PosUnitDiag n) :
    u.latticePoints = {(u.col.castSucc, u.row.castSucc), (u.col.succ, u.row.succ)} := rfl

/-- Membership characterization for `Papers.arxiv_2102_00547.PosUnitDiag.latticePoints`. -/
@[simp, grind =]
theorem mem_latticePoints_iff {n : ℕ} {u : PosUnitDiag n} {p : Fin (n + 1) × Fin (n + 1)} :
    p ∈ u.latticePoints ↔
      p = (u.col.castSucc, u.row.castSucc) ∨ p = (u.col.succ, u.row.succ) := by
  simp only [latticePoints_def, Finset.mem_insert, Finset.mem_singleton]

/-- Every positive $1$-diagonal contains exactly two lattice points. -/
theorem card_latticePoints {n : ℕ} (u : PosUnitDiag n) : u.latticePoints.card = 2 := by
  rw [latticePoints_def, Finset.card_pair]
  intro h
  have hfst := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ (p.1 : ℕ)) h
  simp only [Fin.val_castSucc, Fin.val_succ] at hfst
  omega

/-- Every positive $1$-diagonal has a nonempty set of lattice points. -/
theorem latticePoints_nonempty {n : ℕ} (u : PosUnitDiag n) : u.latticePoints.Nonempty :=
  ⟨(u.col.castSucc, u.row.castSucc), mem_latticePoints_iff.mpr (Or.inl rfl)⟩

/-- Two positive $1$-diagonals intersect if they belong to the same unit square or share a common
lattice point. -/
@[expose]
def Intersects {n : ℕ} (u₁ u₂ : PosUnitDiag n) : Prop :=
  u₁ = u₂ ∨ ¬ Disjoint u₁.latticePoints u₂.latticePoints

/-- Definitional unfolding of `Papers.arxiv_2102_00547.PosUnitDiag.Intersects`. -/
theorem intersects_def {n : ℕ} (u₁ u₂ : PosUnitDiag n) :
    u₁.Intersects u₂ ↔ u₁ = u₂ ∨ ¬ Disjoint u₁.latticePoints u₂.latticePoints := Iff.rfl

/-- Two positive $1$-diagonals intersect if and only if their lattice-point sets are not
disjoint. -/
@[simp, grind =]
theorem intersects_iff_not_disjoint_latticePoints {n : ℕ} (u₁ u₂ : PosUnitDiag n) :
    u₁.Intersects u₂ ↔ ¬ Disjoint u₁.latticePoints u₂.latticePoints := by
  rw [intersects_def]
  constructor
  · rintro (rfl | h)
    · rw [Finset.not_disjoint_iff]
      obtain ⟨p, hp⟩ := u₁.latticePoints_nonempty
      exact ⟨p, hp, hp⟩
    · exact h
  · exact Or.inr

/-- Intersection of positive $1$-diagonals is reflexive. -/
theorem intersects_refl {n : ℕ} (u : PosUnitDiag n) : u.Intersects u :=
  Or.inl rfl

/-- Intersection of positive $1$-diagonals is symmetric. -/
theorem intersects_symm {n : ℕ} {u₁ u₂ : PosUnitDiag n} (h : u₁.Intersects u₂) :
    u₂.Intersects u₁ := by
  rw [intersects_iff_not_disjoint_latticePoints] at h ⊢
  exact fun hdis ↦ h hdis.symm

/-- Decidability of positive $1$-diagonal intersection. -/
instance instDecidableRelIntersects (n : ℕ) : DecidableRel (@Intersects n) :=
  fun u₁ u₂ ↦ inferInstanceAs (Decidable (u₁ = u₂ ∨ ¬ Disjoint u₁.latticePoints u₂.latticePoints))

end PosUnitDiag

end UnitSquaresAndOneDiagonals

/-! ### 2. Positive $l$-Diagonals and Chain Equivalence -/

section PosDiagonals

/-- A positive $l$-diagonal in an $n \times n$ square array, represented by its bottom-left
starting lattice point `(x, y)` with `1 ≤ l`, `x + l ≤ n`, and `y + l ≤ n`. -/
@[expose]
def PosDiagonal (n l : ℕ) : Type :=
  { p : Fin (n + 1) × Fin (n + 1) // 1 ≤ l ∧ (p.1 : ℕ) + l ≤ n ∧ (p.2 : ℕ) + l ≤ n }

/-- Decidable equality on `Papers.arxiv_2102_00547.PosDiagonal n l`. -/
instance instDecidableEqPosDiagonal (n l : ℕ) : DecidableEq (PosDiagonal n l) :=
  inferInstanceAs (DecidableEq
    { p : Fin (n + 1) × Fin (n + 1) // 1 ≤ l ∧ (p.1 : ℕ) + l ≤ n ∧ (p.2 : ℕ) + l ≤ n })

/-- Fintype instance on `Papers.arxiv_2102_00547.PosDiagonal n l`. -/
instance instFintypePosDiagonal (n l : ℕ) : Fintype (PosDiagonal n l) :=
  inferInstanceAs (Fintype
    { p : Fin (n + 1) × Fin (n + 1) // 1 ≤ l ∧ (p.1 : ℕ) + l ≤ n ∧ (p.2 : ℕ) + l ≤ n })

namespace PosDiagonal

/-- Construct a positive $l$-diagonal in an $n \times n$ array from its bottom-left starting
coordinates `(x, y)` and validity bounds `1 ≤ l`, `x + l ≤ n`, `y + l ≤ n`. -/
@[expose]
def mk {n l : ℕ} (x y : ℕ) (hl : 1 ≤ l) (hx : x + l ≤ n) (hy : y + l ≤ n) :
    PosDiagonal n l :=
  ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), hl, hx, hy⟩

/-- Starting $x$-coordinate (leftmost column index) of a positive $l$-diagonal. -/
@[expose]
def x {n l : ℕ} (d : PosDiagonal n l) : ℕ := (d.1.1 : ℕ)

/-- Starting $y$-coordinate (bottommost row index) of a positive $l$-diagonal. -/
@[expose]
def y {n l : ℕ} (d : PosDiagonal n l) : ℕ := (d.1.2 : ℕ)

/-- Every positive $l$-diagonal has length `1 ≤ l`. -/
theorem one_le_len {n l : ℕ} (d : PosDiagonal n l) : 1 ≤ l := d.2.1

/-- Column upper bound `d.x + l ≤ n` for a positive $l$-diagonal in an $n \times n$ array. -/
theorem x_add_le {n l : ℕ} (d : PosDiagonal n l) : d.x + l ≤ n := d.2.2.1

/-- Row upper bound `d.y + l ≤ n` for a positive $l$-diagonal in an $n \times n$ array. -/
theorem y_add_le {n l : ℕ} (d : PosDiagonal n l) : d.y + l ≤ n := d.2.2.2

/-- First starting coordinate of `Papers.arxiv_2102_00547.PosDiagonal.mk`. -/
@[simp, grind =]
theorem x_mk {n l : ℕ} (x y : ℕ) (hl : 1 ≤ l) (hx : x + l ≤ n) (hy : y + l ≤ n) :
    (PosDiagonal.mk x y hl hx hy).x = x := rfl

/-- Second starting coordinate of `Papers.arxiv_2102_00547.PosDiagonal.mk`. -/
@[simp, grind =]
theorem y_mk {n l : ℕ} (x y : ℕ) (hl : 1 ≤ l) (hx : x + l ≤ n) (hy : y + l ≤ n) :
    (PosDiagonal.mk x y hl hx hy).y = y := rfl

/-- Extensionality for `Papers.arxiv_2102_00547.PosDiagonal n l` in terms of `x` and `y`. -/
@[ext]
theorem ext {n l : ℕ} {d₁ d₂ : PosDiagonal n l} (hx : d₁.x = d₂.x) (hy : d₁.y = d₂.y) :
    d₁ = d₂ :=
  Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))

/-- Eta expansion for `Papers.arxiv_2102_00547.PosDiagonal n l` in terms of `PosDiagonal.mk`. -/
theorem eta {n l : ℕ} (d : PosDiagonal n l) :
    PosDiagonal.mk d.x d.y d.one_le_len d.x_add_le d.y_add_le = d :=
  ext rfl rfl

/-- There are no positive $0$-diagonals in any square array. -/
theorem isEmpty_zero_len (n : ℕ) : IsEmpty (PosDiagonal n 0) :=
  ⟨fun d ↦ by have := d.one_le_len; omega⟩

/-- There are no positive $l$-diagonals in a $0 \times 0$ array. -/
theorem isEmpty_zero_array (l : ℕ) : IsEmpty (PosDiagonal 0 l) :=
  ⟨fun d ↦ by have := d.one_le_len; have := d.x_add_le; omega⟩

/-- The `Finset` of `l` positive $1$-diagonals forming a positive $l$-diagonal `d`. -/
@[expose]
def unitDiags {n l : ℕ} (d : PosDiagonal n l) : Finset (PosUnitDiag n) :=
  (Finset.range l).attach.image fun t ↦
    ⟨⟨d.x + t.1, by have := Finset.mem_range.mp t.2; have := d.x_add_le; omega⟩,
     ⟨d.y + t.1, by have := Finset.mem_range.mp t.2; have := d.y_add_le; omega⟩⟩

/-- Definitional unfolding of `Papers.arxiv_2102_00547.PosDiagonal.unitDiags`. -/
theorem unitDiags_def {n l : ℕ} (d : PosDiagonal n l) :
    d.unitDiags = (Finset.range l).attach.image fun t ↦
      ⟨⟨d.x + t.1, by have := Finset.mem_range.mp t.2; have := d.x_add_le; omega⟩,
       ⟨d.y + t.1, by have := Finset.mem_range.mp t.2; have := d.y_add_le; omega⟩⟩ := rfl

/-- Membership characterization for `Papers.arxiv_2102_00547.PosDiagonal.unitDiags`. -/
@[simp, grind =]
theorem mem_unitDiags_iff {n l : ℕ} {d : PosDiagonal n l} {u : PosUnitDiag n} :
    u ∈ d.unitDiags ↔ ∃ t < l, (u.col : ℕ) = d.x + t ∧ (u.row : ℕ) = d.y + t := by
  rw [unitDiags_def, Finset.mem_image]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨t.1, Finset.mem_range.mp t.2, rfl, rfl⟩
  · rintro ⟨t, ht, hcol, hrow⟩
    refine ⟨⟨t, Finset.mem_range.mpr ht⟩, Finset.mem_attach _ _, ?_⟩
    ext
    · exact hcol.symm
    · exact hrow.symm

/-- A positive $l$-diagonal is composed of exactly `l` positive $1$-diagonals. -/
theorem card_unitDiags {n l : ℕ} (d : PosDiagonal n l) : d.unitDiags.card = l := by
  rw [unitDiags_def, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro t₁ t₂ h
    have hcol := congrArg (fun u : PosUnitDiag n ↦ (u.col : ℕ)) h
    dsimp only at hcol
    exact Subtype.ext (by omega)

/-- Every positive $l$-diagonal contains at least one positive $1$-diagonal. -/
theorem unitDiags_nonempty {n l : ℕ} (d : PosDiagonal n l) : d.unitDiags.Nonempty := by
  rw [← Finset.card_pos, card_unitDiags]
  exact d.one_le_len

/-- The `Finset` of `l` unit squares occupied by a positive $l$-diagonal `d`. -/
@[expose]
def unitSquares {n l : ℕ} (d : PosDiagonal n l) : Finset (Fin n × Fin n) :=
  d.unitDiags.image fun u ↦ (u.col, u.row)

/-- Definitional unfolding of `Papers.arxiv_2102_00547.PosDiagonal.unitSquares`. -/
theorem unitSquares_def {n l : ℕ} (d : PosDiagonal n l) :
    d.unitSquares = d.unitDiags.image fun u ↦ (u.col, u.row) := rfl

/-- Membership characterization for `Papers.arxiv_2102_00547.PosDiagonal.unitSquares`. -/
@[simp, grind =]
theorem mem_unitSquares_iff {n l : ℕ} {d : PosDiagonal n l} {s : Fin n × Fin n} :
    s ∈ d.unitSquares ↔ ∃ t < l, (s.1 : ℕ) = d.x + t ∧ (s.2 : ℕ) = d.y + t := by
  rw [unitSquares_def, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact mem_unitDiags_iff.mp hu
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨⟨s.1, s.2⟩, mem_unitDiags_iff.mpr ⟨t, ht, h1, h2⟩, rfl⟩

/-- Every positive $l$-diagonal occupies exactly `l` unit squares. -/
theorem card_unitSquares {n l : ℕ} (d : PosDiagonal n l) : d.unitSquares.card = l := by
  rw [unitSquares_def, Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ ?_), card_unitDiags]
  exact PosUnitDiag.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The `Finset` of `l + 1` lattice points traversed by a positive $l$-diagonal `d`. -/
@[expose]
def latticePoints {n l : ℕ} (d : PosDiagonal n l) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  (Finset.range (l + 1)).attach.image fun t ↦
    (⟨d.x + t.1, by have := Finset.mem_range.mp t.2; have := d.x_add_le; omega⟩,
     ⟨d.y + t.1, by have := Finset.mem_range.mp t.2; have := d.y_add_le; omega⟩)

/-- Definitional unfolding of `Papers.arxiv_2102_00547.PosDiagonal.latticePoints`. -/
theorem latticePoints_def {n l : ℕ} (d : PosDiagonal n l) :
    d.latticePoints = (Finset.range (l + 1)).attach.image fun t ↦
      (⟨d.x + t.1, by have := Finset.mem_range.mp t.2; have := d.x_add_le; omega⟩,
       ⟨d.y + t.1, by have := Finset.mem_range.mp t.2; have := d.y_add_le; omega⟩) := rfl

/-- Membership characterization for `Papers.arxiv_2102_00547.PosDiagonal.latticePoints`. -/
@[simp, grind =]
theorem mem_latticePoints_iff {n l : ℕ} {d : PosDiagonal n l} {p : Fin (n + 1) × Fin (n + 1)} :
    p ∈ d.latticePoints ↔ ∃ t ≤ l, (p.1 : ℕ) = d.x + t ∧ (p.2 : ℕ) = d.y + t := by
  rw [latticePoints_def, Finset.mem_image]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨t.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp t.2), rfl, rfl⟩
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨⟨t, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ht)⟩, Finset.mem_attach _ _, ?_⟩
    ext
    · exact h1.symm
    · exact h2.symm

/-- Every positive $l$-diagonal traverses exactly `l + 1` lattice points. -/
theorem card_latticePoints {n l : ℕ} (d : PosDiagonal n l) : d.latticePoints.card = l + 1 := by
  rw [latticePoints_def, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro t₁ t₂ h
    have h1 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ (p.1 : ℕ)) h
    dsimp only at h1
    exact Subtype.ext (by omega)

/-- The lattice points of a positive $l$-diagonal equal the union of the lattice points of its
constituent positive $1$-diagonals. -/
theorem latticePoints_eq_biUnion_unitDiags {n l : ℕ} (d : PosDiagonal n l) :
    d.latticePoints = d.unitDiags.biUnion PosUnitDiag.latticePoints := by
  ext p
  simp only [mem_latticePoints_iff, Finset.mem_biUnion, mem_unitDiags_iff,
    PosUnitDiag.mem_latticePoints_iff]
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    have hl := d.one_le_len
    by_cases hlt : t < l
    · refine ⟨⟨⟨d.x + t, by have := d.x_add_le; omega⟩,
          ⟨d.y + t, by have := d.y_add_le; omega⟩⟩, ⟨t, hlt, rfl, rfl⟩, Or.inl ?_⟩
      ext <;> simp [h1, h2]
    · have htl : t = l := by omega
      refine ⟨⟨⟨d.x + (l - 1), by have := d.x_add_le; omega⟩,
          ⟨d.y + (l - 1), by have := d.y_add_le; omega⟩⟩,
        ⟨l - 1, by omega, rfl, rfl⟩, Or.inr ?_⟩
      ext
      · simp [h1, htl]; omega
      · simp [h2, htl]; omega
  · rintro ⟨u, ⟨t, ht, hc, hr⟩, rfl | rfl⟩
    · exact ⟨t, by omega, by simp [hc], by simp [hr]⟩
    · exact ⟨t + 1, by omega, by simp [hc, add_assoc], by simp [hr, add_assoc]⟩

/-- The diagonal index `(d.y : ℤ) - (d.x : ℤ)` identifying the slope-$1$ diagonal line containing
`d`. -/
@[expose]
def diagIndex {n l : ℕ} (d : PosDiagonal n l) : ℤ :=
  (d.y : ℤ) - (d.x : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2102_00547.PosDiagonal.diagIndex`. -/
theorem diagIndex_def {n l : ℕ} (d : PosDiagonal n l) :
    d.diagIndex = (d.y : ℤ) - (d.x : ℤ) := rfl

/-- Every lattice point `(p.1, p.2)` on `d` satisfies `(p.2 : ℤ) - (p.1 : ℤ) = d.diagIndex`. -/
theorem diagIndex_eq_of_mem_latticePoints {n l : ℕ} {d : PosDiagonal n l}
    {p : Fin (n + 1) × Fin (n + 1)} (hp : p ∈ d.latticePoints) :
    (p.2 : ℤ) - (p.1 : ℤ) = d.diagIndex := by
  obtain ⟨t, _, h1, h2⟩ := mem_latticePoints_iff.mp hp
  rw [diagIndex_def, h1, h2]
  omega

/-- Positive $l$-diagonals on distinct diagonal lines have disjoint lattice-point sets. -/
theorem disjoint_latticePoints_of_diagIndex_ne {n l : ℕ} {d₁ d₂ : PosDiagonal n l}
    (hne : d₁.diagIndex ≠ d₂.diagIndex) : Disjoint d₁.latticePoints d₂.latticePoints := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  rw [← diagIndex_eq_of_mem_latticePoints hp₁, diagIndex_eq_of_mem_latticePoints hp₂]

end PosDiagonal

/-- Predicate characterizing an explicit chain `s : Fin l → Fin n × Fin n` of `l ≥ 1`
consecutive unit squares stepping diagonally by `(1, 1)` and sharing exactly one lattice corner at
each adjacent step. -/
@[expose]
def IsPosDiagonalChain {n l : ℕ} (s : Fin l → Fin n × Fin n) : Prop :=
  1 ≤ l ∧ ∀ t : Fin (l - 1),
    let s₁ := s ⟨t.1, by omega⟩
    let s₂ := s ⟨t.1 + 1, by omega⟩
    (unitSquareCorners (s₁.1.1, s₁.2.1) ∩ unitSquareCorners (s₂.1.1, s₂.2.1)).card = 1 ∧
      (s₂.1 : ℕ) = (s₁.1 : ℕ) + 1 ∧ (s₂.2 : ℕ) = (s₁.2 : ℕ) + 1

/-- Definitional unfolding of `Papers.arxiv_2102_00547.IsPosDiagonalChain`. -/
theorem isPosDiagonalChain_def {n l : ℕ} (s : Fin l → Fin n × Fin n) :
    IsPosDiagonalChain s ↔
      1 ≤ l ∧ ∀ t : Fin (l - 1),
        let s₁ := s ⟨t.1, by omega⟩
        let s₂ := s ⟨t.1 + 1, by omega⟩
        (unitSquareCorners (s₁.1.1, s₁.2.1) ∩ unitSquareCorners (s₂.1.1, s₂.2.1)).card = 1 ∧
          (s₂.1 : ℕ) = (s₁.1 : ℕ) + 1 ∧ (s₂.2 : ℕ) = (s₁.2 : ℕ) + 1 := Iff.rfl

/-- Coordinate formula along a diagonal chain: step `t < l` starts at `(s 0).1 + t, (s 0).2 + t`. -/
theorem IsPosDiagonalChain.coord_eq {n l : ℕ} {s : Fin l → Fin n × Fin n}
    (hs : IsPosDiagonalChain s) :
    ∀ (t : ℕ) (ht : t < l),
      ((s ⟨t, ht⟩).1 : ℕ) = ((s ⟨0, hs.1⟩).1 : ℕ) + t ∧
      ((s ⟨t, ht⟩).2 : ℕ) = ((s ⟨0, hs.1⟩).2 : ℕ) + t := by
  intro t
  induction t with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    have hlt : k < l := Nat.lt_of_succ_lt hk
    obtain ⟨ih1, ih2⟩ := ih hlt
    have hstep := hs.2 ⟨k, by omega⟩
    dsimp only at hstep
    exact ⟨by omega, by omega⟩

/-- Column bound `((s 0).1 : ℕ) + l ≤ n` for a valid positive diagonal chain. -/
theorem IsPosDiagonalChain.x_add_le {n l : ℕ} {s : Fin l → Fin n × Fin n}
    (hs : IsPosDiagonalChain s) : ((s ⟨0, hs.1⟩).1 : ℕ) + l ≤ n := by
  have hlt : l - 1 < l := by have := hs.1; omega
  have hlast := (IsPosDiagonalChain.coord_eq hs (l - 1) hlt).1
  have hbound : ((s ⟨l - 1, hlt⟩).1 : ℕ) < n := (s ⟨l - 1, hlt⟩).1.2
  have hl := hs.1
  omega

/-- Row bound `((s 0).2 : ℕ) + l ≤ n` for a valid positive diagonal chain. -/
theorem IsPosDiagonalChain.y_add_le {n l : ℕ} {s : Fin l → Fin n × Fin n}
    (hs : IsPosDiagonalChain s) : ((s ⟨0, hs.1⟩).2 : ℕ) + l ≤ n := by
  have hlt : l - 1 < l := by have := hs.1; omega
  have hlast := (IsPosDiagonalChain.coord_eq hs (l - 1) hlt).2
  have hbound : ((s ⟨l - 1, hlt⟩).2 : ℕ) < n := (s ⟨l - 1, hlt⟩).2.2
  have hl := hs.1
  omega

/-- Canonical equivalence between `Papers.arxiv_2102_00547.PosDiagonal n l` and chains of `l`
consecutive unit squares satisfying `Papers.arxiv_2102_00547.IsPosDiagonalChain`. -/
@[expose]
def posDiagonalEquivChain (n l : ℕ) :
    PosDiagonal n l ≃ { s : Fin l → Fin n × Fin n // IsPosDiagonalChain s } where
  toFun d :=
    ⟨fun t ↦ (⟨d.x + t.1, by have := d.x_add_le; omega⟩,
              ⟨d.y + t.1, by have := d.y_add_le; omega⟩),
      ⟨d.one_le_len, fun t ↦ by
        dsimp only
        refine ⟨?_, by omega, by omega⟩
        simp only [← add_assoc]
        rw [inter_unitSquareCorners_diag_step, Finset.card_singleton]⟩⟩
  invFun s :=
    PosDiagonal.mk (s.1 ⟨0, s.2.1⟩).1 (s.1 ⟨0, s.2.1⟩).2 s.2.1
      (IsPosDiagonalChain.x_add_le s.2) (IsPosDiagonalChain.y_add_le s.2)
  left_inv d := by
    apply PosDiagonal.ext <;> simp
  right_inv s := by
    ext t
    · exact ((IsPosDiagonalChain.coord_eq s.2 t.1 t.2).1).symm
    · exact ((IsPosDiagonalChain.coord_eq s.2 t.1 t.2).2).symm

/-- Forward application formula for `Papers.arxiv_2102_00547.posDiagonalEquivChain`. -/
@[simp]
theorem posDiagonalEquivChain_apply (n l : ℕ) (d : PosDiagonal n l) (t : Fin l) :
    (posDiagonalEquivChain n l d).1 t =
      (⟨d.x + t.1, by have := d.x_add_le; omega⟩,
       ⟨d.y + t.1, by have := d.y_add_le; omega⟩) := rfl

/-- Inverse application formula for `Papers.arxiv_2102_00547.posDiagonalEquivChain`. -/
@[simp]
theorem posDiagonalEquivChain_symm_apply (n l : ℕ)
    (s : { s : Fin l → Fin n × Fin n // IsPosDiagonalChain s }) :
    (posDiagonalEquivChain n l).symm s =
      PosDiagonal.mk (s.1 ⟨0, s.2.1⟩).1 (s.1 ⟨0, s.2.1⟩).2 s.2.1
        (IsPosDiagonalChain.x_add_le s.2) (IsPosDiagonalChain.y_add_le s.2) := rfl

end PosDiagonals

/-! ### 3. Intersection of $l$-Diagonals, Non-Intersecting Arrangements, and $D_l(n)$ -/

section NonIntersectingAndMax

namespace PosDiagonal

/-- Two positive $l$-diagonals intersect if any of their constituent positive $1$-diagonals
intersect. -/
@[expose]
def Intersects {n l : ℕ} (d₁ d₂ : PosDiagonal n l) : Prop :=
  ∃ u₁ ∈ d₁.unitDiags, ∃ u₂ ∈ d₂.unitDiags, u₁.Intersects u₂

/-- Definitional unfolding of `Papers.arxiv_2102_00547.PosDiagonal.Intersects`. -/
theorem intersects_def {n l : ℕ} (d₁ d₂ : PosDiagonal n l) :
    d₁.Intersects d₂ ↔ ∃ u₁ ∈ d₁.unitDiags, ∃ u₂ ∈ d₂.unitDiags, u₁.Intersects u₂ := Iff.rfl

/-- Two positive $l$-diagonals intersect if and only if their lattice-point sets are not
disjoint. -/
@[simp, grind =]
theorem intersects_iff_not_disjoint_latticePoints {n l : ℕ} (d₁ d₂ : PosDiagonal n l) :
    d₁.Intersects d₂ ↔ ¬ Disjoint d₁.latticePoints d₂.latticePoints := by
  rw [intersects_def]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, h⟩
    rw [PosUnitDiag.intersects_iff_not_disjoint_latticePoints, Finset.not_disjoint_iff] at h
    obtain ⟨p, hp₁, hp₂⟩ := h
    rw [Finset.not_disjoint_iff]
    refine ⟨p, ?_, ?_⟩ <;> rw [latticePoints_eq_biUnion_unitDiags, Finset.mem_biUnion]
    · exact ⟨u₁, hu₁, hp₁⟩
    · exact ⟨u₂, hu₂, hp₂⟩
  · intro h
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨p, hp₁, hp₂⟩ := h
    rw [latticePoints_eq_biUnion_unitDiags, Finset.mem_biUnion] at hp₁ hp₂
    obtain ⟨u₁, hu₁, hpu₁⟩ := hp₁
    obtain ⟨u₂, hu₂, hpu₂⟩ := hp₂
    refine ⟨u₁, hu₁, u₂, hu₂, ?_⟩
    rw [PosUnitDiag.intersects_iff_not_disjoint_latticePoints, Finset.not_disjoint_iff]
    exact ⟨p, hpu₁, hpu₂⟩

/-- Intersection of positive $l$-diagonals is reflexive. -/
theorem intersects_refl {n l : ℕ} (d : PosDiagonal n l) : d.Intersects d := by
  obtain ⟨u, hu⟩ := d.unitDiags_nonempty
  exact ⟨u, hu, u, hu, PosUnitDiag.intersects_refl u⟩

/-- Intersection of positive $l$-diagonals is symmetric. -/
theorem intersects_symm {n l : ℕ} {d₁ d₂ : PosDiagonal n l} (h : d₁.Intersects d₂) :
    d₂.Intersects d₁ := by
  rw [intersects_iff_not_disjoint_latticePoints] at h ⊢
  exact fun hdis ↦ h hdis.symm

/-- Decidability of positive $l$-diagonal intersection. -/
instance instDecidableRelIntersects (n l : ℕ) : DecidableRel (@Intersects n l) :=
  fun d₁ d₂ ↦
    inferInstanceAs (Decidable (∃ u₁ ∈ d₁.unitDiags, ∃ u₂ ∈ d₂.unitDiags, u₁.Intersects u₂))

/-- Positive $l$-diagonals with distinct diagonal indices do not intersect. -/
theorem not_intersects_of_diagIndex_ne {n l : ℕ} {d₁ d₂ : PosDiagonal n l}
    (hne : d₁.diagIndex ≠ d₂.diagIndex) : ¬ d₁.Intersects d₂ := by
  rw [intersects_iff_not_disjoint_latticePoints, not_not]
  exact disjoint_latticePoints_of_diagIndex_ne hne

end PosDiagonal

/-- A finite collection `S` of positive $l$-diagonals in an $n \times n$ array is
non-intersecting if distinct elements of `S` do not intersect. -/
@[expose]
def IsNonIntersectingArrangement {n l : ℕ} (S : Finset (PosDiagonal n l)) : Prop :=
  (S : Set (PosDiagonal n l)).Pairwise (fun d₁ d₂ ↦ ¬ d₁.Intersects d₂)

/-- Definitional unfolding of `Papers.arxiv_2102_00547.IsNonIntersectingArrangement`. -/
theorem isNonIntersectingArrangement_def {n l : ℕ} (S : Finset (PosDiagonal n l)) :
    IsNonIntersectingArrangement S ↔
      (S : Set (PosDiagonal n l)).Pairwise (fun d₁ d₂ ↦ ¬ d₁.Intersects d₂) := Iff.rfl

/-- An arrangement `S` is non-intersecting if and only if distinct diagonals in `S` have
disjoint lattice-point sets. -/
theorem isNonIntersectingArrangement_iff_pairwise_disjoint_latticePoints {n l : ℕ}
    {S : Finset (PosDiagonal n l)} :
    IsNonIntersectingArrangement S ↔
      (S : Set (PosDiagonal n l)).Pairwise
        (fun d₁ d₂ ↦ Disjoint d₁.latticePoints d₂.latticePoints) := by
  rw [isNonIntersectingArrangement_def]
  refine ⟨fun h d₁ hd₁ d₂ hd₂ hne ↦ ?_, fun h d₁ hd₁ d₂ hd₂ hne ↦ ?_⟩
  · simpa only [PosDiagonal.intersects_iff_not_disjoint_latticePoints, not_not] using
      h hd₁ hd₂ hne
  · simpa only [PosDiagonal.intersects_iff_not_disjoint_latticePoints, not_not] using
      h hd₁ hd₂ hne

/-- The empty arrangement is non-intersecting. -/
@[simp]
theorem isNonIntersectingArrangement_empty (n l : ℕ) :
    IsNonIntersectingArrangement (∅ : Finset (PosDiagonal n l)) := by
  simp [isNonIntersectingArrangement_def]

/-- Any sub-arrangement of a non-intersecting arrangement is non-intersecting. -/
theorem IsNonIntersectingArrangement.mono {n l : ℕ} {S T : Finset (PosDiagonal n l)}
    (hST : S ⊆ T) (hT : IsNonIntersectingArrangement T) : IsNonIntersectingArrangement S :=
  Set.Pairwise.mono (Finset.coe_subset.mpr hST) hT

/-- Decidability of `Papers.arxiv_2102_00547.IsNonIntersectingArrangement`. -/
instance instDecidablePredIsNonIntersectingArrangement (n l : ℕ) :
    DecidablePred (@IsNonIntersectingArrangement n l) :=
  fun S ↦ decidable_of_iff
    (∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ ≠ d₂ → ¬ d₁.Intersects d₂) Iff.rfl

/-- The maximum number $D_l(n)$ of non-intersecting positive $l$-diagonals that can be
accommodated in an $n \times n$ square array. -/
@[expose]
noncomputable def maxNonIntersectingDiagonals (l n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset (PosDiagonal n l), IsNonIntersectingArrangement S ∧ S.card = m}

/-- Definitional unfolding of `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals`. -/
theorem maxNonIntersectingDiagonals_def (l n : ℕ) :
    maxNonIntersectingDiagonals l n =
      sSup {m : ℕ | ∃ S : Finset (PosDiagonal n l), IsNonIntersectingArrangement S ∧ S.card = m} :=
  rfl

/-- The set of cardinalities of non-intersecting $l$-diagonal arrangements is nonempty (containing
`0` from `∅`). -/
theorem nonempty_nonIntersecting_cards (l n : ℕ) :
    {m : ℕ |
      ∃ S : Finset (PosDiagonal n l), IsNonIntersectingArrangement S ∧ S.card = m}.Nonempty :=
  ⟨0, ∅, isNonIntersectingArrangement_empty n l, Finset.card_empty⟩

/-- The set of cardinalities of non-intersecting $l$-diagonal arrangements is bounded above by
`Fintype.card (PosDiagonal n l)`. -/
theorem bddAbove_nonIntersecting_cards (l n : ℕ) :
    BddAbove
      {m : ℕ | ∃ S : Finset (PosDiagonal n l), IsNonIntersectingArrangement S ∧ S.card = m} :=
  ⟨Fintype.card (PosDiagonal n l), by
    rintro m ⟨S, _, rfl⟩
    exact Finset.card_le_univ S⟩

/-- Every non-intersecting arrangement has cardinality at most
`Papers.arxiv_2102_00547.maxNonIntersectingDiagonals l n`. -/
theorem card_le_maxNonIntersectingDiagonals {l n : ℕ} {S : Finset (PosDiagonal n l)}
    (hS : IsNonIntersectingArrangement S) : S.card ≤ maxNonIntersectingDiagonals l n :=
  le_csSup (bddAbove_nonIntersecting_cards l n) ⟨S, hS, rfl⟩

/-- There exists a non-intersecting arrangement realizing
`Papers.arxiv_2102_00547.maxNonIntersectingDiagonals l n`. -/
theorem exists_isNonIntersectingArrangement_card_eq (l n : ℕ) :
    ∃ S : Finset (PosDiagonal n l),
      IsNonIntersectingArrangement S ∧ S.card = maxNonIntersectingDiagonals l n :=
  Nat.sSup_mem (nonempty_nonIntersecting_cards l n) (bddAbove_nonIntersecting_cards l n)

/-- Upper-bound characterization of `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals l n`. -/
theorem maxNonIntersectingDiagonals_le_iff {l n M : ℕ} :
    maxNonIntersectingDiagonals l n ≤ M ↔
      ∀ S : Finset (PosDiagonal n l), IsNonIntersectingArrangement S → S.card ≤ M := by
  constructor
  · intro h S hS
    exact le_trans (card_le_maxNonIntersectingDiagonals hS) h
  · intro h
    rw [maxNonIntersectingDiagonals_def]
    exact csSup_le (nonempty_nonIntersecting_cards l n) (fun m ⟨S, hS, hm⟩ ↦ hm ▸ h S hS)

/-- No positive $0$-diagonals fit in any square array, so $D_0(n) = 0$. -/
@[simp]
theorem maxNonIntersectingDiagonals_zero_len (n : ℕ) :
    maxNonIntersectingDiagonals 0 n = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxNonIntersectingDiagonals_le_iff]
  intro S _
  have : IsEmpty (PosDiagonal n 0) := PosDiagonal.isEmpty_zero_len n
  simp [Finset.eq_empty_of_isEmpty S]

/-- No positive $l$-diagonals fit in a $0 \times 0$ square array, so $D_l(0) = 0$. -/
@[simp]
theorem maxNonIntersectingDiagonals_zero_array (l : ℕ) :
    maxNonIntersectingDiagonals l 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxNonIntersectingDiagonals_le_iff]
  intro S _
  have : IsEmpty (PosDiagonal 0 l) := PosDiagonal.isEmpty_zero_array l
  simp [Finset.eq_empty_of_isEmpty S]

end NonIntersectingAndMax

/-! ### 4. Concrete Positive and Negative Sanity Checks -/

section SanityChecks

/-- Positive intersection witness: in a $3 \times 3$ array, the $2$-diagonals starting at
`(0, 0)` and `(1, 1)` intersect (sharing the unit square `(1, 1)` and lattice points `(1, 1)` and
`(2, 2)`). -/
theorem posDiagonal_three_two_intersects_example :
    (PosDiagonal.mk 0 0 (by omega) (by omega) (by omega) : PosDiagonal 3 2).Intersects
      (PosDiagonal.mk 1 1 (by omega) (by omega) (by omega)) := by
  decide

/-- Negative intersection witness: in a $3 \times 3$ array, the $2$-diagonals starting at
`(0, 0)` and `(1, 0)` do not intersect. -/
theorem posDiagonal_three_two_not_intersects_example :
    ¬ (PosDiagonal.mk 0 0 (by omega) (by omega) (by omega) : PosDiagonal 3 2).Intersects
      (PosDiagonal.mk 1 0 (by omega) (by omega) (by omega)) := by
  decide

/-- Negative arrangement witness: the pair `{(0, 0), (1, 1)}` of $2$-diagonals in a
$3 \times 3$ array is not non-intersecting. -/
theorem not_isNonIntersectingArrangement_pair_example :
    ¬ IsNonIntersectingArrangement
      ({PosDiagonal.mk 0 0 (by omega) (by omega) (by omega),
        PosDiagonal.mk 1 1 (by omega) (by omega) (by omega)} : Finset (PosDiagonal 3 2)) := by
  decide

end SanityChecks

end Papers.arxiv_2102_00547
