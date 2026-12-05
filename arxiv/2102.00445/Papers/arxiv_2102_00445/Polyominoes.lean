module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.List.Chain
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Column-Convex and Convex Carlitz Polyominoes: Lattice Carriers and Symmetries

This module formalizes the lattice polyomino carriers, perimeter identities, column-chain
characterizations, reflection symmetries, and concrete figure witnesses for column-convex and convex
Carlitz polyominoes studied by Mansour, Rastegar, and Shabani (`arXiv:2102.00445v1`), proved in
Lean with standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2102.00445».colCells`, `Papers.«arxiv-2102.00445».rowCells`,
  `Papers.«arxiv-2102.00445».colCount`, `Papers.«arxiv-2102.00445».rowCount`,
  `Papers.«arxiv-2102.00445».horizHalfPerim`, `Papers.«arxiv-2102.00445».semiPerim`,
  `Papers.«arxiv-2102.00445».rowSemiPerim`, `Papers.«arxiv-2102.00445».firstColHeight`: slices,
  projection counts, horizontal half-perimeter, and semi-perimeter statistics.
- `Papers.«arxiv-2102.00445».IsColumnConvex`, `Papers.«arxiv-2102.00445».IsRowConvex`,
  `Papers.«arxiv-2102.00445».IsConvexPolyomino`, `Papers.«arxiv-2102.00445».IsOriginAnchored`,
  `Papers.«arxiv-2102.00445».colMin`, `Papers.«arxiv-2102.00445».colMax`,
  `Papers.«arxiv-2102.00445».botLevels`, `Papers.«arxiv-2102.00445».topLevels`,
  `Papers.«arxiv-2102.00445».IsCarlitz`, `Papers.«arxiv-2102.00445».IsTopMonotone`,
  `Papers.«arxiv-2102.00445».IsBotMonotone`: convexity, anchoring, column bounds, level counts,
  and boundary monotonicity predicates.
- `Papers.«arxiv-2102.00445».CCP`, `Papers.«arxiv-2102.00445».CP`,
  `Papers.«arxiv-2102.00445».CPt`, `Papers.«arxiv-2102.00445».CPb`,
  `Papers.«arxiv-2102.00445».CPbt`, `Papers.«arxiv-2102.00445».CCarlitz`,
  `Papers.«arxiv-2102.00445».ConvexCarlitz`, `Papers.«arxiv-2102.00445».ColChain`,
  `Papers.«arxiv-2102.00445».ccpEquivColChain`,
  `Papers.«arxiv-2102.00445».isRowConvex_ccpEquivColChain_iff`,
  `Papers.«arxiv-2102.00445».cpTopEquivBot`: canonical polyomino classes, column chains,
  unimodality, and vertical reflection equivalence.
- `Papers.«arxiv-2102.00445».polyominoPerimeter_eq_two_mul_semiPerim`,
  `Papers.«arxiv-2102.00445».polyominoPerimeter_eq_two_mul_rowSemiPerim`,
  `Papers.«arxiv-2102.00445».fig2Witness`, `Papers.«arxiv-2102.00445».fig10LeftWitness`,
  `Papers.«arxiv-2102.00445».fig10RightWitness`,
  `Papers.«arxiv-2102.00445».nonRowConvexCarlitzWitness_perimeter`: exposed perimeter identities,
  figure witnesses, and the Section 1 non-row-convex counterexample.

## Source correspondence
- `main.tex`, Sections 1 and 3 (lattice carriers, perimeter
  identities, Figures 1 and 3, vertical reflection symmetry).

## Formalization notes
- Section 1 (`main.tex`, lines 198, 249) writes $2(h(\nu) + v(\nu))$ from row/column counts for
  general polyominoes and swaps $h, v$ labels relative to Sections 2–3. On $\mathcal{CCP}$, exposed
  lattice perimeter equals $2(\mathrm{colCount} + \mathrm{horizHalfPerim})$ (which equals
  $2(\mathrm{colCount} + \mathrm{rowCount})$ on $\mathcal{CP}$, whereas
  `nonRowConvexCarlitzWitness` has exposed perimeter $14 \neq 2(3 + 3)$).
-/

@[expose] public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid
open scoped PowerSeries

/-! ### 1. Grid Slices, Perimeter Statistics, Convexity, Levels, and Polyomino Carriers -/

/-- Vertical slice $\{y \in \mathbb{Z} \mid (i, y) \in P\}$ of cells in column $i$. -/
def colCells (P : Finset (ℤ × ℤ)) (i : ℤ) : Finset ℤ := (P.filter fun c ↦ c.1 = i).image Prod.snd
lemma colCells_def (P : Finset (ℤ × ℤ)) (i : ℤ) :
    colCells P i = (P.filter fun c ↦ c.1 = i).image Prod.snd := rfl

@[simp, grind =] lemma mem_colCells {P : Finset (ℤ × ℤ)} {i y : ℤ} :
    y ∈ colCells P i ↔ (i, y) ∈ P := by
  simp only [colCells, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hP, ha⟩, hb⟩ ↦ ha ▸ hb ▸ hP, fun hP ↦ ⟨i, y, ⟨hP, rfl⟩, rfl⟩⟩

@[simp, grind =] lemma colCells_nonempty_iff {P : Finset (ℤ × ℤ)} {i : ℤ} :
    (colCells P i).Nonempty ↔ i ∈ projX P := by simp [Finset.Nonempty, mem_projX]

/-- Horizontal slice $\{x \in \mathbb{Z} \mid (x, j) \in P\}$ of cells in row $j$. -/
def rowCells (P : Finset (ℤ × ℤ)) (j : ℤ) : Finset ℤ := (P.filter fun c ↦ c.2 = j).image Prod.fst
lemma rowCells_def (P : Finset (ℤ × ℤ)) (j : ℤ) :
    rowCells P j = (P.filter fun c ↦ c.2 = j).image Prod.fst := rfl

@[simp, grind =] lemma mem_rowCells {P : Finset (ℤ × ℤ)} {j x : ℤ} :
    x ∈ rowCells P j ↔ (x, j) ∈ P := by
  simp only [rowCells, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hP, hb⟩, ha⟩ ↦ ha ▸ hb ▸ hP, fun hP ↦ ⟨x, j, ⟨hP, rfl⟩, rfl⟩⟩

@[simp, grind =] lemma rowCells_nonempty_iff {P : Finset (ℤ × ℤ)} {j : ℤ} :
    (rowCells P j).Nonempty ↔ j ∈ projY P := by simp [Finset.Nonempty, mem_projY]

/-- Number of occupied columns $|\pi_X(P)|$. -/
def colCount (P : Finset (ℤ × ℤ)) : ℕ := (projX P).card
lemma colCount_def (P : Finset (ℤ × ℤ)) : colCount P = (projX P).card := rfl

/-- Number of occupied rows $|\pi_Y(P)|$. -/
def rowCount (P : Finset (ℤ × ℤ)) : ℕ := (projY P).card
lemma rowCount_def (P : Finset (ℤ × ℤ)) : rowCount P = (projY P).card := rfl

/-- Half the number of horizontal exposed boundary steps $|\partial_H P| / 2$. -/
def horizHalfPerim (P : Finset (ℤ × ℤ)) : ℕ := (horizBoundary P).card / 2
lemma horizHalfPerim_def (P : Finset (ℤ × ℤ)) : horizHalfPerim P = (horizBoundary P).card / 2 := rfl

/-- Semi-perimeter $\mathrm{colCount}(P) + \mathrm{horizHalfPerim}(P)$. -/
def semiPerim (P : Finset (ℤ × ℤ)) : ℕ := colCount P + horizHalfPerim P
lemma semiPerim_def (P : Finset (ℤ × ℤ)) : semiPerim P = colCount P + horizHalfPerim P := rfl

/-- Projection semi-perimeter $\mathrm{colCount}(P) + \mathrm{rowCount}(P)$. -/
def rowSemiPerim (P : Finset (ℤ × ℤ)) : ℕ := colCount P + rowCount P
lemma rowSemiPerim_def (P : Finset (ℤ × ℤ)) : rowSemiPerim P = colCount P + rowCount P := rfl

/-- Number of cells in column $0$. -/
def firstColHeight (P : Finset (ℤ × ℤ)) : ℕ := (colCells P 0).card
lemma firstColHeight_def (P : Finset (ℤ × ℤ)) : firstColHeight P = (colCells P 0).card := rfl

/-- Column-convexity: each occupied column $i \in \mathrm{projX}(P)$ is an interval $[b, u)$. -/
def IsColumnConvex (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ i ∈ projX P, ∃ b u : ℤ, b < u ∧ colCells P i = Finset.Ico b u

@[simp, grind =] lemma isColumnConvex_iff {P : Finset (ℤ × ℤ)} :
    IsColumnConvex P ↔ ∀ i ∈ projX P, ∃ b u : ℤ, b < u ∧ colCells P i = Finset.Ico b u := Iff.rfl

/-- Row-convexity: each occupied row $j \in \mathrm{projY}(P)$ is an interval $[l, r)$. -/
def IsRowConvex (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ j ∈ projY P, ∃ l r : ℤ, l < r ∧ rowCells P j = Finset.Ico l r

@[simp, grind =] lemma isRowConvex_iff {P : Finset (ℤ × ℤ)} :
    IsRowConvex P ↔ ∀ j ∈ projY P, ∃ l r : ℤ, l < r ∧ rowCells P j = Finset.Ico l r := Iff.rfl

/-- Convex polyomino predicate: column-convex and row-convex polyomino. -/
def IsConvexPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino P ∧ IsColumnConvex P ∧ IsRowConvex P

@[simp, grind =] lemma isConvexPolyomino_iff {P : Finset (ℤ × ℤ)} :
    IsConvexPolyomino P ↔ IsPolyomino P ∧ IsColumnConvex P ∧ IsRowConvex P := Iff.rfl

/-- Origin anchoring: leftmost column at $x = 0$ and bottom cell of column $0$ at $y = 0$. -/
def IsOriginAnchored (P : Finset (ℤ × ℤ)) : Prop :=
  0 ∈ projX P ∧ (∀ x ∈ projX P, 0 ≤ x) ∧ 0 ∈ colCells P 0 ∧ (∀ y ∈ colCells P 0, 0 ≤ y)

@[simp, grind =] lemma isOriginAnchored_iff {P : Finset (ℤ × ℤ)} :
    IsOriginAnchored P ↔
      0 ∈ projX P ∧ (∀ x ∈ projX P, 0 ≤ x) ∧ 0 ∈ colCells P 0 ∧ (∀ y ∈ colCells P 0, 0 ≤ y) :=
  Iff.rfl

lemma mem_zero_zero_of_isOriginAnchored {P : Finset (ℤ × ℤ)} (h : IsOriginAnchored P) :
    (0, 0) ∈ P := mem_colCells.mp h.2.2.1

/-- Bottom coordinate $b_i(P)$ of column $i$ ($0$ if empty). -/
def colMin (P : Finset (ℤ × ℤ)) (i : ℤ) : ℤ :=
  if h : (colCells P i).Nonempty then (colCells P i).min' h else 0
lemma colMin_def (P : Finset (ℤ × ℤ)) (i : ℤ) :
    colMin P i = if h : (colCells P i).Nonempty then (colCells P i).min' h else 0 := rfl

/-- Top boundary coordinate $u_i(P)$ of column $i$, so column $i$ is $[b_i, u_i)$ ($0$ if empty). -/
def colMax (P : Finset (ℤ × ℤ)) (i : ℤ) : ℤ :=
  if h : (colCells P i).Nonempty then (colCells P i).max' h + 1 else 0
lemma colMax_def (P : Finset (ℤ × ℤ)) (i : ℤ) :
    colMax P i = if h : (colCells P i).Nonempty then (colCells P i).max' h + 1 else 0 := rfl

lemma colMin_eq_of_eq_Ico {P : Finset (ℤ × ℤ)} {i : ℤ} (b u : ℤ) (hbu : b < u)
    (hcol : colCells P i = Finset.Ico b u) : colMin P i = b := by
  have hne : (colCells P i).Nonempty := hcol ▸ Finset.nonempty_Ico.mpr hbu
  rw [colMin_def]; split_ifs
  exact le_antisymm (Finset.min'_le _ b (hcol ▸ Finset.mem_Ico.mpr ⟨le_rfl, hbu⟩))
    (Finset.le_min' _ _ _ fun y hy ↦ (Finset.mem_Ico.mp (hcol ▸ hy)).1)

lemma colMax_eq_of_eq_Ico {P : Finset (ℤ × ℤ)} {i : ℤ} (b u : ℤ) (hbu : b < u)
    (hcol : colCells P i = Finset.Ico b u) : colMax P i = u := by
  have hne : (colCells P i).Nonempty := hcol ▸ Finset.nonempty_Ico.mpr hbu
  rw [colMax_def]; split_ifs
  have hmax : (colCells P i).max' hne = u - 1 := le_antisymm
    (Finset.max'_le _ _ _ fun y hy ↦ by have := (Finset.mem_Ico.mp (hcol ▸ hy)).2; omega)
    (Finset.le_max' _ (u - 1) (by rw [hcol, Finset.mem_Ico]; omega))
  omega

lemma colMin_lt_colMax {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P) {i : ℤ} (hi : i ∈ projX P) :
    colMin P i < colMax P i := by
  obtain ⟨b, u, hbu, hcol⟩ := hcc i hi
  rwa [colMin_eq_of_eq_Ico b u hbu hcol, colMax_eq_of_eq_Ico b u hbu hcol]

lemma colCells_eq_Ico {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P) (i : ℤ) :
    colCells P i = Finset.Ico (colMin P i) (colMax P i) := by
  by_cases hi : i ∈ projX P
  · obtain ⟨b, u, hbu, hcol⟩ := hcc i hi
    rwa [colMin_eq_of_eq_Ico b u hbu hcol, colMax_eq_of_eq_Ico b u hbu hcol]
  · have hemp : ¬ (colCells P i).Nonempty := mt colCells_nonempty_iff.mp hi
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, colMin_def, colMax_def]; simp [hemp]

lemma colMin_zero_of_anchored {P : Finset (ℤ × ℤ)} (ha : IsOriginAnchored P) : colMin P 0 = 0 := by
  have hne : (colCells P 0).Nonempty := ⟨0, ha.2.2.1⟩
  rw [colMin_def]; split_ifs
  exact le_antisymm (Finset.min'_le _ 0 ha.2.2.1) (Finset.le_min' _ _ _ ha.2.2.2)

lemma colMax_zero_of_anchored {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P)
    (ha : IsOriginAnchored P) : colMax P 0 = (firstColHeight P : ℤ) := by
  have hcol := colCells_eq_Ico hcc 0; rw [colMin_zero_of_anchored ha] at hcol
  have hlt : 0 < colMax P 0 := by
    simpa [colMin_zero_of_anchored ha] using colMin_lt_colMax hcc ha.1
  rw [firstColHeight_def, hcol, Int.card_Ico]; omega

/-- Number of bottom levels $B(P)$. -/
def botLevels (P : Finset (ℤ × ℤ)) : ℕ :=
  ((projX P).filter fun i ↦ i + 1 ∈ projX P ∧ colMin P i = colMin P (i + 1)).card
lemma botLevels_def (P : Finset (ℤ × ℤ)) :
    botLevels P = ((projX P).filter fun i ↦ i + 1 ∈ projX P ∧ colMin P i = colMin P (i + 1)).card :=
  rfl

/-- Number of top levels $U(P)$. -/
def topLevels (P : Finset (ℤ × ℤ)) : ℕ :=
  ((projX P).filter fun i ↦ i + 1 ∈ projX P ∧ colMax P i = colMax P (i + 1)).card
lemma topLevels_def (P : Finset (ℤ × ℤ)) :
    topLevels P = ((projX P).filter fun i ↦ i + 1 ∈ projX P ∧ colMax P i = colMax P (i + 1)).card :=
  rfl

/-- Carlitz condition: $B(P) = 0$ and $U(P) = 0$. -/
def IsCarlitz (P : Finset (ℤ × ℤ)) : Prop := botLevels P = 0 ∧ topLevels P = 0
@[simp, grind =] lemma isCarlitz_iff {P : Finset (ℤ × ℤ)} :
    IsCarlitz P ↔ botLevels P = 0 ∧ topLevels P = 0 := Iff.rfl

/-- Non-increasing column tops $u_s(P) \le u_j(P)$ for $j \le s$. -/
def IsTopMonotone (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ ⦃j s : ℤ⦄, j ∈ projX P → s ∈ projX P → j ≤ s → colMax P s ≤ colMax P j

lemma isTopMonotone_iff {P : Finset (ℤ × ℤ)} :
    IsTopMonotone P ↔
      ∀ ⦃j s : ℤ⦄, j ∈ projX P → s ∈ projX P → j ≤ s → colMax P s ≤ colMax P j := Iff.rfl

/-- Non-decreasing column bottoms $b_j(P) \le b_s(P)$ for $j \le s$. -/
def IsBotMonotone (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ ⦃j s : ℤ⦄, j ∈ projX P → s ∈ projX P → j ≤ s → colMin P j ≤ colMin P s

lemma isBotMonotone_iff {P : Finset (ℤ × ℤ)} :
    IsBotMonotone P ↔
      ∀ ⦃j s : ℤ⦄, j ∈ projX P → s ∈ projX P → j ≤ s → colMin P j ≤ colMin P s := Iff.rfl

/-- Origin-anchored nonempty column-convex polyominoes $\mathcal{CCP}$. -/
@[ext] structure CCP where
  /-- Underlying finite set of lattice cells. -/
  val : Finset (ℤ × ℤ)
  isPolyomino : IsPolyomino val
  isColumnConvex : IsColumnConvex val
  isOriginAnchored : IsOriginAnchored val

/-- Origin-anchored nonempty convex polyominoes $\mathcal{CP}$. -/
@[ext] structure CP where
  /-- Underlying finite set of lattice cells. -/
  val : Finset (ℤ × ℤ)
  isConvexPolyomino : IsConvexPolyomino val
  isOriginAnchored : IsOriginAnchored val

/-- Origin-anchored convex polyominoes $\mathcal{CP}^t$ with non-increasing column tops. -/
@[ext] structure CPt where
  /-- Underlying finite set of lattice cells. -/
  val : Finset (ℤ × ℤ)
  isConvexPolyomino : IsConvexPolyomino val
  isOriginAnchored : IsOriginAnchored val
  isTopMonotone : IsTopMonotone val

/-- Origin-anchored convex polyominoes $\mathcal{CP}^b$ with non-decreasing column bottoms. -/
@[ext] structure CPb where
  /-- Underlying finite set of lattice cells. -/
  val : Finset (ℤ × ℤ)
  isConvexPolyomino : IsConvexPolyomino val
  isOriginAnchored : IsOriginAnchored val
  isBotMonotone : IsBotMonotone val

/-- Origin-anchored convex polyominoes $\mathcal{CP}^{bt} = \mathcal{CP}^t \cap \mathcal{CP}^b$. -/
@[ext] structure CPbt where
  /-- Underlying finite set of lattice cells. -/
  val : Finset (ℤ × ℤ)
  isConvexPolyomino : IsConvexPolyomino val
  isOriginAnchored : IsOriginAnchored val
  isBotMonotone : IsBotMonotone val
  isTopMonotone : IsTopMonotone val

/-- Origin-anchored column-convex Carlitz polyominoes. -/
@[ext] structure CCarlitz where
  /-- Underlying finite set of lattice cells. -/
  val : Finset (ℤ × ℤ)
  isPolyomino : IsPolyomino val
  isColumnConvex : IsColumnConvex val
  isOriginAnchored : IsOriginAnchored val
  isCarlitz : IsCarlitz val

/-- Origin-anchored convex Carlitz polyominoes. -/
@[ext] structure ConvexCarlitz where
  /-- Underlying finite set of lattice cells. -/
  val : Finset (ℤ × ℤ)
  isConvexPolyomino : IsConvexPolyomino val
  isOriginAnchored : IsOriginAnchored val
  isCarlitz : IsCarlitz val

/-- Forgetful inclusion $\mathcal{CP} \hookrightarrow \mathcal{CCP}$. -/
def CP.toCCP (ν : CP) : CCP :=
  ⟨ν.val, by exact ν.isConvexPolyomino.1, by exact ν.isConvexPolyomino.2.1,
    by exact ν.isOriginAnchored⟩

/-- Forgetful inclusion $\mathcal{CP}^t \hookrightarrow \mathcal{CP}$. -/
def CPt.toCP (ν : CPt) : CP := ⟨ν.val, by exact ν.isConvexPolyomino, by exact ν.isOriginAnchored⟩

/-- Forgetful inclusion $\mathcal{CP}^b \hookrightarrow \mathcal{CP}$. -/
def CPb.toCP (ν : CPb) : CP := ⟨ν.val, by exact ν.isConvexPolyomino, by exact ν.isOriginAnchored⟩

/-- Forgetful inclusion $\mathcal{CP}^{bt} \hookrightarrow \mathcal{CP}^t$. -/
def CPbt.toCPt (ν : CPbt) : CPt :=
  ⟨ν.val, by exact ν.isConvexPolyomino, by exact ν.isOriginAnchored, by exact ν.isTopMonotone⟩

/-- Forgetful inclusion $\mathcal{CP}^{bt} \hookrightarrow \mathcal{CP}^b$. -/
def CPbt.toCPb (ν : CPbt) : CPb :=
  ⟨ν.val, by exact ν.isConvexPolyomino, by exact ν.isOriginAnchored, by exact ν.isBotMonotone⟩

/-- Forgetful inclusion from column-convex Carlitz polyominoes into $\mathcal{CCP}$. -/
def CCarlitz.toCCP (ν : CCarlitz) : CCP :=
  ⟨ν.val, by exact ν.isPolyomino, by exact ν.isColumnConvex, by exact ν.isOriginAnchored⟩

/-- Forgetful inclusion from convex Carlitz polyominoes into $\mathcal{CP}$. -/
def ConvexCarlitz.toCP (ν : ConvexCarlitz) : CP :=
  ⟨ν.val, by exact ν.isConvexPolyomino, by exact ν.isOriginAnchored⟩

/-- Forgetful inclusion from convex Carlitz polyominoes into column-convex Carlitz polyominoes. -/
def ConvexCarlitz.toCCarlitz (ν : ConvexCarlitz) : CCarlitz :=
  ⟨ν.val, by exact ν.isConvexPolyomino.1, by exact ν.isConvexPolyomino.2.1,
    by exact ν.isOriginAnchored, by exact ν.isCarlitz⟩

/-! ### 2. Boundary Evenness, Perimeter Formulas, and Local Finiteness -/

private def shiftX (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.map (gridTranslateIso (1, 0)).toEquiv.toEmbedding

private lemma mem_shiftX {P : Finset (ℤ × ℤ)} {u : ℤ × ℤ} :
    u ∈ shiftX P ↔ (u.1 - 1, u.2) ∈ P := by
  simp only [shiftX, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
    gridTranslateIso_apply]
  refine ⟨fun ⟨⟨x, y⟩, hP, h⟩ ↦ ?_, fun hP ↦ ⟨(u.1 - 1, u.2), hP, by ext <;> simp⟩⟩
  have h1 : x + 1 = u.1 := congrArg Prod.fst h; have h2 : y + 0 = u.2 := congrArg Prod.snd h
  exact (show (x, y) = (u.1 - 1, u.2) by ext <;> omega) ▸ hP

private lemma horizBoundary_card_eq_two_mul_sdiff (P : Finset (ℤ × ℤ)) :
    (horizBoundary P).card = 2 * (P \ shiftX P).card := by
  let hL := (horizBoundary P).filter fun e ↦ e.2.1 = e.1.1 - 1
  let hR := (horizBoundary P).filter fun e ↦ ¬ e.2.1 = e.1.1 - 1
  have hsplit : (horizBoundary P).card = hL.card + hR.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hL_card : hL.card = (P \ shiftX P).card := by
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · intro e he; obtain ⟨heH, hx⟩ := Finset.mem_filter.mp he
      rw [horizBoundary_def, Finset.mem_filter, mem_exposedBoundary] at heH
      have he2 : (e.1.1 - 1, e.1.2) = e.2 := Prod.ext hx.symm heH.2
      exact Finset.mem_sdiff.mpr ⟨heH.1.1, mem_shiftX.not.mpr (he2 ▸ heH.1.2.1)⟩
    · intro e₁ he₁ e₂ he₂ h1
      obtain ⟨he₁H, hx₁⟩ := Finset.mem_filter.mp he₁; obtain ⟨he₂H, hx₂⟩ := Finset.mem_filter.mp he₂
      rw [horizBoundary_def, Finset.mem_filter] at he₁H he₂H
      exact Prod.ext h1 (Prod.ext (by rw [hx₁, hx₂, h1]) (by rw [← he₁H.2, ← he₂H.2, h1]))
    · intro u hu; rw [Finset.mem_sdiff, mem_shiftX] at hu
      refine ⟨(u, (u.1 - 1, u.2)), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      rw [horizBoundary_def, Finset.mem_filter, mem_exposedBoundary]
      exact ⟨⟨hu.1, hu.2, gridGraphZ2_adj_sub_one_fst u.1 u.2⟩, rfl⟩
  have hR_card : hR.card = (shiftX P \ P).card := by
    refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
    · intro e he; obtain ⟨heH, hx⟩ := Finset.mem_filter.mp he
      rw [horizBoundary_def, Finset.mem_filter, mem_exposedBoundary] at heH
      have hadj := gridGraphZ2_adj_iff.mp heH.1.2.2
      have he1 : (e.2.1 - 1, e.2.2) = e.1 := by ext <;> omega
      exact Finset.mem_sdiff.mpr ⟨mem_shiftX.mpr (he1.symm ▸ heH.1.1), heH.1.2.1⟩
    · intro e₁ he₁ e₂ he₂ h2
      obtain ⟨he₁H, hx₁⟩ := Finset.mem_filter.mp he₁; obtain ⟨he₂H, hx₂⟩ := Finset.mem_filter.mp he₂
      rw [horizBoundary_def, Finset.mem_filter, mem_exposedBoundary] at he₁H he₂H
      have hadj₁ := gridGraphZ2_adj_iff.mp he₁H.1.2.2
      have hadj₂ := gridGraphZ2_adj_iff.mp he₂H.1.2.2
      have h2x := congrArg Prod.fst h2
      exact Prod.ext (Prod.ext (by omega) (by rw [he₁H.2, he₂H.2, h2])) h2
    · intro v hv; rw [Finset.mem_sdiff, mem_shiftX] at hv
      refine ⟨((v.1 - 1, v.2), v), Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩, rfl⟩
      rw [horizBoundary_def, Finset.mem_filter, mem_exposedBoundary]
      exact ⟨⟨hv.1, hv.2, by simp [gridGraphZ2_adj]⟩, rfl⟩
  have heq_card : (shiftX P).card = P.card := Finset.card_map _
  have hs1 := Finset.card_sdiff_add_card_inter P (shiftX P)
  have hs2 := Finset.card_sdiff_add_card_inter (shiftX P) P
  rw [Finset.inter_comm] at hs2; rw [hsplit, hL_card, hR_card]; omega

/-- Every finite cell configuration has $|\partial_H P| = 2 \cdot \mathrm{horizHalfPerim}(P)$. -/
theorem horizBoundary_card_eq_two_mul_horizHalfPerim (P : Finset (ℤ × ℤ)) :
    (horizBoundary P).card = 2 * horizHalfPerim P := by
  rw [horizHalfPerim_def, horizBoundary_card_eq_two_mul_sdiff]; omega

lemma horizHalfPerim_eq_card_sdiff (P : Finset (ℤ × ℤ)) :
    horizHalfPerim P = (P.filter fun u ↦ (u.1 - 1, u.2) ∉ P).card := by
  have h1 := horizBoundary_card_eq_two_mul_sdiff P
  have h2 := horizBoundary_card_eq_two_mul_horizHalfPerim P
  have hsdiff : P \ shiftX P = P.filter fun u ↦ (u.1 - 1, u.2) ∉ P := by
    ext u; simp [Finset.mem_sdiff, mem_shiftX]
  rw [← hsdiff]; omega

/-- On row-convex configurations, `horizHalfPerim` equals `rowCount`. -/
theorem horizHalfPerim_eq_rowCount {P : Finset (ℤ × ℤ)} (hrc : IsRowConvex P) :
    horizHalfPerim P = rowCount P := by
  have h1 := horizBoundary_card_eq_two_mul_sdiff P
  have h2 := horizBoundary_card_eq_two_mul_horizHalfPerim P
  have hsdiff : (P \ shiftX P).card = rowCount P := by
    rw [rowCount_def]
    refine Finset.card_bij (fun u _ ↦ u.2)
      (fun u hu ↦ Finset.mem_image_of_mem Prod.snd (Finset.mem_sdiff.mp hu).1) ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ hy; rw [Finset.mem_sdiff, mem_shiftX] at hu₁ hu₂
      obtain ⟨l, r, _, hrow⟩ := hrc u₁.2 (Finset.mem_image_of_mem Prod.snd hu₁.1)
      have m1 : u₁.1 ∈ rowCells P u₁.2 := mem_rowCells.mpr hu₁.1
      have m2 : u₁.1 - 1 ∉ rowCells P u₁.2 := mt mem_rowCells.mp hu₁.2
      have m3 : u₂.1 ∈ rowCells P u₁.2 := hy ▸ mem_rowCells.mpr hu₂.1
      have m4 : u₂.1 - 1 ∉ rowCells P u₁.2 := hy ▸ mt mem_rowCells.mp hu₂.2
      rw [hrow, Finset.mem_Ico] at m1 m2 m3 m4; exact Prod.ext (by omega) hy
    · intro j hj; obtain ⟨l, r, hlr, hrow⟩ := hrc j hj; refine ⟨(l, j), ?_, rfl⟩
      rw [Finset.mem_sdiff, mem_shiftX, ← mem_rowCells, ← mem_rowCells, hrow, Finset.mem_Ico,
        Finset.mem_Ico]; omega
  omega

lemma vertBoundary_card_eq_two_mul_colCount {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P) :
    (vertBoundary P).card = 2 * colCount P := by
  let S := projX P ×ˢ (Finset.univ : Finset Bool)
  have hS : S.card = 2 * colCount P := by simp [S, colCount_def, mul_comm]
  rw [← hS]
  refine Finset.card_bij (fun e _ ↦ (e.1.1, decide (e.1.2 < e.2.2))) ?_ ?_ ?_
  · intro e he; rw [vertBoundary_def, Finset.mem_filter, mem_exposedBoundary] at he
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst he.1.1, Finset.mem_univ _⟩
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₁', y₁'⟩⟩ he₁ ⟨⟨x₂, y₂⟩, ⟨x₂', y₂'⟩⟩ he₂ heq
    rw [vertBoundary_def, Finset.mem_filter, mem_exposedBoundary] at he₁ he₂
    dsimp only at he₁ he₂ heq
    obtain ⟨rfl, hb⟩ := Prod.mk.inj heq
    obtain ⟨⟨h1P, h1nP, ha₁⟩, rfl⟩ := he₁; obtain ⟨⟨h2P, h2nP, ha₂⟩, rfl⟩ := he₂
    rw [gridGraphZ2_adj] at ha₁ ha₂
    have m1 := mem_colCells.mpr h1P; have m2 := mt mem_colCells.mp h1nP
    have m3 := mem_colCells.mpr h2P; have m4 := mt mem_colCells.mp h2nP
    rw [colCells_eq_Ico hcc x₁] at m1 m2 m3 m4; simp only [Finset.mem_Ico] at m1 m2 m3 m4
    by_cases hlt : y₁ < y₁'
    · have hlt₂ : y₂ < y₂' := of_decide_eq_true (hb ▸ decide_eq_true hlt)
      exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (Prod.ext rfl (by dsimp only; omega))
    · have hlt₂ : ¬ y₂ < y₂' := fun h ↦ hlt (of_decide_eq_true (hb.symm ▸ decide_eq_true h))
      exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (Prod.ext rfl (by dsimp only; omega))
  · rintro ⟨i, b⟩ hib
    have hi : i ∈ projX P := (Finset.mem_product.mp hib).1
    have hlt := colMin_lt_colMax hcc hi
    cases b
    · refine ⟨((i, colMin P i), (i, colMin P i - 1)), ?_, by simp⟩
      rw [vertBoundary_def, Finset.mem_filter, mem_exposedBoundary, ← mem_colCells,
        ← mem_colCells, colCells_eq_Ico hcc i, Finset.mem_Ico, Finset.mem_Ico]
      exact ⟨⟨⟨le_rfl, hlt⟩, by omega, by simp [gridGraphZ2_adj]⟩, rfl⟩
    · refine ⟨((i, colMax P i - 1), (i, colMax P i)), ?_, by simp⟩
      rw [vertBoundary_def, Finset.mem_filter, mem_exposedBoundary, ← mem_colCells,
        ← mem_colCells, colCells_eq_Ico hcc i, Finset.mem_Ico, Finset.mem_Ico]
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by simp [gridGraphZ2_adj]⟩, rfl⟩

/-- On column-convex configurations, exposed perimeter equals $2 \cdot \mathrm{semiPerim}(P)$. -/
theorem polyominoPerimeter_eq_two_mul_semiPerim {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P) :
    polyominoPerimeter P = 2 * semiPerim P := by
  rw [polyominoPerimeter_eq_horizBoundary_add_vertBoundary,
    horizBoundary_card_eq_two_mul_horizHalfPerim, vertBoundary_card_eq_two_mul_colCount hcc,
    semiPerim_def]; ring

/-- On every convex polyomino $\nu \in \mathcal{CP}$, exposed lattice perimeter equals
$2 \cdot \mathrm{rowSemiPerim}(\nu)$. -/
theorem polyominoPerimeter_eq_two_mul_rowSemiPerim (ν : CP) :
    polyominoPerimeter ν.1 = 2 * rowSemiPerim ν.1 := by
  rw [polyominoPerimeter_eq_two_mul_semiPerim ν.isConvexPolyomino.2.1, semiPerim_def,
    horizHalfPerim_eq_rowCount ν.isConvexPolyomino.2.2, rowSemiPerim_def]

lemma semiPerim_eq_rowSemiPerim (ν : CP) : semiPerim ν.1 = rowSemiPerim ν.1 := by
  rw [semiPerim_def, rowSemiPerim_def, horizHalfPerim_eq_rowCount ν.isConvexPolyomino.2.2]

lemma rowCount_le_horizHalfPerim (P : Finset (ℤ × ℤ)) : rowCount P ≤ horizHalfPerim P := by
  have h1 := two_mul_card_projY_le_card_horizBoundary P
  have h2 := horizBoundary_card_eq_two_mul_horizHalfPerim P
  rw [← rowCount_def] at h1; omega

lemma firstColHeight_le_rowCount (P : Finset (ℤ × ℤ)) : firstColHeight P ≤ rowCount P :=
  Finset.card_le_card fun _ hy ↦ mem_projY.mpr ⟨0, mem_colCells.mp hy⟩

lemma firstColHeight_le_horizHalfPerim (P : Finset (ℤ × ℤ)) :
    firstColHeight P ≤ horizHalfPerim P :=
  (firstColHeight_le_rowCount P).trans (rowCount_le_horizHalfPerim P)

lemma firstColHeight_pos_of_anchored {P : Finset (ℤ × ℤ)} (ha : IsOriginAnchored P) :
    1 ≤ firstColHeight P := Finset.card_pos.mpr ⟨0, ha.2.2.1⟩

private lemma walk_l1_le_length {P : Finset (ℤ × ℤ)} :
    ∀ {u v : P} (w : (polyominoGraph P).Walk u v),
      (u.1.1 - v.1.1).natAbs + (u.1.2 - v.1.2).natAbs ≤ w.length
  | _, _, .nil => by simp
  | u, _, @SimpleGraph.Walk.cons _ _ _ y _ hadj rest => by
    have hstep : (u.1.1 - y.1.1).natAbs + (u.1.2 - y.1.2).natAbs = 1 := hadj
    have hih := walk_l1_le_length rest; simp only [SimpleGraph.Walk.length_cons]; omega

private lemma finite_origin_polyomino_of_card_le (M : ℕ) :
    {P : Finset (ℤ × ℤ) | IsPolyomino P ∧ (0, 0) ∈ P ∧ P.card ≤ M}.Finite := by
  refine (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).powerset.finite_toSet.subset
    fun P ⟨hP, h0, hcard⟩ ↦ Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun u hu ↦ ?_)
  obtain ⟨w⟩ := hP.connected ⟨(0, 0), h0⟩ ⟨u, hu⟩; let p := w.toPath
  have hlen : p.1.length < P.card := by simpa [Fintype.card_coe] using p.2.length_lt
  have hl1 := walk_l1_le_length p.1
  dsimp only at hl1; simp only [Finset.mem_product, Finset.mem_Icc]; omega

private lemma card_le_sq_semiPerim (P : Finset (ℤ × ℤ)) : P.card ≤ (semiPerim P) ^ 2 :=
  (card_le_card_projX_mul_card_projY P).trans (by
    have := rowCount_le_horizHalfPerim P; rw [semiPerim_def, colCount_def]
    nlinarith [rowCount_def P])

private lemma isLocallyFiniteSize_of_injective_map {α β : Type*} (w : β → ℕ) {w' : α → ℕ}
    [Combinatorics.IsLocallyFiniteSize w] (f : α → β) (hf : Function.Injective f)
    (hw : ∀ x, w' x = w (f x)) : Combinatorics.IsLocallyFiniteSize w' where
  finite_sizeFiber n := by
    exact ((Combinatorics.IsLocallyFiniteSize.finite (w := w) n).preimage hf.injOn).subset
      fun x hx ↦ by
        rw [Combinatorics.mem_sizeFiber_iff, hw] at hx; exact Combinatorics.mem_sizeFiber_iff.mpr hx

instance instIsLocallyFiniteSizeSemiPerimCCP :
    Combinatorics.IsLocallyFiniteSize (fun ν : CCP ↦ semiPerim ν.1) where
  finite_sizeFiber n := by
    exact ((finite_origin_polyomino_of_card_le (n ^ 2)).preimage (fun _ _ _ _ h ↦ CCP.ext h)).subset
      fun ν hν ↦ ⟨ν.isPolyomino, mem_zero_zero_of_isOriginAnchored ν.isOriginAnchored,
        (Combinatorics.mem_sizeFiber_iff.mp hν) ▸ card_le_sq_semiPerim ν.1⟩

instance instIsLocallyFiniteSizeSemiPerimCCarlitz :
    Combinatorics.IsLocallyFiniteSize (fun ν : CCarlitz ↦ semiPerim ν.1) where
  finite_sizeFiber := by
    exact (isLocallyFiniteSize_of_injective_map (fun ν : CCP ↦ semiPerim ν.1) CCarlitz.toCCP
      (fun _ _ h ↦ CCarlitz.ext (congrArg CCP.val h)) fun _ ↦ rfl).finite_sizeFiber

instance instIsLocallyFiniteSizeSemiPerimCP :
    Combinatorics.IsLocallyFiniteSize (fun ν : CP ↦ semiPerim ν.1) where
  finite_sizeFiber := by
    exact (isLocallyFiniteSize_of_injective_map (fun ν : CCP ↦ semiPerim ν.1) CP.toCCP
      (fun _ _ h ↦ CP.ext (congrArg CCP.val h)) fun _ ↦ rfl).finite_sizeFiber

instance instIsLocallyFiniteSizeRowSemiPerimCP :
    Combinatorics.IsLocallyFiniteSize (fun ν : CP ↦ rowSemiPerim ν.1) where
  finite_sizeFiber := by
    exact (isLocallyFiniteSize_of_injective_map (fun ν : CP ↦ semiPerim ν.1) id
      Function.injective_id fun ν ↦ (semiPerim_eq_rowSemiPerim ν).symm).finite_sizeFiber

instance instIsLocallyFiniteSizeSemiPerimConvexCarlitz :
    Combinatorics.IsLocallyFiniteSize (fun ν : ConvexCarlitz ↦ semiPerim ν.1) where
  finite_sizeFiber := by
    exact (isLocallyFiniteSize_of_injective_map (fun ν : CP ↦ semiPerim ν.1) ConvexCarlitz.toCP
      (fun _ _ h ↦ ConvexCarlitz.ext (congrArg CP.val h)) fun _ ↦ rfl).finite_sizeFiber

instance instIsLocallyFiniteSizeRowSemiPerimConvexCarlitz :
    Combinatorics.IsLocallyFiniteSize (fun ν : ConvexCarlitz ↦ rowSemiPerim ν.1) where
  finite_sizeFiber := by
    exact (isLocallyFiniteSize_of_injective_map (fun ν : CP ↦ rowSemiPerim ν.1) ConvexCarlitz.toCP
      (fun _ _ h ↦ ConvexCarlitz.ext (congrArg CP.val h)) fun _ ↦ rfl).finite_sizeFiber

instance instIsLocallyFiniteSizePerimCCarlitz :
    Combinatorics.IsLocallyFiniteSize (fun ν : CCarlitz ↦ polyominoPerimeter ν.1) where
  finite_sizeFiber m := by
    exact (Combinatorics.IsLocallyFiniteSize.finite
      (w := fun ν : CCarlitz ↦ semiPerim ν.1) (m / 2)).subset fun ν hν ↦ by
      rw [Combinatorics.mem_sizeFiber_iff] at hν ⊢
      have hp := polyominoPerimeter_eq_two_mul_semiPerim ν.isColumnConvex; omega

instance instIsLocallyFiniteSizePerimConvexCarlitz :
    Combinatorics.IsLocallyFiniteSize (fun ν : ConvexCarlitz ↦ polyominoPerimeter ν.1) where
  finite_sizeFiber := by
    exact (isLocallyFiniteSize_of_injective_map (fun ν : CCarlitz ↦ polyominoPerimeter ν.1)
      ConvexCarlitz.toCCarlitz (fun _ _ h ↦ ConvexCarlitz.ext (congrArg CCarlitz.val h))
      fun _ ↦ rfl).finite_sizeFiber

/-- Every bipartite `(colCount, horizHalfPerim)` fiber of `CCP` is finite. -/
lemma finite_bipartiteFiber_ccp (m k : ℕ) :
    {ν : CCP | colCount ν.1 = m ∧ horizHalfPerim ν.1 = k}.Finite :=
  (Combinatorics.IsLocallyFiniteSize.finite (w := fun ν : CCP ↦ semiPerim ν.1) (m + k)).subset
    fun ν hν ↦ by rw [Combinatorics.mem_sizeFiber_iff, semiPerim_def, hν.1, hν.2]

/-! ### 3. Column Chains, Unimodality, Vertical Reflection, and Concrete Witnesses -/

/-- Canonical representation of an origin-anchored column-convex polyomino as a nonempty list of
overlapping vertical intervals $(b_i, u_i)$ with $b_0 = 0$ and $b_i < u_i$. -/
@[ext] structure ColChain where
  /-- Nonempty list of `(bottom, top)` column interval endpoints. -/
  cols : List (ℤ × ℤ)
  ne_nil : cols ≠ []
  head_fst : (cols.head ne_nil).1 = 0
  valid_intervals : ∀ c ∈ cols, c.1 < c.2
  adj_overlap : cols.IsChain fun c₁ c₂ ↦ max c₁.1 c₂.1 < min c₁.2 c₂.2

/-- Underlying `Finset (ℤ × ℤ)` of cells built from a list of vertical intervals. -/
def chainCells (l : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin l.length)).biUnion fun i ↦
    (Finset.Ico (l[i.1]).1 (l[i.1]).2).image fun y ↦ ((i.1 : ℤ), y)

@[simp] lemma mem_chainCells {l : List (ℤ × ℤ)} {x y : ℤ} :
    (x, y) ∈ chainCells l ↔
      ∃ i : Fin l.length, (i.1 : ℤ) = x ∧ y ∈ Finset.Ico (l[i.1]).1 (l[i.1]).2 := by
  simp only [chainCells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  exact ⟨fun ⟨i, y', hy', hx, hy⟩ ↦ ⟨i, hx, hy ▸ hy'⟩, fun ⟨i, hx, hy⟩ ↦ ⟨i, y, hy, hx, rfl⟩⟩

lemma colCells_chainCells (l : List (ℤ × ℤ)) (i : Fin l.length) :
    colCells (chainCells l) (i.1 : ℤ) = Finset.Ico (l[i.1]).1 (l[i.1]).2 := by
  ext y; rw [mem_colCells, mem_chainCells]
  exact ⟨fun ⟨j, hj, hy⟩ ↦ Fin.ext (Int.ofNat.inj hj) ▸ hy, fun hy ↦ ⟨i, rfl, hy⟩⟩

lemma colCells_chainCells_of_out {l : List (ℤ × ℤ)} {x : ℤ}
    (hx : x < 0 ∨ (l.length : ℤ) ≤ x) : colCells (chainCells l) x = ∅ := by
  ext y; rw [mem_colCells, mem_chainCells]
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i hi _; have := i.2; omega

lemma projX_chainCells {l : List (ℤ × ℤ)} (hv : ∀ c ∈ l, c.1 < c.2) :
    projX (chainCells l) = Finset.Ico 0 (l.length : ℤ) := by
  ext x; rw [← colCells_nonempty_iff, Finset.mem_Ico]
  by_cases hx : 0 ≤ x ∧ x < (l.length : ℤ)
  · have hi : x.toNat < l.length := by omega
    have hcol : colCells (chainCells l) x = Finset.Ico (l[x.toNat]).1 (l[x.toNat]).2 := by
      convert colCells_chainCells l ⟨x.toNat, hi⟩ using 2; exact (Int.toNat_of_nonneg hx.1).symm
    rw [hcol, Finset.nonempty_Ico]; exact ⟨fun _ ↦ hx, fun _ ↦ hv _ (List.getElem_mem hi)⟩
  · rw [colCells_chainCells_of_out (by omega)]
    exact ⟨fun h ↦ False.elim (Finset.not_nonempty_empty h), fun h ↦ False.elim (hx h)⟩

private lemma reachable_same_col {P : Finset (ℤ × ℤ)} {x b u : ℤ}
    (hsub : ∀ y ∈ Finset.Ico b u, (x, y) ∈ P) {y₁ y₂ : ℤ}
    (hy₁ : y₁ ∈ Finset.Ico b u) (hy₂ : y₂ ∈ Finset.Ico b u) :
    (polyominoGraph P).Reachable ⟨(x, y₁), hsub y₁ hy₁⟩ ⟨(x, y₂), hsub y₂ hy₂⟩ := by
  suffices hle : ∀ (d : ℕ) {a c : ℤ} (ha : a ∈ Finset.Ico b u) (hc : c ∈ Finset.Ico b u),
      c - a = d → (polyominoGraph P).Reachable ⟨(x, a), hsub a ha⟩ ⟨(x, c), hsub c hc⟩ by
    rcases le_total y₁ y₂ with h | h
    · exact hle (y₂ - y₁).toNat hy₁ hy₂ (Int.toNat_of_nonneg (by omega)).symm
    · exact (hle (y₁ - y₂).toNat hy₂ hy₁ (Int.toNat_of_nonneg (by omega)).symm).symm
  intro d; induction d with
  | zero =>
    intro a c ha hc hd; have hyeq : a = c := by omega
    subst hyeq; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro a c ha hc hd; rw [Finset.mem_Ico] at ha hc
    have ha' : a + 1 ∈ Finset.Ico b u := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hadj : (polyominoGraph P).Adj ⟨(x, a), hsub a (Finset.mem_Ico.mpr ha)⟩
        ⟨(x, a + 1), hsub (a + 1) ha'⟩ := by
      rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp only; omega
    exact hadj.reachable.trans (ih ha' (Finset.mem_Ico.mpr hc) (by omega))

private lemma isPolyomino_chainCells (C : ColChain) : IsPolyomino (chainCells C.cols) := by
  let P := chainCells C.cols
  have hpos : 0 < C.cols.length := List.length_pos_iff.mpr C.ne_nil
  have hhead : C.cols[0] = C.cols.head C.ne_nil := List.getElem_zero hpos
  have h0P : (0, 0) ∈ P := by
    refine mem_chainCells.mpr ⟨⟨0, hpos⟩, rfl, Finset.mem_Ico.mpr ?_⟩
    have hlt := C.valid_intervals _ (List.getElem_mem hpos)
    rw [hhead, C.head_fst] at hlt ⊢; exact ⟨le_rfl, hlt⟩
  have hcol_mem : ∀ (i : Fin C.cols.length) (y : ℤ),
      y ∈ Finset.Ico (C.cols[i.1]).1 (C.cols[i.1]).2 → ((i.1 : ℤ), y) ∈ P :=
    fun i y hy ↦ mem_chainCells.mpr ⟨i, rfl, hy⟩
  have hbase : ∀ (i : ℕ) (hi : i < C.cols.length),
      (polyominoGraph P).Reachable ⟨(0, 0), h0P⟩
        ⟨((i : ℤ), (C.cols[i]).1), hcol_mem ⟨i, hi⟩ _
          (Finset.mem_Ico.mpr ⟨le_rfl, C.valid_intervals _ (List.getElem_mem hi)⟩)⟩ := by
    intro i; induction i with
    | zero =>
      intro hi; have hb0 : (C.cols[0]).1 = 0 := by rw [hhead, C.head_fst]
      convert SimpleGraph.Reachable.refl (⟨(0, 0), h0P⟩ : P)
    | succ i ih =>
      intro hi1; have hi : i < C.cols.length := Nat.lt_of_succ_lt hi1
      have hov := List.isChain_iff_getElem.mp C.adj_overlap i hi1
      let y₀ := max (C.cols[i]).1 (C.cols[i + 1]).1
      have hy₀_i : y₀ ∈ Finset.Ico (C.cols[i]).1 (C.cols[i]).2 :=
        Finset.mem_Ico.mpr ⟨le_max_left _ _, lt_of_lt_of_le hov (min_le_left _ _)⟩
      have hy₀_i1 : y₀ ∈ Finset.Ico (C.cols[i + 1]).1 (C.cols[i + 1]).2 :=
        Finset.mem_Ico.mpr ⟨le_max_right _ _, lt_of_lt_of_le hov (min_le_right _ _)⟩
      have hr1 := reachable_same_col (hcol_mem ⟨i, hi⟩)
        (Finset.mem_Ico.mpr ⟨le_rfl, C.valid_intervals _ (List.getElem_mem hi)⟩) hy₀_i
      have hadj : (polyominoGraph P).Adj ⟨((i : ℤ), y₀), hcol_mem ⟨i, hi⟩ y₀ hy₀_i⟩
          ⟨(((i + 1 : ℕ) : ℤ), y₀), hcol_mem ⟨i + 1, hi1⟩ y₀ hy₀_i1⟩ := by
        rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp only; omega
      have hr2 := reachable_same_col (hcol_mem ⟨i + 1, hi1⟩) hy₀_i1
        (Finset.mem_Ico.mpr ⟨le_rfl, C.valid_intervals _ (List.getElem_mem hi1)⟩)
      exact (ih hi).trans (hr1.trans (hadj.reachable.trans hr2))
  have hr : ∀ u : P, (polyominoGraph P).Reachable ⟨(0, 0), h0P⟩ u := by
    rintro ⟨⟨x, y⟩, hxy⟩; obtain ⟨i, rfl, hy⟩ := mem_chainCells.mp hxy
    exact (hbase i.1 i.2).trans (reachable_same_col (hcol_mem i)
      (Finset.mem_Ico.mpr ⟨le_rfl, C.valid_intervals _ (List.getElem_mem i.2)⟩) hy)
  exact ⟨⟨(0, 0), h0P⟩, @SimpleGraph.Connected.mk _ _ (fun u v ↦ (hr u).symm.trans (hr v))
    ⟨⟨(0, 0), h0P⟩⟩⟩

private lemma walk_projX_ivt {P : Finset (ℤ × ℤ)} :
    ∀ {u v : P} (_ : (polyominoGraph P).Walk u v) {z : ℤ},
      u.1.1 ≤ z → z ≤ v.1.1 → z ∈ projX P
  | u, _, .nil, z, h1, h2 => (show z = u.1.1 by omega) ▸ Finset.mem_image_of_mem Prod.fst u.2
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ hadj rest, z, h1, h2 => by
    have hstep : (u.1.1 - w.1.1).natAbs + (u.1.2 - w.1.2).natAbs = 1 := hadj
    by_cases hzu : z = u.1.1
    · exact hzu ▸ Finset.mem_image_of_mem Prod.fst u.2
    · exact walk_projX_ivt rest (by omega) h2

private lemma walk_cross_col {P : Finset (ℤ × ℤ)} {i : ℤ} :
    ∀ {u v : P} (_ : (polyominoGraph P).Walk u v),
      u.1.1 ≤ i → i + 1 ≤ v.1.1 → ∃ y : ℤ, (i, y) ∈ P ∧ (i + 1, y) ∈ P
  | _, _, .nil, h1, h2 => by omega
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ hadj rest, h1, h2 => by
    have hstep : (u.1.1 - w.1.1).natAbs + (u.1.2 - w.1.2).natAbs = 1 := hadj
    by_cases hw : w.1.1 ≤ i
    · exact walk_cross_col rest hw h2
    · have hu_eq : u.1 = (i, u.1.2) := Prod.ext (by omega) rfl
      have hw_eq : w.1 = (i + 1, u.1.2) := Prod.ext (by omega) (by omega)
      exact ⟨u.1.2, hu_eq ▸ u.2, hw_eq ▸ w.2⟩

lemma projX_eq_Ico_colCount (ν : CCP) : projX ν.1 = Finset.Ico 0 (colCount ν.1 : ℤ) := by
  have ha := ν.isOriginAnchored; have hne : (projX ν.1).Nonempty := ⟨0, ha.1⟩
  let m := (projX ν.1).max' hne; have hm_mem : m ∈ projX ν.1 := Finset.max'_mem _ hne
  have hm_nonneg : 0 ≤ m := ha.2.1 m hm_mem; obtain ⟨ym, hym⟩ := mem_projX.mp hm_mem
  have h00 : (0, 0) ∈ ν.1 := mem_zero_zero_of_isOriginAnchored ha
  have hIco : projX ν.1 = Finset.Ico 0 (m + 1) := by
    ext z; rw [Finset.mem_Ico]
    refine ⟨fun hz ↦ ⟨ha.2.1 z hz, by have := Finset.le_max' _ z hz; omega⟩, fun ⟨hz0, hzm⟩ ↦ ?_⟩
    obtain ⟨w⟩ := ν.isPolyomino.connected ⟨(0, 0), h00⟩ ⟨(m, ym), hym⟩
    exact walk_projX_ivt w hz0 (by dsimp only; omega)
  have hcard : colCount ν.1 = (m + 1).toNat := by rw [colCount_def, hIco, Int.card_Ico, sub_zero]
  rw [hIco, hcard, Int.toNat_of_nonneg (by omega)]

/-- Bijection between origin-anchored column-convex polyominoes `CCP` and `ColChain`. -/
def ccpEquivColChain : CCP ≃ ColChain where
  toFun ν :=
    ⟨List.ofFn fun i : Fin (colCount ν.1) ↦ (colMin ν.1 (i.1 : ℤ), colMax ν.1 (i.1 : ℤ)),
      by
        simp only [ne_eq, List.ofFn_eq_nil_iff]
        exact Finset.card_ne_zero.mpr ⟨0, ν.isOriginAnchored.1⟩,
      by simp only [List.head_ofFn]; exact colMin_zero_of_anchored ν.isOriginAnchored,
      by
        intro c hc; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        refine colMin_lt_colMax ν.isColumnConvex ?_; rw [projX_eq_Ico_colCount]
        exact Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast i.2⟩,
      by
        rw [List.isChain_iff_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]; intro i hi1
        have hi_mem : (i : ℤ) ∈ projX ν.1 := by
          rw [projX_eq_Ico_colCount]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hi1_mem : ((i + 1 : ℕ) : ℤ) ∈ projX ν.1 := by
          rw [projX_eq_Ico_colCount]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        obtain ⟨y₁, hy₁⟩ := mem_projX.mp hi_mem; obtain ⟨y₂, hy₂⟩ := mem_projX.mp hi1_mem
        obtain ⟨w⟩ := ν.isPolyomino.connected ⟨(i, y₁), hy₁⟩ ⟨((i + 1 : ℕ), y₂), hy₂⟩
        obtain ⟨y, hyA, hyB⟩ := walk_cross_col w (i := (i : ℤ)) le_rfl (by dsimp only; omega)
        have mA : y ∈ colCells ν.1 (i : ℤ) := mem_colCells.mpr hyA
        have mB : y ∈ colCells ν.1 ((i + 1 : ℕ) : ℤ) := by push_cast; exact mem_colCells.mpr hyB
        rw [colCells_eq_Ico ν.isColumnConvex] at mA mB; rw [Finset.mem_Ico] at mA mB; omega⟩
  invFun C :=
    ⟨chainCells C.cols, by exact isPolyomino_chainCells C,
      by
        intro x hx; rw [projX_chainCells C.valid_intervals, Finset.mem_Ico] at hx
        let i : Fin C.cols.length := ⟨x.toNat, by omega⟩
        refine ⟨(C.cols[i.1]).1, (C.cols[i.1]).2, C.valid_intervals _ (List.getElem_mem i.2), ?_⟩
        convert colCells_chainCells C.cols i using 2; exact (Int.toNat_of_nonneg hx.1).symm,
      by
        have hpos : 0 < C.cols.length := List.length_pos_iff.mpr C.ne_nil
        have hhead : C.cols[0] = C.cols.head C.ne_nil := List.getElem_zero hpos
        have hcol0 : colCells (chainCells C.cols) 0 = Finset.Ico (0 : ℤ) (C.cols[0]).2 := by
          simpa [hhead, C.head_fst] using colCells_chainCells C.cols ⟨0, hpos⟩
        rw [isOriginAnchored_iff, projX_chainCells C.valid_intervals, hcol0]
        have hlt := C.valid_intervals _ (List.getElem_mem hpos)
        have hb0 : (C.cols[0]).1 = 0 := by rw [hhead, C.head_fst]
        exact ⟨Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hpos⟩,
          fun _ hx ↦ (Finset.mem_Ico.mp hx).1, Finset.mem_Ico.mpr ⟨le_rfl, hb0 ▸ hlt⟩,
          fun _ hy ↦ (Finset.mem_Ico.mp hy).1⟩⟩
  left_inv ν := by
    ext ⟨x, y⟩; rw [← mem_colCells, ← mem_colCells]; dsimp only
    let l := List.ofFn fun i : Fin (colCount ν.1) ↦ (colMin ν.1 (i.1 : ℤ), colMax ν.1 (i.1 : ℤ))
    change y ∈ colCells (chainCells l) x ↔ y ∈ colCells ν.1 x
    by_cases hx : 0 ≤ x ∧ x < (colCount ν.1 : ℤ)
    · let i : Fin l.length := ⟨x.toNat, by simp [l]; omega⟩
      have hix : (i.1 : ℤ) = x := Int.toNat_of_nonneg hx.1
      have hcol : colCells (chainCells l) x = Finset.Ico (l[i.1]).1 (l[i.1]).2 := by
        convert colCells_chainCells l i using 2; exact hix.symm
      rw [hcol, colCells_eq_Ico ν.isColumnConvex]; simp [l, i, hix]
    · have hout2 : x ∉ projX ν.1 := by rw [projX_eq_Ico_colCount, Finset.mem_Ico]; exact hx
      rw [colCells_chainCells_of_out (by simp [l]; omega),
        Finset.not_nonempty_iff_eq_empty.mp (mt colCells_nonempty_iff.mp hout2)]
  right_inv C := by
    ext1; apply List.ext_getElem
    · simp [colCount_def, projX_chainCells C.valid_intervals]
    · intro i _ h2; simp only [List.getElem_ofFn]
      have hcol := colCells_chainCells C.cols ⟨i, h2⟩
      have hlt := C.valid_intervals _ (List.getElem_mem h2)
      exact Prod.ext (colMin_eq_of_eq_Ico _ _ hlt hcol) (colMax_eq_of_eq_Ico _ _ hlt hcol)

@[simp] lemma ccpEquivColChain_symm_val (C : ColChain) :
    (ccpEquivColChain.symm C).1 = chainCells C.cols := rfl

lemma colMin_chainCells (C : ColChain) (i : Fin C.cols.length) :
    colMin (chainCells C.cols) (i.1 : ℤ) = (C.cols[i.1]).1 :=
  colMin_eq_of_eq_Ico _ _ (C.valid_intervals _ (List.getElem_mem i.2))
    (colCells_chainCells C.cols i)

lemma colMax_chainCells (C : ColChain) (i : Fin C.cols.length) :
    colMax (chainCells C.cols) (i.1 : ℤ) = (C.cols[i.1]).2 :=
  colMax_eq_of_eq_Ico _ _ (C.valid_intervals _ (List.getElem_mem i.2))
    (colCells_chainCells C.cols i)

@[simp] lemma colCount_chainCells (C : ColChain) :
    colCount (chainCells C.cols) = C.cols.length := by
  simp [colCount_def, projX_chainCells C.valid_intervals]

@[simp] lemma firstColHeight_chainCells (C : ColChain) :
    firstColHeight (chainCells C.cols) = (C.cols.head C.ne_nil).2.toNat := by
  have hpos : 0 < C.cols.length := List.length_pos_iff.mpr C.ne_nil
  have hhead : C.cols[0] = C.cols.head C.ne_nil := List.getElem_zero hpos
  rw [firstColHeight_def]
  simpa [hhead, C.head_fst] using congrArg Finset.card (colCells_chainCells C.cols ⟨0, hpos⟩)

private lemma card_adj_filter_Ico (m : ℕ) (f : ℤ → ℤ) (g : Fin m → ℤ)
    (hfg : ∀ i : Fin m, f (i.1 : ℤ) = g i) :
    ((Finset.Ico (0 : ℤ) m).filter fun x ↦ x + 1 ∈ Finset.Ico (0 : ℤ) m ∧ f x = f (x + 1)).card =
      ((Finset.range (m - 1)).filter fun i ↦
        ∃ hi : i + 1 < m, g ⟨i, by omega⟩ = g ⟨i + 1, hi⟩).card := by
  refine Finset.card_bij (fun x _ ↦ x.toNat) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    have hi1 : x.toNat + 1 < m := by omega
    have c0 := hfg ⟨x.toNat, by omega⟩; have c1 := hfg ⟨x.toNat + 1, hi1⟩; dsimp only at c0 c1
    rw [Int.toNat_of_nonneg hx.1.1] at c0; rw [show ((x.toNat + 1 : ℕ) : ℤ) = x + 1 by omega] at c1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi1,
      c0.symm.trans (hx.2.2.trans c1)⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1).1
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1).1; omega
  · intro i hi; obtain ⟨_, hi1, heq⟩ := Finset.mem_filter.mp hi
    have c0 := hfg ⟨i, by omega⟩; have c1 := hfg ⟨i + 1, hi1⟩; dsimp only at c0 c1; push_cast at c1
    exact ⟨(i : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩, c0.trans (heq.trans c1.symm)⟩, Int.toNat_natCast i⟩

lemma botLevels_chainCells (C : ColChain) :
    botLevels (chainCells C.cols) =
      ((Finset.range (C.cols.length - 1)).filter fun i ↦
        ∃ hi : i + 1 < C.cols.length, (C.cols[i]).1 = (C.cols[i + 1]).1).card := by
  rw [botLevels_def, projX_chainCells C.valid_intervals]
  exact card_adj_filter_Ico C.cols.length (colMin (chainCells C.cols))
    (fun i ↦ (C.cols[i.1]).1) (colMin_chainCells C)

lemma topLevels_chainCells (C : ColChain) :
    topLevels (chainCells C.cols) =
      ((Finset.range (C.cols.length - 1)).filter fun i ↦
        ∃ hi : i + 1 < C.cols.length, (C.cols[i]).2 = (C.cols[i + 1]).2).card := by
  rw [topLevels_def, projX_chainCells C.valid_intervals]
  exact card_adj_filter_Ico C.cols.length (colMax (chainCells C.cols))
    (fun i ↦ (C.cols[i.1]).2) (colMax_chainCells C)

/-- Recursive horizontal half-perimeter on a column-interval list. -/
def chainHorizHalfPerim : List (ℤ × ℤ) → ℕ
  | [] => 0
  | [c] => (c.2 - c.1).toNat
  | c₁ :: c₂ :: cs =>
    (c₁.2 - c₁.1 - (min c₁.2 c₂.2 - max c₁.1 c₂.1)).toNat + chainHorizHalfPerim (c₂ :: cs)

@[simp] lemma chainHorizHalfPerim_nil : chainHorizHalfPerim [] = 0 := rfl

@[simp] lemma chainHorizHalfPerim_singleton (c : ℤ × ℤ) :
    chainHorizHalfPerim [c] = (c.2 - c.1).toNat := rfl

@[simp] lemma chainHorizHalfPerim_cons_cons (c₁ c₂ : ℤ × ℤ) (cs : List (ℤ × ℤ)) :
    chainHorizHalfPerim (c₁ :: c₂ :: cs) =
      (c₁.2 - c₁.1 - (min c₁.2 c₂.2 - max c₁.1 c₂.1)).toNat +
        chainHorizHalfPerim (c₂ :: cs) := rfl

private def colStep (l : List (ℤ × ℤ)) (i : ℕ) : ℕ :=
  ((l.getD (i + 1) (0, 0)).2 - (l.getD (i + 1) (0, 0)).1 -
    (min (l.getD i (0, 0)).2 (l.getD (i + 1) (0, 0)).2 -
      max (l.getD i (0, 0)).1 (l.getD (i + 1) (0, 0)).1)).toNat

private lemma chainHorizHalfPerim_eq_range_sum :
    ∀ (l : List (ℤ × ℤ)) (hne : l ≠ []) (_ : ∀ c ∈ l, c.1 < c.2)
      (_ : l.IsChain fun c₁ c₂ ↦ max c₁.1 c₂.1 < min c₁.2 c₂.2),
      chainHorizHalfPerim l =
        ((l.head hne).2 - (l.head hne).1).toNat + ∑ i ∈ Finset.range (l.length - 1), colStep l i
  | [], hne, _, _ => absurd rfl hne
  | [c], _, _, _ => by simp [chainHorizHalfPerim]
  | c₁ :: c₂ :: cs, _, hv, hch => by
    rw [List.isChain_cons_cons] at hch
    have ih := chainHorizHalfPerim_eq_range_sum (c₂ :: cs) (List.cons_ne_nil _ _)
      (fun c hc ↦ hv c (List.mem_cons_of_mem _ hc)) hch.2
    simp only [chainHorizHalfPerim, List.head_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [ih, Finset.sum_range_succ']
    have hstep : ∀ k, colStep (c₁ :: c₂ :: cs) (k + 1) = colStep (c₂ :: cs) k := fun _ ↦ rfl
    simp only [hstep]
    change _ = _ + (_ + (c₂.2 - c₂.1 - (min c₁.2 c₂.2 - max c₁.1 c₂.1)).toNat)
    have h1 := hv c₁ List.mem_cons_self
    have h2 := hv c₂ (List.mem_cons_of_mem _ List.mem_cons_self); have hov := hch.1
    have hto1 : (c₁.2 - c₁.1).toNat = c₁.2 - c₁.1 := Int.toNat_of_nonneg (by omega)
    have hto2 : (c₂.2 - c₂.1).toNat = c₂.2 - c₂.1 := Int.toNat_of_nonneg (by omega)
    have hto3 : (c₁.2 - c₁.1 - (min c₁.2 c₂.2 - max c₁.1 c₂.1)).toNat =
        c₁.2 - c₁.1 - (min c₁.2 c₂.2 - max c₁.1 c₂.1) := Int.toNat_of_nonneg (by omega)
    have hto4 : (c₂.2 - c₂.1 - (min c₁.2 c₂.2 - max c₁.1 c₂.1)).toNat =
        c₂.2 - c₂.1 - (min c₁.2 c₂.2 - max c₁.1 c₂.1) := Int.toNat_of_nonneg (by omega)
    omega

/-- Formula for `horizHalfPerim` on a `ColChain`. -/
lemma horizHalfPerim_chainCells (C : ColChain) :
    horizHalfPerim (chainCells C.cols) = chainHorizHalfPerim C.cols := by
  let P := chainCells C.cols
  rw [horizHalfPerim_eq_card_sdiff,
    chainHorizHalfPerim_eq_range_sum C.cols C.ne_nil C.valid_intervals C.adj_overlap, C.head_fst,
    sub_zero]
  have hpos : 0 < C.cols.length := List.length_pos_iff.mpr C.ne_nil
  have hpart : (P.filter fun u ↦ (u.1 - 1, u.2) ∉ P) =
      (Finset.range C.cols.length).biUnion fun i ↦
        (P.filter fun u ↦ (u.1 - 1, u.2) ∉ P).filter fun u ↦ u.1 = (i : ℤ) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hu ↦ let ⟨i, hx, _⟩ := mem_chainCells.mp hu.1; ⟨i.1, i.2, hu, hx.symm⟩,
      fun ⟨_, _, hu, _⟩ ↦ hu⟩
  rw [hpart, Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
    hij (Int.ofNat.inj ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2))]
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos) with ⟨n, hn⟩
  rw [hn, Finset.sum_range_succ', Nat.succ_sub_one, add_comm]; congr 1
  · have h0eq : (P.filter fun u ↦ (u.1 - 1, u.2) ∉ P).filter (fun u ↦ u.1 = ((0 : ℕ) : ℤ)) =
        (colCells P 0).image fun y ↦ ((0 : ℤ), y) := by
      ext ⟨x, y⟩; simp only [Nat.cast_zero, Finset.mem_filter, Finset.mem_image, mem_colCells,
        Prod.mk.injEq]
      refine ⟨fun ⟨⟨hP, _⟩, hx⟩ ↦ ⟨y, hx ▸ hP, hx.symm, rfl⟩, ?_⟩
      rintro ⟨_, h0y, rfl, rfl⟩; refine ⟨⟨h0y, ?_⟩, rfl⟩
      rw [← mem_colCells, colCells_chainCells_of_out (Or.inl (by omega))]
      exact Finset.notMem_empty _
    rw [h0eq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
      ← firstColHeight_def, firstColHeight_chainCells]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i + 1 < C.cols.length := by rw [hn]; exact Nat.succ_lt_succ (Finset.mem_range.mp hi)
    have hi0 : i < C.cols.length := Nat.lt_of_succ_lt hi1
    let S := Finset.Ico (C.cols[i + 1]).1 (C.cols[i + 1]).2 \ Finset.Ico (C.cols[i]).1 (C.cols[i]).2
    have hfeq : ((P.filter fun u ↦ (u.1 - 1, u.2) ∉ P).filter
        fun u ↦ u.1 = ((i + 1 : ℕ) : ℤ)) = S.image fun y ↦ (((i + 1 : ℕ) : ℤ), y) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq, S, Finset.mem_sdiff]
      rw [← colCells_chainCells C.cols ⟨i + 1, hi1⟩, ← colCells_chainCells C.cols ⟨i, hi0⟩]
      dsimp only; have hsub1 : (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) := by omega
      exact ⟨fun ⟨⟨hP, hout⟩, hx⟩ ↦ ⟨y, ⟨mem_colCells.mpr (hx ▸ hP),
          mt mem_colCells.mp (hsub1 ▸ hx ▸ hout)⟩, hx.symm, rfl⟩,
        fun ⟨_, ⟨h1, h2⟩, hx, hy⟩ ↦ ⟨⟨hx ▸ hy ▸ mem_colCells.mp h1,
          hx ▸ hy ▸ hsub1.symm ▸ mt mem_colCells.mpr h2⟩, hx.symm⟩⟩
    rw [hfeq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
    have hinter : Finset.Ico (C.cols[i + 1]).1 (C.cols[i + 1]).2 ∩
        Finset.Ico (C.cols[i]).1 (C.cols[i]).2 =
        Finset.Ico (max (C.cols[i]).1 (C.cols[i + 1]).1)
          (min (C.cols[i]).2 (C.cols[i + 1]).2) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_Ico]; omega
    have hcard_sd := Finset.card_sdiff_add_card_inter
      (Finset.Ico (C.cols[i + 1]).1 (C.cols[i + 1]).2) (Finset.Ico (C.cols[i]).1 (C.cols[i]).2)
    change S.card + _ = _ at hcard_sd; rw [hinter, Int.card_Ico, Int.card_Ico] at hcard_sd
    simp only [colStep, List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hi1]
    have hlt0 := C.valid_intervals _ (List.getElem_mem hi0)
    have hlt1 := C.valid_intervals _ (List.getElem_mem hi1)
    have hov := List.isChain_iff_getElem.mp C.adj_overlap i hi1
    have hto1 : ((C.cols[i + 1]).2 - (C.cols[i + 1]).1).toNat =
        (C.cols[i + 1]).2 - (C.cols[i + 1]).1 := Int.toNat_of_nonneg (by omega)
    have hto2 : (min (C.cols[i]).2 (C.cols[i + 1]).2 - max (C.cols[i]).1 (C.cols[i + 1]).1).toNat =
        min (C.cols[i]).2 (C.cols[i + 1]).2 - max (C.cols[i]).1 (C.cols[i + 1]).1 :=
      Int.toNat_of_nonneg (by omega)
    omega

/-- Unimodality of a column chain: valley-unimodal bottoms and peak-unimodal tops. -/
abbrev ColChain.IsUnimodal (C : ColChain) : Prop :=
  (∀ i j k : Fin C.cols.length, i ≤ j → j ≤ k →
    (C.cols[j.1]).1 ≤ max (C.cols[i.1]).1 (C.cols[k.1]).1) ∧
  (∀ i j k : Fin C.cols.length, i ≤ j → j ≤ k →
    min (C.cols[i.1]).2 (C.cols[k.1]).2 ≤ (C.cols[j.1]).2)

private lemma nat_last_true {P : ℕ → Prop} {i : ℕ} :
    ∀ {j : ℕ}, i ≤ j → P i → ¬ P j → ∃ r, i ≤ r ∧ r < j ∧ P r ∧ ¬ P (r + 1)
  | 0, hij, hi, hj => absurd ((Nat.le_zero.mp hij) ▸ hi) hj
  | m + 1, hij, hi, hj => by
    have : i ≠ m + 1 := fun h ↦ hj (h ▸ hi)
    by_cases hm : P m
    · exact ⟨m, by omega, Nat.lt_succ_self m, hm, hj⟩
    · obtain ⟨r, hir, hrm, hPr, hnPr⟩ := nat_last_true (by omega) hi hm
      exact ⟨r, hir, by omega, hPr, hnPr⟩

private lemma nat_first_true {P : ℕ → Prop} {j : ℕ} :
    ∀ {k : ℕ}, j ≤ k → ¬ P j → P k → ∃ r, j ≤ r ∧ r < k ∧ ¬ P r ∧ P (r + 1)
  | 0, hjk, hj, hk => absurd hk ((Nat.le_zero.mp hjk) ▸ hj)
  | m + 1, hjk, hj, hk => by
    have : j ≠ m + 1 := fun h ↦ (h ▸ hj) hk
    by_cases hm : P m
    · obtain ⟨r, hjr, hrm, hnPr, hPr⟩ := nat_first_true (by omega) hj hm
      exact ⟨r, hjr, by omega, hnPr, hPr⟩
    · exact ⟨m, by omega, Nat.lt_succ_self m, hm, hk⟩

/-- Row-convexity of `ccpEquivColChain.symm C` is equivalent to `C.IsUnimodal`. -/
theorem isRowConvex_ccpEquivColChain_iff (C : ColChain) :
    IsRowConvex (ccpEquivColChain.symm C).1 ↔ C.IsUnimodal := by
  let P := chainCells C.cols
  change IsRowConvex P ↔ C.IsUnimodal; constructor
  · intro hrc
    have hconv : ∀ (y : ℤ) (i j k : Fin C.cols.length), i ≤ j → j ≤ k →
        y ∈ Finset.Ico (C.cols[i.1]).1 (C.cols[i.1]).2 →
        y ∈ Finset.Ico (C.cols[k.1]).1 (C.cols[k.1]).2 →
        y ∈ Finset.Ico (C.cols[j.1]).1 (C.cols[j.1]).2 := by
      intro y i j k hij hjk hyi hyk
      obtain ⟨l, r, _, hrow⟩ := hrc y (mem_projY.mpr ⟨(i.1 : ℤ), mem_chainCells.mpr ⟨i, rfl, hyi⟩⟩)
      have hi_row := mem_rowCells.mpr (mem_chainCells.mpr ⟨i, rfl, hyi⟩)
      have hk_row := mem_rowCells.mpr (mem_chainCells.mpr ⟨k, rfl, hyk⟩)
      rw [hrow, Finset.mem_Ico] at hi_row hk_row
      have hj_row : (j.1 : ℤ) ∈ rowCells P y := by
        rw [hrow, Finset.mem_Ico]; have : i.1 ≤ j.1 := hij; have : j.1 ≤ k.1 := hjk; omega
      rw [← colCells_chainCells C.cols j, mem_colCells]; exact mem_rowCells.mp hj_row
    refine ⟨fun i j k hij hjk ↦ ?_, fun i j k hij hjk ↦ ?_⟩
    · by_contra hlt; push Not at hlt; let y := (C.cols[j.1]).1 - 1
      obtain ⟨r₁, _, hr₁j, ⟨hr₁_lt, hb₁'⟩, hnb₁⟩ := nat_last_true
        (P := fun r ↦ ∃ hr : r < C.cols.length, (C.cols[r]).1 ≤ y) hij
        ⟨i.2, by omega⟩ (fun ⟨_, h⟩ ↦ by omega)
      have hnb₁' : ¬ (C.cols[r₁ + 1]'(by omega)).1 ≤ y := fun h ↦ hnb₁ ⟨by omega, h⟩
      obtain ⟨r₂, hjr₂, _, hnb₂, ⟨hr₂1_lt, hb₂'⟩⟩ := nat_first_true
        (P := fun r ↦ ∃ hr : r < C.cols.length, (C.cols[r]).1 ≤ y) hjk
        (fun ⟨_, h⟩ ↦ by omega) ⟨k.2, by omega⟩
      have hnb₂' : ¬ (C.cols[r₂]'(by omega)).1 ≤ y := fun h ↦ hnb₂ ⟨by omega, h⟩
      have hov₁ := List.isChain_iff_getElem.mp C.adj_overlap r₁ (by omega)
      have hov₂ := List.isChain_iff_getElem.mp C.adj_overlap r₂ hr₂1_lt
      have hyj := Finset.mem_Ico.mp (hconv y ⟨r₁, hr₁_lt⟩ j ⟨r₂ + 1, hr₂1_lt⟩
        (Fin.le_def.mpr (by dsimp only; omega)) (Fin.le_def.mpr (by dsimp only; omega))
        (Finset.mem_Ico.mpr ⟨hb₁', by dsimp only; omega⟩)
        (Finset.mem_Ico.mpr ⟨hb₂', by dsimp only; omega⟩))
      omega
    · by_contra hlt; push Not at hlt; let y := (C.cols[j.1]).2
      obtain ⟨r₁, _, hr₁j, ⟨hr₁_lt, hu₁'⟩, hnu₁⟩ := nat_last_true
        (P := fun r ↦ ∃ hr : r < C.cols.length, y < (C.cols[r]).2) hij
        ⟨i.2, by omega⟩ (fun ⟨_, h⟩ ↦ by omega)
      have hnu₁' : ¬ y < (C.cols[r₁ + 1]'(by omega)).2 := fun h ↦ hnu₁ ⟨by omega, h⟩
      obtain ⟨r₂, hjr₂, _, hnu₂, ⟨hr₂1_lt, hu₂'⟩⟩ := nat_first_true
        (P := fun r ↦ ∃ hr : r < C.cols.length, y < (C.cols[r]).2) hjk
        (fun ⟨_, h⟩ ↦ by omega) ⟨k.2, by omega⟩
      have hnu₂' : ¬ y < (C.cols[r₂]'(by omega)).2 := fun h ↦ hnu₂ ⟨by omega, h⟩
      have hov₁ := List.isChain_iff_getElem.mp C.adj_overlap r₁ (by omega)
      have hov₂ := List.isChain_iff_getElem.mp C.adj_overlap r₂ hr₂1_lt
      have hyj := Finset.mem_Ico.mp (hconv y ⟨r₁, hr₁_lt⟩ j ⟨r₂ + 1, hr₂1_lt⟩
        (Fin.le_def.mpr (by dsimp only; omega)) (Fin.le_def.mpr (by dsimp only; omega))
        (Finset.mem_Ico.mpr ⟨by dsimp only; omega, hu₁'⟩)
        (Finset.mem_Ico.mpr ⟨by dsimp only; omega, hu₂'⟩))
      omega
  · rintro ⟨hbot, htop⟩ y hy
    have hne : (rowCells P y).Nonempty := rowCells_nonempty_iff.mpr hy
    let l := (rowCells P y).min' hne; let r := (rowCells P y).max' hne
    have hl_mem := Finset.min'_mem _ hne; have hr_mem := Finset.max'_mem _ hne
    have hlr : l ≤ r := Finset.min'_le _ _ hr_mem
    refine ⟨l, r + 1, by omega, ?_⟩; ext x; rw [Finset.mem_Ico]
    refine ⟨fun hx ↦ ⟨Finset.min'_le _ _ hx, by have := Finset.le_max' _ _ hx; omega⟩, ?_⟩
    rintro ⟨hlx, hxr⟩
    obtain ⟨il, hil, hyl⟩ := mem_chainCells.mp (mem_rowCells.mp hl_mem)
    obtain ⟨ir, hir, hyr⟩ := mem_chainCells.mp (mem_rowCells.mp hr_mem)
    let j : Fin C.cols.length := ⟨x.toNat, by omega⟩
    have hjx : (j.1 : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have hb := hbot il j ir (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega))
    have hu := htop il j ir (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega))
    rw [Finset.mem_Ico] at hyl hyr
    exact mem_rowCells.mpr (mem_chainCells.mpr ⟨j, hjx, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩)

/-- Origin-preserving vertical reflection via `Combinatorics.Grid.gridReflectYIso` followed by
translation by `(0, firstColHeight P - 1)`. -/
def reflectAnchored (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.map (gridReflectYIso.trans
    (gridTranslateIso (0, (firstColHeight P : ℤ) - 1))).toEquiv.toEmbedding

lemma mem_reflectAnchored {P : Finset (ℤ × ℤ)} {x y : ℤ} :
    (x, y) ∈ reflectAnchored P ↔ (x, (firstColHeight P : ℤ) - 1 - y) ∈ P := by
  simp only [reflectAnchored, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
    RelIso.trans_apply, gridReflectYIso_apply, gridTranslateIso_apply]
  refine ⟨?_, fun hP ↦ ⟨(x, (firstColHeight P : ℤ) - 1 - y), hP,
    Prod.ext (add_zero x) (by simp only [Prod.snd_add]; ring)⟩⟩
  rintro ⟨⟨a, b⟩, hab, h⟩
  have h1 : a + 0 = x := congrArg Prod.fst h
  have h2 : -b + ((firstColHeight P : ℤ) - 1) = y := congrArg Prod.snd h
  exact (show (a, b) = (x, (firstColHeight P : ℤ) - 1 - y) by ext <;> omega) ▸ hab

lemma colCells_reflectAnchored {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P) (i : ℤ) :
    colCells (reflectAnchored P) i =
      if i ∈ projX P then
        Finset.Ico ((firstColHeight P : ℤ) - colMax P i) ((firstColHeight P : ℤ) - colMin P i)
      else ∅ := by
  split_ifs with hi
  · ext y; rw [mem_colCells, mem_reflectAnchored, ← mem_colCells, colCells_eq_Ico hcc i,
      Finset.mem_Ico, Finset.mem_Ico]; omega
  · ext y; rw [mem_colCells, mem_reflectAnchored, ← mem_colCells,
      Finset.not_nonempty_iff_eq_empty.mp (mt colCells_nonempty_iff.mp hi)]; simp

lemma projX_reflectAnchored (P : Finset (ℤ × ℤ)) : projX (reflectAnchored P) = projX P := by
  ext x; simp only [mem_projX, mem_reflectAnchored]
  exact ⟨fun ⟨_, hy⟩ ↦ ⟨_, hy⟩, fun ⟨y, hy⟩ ↦ ⟨(firstColHeight P : ℤ) - 1 - y, by simpa using hy⟩⟩

lemma firstColHeight_reflectAnchored {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P)
    (ha : IsOriginAnchored P) : firstColHeight (reflectAnchored P) = firstColHeight P := by
  rw [firstColHeight_def, colCells_reflectAnchored hcc 0]; split_ifs with h0
  · rw [colMin_zero_of_anchored ha, colMax_zero_of_anchored hcc ha, sub_self, sub_zero,
      Int.card_Ico, sub_zero, Int.toNat_natCast]
  · exact absurd ha.1 h0

lemma reflectAnchored_involutive {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P)
    (ha : IsOriginAnchored P) : reflectAnchored (reflectAnchored P) = P := by
  ext ⟨x, y⟩; rw [mem_reflectAnchored, firstColHeight_reflectAnchored hcc ha, mem_reflectAnchored]
  rw [show (firstColHeight P : ℤ) - 1 - ((firstColHeight P : ℤ) - 1 - y) = y by ring]

lemma colMin_reflectAnchored {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P) {i : ℤ}
    (hi : i ∈ projX P) : colMin (reflectAnchored P) i = (firstColHeight P : ℤ) - colMax P i := by
  have hlt := colMin_lt_colMax hcc hi
  refine colMin_eq_of_eq_Ico _ ((firstColHeight P : ℤ) - colMin P i) (by omega) ?_
  rw [colCells_reflectAnchored hcc i]; split_ifs; rfl

lemma colMax_reflectAnchored {P : Finset (ℤ × ℤ)} (hcc : IsColumnConvex P) {i : ℤ}
    (hi : i ∈ projX P) : colMax (reflectAnchored P) i = (firstColHeight P : ℤ) - colMin P i := by
  have hlt := colMin_lt_colMax hcc hi
  refine colMax_eq_of_eq_Ico ((firstColHeight P : ℤ) - colMax P i) _ (by omega) ?_
  rw [colCells_reflectAnchored hcc i]; split_ifs; rfl

private lemma isConvex_and_anchored_reflect {P : Finset (ℤ × ℤ)} (hcp : IsConvexPolyomino P)
    (ha : IsOriginAnchored P) :
    IsConvexPolyomino (reflectAnchored P) ∧ IsOriginAnchored (reflectAnchored P) := by
  refine ⟨⟨(isPolyomino_map_iff _ P).mpr hcp.1, ?_, ?_⟩, ?_⟩
  · intro i hi; rw [projX_reflectAnchored] at hi; have hlt := colMin_lt_colMax hcp.2.1 hi
    refine ⟨(firstColHeight P : ℤ) - colMax P i, (firstColHeight P : ℤ) - colMin P i, by omega, ?_⟩
    rw [colCells_reflectAnchored hcp.2.1 i]; split_ifs; rfl
  · intro j hj; rcases mem_projY.mp hj with ⟨x₀, hx₀⟩
    obtain ⟨l, r, hlr, hrow⟩ := hcp.2.2 _ (mem_projY.mpr ⟨x₀, mem_reflectAnchored.mp hx₀⟩)
    exact ⟨l, r, hlr, by ext x; rw [mem_rowCells, mem_reflectAnchored, ← mem_rowCells, hrow]⟩
  · rw [isOriginAnchored_iff, projX_reflectAnchored, colCells_reflectAnchored hcp.2.1 0]
    split_ifs with h0
    · rw [colMin_zero_of_anchored ha, colMax_zero_of_anchored hcp.2.1 ha, sub_self, sub_zero]
      have hpos := firstColHeight_pos_of_anchored ha
      exact ⟨ha.1, ha.2.1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
        fun _ hy ↦ (Finset.mem_Ico.mp hy).1⟩
    · exact absurd ha.1 h0

/-- Upside-down reflection bijection $\mathcal{CP}^t \simeq \mathcal{CP}^b$. -/
def cpTopEquivBot : CPt ≃ CPb where
  toFun ν :=
    ⟨reflectAnchored ν.1,
      by exact (isConvex_and_anchored_reflect ν.isConvexPolyomino ν.isOriginAnchored).1,
      by exact (isConvex_and_anchored_reflect ν.isConvexPolyomino ν.isOriginAnchored).2,
      by
        intro j s hj hs hjs; rw [projX_reflectAnchored] at hj hs
        rw [colMin_reflectAnchored ν.isConvexPolyomino.2.1 hj,
          colMin_reflectAnchored ν.isConvexPolyomino.2.1 hs]
        have := ν.isTopMonotone hj hs hjs; omega⟩
  invFun ν :=
    ⟨reflectAnchored ν.1,
      by exact (isConvex_and_anchored_reflect ν.isConvexPolyomino ν.isOriginAnchored).1,
      by exact (isConvex_and_anchored_reflect ν.isConvexPolyomino ν.isOriginAnchored).2,
      by
        intro j s hj hs hjs; rw [projX_reflectAnchored] at hj hs
        rw [colMax_reflectAnchored ν.isConvexPolyomino.2.1 hj,
          colMax_reflectAnchored ν.isConvexPolyomino.2.1 hs]
        have := ν.isBotMonotone hj hs hjs; omega⟩
  left_inv ν := by
    exact CPt.ext (reflectAnchored_involutive ν.isConvexPolyomino.2.1 ν.isOriginAnchored)
  right_inv ν := by
    exact CPb.ext (reflectAnchored_involutive ν.isConvexPolyomino.2.1 ν.isOriginAnchored)

lemma cpTopEquivBot_val (ν : CPt) : (cpTopEquivBot ν).1 = reflectAnchored ν.1 := rfl
lemma cpTopEquivBot_symm_val (ν : CPb) :
    (cpTopEquivBot.symm ν).1 = reflectAnchored ν.1 := rfl

@[simp] lemma colCount_cpTopEquivBot (ν : CPt) :
    colCount (cpTopEquivBot ν).1 = colCount ν.1 := by
  simp [cpTopEquivBot_val, colCount_def, projX_reflectAnchored]

@[simp] lemma firstColHeight_cpTopEquivBot (ν : CPt) :
    firstColHeight (cpTopEquivBot ν).1 = firstColHeight ν.1 :=
  firstColHeight_reflectAnchored ν.isConvexPolyomino.2.1 ν.isOriginAnchored

@[simp] lemma rowCount_cpTopEquivBot (ν : CPt) :
    rowCount (cpTopEquivBot ν).1 = rowCount ν.1 := by
  rw [cpTopEquivBot_val, rowCount_def, rowCount_def]
  refine Finset.card_bij (fun y _ ↦ (firstColHeight ν.1 : ℤ) - 1 - y) ?_ (fun _ _ _ _ h ↦ by omega)
    ?_
  · intro y hy; rcases mem_projY.mp hy with ⟨x, hx⟩
    exact mem_projY.mpr ⟨x, mem_reflectAnchored.mp hx⟩
  · intro y hy; rcases mem_projY.mp hy with ⟨x, hx⟩
    refine ⟨(firstColHeight ν.1 : ℤ) - 1 - y, mem_projY.mpr ⟨x, mem_reflectAnchored.mpr ?_⟩,
      by ring⟩
    simpa [show (firstColHeight ν.1 : ℤ) - 1 - ((firstColHeight ν.1 : ℤ) - 1 - y) = y by ring]
      using hx

@[simp] lemma horizHalfPerim_cpTopEquivBot (ν : CPt) :
    horizHalfPerim (cpTopEquivBot ν).1 = horizHalfPerim ν.1 := by
  rw [horizHalfPerim_eq_rowCount (cpTopEquivBot ν).isConvexPolyomino.2.2,
    horizHalfPerim_eq_rowCount ν.isConvexPolyomino.2.2, rowCount_cpTopEquivBot]

@[simp] lemma botLevels_cpTopEquivBot (ν : CPt) :
    botLevels (cpTopEquivBot ν).1 = topLevels ν.1 := by
  rw [cpTopEquivBot_val, botLevels_def, topLevels_def, projX_reflectAnchored]; congr 1
  refine Finset.filter_congr fun i hi ↦ and_congr_right fun hi1 ↦ ?_
  rw [colMin_reflectAnchored ν.isConvexPolyomino.2.1 hi,
    colMin_reflectAnchored ν.isConvexPolyomino.2.1 hi1]; omega

@[simp] lemma topLevels_cpTopEquivBot (ν : CPt) :
    topLevels (cpTopEquivBot ν).1 = botLevels ν.1 := by
  rw [cpTopEquivBot_val, topLevels_def, botLevels_def, projX_reflectAnchored]; congr 1
  refine Finset.filter_congr fun i hi ↦ and_congr_right fun hi1 ↦ ?_
  rw [colMax_reflectAnchored ν.isConvexPolyomino.2.1 hi,
    colMax_reflectAnchored ν.isConvexPolyomino.2.1 hi1]; omega

lemma isBotMonotone_chainCells (C : ColChain) :
    IsBotMonotone (chainCells C.cols) ↔
      ∀ i j : Fin C.cols.length, i ≤ j → (C.cols[i.1]).1 ≤ (C.cols[j.1]).1 := by
  unfold IsBotMonotone; rw [projX_chainCells C.valid_intervals]; constructor
  · intro h i j hij
    have := h (Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast i.2⟩)
      (Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast j.2⟩) (by exact_mod_cast hij)
    rwa [colMin_chainCells, colMin_chainCells] at this
  · intro h a b ha hb hab; rw [Finset.mem_Ico] at ha hb
    let ia : Fin C.cols.length := ⟨a.toNat, by omega⟩
    let ib : Fin C.cols.length := ⟨b.toNat, by omega⟩
    have ha' : (ia.1 : ℤ) = a := Int.toNat_of_nonneg ha.1
    have hb' : (ib.1 : ℤ) = b := Int.toNat_of_nonneg hb.1
    rw [← ha', ← hb', colMin_chainCells, colMin_chainCells]
    exact h ia ib (Fin.le_def.mpr (by dsimp only [ia, ib]; omega))

lemma isTopMonotone_chainCells (C : ColChain) :
    IsTopMonotone (chainCells C.cols) ↔
      ∀ i j : Fin C.cols.length, i ≤ j → (C.cols[j.1]).2 ≤ (C.cols[i.1]).2 := by
  unfold IsTopMonotone; rw [projX_chainCells C.valid_intervals]; constructor
  · intro h i j hij
    have := h (Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast i.2⟩)
      (Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast j.2⟩) (by exact_mod_cast hij)
    rwa [colMax_chainCells, colMax_chainCells] at this
  · intro h a b ha hb hab; rw [Finset.mem_Ico] at ha hb
    let ia : Fin C.cols.length := ⟨a.toNat, by omega⟩
    let ib : Fin C.cols.length := ⟨b.toNat, by omega⟩
    have ha' : (ia.1 : ℤ) = a := Int.toNat_of_nonneg ha.1
    have hb' : (ib.1 : ℤ) = b := Int.toNat_of_nonneg hb.1
    rw [← ha', ← hb', colMax_chainCells, colMax_chainCells]
    exact h ia ib (Fin.le_def.mpr (by dsimp only [ia, ib]; omega))

/-- Concrete $8$-column column-convex Carlitz polyomino from Figure 1 of the paper. -/
def fig2Witness : CCarlitz :=
  let C : ColChain :=
    ⟨[(0, 4), (-1, 3), (-2, 4), (0, 5), (1, 4), (2, 5), (1, 6), (3, 7)],
      by decide, by decide, by decide, by decide⟩
  ⟨(ccpEquivColChain.symm C).1, by exact (ccpEquivColChain.symm C).isPolyomino,
    by exact (ccpEquivColChain.symm C).isColumnConvex,
    by exact (ccpEquivColChain.symm C).isOriginAnchored,
    by exact ⟨(botLevels_chainCells C).trans (by decide),
      (topLevels_chainCells C).trans (by decide)⟩⟩

/-- Concrete $5$-column polyomino in $\mathcal{CP}^t$ from Figure 3 (left) of the paper. -/
def fig10LeftWitness : CPt :=
  let C : ColChain :=
    ⟨[(0, 9), (-2, 7), (-1, 5), (-1, 5), (1, 4)], by decide, by decide, by decide, by decide⟩
  ⟨(ccpEquivColChain.symm C).1,
    by exact ⟨(ccpEquivColChain.symm C).isPolyomino, (ccpEquivColChain.symm C).isColumnConvex,
      (isRowConvex_ccpEquivColChain_iff C).mpr (by decide)⟩,
    by exact (ccpEquivColChain.symm C).isOriginAnchored,
    by exact (isTopMonotone_chainCells C).mpr (by decide)⟩

/-- Concrete $5$-column polyomino in $\mathcal{CP}^{bt}$ from Figure 3 (right) of the paper. -/
def fig10RightWitness : CPbt :=
  let C : ColChain :=
    ⟨[(0, 9), (0, 7), (1, 7), (2, 6), (3, 5)], by decide, by decide, by decide, by decide⟩
  ⟨(ccpEquivColChain.symm C).1,
    by exact ⟨(ccpEquivColChain.symm C).isPolyomino, (ccpEquivColChain.symm C).isColumnConvex,
      (isRowConvex_ccpEquivColChain_iff C).mpr (by decide)⟩,
    by exact (ccpEquivColChain.symm C).isOriginAnchored,
    by exact (isBotMonotone_chainCells C).mpr (by decide),
    by exact (isTopMonotone_chainCells C).mpr (by decide)⟩

/-- Non-row-convex column-convex Carlitz polyomino `[(0, 2), (-1, 1), (0, 2)]`. -/
def nonRowConvexCarlitzWitness : CCarlitz :=
  let C : ColChain := ⟨[(0, 2), (-1, 1), (0, 2)], by decide, by decide, by decide, by decide⟩
  ⟨(ccpEquivColChain.symm C).1, by exact (ccpEquivColChain.symm C).isPolyomino,
    by exact (ccpEquivColChain.symm C).isColumnConvex,
    by exact (ccpEquivColChain.symm C).isOriginAnchored,
    by exact ⟨(botLevels_chainCells C).trans (by decide),
      (topLevels_chainCells C).trans (by decide)⟩⟩

theorem nonRowConvexCarlitzWitness_perimeter :
    polyominoPerimeter nonRowConvexCarlitzWitness.1 = 14 ∧
      colCount nonRowConvexCarlitzWitness.1 = 3 ∧ rowCount nonRowConvexCarlitzWitness.1 = 3 ∧
      polyominoPerimeter nonRowConvexCarlitzWitness.1 ≠
        2 * rowSemiPerim nonRowConvexCarlitzWitness.1 := by
  let C : ColChain := ⟨[(0, 2), (-1, 1), (0, 2)], by decide, by decide, by decide, by decide⟩
  have hval : nonRowConvexCarlitzWitness.1 = chainCells C.cols := rfl
  have hcc : colCount nonRowConvexCarlitzWitness.1 = 3 := by rw [hval, colCount_chainCells]; decide
  have hhh : horizHalfPerim nonRowConvexCarlitzWitness.1 = 4 := by
    rw [hval, horizHalfPerim_chainCells]; decide
  have hp : polyominoPerimeter nonRowConvexCarlitzWitness.1 = 14 := by
    rw [polyominoPerimeter_eq_two_mul_semiPerim nonRowConvexCarlitzWitness.isColumnConvex,
      semiPerim_def, hcc, hhh]
  have hrc : rowCount nonRowConvexCarlitzWitness.1 = 3 := by
    rw [hval, rowCount_def, projY_def]; decide
  refine ⟨hp, hcc, hrc, ?_⟩; rw [hp, rowSemiPerim_def, hcc, hrc]; decide

end Papers.arxiv_2102_00445
