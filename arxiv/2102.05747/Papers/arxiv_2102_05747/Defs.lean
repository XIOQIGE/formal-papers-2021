module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Matthew Maat, "A better
   lower bound for Lower-Left Anchored Rectangle Packing", arXiv:2102.05747,
   https://arxiv.org/abs/2102.05747. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Real

/-!
# Core Definitions for Lower-Left Anchored Rectangle Packing (`arXiv:2102.05747`)

This module formalizes Section 2 (Preliminaries) of Hoeksma and Maat,
*A better lower bound for Lower-Left Anchored Rectangle Packing* (`arXiv:2102.05747`):

- The unit square `U = [0, 1]^2` and finite point sets `S ⊂ U` containing the origin.
- Axis-aligned lower-left anchored rectangles in `U`, their 2D Lebesgue area, and interiors.
- Lower-left anchored rectangle packings (LLARP) and Bob's Problem (Definition, `main.tex:210-213`).
- Coordinate-orderings compatible with a scoring function `g` (in particular `x + y`) and the
  `GreedyPacking` algorithm, including unconditional existence of greedy packings.

## Main definitions

- `PointSet`: a finite subset of `[0, 1]^2` containing `(0, 0)`.
- `AnchoredRect`: an axis-aligned rectangle `[x0, x1] × [y0, y1] ⊆ [0, 1]^2`.
- `LLARP`: a lower-left anchored rectangle packing of a `PointSet`.
- `optArea` / `IsOptimalLLARP`: Bob's Problem (maximum covered area over all LLARPs).
- `IsCompatibleOrder` / `IsSumOrder`: consistent tie-breaking orders decreasing in `g` / `x + y`.
- `IsGreedyPacking`: characterization of packings produced by `GreedyPacking`.

## Main results

- `AnchoredRect.volume_toSet`: 2D Lebesgue measure of a rectangle equals `(x1 - x0) * (y1 - y0)`.
- `LLARP.volume_iUnion_eq_totalArea`: 2D Lebesgue measure of the union of an LLARP equals the
  sum of its rectangle areas.
- `exists_compatibleOrder`: every `PointSet` admits a `g`-compatible processing order.
- `exists_greedyPacking`: `GreedyPacking` always produces a valid LLARP for any processing order.
-/

namespace Papers.arxiv_2102_05747

open MeasureTheory Set

public section

/-- The planar unit square `U = [0, 1] × [0, 1] ⊂ ℝ × ℝ`. -/
@[expose] def unitSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Membership characterization for `unitSquare`. -/
theorem mem_unitSquare_iff {p : ℝ × ℝ} :
    p ∈ unitSquare ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp only [unitSquare, mem_prod, mem_Icc]

/-- The origin lies in the unit square. -/
theorem origin_mem_unitSquare : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by
  simp [mem_unitSquare_iff]

/-- A finite set of points `S ⊂ [0, 1]^2` containing the origin `(0, 0)`. -/
@[ext] structure PointSet where
  /-- The finite set of points in `ℝ × ℝ`. -/
  points : Finset (ℝ × ℝ)
  /-- Every point lies in the unit square `[0, 1]^2`. -/
  subset_unitSquare : ∀ p ∈ points, p ∈ unitSquare
  /-- The origin `(0, 0)` belongs to the point set. -/
  origin_mem : ((0 : ℝ), (0 : ℝ)) ∈ points

/-- The trivial singleton point set `{(0, 0)}`. -/
def PointSet.originOnly : PointSet where
  points := {(0, 0)}
  subset_unitSquare p hp := by
    simp only [Finset.mem_singleton] at hp
    simpa [hp] using origin_mem_unitSquare
  origin_mem := Finset.mem_singleton_self _

instance : Inhabited PointSet := ⟨PointSet.originOnly⟩

/-- Every point set is nonempty since it contains `(0, 0)`. -/
theorem PointSet.nonempty (S : PointSet) : S.points.Nonempty :=
  ⟨(0, 0), S.origin_mem⟩

/-- An axis-aligned rectangle `[x0, x1] × [y0, y1]` contained in the unit square `[0, 1]^2`,
lower-left anchored at `(x0, y0)`. Degenerate zero-area rectangles (`x0 = x1` or `y0 = y1`) are
permitted, matching the footnote in Section 2 (`main.tex:203-204`). -/
@[ext] structure AnchoredRect where
  /-- Left x-coordinate (lower-left corner). -/
  x0 : ℝ
  /-- Bottom y-coordinate (lower-left corner). -/
  y0 : ℝ
  /-- Right x-coordinate (upper-right corner). -/
  x1 : ℝ
  /-- Top y-coordinate (upper-right corner). -/
  y1 : ℝ
  /-- Nonnegativity of `x0`. -/
  hx0 : 0 ≤ x0
  /-- Nonnegativity of `y0`. -/
  hy0 : 0 ≤ y0
  /-- Left edge is at most right edge. -/
  hx : x0 ≤ x1
  /-- Bottom edge is at most top edge. -/
  hy : y0 ≤ y1
  /-- Right edge stays inside `[0, 1]`. -/
  hx1 : x1 ≤ 1
  /-- Top edge stays inside `[0, 1]`. -/
  hy1 : y1 ≤ 1

/-- The closed rectangle `[x0, x1] × [y0, y1]` as a subset of `ℝ × ℝ`. -/
@[expose] def AnchoredRect.toSet (r : AnchoredRect) : Set (ℝ × ℝ) :=
  Icc r.x0 r.x1 ×ˢ Icc r.y0 r.y1

/-- The open rectangle `(x0, x1) × (y0, y1)` as a subset of `ℝ × ℝ`. -/
@[expose] def AnchoredRect.openInterior (r : AnchoredRect) : Set (ℝ × ℝ) :=
  Ioo r.x0 r.x1 ×ˢ Ioo r.y0 r.y1

/-- Membership characterization for `r.openInterior`. -/
theorem AnchoredRect.mem_openInterior_iff (r : AnchoredRect) {q : ℝ × ℝ} :
    q ∈ r.openInterior ↔ (r.x0 < q.1 ∧ q.1 < r.x1) ∧ (r.y0 < q.2 ∧ q.2 < r.y1) :=
  Iff.rfl

/-- The area `(x1 - x0) * (y1 - y0)` of an anchored rectangle. -/
@[expose] def AnchoredRect.area (r : AnchoredRect) : ℝ :=
  (r.x1 - r.x0) * (r.y1 - r.y0)

/-- Formula expressing `r.area` as width times height. -/
theorem AnchoredRect.area_eq_mul (r : AnchoredRect) :
    r.area = (r.x1 - r.x0) * (r.y1 - r.y0) :=
  rfl

/-- Predicate stating that `r` has lower-left corner `p`. -/
def AnchoredRect.IsAnchoredAt (r : AnchoredRect) (p : ℝ × ℝ) : Prop :=
  r.x0 = p.1 ∧ r.y0 = p.2

/-- Unfolding lemma for `AnchoredRect.IsAnchoredAt`. -/
theorem AnchoredRect.isAnchoredAt_iff (r : AnchoredRect) (p : ℝ × ℝ) :
    r.IsAnchoredAt p ↔ r.x0 = p.1 ∧ r.y0 = p.2 :=
  Iff.rfl

/-- Left x-coordinate of a rectangle anchored at `p`. -/
theorem AnchoredRect.IsAnchoredAt.x0_eq {r : AnchoredRect} {p : ℝ × ℝ}
    (h : r.IsAnchoredAt p) : r.x0 = p.1 := h.1

/-- Bottom y-coordinate of a rectangle anchored at `p`. -/
theorem AnchoredRect.IsAnchoredAt.y0_eq {r : AnchoredRect} {p : ℝ × ℝ}
    (h : r.IsAnchoredAt p) : r.y0 = p.2 := h.2

/-- The degenerate zero-area rectangle consisting solely of the point `p ∈ U`. -/
def AnchoredRect.pointRect (p : ℝ × ℝ) (hp : p ∈ unitSquare) : AnchoredRect where
  x0 := p.1
  y0 := p.2
  x1 := p.1
  y1 := p.2
  hx0 := (mem_unitSquare_iff.mp hp).1.1
  hy0 := (mem_unitSquare_iff.mp hp).2.1
  hx := le_rfl
  hy := le_rfl
  hx1 := (mem_unitSquare_iff.mp hp).1.2
  hy1 := (mem_unitSquare_iff.mp hp).2.2

/-- The degenerate rectangle at `p` is anchored at `p`. -/
theorem AnchoredRect.pointRect_isAnchoredAt (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    (AnchoredRect.pointRect p hp).IsAnchoredAt p :=
  ⟨rfl, rfl⟩

/-- The degenerate rectangle at `p` has area `0`. -/
@[simp] theorem AnchoredRect.pointRect_area (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    (AnchoredRect.pointRect p hp).area = 0 := by
  simp [AnchoredRect.area, AnchoredRect.pointRect]

/-- The degenerate rectangle at `p` has empty open interior. -/
@[simp] theorem AnchoredRect.pointRect_openInterior (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    (AnchoredRect.pointRect p hp).openInterior = ∅ := by
  simp [AnchoredRect.openInterior, AnchoredRect.pointRect]

/-- Every anchored rectangle lies inside `unitSquare`. -/
theorem AnchoredRect.toSet_subset_unitSquare (r : AnchoredRect) : r.toSet ⊆ unitSquare := by
  intro q hq
  rw [mem_unitSquare_iff]
  simp only [AnchoredRect.toSet, mem_prod, mem_Icc] at hq
  exact ⟨⟨le_trans r.hx0 hq.1.1, le_trans hq.1.2 r.hx1⟩,
    ⟨le_trans r.hy0 hq.2.1, le_trans hq.2.2 r.hy1⟩⟩

/-- The topological interior of `r.toSet` is `(r.x0, r.x1) × (r.y0, r.y1)`. -/
theorem AnchoredRect.interior_toSet (r : AnchoredRect) :
    interior r.toSet = r.openInterior := by
  rw [AnchoredRect.toSet, AnchoredRect.openInterior, interior_prod_eq, interior_Icc, interior_Icc]

/-- The open interior of `r` is a subset of `r.toSet`. -/
theorem AnchoredRect.openInterior_subset_toSet (r : AnchoredRect) :
    r.openInterior ⊆ r.toSet := by
  rw [← r.interior_toSet]
  exact interior_subset

/-- The area of any anchored rectangle is nonnegative. -/
theorem AnchoredRect.area_nonneg (r : AnchoredRect) : 0 ≤ r.area :=
  mul_nonneg (sub_nonneg.mpr r.hx) (sub_nonneg.mpr r.hy)

/-- The area of any anchored rectangle is at most `1`. -/
theorem AnchoredRect.area_le_one (r : AnchoredRect) : r.area ≤ 1 := by
  unfold AnchoredRect.area
  have h1 : r.x1 - r.x0 ≤ 1 := by linarith [r.hx0, r.hx1]
  have h2 : r.y1 - r.y0 ≤ 1 := by linarith [r.hy0, r.hy1]
  nlinarith [r.hx, r.hy]

/-- Measurability of `r.toSet`. -/
@[measurability] theorem AnchoredRect.measurableSet_toSet (r : AnchoredRect) :
    MeasurableSet r.toSet :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Measurability of `r.openInterior`. -/
@[measurability] theorem AnchoredRect.measurableSet_openInterior (r : AnchoredRect) :
    MeasurableSet r.openInterior :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- The 2D Lebesgue measure of `r.toSet` equals `ENNReal.ofReal r.area`. -/
theorem AnchoredRect.volume_toSet_eq_ofReal (r : AnchoredRect) :
    volume r.toSet = ENNReal.ofReal r.area := by
  rw [AnchoredRect.toSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr r.hx)]
  rfl

/-- The 2D Lebesgue measure of `r.openInterior` equals `ENNReal.ofReal r.area`. -/
theorem AnchoredRect.volume_openInterior_eq_ofReal (r : AnchoredRect) :
    volume r.openInterior = ENNReal.ofReal r.area := by
  rw [AnchoredRect.openInterior, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_nonneg.mpr r.hx)]
  rfl

/-- The real 2D Lebesgue area of `r.toSet` equals `r.area`. -/
theorem AnchoredRect.volume_toSet (r : AnchoredRect) :
    (volume r.toSet).toReal = r.area := by
  rw [r.volume_toSet_eq_ofReal, ENNReal.toReal_ofReal r.area_nonneg]

/-- The real 2D Lebesgue area of `r.openInterior` equals `r.area`. -/
theorem AnchoredRect.volume_openInterior (r : AnchoredRect) :
    (volume r.openInterior).toReal = r.area := by
  rw [r.volume_openInterior_eq_ofReal, ENNReal.toReal_ofReal r.area_nonneg]

/-- The boundary of `r.toSet` has 2D Lebesgue measure zero. -/
theorem AnchoredRect.volume_diff_openInterior (r : AnchoredRect) :
    volume (r.toSet \ r.openInterior) = 0 := by
  rw [measure_sdiff r.openInterior_subset_toSet r.measurableSet_openInterior.nullMeasurableSet]
  · rw [r.volume_toSet_eq_ofReal, r.volume_openInterior_eq_ofReal, tsub_self]
  · rw [r.volume_openInterior_eq_ofReal]
    exact ENNReal.ofReal_ne_top

/-- A lower-left anchored rectangle packing (LLARP) of a finite point set `S ⊂ U`
(Section 2, `main.tex:195-204`). -/
@[ext] structure LLARP (S : PointSet) where
  /-- Rectangle assigned to each point `p ∈ S`. -/
  rect : S.points → AnchoredRect
  /-- Each rectangle is lower-left anchored at its point. -/
  anchored : ∀ p : S.points, (rect p).IsAnchoredAt p.1
  /-- Distinct rectangles are pairwise interior-disjoint. -/
  pairwise_interior_disjoint :
    ∀ p q : S.points, p ≠ q → Disjoint (interior (rect p).toSet) (interior (rect q).toSet)
  /-- No rectangle contains any point of `S` in its interior. -/
  point_not_mem_interior : ∀ p q : S.points, q.1 ∉ interior (rect p).toSet

/-- The total area covered by an LLARP `R`, defined as the sum of the areas of its rectangles. -/
def LLARP.totalArea {S : PointSet} (R : LLARP S) : ℝ :=
  ∑ p : S.points, (R.rect p).area

/-- Sum formula for `LLARP.totalArea`. -/
theorem LLARP.totalArea_eq_sum {S : PointSet} (R : LLARP S) :
    R.totalArea = ∑ p : S.points, (R.rect p).area := by rfl

/-- The trivial degenerate LLARP assigning each point its zero-area point rectangle. -/
def LLARP.trivial (S : PointSet) : LLARP S where
  rect p := AnchoredRect.pointRect p.1 (S.subset_unitSquare p.1 p.2)
  anchored p := AnchoredRect.pointRect_isAnchoredAt p.1 (S.subset_unitSquare p.1 p.2)
  pairwise_interior_disjoint p _ _ := by
    rw [AnchoredRect.interior_toSet, AnchoredRect.pointRect_openInterior]
    exact Set.empty_disjoint _
  point_not_mem_interior p _ := by
    rw [AnchoredRect.interior_toSet, AnchoredRect.pointRect_openInterior]
    exact notMem_empty _

/-- The trivial LLARP has total area `0`. -/
@[simp] theorem LLARP.trivial_totalArea (S : PointSet) : (LLARP.trivial S).totalArea = 0 := by
  simp [LLARP.totalArea, LLARP.trivial]

/-- The total area of any LLARP is nonnegative. -/
theorem LLARP.totalArea_nonneg {S : PointSet} (R : LLARP S) : 0 ≤ R.totalArea :=
  Finset.sum_nonneg fun p _ ↦ (R.rect p).area_nonneg

/-- The 2D Lebesgue measure of the union of the rectangles in an LLARP equals `R.totalArea`,
confirming exact agreement with `area(R)` in Section 2 (`main.tex:206-207`). -/
theorem LLARP.volume_iUnion_eq_totalArea {S : PointSet} (R : LLARP S) :
    (volume (⋃ p : S.points, (R.rect p).toSet)).toReal = R.totalArea := by
  have hopen : volume (⋃ p : S.points, (R.rect p).openInterior) =
      ∑ p : S.points, ENNReal.ofReal (R.rect p).area := by
    rw [measure_iUnion]
    · rw [tsum_fintype]
      congr 1
      funext p
      exact (R.rect p).volume_openInterior_eq_ofReal
    · intro p q hpq
      have h := R.pairwise_interior_disjoint p q hpq
      rwa [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet] at h
    · intro p
      exact (R.rect p).measurableSet_openInterior
  have hsub : (⋃ p : S.points, (R.rect p).openInterior) ⊆
      (⋃ p : S.points, (R.rect p).toSet) :=
    iUnion_mono fun p ↦ (R.rect p).openInterior_subset_toSet
  have hdiff_zero : volume ((⋃ p : S.points, (R.rect p).toSet) \
      (⋃ p : S.points, (R.rect p).openInterior)) = 0 := by
    have hinc : (⋃ p : S.points, (R.rect p).toSet) \ (⋃ p : S.points, (R.rect p).openInterior) ⊆
        ⋃ p : S.points, ((R.rect p).toSet \ (R.rect p).openInterior) := by
      intro x hx
      rcases mem_iUnion.mp hx.1 with ⟨p, hp⟩
      exact mem_iUnion.mpr ⟨p, hp, fun hpo ↦ hx.2 (mem_iUnion.mpr ⟨p, hpo⟩)⟩
    refine measure_mono_null hinc ?_
    exact measure_iUnion_null fun p ↦ (R.rect p).volume_diff_openInterior
  have hvol_eq : volume (⋃ p : S.points, (R.rect p).toSet) =
      volume (⋃ p : S.points, (R.rect p).openInterior) := by
    have h1 : volume (⋃ p : S.points, (R.rect p).toSet) ≤
        volume (⋃ p : S.points, (R.rect p).openInterior) +
          volume ((⋃ p : S.points, (R.rect p).toSet) \
            (⋃ p : S.points, (R.rect p).openInterior)) := by
      calc volume (⋃ p : S.points, (R.rect p).toSet)
          ≤ volume ((⋃ p : S.points, (R.rect p).openInterior) ∪
              ((⋃ p : S.points, (R.rect p).toSet) \
                (⋃ p : S.points, (R.rect p).openInterior))) := by
            refine measure_mono fun x hx ↦ ?_
            by_cases hxo : x ∈ ⋃ p : S.points, (R.rect p).openInterior
            · exact Or.inl hxo
            · exact Or.inr ⟨hx, hxo⟩
        _ ≤ _ := measure_union_le _ _
    rw [hdiff_zero, add_zero] at h1
    exact le_antisymm h1 (measure_mono hsub)
  rw [hvol_eq, hopen, ← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ (R.rect p).area_nonneg)]
  exact ENNReal.toReal_ofReal R.totalArea_nonneg

/-- The 2D Lebesgue measure of the unit square `[0, 1]^2` is `1`. -/
theorem volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

/-- Every LLARP covers total area at most `1`. -/
theorem LLARP.totalArea_le_one {S : PointSet} (R : LLARP S) : R.totalArea ≤ 1 := by
  rw [← R.volume_iUnion_eq_totalArea]
  have hsub : (⋃ p : S.points, (R.rect p).toSet) ⊆ unitSquare :=
    iUnion_subset fun p ↦ (R.rect p).toSet_subset_unitSquare
  have hle : volume (⋃ p : S.points, (R.rect p).toSet) ≤ 1 := by
    rw [← volume_unitSquare]
    exact measure_mono hsub
  have hfin : volume (⋃ p : S.points, (R.rect p).toSet) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  calc (volume (⋃ p : S.points, (R.rect p).toSet)).toReal
      ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
    _ = 1 := by simp

/-- Bob's Problem (Definition, `main.tex:210-213`): the supremum total area achievable by an
LLARP of `S`. -/
noncomputable def optArea (S : PointSet) : ℝ :=
  sSup { a : ℝ | ∃ R : LLARP S, R.totalArea = a }

/-- An LLARP `R` solves Bob's Problem for `S` if it maximizes `R.totalArea` among all LLARPs of
`S`. -/
def IsOptimalLLARP (S : PointSet) (R : LLARP S) : Prop :=
  ∀ R' : LLARP S, R'.totalArea ≤ R.totalArea

/-- Every LLARP has area at most `optArea S`. -/
theorem LLARP.totalArea_le_optArea {S : PointSet} (R : LLARP S) : R.totalArea ≤ optArea S := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro a ⟨R', rfl⟩
    exact R'.totalArea_le_one
  · exact ⟨R, rfl⟩

/-- `optArea S` is at most `1`. -/
theorem optArea_le_one (S : PointSet) : optArea S ≤ 1 := by
  apply csSup_le
  · exact ⟨0, LLARP.trivial S, LLARP.trivial_totalArea S⟩
  · rintro a ⟨R, rfl⟩
    exact R.totalArea_le_one

/-- For every `PointSet`, there exists an LLARP with strictly positive total area (by anchoring
a small positive rectangle at the origin `(0, 0)`), hence `0 < optArea S`. -/
theorem optArea_pos (S : PointSet) : 0 < optArea S := by
  classical
  let xs : Finset ℝ := insert 1 ((S.points.filter fun q ↦ 0 < q.1).image Prod.fst)
  let ys : Finset ℝ := insert 1 ((S.points.filter fun q ↦ 0 < q.2).image Prod.snd)
  have hxs : xs.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hys : ys.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let xm : ℝ := xs.min' hxs
  let ym : ℝ := ys.min' hys
  have hxm_pos : 0 < xm := by
    have hmem : xm ∈ xs := Finset.min'_mem xs hxs
    simp only [xs, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hmem
    rcases hmem with h1 | ⟨q, ⟨_, hq⟩, hq1⟩
    · rw [h1]; norm_num
    · rw [← hq1]; exact hq
  have hym_pos : 0 < ym := by
    have hmem : ym ∈ ys := Finset.min'_mem ys hys
    simp only [ys, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hmem
    rcases hmem with h1 | ⟨q, ⟨_, hq⟩, hq1⟩
    · rw [h1]; norm_num
    · rw [← hq1]; exact hq
  have hxm_le : xm ≤ 1 := Finset.min'_le xs 1 (Finset.mem_insert_self _ _)
  have hym_le : ym ≤ 1 := Finset.min'_le ys 1 (Finset.mem_insert_self _ _)
  let r0 : AnchoredRect :=
    { x0 := 0, y0 := 0, x1 := xm, y1 := ym
      hx0 := le_rfl, hy0 := le_rfl, hx := hxm_pos.le, hy := hym_pos.le
      hx1 := hxm_le, hy1 := hym_le }
  let R : LLARP S :=
    { rect := fun p ↦ if p.1 = (0, 0) then r0 else
        AnchoredRect.pointRect p.1 (S.subset_unitSquare p.1 p.2)
      anchored := fun p ↦ by
        by_cases hp : p.1 = (0, 0)
        · simp [hp, r0, AnchoredRect.IsAnchoredAt]
        · simp [hp, AnchoredRect.pointRect_isAnchoredAt]
      pairwise_interior_disjoint := fun p q hpq ↦ by
        by_cases hp : p.1 = (0, 0)
        · have hq : q.1 ≠ (0, 0) := fun h ↦ hpq (Subtype.ext (hp.trans h.symm))
          simp [hp, hq, AnchoredRect.interior_toSet]
        · simp [hp, AnchoredRect.interior_toSet]
      point_not_mem_interior := fun p q ↦ by
        by_cases hp : p.1 = (0, 0)
        · simp only [hp, ↓reduceIte, AnchoredRect.interior_toSet, AnchoredRect.openInterior,
            mem_prod, mem_Ioo, r0]
          intro hq
          have hxmem : q.1.1 ∈ xs := Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨q.1, Finset.mem_filter.mpr ⟨q.2, hq.1.1⟩, rfl⟩)
          exact not_le.mpr hq.1.2 (Finset.min'_le xs q.1.1 hxmem)
        · simp [hp, AnchoredRect.interior_toSet] }
  have harea : 0 < R.totalArea := by
    have h0 : (⟨(0, 0), S.origin_mem⟩ : S.points) ∈ (Finset.univ : Finset S.points) :=
      Finset.mem_univ _
    have hle : (R.rect ⟨(0, 0), S.origin_mem⟩).area ≤ R.totalArea :=
      Finset.single_le_sum (fun p _ ↦ (R.rect p).area_nonneg) h0
    have hr0 : (R.rect ⟨(0, 0), S.origin_mem⟩).area = xm * ym := by
      simp [R, r0, AnchoredRect.area]
    rw [hr0] at hle
    exact lt_of_lt_of_le (mul_pos hxm_pos hym_pos) hle
  exact lt_of_lt_of_le harea R.totalArea_le_optArea

/-- A processing order for `S` is a duplicate-free list containing exactly the points of `S`. -/
def IsPointOrder (S : PointSet) (order : List (ℝ × ℝ)) : Prop :=
  order.Nodup ∧ ∀ p, p ∈ order ↔ p ∈ S.points

/-- An ordering `order` of `S` is compatible with the descending order `≻_g` (meaning `p` is
processed before `q` whenever `g p > g q`, with arbitrary consistent tie-breaking). -/
def IsCompatibleOrder (g : ℝ × ℝ → ℝ) (S : PointSet) (order : List (ℝ × ℝ)) : Prop :=
  IsPointOrder S order ∧ order.Pairwise (fun p q ↦ g q ≤ g p)

/-- The coordinate-sum scoring function `g(x, y) = x + y` used by `GreedyPacking` and
`TilePacking` in Sections 2–3 (`main.tex:218`). -/
@[expose] def sumCoord (p : ℝ × ℝ) : ℝ := p.1 + p.2

/-- Evaluation formula for `sumCoord`. -/
theorem sumCoord_eq_add (p : ℝ × ℝ) : sumCoord p = p.1 + p.2 := rfl

/-- An ordering compatible with `≻` (decreasing in `x(p) + y(p)`, ties broken consistently). -/
def IsSumOrder (S : PointSet) (order : List (ℝ × ℝ)) : Prop :=
  IsCompatibleOrder sumCoord S order

/-- Every valid point order is duplicate-free. -/
theorem IsPointOrder.nodup {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) : order.Nodup := hord.1

/-- Membership in a valid point order coincides with membership in `S.points`. -/
theorem IsPointOrder.mem_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) (p : ℝ × ℝ) : p ∈ order ↔ p ∈ S.points := hord.2 p

/-- Every compatible order is a valid point order. -/
theorem IsCompatibleOrder.isPointOrder {g : ℝ × ℝ → ℝ} {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsCompatibleOrder g S order) : IsPointOrder S order := hord.1

/-- Every sum order is a compatible order for `sumCoord`. -/
theorem IsSumOrder.isCompatibleOrder {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) : IsCompatibleOrder sumCoord S order := hord

/-- Every sum order is a valid point order. -/
theorem IsSumOrder.isPointOrder {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) : IsPointOrder S order := hord.1

/-- Unfolding lemma for `IsPointOrder`. -/
theorem isPointOrder_iff {S : PointSet} {order : List (ℝ × ℝ)} :
    IsPointOrder S order ↔ order.Nodup ∧ ∀ p, p ∈ order ↔ p ∈ S.points := by
  rfl

/-- Unfolding lemma for `IsCompatibleOrder`. -/
theorem isCompatibleOrder_iff {g : ℝ × ℝ → ℝ} {S : PointSet} {order : List (ℝ × ℝ)} :
    IsCompatibleOrder g S order ↔
      IsPointOrder S order ∧ order.Pairwise (fun p q ↦ g q ≤ g p) := by
  rfl

/-- Unfolding lemma for `IsSumOrder`. -/
theorem isSumOrder_iff {S : PointSet} {order : List (ℝ × ℝ)} :
    IsSumOrder S order ↔ IsCompatibleOrder sumCoord S order := by
  rfl

/-- Every element of a valid `IsPointOrder` lies in `S.points`. -/
theorem IsPointOrder.getElem_mem {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) {k : ℕ} (hk : k < order.length) :
    order[k] ∈ S.points :=
  (hord.2 order[k]).mp (List.getElem_mem hk)

/-- Distinct indices in an `IsPointOrder` correspond to distinct points. -/
theorem IsPointOrder.getElem_ne {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) {i j : ℕ} (hi : i < order.length) (hj : j < order.length)
    (hij : i ≠ j) : order[i] ≠ order[j] :=
  fun h ↦ hij ((List.Nodup.getElem_inj_iff hord.1).mp h)

/-- The length of an `IsPointOrder` equals `S.points.card`. -/
theorem IsPointOrder.length_eq_card {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) : order.length = S.points.card := by
  classical
  have hset : order.toFinset = S.points := by
    ext p
    simp [hord.2]
  rw [← hset, List.toFinset_card_of_nodup hord.1]

/-- For a compatible order, earlier points have greater-or-equal `g`-value. -/
theorem IsCompatibleOrder.le_of_lt_index {g : ℝ × ℝ → ℝ} {S : PointSet}
    {order : List (ℝ × ℝ)} (hord : IsCompatibleOrder g S order)
    {i j : ℕ} (hi : i < order.length) (hj : j < order.length) (hij : i < j) :
    g order[j] ≤ g order[i] :=
  (List.pairwise_iff_getElem.mp hord.2) i j hi hj hij

/-- For a compatible order, if `g p > g q` then `p` appears strictly before `q`. -/
theorem IsCompatibleOrder.lt_index_of_gt {g : ℝ × ℝ → ℝ} {S : PointSet}
    {order : List (ℝ × ℝ)} (hord : IsCompatibleOrder g S order)
    {i j : ℕ} (hi : i < order.length) (hj : j < order.length)
    (hgt : g order[j] < g order[i]) : i < j := by
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with rfl | hji
  · exact lt_irrefl _ hgt
  · exact not_le.mpr hgt (hord.le_of_lt_index hj hi hji)

/-- In a sum order, earlier index implies greater-or-equal coordinate sum. -/
theorem IsSumOrder.le_of_lt_index {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {i j : ℕ} (hi : i < order.length) (hj : j < order.length)
    (hij : i < j) : sumCoord order[j] ≤ sumCoord order[i] :=
  IsCompatibleOrder.le_of_lt_index hord hi hj hij

/-- In a sum order, strictly larger coordinate sum implies strictly earlier index. -/
theorem IsSumOrder.lt_index_of_gt {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {i j : ℕ} (hi : i < order.length) (hj : j < order.length)
    (hgt : sumCoord order[j] < sumCoord order[i]) : i < j :=
  IsCompatibleOrder.lt_index_of_gt hord hi hj hgt

/-- In a sum-ordered sequence, no later point `order[k]` can dominate an earlier point
`order[j]` (i.e., `order[k]` cannot satisfy both `x_j ≤ x_k` and `y_j ≤ y_k`). -/
theorem IsSumOrder.not_quadrant_of_lt {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {j k : ℕ} (hj : j < order.length) (hk : k < order.length)
    (hjk : j < k) : ¬(order[j].1 ≤ order[k].1 ∧ order[j].2 ≤ order[k].2) := by
  intro ⟨hx, hy⟩
  have hsum := hord.le_of_lt_index hj hk hjk
  simp only [sumCoord] at hsum
  have hx_eq : order[j].1 = order[k].1 := by linarith
  have hy_eq : order[j].2 = order[k].2 := by linarith
  exact hord.1.getElem_ne hj hk (ne_of_lt hjk) (Prod.ext hx_eq hy_eq)

/-- Every `PointSet` admits an ordering compatible with any real-valued scoring function `g`. -/
theorem exists_compatibleOrder (g : ℝ × ℝ → ℝ) (S : PointSet) :
    ∃ order : List (ℝ × ℝ), IsCompatibleOrder g S order := by
  classical
  let r : (ℝ × ℝ) → (ℝ × ℝ) → Bool := fun p q ↦ decide (g q ≤ g p)
  refine ⟨S.points.toList.mergeSort (fun p q ↦ r p q), ?_, ?_⟩
  · refine ⟨?_, fun p ↦ ?_⟩
    · exact (List.mergeSort_perm _ _).nodup_iff.mpr S.points.nodup_toList
    · rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  · have hpair := List.pairwise_mergeSort (l := S.points.toList) (le := fun p q ↦ r p q)
      (fun a b c hab hbc ↦ by
        simp only [r, decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hbc hab)
      (fun a b ↦ by
        simp only [r, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (g b) (g a))
    exact hpair.imp fun h ↦ by simpa [r] using h

/-- Every `PointSet` admits a coordinate-sum ordering `IsSumOrder`. -/
theorem exists_sumOrder (S : PointSet) : ∃ order : List (ℝ × ℝ), IsSumOrder S order :=
  exists_compatibleOrder sumCoord S

/-- The sum over `S.points` equals the sum over `Fin order.length` for any valid ordering. -/
theorem LLARP.totalArea_eq_sum_fin {S : PointSet} (R : LLARP S) {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) :
    R.totalArea = ∑ k : Fin order.length, (R.rect ⟨order[k.1], hord.getElem_mem k.2⟩).area := by
  unfold LLARP.totalArea
  refine (Fintype.sum_equiv
    (Equiv.ofBijective (fun k : Fin order.length ↦ (⟨order[k.1], hord.getElem_mem k.2⟩ : S.points))
      ⟨fun i j hij ↦ by
        apply Fin.ext
        exact (List.Nodup.getElem_inj_iff hord.1).mp (congrArg Subtype.val hij),
      fun ⟨p, hp⟩ ↦ by
        have hmem : p ∈ order := (hord.2 p).mpr hp
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        exact ⟨⟨k, hk⟩, Subtype.ext hget⟩⟩)
    _ _ (fun _ ↦ rfl)).symm

/-- Feasibility of a candidate rectangle `r` at point `p` with respect to point set `S` and
previously placed rectangles `prev`. -/
def IsFeasibleAt (S : PointSet) (prev : List AnchoredRect) (p : ℝ × ℝ) (r : AnchoredRect) : Prop :=
  r.IsAnchoredAt p ∧
    (∀ q ∈ S.points, q ∉ interior r.toSet) ∧
    (∀ r' ∈ prev, Disjoint (interior r.toSet) (interior r'.toSet))

/-- Optimality of a single step of `GreedyPacking`: `r` is feasible at `p` and maximizes area
among all rectangles feasible at `p`. -/
def IsGreedyStep (S : PointSet) (prev : List AnchoredRect) (p : ℝ × ℝ) (r : AnchoredRect) : Prop :=
  IsFeasibleAt S prev p r ∧ ∀ r' : AnchoredRect, IsFeasibleAt S prev p r' → r'.area ≤ r.area

/-- Unfolding lemma for `IsFeasibleAt`. -/
theorem isFeasibleAt_iff (S : PointSet) (prev : List AnchoredRect) (p : ℝ × ℝ) (r : AnchoredRect) :
    IsFeasibleAt S prev p r ↔
      r.IsAnchoredAt p ∧
        (∀ q ∈ S.points, q ∉ interior r.toSet) ∧
        (∀ r' ∈ prev, Disjoint (interior r.toSet) (interior r'.toSet)) :=
  Iff.rfl

/-- Unfolding lemma for `IsGreedyStep`. -/
theorem isGreedyStep_iff (S : PointSet) (prev : List AnchoredRect) (p : ℝ × ℝ) (r : AnchoredRect) :
    IsGreedyStep S prev p r ↔
      IsFeasibleAt S prev p r ∧ ∀ r' : AnchoredRect, IsFeasibleAt S prev p r' → r'.area ≤ r.area :=
  Iff.rfl

/-- The list of rectangles placed by `R` at indices strictly before `k` in `order`. -/
def prevRects {S : PointSet} (order : List (ℝ × ℝ)) (hord : IsPointOrder S order)
    (R : LLARP S) (k : ℕ) : List AnchoredRect :=
  (List.finRange order.length).filterMap fun j ↦
    if j.1 < k then some (R.rect ⟨order[j.1], hord.getElem_mem j.2⟩) else none

/-- Membership characterization for `prevRects`. -/
theorem mem_prevRects_iff {S : PointSet} {order : List (ℝ × ℝ)} (hord : IsPointOrder S order)
    (R : LLARP S) (k : ℕ) (r : AnchoredRect) :
    r ∈ prevRects order hord R k ↔
      ∃ (j : Fin order.length), j.1 < k ∧ R.rect ⟨order[j.1], hord.getElem_mem j.2⟩ = r := by
  simp only [prevRects, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with hlt
    · exact ⟨j, hlt, Option.some.inj hj⟩
  · rintro ⟨j, hlt, rfl⟩
    exact ⟨j, by simp [hlt]⟩

/-- An LLARP `R` is produced by the `GreedyPacking` algorithm along `order`
(Section 2, `main.tex:222-226`) if at every step `k`, the rectangle assigned to `order[k]`
maximizes area among all anchored rectangles interior-disjoint from `S` and all rectangles
chosen at earlier steps `j < k`. -/
def IsGreedyPacking (S : PointSet) (order : List (ℝ × ℝ)) (hord : IsPointOrder S order)
    (R : LLARP S) : Prop :=
  ∀ (k : Fin order.length),
    IsGreedyStep S (prevRects order hord R k.1) order[k.1]
      (R.rect ⟨order[k.1], hord.getElem_mem k.2⟩)

/-- Stepwise optimality projection for `IsGreedyPacking`. -/
theorem IsGreedyPacking.step {S : PointSet} {order : List (ℝ × ℝ)} {hord : IsPointOrder S order}
    {R : LLARP S} (hG : IsGreedyPacking S order hord R) (k : Fin order.length) :
    IsGreedyStep S (prevRects order hord R k.1) order[k.1]
      (R.rect ⟨order[k.1], hord.getElem_mem k.2⟩) := hG k

private theorem isFeasibleAt_pointRect (S : PointSet) (prev : List AnchoredRect)
    (p : ℝ × ℝ) (hp : p ∈ S.points) :
    IsFeasibleAt S prev p (AnchoredRect.pointRect p (S.subset_unitSquare p hp)) := by
  refine ⟨AnchoredRect.pointRect_isAnchoredAt p _, ?_, ?_⟩
  · intro q _
    rw [AnchoredRect.interior_toSet, AnchoredRect.pointRect_openInterior]
    exact notMem_empty _
  · intro r' _
    rw [AnchoredRect.interior_toSet, AnchoredRect.pointRect_openInterior]
    exact Set.empty_disjoint _

private theorem exists_greedyStep (S : PointSet) (prev : List AnchoredRect)
    (p : ℝ × ℝ) (hp : p ∈ S.points) :
    ∃ r : AnchoredRect, IsGreedyStep S prev p r := by
  classical
  have hpU := S.subset_unitSquare p hp
  have hx0_lo : 0 ≤ p.1 := (mem_unitSquare_iff.mp hpU).1.1
  have hx0_hi : p.1 ≤ 1 := (mem_unitSquare_iff.mp hpU).1.2
  have hy0_lo : 0 ≤ p.2 := (mem_unitSquare_iff.mp hpU).2.1
  have hy0_hi : p.2 ≤ 1 := (mem_unitSquare_iff.mp hpU).2.2
  let xCand : Finset ℝ :=
    insert 1 (S.points.image Prod.fst ∪ (prev.map AnchoredRect.x0).toFinset)
  let yCand : Finset ℝ :=
    insert 1 (S.points.image Prod.snd ∪ (prev.map AnchoredRect.y0).toFinset)
  have hx0_cand : p.1 ∈ xCand :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  have hy0_cand : p.2 ∈ yCand :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  let mkRect (xy : ℝ × ℝ) : AnchoredRect :=
    if h : p.1 ≤ xy.1 ∧ xy.1 ≤ 1 ∧ p.2 ≤ xy.2 ∧ xy.2 ≤ 1 then
      { x0 := p.1, y0 := p.2, x1 := xy.1, y1 := xy.2
        hx0 := hx0_lo, hy0 := hy0_lo, hx := h.1, hy := h.2.2.1
        hx1 := h.2.1, hy1 := h.2.2.2 }
    else AnchoredRect.pointRect p hpU
  let feasPairs : Finset (ℝ × ℝ) :=
    (xCand ×ˢ yCand).filter fun xy ↦ IsFeasibleAt S prev p (mkRect xy)
  have hfeas_ne : feasPairs.Nonempty := by
    refine ⟨(p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx0_cand, hy0_cand⟩, ?_⟩⟩
    have hmk : mkRect (p.1, p.2) = AnchoredRect.pointRect p hpU := by
      ext <;> simp [mkRect, AnchoredRect.pointRect, hx0_hi, hy0_hi]
    rw [hmk]
    exact isFeasibleAt_pointRect S prev p hp
  obtain ⟨xyBest, hxyBest_mem, hxyBest_max⟩ :=
    Finset.exists_max_image feasPairs (fun xy ↦ (mkRect xy).area) hfeas_ne
  refine ⟨mkRect xyBest, (Finset.mem_filter.mp hxyBest_mem).2, fun r hr ↦ ?_⟩
  by_cases hdeg : r.x0 = r.x1 ∨ r.y0 = r.y1
  · have hzero : r.area = 0 := by
      rcases hdeg with h | h <;> simp [AnchoredRect.area, h]
    rw [hzero]
    exact (mkRect xyBest).area_nonneg
  · push Not at hdeg
    have hrx_lt : p.1 < r.x1 := by
      have := hr.1.1
      exact lt_of_le_of_ne (this ▸ r.hx) (this ▸ hdeg.1)
    have hry_lt : p.2 < r.y1 := by
      have := hr.1.2
      exact lt_of_le_of_ne (this ▸ r.hy) (this ▸ hdeg.2)
    -- Step 1: expand r.x1 to a candidate in xCand while preserving feasibility.
    let bx : Finset ℝ := xCand.filter fun x ↦
      r.x1 ≤ x ∧ (x = 1 ∨
        (∃ q ∈ S.points, q.1 = x ∧ p.2 < q.2 ∧ q.2 < r.y1) ∨
        (∃ r' ∈ prev, r'.x0 = x ∧ r'.x0 < r'.x1 ∧ r'.y0 < r.y1 ∧ p.2 < r'.y1))
    have h1_bx : (1 : ℝ) ∈ bx :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, r.hx1, Or.inl rfl⟩
    let x' : ℝ := bx.min' ⟨1, h1_bx⟩
    have hx'_mem_bx : x' ∈ bx := Finset.min'_mem bx ⟨1, h1_bx⟩
    have hx'_cand : x' ∈ xCand := (Finset.mem_filter.mp hx'_mem_bx).1
    have hrx_le_x' : r.x1 ≤ x' := (Finset.mem_filter.mp hx'_mem_bx).2.1
    have hx'_le_one : x' ≤ 1 := Finset.min'_le bx 1 h1_bx
    have hx_lt_x' : p.1 < x' := lt_of_lt_of_le hrx_lt hrx_le_x'
    let r1 : AnchoredRect :=
      { x0 := p.1, y0 := p.2, x1 := x', y1 := r.y1
        hx0 := hx0_lo, hy0 := hy0_lo, hx := hx_lt_x'.le, hy := hry_lt.le
        hx1 := hx'_le_one, hy1 := r.hy1 }
    have hr1_feas : IsFeasibleAt S prev p r1 := by
      refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
      · intro q hq hqin
        rw [AnchoredRect.interior_toSet] at hqin
        simp only [AnchoredRect.openInterior, mem_prod, mem_Ioo, r1] at hqin
        by_cases hql : q.1 < r.x1
        · apply hr.2.1 q hq
          rw [AnchoredRect.interior_toSet]
          simp only [AnchoredRect.openInterior, mem_prod, mem_Ioo, hr.1.1, hr.1.2]
          exact ⟨⟨hqin.1.1, hql⟩, hqin.2⟩
        · push Not at hql
          have hq_bx : q.1 ∈ bx := Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)),
              hql, Or.inr (Or.inl ⟨q, hq, rfl, hqin.2.1, hqin.2.2⟩)⟩
          exact not_le.mpr hqin.1.2 (Finset.min'_le bx q.1 hq_bx)
      · intro r' hr'
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rw [AnchoredRect.interior_toSet] at hz1 hz2
        simp only [AnchoredRect.openInterior, mem_prod, mem_Ioo, r1] at hz1 hz2
        by_cases hlt : r'.x0 < r.x1
        · have hxmid : max p.1 r'.x0 < min r.x1 r'.x1 :=
            lt_min (max_lt hrx_lt hlt)
              (max_lt (lt_trans hz1.1.1 hz2.1.2) (lt_trans hz2.1.1 hz2.1.2))
          obtain ⟨xm, hxm1, hxm2⟩ := exists_between hxmid
          have hxm_in1 : xm ∈ Ioo r.x0 r.x1 := by
            rw [hr.1.1]
            exact ⟨lt_of_le_of_lt (le_max_left _ _) hxm1, lt_of_lt_of_le hxm2 (min_le_left _ _)⟩
          have hxm_in2 : xm ∈ Ioo r'.x0 r'.x1 :=
            ⟨lt_of_le_of_lt (le_max_right _ _) hxm1, lt_of_lt_of_le hxm2 (min_le_right _ _)⟩
          have hdisj := hr.2.2 r' hr'
          rw [Set.disjoint_left] at hdisj
          apply hdisj (a := (xm, z.2))
          · rw [AnchoredRect.interior_toSet]
            exact ⟨hxm_in1, hr.1.2 ▸ hz1.2⟩
          · rw [AnchoredRect.interior_toSet]
            exact ⟨hxm_in2, hz2.2⟩
        · push Not at hlt
          have hr'_bx : r'.x0 ∈ bx := Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
                (List.mem_toFinset.mpr (List.mem_map_of_mem hr'))),
              hlt, Or.inr (Or.inr ⟨r', hr', rfl, lt_trans hz2.1.1 hz2.1.2,
                lt_trans hz2.2.1 hz1.2.2, lt_trans hz1.2.1 hz2.2.2⟩)⟩
          exact not_le.mpr (lt_trans hz2.1.1 hz1.1.2) (Finset.min'_le bx r'.x0 hr'_bx)
    -- Step 2: expand r1.y1 to a candidate in yCand while preserving feasibility.
    let by_ : Finset ℝ := yCand.filter fun y ↦
      r.y1 ≤ y ∧ (y = 1 ∨
        (∃ q ∈ S.points, q.2 = y ∧ p.1 < q.1 ∧ q.1 < x') ∨
        (∃ r' ∈ prev, r'.y0 = y ∧ r'.y0 < r'.y1 ∧ r'.x0 < x' ∧ p.1 < r'.x1))
    have h1_by : (1 : ℝ) ∈ by_ :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, r.hy1, Or.inl rfl⟩
    let y' : ℝ := by_.min' ⟨1, h1_by⟩
    have hy'_mem_by : y' ∈ by_ := Finset.min'_mem by_ ⟨1, h1_by⟩
    have hy'_cand : y' ∈ yCand := (Finset.mem_filter.mp hy'_mem_by).1
    have hry_le_y' : r.y1 ≤ y' := (Finset.mem_filter.mp hy'_mem_by).2.1
    have hy'_le_one : y' ≤ 1 := Finset.min'_le by_ 1 h1_by
    have hy_lt_y' : p.2 < y' := lt_of_lt_of_le hry_lt hry_le_y'
    let r2 : AnchoredRect :=
      { x0 := p.1, y0 := p.2, x1 := x', y1 := y'
        hx0 := hx0_lo, hy0 := hy0_lo, hx := hx_lt_x'.le, hy := hy_lt_y'.le
        hx1 := hx'_le_one, hy1 := hy'_le_one }
    have hr2_feas : IsFeasibleAt S prev p r2 := by
      refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
      · intro q hq hqin
        rw [AnchoredRect.interior_toSet] at hqin
        simp only [AnchoredRect.openInterior, mem_prod, mem_Ioo, r2] at hqin
        by_cases hql : q.2 < r.y1
        · apply hr1_feas.2.1 q hq
          rw [AnchoredRect.interior_toSet]
          simp only [AnchoredRect.openInterior, mem_prod, mem_Ioo, r1]
          exact ⟨hqin.1, ⟨hqin.2.1, hql⟩⟩
        · push Not at hql
          have hq_by : q.2 ∈ by_ := Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)),
              hql, Or.inr (Or.inl ⟨q, hq, rfl, hqin.1.1, hqin.1.2⟩)⟩
          exact not_le.mpr hqin.2.2 (Finset.min'_le by_ q.2 hq_by)
      · intro r' hr'
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rw [AnchoredRect.interior_toSet] at hz1 hz2
        simp only [AnchoredRect.openInterior, mem_prod, mem_Ioo, r2] at hz1 hz2
        by_cases hlt : r'.y0 < r.y1
        · have hymid : max p.2 r'.y0 < min r.y1 r'.y1 :=
            lt_min (max_lt hry_lt hlt)
              (max_lt (lt_trans hz1.2.1 hz2.2.2) (lt_trans hz2.2.1 hz2.2.2))
          obtain ⟨ym, hym1, hym2⟩ := exists_between hymid
          have hym_in1 : ym ∈ Ioo r1.y0 r1.y1 :=
            ⟨lt_of_le_of_lt (le_max_left _ _) hym1, lt_of_lt_of_le hym2 (min_le_left _ _)⟩
          have hym_in2 : ym ∈ Ioo r'.y0 r'.y1 :=
            ⟨lt_of_le_of_lt (le_max_right _ _) hym1, lt_of_lt_of_le hym2 (min_le_right _ _)⟩
          have hdisj := hr1_feas.2.2 r' hr'
          rw [Set.disjoint_left] at hdisj
          apply hdisj (a := (z.1, ym))
          · rw [AnchoredRect.interior_toSet]
            exact ⟨hz1.1, hym_in1⟩
          · rw [AnchoredRect.interior_toSet]
            exact ⟨hz2.1, hym_in2⟩
        · push Not at hlt
          have hr'_by : r'.y0 ∈ by_ := Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
                (List.mem_toFinset.mpr (List.mem_map_of_mem hr'))),
              hlt, Or.inr (Or.inr ⟨r', hr', rfl, lt_trans hz2.2.1 hz2.2.2,
                lt_trans hz2.1.1 hz1.1.2, lt_trans hz1.1.1 hz2.1.2⟩)⟩
          exact not_le.mpr (lt_trans hz2.2.1 hz1.2.2) (Finset.min'_le by_ r'.y0 hr'_by)
    have hmk_eq : mkRect (x', y') = r2 := by
      have hcond : p.1 ≤ x' ∧ x' ≤ 1 ∧ p.2 ≤ y' ∧ y' ≤ 1 :=
        ⟨hx_lt_x'.le, hx'_le_one, hy_lt_y'.le, hy'_le_one⟩
      ext <;> simp [mkRect, hcond, r2]
    have hpair_mem : (x', y') ∈ feasPairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx'_cand, hy'_cand⟩, ?_⟩
      rwa [hmk_eq]
    have harea_le : r.area ≤ r2.area := by
      unfold AnchoredRect.area
      rw [hr.1.1, hr.1.2]
      dsimp only [r2]
      have h1 : 0 ≤ r.x1 - p.1 := sub_nonneg.mpr hrx_lt.le
      have h2 : 0 ≤ r.y1 - p.2 := sub_nonneg.mpr hry_lt.le
      have h3 : r.x1 - p.1 ≤ x' - p.1 := by linarith
      have h4 : r.y1 - p.2 ≤ y' - p.2 := by linarith
      exact mul_le_mul h3 h4 h2 (le_trans h1 h3)
    calc r.area ≤ r2.area := harea_le
      _ = (mkRect (x', y')).area := by rw [hmk_eq]
      _ ≤ (mkRect xyBest).area := hxyBest_max (x', y') hpair_mem

/-- For any finite point set `S` and any valid processing order `order`, the `GreedyPacking`
algorithm produces at least one valid LLARP. -/
theorem exists_greedyPacking (S : PointSet) (order : List (ℝ × ℝ))
    (hord : IsPointOrder S order) :
    ∃ R : LLARP S, IsGreedyPacking S order hord R := by
  classical
  -- Build the list of greedily chosen rectangles prefix by prefix.
  suffices h : ∀ m (hm : m ≤ order.length),
      ∃ rs : List AnchoredRect, ∃ hlen : rs.length = m,
        ∀ (k : Fin m),
          IsGreedyStep S (rs.take k.1) (order[k.1]'(lt_of_lt_of_le k.2 hm))
            (rs[k.1]'(by omega)) by
    obtain ⟨rs, hrs_len, hrs_step⟩ := h order.length le_rfl
    have hfind : ∀ p : S.points, ∃ k : Fin order.length, order[k.1] = p.1 := fun p ↦ by
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((hord.2 p.1).mpr p.2)
      exact ⟨⟨k, hk⟩, hget⟩
    let idxOf (p : S.points) : Fin order.length := (hfind p).choose
    have hidxOf_spec (p : S.points) : order[(idxOf p).1] = p.1 := (hfind p).choose_spec
    have hidxOf_get (k : Fin order.length) :
        idxOf ⟨order[k.1], hord.getElem_mem k.2⟩ = k := by
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hord.1).mp (hidxOf_spec _)
    let R : LLARP S :=
      { rect := fun p ↦ rs[(idxOf p).1]'(by have := (idxOf p).2; omega)
        anchored := fun p ↦ by
          have hs := hrs_step (idxOf p)
          simpa [hidxOf_spec p] using hs.1.1
        pairwise_interior_disjoint := fun p q hpq ↦ by
          have hne : idxOf p ≠ idxOf q := fun h ↦ by
            have heq : p.1 = q.1 := by
              rw [← hidxOf_spec p, ← hidxOf_spec q]
              exact congrArg (fun k : Fin order.length ↦ order[k.1]) h
            exact hpq (Subtype.ext heq)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have hs := hrs_step (idxOf q)
            have hmem : rs[(idxOf p).1]'(by have := (idxOf p).2; omega) ∈
                rs.take (idxOf q).1 := by
              rw [List.mem_iff_getElem]
              refine ⟨(idxOf p).1, by simp [hrs_len, hlt, (idxOf q).2.le], ?_⟩
              simp [List.getElem_take]
            exact (hs.1.2.2 _ hmem).symm
          · have hs := hrs_step (idxOf p)
            have hmem : rs[(idxOf q).1]'(by have := (idxOf q).2; omega) ∈
                rs.take (idxOf p).1 := by
              rw [List.mem_iff_getElem]
              refine ⟨(idxOf q).1, by simp [hrs_len, hlt, (idxOf p).2.le], ?_⟩
              simp [List.getElem_take]
            exact hs.1.2.2 _ hmem
        point_not_mem_interior := fun p q ↦ (hrs_step (idxOf p)).1.2.1 q.1 q.2 }
    refine ⟨R, fun k ↦ ?_⟩
    have hrect_eq : R.rect ⟨order[k.1], hord.getElem_mem k.2⟩ =
        rs[k.1]'(by have := k.2; omega) := by
      simp [R, hidxOf_get k]
    rw [hrect_eq]
    have hprev_eq : ∀ r, r ∈ prevRects order hord R k.1 ↔ r ∈ rs.take k.1 := fun r ↦ by
      rw [mem_prevRects_iff, List.mem_iff_getElem]
      constructor
      · rintro ⟨j, hjk, rfl⟩
        refine ⟨j.1, by simp [hrs_len, hjk, k.2.le], ?_⟩
        simp [R, hidxOf_get j]
      · rintro ⟨j, hj, rfl⟩
        have hjk : j < k.1 := by
          simp only [List.length_take, hrs_len, min_eq_left k.2.le] at hj
          exact hj
        have hjlen : j < order.length := lt_trans hjk k.2
        refine ⟨⟨j, hjlen⟩, hjk, ?_⟩
        simp [R, hidxOf_get ⟨j, hjlen⟩]
    have hs := hrs_step k
    refine ⟨⟨hs.1.1, hs.1.2.1, fun r' hr' ↦ hs.1.2.2 r' ((hprev_eq r').mp hr')⟩, ?_⟩
    intro r' hr'
    exact hs.2 r' ⟨hr'.1, hr'.2.1, fun r'' hr'' ↦ hr'.2.2 r'' ((hprev_eq r'').mpr hr'')⟩
  -- Inductive construction of the prefix list `rs`.
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], rfl, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    intro hm
    obtain ⟨rs, hrs_len, hrs_step⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨rNew, hrNew⟩ :=
      exists_greedyStep S rs order[m] (hord.getElem_mem hm)
    refine ⟨rs ++ [rNew], by simp [hrs_len], fun k ↦ ?_⟩
    by_cases hkm : k.1 < m
    · have htake : (rs ++ [rNew]).take k.1 = rs.take k.1 :=
        List.take_append_of_le_length (by omega)
      have hget : (rs ++ [rNew])[k.1]'(by simp [hrs_len]; omega) = rs[k.1]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [htake, hget]
      exact hrs_step ⟨k.1, hkm⟩
    · have hkeq : k.1 = m := by omega
      have htake : (rs ++ [rNew]).take k.1 = rs := by
        rw [hkeq, List.take_left' hrs_len]
      have hget : (rs ++ [rNew])[k.1]'(by simp [hrs_len]; omega) = rNew := by
        simp [hkeq, hrs_len]
      rw [htake, hget]
      simpa only [hkeq] using hrNew

end

end Papers.arxiv_2102_05747
