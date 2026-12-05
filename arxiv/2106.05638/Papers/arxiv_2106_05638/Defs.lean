module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Definitions for Bichromatic Rectangular Visibility and Order-Oblivious Models

Core geometric definitions (Sections 2–4) and computational models (Sections 2, 3, 4, 5) for
arXiv:2106.05638, "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility" by
Jean Cardinal, Justin Dallant, and John Iacono.

## Main definitions

- `ColoredPoint`, `IsGeneralPosition`, `IsNonDegenerate`, `IsPermutationOf`: non-degenerate
  bichromatic point sets in the plane and their input permutations.
- `Dominates`, `Quad`, `Quad.dominates`, `quadMinimalSet`, `VisibleIn`, `ParticipatesIn`:
  dominance, the four quadrant minimal-sets, empty-rectangle visibility, and participating points.
- `Box`, `Box.cross`, `Box.quadrant`, `IsColorCrossSafe`, `IsColorSafe`, `IsSafe`,
  `IsSafeSubset`, `IsRespectfulPartition`, `partitionEntropy`, `structuralEntropy`:
  safety certificates and structural entropy `\mathcal{H}(S)`.
- `ConformsWith`: conforming subsets (Section 4.1).
- `CompOp`, `CompAlg`, `optParticipating`, `optPairs`, `IsInstanceOptimalParticipating`,
  `IsInstanceOptimalPairs`: comparison-based restricted real RAM / decision-tree model and
  order-oblivious instance optimality.
- `LinCompOp`, `LinCompAlg`, `AlgCompTree`, `AlgCompTreeAlg`: linear-query comparison RAM model
  and Ben-Or algebraic computation trees (Section 5).
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib

/-! ### Colors, axes, quadrants, and bichromatic points -/

/-- Point colors in the bichromatic visibility problem (red or blue). -/
inductive Color : Type where
  /-- Red color. -/
  | red
  /-- Blue color. -/
  | blue
  deriving DecidableEq, Repr

instance : Fintype Color where
  elems := {.red, .blue}
  complete c := by cases c <;> simp

/-- Swaps red and blue. -/
@[expose] def Color.flip : Color → Color
  | .red => .blue
  | .blue => .red

@[simp] theorem Color.flip_red : Color.red.flip = .blue := rfl

@[simp] theorem Color.flip_blue : Color.blue.flip = .red := rfl

@[simp] theorem Color.flip_flip (c : Color) : c.flip.flip = c := by
  cases c <;> rfl

theorem Color.flip_ne_self (c : Color) : c.flip ≠ c := by
  cases c <;> decide

theorem Color.eq_or_eq_flip (c d : Color) : d = c ∨ d = c.flip := by
  cases c <;> cases d <;> simp

theorem Color.ne_iff_eq_flip {c d : Color} : d ≠ c ↔ d = c.flip := by
  cases c <;> cases d <;> simp

/-- Coordinate axis in the plane. -/
inductive Axis : Type where
  /-- Horizontal `x`-axis. -/
  | x
  /-- Vertical `y`-axis. -/
  | y
  deriving DecidableEq, Repr

instance : Fintype Axis where
  elems := {.x, .y}
  complete a := by cases a <;> simp

/-- The four quadrants around an axis-aligned box. -/
inductive Quad : Type where
  /-- North-East quadrant (`+x, +y`). -/
  | ne
  /-- North-West quadrant (`-x, +y`). -/
  | nw
  /-- South-East quadrant (`+x, -y`). -/
  | se
  /-- South-West quadrant (`-x, -y`). -/
  | sw
  deriving DecidableEq, Repr

instance : Fintype Quad where
  elems := {.ne, .nw, .se, .sw}
  complete q := by cases q <;> simp

/-- Horizontal orientation sign of a quadrant (`+1` east, `-1` west). -/
@[expose] def Quad.xSign : Quad → ℝ
  | .ne => 1
  | .nw => -1
  | .se => 1
  | .sw => -1

/-- Vertical orientation sign of a quadrant (`+1` north, `-1` south). -/
@[expose] def Quad.ySign : Quad → ℝ
  | .ne => 1
  | .nw => 1
  | .se => -1
  | .sw => -1

/-- A bichromatic point in the Euclidean plane `ℝ²`. -/
@[ext] structure ColoredPoint : Type where
  /-- The `x`-coordinate of the point. -/
  x : ℝ
  /-- The `y`-coordinate of the point. -/
  y : ℝ
  /-- The color (red or blue) of the point. -/
  color : Color

/-- Selects the `x`- or `y`-coordinate of a colored point. -/
@[expose] def ColoredPoint.coord (a : Axis) (p : ColoredPoint) : ℝ :=
  match a with
  | .x => p.x
  | .y => p.y

@[simp] theorem ColoredPoint.coord_x (p : ColoredPoint) : p.coord .x = p.x := rfl

@[simp] theorem ColoredPoint.coord_y (p : ColoredPoint) : p.coord .y = p.y := rfl

/-- Reflects a point by the coordinate signs of quadrant `q`. -/
@[expose] def ColoredPoint.reflect (q : Quad) (p : ColoredPoint) : ColoredPoint :=
  ⟨q.xSign * p.x, q.ySign * p.y, p.color⟩

@[simp] theorem ColoredPoint.reflect_reflect (q : Quad) (p : ColoredPoint) :
    (p.reflect q).reflect q = p := by
  ext <;> cases q <;> simp [ColoredPoint.reflect, Quad.xSign, Quad.ySign]

/-- Swaps the color of a point while keeping its coordinates. -/
@[expose] def ColoredPoint.flipColor (p : ColoredPoint) : ColoredPoint :=
  ⟨p.x, p.y, p.color.flip⟩

@[simp] theorem ColoredPoint.flipColor_flipColor (p : ColoredPoint) :
    p.flipColor.flipColor = p := by
  ext <;> simp [ColoredPoint.flipColor]

/-- A finite point set is in general position (non-degenerate) if no two distinct points share
an `x`- or `y`-coordinate. -/
@[expose] def IsGeneralPosition (S : Finset ColoredPoint) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.x ≠ q.x ∧ p.y ≠ q.y

/-- An indexed sequence of `n` points is non-degenerate if all `x`-coordinates are pairwise
distinct and all `y`-coordinates are pairwise distinct. -/
@[expose] def IsNonDegenerate {n : ℕ} (σ : Fin n → ColoredPoint) : Prop :=
  Function.Injective (fun i ↦ (σ i).x) ∧ Function.Injective (fun i ↦ (σ i).y)

/-- A sequence `σ : Fin n → ColoredPoint` is a permutation of a finite set `S` if it is
injective with range `S`. -/
@[expose] def IsPermutationOf {n : ℕ} (σ : Fin n → ColoredPoint)
    (S : Finset ColoredPoint) : Prop :=
  Function.Injective σ ∧ Set.range σ = (S : Set ColoredPoint)

theorem IsNonDegenerate.injective {n : ℕ} {σ : Fin n → ColoredPoint}
    (h : IsNonDegenerate σ) : Function.Injective σ := by
  intro i j hij
  exact h.1 (congrArg ColoredPoint.x hij)

theorem IsPermutationOf.mem {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (h : IsPermutationOf σ S) (i : Fin n) : σ i ∈ S := by
  have hi : σ i ∈ Set.range σ := ⟨i, rfl⟩
  rw [h.2] at hi
  exact hi

theorem IsGeneralPosition.isNonDegenerate_of_isPermutationOf {n : ℕ}
    {S : Finset ColoredPoint} {σ : Fin n → ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) : IsNonDegenerate σ := by
  constructor
  · intro i j hx
    by_contra hij
    have hne : σ i ≠ σ j := fun h ↦ hij (hperm.1 h)
    exact (hgp _ (hperm.mem i) _ (hperm.mem j) hne).1 hx
  · intro i j hy
    by_contra hij
    have hne : σ i ≠ σ j := fun h ↦ hij (hperm.1 h)
    exact (hgp _ (hperm.mem i) _ (hperm.mem j) hne).2 hy

theorem IsNonDegenerate.isGeneralPosition_of_isPermutationOf {n : ℕ}
    {S : Finset ColoredPoint} {σ : Fin n → ColoredPoint}
    (hnd : IsNonDegenerate σ) (hperm : IsPermutationOf σ S) : IsGeneralPosition S := by
  intro p hp q hq hpq
  have hp' : p ∈ Set.range σ := hperm.2.symm ▸ hp
  have hq' : q ∈ Set.range σ := hperm.2.symm ▸ hq
  rcases hp' with ⟨i, rfl⟩
  rcases hq' with ⟨j, rfl⟩
  have hij : i ≠ j := fun h' ↦ hpq (congrArg σ h')
  exact ⟨fun hx ↦ hij (hnd.1 hx), fun hy ↦ hij (hnd.2 hy)⟩

theorem IsPermutationOf.card_eq {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (h : IsPermutationOf σ S) : n = S.card := by
  classical
  have himg : Finset.univ.image σ = S := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change p ∈ Set.range σ ↔ p ∈ (S : Set ColoredPoint)
    rw [h.2]
  rw [← himg, Finset.card_image_of_injective _ h.1, Finset.card_fin]

theorem exists_isPermutationOf (S : Finset ColoredPoint) :
    ∃ σ : Fin S.card → ColoredPoint, IsPermutationOf σ S := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i ↦ (e i).val, ?_, ?_⟩
  · intro i j h
    exact e.injective (Subtype.ext h)
  · ext p
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hp
      exact ⟨e.symm ⟨p, hp⟩, by simp⟩

/-! ### Dominance, minimal sets, rectangular visibility, and participation -/

/-- Point `p` dominates `q` (`p ≠ q`, `q.x ≤ p.x`, `q.y ≤ p.y`). -/
@[expose] def Dominates (p q : ColoredPoint) : Prop :=
  p ≠ q ∧ q.x ≤ p.x ∧ q.y ≤ p.y

/-- Point `p` is maximal in `S` if no point of `S` dominates `p`. -/
@[expose] def IsMaximalIn (S : Finset ColoredPoint) (p : ColoredPoint) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, ¬Dominates q p

/-- Point `p` is minimal in `S` if `p` dominates no point of `S`. -/
@[expose] def IsMinimalIn (S : Finset ColoredPoint) (p : ColoredPoint) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, ¬Dominates p q

/-- Quadrant-oriented dominance: `p` dominates `r` in quadrant `q`'s coordinate orientation,
meaning `r` is closer than `p` to the `q`-corner of a box. -/
@[expose] def Quad.dominates (q : Quad) (p r : ColoredPoint) : Prop :=
  p ≠ r ∧ q.xSign * r.x ≤ q.xSign * p.x ∧ q.ySign * r.y ≤ q.ySign * p.y

theorem Quad.dominates_ne_iff (p r : ColoredPoint) :
    Quad.ne.dominates p r ↔ Dominates p r := by
  simp [Quad.dominates, Dominates, Quad.xSign, Quad.ySign]

theorem Quad.dominates_sw_iff (p r : ColoredPoint) :
    Quad.sw.dominates p r ↔ Dominates r p := by
  simp [Quad.dominates, Dominates, Quad.xSign, Quad.ySign, ne_comm]

/-- Point `p` belongs to the `q`-minimal set of `S` if `p ∈ S` and `p` does not `q`-dominate
any point of `S`. -/
@[expose] def IsQuadMinimalIn (q : Quad) (S : Finset ColoredPoint) (p : ColoredPoint) : Prop :=
  p ∈ S ∧ ∀ r ∈ S, ¬q.dominates p r

/-- The `q`-minimal set of a finite point set `S` (Definition at `main.tex:188-190`).
For `q = .ne` this is the set of minimal points; for `q = .sw` it is the set of maximal
points. -/
noncomputable def quadMinimalSet (q : Quad) (S : Finset ColoredPoint) : Finset ColoredPoint := by
  classical
  exact S.filter (fun p ↦ ∀ r ∈ S, ¬q.dominates p r)

theorem mem_quadMinimalSet_iff (q : Quad) (S : Finset ColoredPoint) (p : ColoredPoint) :
    p ∈ quadMinimalSet q S ↔ IsQuadMinimalIn q S p := by
  classical
  simp [quadMinimalSet, IsQuadMinimalIn]

/-- Open axis-aligned box spanned by two points `p` and `q`. -/
@[expose] def OpenSpanBox (p q r : ColoredPoint) : Prop :=
  min p.x q.x < r.x ∧ r.x < max p.x q.x ∧ min p.y q.y < r.y ∧ r.y < max p.y q.y

/-- Two distinct points `p, q ∈ S` are mutually visible in `S` if the open axis-aligned box
they span contains no point of `S` (Definition at `main.tex:171-175`). -/
@[expose] def VisibleIn (S : Finset ColoredPoint) (p q : ColoredPoint) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∀ r ∈ S, ¬OpenSpanBox p q r

theorem VisibleIn.symm {S : Finset ColoredPoint} {p q : ColoredPoint}
    (h : VisibleIn S p q) : VisibleIn S q p := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun r hr hbox ↦ h.2.2.2 r hr ?_⟩
  simpa [OpenSpanBox, min_comm, max_comm] using hbox

/-- A point `p ∈ S` participates in `S` if it is visible from a point of the opposite color
in `S` (Definition at `main.tex:171-175`). -/
@[expose] def ParticipatesIn (S : Finset ColoredPoint) (p : ColoredPoint) : Prop :=
  p ∈ S ∧ ∃ q ∈ S, q.color ≠ p.color ∧ VisibleIn S p q

/-- The finite set of all points participating in `S` (Problem 1, `main.tex:178-180`). -/
noncomputable def participatingPoints (S : Finset ColoredPoint) : Finset ColoredPoint := by
  classical
  exact S.filter (ParticipatesIn S)

theorem mem_participatingPoints_iff (S : Finset ColoredPoint) (p : ColoredPoint) :
    p ∈ participatingPoints S ↔ ParticipatesIn S p := by
  classical
  simp only [participatingPoints, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

theorem participatingPoints_subset (S : Finset ColoredPoint) :
    participatingPoints S ⊆ S := by
  intro p hp
  exact ((mem_participatingPoints_iff S p).mp hp).1

theorem participatingPoints_empty : participatingPoints ∅ = ∅ := by
  ext p
  simp [mem_participatingPoints_iff, ParticipatesIn]

/-- The finite set of all ordered red-blue pairs `(p, q)` with `p` red, `q` blue, and `p, q`
visible in `S` (Problem 2, `main.tex:182-184`). -/
noncomputable def visibleRedBluePairs (S : Finset ColoredPoint) :
    Finset (ColoredPoint × ColoredPoint) := by
  classical
  exact (S ×ˢ S).filter (fun pq ↦ pq.1.color = .red ∧ pq.2.color = .blue ∧ VisibleIn S pq.1 pq.2)

theorem mem_visibleRedBluePairs_iff (S : Finset ColoredPoint) (pq : ColoredPoint × ColoredPoint) :
    pq ∈ visibleRedBluePairs S ↔
      pq.1.color = .red ∧ pq.2.color = .blue ∧ VisibleIn S pq.1 pq.2 := by
  classical
  simp only [visibleRedBluePairs, Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  exact fun h ↦ ⟨h.2.2.1, h.2.2.2.1⟩

/-! ### Axis-aligned boxes, crosses, quadrants, safety, and structural entropy -/

/-- A closed axis-aligned box `[xMin, xMax] × [yMin, yMax]` in `ℝ²`
(Definition at `main.tex:208-214`). -/
@[ext] structure Box : Type where
  /-- Left boundary `x`-coordinate. -/
  xMin : ℝ
  /-- Right boundary `x`-coordinate. -/
  xMax : ℝ
  /-- Bottom boundary `y`-coordinate. -/
  yMin : ℝ
  /-- Top boundary `y`-coordinate. -/
  yMax : ℝ
  /-- Left boundary does not exceed right boundary. -/
  xMin_le_xMax : xMin ≤ xMax
  /-- Bottom boundary does not exceed top boundary. -/
  yMin_le_yMax : yMin ≤ yMax

/-- Membership in a closed axis-aligned box `B`. -/
@[expose] def Box.mem (B : Box) (p : ColoredPoint) : Prop :=
  B.xMin ≤ p.x ∧ p.x ≤ B.xMax ∧ B.yMin ≤ p.y ∧ p.y ≤ B.yMax

/-- Strict interior membership in an axis-aligned box `B`. -/
@[expose] def Box.memInterior (B : Box) (p : ColoredPoint) : Prop :=
  B.xMin < p.x ∧ p.x < B.xMax ∧ B.yMin < p.y ∧ p.y < B.yMax

/-- A box is strictly non-degenerate if it has positive width and height. -/
@[expose] def Box.IsNonDegenerate (B : Box) : Prop :=
  B.xMin < B.xMax ∧ B.yMin < B.yMax

/-- The cross of `B`: points sharing an `x`-interval or `y`-interval with `B`
(`main.tex:211`). -/
@[expose] def Box.cross (B : Box) (p : ColoredPoint) : Prop :=
  (B.xMin ≤ p.x ∧ p.x ≤ B.xMax) ∨ (B.yMin ≤ p.y ∧ p.y ≤ B.yMax)

/-- The four open quadrants of `ℝ² \ cross(B)` (`main.tex:213`). -/
@[expose] def Box.quadrant (B : Box) (q : Quad) (p : ColoredPoint) : Prop :=
  match q with
  | .ne => B.xMax < p.x ∧ B.yMax < p.y
  | .nw => p.x < B.xMin ∧ B.yMax < p.y
  | .se => B.xMax < p.x ∧ p.y < B.yMin
  | .sw => p.x < B.xMin ∧ p.y < B.yMin

/-- Sub-box inclusion `B₁ ⊆ B₂`. -/
@[expose] def Box.Subbox (B₁ B₂ : Box) : Prop :=
  B₂.xMin ≤ B₁.xMin ∧ B₁.xMax ≤ B₂.xMax ∧ B₂.yMin ≤ B₁.yMin ∧ B₁.yMax ≤ B₂.yMax

/-- Standing boundary assumption (`main.tex:216`): no point of `S` lies on the boundary lines
of `B` and its four quadrants. -/
@[expose] def Box.NoBoundaryPoints (B : Box) (S : Finset ColoredPoint) : Prop :=
  ∀ p ∈ S, p.x ≠ B.xMin ∧ p.x ≠ B.xMax ∧ p.y ≠ B.yMin ∧ p.y ≠ B.yMax

/-- Reflects a box by the coordinate signs of quadrant `q`. -/
@[expose] def Box.reflect (q : Quad) (B : Box) : Box :=
  match q with
  | .ne => B
  | .nw => ⟨-B.xMax, -B.xMin, B.yMin, B.yMax, neg_le_neg B.xMin_le_xMax, B.yMin_le_yMax⟩
  | .se => ⟨B.xMin, B.xMax, -B.yMax, -B.yMin, B.xMin_le_xMax, neg_le_neg B.yMin_le_yMax⟩
  | .sw =>
    ⟨-B.xMax, -B.xMin, -B.yMax, -B.yMin, neg_le_neg B.xMin_le_xMax, neg_le_neg B.yMin_le_yMax⟩

/-- Box `B` is `c`-cross-safe for `S` if every point of `S ∩ cross(B)` has color `c`
(`main.tex:233`). -/
@[expose] def IsColorCrossSafe (S : Finset ColoredPoint) (c : Color) (B : Box) : Prop :=
  ∀ p ∈ S, B.cross p → p.color = c

/-- Box `B` is cross-safe for `S` if it is red-cross-safe or blue-cross-safe (`main.tex:233`). -/
@[expose] def IsCrossSafe (S : Finset ColoredPoint) (B : Box) : Prop :=
  IsColorCrossSafe S .red B ∨ IsColorCrossSafe S .blue B

/-- The `q`-minimal set of `S ∩ q(B)` consists solely of points of color `c`. -/
@[expose] def IsColorQuadSafe (S : Finset ColoredPoint) (c : Color) (q : Quad)
    (B : Box) : Prop := by
  classical
  exact ∀ p ∈ quadMinimalSet q (S.filter (B.quadrant q)), p.color = c

/-- Box `B` is `c`-safe for `S` if it is `c`-cross-safe and each of its four quadrant minimal
sets in `S` consists solely of points of color `c` (`main.tex:235-237`). -/
@[expose] def IsColorSafe (S : Finset ColoredPoint) (c : Color) (B : Box) : Prop :=
  IsColorCrossSafe S c B ∧ ∀ q : Quad, IsColorQuadSafe S c q B

/-- Box `B` is safe for `S` if it is red-safe or blue-safe (`main.tex:239`). -/
@[expose] def IsSafe (S : Finset ColoredPoint) (B : Box) : Prop :=
  IsColorSafe S .red B ∨ IsColorSafe S .blue B

/-- Subset `T ⊆ S` is safe in `S` if it can be enclosed by a box `B` that is safe for `S`
with no point of `S` on its quadrant boundaries (`main.tex:241`). -/
@[expose] def IsSafeSubset (S T : Finset ColoredPoint) : Prop :=
  ∃ B : Box, B.NoBoundaryPoints S ∧ (∀ p ∈ T, B.mem p) ∧ IsSafe S B

/-- Subset `T ⊆ S` is cross-safe in `S` if it can be enclosed by a cross-safe box for `S`
(`main.tex:241`). -/
@[expose] def IsCrossSafeSubset (S T : Finset ColoredPoint) : Prop :=
  ∃ B : Box, (∀ p ∈ T, B.mem p) ∧ IsCrossSafe S B

/-- A finite family `P` of nonempty pairwise disjoint subsets whose union is `S`. -/
@[expose] def IsPartitionOf (P : Finset (Finset ColoredPoint))
    (S : Finset ColoredPoint) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧ (P : Set (Finset ColoredPoint)).PairwiseDisjoint id ∧
    (by classical exact P.biUnion id = S)

/-- A partition `P` of `S` is `C`-respectful if every member is a singleton or enclosed by
a box satisfying `C` (Theorem at `main.tex:574`). -/
@[expose] def IsCRespectfulPartition (C : Box → Prop) (S : Finset ColoredPoint)
    (P : Finset (Finset ColoredPoint)) : Prop :=
  IsPartitionOf P S ∧ ∀ A ∈ P, A.card = 1 ∨ ∃ B : Box, (∀ p ∈ A, B.mem p) ∧ C B

/-- A partition `P` of `S` is respectful if every member is a singleton or a safe subset of `S`
(Definition at `main.tex:246-250`). -/
@[expose] def IsRespectfulPartition (S : Finset ColoredPoint)
    (P : Finset (Finset ColoredPoint)) : Prop :=
  IsPartitionOf P S ∧ ∀ A ∈ P, A.card = 1 ∨ IsSafeSubset S A

/-- Base-2 Shannon entropy of a partition `P` of an `n`-element set (`main.tex:247`). -/
@[expose] noncomputable def partitionEntropy (n : ℕ) (P : Finset (Finset ColoredPoint)) : ℝ :=
  ∑ A ∈ P, ((A.card : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (A.card : ℝ))

/-- Generalized `C`-structural entropy `\mathcal{H}_C(S)` (`main.tex:576`). -/
noncomputable def cStructuralEntropy (C : Box → Prop) (S : Finset ColoredPoint) : ℝ :=
  sInf (partitionEntropy S.card '' {P | IsCRespectfulPartition C S P})

/-- Structural entropy `\mathcal{H}(S)` of `S`: minimum entropy over all respectful
partitions of `S` (`main.tex:249`). -/
noncomputable def structuralEntropy (S : Finset ColoredPoint) : ℝ :=
  sInf (partitionEntropy S.card '' {P | IsRespectfulPartition S P})

/-- Subset `S' ⊆ S` conforms with `S` if it contains all points participating in `S`
(Definition at `main.tex:361-363`). -/
@[expose] def ConformsWith (S' S : Finset ColoredPoint) : Prop :=
  S' ⊆ S ∧ ∀ p, ParticipatesIn S p → p ∈ S'

/-! ### Comparison-based computational model and order-oblivious optimality -/

/-- Primitive operations of a comparison-based restricted real RAM algorithm on an input
sequence of `n` colored points: `x`-comparisons, `y`-comparisons, and unit internal RAM
steps (`main.tex:158`). -/
inductive CompOp (n : ℕ) : Type → Type where
  /-- Compare the `x`-coordinates of input points `i` and `j` (`x(i) ≤ x(j)`). -/
  | cmpX (i j : Fin n) : CompOp n Bool
  /-- Compare the `y`-coordinates of input points `i` and `j` (`y(i) ≤ y(j)`). -/
  | cmpY (i j : Fin n) : CompOp n Bool
  /-- One unit-cost non-comparison RAM operation. -/
  | step : CompOp n Unit

/-- Comparison oracle induced by an input sequence `σ : Fin n → ColoredPoint`. -/
@[expose] noncomputable def compOracle {n : ℕ} (σ : Fin n → ColoredPoint) :
    {ι : Type} → CompOp n ι → ι
  | _, .cmpX i j => by classical exact decide ((σ i).x ≤ (σ j).x)
  | _, .cmpY i j => by classical exact decide ((σ i).y ≤ (σ j).y)
  | _, .step => ()

/-- Query-only weight assigning cost `1` to coordinate comparisons and `0` to internal steps. -/
@[expose] def CompOp.cmpWeight {n : ℕ} : {ι : Type} → CompOp n ι → ℕ
  | _, .cmpX _ _ => 1
  | _, .cmpY _ _ => 1
  | _, .step => 0

/-- A comparison-based algorithm parameterized by input length `n` and the color assignment
`Fin n → Color`, returning output of type `α n` via `Cslib.FreeM (CompOp n)`. -/
abbrev CompAlg (α : ℕ → Type) : Type 1 :=
  ∀ (n : ℕ), (Fin n → Color) → FreeM (CompOp n) (α n)

/-- Output of a comparison-based algorithm `A` on input sequence `σ`. -/
@[expose] noncomputable def CompAlg.eval {α : ℕ → Type} (A : CompAlg α) {n : ℕ}
    (σ : Fin n → ColoredPoint) : α n :=
  (A n (fun i ↦ (σ i).color)).eval (compOracle σ)

/-- Number of coordinate comparisons performed by `A` on input `σ`. -/
@[expose] noncomputable def CompAlg.cmpCount {α : ℕ → Type} (A : CompAlg α) {n : ℕ}
    (σ : Fin n → ColoredPoint) : ℕ :=
  (A n (fun i ↦ (σ i).color)).cost (compOracle σ) CompOp.cmpWeight

/-- Total number of operations (comparisons plus unit RAM steps) performed by `A` on `σ`. -/
@[expose] noncomputable def CompAlg.steps {α : ℕ → Type} (A : CompAlg α) {n : ℕ}
    (σ : Fin n → ColoredPoint) : ℕ :=
  (A n (fun i ↦ (σ i).color)).countQueries (compOracle σ)

theorem CompAlg.cmpCount_le_steps {α : ℕ → Type} (A : CompAlg α) {n : ℕ}
    (σ : Fin n → ColoredPoint) : A.cmpCount σ ≤ A.steps σ := by
  unfold CompAlg.cmpCount CompAlg.steps
  rw [FreeM.countQueries_eq_cost_one]
  induction (A n (fun i ↦ (σ i).color)) with
  | pure a => simp [FreeM.cost_pure]
  | lift_bind op cont ih =>
    change FreeM.cost _ _ (FreeM.lift op >>= cont) ≤ FreeM.cost _ _ (FreeM.lift op >>= cont)
    rw [FreeM.cost_liftBind, FreeM.cost_liftBind]
    have hw : CompOp.cmpWeight op ≤ 1 := by cases op <;> simp [CompOp.cmpWeight]
    exact Nat.add_le_add hw (ih _)

/-- Running time of a participating-point reporting algorithm on input `σ`: input-reading cost
`n` plus all comparison and RAM steps. -/
@[expose] noncomputable def CompAlg.runtimeParticipating
    (A : CompAlg (fun n ↦ Finset (Fin n))) {n : ℕ} (σ : Fin n → ColoredPoint) : ℕ :=
  n + A.steps σ

/-- Running time of a visible-pair reporting algorithm on input `σ`: input-reading cost `n`,
unit cost per reported pair (`main.tex:158`), plus all comparison and RAM steps. -/
@[expose] noncomputable def CompAlg.runtimePairs
    (A : CompAlg (fun n ↦ Finset (Fin n × Fin n))) {n : ℕ} (σ : Fin n → ColoredPoint) : ℕ :=
  n + (A.eval σ).card + A.steps σ

/-- Correctness of an algorithm for Problem 1 (reporting participating points) on all
non-degenerate input sequences (`main.tex:149, 178-180`). -/
@[expose] def CompAlg.IsCorrectParticipating
    (A : CompAlg (fun n ↦ Finset (Fin n))) : Prop :=
  ∀ {n : ℕ} (σ : Fin n → ColoredPoint) (S : Finset ColoredPoint),
    IsGeneralPosition S → IsPermutationOf σ S →
      ∀ i : Fin n, i ∈ A.eval σ ↔ ParticipatesIn S (σ i)

/-- Correctness of an algorithm for Problem 2 (reporting visible red-blue pairs) on all
non-degenerate input sequences (`main.tex:149, 182-184`). -/
@[expose] def CompAlg.IsCorrectPairs
    (A : CompAlg (fun n ↦ Finset (Fin n × Fin n))) : Prop :=
  ∀ {n : ℕ} (σ : Fin n → ColoredPoint) (S : Finset ColoredPoint),
    IsGeneralPosition S → IsPermutationOf σ S →
      ∀ i j : Fin n, (i, j) ∈ A.eval σ ↔
        (σ i).color = .red ∧ (σ j).color = .blue ∧ VisibleIn S (σ i) (σ j)

/-- Order-oblivious running time `T_A(S)` for Problem 1: maximum running time over all
permutations of `S` (`main.tex:151`). -/
noncomputable def CompAlg.maxRuntimeParticipating
    (A : CompAlg (fun n ↦ Finset (Fin n))) (S : Finset ColoredPoint) : ℕ :=
  sSup {t : ℕ | ∃ σ : Fin S.card → ColoredPoint,
    IsPermutationOf σ S ∧ t = A.runtimeParticipating σ}

/-- Order-oblivious running time `T_A(S)` for Problem 2: maximum running time over all
permutations of `S` (`main.tex:151`). -/
noncomputable def CompAlg.maxRuntimePairs
    (A : CompAlg (fun n ↦ Finset (Fin n × Fin n))) (S : Finset ColoredPoint) : ℕ :=
  sSup {t : ℕ | ∃ σ : Fin S.card → ColoredPoint,
    IsPermutationOf σ S ∧ t = A.runtimePairs σ}

/-- Order-oblivious optimal runtime `\OPT(S)` over all correct comparison-based algorithms
for Problem 1 (`main.tex:153`). -/
noncomputable def optParticipating (S : Finset ColoredPoint) : ℕ :=
  sInf {t : ℕ | ∃ A : CompAlg (fun n ↦ Finset (Fin n)),
    A.IsCorrectParticipating ∧ t = A.maxRuntimeParticipating S}

/-- Order-oblivious optimal runtime `\OPT(S)` over all correct comparison-based algorithms
for Problem 2 (`main.tex:153`). -/
noncomputable def optPairs (S : Finset ColoredPoint) : ℕ :=
  sInf {t : ℕ | ∃ A : CompAlg (fun n ↦ Finset (Fin n × Fin n)),
    A.IsCorrectPairs ∧ t = A.maxRuntimePairs S}

/-- Order-oblivious instance optimality for Problem 1 (`main.tex:153`). -/
@[expose] def IsInstanceOptimalParticipating
    (A : CompAlg (fun n ↦ Finset (Fin n))) : Prop :=
  A.IsCorrectParticipating ∧ ∃ C : ℝ, 0 < C ∧
    ∀ S : Finset ColoredPoint, IsGeneralPosition S →
      (A.maxRuntimeParticipating S : ℝ) ≤ C * (optParticipating S : ℝ)

/-- Order-oblivious instance optimality for Problem 2 (`main.tex:153`). -/
@[expose] def IsInstanceOptimalPairs
    (A : CompAlg (fun n ↦ Finset (Fin n × Fin n))) : Prop :=
  A.IsCorrectPairs ∧ ∃ C : ℝ, 0 < C ∧
    ∀ S : Finset ColoredPoint, IsGeneralPosition S →
      (A.maxRuntimePairs S : ℝ) ≤ C * (optPairs S : ℝ)

/-! ### Linear-query model and Ben-Or algebraic computation trees (Section 5) -/

/-- Primitive operations of the linear-query comparison real RAM model `\mathcal{A}` of
Section 5 (`main.tex:680`): coordinate comparisons plus diagonal queries
`x(i) - x(j) ≥ y(i) - y(j)`. -/
inductive LinCompOp (n : ℕ) : Type → Type where
  /-- Compare `x`-coordinates (`x(i) ≤ x(j)`). -/
  | cmpX (i j : Fin n) : LinCompOp n Bool
  /-- Compare `y`-coordinates (`y(i) ≤ y(j)`). -/
  | cmpY (i j : Fin n) : LinCompOp n Bool
  /-- Linear query `x(i) - x(j) ≥ y(i) - y(j)`. -/
  | cmpDiag (i j : Fin n) : LinCompOp n Bool
  /-- One unit-cost internal RAM step. -/
  | step : LinCompOp n Unit

/-- Linear-query oracle induced by `σ : Fin n → ColoredPoint`. -/
@[expose] noncomputable def linCompOracle {n : ℕ} (σ : Fin n → ColoredPoint) :
    {ι : Type} → LinCompOp n ι → ι
  | _, .cmpX i j => by classical exact decide ((σ i).x ≤ (σ j).x)
  | _, .cmpY i j => by classical exact decide ((σ i).y ≤ (σ j).y)
  | _, .cmpDiag i j => by
      classical exact decide ((σ i).x - (σ j).x ≥ (σ i).y - (σ j).y)
  | _, .step => ()

/-- An algorithm in the linear-query comparison model `\mathcal{A}` of Section 5. -/
abbrev LinCompAlg (α : ℕ → Type) : Type 1 :=
  ∀ (n : ℕ), (Fin n → Color) → FreeM (LinCompOp n) (α n)

/-- Output of a linear-query algorithm on input `σ`. -/
@[expose] noncomputable def LinCompAlg.eval {α : ℕ → Type} (A : LinCompAlg α) {n : ℕ}
    (σ : Fin n → ColoredPoint) : α n :=
  (A n (fun i ↦ (σ i).color)).eval (linCompOracle σ)

/-- Running time of a linear-query algorithm on input `σ`. -/
@[expose] noncomputable def LinCompAlg.runtimeParticipating
    (A : LinCompAlg (fun n ↦ Finset (Fin n))) {n : ℕ} (σ : Fin n → ColoredPoint) : ℕ :=
  n + (A n (fun i ↦ (σ i).color)).countQueries (linCompOracle σ)

/-- Correctness of a linear-query algorithm for Problem 1 on all non-degenerate inputs. -/
@[expose] def LinCompAlg.IsCorrectParticipating
    (A : LinCompAlg (fun n ↦ Finset (Fin n))) : Prop :=
  ∀ {n : ℕ} (σ : Fin n → ColoredPoint) (S : Finset ColoredPoint),
    IsGeneralPosition S → IsPermutationOf σ S →
      ∀ i : Fin n, i ∈ A.eval σ ↔ ParticipatesIn S (σ i)

/-- Order-oblivious running time `T_{A'}(S)` for a linear-query algorithm `A' ∈ \mathcal{A}`. -/
noncomputable def LinCompAlg.maxRuntimeParticipating
    (A : LinCompAlg (fun n ↦ Finset (Fin n))) (S : Finset ColoredPoint) : ℕ :=
  sSup {t : ℕ | ∃ σ : Fin S.card → ColoredPoint,
    IsPermutationOf σ S ∧ t = A.runtimeParticipating σ}

/-- Operand of an arithmetic step or sign test in a Ben-Or algebraic computation tree with `m`
currently defined real variables. -/
inductive AlgOperand (m : ℕ) : Type where
  /-- Reference to an existing real register/input variable. -/
  | var (i : Fin m)
  /-- Real constant. -/
  | const (c : ℝ)

/-- Evaluates an algebraic computation tree operand on register state `v : Fin m → ℝ`. -/
@[expose] def AlgOperand.eval {m : ℕ} (v : Fin m → ℝ) : AlgOperand m → ℝ
  | .var i => v i
  | .const c => c

/-- Primitive real arithmetic operations of a Ben-Or algebraic computation tree:
`+`, `-`, `*`, `/`, `√` (`main.tex:681, 708`). -/
inductive AlgArithOp (m : ℕ) : Type where
  /-- Addition `a + b`. -/
  | add (a b : AlgOperand m)
  /-- Subtraction `a - b`. -/
  | sub (a b : AlgOperand m)
  /-- Multiplication `a * b`. -/
  | mul (a b : AlgOperand m)
  /-- Division `a / b`. -/
  | div (a b : AlgOperand m)
  /-- Square root `√a`. -/
  | sqrt (a : AlgOperand m)

/-- Evaluates an arithmetic operation on register state `v`. -/
@[expose] noncomputable def AlgArithOp.eval {m : ℕ} (v : Fin m → ℝ) : AlgArithOp m → ℝ
  | .add a b => a.eval v + b.eval v
  | .sub a b => a.eval v - b.eval v
  | .mul a b => a.eval v * b.eval v
  | .div a b => a.eval v / b.eval v
  | .sqrt a => Real.sqrt (a.eval v)

/-- Domain validity predicate for an arithmetic operation (no division by zero, no square root
of a negative real). -/
@[expose] def AlgArithOp.WellDefined {m : ℕ} (v : Fin m → ℝ) : AlgArithOp m → Prop
  | .add _ _ => True
  | .sub _ _ => True
  | .mul _ _ => True
  | .div _ b => b.eval v ≠ 0
  | .sqrt a => 0 ≤ a.eval v

/-- A Ben-Or algebraic computation tree starting from `m` real variables and outputting `α`
(`main.tex:681, 708`). -/
inductive AlgCompTree (α : Type) : ℕ → Type where
  /-- Terminal leaf returning output `out`. -/
  | leaf {m : ℕ} (out : α) : AlgCompTree α m
  /-- Arithmetic node computing a new real variable and continuing with `m + 1` variables. -/
  | compute {m : ℕ} (op : AlgArithOp m) (next : AlgCompTree α (m + 1)) : AlgCompTree α m
  /-- Three-way sign branch (`< 0`, `= 0`, `> 0`) on operand `a`. -/
  | branch {m : ℕ} (a : AlgOperand m)
      (lt eq gt : AlgCompTree α m) : AlgCompTree α m

/-- Evaluates an algebraic computation tree on initial real vector `v : Fin m → ℝ`. -/
@[expose] noncomputable def AlgCompTree.eval {α : Type} :
    {m : ℕ} → AlgCompTree α m → (Fin m → ℝ) → α
  | _, .leaf out, _ => out
  | _, .compute op next, v => next.eval (Fin.snoc v (op.eval v))
  | _, .branch a lt eq gt, v => by
      classical
      exact if a.eval v < 0 then lt.eval v else if a.eval v = 0 then eq.eval v else gt.eval v

/-- Number of operations (computation + branching steps) executed on input `v`. -/
@[expose] noncomputable def AlgCompTree.steps {α : Type} :
    {m : ℕ} → AlgCompTree α m → (Fin m → ℝ) → ℕ
  | _, .leaf _, _ => 0
  | _, .compute op next, v => 1 + next.steps (Fin.snoc v (op.eval v))
  | _, .branch a lt eq gt, v => by
      classical
      exact 1 + if a.eval v < 0 then lt.steps v
        else if a.eval v = 0 then eq.steps v else gt.steps v

/-- Well-definedness of executing an algebraic computation tree on input `v` (every division
along the execution path has nonzero denominator and every square root has nonnegative
argument). -/
@[expose] def AlgCompTree.WellDefined {α : Type} :
    {m : ℕ} → AlgCompTree α m → (Fin m → ℝ) → Prop
  | _, .leaf _, _ => True
  | _, .compute op next, v => op.WellDefined v ∧ next.WellDefined (Fin.snoc v (op.eval v))
  | _, .branch a lt eq gt, v =>
      (a.eval v < 0 → lt.WellDefined v) ∧
      (a.eval v = 0 → eq.WellDefined v) ∧
      (0 < a.eval v → gt.WellDefined v)

/-- Flattens a sequence of `n` colored points into a real coordinate vector in `ℝ^{2n}`. -/
@[expose] def encodeCoords {n : ℕ} (σ : Fin n → ColoredPoint) : Fin (2 * n) → ℝ :=
  fun k ↦
    if h : k.val < n then (σ ⟨k.val, h⟩).x
    else (σ ⟨k.val - n, by omega⟩).y

/-- An algebraic computation tree algorithm family for reporting participating points,
parameterized by `n` and point colors `Fin n → Color`. -/
abbrev AlgCompTreeAlg : Type :=
  ∀ (n : ℕ), (Fin n → Color) → AlgCompTree (Finset (Fin n)) (2 * n)

/-- Output of an algebraic computation tree algorithm on input sequence `σ`. -/
@[expose] noncomputable def AlgCompTreeAlg.eval (A : AlgCompTreeAlg) {n : ℕ}
    (σ : Fin n → ColoredPoint) : Finset (Fin n) :=
  (A n (fun i ↦ (σ i).color)).eval (encodeCoords σ)

/-- Running time of an algebraic computation tree algorithm on input sequence `σ`. -/
@[expose] noncomputable def AlgCompTreeAlg.runtime (A : AlgCompTreeAlg) {n : ℕ}
    (σ : Fin n → ColoredPoint) : ℕ :=
  (A n (fun i ↦ (σ i).color)).steps (encodeCoords σ)

/-- Correctness and well-definedness of an algebraic computation tree algorithm on all
non-degenerate input sequences. -/
@[expose] def AlgCompTreeAlg.IsCorrect (A : AlgCompTreeAlg) : Prop :=
  ∀ {n : ℕ} (σ : Fin n → ColoredPoint) (S : Finset ColoredPoint),
    IsGeneralPosition S → IsPermutationOf σ S →
      (A n (fun i ↦ (σ i).color)).WellDefined (encodeCoords σ) ∧
      ∀ i : Fin n, i ∈ A.eval σ ↔ ParticipatesIn S (σ i)

/-- Order-oblivious running time `T_A(S)` of an algebraic computation tree algorithm. -/
noncomputable def AlgCompTreeAlg.maxRuntime (A : AlgCompTreeAlg)
    (S : Finset ColoredPoint) : ℕ :=
  sSup {t : ℕ | ∃ σ : Fin S.card → ColoredPoint,
    IsPermutationOf σ S ∧ t = A.runtime σ}

/-! ### Basic API lemmas for finite maxima, minima, and structural entropy -/

private theorem finite_image_permutations (S : Finset ColoredPoint)
    (f : (Fin S.card → ColoredPoint) → ℕ) :
    {t : ℕ | ∃ σ : Fin S.card → ColoredPoint, IsPermutationOf σ S ∧ t = f σ}.Finite := by
  have hsub : {σ : Fin S.card → ColoredPoint | IsPermutationOf σ S} ⊆
      Set.pi Set.univ (fun _ ↦ (S : Set ColoredPoint)) := by
    intro σ hσ i _
    exact hσ.mem i
  have hfin : {σ : Fin S.card → ColoredPoint | IsPermutationOf σ S}.Finite :=
    (Set.Finite.pi (fun _ ↦ S.finite_toSet)).subset hsub
  have heq : {t : ℕ | ∃ σ : Fin S.card → ColoredPoint, IsPermutationOf σ S ∧ t = f σ} =
      f '' {σ | IsPermutationOf σ S} := by
    ext t
    simp [eq_comm]
  rw [heq]
  exact hfin.image f

/-- Every permutation's runtime is bounded by the order-oblivious runtime `T_A(S)`. -/
theorem CompAlg.runtimeParticipating_le_maxRuntime
    (A : CompAlg (fun n ↦ Finset (Fin n))) {S : Finset ColoredPoint}
    {σ : Fin S.card → ColoredPoint} (hperm : IsPermutationOf σ S) :
    A.runtimeParticipating σ ≤ A.maxRuntimeParticipating S :=
  le_csSup (finite_image_permutations S _).bddAbove ⟨σ, hperm, rfl⟩

/-- Upper bound on `T_A(S)` from a uniform bound over all permutations of `S`. -/
theorem CompAlg.maxRuntimeParticipating_le
    (A : CompAlg (fun n ↦ Finset (Fin n))) {S : Finset ColoredPoint} {B : ℕ}
    (h : ∀ σ : Fin S.card → ColoredPoint, IsPermutationOf σ S →
      A.runtimeParticipating σ ≤ B) :
    A.maxRuntimeParticipating S ≤ B := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isPermutationOf S
  exact csSup_le ⟨A.runtimeParticipating σ₀, σ₀, hσ₀, rfl⟩ (by
    rintro t ⟨σ, hperm, rfl⟩
    exact h σ hperm)

/-- Every permutation's pair-reporting runtime is bounded by `T_A(S)`. -/
theorem CompAlg.runtimePairs_le_maxRuntime
    (A : CompAlg (fun n ↦ Finset (Fin n × Fin n))) {S : Finset ColoredPoint}
    {σ : Fin S.card → ColoredPoint} (hperm : IsPermutationOf σ S) :
    A.runtimePairs σ ≤ A.maxRuntimePairs S :=
  le_csSup (finite_image_permutations S _).bddAbove ⟨σ, hperm, rfl⟩

/-- Upper bound on pair-reporting `T_A(S)` from a uniform bound over all permutations. -/
theorem CompAlg.maxRuntimePairs_le
    (A : CompAlg (fun n ↦ Finset (Fin n × Fin n))) {S : Finset ColoredPoint} {B : ℕ}
    (h : ∀ σ : Fin S.card → ColoredPoint, IsPermutationOf σ S →
      A.runtimePairs σ ≤ B) :
    A.maxRuntimePairs S ≤ B := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isPermutationOf S
  exact csSup_le ⟨A.runtimePairs σ₀, σ₀, hσ₀, rfl⟩ (by
    rintro t ⟨σ, hperm, rfl⟩
    exact h σ hperm)

/-- `\OPT(S)` is at most `T_A(S)` for any correct comparison-based algorithm `A`. -/
theorem optParticipating_le (A : CompAlg (fun n ↦ Finset (Fin n)))
    (hA : A.IsCorrectParticipating) (S : Finset ColoredPoint) :
    optParticipating S ≤ A.maxRuntimeParticipating S :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- A lower bound holding for every correct algorithm holds for `\OPT(S)`. -/
theorem le_optParticipating {S : Finset ColoredPoint} {B : ℕ}
    (hne : ∃ A : CompAlg (fun n ↦ Finset (Fin n)), A.IsCorrectParticipating)
    (h : ∀ A : CompAlg (fun n ↦ Finset (Fin n)), A.IsCorrectParticipating →
      B ≤ A.maxRuntimeParticipating S) :
    B ≤ optParticipating S := by
  obtain ⟨A₀, hA₀⟩ := hne
  exact le_csInf ⟨A₀.maxRuntimeParticipating S, A₀, hA₀, rfl⟩ (by
    rintro t ⟨A, hA, rfl⟩
    exact h A hA)

/-- Pair-reporting `\OPT(S)` is at most `T_A(S)` for any correct algorithm `A`. -/
theorem optPairs_le (A : CompAlg (fun n ↦ Finset (Fin n × Fin n)))
    (hA : A.IsCorrectPairs) (S : Finset ColoredPoint) :
    optPairs S ≤ A.maxRuntimePairs S :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- A lower bound holding for every correct pair-reporting algorithm holds for `\OPT(S)`. -/
theorem le_optPairs {S : Finset ColoredPoint} {B : ℕ}
    (hne : ∃ A : CompAlg (fun n ↦ Finset (Fin n × Fin n)), A.IsCorrectPairs)
    (h : ∀ A : CompAlg (fun n ↦ Finset (Fin n × Fin n)), A.IsCorrectPairs →
      B ≤ A.maxRuntimePairs S) :
    B ≤ optPairs S := by
  obtain ⟨A₀, hA₀⟩ := hne
  exact le_csInf ⟨A₀.maxRuntimePairs S, A₀, hA₀, rfl⟩ (by
    rintro t ⟨A, hA, rfl⟩
    exact h A hA)

/-- Every permutation's runtime is bounded by `T_{A'}(S)` for a linear-query algorithm. -/
theorem LinCompAlg.runtimeParticipating_le_maxRuntime
    (A : LinCompAlg (fun n ↦ Finset (Fin n))) {S : Finset ColoredPoint}
    {σ : Fin S.card → ColoredPoint} (hperm : IsPermutationOf σ S) :
    A.runtimeParticipating σ ≤ A.maxRuntimeParticipating S :=
  le_csSup (finite_image_permutations S _).bddAbove ⟨σ, hperm, rfl⟩

/-- Upper bound on `T_{A'}(S)` for a linear-query algorithm. -/
theorem LinCompAlg.maxRuntimeParticipating_le
    (A : LinCompAlg (fun n ↦ Finset (Fin n))) {S : Finset ColoredPoint} {B : ℕ}
    (h : ∀ σ : Fin S.card → ColoredPoint, IsPermutationOf σ S →
      A.runtimeParticipating σ ≤ B) :
    A.maxRuntimeParticipating S ≤ B := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isPermutationOf S
  exact csSup_le ⟨A.runtimeParticipating σ₀, σ₀, hσ₀, rfl⟩ (by
    rintro t ⟨σ, hperm, rfl⟩
    exact h σ hperm)

/-- Every permutation's runtime is bounded by `T_A(S)` for an algebraic computation tree. -/
theorem AlgCompTreeAlg.runtime_le_maxRuntime
    (A : AlgCompTreeAlg) {S : Finset ColoredPoint}
    {σ : Fin S.card → ColoredPoint} (hperm : IsPermutationOf σ S) :
    A.runtime σ ≤ A.maxRuntime S :=
  le_csSup (finite_image_permutations S _).bddAbove ⟨σ, hperm, rfl⟩

/-- Every partition of `S` has nonnegative entropy. -/
theorem partitionEntropy_nonneg {S : Finset ColoredPoint} {P : Finset (Finset ColoredPoint)}
    (hP : IsPartitionOf P S) : 0 ≤ partitionEntropy S.card P := by
  classical
  refine Finset.sum_nonneg fun A hA ↦ ?_
  have hsub : A ⊆ S := by
    intro p hp
    rw [← hP.2.2]
    exact Finset.mem_biUnion.mpr ⟨A, hA, hp⟩
  have hle : A.card ≤ S.card := Finset.card_le_card hsub
  have hposA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (hP.1 A hA).card_pos
  have hge1 : (1 : ℝ) ≤ (S.card : ℝ) / (A.card : ℝ) := by
    rw [one_le_div hposA]
    exact_mod_cast hle
  have hlog : 0 ≤ Real.logb 2 ((S.card : ℝ) / (A.card : ℝ)) :=
    Real.logb_nonneg (by norm_num) hge1
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlog

/-- The singleton partition of `S` is always `C`-respectful for any property `C`. -/
theorem singletonPartition_isCRespectful (C : Box → Prop) (S : Finset ColoredPoint) :
    ∃ P : Finset (Finset ColoredPoint), IsCRespectfulPartition C S P := by
  classical
  refine ⟨S.image (fun p ↦ {p}), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
    exact Finset.singleton_nonempty p
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨q, _, rfl⟩
    have hpq : p ≠ q := fun h ↦ hAB (by rw [h])
    simp [Function.onFun, hpq]
  · ext p
    simp
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
    exact Or.inl (Finset.card_singleton p)

/-- The singleton partition of `S` is always respectful. -/
theorem singletonPartition_isRespectful (S : Finset ColoredPoint) :
    ∃ P : Finset (Finset ColoredPoint), IsRespectfulPartition S P := by
  classical
  obtain ⟨P, hP, hcard⟩ := singletonPartition_isCRespectful (fun _ ↦ False) S
  refine ⟨P, hP, fun A hA ↦ ?_⟩
  rcases hcard A hA with h1 | ⟨_, _, hf⟩
  · exact Or.inl h1
  · exact False.elim hf

/-- The structural entropy `\mathcal{H}(S)` is at most the entropy of any respectful partition. -/
theorem structuralEntropy_le {S : Finset ColoredPoint} {P : Finset (Finset ColoredPoint)}
    (hP : IsRespectfulPartition S P) :
    structuralEntropy S ≤ partitionEntropy S.card P := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact partitionEntropy_nonneg hQ.1

/-- The structural entropy `\mathcal{H}(S)` is nonnegative. -/
theorem structuralEntropy_nonneg (S : Finset ColoredPoint) : 0 ≤ structuralEntropy S := by
  obtain ⟨P₀, hP₀⟩ := singletonPartition_isRespectful S
  exact le_csInf ⟨partitionEntropy S.card P₀, P₀, hP₀, rfl⟩ (by
    rintro _ ⟨P, hP, rfl⟩
    exact partitionEntropy_nonneg hP.1)

/-- The `C`-structural entropy is at most the entropy of any `C`-respectful partition. -/
theorem cStructuralEntropy_le {C : Box → Prop} {S : Finset ColoredPoint}
    {P : Finset (Finset ColoredPoint)} (hP : IsCRespectfulPartition C S P) :
    cStructuralEntropy C S ≤ partitionEntropy S.card P := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact partitionEntropy_nonneg hQ.1

/-- The `C`-structural entropy is nonnegative. -/
theorem cStructuralEntropy_nonneg (C : Box → Prop) (S : Finset ColoredPoint) :
    0 ≤ cStructuralEntropy C S := by
  obtain ⟨P₀, hP₀⟩ := singletonPartition_isCRespectful C S
  exact le_csInf ⟨partitionEntropy S.card P₀, P₀, hP₀, rfl⟩ (by
    rintro _ ⟨P, hP, rfl⟩
    exact partitionEntropy_nonneg hP.1)

/-- The `C`-structural entropy is achieved by some `C`-respectful partition (the set of
partitions of a finite set `S` is finite). -/
theorem exists_isCRespectfulPartition_eq_cStructuralEntropy (C : Box → Prop)
    (S : Finset ColoredPoint) :
    ∃ P : Finset (Finset ColoredPoint),
      IsCRespectfulPartition C S P ∧ cStructuralEntropy C S = partitionEntropy S.card P := by
  classical
  let s : Finset (Finset (Finset ColoredPoint)) :=
    S.powerset.powerset.filter (IsCRespectfulPartition C S)
  obtain ⟨P₀, hP₀⟩ := singletonPartition_isCRespectful C S
  have hmem_s : ∀ P, P ∈ s ↔ IsCRespectfulPartition C S P := by
    intro P
    simp only [s, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    intro hP A hA
    rw [Finset.mem_powerset]
    intro p hp
    rw [← hP.1.2.2]
    exact Finset.mem_biUnion.mpr ⟨A, hA, hp⟩
  obtain ⟨P, hPs, hmin⟩ := Finset.exists_min_image s (partitionEntropy S.card)
    ⟨P₀, (hmem_s P₀).mpr hP₀⟩
  have hP : IsCRespectfulPartition C S P := (hmem_s P).mp hPs
  refine ⟨P, hP, le_antisymm (cStructuralEntropy_le hP) ?_⟩
  refine le_csInf ⟨partitionEntropy S.card P₀, P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact hmin Q ((hmem_s Q).mpr hQ)

/-- The structural entropy `\mathcal{H}(S)` is achieved by some respectful partition. -/
theorem exists_isRespectfulPartition_eq_structuralEntropy (S : Finset ColoredPoint) :
    ∃ P : Finset (Finset ColoredPoint),
      IsRespectfulPartition S P ∧ structuralEntropy S = partitionEntropy S.card P := by
  classical
  let s : Finset (Finset (Finset ColoredPoint)) :=
    S.powerset.powerset.filter (IsRespectfulPartition S)
  obtain ⟨P₀, hP₀⟩ := singletonPartition_isRespectful S
  have hmem_s : ∀ P, P ∈ s ↔ IsRespectfulPartition S P := by
    intro P
    simp only [s, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    intro hP A hA
    rw [Finset.mem_powerset]
    intro p hp
    rw [← hP.1.2.2]
    exact Finset.mem_biUnion.mpr ⟨A, hA, hp⟩
  obtain ⟨P, hPs, hmin⟩ := Finset.exists_min_image s (partitionEntropy S.card)
    ⟨P₀, (hmem_s P₀).mpr hP₀⟩
  have hP : IsRespectfulPartition S P := (hmem_s P).mp hPs
  refine ⟨P, hP, le_antisymm (structuralEntropy_le hP) ?_⟩
  refine le_csInf ⟨partitionEntropy S.card P₀, P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact hmin Q ((hmem_s Q).mpr hQ)

/-- Monotonicity of `cStructuralEntropy`: if every safe box satisfies `C`, then
`\mathcal{H}_C(S) ≤ \mathcal{H}(S)`. -/
theorem cStructuralEntropy_le_structuralEntropy {C : Box → Prop} {S : Finset ColoredPoint}
    (hC : ∀ B : Box, IsSafe S B → C B) :
    cStructuralEntropy C S ≤ structuralEntropy S := by
  obtain ⟨P, hP, hEq⟩ := exists_isRespectfulPartition_eq_structuralEntropy S
  rw [hEq]
  refine cStructuralEntropy_le ⟨hP.1, fun A hA ↦ ?_⟩
  rcases hP.2 A hA with h1 | ⟨B, _, hmem, hsafe⟩
  · exact Or.inl h1
  · exact Or.inr ⟨B, hmem, hC B hsafe⟩

/-! ### Semantic projection, constructor, and characterization API -/

@[simp] theorem Quad.xSign_ne : Quad.ne.xSign = 1 := rfl
@[simp] theorem Quad.xSign_nw : Quad.nw.xSign = -1 := rfl
@[simp] theorem Quad.xSign_se : Quad.se.xSign = 1 := rfl
@[simp] theorem Quad.xSign_sw : Quad.sw.xSign = -1 := rfl
@[simp] theorem Quad.ySign_ne : Quad.ne.ySign = 1 := rfl
@[simp] theorem Quad.ySign_nw : Quad.nw.ySign = 1 := rfl
@[simp] theorem Quad.ySign_se : Quad.se.ySign = -1 := rfl
@[simp] theorem Quad.ySign_sw : Quad.sw.ySign = -1 := rfl

@[simp] theorem ColoredPoint.reflect_x (q : Quad) (p : ColoredPoint) :
    (p.reflect q).x = q.xSign * p.x := rfl
@[simp] theorem ColoredPoint.reflect_y (q : Quad) (p : ColoredPoint) :
    (p.reflect q).y = q.ySign * p.y := rfl
@[simp] theorem ColoredPoint.reflect_color (q : Quad) (p : ColoredPoint) :
    (p.reflect q).color = p.color := rfl

@[simp] theorem Box.reflect_ne (B : Box) : B.reflect .ne = B := rfl
@[simp] theorem Box.reflect_nw_xMin (B : Box) : (B.reflect .nw).xMin = -B.xMax := rfl
@[simp] theorem Box.reflect_nw_xMax (B : Box) : (B.reflect .nw).xMax = -B.xMin := rfl
@[simp] theorem Box.reflect_nw_yMin (B : Box) : (B.reflect .nw).yMin = B.yMin := rfl
@[simp] theorem Box.reflect_nw_yMax (B : Box) : (B.reflect .nw).yMax = B.yMax := rfl
@[simp] theorem Box.reflect_se_xMin (B : Box) : (B.reflect .se).xMin = B.xMin := rfl
@[simp] theorem Box.reflect_se_xMax (B : Box) : (B.reflect .se).xMax = B.xMax := rfl
@[simp] theorem Box.reflect_se_yMin (B : Box) : (B.reflect .se).yMin = -B.yMax := rfl
@[simp] theorem Box.reflect_se_yMax (B : Box) : (B.reflect .se).yMax = -B.yMin := rfl
@[simp] theorem Box.reflect_sw_xMin (B : Box) : (B.reflect .sw).xMin = -B.xMax := rfl
@[simp] theorem Box.reflect_sw_xMax (B : Box) : (B.reflect .sw).xMax = -B.xMin := rfl
@[simp] theorem Box.reflect_sw_yMin (B : Box) : (B.reflect .sw).yMin = -B.yMax := rfl
@[simp] theorem Box.reflect_sw_yMax (B : Box) : (B.reflect .sw).yMax = -B.yMin := rfl

theorem Box.mem_iff (B : Box) (p : ColoredPoint) :
    B.mem p ↔ B.xMin ≤ p.x ∧ p.x ≤ B.xMax ∧ B.yMin ≤ p.y ∧ p.y ≤ B.yMax := Iff.rfl

theorem Box.cross_iff (B : Box) (p : ColoredPoint) :
    B.cross p ↔ (B.xMin ≤ p.x ∧ p.x ≤ B.xMax) ∨ (B.yMin ≤ p.y ∧ p.y ≤ B.yMax) := Iff.rfl

theorem Box.subbox_iff (B₁ B₂ : Box) :
    B₁.Subbox B₂ ↔
      B₂.xMin ≤ B₁.xMin ∧ B₁.xMax ≤ B₂.xMax ∧ B₂.yMin ≤ B₁.yMin ∧ B₁.yMax ≤ B₂.yMax := Iff.rfl

theorem Box.quadrant_ne_iff (B : Box) (p : ColoredPoint) :
    B.quadrant .ne p ↔ B.xMax < p.x ∧ B.yMax < p.y := Iff.rfl
theorem Box.quadrant_nw_iff (B : Box) (p : ColoredPoint) :
    B.quadrant .nw p ↔ p.x < B.xMin ∧ B.yMax < p.y := Iff.rfl
theorem Box.quadrant_se_iff (B : Box) (p : ColoredPoint) :
    B.quadrant .se p ↔ B.xMax < p.x ∧ p.y < B.yMin := Iff.rfl
theorem Box.quadrant_sw_iff (B : Box) (p : ColoredPoint) :
    B.quadrant .sw p ↔ p.x < B.xMin ∧ p.y < B.yMin := Iff.rfl

theorem dominates_iff (p q : ColoredPoint) :
    Dominates p q ↔ p ≠ q ∧ q.x ≤ p.x ∧ q.y ≤ p.y := Iff.rfl

theorem Quad.dominates_iff (q : Quad) (p r : ColoredPoint) :
    q.dominates p r ↔ p ≠ r ∧ q.xSign * r.x ≤ q.xSign * p.x ∧ q.ySign * r.y ≤ q.ySign * p.y :=
  Iff.rfl

theorem isQuadMinimalIn_iff (q : Quad) (S : Finset ColoredPoint) (p : ColoredPoint) :
    IsQuadMinimalIn q S p ↔ p ∈ S ∧ ∀ r ∈ S, ¬q.dominates p r := Iff.rfl

theorem openSpanBox_iff (p q r : ColoredPoint) :
    OpenSpanBox p q r ↔
      min p.x q.x < r.x ∧ r.x < max p.x q.x ∧ min p.y q.y < r.y ∧ r.y < max p.y q.y := Iff.rfl

theorem visibleIn_iff (S : Finset ColoredPoint) (p q : ColoredPoint) :
    VisibleIn S p q ↔ p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∀ r ∈ S, ¬OpenSpanBox p q r := Iff.rfl

theorem isColorCrossSafe_iff (S : Finset ColoredPoint) (c : Color) (B : Box) :
    IsColorCrossSafe S c B ↔ ∀ p ∈ S, B.cross p → p.color = c := Iff.rfl

theorem isColorQuadSafe_iff (S : Finset ColoredPoint) (c : Color) (q : Quad) (B : Box) :
    IsColorQuadSafe S c q B ↔
      ∀ p ∈ quadMinimalSet q (by classical exact S.filter (B.quadrant q)), p.color = c := Iff.rfl

theorem isColorSafe_iff (S : Finset ColoredPoint) (c : Color) (B : Box) :
    IsColorSafe S c B ↔ IsColorCrossSafe S c B ∧ ∀ q : Quad, IsColorQuadSafe S c q B := Iff.rfl

theorem isSafe_iff (S : Finset ColoredPoint) (B : Box) :
    IsSafe S B ↔ IsColorSafe S .red B ∨ IsColorSafe S .blue B := Iff.rfl

theorem partitionEntropy_eq_sum (n : ℕ) (P : Finset (Finset ColoredPoint)) :
    partitionEntropy n P =
      ∑ A ∈ P, ((A.card : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (A.card : ℝ)) := rfl

@[simp] theorem compOracle_cmpX {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    compOracle σ (.cmpX i j) = (by classical exact decide ((σ i).x ≤ (σ j).x)) := rfl
@[simp] theorem compOracle_cmpY {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    compOracle σ (.cmpY i j) = (by classical exact decide ((σ i).y ≤ (σ j).y)) := rfl
@[simp] theorem compOracle_step {n : ℕ} (σ : Fin n → ColoredPoint) :
    compOracle σ .step = () := rfl

@[simp] theorem CompOp.cmpWeight_cmpX {n : ℕ} (i j : Fin n) :
    CompOp.cmpWeight (.cmpX i j : CompOp n Bool) = 1 := rfl
@[simp] theorem CompOp.cmpWeight_cmpY {n : ℕ} (i j : Fin n) :
    CompOp.cmpWeight (.cmpY i j : CompOp n Bool) = 1 := rfl
@[simp] theorem CompOp.cmpWeight_step {n : ℕ} :
    CompOp.cmpWeight (.step : CompOp n Unit) = 0 := rfl

@[simp] theorem linCompOracle_cmpX {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    linCompOracle σ (.cmpX i j) = (by classical exact decide ((σ i).x ≤ (σ j).x)) := rfl
@[simp] theorem linCompOracle_cmpY {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    linCompOracle σ (.cmpY i j) = (by classical exact decide ((σ i).y ≤ (σ j).y)) := rfl
@[simp] theorem linCompOracle_cmpDiag {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    linCompOracle σ (.cmpDiag i j) =
      (by classical exact decide ((σ i).x - (σ j).x ≥ (σ i).y - (σ j).y)) := rfl
@[simp] theorem linCompOracle_step {n : ℕ} (σ : Fin n → ColoredPoint) :
    linCompOracle σ .step = () := rfl

theorem CompAlg.eval_eq {α : ℕ → Type} (A : CompAlg α) {n : ℕ} (σ : Fin n → ColoredPoint) :
    A.eval σ = (A n (fun i ↦ (σ i).color)).eval (compOracle σ) := rfl
theorem CompAlg.cmpCount_eq {α : ℕ → Type} (A : CompAlg α) {n : ℕ} (σ : Fin n → ColoredPoint) :
    A.cmpCount σ = (A n (fun i ↦ (σ i).color)).cost (compOracle σ) CompOp.cmpWeight := rfl
theorem CompAlg.steps_eq {α : ℕ → Type} (A : CompAlg α) {n : ℕ} (σ : Fin n → ColoredPoint) :
    A.steps σ = (A n (fun i ↦ (σ i).color)).countQueries (compOracle σ) := rfl
theorem CompAlg.runtimeParticipating_eq (A : CompAlg (fun n ↦ Finset (Fin n))) {n : ℕ}
    (σ : Fin n → ColoredPoint) : A.runtimeParticipating σ = n + A.steps σ := rfl
theorem CompAlg.runtimePairs_eq (A : CompAlg (fun n ↦ Finset (Fin n × Fin n))) {n : ℕ}
    (σ : Fin n → ColoredPoint) : A.runtimePairs σ = n + (A.eval σ).card + A.steps σ := rfl
theorem LinCompAlg.eval_eq {α : ℕ → Type} (A : LinCompAlg α) {n : ℕ} (σ : Fin n → ColoredPoint) :
    A.eval σ = (A n (fun i ↦ (σ i).color)).eval (linCompOracle σ) := rfl
theorem LinCompAlg.runtimeParticipating_eq (A : LinCompAlg (fun n ↦ Finset (Fin n))) {n : ℕ}
    (σ : Fin n → ColoredPoint) :
    A.runtimeParticipating σ = n + (A n (fun i ↦ (σ i).color)).countQueries (linCompOracle σ) :=
  rfl

@[simp] theorem AlgOperand.eval_var {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    (AlgOperand.var i).eval v = v i := rfl
@[simp] theorem AlgOperand.eval_const {m : ℕ} (v : Fin m → ℝ) (c : ℝ) :
    (AlgOperand.const c).eval v = c := rfl

@[simp] theorem AlgArithOp.eval_add {m : ℕ} (v : Fin m → ℝ) (a b : AlgOperand m) :
    (AlgArithOp.add a b).eval v = a.eval v + b.eval v := rfl
@[simp] theorem AlgArithOp.eval_sub {m : ℕ} (v : Fin m → ℝ) (a b : AlgOperand m) :
    (AlgArithOp.sub a b).eval v = a.eval v - b.eval v := rfl
@[simp] theorem AlgArithOp.eval_mul {m : ℕ} (v : Fin m → ℝ) (a b : AlgOperand m) :
    (AlgArithOp.mul a b).eval v = a.eval v * b.eval v := rfl
@[simp] theorem AlgArithOp.eval_div {m : ℕ} (v : Fin m → ℝ) (a b : AlgOperand m) :
    (AlgArithOp.div a b).eval v = a.eval v / b.eval v := rfl
@[simp] theorem AlgArithOp.eval_sqrt {m : ℕ} (v : Fin m → ℝ) (a : AlgOperand m) :
    (AlgArithOp.sqrt a).eval v = Real.sqrt (a.eval v) := rfl

@[simp] theorem AlgArithOp.wellDefined_add {m : ℕ} (v : Fin m → ℝ) (a b : AlgOperand m) :
    (AlgArithOp.add a b).WellDefined v ↔ True := Iff.rfl
@[simp] theorem AlgArithOp.wellDefined_sub {m : ℕ} (v : Fin m → ℝ) (a b : AlgOperand m) :
    (AlgArithOp.sub a b).WellDefined v ↔ True := Iff.rfl
@[simp] theorem AlgArithOp.wellDefined_mul {m : ℕ} (v : Fin m → ℝ) (a b : AlgOperand m) :
    (AlgArithOp.mul a b).WellDefined v ↔ True := Iff.rfl
@[simp] theorem AlgArithOp.wellDefined_div {m : ℕ} (v : Fin m → ℝ) (a b : AlgOperand m) :
    (AlgArithOp.div a b).WellDefined v ↔ b.eval v ≠ 0 := Iff.rfl
@[simp] theorem AlgArithOp.wellDefined_sqrt {m : ℕ} (v : Fin m → ℝ) (a : AlgOperand m) :
    (AlgArithOp.sqrt a).WellDefined v ↔ 0 ≤ a.eval v := Iff.rfl

@[simp] theorem AlgCompTree.eval_leaf {α : Type} {m : ℕ} (out : α) (v : Fin m → ℝ) :
    (AlgCompTree.leaf out).eval v = out := rfl
@[simp] theorem AlgCompTree.eval_compute {α : Type} {m : ℕ} (op : AlgArithOp m)
    (next : AlgCompTree α (m + 1)) (v : Fin m → ℝ) :
    (AlgCompTree.compute op next).eval v = next.eval (Fin.snoc v (op.eval v)) := rfl
@[simp] theorem AlgCompTree.eval_branch {α : Type} {m : ℕ} (a : AlgOperand m)
    (lt eq gt : AlgCompTree α m) (v : Fin m → ℝ) :
    (AlgCompTree.branch a lt eq gt).eval v =
      (by classical
        exact if a.eval v < 0 then lt.eval v else if a.eval v = 0 then eq.eval v else gt.eval v) :=
  rfl

@[simp] theorem AlgCompTree.steps_leaf {α : Type} {m : ℕ} (out : α) (v : Fin m → ℝ) :
    (AlgCompTree.leaf out).steps v = 0 := rfl
@[simp] theorem AlgCompTree.steps_compute {α : Type} {m : ℕ} (op : AlgArithOp m)
    (next : AlgCompTree α (m + 1)) (v : Fin m → ℝ) :
    (AlgCompTree.compute op next).steps v = 1 + next.steps (Fin.snoc v (op.eval v)) := rfl
@[simp] theorem AlgCompTree.steps_branch {α : Type} {m : ℕ} (a : AlgOperand m)
    (lt eq gt : AlgCompTree α m) (v : Fin m → ℝ) :
    (AlgCompTree.branch a lt eq gt).steps v =
      1 + (by classical
        exact if a.eval v < 0 then lt.steps v
          else if a.eval v = 0 then eq.steps v else gt.steps v) := rfl

@[simp] theorem AlgCompTree.wellDefined_leaf {α : Type} {m : ℕ} (out : α) (v : Fin m → ℝ) :
    (AlgCompTree.leaf out).WellDefined v ↔ True := Iff.rfl
theorem AlgCompTree.wellDefined_compute_iff {α : Type} {m : ℕ} (op : AlgArithOp m)
    (next : AlgCompTree α (m + 1)) (v : Fin m → ℝ) :
    (AlgCompTree.compute op next).WellDefined v ↔
      op.WellDefined v ∧ next.WellDefined (Fin.snoc v (op.eval v)) := Iff.rfl
theorem AlgCompTree.wellDefined_branch_iff {α : Type} {m : ℕ} (a : AlgOperand m)
    (lt eq gt : AlgCompTree α m) (v : Fin m → ℝ) :
    (AlgCompTree.branch a lt eq gt).WellDefined v ↔
      (a.eval v < 0 → lt.WellDefined v) ∧ (a.eval v = 0 → eq.WellDefined v) ∧
      (0 < a.eval v → gt.WellDefined v) := Iff.rfl

theorem encodeCoords_apply {n : ℕ} (σ : Fin n → ColoredPoint) (k : Fin (2 * n)) :
    encodeCoords σ k =
      if h : k.val < n then (σ ⟨k.val, h⟩).x else (σ ⟨k.val - n, by omega⟩).y := rfl

theorem AlgCompTreeAlg.eval_eq (A : AlgCompTreeAlg) {n : ℕ} (σ : Fin n → ColoredPoint) :
    A.eval σ = (A n (fun i ↦ (σ i).color)).eval (encodeCoords σ) := rfl
theorem AlgCompTreeAlg.runtime_eq (A : AlgCompTreeAlg) {n : ℕ} (σ : Fin n → ColoredPoint) :
    A.runtime σ = (A n (fun i ↦ (σ i).color)).steps (encodeCoords σ) := rfl

end Papers.arxiv_2106_05638
