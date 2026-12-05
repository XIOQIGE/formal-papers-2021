module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Krotz, Matthew R. Sweeney, Jeffrey
   D. Hyman, Juan M. Restrepo, Carl W. Gable, "Variable resolution Poisson-disk sampling for
   meshing discrete fracture networks", arXiv:2111.13742 (v1), https://arxiv.org/abs/2111.13742.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.FermatSteiner.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Variable Resolution Poisson-Disk Sampling

Core mathematical definitions and `@[simp]` API lemmas for variable-radius maximal Poisson-disk
sampling, Delaunay simplices, triangle angle and edge measures, polygonal boundary spacing,
piecewise-linear inhibition radii, annulus radii, and background-grid cell-list neighborhoods.

## Main declarations

- `Papers.arxiv_2111_13742.inhibitionRadius`: variable inhibition radius `min (ρ x) (ρ y)`.
- `Papers.arxiv_2111_13742.IsEmptyDisk`, `Papers.arxiv_2111_13742.IsStrictEmptyDisk`: empty-disk
  separation conditions.
- `Papers.arxiv_2111_13742.IsMaximalCovering`,
  `Papers.arxiv_2111_13742.IsVariableMaximalPDS`: maximality and variable-radius maximal
  Poisson-disk sampling predicates.
- `Papers.arxiv_2111_13742.IsDelaunaySimplex`: Delaunay empty-circumsphere condition for a
  simplex with vertices in a sample set.
- `Papers.arxiv_2111_13742.triangleShortestEdge`,
  `Papers.arxiv_2111_13742.triangleMinAngle`: shortest edge length and smallest interior angle
  of a triangle.
- `Papers.arxiv_2111_13742.BoundaryConsecutiveSpacing`: boundary consecutive sample-point spacing
  along edges of a `Polygon`.
- `Papers.arxiv_2111_13742.rho2D`, `Papers.arxiv_2111_13742.rho3DRadius`,
  `Papers.arxiv_2111_13742.annulusInnerRadius`,
  `Papers.arxiv_2111_13742.annulusOuterRadius`: piecewise-linear radius functions and annulus
  radii.
- `Papers.arxiv_2111_13742.neighborCellsPlus`,
  `Papers.arxiv_2111_13742.exclusionCellsMinus`,
  `Papers.arxiv_2111_13742.occupiedCells`: background-grid conflict and exclusion cell sets
  (using `Metric.setDist` from `PaperLib.Geometry.FermatSteiner.Basic`).

## Source correspondence

Corresponds to Section 2.2 (Equation (4)) and Section 3 (Equations (5)–(6)) of
`arXiv:2111.13742v1` (`poisson.tex`).
-/

public section

open scoped EuclideanGeometry NNReal

namespace Papers.arxiv_2111_13742

/-! ### Pointwise inhibition and annulus radii -/

section PointwiseDefs

variable {P : Type*}

/-- The symmetric variable inhibition radius `r(x, y) = min (ρ x) (ρ y)`. -/
noncomputable def inhibitionRadius (ρ : P → ℝ) (x y : P) : ℝ :=
  min (ρ x) (ρ y)

/-- Unfolding lemma for `inhibitionRadius`. -/
theorem inhibitionRadius_def (ρ : P → ℝ) (x y : P) :
    inhibitionRadius ρ x y = min (ρ x) (ρ y) := by
  rfl

@[simp]
theorem inhibitionRadius_apply (ρ : P → ℝ) (x y : P) :
    inhibitionRadius ρ x y = min (ρ x) (ρ y) := by
  rfl

theorem inhibitionRadius_comm (ρ : P → ℝ) (x y : P) :
    inhibitionRadius ρ x y = inhibitionRadius ρ y x := by
  simp [min_comm]

theorem inhibitionRadius_le_left (ρ : P → ℝ) (x y : P) :
    inhibitionRadius ρ x y ≤ ρ x := by
  simp

theorem inhibitionRadius_le_right (ρ : P → ℝ) (x y : P) :
    inhibitionRadius ρ x y ≤ ρ y := by
  simp

theorem inhibitionRadius_pos {ρ : P → ℝ} (hρ : ∀ x, 0 < ρ x) (x y : P) :
    0 < inhibitionRadius ρ x y := by
  simpa using lt_min (hρ x) (hρ y)

/-- Repaired continuous 3D piecewise-linear inhibition radius profile as a function of distance `d`
to the closest fracture point with 2D radius `ρ₂`, flat-zone factor `F`, slope `A`, and maximum
radius `ρMax`. -/
noncomputable def rho3DRadius (ρ₂ ρMax A F d : ℝ) : ℝ :=
  min ρMax (ρ₂ + A * max 0 (d - F * ρ₂))

/-- Unfolding lemma for `rho3DRadius`. -/
theorem rho3DRadius_def (ρ₂ ρMax A F d : ℝ) :
    rho3DRadius ρ₂ ρMax A F d = min ρMax (ρ₂ + A * max 0 (d - F * ρ₂)) := by
  rfl

@[simp]
theorem rho3DRadius_apply (ρ₂ ρMax A F d : ℝ) :
    rho3DRadius ρ₂ ρMax A F d = min ρMax (ρ₂ + A * max 0 (d - F * ρ₂)) := by
  rfl

/-- Inner sampling annulus radius `ρ(x) / (1 + A)` around an accepted point `x`. -/
noncomputable def annulusInnerRadius (ρ : P → ℝ) (A : ℝ) (x : P) : ℝ :=
  ρ x / (1 + A)

/-- Unfolding lemma for `annulusInnerRadius`. -/
theorem annulusInnerRadius_def (ρ : P → ℝ) (A : ℝ) (x : P) :
    annulusInnerRadius ρ A x = ρ x / (1 + A) := by
  rfl

@[simp]
theorem annulusInnerRadius_apply (ρ : P → ℝ) (A : ℝ) (x : P) :
    annulusInnerRadius ρ A x = ρ x / (1 + A) := by
  rfl

/-- Outer sampling annulus radius `2 * ρ(x) / (1 - A)` around an accepted point `x`. -/
noncomputable def annulusOuterRadius (ρ : P → ℝ) (A : ℝ) (x : P) : ℝ :=
  2 * ρ x / (1 - A)

/-- Unfolding lemma for `annulusOuterRadius`. -/
theorem annulusOuterRadius_def (ρ : P → ℝ) (A : ℝ) (x : P) :
    annulusOuterRadius ρ A x = 2 * ρ x / (1 - A) := by
  rfl

@[simp]
theorem annulusOuterRadius_apply (ρ : P → ℝ) (A : ℝ) (x : P) :
    annulusOuterRadius ρ A x = 2 * ρ x / (1 - A) := by
  rfl

end PointwiseDefs

/-! ### Variable-radius Poisson-disk sampling and grid-cell predicates -/

section MetricDefs

open PaperLib

variable {P : Type*} [PseudoMetricSpace P]

/-- Non-strict empty-disk property for a point set `X` with inhibition radius `r`:
every pair of distinct points `x, y ∈ X` satisfies `r x y ≤ dist x y`. -/
def IsEmptyDisk (X : Set P) (r : P → P → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x y ≤ dist x y

/-- Unfolding lemma for `IsEmptyDisk`. -/
theorem isEmptyDisk_def (X : Set P) (r : P → P → ℝ) :
    IsEmptyDisk X r ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x y ≤ dist x y := by
  rfl

@[simp]
theorem isEmptyDisk_iff (X : Set P) (r : P → P → ℝ) :
    IsEmptyDisk X r ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x y ≤ dist x y := by
  rfl

/-- Strict empty-disk property for a point set `X` with inhibition radius `r`:
every pair of distinct points `x, y ∈ X` satisfies `r x y < dist x y`. -/
def IsStrictEmptyDisk (X : Set P) (r : P → P → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x y < dist x y

/-- Unfolding lemma for `IsStrictEmptyDisk`. -/
theorem isStrictEmptyDisk_def (X : Set P) (r : P → P → ℝ) :
    IsStrictEmptyDisk X r ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x y < dist x y := by
  rfl

@[simp]
theorem isStrictEmptyDisk_iff (X : Set P) (r : P → P → ℝ) :
    IsStrictEmptyDisk X r ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x y < dist x y := by
  rfl

/-- Strict empty-disk separation implies non-strict empty-disk separation. -/
theorem IsStrictEmptyDisk.isEmptyDisk {X : Set P} {r : P → P → ℝ}
    (h : IsStrictEmptyDisk X r) : IsEmptyDisk X r :=
  fun x hx y hy hne ↦ (h x hx y hy hne).le

/-- Maximality (covering) condition on a domain `Ω` with coverage radius `R`:
every point `z ∈ Ω` lies within distance `R z v` of some sample point `v ∈ X`. -/
def IsMaximalCovering (Ω X : Set P) (R : P → P → ℝ) : Prop :=
  ∀ z ∈ Ω, ∃ v ∈ X, dist z v ≤ R z v

/-- Unfolding lemma for `IsMaximalCovering`. -/
theorem isMaximalCovering_def (Ω X : Set P) (R : P → P → ℝ) :
    IsMaximalCovering Ω X R ↔ ∀ z ∈ Ω, ∃ v ∈ X, dist z v ≤ R z v := by
  rfl

@[simp]
theorem isMaximalCovering_iff (Ω X : Set P) (R : P → P → ℝ) :
    IsMaximalCovering Ω X R ↔ ∀ z ∈ Ω, ∃ v ∈ X, dist z v ≤ R z v := by
  rfl

/-- A variable-radius maximal Poisson-disk sampling `X` on domain `Ω` with pointwise radius
function `ρ` and coverage radius `R`: `X` satisfies both the empty-disk property for
`inhibitionRadius ρ` and maximal covering of `Ω` with coverage radius `R`. -/
def IsVariableMaximalPDS (Ω X : Set P) (ρ : P → ℝ) (R : P → P → ℝ) : Prop :=
  IsEmptyDisk X (inhibitionRadius ρ) ∧ IsMaximalCovering Ω X R

/-- Unfolding lemma for `IsVariableMaximalPDS`. -/
theorem isVariableMaximalPDS_def (Ω X : Set P) (ρ : P → ℝ) (R : P → P → ℝ) :
    IsVariableMaximalPDS Ω X ρ R ↔
      IsEmptyDisk X (inhibitionRadius ρ) ∧ IsMaximalCovering Ω X R := by
  rfl

@[simp]
theorem isVariableMaximalPDS_iff (Ω X : Set P) (ρ : P → ℝ) (R : P → P → ℝ) :
    IsVariableMaximalPDS Ω X ρ R ↔
      IsEmptyDisk X (inhibitionRadius ρ) ∧ IsMaximalCovering Ω X R := by
  rfl

/-- Piecewise-linear 2D inhibition radius function defined from distance `D(x) = infDist x I` to
the intersection set `I`, with minimum radius `H / 2`, flat-zone factor `F`, slope `A`, and
transition range `R`. -/
noncomputable def rho2D (I : Set P) (H A R F : ℝ) (x : P) : ℝ :=
  if Metric.infDist x I ≤ F * H then H / 2
  else if Metric.infDist x I ≤ (R + F) * H then A * (Metric.infDist x I - F * H) + H / 2
  else (A * R + 1 / 2) * H

/-- Unfolding lemma for `rho2D`. -/
theorem rho2D_def (I : Set P) (H A R F : ℝ) (x : P) :
    rho2D I H A R F x =
      if Metric.infDist x I ≤ F * H then H / 2
      else if Metric.infDist x I ≤ (R + F) * H then A * (Metric.infDist x I - F * H) + H / 2
      else (A * R + 1 / 2) * H := by
  rfl

/-- Set `N⁺(x)` of grid cells `g ∈ G` within cell-to-cell distance `≤ ρ(x)` of `C x`, containing
all cells that can possibly hold a point conflicting with `x`. -/
def neighborCellsPlus (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (x : P) : Set (Set P) :=
  {g ∈ G | Metric.setDist (C x) g ≤ ρ x}

/-- Unfolding lemma for `neighborCellsPlus`. -/
theorem neighborCellsPlus_def (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (x : P) :
    neighborCellsPlus G C ρ x = {g ∈ G | Metric.setDist (C x) g ≤ ρ x} := by
  rfl

@[simp]
theorem mem_neighborCellsPlus_iff {G : Set (Set P)} {C : P → Set P} {ρ : P → ℝ}
    {x : P} {g : Set P} :
    g ∈ neighborCellsPlus G C ρ x ↔ g ∈ G ∧ Metric.setDist (C x) g ≤ ρ x := by
  rfl

/-- Set `N⁻(x)` of grid cells `g ∈ G` such that `g ∪ C x` is bounded with
`diam (g ∪ C x) ≤ ρ(x) / (1 + A)`, on which every point automatically lies within the inhibition
radius of `x`. -/
def exclusionCellsMinus (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (A : ℝ) (x : P) :
    Set (Set P) :=
  {g ∈ G | Bornology.IsBounded (g ∪ C x) ∧ Metric.diam (g ∪ C x) ≤ annulusInnerRadius ρ A x}

/-- Unfolding lemma for `exclusionCellsMinus`. -/
theorem exclusionCellsMinus_def (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (A : ℝ) (x : P) :
    exclusionCellsMinus G C ρ A x =
      {g ∈ G | Bornology.IsBounded (g ∪ C x) ∧
        Metric.diam (g ∪ C x) ≤ annulusInnerRadius ρ A x} := by
  rfl

@[simp]
theorem mem_exclusionCellsMinus_iff {G : Set (Set P)} {C : P → Set P} {ρ : P → ℝ} {A : ℝ}
    {x : P} {g : Set P} :
    g ∈ exclusionCellsMinus G C ρ A x ↔
      g ∈ G ∧ Bornology.IsBounded (g ∪ C x) ∧
        Metric.diam (g ∪ C x) ≤ annulusInnerRadius ρ A x := by
  rfl

/-- Set `G_occ = ⋃ x ∈ X, N⁻(x)` of cells already blocked by accepted points in `X`. -/
def occupiedCells (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (A : ℝ) (X : Set P) :
    Set (Set P) :=
  ⋃ x ∈ X, exclusionCellsMinus G C ρ A x

/-- Unfolding lemma for `occupiedCells`. -/
theorem occupiedCells_def (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (A : ℝ) (X : Set P) :
    occupiedCells G C ρ A X = ⋃ x ∈ X, exclusionCellsMinus G C ρ A x := by
  rfl

@[simp]
theorem mem_occupiedCells_iff {G : Set (Set P)} {C : P → Set P} {ρ : P → ℝ} {A : ℝ}
    {X : Set P} {g : Set P} :
    g ∈ occupiedCells G C ρ A X ↔ ∃ x ∈ X, g ∈ exclusionCellsMinus G C ρ A x := by
  simp only [occupiedCells_def, Set.mem_iUnion, exists_prop]

end MetricDefs

/-! ### Euclidean simplex, triangle, and polygonal boundary definitions -/

section EuclideanDefs

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- A `k`-simplex `s` is a Delaunay simplex of a point set `X` if all its vertices belong to `X`
and no point of `X` lies in the open circumsphere of `s`. -/
def IsDelaunaySimplex {k : ℕ} (X : Set P) (s : Affine.Simplex ℝ P k) : Prop :=
  (∀ i : Fin (k + 1), s.points i ∈ X) ∧ ∀ v ∈ X, s.circumradius ≤ dist s.circumcenter v

/-- Unfolding lemma for `IsDelaunaySimplex`. -/
theorem isDelaunaySimplex_def {k : ℕ} (X : Set P) (s : Affine.Simplex ℝ P k) :
    IsDelaunaySimplex X s ↔
      (∀ i : Fin (k + 1), s.points i ∈ X) ∧ ∀ v ∈ X, s.circumradius ≤ dist s.circumcenter v := by
  rfl

@[simp]
theorem isDelaunaySimplex_iff {k : ℕ} (X : Set P) (s : Affine.Simplex ℝ P k) :
    IsDelaunaySimplex X s ↔
      (∀ i : Fin (k + 1), s.points i ∈ X) ∧ ∀ v ∈ X, s.circumradius ≤ dist s.circumcenter v := by
  rfl

/-- The empty-circumsphere part of `IsDelaunaySimplex` expressed as disjointness from the open
circumball `Metric.ball s.circumcenter s.circumradius`. -/
theorem isDelaunaySimplex_iff_disjoint_ball {k : ℕ} (X : Set P) (s : Affine.Simplex ℝ P k) :
    IsDelaunaySimplex X s ↔
      (∀ i : Fin (k + 1), s.points i ∈ X) ∧
        Disjoint X (Metric.ball s.circumcenter s.circumradius) := by
  rw [isDelaunaySimplex_iff, Set.disjoint_left]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [Metric.mem_ball, dist_comm, not_lt]

/-- Length of the shortest edge of a triangle `t`. -/
noncomputable def triangleShortestEdge (t : Affine.Triangle ℝ P) : ℝ :=
  min (dist (t.points 0) (t.points 1))
    (min (dist (t.points 1) (t.points 2)) (dist (t.points 2) (t.points 0)))

/-- Unfolding lemma for `triangleShortestEdge`. -/
theorem triangleShortestEdge_def (t : Affine.Triangle ℝ P) :
    triangleShortestEdge t =
      min (dist (t.points 0) (t.points 1))
        (min (dist (t.points 1) (t.points 2)) (dist (t.points 2) (t.points 0))) := by
  rfl

/-- `triangleShortestEdge t` is at most the distance between any two distinct vertices of `t`. -/
theorem triangleShortestEdge_le_dist (t : Affine.Triangle ℝ P) {i j : Fin 3} (hij : i ≠ j) :
    triangleShortestEdge t ≤ dist (t.points i) (t.points j) := by
  rw [triangleShortestEdge_def]
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
  · exact min_le_left _ _
  · exact (le_trans (min_le_right _ _) (min_le_right _ _)).trans_eq (dist_comm _ _)
  · exact (min_le_left _ _).trans_eq (dist_comm _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)
  · exact (le_trans (min_le_right _ _) (min_le_left _ _)).trans_eq (dist_comm _ _)

/-- Some pair of distinct vertices of `t` realizes `triangleShortestEdge t`. -/
theorem exists_dist_eq_triangleShortestEdge (t : Affine.Triangle ℝ P) :
    ∃ i j : Fin 3, i ≠ j ∧ dist (t.points i) (t.points j) = triangleShortestEdge t := by
  rw [triangleShortestEdge_def]
  rcases min_cases (dist (t.points 0) (t.points 1))
      (min (dist (t.points 1) (t.points 2)) (dist (t.points 2) (t.points 0))) with
    ⟨h01, _⟩ | ⟨hrest, _⟩
  · exact ⟨0, 1, by decide, h01.symm⟩
  · rcases min_cases (dist (t.points 1) (t.points 2)) (dist (t.points 2) (t.points 0)) with
      ⟨h12, _⟩ | ⟨h20, _⟩
    · exact ⟨1, 2, by decide, by rw [hrest, h12]⟩
    · exact ⟨2, 0, by decide, by rw [hrest, h20]⟩

/-- The shortest edge length of a non-degenerate triangle is strictly positive. -/
theorem triangleShortestEdge_pos (t : Affine.Triangle ℝ P) :
    0 < triangleShortestEdge t := by
  obtain ⟨i, j, hij, h⟩ := exists_dist_eq_triangleShortestEdge t
  rw [← h]
  exact dist_pos.mpr (t.independent.injective.ne hij)

/-- Smallest interior angle of a triangle `t`. -/
noncomputable def triangleMinAngle (t : Affine.Triangle ℝ P) : ℝ :=
  min (∠ (t.points 1) (t.points 0) (t.points 2))
    (min (∠ (t.points 0) (t.points 1) (t.points 2))
      (∠ (t.points 0) (t.points 2) (t.points 1)))

/-- Unfolding lemma for `triangleMinAngle`. -/
theorem triangleMinAngle_def (t : Affine.Triangle ℝ P) :
    triangleMinAngle t =
      min (∠ (t.points 1) (t.points 0) (t.points 2))
        (min (∠ (t.points 0) (t.points 1) (t.points 2))
          (∠ (t.points 0) (t.points 2) (t.points 1))) := by
  rfl

/-- `triangleMinAngle t` is at most every interior angle of `t`. -/
theorem triangleMinAngle_le_angle (t : Affine.Triangle ℝ P) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    triangleMinAngle t ≤ ∠ (t.points i₁) (t.points i₂) (t.points i₃) := by
  rw [triangleMinAngle_def]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    simp_all only [ne_eq, not_true_eq_false]
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)
  · exact min_le_left _ _
  · exact (le_trans (min_le_right _ _) (min_le_right _ _)).trans_eq
      (EuclideanGeometry.angle_comm _ _ _)
  · exact (min_le_left _ _).trans_eq (EuclideanGeometry.angle_comm _ _ _)
  · exact (le_trans (min_le_right _ _) (min_le_left _ _)).trans_eq
      (EuclideanGeometry.angle_comm _ _ _)

/-- Some triple of distinct vertex indices realizes `triangleMinAngle t`. -/
theorem exists_angle_eq_triangleMinAngle (t : Affine.Triangle ℝ P) :
    ∃ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      ∠ (t.points i₁) (t.points i₂) (t.points i₃) = triangleMinAngle t := by
  rw [triangleMinAngle_def]
  rcases min_cases (∠ (t.points 1) (t.points 0) (t.points 2))
      (min (∠ (t.points 0) (t.points 1) (t.points 2))
        (∠ (t.points 0) (t.points 2) (t.points 1))) with ⟨h0, _⟩ | ⟨hrest, _⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h0.symm⟩
  · rcases min_cases (∠ (t.points 0) (t.points 1) (t.points 2))
        (∠ (t.points 0) (t.points 2) (t.points 1)) with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by rw [hrest, h1]⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, by rw [hrest, h2]⟩

/-- Boundary consecutive-point spacing condition along every edge of a polygon `poly`:
any two consecutive sample points `b₁, b₂ ∈ X ∩ poly.edgeSet ℝ i` (having no point of `X` strictly
between them, i.e., disjoint from `{p | Sbtw ℝ b₁ p b₂}`) satisfy
`dist b₁ b₂ < (√2 / (1 + L)) * inhibitionRadius ρ b₁ b₂`. -/
def BoundaryConsecutiveSpacing {n : ℕ} (X : Set P) (ρ : P → ℝ) (L : ℝ≥0)
    (poly : Polygon P n) : Prop :=
  ∀ (i : Fin n) {b₁ b₂ : P},
    b₁ ∈ X ∩ poly.edgeSet ℝ i → b₂ ∈ X ∩ poly.edgeSet ℝ i →
    b₁ ≠ b₂ → (∀ p ∈ X, ¬ Sbtw ℝ b₁ p b₂) →
    dist b₁ b₂ < Real.sqrt 2 / (1 + (L : ℝ)) * inhibitionRadius ρ b₁ b₂

/-- Unfolding lemma for `BoundaryConsecutiveSpacing`. -/
theorem boundaryConsecutiveSpacing_def {n : ℕ} (X : Set P) (ρ : P → ℝ) (L : ℝ≥0)
    (poly : Polygon P n) :
    BoundaryConsecutiveSpacing X ρ L poly ↔
      ∀ (i : Fin n) {b₁ b₂ : P},
        b₁ ∈ X ∩ poly.edgeSet ℝ i → b₂ ∈ X ∩ poly.edgeSet ℝ i →
        b₁ ≠ b₂ → (∀ p ∈ X, ¬ Sbtw ℝ b₁ p b₂) →
        dist b₁ b₂ < Real.sqrt 2 / (1 + (L : ℝ)) * inhibitionRadius ρ b₁ b₂ := by
  rfl

@[simp]
theorem boundaryConsecutiveSpacing_iff {n : ℕ} (X : Set P) (ρ : P → ℝ) (L : ℝ≥0)
    (poly : Polygon P n) :
    BoundaryConsecutiveSpacing X ρ L poly ↔
      ∀ (i : Fin n) {b₁ b₂ : P},
        b₁ ∈ X ∩ poly.edgeSet ℝ i → b₂ ∈ X ∩ poly.edgeSet ℝ i →
        b₁ ≠ b₂ → (∀ p ∈ X, ¬ Sbtw ℝ b₁ p b₂) →
        dist b₁ b₂ < Real.sqrt 2 / (1 + (L : ℝ)) * inhibitionRadius ρ b₁ b₂ := by
  rfl

end EuclideanDefs

end Papers.arxiv_2111_13742
