module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Vu, Sara Migliorini, Ahmed Eldawy,
   Alberto Belussi, "Spatial Data Generators", arXiv:2107.08297,
   https://arxiv.org/abs/2107.08297. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2107_08297.Defs
public import Papers.arxiv_2107_08297.Parcel

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post Transformations, Compound Datasets, and Table 1 Identifiers (`arXiv:2107.08297`)

This module formalizes Section 3 (Post Transformations: Section 3.1 Affine Transformation,
Equation (6); Section 3.2 Compound Datasets; Section 3.3 Identifying Datasets and Table 1,
`main.tex:504-569`) from Tin Vu, Sara Migliorini, Ahmed Eldawy, and Alberto Belussi,
*Spatial Data Generators* (`arXiv:2107.08297`, `main.tex`).

## Main definitions

* `Papers.arxiv_2107_08297.homogeneousVec`: homogeneous coordinate embedding
  `(x, y) ↦ ![x, y, 1]` (`main.tex:513-531`).
* `Papers.arxiv_2107_08297.transformBoxOppositeCorners` and `transformBoxBoundingBox`:
  two-corner affine box transformation (`main.tex:509`) and full 4-corner axis-aligned bounding
  box.
* `Papers.arxiv_2107_08297.transformDataset`, `combineDatasets`, `compoundTotalCard`:
  dataset transformation and compounding operations (`main.tex:288, 535-544`).
* `Papers.arxiv_2107_08297.tableUniform`, `tableDiagonal`, `tableGaussian`, `tableSierpinski`,
  `tableBit`, `tableParcel`: the six sample dataset descriptors in Table 1 (`main.tex:548-564`).

## Main results

* `Papers.arxiv_2107_08297.toHomogeneousMatrix_mulVec`, `toHomogeneousMatrix_comp`,
  `toAffineMap_comp`, `det_toHomogeneousMatrix`: exact correspondence between Equation (6)
  `3 × 3` homogeneous matrices and `AffineMap ℝ (ℝ × ℝ) (ℝ × ℝ)`.
* `Papers.arxiv_2107_08297.transformBoxOppositeCorners_axisAligned_toSet` and
  `transformBoxBoundingBox_contains_image`: exact image preservation for axis-aligned affine
  maps and universal bounding-box enclosure for arbitrary affine maps.
* `Papers.arxiv_2107_08297.rotation45_oppositeCorners_misses_corner` and
  `rotation90_upperRight_x_lt_lowerLeft`: geometric analysis of transforming only the two
  opposite corners under rotations (`main.tex:509`).
* `Papers.arxiv_2107_08297.tableDatasets_valid2D` and `nonvacuity_parcel_four_boxes`:
  validation of all six Table 1 descriptors and non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2107_08297

/-! ### Section 3.1: Affine Transformation (Equation (6)) -/

/-- Homogeneous coordinate embedding `(x, y) ↦ [x, y, 1]^T` in `Fin 3 → ℝ`
(`main.tex:513-531`). -/
def homogeneousVec (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![p.1, p.2, 1]

/-- Equation (6) (`main.tex:513-531`): multiplying the `3 × 3` homogeneous matrix
`M.toHomogeneousMatrix` by `[x, y, 1]^T` produces `[x', y', 1]^T` where `(x', y') = M.apply p`. -/
theorem toHomogeneousMatrix_mulVec (M : AffineMatrix2D) (p : ℝ × ℝ) :
    M.toHomogeneousMatrix.mulVec (homogeneousVec p) = homogeneousVec (M.apply p) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, homogeneousVec, AffineMatrix2D.apply_eq]

/-- The identity `AffineMatrix2D.id` corresponds to the `3 × 3` identity matrix `1`. -/
theorem toHomogeneousMatrix_id : AffineMatrix2D.id.toHomogeneousMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The identity `AffineMatrix2D.id` induces `AffineMap.id ℝ (ℝ × ℝ)`. -/
theorem toAffineMap_id : AffineMatrix2D.id.toAffineMap = AffineMap.id ℝ (ℝ × ℝ) := by
  ext p <;> simp

/-- Composition of `AffineMatrix2D` parameters agrees with `3 × 3` homogeneous matrix
multiplication (`main.tex:513-533`). -/
theorem toHomogeneousMatrix_comp (M N : AffineMatrix2D) :
    (M.comp N).toHomogeneousMatrix = M.toHomogeneousMatrix * N.toHomogeneousMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Composition of `AffineMatrix2D` parameters agrees with composition of Mathlib `AffineMap`s. -/
theorem toAffineMap_comp (M N : AffineMatrix2D) :
    (M.comp N).toAffineMap = M.toAffineMap.comp N.toAffineMap := by
  ext p
  · simp [AffineMatrix2D.apply_eq]; ring
  · simp [AffineMatrix2D.apply_eq]; ring

/-- Determinant of the `3 × 3` homogeneous affine matrix equals the determinant of its `2 × 2`
linear part `a₁ a₅ - a₂ a₄`. -/
theorem det_toHomogeneousMatrix (M : AffineMatrix2D) :
    M.toHomogeneousMatrix.det = M.a₁ * M.a₅ - M.a₂ * M.a₄ := by
  rw [Matrix.det_fin_three]
  simp

/-! ### Box Transformation Under Affine Maps (`main.tex:509`) -/

/-- Transform a box by applying `M` to its lower-left and upper-right opposite corners and
taking the resulting orthogonal axis-aligned box (`main.tex:509`). -/
def transformBoxOppositeCorners (M : AffineMatrix2D) (b : Box2D) : Box2D :=
  Box2D.ofOppositeCorners (M.apply b.lowerLeft) (M.apply b.upperRight)

/-- Axis-aligned bounding box of all four transformed corners `M(b.corners i)`. -/
def transformBoxBoundingBox (M : AffineMatrix2D) (b : Box2D) : Box2D :=
  let c0 := M.apply (b.corners 0)
  let c1 := M.apply (b.corners 1)
  let c2 := M.apply (b.corners 2)
  let c3 := M.apply (b.corners 3)
  let minX := min (min c0.1 c1.1) (min c2.1 c3.1)
  let maxX := max (max c0.1 c1.1) (max c2.1 c3.1)
  let minY := min (min c0.2 c1.2) (min c2.2 c3.2)
  let maxY := max (max c0.2 c1.2) (max c2.2 c3.2)
  ⟨minX, minY, maxX - minX, maxY - minY⟩

/-- Under an axis-aligned scaling-and-translation matrix (`a₂ = 0`, `a₄ = 0`, `a₁ ≥ 0`, `a₅ ≥ 0`),
`transformBoxOppositeCorners M b` equals the exact image `M.toAffineMap '' b.toSet` and scales
area by `a₁ * a₅` (`main.tex:509`). -/
theorem transformBoxOppositeCorners_axisAligned_toSet {M : AffineMatrix2D}
    (ha₂ : M.a₂ = 0) (ha₄ : M.a₄ = 0) (ha₁ : 0 ≤ M.a₁) (ha₅ : 0 ≤ M.a₅)
    {b : Box2D} (hb : b.NonnegDims) :
    (transformBoxOppositeCorners M b).toSet = M.toAffineMap '' b.toSet ∧
      (transformBoxOppositeCorners M b).area = M.a₁ * M.a₅ * b.area := by
  rw [Box2D.nonnegDims_iff] at hb
  have hxle : (M.apply b.lowerLeft).1 ≤ (M.apply b.upperRight).1 := by
    simp only [AffineMatrix2D.apply_eq, Box2D.lowerLeft_eq, Box2D.upperRight_eq, ha₂, zero_mul,
      add_zero]
    nlinarith
  have hyle : (M.apply b.lowerLeft).2 ≤ (M.apply b.upperRight).2 := by
    simp only [AffineMatrix2D.apply_eq, Box2D.lowerLeft_eq, Box2D.upperRight_eq, ha₄, zero_mul,
      zero_add]
    nlinarith
  constructor
  · rw [transformBoxOppositeCorners, Box2D.toSet_ofOppositeCorners, min_eq_left hxle,
      max_eq_right hxle, min_eq_left hyle, max_eq_right hyle]
    ext q
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_image, AffineMatrix2D.toAffineMap_apply,
      AffineMatrix2D.apply_eq, Box2D.lowerLeft_eq, Box2D.upperRight_eq, ha₂, ha₄, zero_mul,
      add_zero, zero_add]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      by_cases h1 : M.a₁ = 0
      · by_cases h5 : M.a₅ = 0
        · refine ⟨(b.x, b.y), ?_, ?_⟩
          · rw [Box2D.mem_toSet_iff]; exact ⟨le_refl _, by linarith, le_refl _, by linarith⟩
          · ext <;> simp [h1, h5] at hx1 hx2 hy1 hy2 ⊢ <;> linarith
        · have h5pos : 0 < M.a₅ := lt_of_le_of_ne ha₅ (Ne.symm h5)
          refine ⟨(b.x, (q.2 - M.a₆) / M.a₅), ?_, ?_⟩
          · rw [Box2D.mem_toSet_iff]
            refine ⟨le_refl _, by linarith, ?_, ?_⟩
            · rw [le_div_iff₀ h5pos]; linarith
            · rw [div_le_iff₀ h5pos]; linarith
          · ext
            · simp [h1] at hx1 hx2 ⊢; linarith
            · dsimp; field_simp [ne_of_gt h5pos]; ring
      · have h1pos : 0 < M.a₁ := lt_of_le_of_ne ha₁ (Ne.symm h1)
        by_cases h5 : M.a₅ = 0
        · refine ⟨((q.1 - M.a₃) / M.a₁, b.y), ?_, ?_⟩
          · rw [Box2D.mem_toSet_iff]
            refine ⟨?_, ?_, le_refl _, by linarith⟩
            · rw [le_div_iff₀ h1pos]; linarith
            · rw [div_le_iff₀ h1pos]; linarith
          · ext
            · dsimp; field_simp [ne_of_gt h1pos]; ring
            · simp [h5] at hy1 hy2 ⊢; linarith
        · have h5pos : 0 < M.a₅ := lt_of_le_of_ne ha₅ (Ne.symm h5)
          refine ⟨((q.1 - M.a₃) / M.a₁, (q.2 - M.a₆) / M.a₅), ?_, ?_⟩
          · rw [Box2D.mem_toSet_iff]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [le_div_iff₀ h1pos]; linarith
            · rw [div_le_iff₀ h1pos]; linarith
            · rw [le_div_iff₀ h5pos]; linarith
            · rw [div_le_iff₀ h5pos]; linarith
          · ext
            · dsimp; field_simp [ne_of_gt h1pos]; ring
            · dsimp; field_simp [ne_of_gt h5pos]; ring
    · rintro ⟨p, hp, rfl⟩
      rw [Box2D.mem_toSet_iff] at hp
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rw [transformBoxOppositeCorners, Box2D.area_eq_mul, Box2D.ofOppositeCorners_w,
      Box2D.ofOppositeCorners_h, abs_of_nonneg (sub_nonneg.mpr hxle),
      abs_of_nonneg (sub_nonneg.mpr hyle), Box2D.area_eq_mul]
    simp only [AffineMatrix2D.apply_eq, Box2D.lowerLeft_eq, Box2D.upperRight_eq, ha₂, ha₄,
      zero_mul, add_zero, zero_add]
    ring

/-- The identity affine transformation preserves every box with nonnegative dimensions. -/
theorem transformBoxOppositeCorners_id {b : Box2D} (hb : b.NonnegDims) :
    transformBoxOppositeCorners AffineMatrix2D.id b = b := by
  rw [Box2D.nonnegDims_iff] at hb
  ext <;> simp [transformBoxOppositeCorners, hb.1, hb.2]

private lemma affine_coord_bounds_on_box (c₁ c₂ c₃ : ℝ) {b : Box2D} {p : ℝ × ℝ}
    (hp : p ∈ b.toSet) :
    let f : ℝ × ℝ → ℝ := fun q ↦ c₁ * q.1 + c₂ * q.2 + c₃
    min (min (f (b.corners 0)) (f (b.corners 1)))
        (min (f (b.corners 2)) (f (b.corners 3))) ≤ f p ∧
      f p ≤ max (max (f (b.corners 0)) (f (b.corners 1)))
        (max (f (b.corners 2)) (f (b.corners 3))) := by
  rw [Box2D.mem_toSet_iff] at hp
  simp only [Box2D.corners_zero, Box2D.corners_one, Box2D.corners_two, Box2D.corners_three]
  constructor
  · rcases le_or_gt 0 c₁ with h1 | h1 <;> rcases le_or_gt 0 c₂ with h2 | h2
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by nlinarith)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by nlinarith)
    · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by nlinarith)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (by nlinarith)
  · rcases le_or_gt 0 c₁ with h1 | h1 <;> rcases le_or_gt 0 c₂ with h2 | h2
    · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- For ANY affine matrix `M` (including rotations and shears) and any box `b`,
`transformBoxBoundingBox M b` contains the entire affine image
`M.toAffineMap '' b.toSet`. -/
theorem transformBoxBoundingBox_contains_image (M : AffineMatrix2D) (b : Box2D) :
    M.toAffineMap '' b.toSet ⊆ (transformBoxBoundingBox M b).toSet := by
  rintro _ ⟨p, hp, rfl⟩
  rw [Box2D.mem_toSet_iff]
  dsimp only [transformBoxBoundingBox]
  have hx := affine_coord_bounds_on_box M.a₁ M.a₂ M.a₃ hp
  have hy := affine_coord_bounds_on_box M.a₄ M.a₅ M.a₆ hp
  simp only [AffineMatrix2D.toAffineMap_apply, AffineMatrix2D.apply_eq] at hx hy ⊢
  refine ⟨hx.1, ?_, hy.1, ?_⟩ <;> linarith [hx.2, hy.2]

/-- Counterclockwise `45°` rotation matrix (`cos(π/4) = sin(π/4) = √2/2`). -/
noncomputable def rotation45 : AffineMatrix2D :=
  ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0, Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0⟩

/-- Counterclockwise `90°` rotation matrix `(x, y) ↦ (-y, x)`. -/
def rotation90 : AffineMatrix2D :=
  ⟨0, -1, 0, 1, 0, 0⟩

/-- Geometric note on Section 3.1 (`main.tex:509`): applying a `45°` rotation only to the two
opposite corners `(0, 0)` and `(1, 1)` of `Box2D.unitSquare` maps both onto the vertical axis
`x = 0`, yielding a zero-width box that does not contain the rotated corner `rotation45(1, 0)`
(even though `(1, 0) ∈ Box2D.unitSquare.toSet`). -/
theorem rotation45_oppositeCorners_misses_corner :
    (transformBoxOppositeCorners rotation45 Box2D.unitSquare).w = 0 ∧
      (1, 0) ∈ Box2D.unitSquare.toSet ∧
      rotation45.apply (1, 0) ∉
        (transformBoxOppositeCorners rotation45 Box2D.unitSquare).toSet := by
  have hll : rotation45.apply Box2D.unitSquare.lowerLeft = (0, 0) := by
    ext <;> simp [rotation45, AffineMatrix2D.apply_eq]
  have hur : rotation45.apply Box2D.unitSquare.upperRight = (0, Real.sqrt 2) := by
    ext <;> simp [rotation45, AffineMatrix2D.apply_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [transformBoxOppositeCorners, Box2D.ofOppositeCorners_w, hll, hur]
    norm_num
  · rw [Box2D.mem_toSet_iff]
    norm_num
  · rw [transformBoxOppositeCorners, Box2D.toSet_ofOppositeCorners, hll, hur]
    simp only [Set.mem_prod, Set.mem_Icc, min_self, max_self, not_and]
    intro hx
    have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    have hxval : (rotation45.apply (1, 0)).1 = Real.sqrt 2 / 2 := by
      simp [rotation45, AffineMatrix2D.apply_eq]
    linarith [hx.2]

/-- Geometric note on Section 3.1 (`main.tex:509`): under a `90°` rotation of `Box2D.unitSquare`,
the transformed upper-right corner `(-1, 1)` has strictly smaller `x`-coordinate than the
transformed lower-left corner `(0, 0)`, so `min`/`max` normalization is necessary to keep box
widths nonnegative. -/
theorem rotation90_upperRight_x_lt_lowerLeft :
    (rotation90.apply Box2D.unitSquare.upperRight).1 <
      (rotation90.apply Box2D.unitSquare.lowerLeft).1 := by
  simp [rotation90, AffineMatrix2D.apply_eq]

/-! ### Section 3.2: Compound Datasets -/

/-- Apply an affine box transformation to every rectangle in a dataset (`main.tex:284, 509`). -/
def transformDataset (M : AffineMatrix2D) (bs : List Box2D) : List Box2D :=
  bs.map (transformBoxOppositeCorners M)

/-- Combiner merging multiple simple datasets into a compound dataset (`main.tex:288, 535`). -/
def combineDatasets (ds : List (List Box2D)) : List Box2D :=
  ds.flatten

/-- Combining two datasets preserves total cardinality additively. -/
theorem combineDatasets_pair_length (d₁ d₂ : List Box2D) :
    (combineDatasets [d₁, d₂]).length = d₁.length + d₂.length := by
  simp [combineDatasets]

/-- Combining datasets distributes over list concatenation of dataset families. -/
theorem combineDatasets_append (ds₁ ds₂ : List (List Box2D)) :
    combineDatasets (ds₁ ++ ds₂) = combineDatasets ds₁ ++ combineDatasets ds₂ := by
  simp [combineDatasets]

/-- Affine dataset transformation distributes over dataset compounding (`main.tex:505-536`). -/
theorem transformDataset_combine (M : AffineMatrix2D) (ds : List (List Box2D)) :
    transformDataset M (combineDatasets ds) =
      combineDatasets (ds.map (transformDataset M)) := by
  rw [transformDataset, combineDatasets, combineDatasets, List.map_flatten]
  rfl

/-- Total requested cardinality of a compound dataset descriptor (`main.tex:288, 535`). -/
def compoundTotalCard (desc : CompoundDatasetDescriptor) : ℕ :=
  (desc.map SimpleDatasetDescriptor.card).sum

/-- Descriptor concatenation adds total cardinalities (`main.tex:288`). -/
theorem compoundTotalCard_append (d₁ d₂ : CompoundDatasetDescriptor) :
    compoundTotalCard (d₁ ++ d₂) = compoundTotalCard d₁ + compoundTotalCard d₂ := by
  simp [compoundTotalCard]

/-! ### Section 3.3 & Table 1: Sample Dataset Identifiers (`main.tex:548-569`) -/

/-- Table 1 Row 1: Uniform dataset descriptor (`main.tex:554`). -/
noncomputable def tableUniform : SimpleDatasetDescriptor :=
  ⟨1000, 2, .uniform (2 / 100) (2 / 100), AffineMatrix2D.id⟩

/-- Table 1 Row 2: Diagonal dataset descriptor (`main.tex:555`). -/
noncomputable def tableDiagonal : SimpleDatasetDescriptor :=
  ⟨1000, 2, .diagonal (1 / 100) (1 / 100) (2 / 10) (1 / 10), AffineMatrix2D.id⟩

/-- Table 1 Row 3: Gaussian dataset descriptor (`main.tex:556`). -/
noncomputable def tableGaussian : SimpleDatasetDescriptor :=
  ⟨2000, 2, .gaussian (1 / 10) (1 / 10), AffineMatrix2D.id⟩

/-- Table 1 Row 4: Sierpinski dataset descriptor (`main.tex:557`). -/
noncomputable def tableSierpinski : SimpleDatasetDescriptor :=
  ⟨1000, 2, .sierpinski (1 / 100) (1 / 100), AffineMatrix2D.id⟩

/-- Table 1 Row 5: Bit dataset descriptor (`main.tex:558`). -/
noncomputable def tableBit : SimpleDatasetDescriptor :=
  ⟨5000, 2, .bit (1 / 100) (1 / 100) (3 / 10) 10, AffineMatrix2D.id⟩

/-- Table 1 Row 6: Parcel dataset descriptor (`main.tex:559`). -/
noncomputable def tableParcel : SimpleDatasetDescriptor :=
  ⟨1000, 2, .parcel (2 / 10) (2 / 10), AffineMatrix2D.id⟩

/-- The six sample dataset descriptors from Table 1 (`tab:datasets`, `main.tex:548-564`). -/
noncomputable def tableDatasets : CompoundDatasetDescriptor :=
  [tableUniform, tableDiagonal, tableGaussian, tableSierpinski, tableBit, tableParcel]

/-- All six sample dataset descriptors in Table 1 (`main.tex:554-559`) satisfy `Valid2D`, use
the identity affine matrix, and sum to total cardinality `11000`. -/
theorem tableDatasets_valid2D :
    (∀ d ∈ tableDatasets, d.Valid2D ∧ d.affine = AffineMatrix2D.id) ∧
      compoundTotalCard tableDatasets = 11000 := by
  refine ⟨?_, ?_⟩
  · intro d hd
    simp only [tableDatasets, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(SimpleDatasetDescriptor.valid2D_iff _).mpr ⟨rfl, ?_⟩, rfl⟩
      dsimp only [tableUniform]; rw [SpecificParams.valid_uniform_iff]; norm_num
    · refine ⟨(SimpleDatasetDescriptor.valid2D_iff _).mpr ⟨rfl, ?_⟩, rfl⟩
      dsimp only [tableDiagonal]; rw [SpecificParams.valid_diagonal_iff]; norm_num
    · refine ⟨(SimpleDatasetDescriptor.valid2D_iff _).mpr ⟨rfl, ?_⟩, rfl⟩
      dsimp only [tableGaussian]; rw [SpecificParams.valid_gaussian_iff]; norm_num
    · refine ⟨(SimpleDatasetDescriptor.valid2D_iff _).mpr ⟨rfl, ?_⟩, rfl⟩
      dsimp only [tableSierpinski]; rw [SpecificParams.valid_sierpinski_iff]; norm_num
    · refine ⟨(SimpleDatasetDescriptor.valid2D_iff _).mpr ⟨rfl, ?_⟩, rfl⟩
      dsimp only [tableBit]; rw [SpecificParams.valid_bit_iff]; norm_num
    · refine ⟨(SimpleDatasetDescriptor.valid2D_iff _).mpr ⟨rfl, ?_⟩, rfl⟩
      dsimp only [tableParcel]; rw [SpecificParams.valid_parcel_iff]; norm_num
  · simp [compoundTotalCard, tableDatasets, tableUniform, tableDiagonal, tableGaussian,
      tableSierpinski, tableBit, tableParcel]

/-- Compound dataset descriptor example combining two Gaussian distributions and one Diagonal
distribution (`figure.compound_distribution`, `main.tex:539-544`). -/
noncomputable def compoundExampleDescriptor : CompoundDatasetDescriptor :=
  [tableGaussian,
   ⟨1500, 2, .gaussian (5 / 100) (5 / 100), ⟨1, 0, 1, 0, 1, 0⟩⟩,
   tableDiagonal]

/-- Non-vacuity witness: `compoundExampleDescriptor` consists of three valid 2D descriptors
with total cardinality `4500`. -/
theorem nonvacuity_compoundExample :
    (∀ d ∈ compoundExampleDescriptor, d.Valid2D) ∧
      compoundTotalCard compoundExampleDescriptor = 4500 := by
  refine ⟨?_, ?_⟩
  · intro d hd
    simp only [compoundExampleDescriptor, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact (SimpleDatasetDescriptor.valid2D_iff _).mpr
        ⟨rfl, by dsimp only [tableGaussian]; rw [SpecificParams.valid_gaussian_iff]; norm_num⟩
    · exact (SimpleDatasetDescriptor.valid2D_iff _).mpr
        ⟨rfl, by rw [SpecificParams.valid_gaussian_iff]; norm_num⟩
    · exact (SimpleDatasetDescriptor.valid2D_iff _).mpr
        ⟨rfl, by dsimp only [tableDiagonal]; rw [SpecificParams.valid_diagonal_iff]; norm_num⟩
  · simp [compoundTotalCard, compoundExampleDescriptor, tableGaussian, tableDiagonal]

/-- Non-vacuity witness: Algorithm 4 (`parcelTiling`) produces a concrete 4-box exact tiling of
`[0, 1]^2` with `r = 1/4` and constant draw `u = 1/2`. -/
theorem nonvacuity_parcel_four_boxes :
    let bs := parcelTiling 4 (1 / 4) (fun _ ↦ 1 / 2)
    bs.length = 4 ∧ IsUnitSquareTiling bs := by
  exact ⟨parcelTiling_length (by omega) (1 / 4) (fun _ ↦ 1 / 2),
    parcelTiling_isUnitSquareTiling 4 (by norm_num) (by norm_num)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩)⟩

end Papers.arxiv_2107_08297
