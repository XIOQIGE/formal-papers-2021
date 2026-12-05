module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, Josef Tkadlec, "Piercing
   All Translates of a Set of Axis-Parallel Rectangles", arXiv:2106.07459,
   https://arxiv.org/abs/2106.07459. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piercing All Translates of Axis-Parallel Rectangles: Core Definitions

Core definitions and basic API for the formalization of *Piercing All Translates of a Set of
Axis-Parallel Rectangles* (`arXiv:2106.07459`) by Adrian Dumitrescu and Josef Tkadlec.

## Main definitions

- `Papers.arxiv_2106_07459.Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2106_07459.AxisRect`: an axis-parallel rectangle with positive width and height.
- `Papers.arxiv_2106_07459.IsPiercing`: Definition 1 (`main.tex:248-252`), `F`-piercing sets.
- `Papers.arxiv_2106_07459.density`, `upperDensity`, `lowerDensity`: Definition 2
  (`main.tex:254-267`), density over a domain and asymptotic upper/lower densities over disks.
- `Papers.arxiv_2106_07459.IsLattice`, `piercingDensity`, `latticePiercingDensity`: Definition 3
  (`main.tex:269-280`), translative piercing density `π_T(F)` and lattice piercing density `π_L(F)`.
- `Papers.arxiv_2106_07459.pairPiercingDensity`, `pairLatticePiercingDensity`,
  `pairPiercingArea`, `pairLatticePiercingArea`: normalized two-rectangle shorthands
  (`main.tex:294-309`).
- `Papers.arxiv_2106_07459.LatticeBasis`: an explicit basis `(u, v)` of a full-rank 2D lattice.
-/

public section

open scoped ENNReal Pointwise Topology
open MeasureTheory Filter

namespace Papers.arxiv_2106_07459

/-- The Euclidean plane `ℝ²` equipped with its standard Euclidean inner product and Lebesgue
measure. -/
public abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in the Euclidean plane from its Cartesian coordinates `(x, y)`. -/
public noncomputable def pt (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
public theorem pt_zero (x y : ℝ) : pt x y 0 = x := by
  simp [pt]

@[simp]
public theorem pt_one (x y : ℝ) : pt x y 1 = y := by
  simp [pt]

public theorem pt_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp]
public theorem pt_eta (p : Plane) : pt (p 0) (p 1) = p :=
  pt_ext (pt_zero _ _) (pt_one _ _)

@[simp]
public theorem pt_add (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ + pt x₂ y₂ = pt (x₁ + x₂) (y₁ + y₂) := by
  apply pt_ext <;> simp

@[simp]
public theorem pt_sub (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ - pt x₂ y₂ = pt (x₁ - x₂) (y₁ - y₂) := by
  apply pt_ext <;> simp

@[simp]
public theorem pt_neg (x y : ℝ) : -pt x y = pt (-x) (-y) := by
  apply pt_ext <;> simp

@[simp]
public theorem pt_smul (c x y : ℝ) : c • pt x y = pt (c * x) (c * y) := by
  apply pt_ext <;> simp

@[simp]
public theorem pt_zsmul (k : ℤ) (x y : ℝ) : k • pt x y = pt (k * x) (k * y) := by
  apply pt_ext <;> simp

@[simp]
public theorem pt_zero_zero : pt 0 0 = 0 := by
  apply pt_ext <;> simp

public theorem norm_pt_sq (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

public theorem norm_pt_le (x y : ℝ) : ‖pt x y‖ ≤ |x| + |y| := by
  have hsq : ‖pt x y‖ ^ 2 ≤ (|x| + |y|) ^ 2 := by
    rw [norm_pt_sq]
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
  have h0 : 0 ≤ |x| + |y| := add_nonneg (abs_nonneg x) (abs_nonneg y)
  nlinarith [norm_nonneg (pt x y)]

/-- Closed disk `D_r` of radius `r` centered at the origin in `ℝ²`. -/
public noncomputable def disk (r : ℝ) : Set Plane :=
  Metric.closedBall (0 : Plane) r

public theorem disk_eq_closedBall (r : ℝ) : disk r = Metric.closedBall (0 : Plane) r := by rfl

public theorem disk_isBounded (r : ℝ) : Bornology.IsBounded (disk r) :=
  Metric.isBounded_closedBall

public theorem disk_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : disk r₁ ⊆ disk r₂ :=
  Metric.closedBall_subset_closedBall h

public theorem mem_disk_iff {r : ℝ} {p : Plane} : p ∈ disk r ↔ ‖p‖ ≤ r := by
  simp [disk, Metric.mem_closedBall, dist_zero_right]

public theorem disk_measurableSet (r : ℝ) : MeasurableSet (disk r) :=
  Metric.isClosed_closedBall.measurableSet

public theorem disk_isCompact (r : ℝ) : IsCompact (disk r) :=
  isCompact_closedBall (0 : Plane) r

public theorem volume_disk (r : ℝ) :
    volume (disk r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
  simp [disk, EuclideanSpace.volume_closedBall_fin_two]

public theorem volume_disk_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    volume (disk r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [volume_disk, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

public theorem volume_disk_pos {r : ℝ} (hr : 0 < r) : 0 < volume (disk r) := by
  rw [volume_disk_of_nonneg hr.le]
  exact ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hr))

public theorem volume_disk_ne_top (r : ℝ) : volume (disk r) ≠ ⊤ := by
  rw [volume_disk]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- The closed axis-parallel rectangle `[0, w] × [0, h]` in `ℝ²`. -/
public def axisRectSet (w h : ℝ) : Set Plane :=
  {p : Plane | p 0 ∈ Set.Icc 0 w ∧ p 1 ∈ Set.Icc 0 h}

public theorem mem_axisRectSet_iff {w h : ℝ} {p : Plane} :
    p ∈ axisRectSet w h ↔ (0 ≤ p 0 ∧ p 0 ≤ w) ∧ (0 ≤ p 1 ∧ p 1 ≤ h) := by
  simp [axisRectSet, Set.mem_Icc]

public theorem mem_vadd_axisRectSet_iff {w h : ℝ} {x p : Plane} :
    p ∈ x +ᵥ axisRectSet w h ↔
      (x 0 ≤ p 0 ∧ p 0 ≤ x 0 + w) ∧ (x 1 ≤ p 1 ∧ p 1 ≤ x 1 + h) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_axisRectSet_iff] at hq
    simp only [vadd_eq_add, PiLp.add_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro hp
    refine ⟨p - x, ?_, by simp⟩
    rw [mem_axisRectSet_iff]
    simp only [PiLp.sub_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

public theorem axisRectSet_eq_preimage_Icc (w h : ℝ) :
    axisRectSet w h =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Set.Icc ![0, 0] ![w, h] := by
  ext p
  simp only [mem_axisRectSet_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
  change ((0 ≤ p 0 ∧ p 0 ≤ w) ∧ 0 ≤ p 1 ∧ p 1 ≤ h) ↔
    ((0 ≤ p 0 ∧ 0 ≤ p 1) ∧ p 0 ≤ w ∧ p 1 ≤ h)
  tauto

public theorem volume_axisRectSet {w h : ℝ} (hw : 0 ≤ w) :
    volume (axisRectSet w h) = ENNReal.ofReal (w * h) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)
  rw [axisRectSet_eq_preimage_Icc, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
  rw [Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  rw [← ENNReal.ofReal_mul hw]

public theorem axisRectSet_measurableSet (w h : ℝ) : MeasurableSet (axisRectSet w h) := by
  rw [axisRectSet_eq_preimage_Icc]
  exact measurableSet_Icc.preimage (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable

public theorem axisRectSet_isCompact (w h : ℝ) : IsCompact (axisRectSet w h) := by
  have h_eq : axisRectSet w h =
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹' Set.Icc ![0, 0] ![w, h] := by
    ext p
    simp only [mem_axisRectSet_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
    change ((0 ≤ p 0 ∧ p 0 ≤ w) ∧ 0 ≤ p 1 ∧ p 1 ≤ h) ↔
      ((0 ≤ p 0 ∧ 0 ≤ p 1) ∧ p 0 ≤ w ∧ p 1 ≤ h)
    tauto
  rw [h_eq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
    isCompact_Icc

/-- An axis-parallel rectangle parameterized by its positive width and height. -/
@[ext]
public structure AxisRect where
  /-- Width of the axis-parallel rectangle. -/
  width : ℝ
  /-- Height of the axis-parallel rectangle. -/
  height : ℝ
  /-- Positivity of the width. -/
  width_pos : 0 < width
  /-- Positivity of the height. -/
  height_pos : 0 < height

/-- The underlying closed rectangle `[0, R.width] × [0, R.height]` in `ℝ²`. -/
public def AxisRect.toSet (R : AxisRect) : Set Plane :=
  axisRectSet R.width R.height

public theorem AxisRect.toSet_eq (R : AxisRect) :
    R.toSet = axisRectSet R.width R.height := by rfl

/-- Area `R.width * R.height` of an axis-parallel rectangle. -/
public def AxisRect.area (R : AxisRect) : ℝ :=
  R.width * R.height

public theorem AxisRect.area_eq (R : AxisRect) :
    R.area = R.width * R.height := by rfl

public theorem AxisRect.area_pos (R : AxisRect) : 0 < R.area :=
  mul_pos R.width_pos R.height_pos

public theorem AxisRect.volume_toSet (R : AxisRect) :
    volume R.toSet = ENNReal.ofReal R.area :=
  volume_axisRectSet R.width_pos.le

/-- Definition 1 (`main.tex:248-252`): a point set `P ⊂ ℝ²` is `F`-piercing if it intersects every
translate `x + S` of every shape `S ∈ F`. -/
public def IsPiercing (F : Set (Set Plane)) (P : Set Plane) : Prop :=
  ∀ S ∈ F, ∀ x : Plane, ∃ p ∈ P, p ∈ x +ᵥ S

public theorem isPiercing_iff {F : Set (Set Plane)} {P : Set Plane} :
    IsPiercing F P ↔ ∀ S ∈ F, ∀ x : Plane, ∃ p ∈ P, p ∈ x +ᵥ S := Iff.rfl

/-- Covering predicate from Section 1 (`main.tex:180-181`): translates `{p + S | p ∈ P}` cover `ℝ²`.
-/
public def IsCovering (S : Set Plane) (P : Set Plane) : Prop :=
  ∀ x : Plane, ∃ p ∈ P, x ∈ p +ᵥ S

/-- Single-shape covering–piercing duality (`main.tex:181-186`): `P` covers `ℝ²` by translates of
`S` if and only if `P` pierces all translates of `-S`. -/
public theorem isCovering_iff_isPiercing_neg (S P : Set Plane) :
    IsCovering S P ↔ IsPiercing {-S} P := by
  constructor
  · intro hcov T hT x
    rw [Set.mem_singleton_iff.mp hT]
    obtain ⟨p, hpP, hx⟩ := hcov x
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨p, hpP, -s, Set.neg_mem_neg.mpr hs, ?_⟩
    simp [vadd_eq_add]
  · intro hpierce x
    obtain ⟨p, hpP, hp⟩ := hpierce (-S) (Set.mem_singleton _) x
    obtain ⟨t, ht, hEq⟩ := hp
    refine ⟨p, hpP, -t, by simpa using ht, ?_⟩
    have hEq' : x + t = p := by simpa [vadd_eq_add] using hEq
    change p + -t = x
    rw [← hEq']
    abel

public theorem IsPiercing.mono_family {F₁ F₂ : Set (Set Plane)} {P : Set Plane}
    (hF : F₁ ⊆ F₂) (hP : IsPiercing F₂ P) : IsPiercing F₁ P :=
  fun S hS ↦ hP S (hF hS)

public theorem IsPiercing.mono_points {F : Set (Set Plane)} {P Q : Set Plane}
    (hPQ : P ⊆ Q) (hP : IsPiercing F P) : IsPiercing F Q := by
  intro S hS x
  obtain ⟨p, hpP, hp⟩ := hP S hS x
  exact ⟨p, hPQ hpP, hp⟩

/-- Definition 2 (`main.tex:254-257`): the density `δ(P, D) = |P ∩ D| / Area(D)` of a point set `P`
over a domain `D`, valued in `ℝ≥0∞` so that infinite intersections `P ∩ D` carry density `∞`. -/
public noncomputable def density (P D : Set Plane) : ℝ≥0∞ :=
  (P ∩ D).encard.toENNReal / volume D

public theorem density_eq_encard_div (P D : Set Plane) :
    density P D = (P ∩ D).encard.toENNReal / volume D := by rfl

/-- Definition 2 (`main.tex:259-266`): asymptotic upper density `limsup_{r → ∞} δ(P, D_r)`. -/
public noncomputable def upperDensity (P : Set Plane) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ density P (disk r)) Filter.atTop

public theorem upperDensity_eq_limsup (P : Set Plane) :
    upperDensity P = Filter.limsup (fun r : ℝ ↦ density P (disk r)) Filter.atTop := by rfl

/-- Definition 2 (`main.tex:259-266`): asymptotic lower density `liminf_{r → ∞} δ(P, D_r)`. -/
public noncomputable def lowerDensity (P : Set Plane) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ density P (disk r)) Filter.atTop

public theorem lowerDensity_eq_liminf (P : Set Plane) :
    lowerDensity P = Filter.liminf (fun r : ℝ ↦ density P (disk r)) Filter.atTop := by rfl

public theorem lowerDensity_le_upperDensity (P : Set Plane) :
    lowerDensity P ≤ upperDensity P :=
  Filter.liminf_le_limsup

public theorem lowerDensity_eq_of_tendsto {P : Set Plane} {c : ℝ≥0∞}
    (h : Tendsto (fun r : ℝ ↦ density P (disk r)) atTop (𝓝 c)) :
    lowerDensity P = c :=
  h.liminf_eq

public theorem upperDensity_eq_of_tendsto {P : Set Plane} {c : ℝ≥0∞}
    (h : Tendsto (fun r : ℝ ↦ density P (disk r)) atTop (𝓝 c)) :
    upperDensity P = c :=
  h.limsup_eq

public theorem density_neg (P : Set Plane) (r : ℝ) :
    density (-P) (disk r) = density P (disk r) := by
  have hdisk : -(disk r) = disk r := by
    ext p
    simp [mem_disk_iff]
  have hEq : (-P) ∩ disk r = Neg.neg '' (P ∩ disk r) := by
    rw [Set.image_neg_eq_neg, Set.inter_neg, hdisk]
  simp only [density, hEq, neg_injective.encard_image]

public theorem lowerDensity_neg (P : Set Plane) : lowerDensity (-P) = lowerDensity P := by
  simp [lowerDensity, density_neg]

public theorem upperDensity_neg (P : Set Plane) : upperDensity (-P) = upperDensity P := by
  simp [upperDensity, density_neg]

/-- A point set `P ⊂ ℝ²` is a full-rank lattice if it is the underlying set of a discrete
`ℤ`-lattice `L ≤ ℝ²` (`IsZLattice ℝ L`). -/
public def IsLattice (P : Set Plane) : Prop :=
  ∃ (L : Submodule ℤ Plane) (_ : DiscreteTopology L), IsZLattice ℝ L ∧ P = (L : Set Plane)

public theorem isLattice_iff {P : Set Plane} :
    IsLattice P ↔
      ∃ (L : Submodule ℤ Plane) (_ : DiscreteTopology L), IsZLattice ℝ L ∧ P = (L : Set Plane) :=
  Iff.rfl

/-- Definition 3 (`main.tex:269-275`): the translative piercing density `π_T(F)` of a family `F`. -/
public noncomputable def piercingDensity (F : Set (Set Plane)) : ℝ≥0∞ :=
  ⨅ (P : Set Plane) (_ : IsPiercing F P), lowerDensity P

public theorem piercingDensity_eq_iInf (F : Set (Set Plane)) :
    piercingDensity F = ⨅ (P : Set Plane) (_ : IsPiercing F P), lowerDensity P := by rfl

/-- Definition 3 (`main.tex:276-279`): the translative lattice piercing density `π_L(F)`. -/
public noncomputable def latticePiercingDensity (F : Set (Set Plane)) : ℝ≥0∞ :=
  ⨅ (P : Set Plane) (_ : IsLattice P ∧ IsPiercing F P), lowerDensity P

public theorem latticePiercingDensity_eq_iInf (F : Set (Set Plane)) :
    latticePiercingDensity F =
      ⨅ (P : Set Plane) (_ : IsLattice P ∧ IsPiercing F P), lowerDensity P := by rfl

public theorem piercingDensity_le_lowerDensity {F : Set (Set Plane)} {P : Set Plane}
    (hP : IsPiercing F P) : piercingDensity F ≤ lowerDensity P :=
  iInf₂_le P hP

public theorem latticePiercingDensity_le_lowerDensity {F : Set (Set Plane)} {P : Set Plane}
    (hL : IsLattice P) (hP : IsPiercing F P) : latticePiercingDensity F ≤ lowerDensity P :=
  iInf₂_le P ⟨hL, hP⟩

public theorem piercingDensity_le_latticePiercingDensity (F : Set (Set Plane)) :
    piercingDensity F ≤ latticePiercingDensity F :=
  le_iInf₂ fun _ hP ↦ piercingDensity_le_lowerDensity hP.2

public theorem piercingDensity_mono {F₁ F₂ : Set (Set Plane)} (hF : F₁ ⊆ F₂) :
    piercingDensity F₁ ≤ piercingDensity F₂ :=
  le_iInf₂ fun _ hP ↦ piercingDensity_le_lowerDensity (hP.mono_family hF)

public theorem latticePiercingDensity_mono {F₁ F₂ : Set (Set Plane)} (hF : F₁ ⊆ F₂) :
    latticePiercingDensity F₁ ≤ latticePiercingDensity F₂ :=
  le_iInf₂ fun _ hP ↦ latticePiercingDensity_le_lowerDensity hP.1 (hP.2.mono_family hF)

/-- Piercing density is invariant under centrally reflecting a shape (`main.tex:186`):
`π_T({-S}) = π_T({S})`. -/
public theorem piercingDensity_neg_singleton (S : Set Plane) :
    piercingDensity {-S} = piercingDensity {S} := by
  have hle : ∀ T : Set Plane, piercingDensity {-T} ≤ piercingDensity {T} := by
    intro T
    refine le_iInf₂ fun P hP ↦ ?_
    have hneg : IsPiercing {-T} (-P) := by
      intro U hU x
      rw [Set.mem_singleton_iff.mp hU]
      obtain ⟨p, hpP, hp⟩ := hP T (Set.mem_singleton _) (-x)
      obtain ⟨t, ht, hEq⟩ := hp
      refine ⟨-p, Set.neg_mem_neg.mpr hpP, -t, Set.neg_mem_neg.mpr ht, ?_⟩
      have hEq' : -x + t = p := by simpa [vadd_eq_add] using hEq
      change x + -t = -p
      rw [← hEq']
      abel
    calc
      piercingDensity {-T} ≤ lowerDensity (-P) := piercingDensity_le_lowerDensity hneg
      _ = lowerDensity P := lowerDensity_neg P
  exact le_antisymm (hle S) (by simpa [neg_neg] using hle (-S))

/-- Shorthand `π_T(w, h) := π_T({R_{w × 1}, R_{1 × h}})` (`main.tex:296`). -/
public noncomputable def pairPiercingDensity (w h : ℝ) : ℝ≥0∞ :=
  piercingDensity {axisRectSet w 1, axisRectSet 1 h}

public theorem pairPiercingDensity_eq (w h : ℝ) :
    pairPiercingDensity w h = piercingDensity {axisRectSet w 1, axisRectSet 1 h} := by rfl

/-- Shorthand `π_L(w, h) := π_L({R_{w × 1}, R_{1 × h}})` (`main.tex:297`). -/
public noncomputable def pairLatticePiercingDensity (w h : ℝ) : ℝ≥0∞ :=
  latticePiercingDensity {axisRectSet w 1, axisRectSet 1 h}

public theorem pairLatticePiercingDensity_eq (w h : ℝ) :
    pairLatticePiercingDensity w h =
      latticePiercingDensity {axisRectSet w 1, axisRectSet 1 h} := by rfl

/-- Reciprocal `A_T(w, h) := 1 / π_T(w, h)` (`main.tex:303`), the largest possible per-point area
of a `(w, h)`-piercing point set. -/
public noncomputable def pairPiercingArea (w h : ℝ) : ℝ≥0∞ :=
  (pairPiercingDensity w h)⁻¹

public theorem pairPiercingArea_eq (w h : ℝ) :
    pairPiercingArea w h = (pairPiercingDensity w h)⁻¹ := by rfl

/-- Reciprocal `A_L(w, h) := 1 / π_L(w, h)` (`main.tex:303`), the largest possible per-point area
of a `(w, h)`-piercing lattice. -/
public noncomputable def pairLatticePiercingArea (w h : ℝ) : ℝ≥0∞ :=
  (pairLatticePiercingDensity w h)⁻¹

public theorem pairLatticePiercingArea_eq (w h : ℝ) :
    pairLatticePiercingArea w h = (pairLatticePiercingDensity w h)⁻¹ := by rfl

public theorem pairLatticePiercingArea_le_pairPiercingArea (w h : ℝ) :
    pairLatticePiercingArea w h ≤ pairPiercingArea w h :=
  ENNReal.inv_le_inv.mpr (piercingDensity_le_latticePiercingDensity _)

/-- Symmetry of `(w, h)`-piercing density under swapping coordinates `(x, y) ↦ (y, x)`. -/
public noncomputable def swapPlane : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := pt (p 1) (p 0)
  invFun p := pt (p 1) (p 0)
  map_add' p q := by apply pt_ext <;> simp
  map_smul' c p := by apply pt_ext <;> simp
  left_inv p := by apply pt_ext <;> simp
  right_inv p := by apply pt_ext <;> simp
  norm_map' p := by
    change ‖pt (p 1) (p 0)‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pt_sq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, add_comm]

@[simp]
public theorem swapPlane_zero (p : Plane) : swapPlane p 0 = p 1 := by
  simp [swapPlane]

@[simp]
public theorem swapPlane_one (p : Plane) : swapPlane p 1 = p 0 := by
  simp [swapPlane]

@[simp]
public theorem swapPlane_swapPlane (p : Plane) : swapPlane (swapPlane p) = p := by
  apply pt_ext <;> simp

public theorem swapPlane_image_axisRectSet (w h : ℝ) :
    swapPlane '' axisRectSet w h = axisRectSet h w := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_axisRectSet_iff] at hq ⊢
    simpa using And.symm hq
  · intro hp
    refine ⟨swapPlane p, ?_, swapPlane_swapPlane p⟩
    rw [mem_axisRectSet_iff] at hp ⊢
    simpa using And.symm hp

public theorem density_image_swapPlane (P : Set Plane) (r : ℝ) :
    density (swapPlane '' P) (disk r) = density P (disk r) := by
  have hdisk : swapPlane '' (P ∩ disk r) = (swapPlane '' P) ∩ disk r := by
    ext p
    constructor
    · rintro ⟨q, ⟨hqP, hqD⟩, rfl⟩
      refine ⟨⟨q, hqP, rfl⟩, ?_⟩
      rw [mem_disk_iff] at hqD ⊢
      simpa using hqD
    · rintro ⟨⟨q, hqP, rfl⟩, hpD⟩
      refine ⟨q, ⟨hqP, ?_⟩, rfl⟩
      rw [mem_disk_iff] at hpD ⊢
      simpa using hpD
  simp only [density, ← hdisk, swapPlane.injective.encard_image]

public theorem lowerDensity_image_swapPlane (P : Set Plane) :
    lowerDensity (swapPlane '' P) = lowerDensity P := by
  simp [lowerDensity, density_image_swapPlane]

public theorem pairPiercingDensity_comm (w h : ℝ) :
    pairPiercingDensity w h = pairPiercingDensity h w := by
  have hle : ∀ a b : ℝ, pairPiercingDensity a b ≤ pairPiercingDensity b a := by
    intro a b
    refine le_iInf₂ fun P hP ↦ ?_
    have hswap : IsPiercing {axisRectSet a 1, axisRectSet 1 b} (swapPlane '' P) := by
      intro S hS x
      rcases hS with rfl | rfl
      · obtain ⟨p, hpP, hp⟩ := hP (axisRectSet 1 a) (by simp) (swapPlane x)
        refine ⟨swapPlane p, ⟨p, hpP, rfl⟩, ?_⟩
        rw [mem_vadd_axisRectSet_iff] at hp ⊢
        simpa using And.symm hp
      · obtain ⟨p, hpP, hp⟩ := hP (axisRectSet b 1) (by simp) (swapPlane x)
        refine ⟨swapPlane p, ⟨p, hpP, rfl⟩, ?_⟩
        rw [mem_vadd_axisRectSet_iff] at hp ⊢
        simpa using And.symm hp
    calc
      pairPiercingDensity a b ≤ lowerDensity (swapPlane '' P) :=
        piercingDensity_le_lowerDensity hswap
      _ = lowerDensity P := lowerDensity_image_swapPlane P
  exact le_antisymm (hle w h) (hle h w)

public theorem pairLatticePiercingDensity_comm (w h : ℝ) :
    pairLatticePiercingDensity w h = pairLatticePiercingDensity h w := by
  have hle : ∀ a b : ℝ, pairLatticePiercingDensity a b ≤ pairLatticePiercingDensity b a := by
    intro a b
    refine le_iInf₂ fun P ⟨hL, hP⟩ ↦ ?_
    obtain ⟨L, hD, hZ, rfl⟩ := hL
    have : DiscreteTopology L := hD
    let f : Plane ≃ₗ[ℝ] Plane := swapPlane.toLinearEquiv
    let L' : Submodule ℤ Plane := L.map (f.restrictScalars ℤ : Plane →ₗ[ℤ] Plane)
    have hL'_coe : (L' : Set Plane) = swapPlane '' (L : Set Plane) := by
      ext p; rfl
    have hD' : DiscreteTopology L' := by
      have hmem : ∀ y : L', swapPlane y ∈ L := fun y ↦ by
        rcases y.2 with ⟨x, hx, hxy⟩
        have hsw : swapPlane y = x := by
          rw [← hxy]
          exact swapPlane_swapPlane x
        exact hsw ▸ hx
      refine DiscreteTopology.of_continuous_injective
        (f := fun y : L' ↦ (⟨swapPlane y, hmem y⟩ : L))
        ((swapPlane.continuous.comp continuous_subtype_val).subtype_mk hmem) ?_
      intro y₁ y₂ hEq
      have hval : swapPlane (y₁ : Plane) = swapPlane (y₂ : Plane) :=
        congrArg Subtype.val hEq
      exact Subtype.ext (swapPlane.injective hval)
    have : DiscreteTopology L' := hD'
    have hZ' : IsZLattice ℝ L' := by
      constructor
      rw [hL'_coe]
      have hspan : Submodule.span ℝ (swapPlane '' (L : Set Plane)) =
          Submodule.map f.toLinearMap (Submodule.span ℝ (L : Set Plane)) := by
        rw [Submodule.map_span]
        rfl
      rw [hspan, hZ.span_top, Submodule.map_top, LinearEquiv.range]
    have hswapL : IsLattice (swapPlane '' (L : Set Plane)) := ⟨L', hD', hZ', hL'_coe.symm⟩
    have hswapP : IsPiercing {axisRectSet a 1, axisRectSet 1 b} (swapPlane '' (L : Set Plane)) := by
      intro S hS x
      rcases hS with rfl | rfl
      · obtain ⟨p, hpP, hp⟩ := hP (axisRectSet 1 a) (by simp) (swapPlane x)
        refine ⟨swapPlane p, ⟨p, hpP, rfl⟩, ?_⟩
        rw [mem_vadd_axisRectSet_iff] at hp ⊢
        simpa using And.symm hp
      · obtain ⟨p, hpP, hp⟩ := hP (axisRectSet b 1) (by simp) (swapPlane x)
        refine ⟨swapPlane p, ⟨p, hpP, rfl⟩, ?_⟩
        rw [mem_vadd_axisRectSet_iff] at hp ⊢
        simpa using And.symm hp
    calc
      pairLatticePiercingDensity a b ≤ lowerDensity (swapPlane '' (L : Set Plane)) :=
        latticePiercingDensity_le_lowerDensity hswapL hswapP
      _ = lowerDensity (L : Set Plane) := lowerDensity_image_swapPlane _
  exact le_antisymm (hle w h) (hle h w)

public theorem pairPiercingArea_comm (w h : ℝ) :
    pairPiercingArea w h = pairPiercingArea h w := by
  simp [pairPiercingArea, pairPiercingDensity_comm]

public theorem pairLatticePiercingArea_comm (w h : ℝ) :
    pairLatticePiercingArea w h = pairLatticePiercingArea h w := by
  simp [pairLatticePiercingArea, pairLatticePiercingDensity_comm]

/-- An explicit basis `(u, v)` of a full-rank 2D lattice `ℤ u + ℤ v ⊂ ℝ²`. -/
@[ext]
public structure LatticeBasis where
  /-- First basis vector. -/
  u : Plane
  /-- Second basis vector. -/
  v : Plane
  /-- Non-vanishing determinant ensuring linear independence over `ℝ`. -/
  det_ne_zero : u 0 * v 1 - u 1 * v 0 ≠ 0

/-- Signed determinant `u_x v_y - u_y v_x` of a 2D lattice basis. -/
public def LatticeBasis.det (b : LatticeBasis) : ℝ :=
  b.u 0 * b.v 1 - b.u 1 * b.v 0

public theorem LatticeBasis.det_eq (b : LatticeBasis) :
    b.det = b.u 0 * b.v 1 - b.u 1 * b.v 0 := by rfl

/-- Area `|det(u, v)|` of the fundamental parallelogram of a 2D lattice basis. -/
public def LatticeBasis.area (b : LatticeBasis) : ℝ :=
  |b.det|

public theorem LatticeBasis.area_eq (b : LatticeBasis) : b.area = |b.det| := by rfl

public theorem LatticeBasis.area_pos (b : LatticeBasis) : 0 < b.area :=
  abs_pos.mpr b.det_ne_zero

/-- The linear equivalence `(Fin 2 → ℝ) ≃ₗ[ℝ] Plane` sending standard basis vectors to `b.u, b.v`.
-/
public noncomputable def LatticeBasis.toLinearEquiv (b : LatticeBasis) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] Plane where
  toFun c := c 0 • b.u + c 1 • b.v
  invFun p :=
    ![(p 0 * b.v 1 - p 1 * b.v 0) / b.det, (b.u 0 * p 1 - b.u 1 * p 0) / b.det]
  map_add' c₁ c₂ := by
    apply pt_ext <;> simp <;> ring
  map_smul' r c := by
    apply pt_ext <;> simp <;> ring
  left_inv c := by
    have hd : b.det ≠ 0 := b.det_ne_zero
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [div_eq_iff hd]
      simp only [LatticeBasis.det]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [div_eq_iff hd]
      simp only [LatticeBasis.det]
      ring
  right_inv p := by
    have hd : b.det ≠ 0 := b.det_ne_zero
    apply pt_ext
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      field_simp [hd]
      simp only [LatticeBasis.det]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      field_simp [hd]
      simp only [LatticeBasis.det]
      ring

/-- The `ℝ`-basis of `Plane` formed by `(b.u, b.v)`. -/
public noncomputable def LatticeBasis.toBasis (b : LatticeBasis) :
    Module.Basis (Fin 2) ℝ Plane :=
  (Pi.basisFun ℝ (Fin 2)).map b.toLinearEquiv

@[simp]
public theorem LatticeBasis.toBasis_zero (b : LatticeBasis) : b.toBasis 0 = b.u := by
  simp [LatticeBasis.toBasis, LatticeBasis.toLinearEquiv]

@[simp]
public theorem LatticeBasis.toBasis_one (b : LatticeBasis) : b.toBasis 1 = b.v := by
  simp [LatticeBasis.toBasis, LatticeBasis.toLinearEquiv]

/-- The `ℤ`-submodule `ℤ u + ℤ v ≤ ℝ²` generated by a `LatticeBasis`. -/
public noncomputable def LatticeBasis.toSubmodule (b : LatticeBasis) : Submodule ℤ Plane :=
  Submodule.span ℤ (Set.range b.toBasis)

public theorem LatticeBasis.isAddFundamentalDomain (b : LatticeBasis) :
    IsAddFundamentalDomain b.toSubmodule (ZSpan.fundamentalDomain b.toBasis) volume :=
  ZSpan.isAddFundamentalDomain b.toBasis volume

public instance LatticeBasis.instDiscreteTopology (b : LatticeBasis) :
    DiscreteTopology b.toSubmodule := by
  change DiscreteTopology (Submodule.span ℤ (Set.range b.toBasis))
  infer_instance

public instance LatticeBasis.instIsZLattice (b : LatticeBasis) :
    IsZLattice ℝ b.toSubmodule := by
  change IsZLattice ℝ (Submodule.span ℤ (Set.range b.toBasis))
  infer_instance

/-- The underlying point set `ℤ u + ℤ v ⊂ ℝ²` of a `LatticeBasis`. -/
public noncomputable def LatticeBasis.toSet (b : LatticeBasis) : Set Plane :=
  (b.toSubmodule : Set Plane)

public theorem LatticeBasis.toSet_eq (b : LatticeBasis) :
    b.toSet = (b.toSubmodule : Set Plane) := by rfl

public theorem LatticeBasis.mem_toSet_iff (b : LatticeBasis) (p : Plane) :
    p ∈ b.toSet ↔ ∃ m n : ℤ, m • b.u + n • b.v = p := by
  change p ∈ Submodule.span ℤ (Set.range b.toBasis) ↔ _
  rw [b.toBasis.mem_span_iff_repr_mem ℤ]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    refine ⟨m, n, ?_⟩
    have hsum := b.toBasis.sum_repr p
    rw [Fin.sum_univ_two, b.toBasis_zero, b.toBasis_one, ← hm, ← hn] at hsum
    simpa [Int.cast_smul_eq_zsmul] using hsum
  · rintro ⟨m, n, rfl⟩ i
    have hrepr : b.toBasis.repr (m • b.u + n • b.v) =
        (m : ℝ) • Finsupp.single (0 : Fin 2) 1 + (n : ℝ) • Finsupp.single (1 : Fin 2) 1 := by
      rw [← b.toBasis_zero, ← b.toBasis_one, ← Int.cast_smul_eq_zsmul ℝ,
        ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul, map_smul,
        b.toBasis.repr_self, b.toBasis.repr_self]
    rw [hrepr]
    fin_cases i
    · exact ⟨m, by simp⟩
    · exact ⟨n, by simp⟩

public theorem LatticeBasis.isLattice (b : LatticeBasis) : IsLattice b.toSet :=
  ⟨b.toSubmodule, b.instDiscreteTopology, b.instIsZLattice, rfl⟩

/-- Rescale a 2D lattice basis diagonally by `(α, β)` with `α, β ≠ 0`. -/
public noncomputable def LatticeBasis.scale (b : LatticeBasis) (α β : ℝ)
    (hα : α ≠ 0) (hβ : β ≠ 0) : LatticeBasis where
  u := pt (α * b.u 0) (β * b.u 1)
  v := pt (α * b.v 0) (β * b.v 1)
  det_ne_zero := by
    simp only [pt_zero, pt_one]
    have hfac : α * b.u 0 * (β * b.v 1) - β * b.u 1 * (α * b.v 0) =
        α * β * (b.u 0 * b.v 1 - b.u 1 * b.v 0) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero hα hβ) b.det_ne_zero

public theorem LatticeBasis.area_scale (b : LatticeBasis) (α β : ℝ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    (b.scale α β hα hβ).area = |α| * |β| * b.area := by
  simp only [LatticeBasis.area, LatticeBasis.det, LatticeBasis.scale, pt_zero, pt_one]
  have hfac : α * b.u 0 * (β * b.v 1) - β * b.u 1 * (α * b.v 0) =
      α * β * (b.u 0 * b.v 1 - b.u 1 * b.v 0) := by ring
  rw [hfac, abs_mul, abs_mul]

/-- The diagonal stretching linear map `(x, y) ↦ (α x, β y)` on `ℝ²`. -/
public noncomputable def diagScale (α β : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p := pt (α * p 0) (β * p 1)
  map_add' p q := by apply pt_ext <;> simp [mul_add]
  map_smul' c p := by apply pt_ext <;> simp [mul_left_comm]

@[simp]
public theorem diagScale_zero (α β : ℝ) (p : Plane) : diagScale α β p 0 = α * p 0 := by
  simp [diagScale]

@[simp]
public theorem diagScale_one (α β : ℝ) (p : Plane) : diagScale α β p 1 = β * p 1 := by
  simp [diagScale]

public theorem diagScale_comp (α₁ β₁ α₂ β₂ : ℝ) (p : Plane) :
    diagScale α₁ β₁ (diagScale α₂ β₂ p) = diagScale (α₁ * α₂) (β₁ * β₂) p := by
  apply pt_ext <;> simp [mul_assoc]

public theorem diagScale_image_axisRectSet {α β w h : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    diagScale α β '' axisRectSet w h = axisRectSet (α * w) (β * h) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_axisRectSet_iff] at hq ⊢
    simp only [diagScale_zero, diagScale_one]
    exact ⟨⟨mul_nonneg hα.le hq.1.1, mul_le_mul_of_nonneg_left hq.1.2 hα.le⟩,
      ⟨mul_nonneg hβ.le hq.2.1, mul_le_mul_of_nonneg_left hq.2.2 hβ.le⟩⟩
  · intro hp
    rw [mem_axisRectSet_iff] at hp
    refine ⟨pt (p 0 / α) (p 1 / β), ?_, ?_⟩
    · rw [mem_axisRectSet_iff]
      simp only [pt_zero, pt_one]
      exact ⟨⟨div_nonneg hp.1.1 hα.le, (div_le_iff₀ hα).mpr (by linarith)⟩,
        ⟨div_nonneg hp.2.1 hβ.le, (div_le_iff₀ hβ).mpr (by linarith)⟩⟩
    · apply pt_ext <;> simp [mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hβ.ne']

public theorem LatticeBasis.toSet_scale (b : LatticeBasis) (α β : ℝ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    (b.scale α β hα hβ).toSet = diagScale α β '' b.toSet := by
  ext p
  rw [mem_toSet_iff]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m • b.u + n • b.v, (b.mem_toSet_iff _).mpr ⟨m, n, rfl⟩, ?_⟩
    apply pt_ext <;> simp [LatticeBasis.scale, mul_left_comm]
  · rintro ⟨q, hq, rfl⟩
    rw [mem_toSet_iff] at hq
    obtain ⟨m, n, rfl⟩ := hq
    refine ⟨m, n, ?_⟩
    apply pt_ext <;> simp [LatticeBasis.scale, mul_left_comm]

end Papers.arxiv_2106_07459
