module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich, Martin S.
   Krejca, Louise Molitor, "The Flip Schelling Process on Random Geometric and Erd\"os-R\'enyi
   Graphs", arXiv:2102.09856, https://arxiv.org/abs/2102.09856. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Definitions for the Flip-Schelling-Process on Random Graphs

This module establishes the core definitions and foundational APIs for the Flip-Schelling-Process
(FSP) on finite simple graphs, random geometric graphs on the flat 2D unit torus, and
Erdős–Rényi random graphs.

## Main declarations

- `UnitTorus2`: the 2D flat unit torus `PiLp 2 (fun _ : Fin 2 ↦ UnitAddCircle)` with toroidal
  Euclidean distance.
- `unitTorus2Measure`: the normalized Haar (uniform) probability measure on `UnitTorus2`.
- `commonRegion`, `exclRegion`, `outerRegion`: the four geometric regions formed by two closed
  disks of radius `r` on `UnitTorus2`.
- `commonNeighborFinset`, `exclNeighborFinset`, `neitherNeighborFinset`: the common, exclusive,
  and outside vertex neighborhoods of two vertices in a finite `SimpleGraph`.
- `fspStep`, `fspMeasure`: the simultaneous-move one-shot Flip-Schelling-Process and its uniform
  probability measure over initial agent types and tie-breaking coins.
- `typeBalance`, `setDecisiveness`, `commonDecisiveness`, `exclDecisiveness`, `decisiveEvent`:
  the signed balance and decisiveness of vertex subsets.
- `monochromeEvent`, `monochromeEdgeCount`, `monochromeEdgeFraction`: post-FSP monochrome edges
  and monochrome edge fraction.
- `rggFspMeasure`, `erFspMeasure`: joint probability measures for random geometric graphs and
  Erdős–Rényi graphs paired with the FSP.

## Source correspondence

- `arxiv_random_schelling.tex` (arXiv:2102.09856), Section 2
  (Model and Preliminaries), Section 3.1 (decisiveness), and Section 3.3 (disk regions).

## Formalization Notes

None in the definitions themselves.
-/

public section

namespace Papers.arxiv_2102_09856

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 2D Flat Unit Torus and Uniform Measure -/

/-- The 2D flat unit torus `[0, 1)²` equipped with the toroidal Euclidean metric
`dist u v = √(dist (u 0) (v 0) ^ 2 + dist (u 1) (v 1) ^ 2)`. -/
abbrev UnitTorus2 : Type := PiLp 2 (fun _ : Fin 2 ↦ UnitAddCircle)

/-- The canonical uniform (normalized Haar) probability measure on `UnitTorus2`, pushed forward
from the product of `AddCircle.haarAddCircle` on `UnitAddCircle × UnitAddCircle`. -/
noncomputable def unitTorus2Measure : Measure UnitTorus2 :=
  (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)).map
    (WithLp.toLp 2)

theorem unitTorus2Measure_def :
    unitTorus2Measure =
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)).map
        (WithLp.toLp 2) := by rfl

lemma measurable_toLp_unitTorus2 :
    Measurable (WithLp.toLp (2 : ℝ≥0∞) : (Fin 2 → UnitAddCircle) → UnitTorus2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ UnitAddCircle)).measurable

lemma measurable_ofLp_unitTorus2 :
    Measurable (WithLp.ofLp (p := (2 : ℝ≥0∞)) : UnitTorus2 → (Fin 2 → UnitAddCircle)) :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ UnitAddCircle)).measurable

lemma measurePreserving_toLp_unitTorus2 :
    MeasurePreserving (WithLp.toLp (2 : ℝ≥0∞) : (Fin 2 → UnitAddCircle) → UnitTorus2)
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
      unitTorus2Measure :=
  ⟨measurable_toLp_unitTorus2, rfl⟩

lemma measurePreserving_ofLp_unitTorus2 :
    MeasurePreserving (WithLp.ofLp (p := (2 : ℝ≥0∞)) : UnitTorus2 → (Fin 2 → UnitAddCircle))
      unitTorus2Measure
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  refine ⟨measurable_ofLp_unitTorus2, ?_⟩
  rw [unitTorus2Measure_def, Measure.map_map measurable_ofLp_unitTorus2 measurable_toLp_unitTorus2]
  have hcomp :
      (WithLp.ofLp (p := (2 : ℝ≥0∞)) : UnitTorus2 → (Fin 2 → UnitAddCircle)) ∘
        WithLp.toLp 2 = id := by
    ext x i
    rfl
  rw [hcomp, Measure.map_id]

/-- `unitTorus2Measure` is a probability measure on `UnitTorus2`. -/
instance instIsProbabilityMeasureUnitTorus2Measure : IsProbabilityMeasure unitTorus2Measure := by
  constructor
  rw [unitTorus2Measure_def, Measure.map_apply measurable_toLp_unitTorus2 MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

@[simp]
theorem unitTorus2Measure_apply {s : Set UnitTorus2} (hs : MeasurableSet s) :
    unitTorus2Measure s =
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
        ((WithLp.toLp 2) ⁻¹' s) := by
  rw [unitTorus2Measure_def, Measure.map_apply measurable_toLp_unitTorus2 hs]

theorem unitTorus2Measure_real_apply {s : Set UnitTorus2} (hs : MeasurableSet s) :
    unitTorus2Measure.real s =
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)).real
        ((WithLp.toLp 2) ⁻¹' s) := by
  simp [Measure.real, unitTorus2Measure_apply hs]

theorem unitTorus2_dist_sq_eq (u v : UnitTorus2) :
    dist u v ^ 2 = dist (u 0) (v 0) ^ 2 + dist (u 1) (v 1) ^ 2 := by
  rw [PiLp.dist_eq_of_L2]
  have hnonneg : 0 ≤ ∑ i : Fin 2, dist (u i) (v i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnonneg, Fin.sum_univ_two]

theorem unitTorus2_dist_eq (u v : UnitTorus2) :
    dist u v = Real.sqrt (dist (u 0) (v 0) ^ 2 + dist (u 1) (v 1) ^ 2) := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]

private lemma measurePreserving_pi_add_left (a : Fin 2 → UnitAddCircle) :
    MeasurePreserving (fun x : Fin 2 → UnitAddCircle ↦ a + x)
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have hpi :
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
        (volume : Measure (UnitAddTorus (Fin 2))) :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
  rw [hpi]
  exact measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin 2))) a

private lemma measurePreserving_pi_neg :
    MeasurePreserving (fun x : Fin 2 → UnitAddCircle ↦ -x)
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have hpi :
      (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
        (volume : Measure (UnitAddTorus (Fin 2))) :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
  rw [hpi]
  exact Measure.measurePreserving_neg (volume : Measure (UnitAddTorus (Fin 2)))

/-- Left translation on `UnitTorus2` preserves `unitTorus2Measure`. -/
theorem measurePreserving_add_left_unitTorus2 (a : UnitTorus2) :
    MeasurePreserving (fun x : UnitTorus2 ↦ a + x) unitTorus2Measure unitTorus2Measure := by
  have hcomp : (fun x : UnitTorus2 ↦ a + x) =
      WithLp.toLp 2 ∘ (fun x : Fin 2 → UnitAddCircle ↦ WithLp.ofLp a + x) ∘ WithLp.ofLp := by
    ext x i
    rfl
  rw [hcomp]
  exact (measurePreserving_toLp_unitTorus2.comp
    (measurePreserving_pi_add_left (WithLp.ofLp a))).comp measurePreserving_ofLp_unitTorus2

/-- Negation on `UnitTorus2` preserves `unitTorus2Measure`. -/
theorem measurePreserving_neg_unitTorus2 :
    MeasurePreserving (fun x : UnitTorus2 ↦ -x) unitTorus2Measure unitTorus2Measure := by
  have hcomp : (fun x : UnitTorus2 ↦ -x) =
      WithLp.toLp 2 ∘ (fun x : Fin 2 → UnitAddCircle ↦ -x) ∘ WithLp.ofLp := by
    ext x i
    rfl
  rw [hcomp]
  exact (measurePreserving_toLp_unitTorus2.comp measurePreserving_pi_neg).comp
    measurePreserving_ofLp_unitTorus2

/-- Point reflection `z ↦ c - z` on `UnitTorus2` preserves `unitTorus2Measure`. -/
theorem measurePreserving_sub_left_unitTorus2 (c : UnitTorus2) :
    MeasurePreserving (fun x : UnitTorus2 ↦ c - x) unitTorus2Measure unitTorus2Measure := by
  have hcomp : (fun x : UnitTorus2 ↦ c - x) = (fun x ↦ c + x) ∘ (fun x ↦ -x) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hcomp]
  exact (measurePreserving_add_left_unitTorus2 c).comp measurePreserving_neg_unitTorus2

/-- Closed balls of the same radius on `UnitTorus2` have identical measure regardless of center. -/
theorem unitTorus2Measure_closedBall_eq_zero (x : UnitTorus2) (r : ℝ) :
    unitTorus2Measure (Metric.closedBall x r) = unitTorus2Measure (Metric.closedBall 0 r) := by
  have hpre : (fun z : UnitTorus2 ↦ x + z) ⁻¹' Metric.closedBall x r = Metric.closedBall 0 r := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [← hpre, (measurePreserving_add_left_unitTorus2 x).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]

theorem unitTorus2Measure_real_closedBall_eq_zero (x : UnitTorus2) (r : ℝ) :
    unitTorus2Measure.real (Metric.closedBall x r) =
      unitTorus2Measure.real (Metric.closedBall 0 r) := by
  simp [Measure.real, unitTorus2Measure_closedBall_eq_zero]

/-! ### Geometric Regions of Two Disks on `UnitTorus2` -/

/-- The common region `R_{u ∩ v}`: intersection of the closed disks of radius `r` around `x` and
`y` on `UnitTorus2`. -/
noncomputable def commonRegion (x y : UnitTorus2) (r : ℝ) : Set UnitTorus2 :=
  Metric.closedBall x r ∩ Metric.closedBall y r

/-- The exclusive region `R_{u \ v}`: points in the closed disk of radius `r` around `x` but not
around `y` on `UnitTorus2`. -/
noncomputable def exclRegion (x y : UnitTorus2) (r : ℝ) : Set UnitTorus2 :=
  Metric.closedBall x r \ Metric.closedBall y r

/-- The outside region `R_{\overline{u ∪ v}}`: points outside both closed disks of radius `r`
around `x` and `y` on `UnitTorus2`. -/
noncomputable def outerRegion (x y : UnitTorus2) (r : ℝ) : Set UnitTorus2 :=
  (Metric.closedBall x r ∪ Metric.closedBall y r)ᶜ

theorem commonRegion_def (x y : UnitTorus2) (r : ℝ) :
    commonRegion x y r = Metric.closedBall x r ∩ Metric.closedBall y r := by rfl

theorem exclRegion_def (x y : UnitTorus2) (r : ℝ) :
    exclRegion x y r = Metric.closedBall x r \ Metric.closedBall y r := by rfl

theorem outerRegion_def (x y : UnitTorus2) (r : ℝ) :
    outerRegion x y r = (Metric.closedBall x r ∪ Metric.closedBall y r)ᶜ := by rfl

@[simp]
theorem mem_commonRegion_iff {x y z : UnitTorus2} {r : ℝ} :
    z ∈ commonRegion x y r ↔ dist z x ≤ r ∧ dist z y ≤ r := by
  simp [commonRegion_def, Metric.mem_closedBall]

@[simp]
theorem mem_exclRegion_iff {x y z : UnitTorus2} {r : ℝ} :
    z ∈ exclRegion x y r ↔ dist z x ≤ r ∧ r < dist z y := by
  simp [exclRegion_def, Metric.mem_closedBall]

@[simp]
theorem mem_outerRegion_iff {x y z : UnitTorus2} {r : ℝ} :
    z ∈ outerRegion x y r ↔ r < dist z x ∧ r < dist z y := by
  simp [outerRegion_def, Metric.mem_closedBall]

theorem commonRegion_comm (x y : UnitTorus2) (r : ℝ) :
    commonRegion x y r = commonRegion y x r := by
  ext z
  simp [and_comm]

theorem measurableSet_commonRegion (x y : UnitTorus2) (r : ℝ) :
    MeasurableSet (commonRegion x y r) :=
  Metric.isClosed_closedBall.measurableSet.inter Metric.isClosed_closedBall.measurableSet

theorem measurableSet_exclRegion (x y : UnitTorus2) (r : ℝ) :
    MeasurableSet (exclRegion x y r) :=
  Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet

theorem measurableSet_outerRegion (x y : UnitTorus2) (r : ℝ) :
    MeasurableSet (outerRegion x y r) :=
  (Metric.isClosed_closedBall.measurableSet.union Metric.isClosed_closedBall.measurableSet).compl

/-- The real-valued probability measure `μ(R_{u ∩ v})` of the common disk region. -/
noncomputable def commonRegionProb (x y : UnitTorus2) (r : ℝ) : ℝ :=
  unitTorus2Measure.real (commonRegion x y r)

/-- The real-valued probability measure `μ(R_{u \ v})` of the exclusive disk region. -/
noncomputable def exclRegionProb (x y : UnitTorus2) (r : ℝ) : ℝ :=
  unitTorus2Measure.real (exclRegion x y r)

/-- The real-valued probability measure `μ(R_{\overline{u ∪ v}})` of the outside region. -/
noncomputable def outerRegionProb (x y : UnitTorus2) (r : ℝ) : ℝ :=
  unitTorus2Measure.real (outerRegion x y r)

theorem commonRegionProb_def (x y : UnitTorus2) (r : ℝ) :
    commonRegionProb x y r = unitTorus2Measure.real (commonRegion x y r) := by rfl

theorem exclRegionProb_def (x y : UnitTorus2) (r : ℝ) :
    exclRegionProb x y r = unitTorus2Measure.real (exclRegion x y r) := by rfl

theorem outerRegionProb_def (x y : UnitTorus2) (r : ℝ) :
    outerRegionProb x y r = unitTorus2Measure.real (outerRegion x y r) := by rfl

theorem commonRegionProb_nonneg (x y : UnitTorus2) (r : ℝ) : 0 ≤ commonRegionProb x y r :=
  measureReal_nonneg

theorem exclRegionProb_nonneg (x y : UnitTorus2) (r : ℝ) : 0 ≤ exclRegionProb x y r :=
  measureReal_nonneg

theorem outerRegionProb_nonneg (x y : UnitTorus2) (r : ℝ) : 0 ≤ outerRegionProb x y r :=
  measureReal_nonneg

theorem commonRegionProb_le_one (x y : UnitTorus2) (r : ℝ) : commonRegionProb x y r ≤ 1 :=
  measureReal_le_one

theorem exclRegionProb_le_one (x y : UnitTorus2) (r : ℝ) : exclRegionProb x y r ≤ 1 :=
  measureReal_le_one

theorem commonRegionProb_comm (x y : UnitTorus2) (r : ℝ) :
    commonRegionProb x y r = commonRegionProb y x r := by
  rw [commonRegionProb_def, commonRegionProb_def, commonRegion_comm]

/-- Symmetry of the two exclusive disk regions on `UnitTorus2`: `μ(R_{u \ v}) = μ(R_{v \ u})`. -/
theorem exclRegionProb_comm (x y : UnitTorus2) (r : ℝ) :
    exclRegionProb x y r = exclRegionProb y x r := by
  rw [exclRegionProb_def, exclRegionProb_def]
  have hpre : (fun z : UnitTorus2 ↦ (x + y) - z) ⁻¹' exclRegion x y r = exclRegion y x r := by
    ext z
    simp only [Set.mem_preimage, mem_exclRegion_iff]
    have h1 : dist (x + y - z) x = dist z y := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : x + y - z - x = -(z - y) := by abel
      rw [heq, norm_neg]
    have h2 : dist (x + y - z) y = dist z x := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : x + y - z - y = -(z - x) := by abel
      rw [heq, norm_neg]
    rw [h1, h2]
  have hmeas := (measurePreserving_sub_left_unitTorus2 (x + y)).measure_preimage
    (measurableSet_exclRegion x y r).nullMeasurableSet
  rw [hpre] at hmeas
  simp [Measure.real, hmeas]

/-- The common and exclusive regions partition the disk `B(x, r)`. -/
theorem commonRegionProb_add_exclRegionProb (x y : UnitTorus2) (r : ℝ) :
    commonRegionProb x y r + exclRegionProb x y r =
      unitTorus2Measure.real (Metric.closedBall x r) := by
  rw [commonRegionProb_def, exclRegionProb_def, ← measureReal_union]
  · congr 1
    ext z
    simp only [Set.mem_union, mem_commonRegion_iff, mem_exclRegion_iff, Metric.mem_closedBall]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hy : dist z y ≤ r
      · exact Or.inl ⟨h, hy⟩
      · exact Or.inr ⟨h, lt_of_not_ge hy⟩
  · rw [Set.disjoint_left]
    intro z h1 h2
    simp only [mem_commonRegion_iff, mem_exclRegion_iff] at h1 h2
    linarith
  · exact measurableSet_exclRegion x y r

/-- The four disk regions partition `UnitTorus2`, so their probabilities sum to `1`. -/
theorem regionProbs_sum_eq_one (x y : UnitTorus2) (r : ℝ) :
    commonRegionProb x y r + exclRegionProb x y r + exclRegionProb y x r +
      outerRegionProb x y r = 1 := by
  have hunion :
      Metric.closedBall x r ∪ Metric.closedBall y r =
        (commonRegion x y r ∪ exclRegion x y r) ∪ exclRegion y x r := by
    ext z
    simp only [Set.mem_union, mem_commonRegion_iff, mem_exclRegion_iff, Metric.mem_closedBall]
    by_cases hx : dist z x ≤ r <;> by_cases hy : dist z y ≤ r <;> simp [hx, hy, lt_of_not_ge]
  have hdisj1 : Disjoint (commonRegion x y r) (exclRegion x y r) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    simp only [mem_commonRegion_iff, mem_exclRegion_iff] at h1 h2
    linarith
  have hdisj2 : Disjoint (commonRegion x y r ∪ exclRegion x y r) (exclRegion y x r) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    simp only [Set.mem_union, mem_commonRegion_iff, mem_exclRegion_iff] at h1 h2
    rcases h1 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> linarith
  have hcomp :
      unitTorus2Measure.real (Metric.closedBall x r ∪ Metric.closedBall y r) +
        outerRegionProb x y r = 1 := by
    rw [outerRegionProb_def, outerRegion_def,
      measureReal_compl (Metric.isClosed_closedBall.measurableSet.union
        Metric.isClosed_closedBall.measurableSet)]
    simp
  rw [hunion, measureReal_union hdisj2 (measurableSet_exclRegion y x r),
    measureReal_union hdisj1 (measurableSet_exclRegion x y r)] at hcomp
  simpa [commonRegionProb_def, exclRegionProb_def] using hcomp

/-! ### Graph Neighborhood Partitions -/

section GraphNeighborhoods

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common neighborhood `N_u ∩ N_v` of two vertices in `G`. -/
def commonNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- The exclusive neighborhood `N_u \ N_v` of `u` relative to `v` in `G`. -/
def exclNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u \ G.neighborFinset v

/-- The vertices `V \ (N_u ∪ N_v)` adjacent to neither `u` nor `v` in `G`. -/
def neitherNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  Finset.univ \ (G.neighborFinset u ∪ G.neighborFinset v)

/-- The common neighborhood size `N_{u ∩ v} = |N_u ∩ N_v|`. -/
def commonNeighborCard (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (commonNeighborFinset G u v).card

/-- The exclusive neighborhood size `N_{u \ v} = |N_u \ N_v|`. -/
def exclNeighborCard (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (exclNeighborFinset G u v).card

/-- The outside vertex count `N_{\overline{u ∪ v}} = |V \ (N_u ∪ N_v)|`. -/
def neitherNeighborCard (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (neitherNeighborFinset G u v).card

theorem commonNeighborFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborFinset G u v = G.neighborFinset u ∩ G.neighborFinset v := by rfl

theorem exclNeighborFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    exclNeighborFinset G u v = G.neighborFinset u \ G.neighborFinset v := by rfl

theorem neitherNeighborFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    neitherNeighborFinset G u v = Finset.univ \ (G.neighborFinset u ∪ G.neighborFinset v) := by rfl

theorem commonNeighborCard_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborCard G u v = (commonNeighborFinset G u v).card := by rfl

theorem exclNeighborCard_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    exclNeighborCard G u v = (exclNeighborFinset G u v).card := by rfl

theorem neitherNeighborCard_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    neitherNeighborCard G u v = (neitherNeighborFinset G u v).card := by rfl

@[simp]
theorem mem_commonNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    w ∈ commonNeighborFinset G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commonNeighborFinset_def]

@[simp]
theorem mem_exclNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    w ∈ exclNeighborFinset G u v ↔ G.Adj u w ∧ ¬ G.Adj v w := by
  simp [exclNeighborFinset_def]

@[simp]
theorem mem_neitherNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    w ∈ neitherNeighborFinset G u v ↔ ¬ G.Adj u w ∧ ¬ G.Adj v w := by
  simp [neitherNeighborFinset_def, not_or]

theorem commonNeighborFinset_comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborFinset G u v = commonNeighborFinset G v u := by
  ext w
  simp [and_comm]

theorem commonNeighborCard_comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborCard G u v = commonNeighborCard G v u := by
  rw [commonNeighborCard_def, commonNeighborCard_def, commonNeighborFinset_comm]

theorem disjoint_commonNeighborFinset_exclNeighborFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    Disjoint (commonNeighborFinset G u v) (exclNeighborFinset G u v) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [mem_commonNeighborFinset, mem_exclNeighborFinset] at h1 h2
  exact h2.2 h1.2

theorem disjoint_exclNeighborFinset_comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Disjoint (exclNeighborFinset G u v) (exclNeighborFinset G v u) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [mem_exclNeighborFinset] at h1 h2
  exact h1.2 h2.1

theorem commonNeighborFinset_union_exclNeighborFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    commonNeighborFinset G u v ∪ exclNeighborFinset G u v = G.neighborFinset u := by
  ext w
  simp only [Finset.mem_union, mem_commonNeighborFinset, mem_exclNeighborFinset,
    SimpleGraph.mem_neighborFinset]
  tauto

theorem mem_exclNeighborFinset_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : v ∈ exclNeighborFinset G u v := by
  simp [h]

theorem one_le_exclNeighborCard_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : 1 ≤ exclNeighborCard G u v := by
  rw [exclNeighborCard_def, Finset.one_le_card]
  exact ⟨v, mem_exclNeighborFinset_of_adj h⟩

end GraphNeighborhoods

/-! ### Flip-Schelling-Process (FSP) and Decisiveness -/

/-- The uniform probability measure on `Bool` (`true` for `t⁺`, `false` for `t⁻`). -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem uniformBoolMeasure_def :
    uniformBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `uniformBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureUniformBoolMeasure : IsProbabilityMeasure uniformBoolMeasure := by
  constructor
  rw [uniformBoolMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

@[simp]
theorem uniformBoolMeasure_singleton (b : Bool) : uniformBoolMeasure {b} = 1 / 2 := by
  rw [uniformBoolMeasure_def]
  cases b <;> simp

@[simp]
theorem uniformBoolMeasure_real_singleton (b : Bool) : uniformBoolMeasure.real {b} = 1 / 2 := by
  simp [Measure.real]

theorem uniformBoolMeasure_map_not : uniformBoolMeasure.map (!·) = uniformBoolMeasure := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, uniformBoolMeasure_def]
  simp only [add_apply, smul_apply,
    Measure.dirac_apply' _ (hs.preimage (measurable_of_finite _)), Measure.dirac_apply' _ hs]
  by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> simp [h1, h2, add_comm]

theorem uniformBoolMeasure_map_xor (a : Bool) :
    uniformBoolMeasure.map (fun b ↦ xor a b) = uniformBoolMeasure := by
  cases a
  · have h : (fun b : Bool ↦ xor false b) = id := by ext b; simp
    rw [h, Measure.map_id]
  · have h : (fun b : Bool ↦ xor true b) = (!·) := by ext b; simp
    rw [h]
    exact uniformBoolMeasure_map_not

/-- The uniform product probability measure on binary vertex configurations `V → Bool`. -/
noncomputable def fspConfigMeasure (V : Type*) [Fintype V] : Measure (V → Bool) :=
  Measure.pi fun _ : V ↦ uniformBoolMeasure

theorem fspConfigMeasure_def (V : Type*) [Fintype V] :
    fspConfigMeasure V = Measure.pi fun _ : V ↦ uniformBoolMeasure := by rfl

/-- `fspConfigMeasure V` is a probability measure on `V → Bool`. -/
instance instIsProbabilityMeasureFspConfigMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (fspConfigMeasure V) := by
  rw [fspConfigMeasure_def]
  infer_instance

theorem fspConfigMeasure_singleton {V : Type*} [Fintype V] (σ : V → Bool) :
    fspConfigMeasure V {σ} = (1 / 2 : ℝ≥0∞) ^ Fintype.card V := by
  rw [fspConfigMeasure_def]
  have hset : ({σ} : Set (V → Bool)) = Set.univ.pi fun v ↦ {σ v} := by
    ext τ
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  simp

theorem fspConfigMeasure_real_singleton {V : Type*} [Fintype V] (σ : V → Bool) :
    (fspConfigMeasure V).real {σ} = (1 / 2 : ℝ) ^ Fintype.card V := by
  rw [Measure.real, fspConfigMeasure_singleton, ENNReal.toReal_pow]
  norm_num

/-- The probability measure of one round of the Flip-Schelling-Process on vertex set `V`:
independent uniform initial agent types `σ : V → Bool` and independent uniform tie-breaking
coins `τ : V → Bool`. -/
noncomputable def fspMeasure (V : Type*) [Fintype V] : Measure ((V → Bool) × (V → Bool)) :=
  (fspConfigMeasure V).prod (fspConfigMeasure V)

theorem fspMeasure_def (V : Type*) [Fintype V] :
    fspMeasure V = (fspConfigMeasure V).prod (fspConfigMeasure V) := by rfl

/-- `fspMeasure V` is a probability measure on `(V → Bool) × (V → Bool)`. -/
instance instIsProbabilityMeasureFspMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (fspMeasure V) := by
  rw [fspMeasure_def]
  infer_instance

theorem fspMeasure_singleton {V : Type*} [Fintype V] (ω : (V → Bool) × (V → Bool)) :
    fspMeasure V {ω} = (1 / 2 : ℝ≥0∞) ^ (2 * Fintype.card V) := by
  rw [fspMeasure_def]
  have hset : ({ω} : Set ((V → Bool) × (V → Bool))) = {ω.1} ×ˢ {ω.2} := by
    ext x
    simp [Prod.ext_iff]
  rw [hset, Measure.prod_prod, fspConfigMeasure_singleton, fspConfigMeasure_singleton,
    ← pow_add, two_mul]

section TypeBalance

variable {V : Type*}

/-- The signed type balance `N_S^+ - N_S^-` of an agent configuration `σ` on a vertex subset `S`,
counting `+1` for `true` (`t⁺`) and `-1` for `false` (`t⁻`). -/
def typeBalance (σ : V → Bool) (S : Finset V) : ℤ :=
  ∑ w ∈ S, if σ w then (1 : ℤ) else -1

theorem typeBalance_def (σ : V → Bool) (S : Finset V) :
    typeBalance σ S = ∑ w ∈ S, if σ w then (1 : ℤ) else -1 := by rfl

@[simp]
theorem typeBalance_empty (σ : V → Bool) : typeBalance σ ∅ = 0 := by
  simp [typeBalance_def]

theorem typeBalance_union_disjoint [DecidableEq V] {S T : Finset V} (h : Disjoint S T)
    (σ : V → Bool) :
    typeBalance σ (S ∪ T) = typeBalance σ S + typeBalance σ T := by
  simp [typeBalance_def, Finset.sum_union h]

theorem typeBalance_eq_sub_card (σ : V → Bool) (S : Finset V) :
    typeBalance σ S =
      ((S.filter fun w ↦ σ w = true).card : ℤ) - ((S.filter fun w ↦ σ w = false).card : ℤ) := by
  classical
  rw [typeBalance_def]
  have hpart : S = S.filter (fun w ↦ σ w = true) ∪ S.filter (fun w ↦ σ w = false) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    cases σ w <;> simp
  have hdisj : Disjoint (S.filter fun w ↦ σ w = true) (S.filter fun w ↦ σ w = false) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2.2
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  have h1 : ∑ w ∈ S.filter (fun w ↦ σ w = true), (if σ w then (1 : ℤ) else -1) =
      ((S.filter fun w ↦ σ w = true).card : ℤ) := by
    calc ∑ w ∈ S.filter (fun w ↦ σ w = true), (if σ w then (1 : ℤ) else -1)
        = ∑ _w ∈ S.filter (fun w ↦ σ w = true), (1 : ℤ) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          simp [(Finset.mem_filter.mp hw).2]
      _ = ((S.filter fun w ↦ σ w = true).card : ℤ) := by simp
  have h2 : ∑ w ∈ S.filter (fun w ↦ σ w = false), (if σ w then (1 : ℤ) else -1) =
      -((S.filter fun w ↦ σ w = false).card : ℤ) := by
    calc ∑ w ∈ S.filter (fun w ↦ σ w = false), (if σ w then (1 : ℤ) else -1)
        = ∑ _w ∈ S.filter (fun w ↦ σ w = false), (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          simp [(Finset.mem_filter.mp hw).2]
      _ = -((S.filter fun w ↦ σ w = false).card : ℤ) := by simp
  rw [h1, h2, sub_eq_add_neg]

/-- The decisiveness `|N_S^+ - N_S^-|` of a vertex subset `S` under configuration `σ`. -/
def setDecisiveness (σ : V → Bool) (S : Finset V) : ℕ :=
  (typeBalance σ S).natAbs

theorem setDecisiveness_def (σ : V → Bool) (S : Finset V) :
    setDecisiveness σ S = (typeBalance σ S).natAbs := by rfl

end TypeBalance

section Decisiveness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The decisiveness `D_{u ∩ v}` of the common neighborhood of `u` and `v`. -/
def commonDecisiveness (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) (u v : V) : ℕ :=
  setDecisiveness σ (commonNeighborFinset G u v)

/-- The decisiveness `D_{u \ v}` of the exclusive neighborhood of `u` relative to `v`. -/
def exclDecisiveness (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) (u v : V) : ℕ :=
  setDecisiveness σ (exclNeighborFinset G u v)

theorem commonDecisiveness_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) (u v : V) :
    commonDecisiveness G σ u v = setDecisiveness σ (commonNeighborFinset G u v) := by rfl

theorem exclDecisiveness_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) (u v : V) :
    exclDecisiveness G σ u v = setDecisiveness σ (exclNeighborFinset G u v) := by rfl

theorem commonDecisiveness_comm (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) (u v : V) :
    commonDecisiveness G σ u v = commonDecisiveness G σ v u := by
  rw [commonDecisiveness_def, commonDecisiveness_def, commonNeighborFinset_comm]

/-- The event `D = {D_{u ∩ v} > D_{u \ v} ∧ D_{u ∩ v} > D_{v \ u}}` that the common neighborhood
of `u` and `v` is strictly more decisive than both exclusive neighborhoods. -/
def decisiveEvent (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Set ((V → Bool) × (V → Bool)) :=
  {ω | exclDecisiveness G ω.1 u v < commonDecisiveness G ω.1 u v ∧
       exclDecisiveness G ω.1 v u < commonDecisiveness G ω.1 u v}

theorem decisiveEvent_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    decisiveEvent G u v =
      {ω | exclDecisiveness G ω.1 u v < commonDecisiveness G ω.1 u v ∧
           exclDecisiveness G ω.1 v u < commonDecisiveness G ω.1 u v} := by rfl

@[simp]
theorem mem_decisiveEvent_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {ω : (V → Bool) × (V → Bool)} :
    ω ∈ decisiveEvent G u v ↔
      exclDecisiveness G ω.1 u v < commonDecisiveness G ω.1 u v ∧
      exclDecisiveness G ω.1 v u < commonDecisiveness G ω.1 u v := by rfl

end Decisiveness

section FspDynamics

variable {V : Type*} [Fintype V]

/-- One simultaneous round of the Flip-Schelling-Process (FSP): agent `v` keeps its initial type
`σ v` if strictly more than half of its neighbors share its type, flips its type if strictly more
than half differ, and flips according to the independent fair coin `τ v` on an exact tie. -/
def fspStep (G : SimpleGraph V) [DecidableRel G.Adj] (σ τ : V → Bool) (v : V) : Bool :=
  let same := ((G.neighborFinset v).filter fun w ↦ σ w = σ v).card
  let diff := ((G.neighborFinset v).filter fun w ↦ σ w ≠ σ v).card
  if diff < same then σ v
  else if same < diff then !(σ v)
  else xor (σ v) (τ v)

theorem fspStep_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ τ : V → Bool) (v : V) :
    fspStep G σ τ v =
      if ((G.neighborFinset v).filter fun w ↦ σ w ≠ σ v).card <
          ((G.neighborFinset v).filter fun w ↦ σ w = σ v).card then σ v
      else if ((G.neighborFinset v).filter fun w ↦ σ w = σ v).card <
          ((G.neighborFinset v).filter fun w ↦ σ w ≠ σ v).card then !(σ v)
      else xor (σ v) (τ v) := by rfl

/-- Characterization of `fspStep` in terms of the signed neighborhood balance: a strict positive
balance forces `true`, a strict negative balance forces `false`, and a zero balance flips `σ v`
according to `τ v`. -/
theorem fspStep_eq_of_typeBalance (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ τ : V → Bool) (v : V) :
    fspStep G σ τ v =
      if 0 < typeBalance σ (G.neighborFinset v) then true
      else if typeBalance σ (G.neighborFinset v) < 0 then false
      else xor (σ v) (τ v) := by
  rw [fspStep_def, typeBalance_eq_sub_card]
  cases hσ : σ v
  · have hdiff : (G.neighborFinset v).filter (fun w ↦ σ w ≠ false) =
        (G.neighborFinset v).filter (fun w ↦ σ w = true) := by
      ext w
      simp
    rw [hdiff]
    set p := ((G.neighborFinset v).filter fun w ↦ σ w = true).card
    set m := ((G.neighborFinset v).filter fun w ↦ σ w = false).card
    split_ifs <;> first | rfl | omega
  · have hdiff : (G.neighborFinset v).filter (fun w ↦ σ w ≠ true) =
        (G.neighborFinset v).filter (fun w ↦ σ w = false) := by
      ext w
      simp
    rw [hdiff]
    set p := ((G.neighborFinset v).filter fun w ↦ σ w = true).card
    set m := ((G.neighborFinset v).filter fun w ↦ σ w = false).card
    split_ifs <;> first | rfl | omega

/-- Predicate that vertices `u` and `v` have the same type after one round of the FSP. -/
def isMonochromeAfterFsp (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) (u v : V) : Prop :=
  fspStep G ω.1 ω.2 u = fspStep G ω.1 ω.2 v

theorem isMonochromeAfterFsp_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) (u v : V) :
    isMonochromeAfterFsp G ω u v ↔ fspStep G ω.1 ω.2 u = fspStep G ω.1 ω.2 v := by rfl

/-- The event `M` that vertices `u` and `v` are monochrome after the FSP. -/
def monochromeEvent (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Set ((V → Bool) × (V → Bool)) :=
  {ω | isMonochromeAfterFsp G ω u v}

theorem monochromeEvent_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    monochromeEvent G u v = {ω | isMonochromeAfterFsp G ω u v} := by rfl

@[simp]
theorem mem_monochromeEvent_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {ω : (V → Bool) × (V → Bool)} :
    ω ∈ monochromeEvent G u v ↔ fspStep G ω.1 ω.2 u = fspStep G ω.1 ω.2 v := by rfl

/-- The number of monochrome edges of `G` after one round of the FSP on outcome `ω`. -/
def monochromeEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) : ℕ :=
  (G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (fspStep G ω.1 ω.2 u = fspStep G ω.1 ω.2 v),
      fun u v ↦ by simp [eq_comm]⟩ e = true).card

theorem monochromeEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) :
    monochromeEdgeCount G ω =
      (G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ decide (fspStep G ω.1 ω.2 u = fspStep G ω.1 ω.2 v),
          fun u v ↦ by simp [eq_comm]⟩ e = true).card := by rfl

theorem monochromeEdgeCount_le_edgeFinset_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) :
    monochromeEdgeCount G ω ≤ G.edgeFinset.card :=
  Finset.card_filter_le _ _

/-- The fraction of edges of `G` that are monochrome after one round of the FSP on outcome `ω`
(defined as `0` when `G` has no edges). -/
noncomputable def monochromeEdgeFraction (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) : ℝ :=
  (monochromeEdgeCount G ω : ℝ) / (G.edgeFinset.card : ℝ)

theorem monochromeEdgeFraction_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) :
    monochromeEdgeFraction G ω = (monochromeEdgeCount G ω : ℝ) / (G.edgeFinset.card : ℝ) := by rfl

theorem monochromeEdgeFraction_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) : 0 ≤ monochromeEdgeFraction G ω := by
  rw [monochromeEdgeFraction_def]
  positivity

theorem monochromeEdgeFraction_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Bool) × (V → Bool)) : monochromeEdgeFraction G ω ≤ 1 := by
  rw [monochromeEdgeFraction_def]
  by_cases h : G.edgeFinset.card = 0
  · simp [h]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)]
    exact_mod_cast monochromeEdgeCount_le_edgeFinset_card G ω

end FspDynamics

/-! ### Joint Random Graph and FSP Probability Spaces -/

/-- Joint probability measure for a random geometric graph `G ~ G(n, r)` on `UnitTorus2` together
with one independent round of the FSP. -/
noncomputable def rggFspMeasure (n : ℕ) :
    Measure ((Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool))) :=
  (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).prod (fspMeasure (Fin n))

theorem rggFspMeasure_def (n : ℕ) :
    rggFspMeasure n =
      (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).prod
        (fspMeasure (Fin n)) := by rfl

/-- `rggFspMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureRggFspMeasure (n : ℕ) :
    IsProbabilityMeasure (rggFspMeasure n) := by
  rw [rggFspMeasure_def]
  infer_instance

/-- Joint probability measure for an Erdős–Rényi random graph `G ~ G(n, p)` together with one
independent round of the FSP. -/
noncomputable def erFspMeasure (n : ℕ) (p : unitInterval) :
    Measure (SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool))) :=
  (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).prod (fspMeasure (Fin n))

theorem erFspMeasure_def (n : ℕ) (p : unitInterval) :
    erFspMeasure n p =
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).prod (fspMeasure (Fin n)) := by rfl

/-- `erFspMeasure n p` is a probability measure. -/
instance instIsProbabilityMeasureErFspMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (erFspMeasure n p) := by
  rw [erFspMeasure_def]
  infer_instance

end Papers.arxiv_2102_09856
