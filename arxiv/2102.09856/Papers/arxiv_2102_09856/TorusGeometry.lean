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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2102_09856.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Torus Geometry and Two-Disk Intersection Area on the Unit Torus

This module establishes the local lift from the fundamental square `[-1/2, 1/2)²` in
`EuclideanSpace ℝ (Fin 2)` to `UnitTorus2`, exact single-disk and two-disk lens area formulas,
a counterexample showing wrap-around extra overlap for `1/3 < r ≤ 1/2`, and the geometric lower
bound that at least `(4/5)²` of adjacent pairs have common region measure at least as large as
each exclusive region measure. All proofs use only standard Lean axioms.

## Main declarations

- `projTorus2`, `fundamentalSquare`, `liftTorus2`: the measure-preserving projection from
  `[-1/2, 1/2)²` to `UnitTorus2` and its measurable section.
- `unitTorus2Measure_real_closedBall`: exact disk area `π r²` on `UnitTorus2` for `0 ≤ r ≤ 1/2`.
- `pi_div_four_le_unitTorus2Measure_real_closedBall`: lower bound `π / 4` for `1/2 ≤ r`.
- `euclidean_twoDisk_inter_volume_real`: exact two-disk lens area formula in `ℝ²`.
- `torus_commonRegionProb_ge_lens`, `torus_commonRegionProb_eq_lens`, `torus_commonRegionProb_eq`,
  `torus_exclRegionProb_eq`, `torus_commonRegionProb_counterexample`: lens lower bound for
  `0 < r ≤ 1/2`, exact torus formulas for `0 < r ≤ 1/3`, and a wrap-around counterexample at
  `r = 2/5`.
- `two_arccos_sub_sin_ge_half_pi`, `exclRegionProb_le_commonRegionProb_of_dist_le`,
  `prob_adj_and_commonRegion_ge_exclRegion`, `prob_commonRegion_ge_exclRegion`: the `(4/5)²`
  lower bound on the probability that `μ(R_{u ∩ v}) ≥ μ(R_{u \ v})` conditioned on adjacency.

## Source correspondence

- `arxiv_random_schelling.tex` (arXiv:2102.09856), Section 3.4
  (`lem:probability_of_px`, `eq:pa_computation`, `eq:pb_computation`, and
  `lem:larger-shared-area-for-many-edges`).
-/

public section

namespace Papers.arxiv_2102_09856

open scoped ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

/-! ### Local Lift and Disk Area on `UnitTorus2` -/

/-- The quotient projection from the Euclidean plane `ℝ²` to the 2D flat unit torus. -/
noncomputable def projTorus2 (x : EuclideanSpace ℝ (Fin 2)) : UnitTorus2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ (x i : UnitAddCircle))

theorem projTorus2_def :
    projTorus2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ (x i : UnitAddCircle)) := by rfl

@[simp]
theorem projTorus2_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    projTorus2 x i = (x i : UnitAddCircle) := by rfl

@[simp]
theorem projTorus2_zero : projTorus2 0 = 0 := by
  ext i
  simp [projTorus2_apply]

theorem projTorus2_add (x y : EuclideanSpace ℝ (Fin 2)) :
    projTorus2 (x + y) = projTorus2 x + projTorus2 y := by
  ext i
  simp [projTorus2_apply]

theorem projTorus2_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    projTorus2 (x - y) = projTorus2 x - projTorus2 y := by
  ext i
  simp [projTorus2_apply]

theorem continuous_projTorus2 : Continuous projTorus2 := by
  rw [projTorus2_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ UnitAddCircle)).comp ?_
  exact continuous_pi fun i ↦
    QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj i).continuous

theorem measurable_projTorus2 : Measurable projTorus2 :=
  continuous_projTorus2.measurable

/-- The centered fundamental square `[-1/2, 1/2)²` in `EuclideanSpace ℝ (Fin 2)`. -/
def fundamentalSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)}

theorem fundamentalSquare_def :
    fundamentalSquare =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)} := by rfl

@[simp]
theorem mem_fundamentalSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fundamentalSquare ↔
      x 0 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by rfl

theorem measurableSet_fundamentalSquare : MeasurableSet fundamentalSquare := by
  rw [fundamentalSquare_def]
  exact (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

/-- The canonical lift from `UnitTorus2` into the fundamental square `[-1/2, 1/2)²`. -/
noncomputable def liftTorus2 (z : UnitTorus2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (z i) : ℝ))

theorem liftTorus2_def :
    liftTorus2 = fun z : UnitTorus2 ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (z i) : ℝ)) := by rfl

theorem measurable_liftTorus2 : Measurable liftTorus2 := by
  rw [liftTorus2_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h1 : Measurable fun w : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) w : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) (-1 / 2)).measurable
  exact h1.comp ((measurable_pi_apply i).comp measurable_ofLp_unitTorus2)

theorem liftTorus2_mem_fundamentalSquare (z : UnitTorus2) :
    liftTorus2 z ∈ fundamentalSquare := by
  rw [mem_fundamentalSquare_iff, liftTorus2_def]
  have h0 := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (z 0)).2
  have h1 := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (z 1)).2
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩

@[simp]
theorem projTorus2_liftTorus2 (z : UnitTorus2) : projTorus2 (liftTorus2 z) = z := by
  ext i
  rw [projTorus2_apply, liftTorus2_def]
  exact AddCircle.coe_equivIco

theorem liftTorus2_projTorus2 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fundamentalSquare) :
    liftTorus2 (projTorus2 x) = x := by
  ext i
  rw [liftTorus2_def]
  have hi : x i ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    rw [mem_fundamentalSquare_iff] at hx
    fin_cases i
    · simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hx.1
    · simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hx.2
  simpa [projTorus2_apply] using AddCircle.equivIco_coe_of_mem hi

theorem injOn_projTorus2_fundamentalSquare : Set.InjOn projTorus2 fundamentalSquare := by
  intro x hx y hy hxy
  have := congrArg liftTorus2 hxy
  rwa [liftTorus2_projTorus2 hx, liftTorus2_projTorus2 hy] at this

theorem bijOn_projTorus2_fundamentalSquare :
    Set.BijOn projTorus2 fundamentalSquare Set.univ := by
  refine ⟨fun _ _ ↦ trivial, injOn_projTorus2_fundamentalSquare, ?_⟩
  intro z _
  exact ⟨liftTorus2 z, liftTorus2_mem_fundamentalSquare z, projTorus2_liftTorus2 z⟩

private lemma euclidean_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma euclidean_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simpa [dist_zero_right] using euclidean_dist_sq_eq x 0

/-- The torus quotient map `projTorus2` is 1-Lipschitz. -/
theorem dist_projTorus2_le (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (projTorus2 x) (projTorus2 y) ≤ dist x y := by
  have hsq : dist (projTorus2 x) (projTorus2 y) ^ 2 ≤ dist x y ^ 2 := by
    rw [unitTorus2_dist_sq_eq, euclidean_dist_sq_eq]
    have h0 : dist (projTorus2 x 0) (projTorus2 y 0) ≤ |x 0 - y 0| := by
      rw [projTorus2_apply, projTorus2_apply, dist_eq_norm, ← AddCircle.coe_sub,
        UnitAddCircle.norm_eq]
      simpa using round_le (x 0 - y 0) 0
    have h1 : dist (projTorus2 x 1) (projTorus2 y 1) ≤ |x 1 - y 1| := by
      rw [projTorus2_apply, projTorus2_apply, dist_eq_norm, ← AddCircle.coe_sub,
        UnitAddCircle.norm_eq]
      simpa using round_le (x 1 - y 1) 0
    have hs0 : dist (projTorus2 x 0) (projTorus2 y 0) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      nlinarith [dist_nonneg (x := projTorus2 x 0) (y := projTorus2 y 0), sq_abs (x 0 - y 0)]
    have hs1 : dist (projTorus2 x 1) (projTorus2 y 1) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
      nlinarith [dist_nonneg (x := projTorus2 x 1) (y := projTorus2 y 1), sq_abs (x 1 - y 1)]
    linarith
  nlinarith [dist_nonneg (x := projTorus2 x) (y := projTorus2 y), dist_nonneg (x := x) (y := y)]

/-- On the centered square `[-1/2, 1/2]²`, projection to `UnitTorus2` preserves distance to
`0`. -/
theorem dist_projTorus2_zero_eq_norm {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : |x 0| ≤ 1 / 2) (hx1 : |x 1| ≤ 1 / 2) :
    dist (projTorus2 x) 0 = ‖x‖ := by
  have hsq : dist (projTorus2 x) 0 ^ 2 = ‖x‖ ^ 2 := by
    rw [unitTorus2_dist_sq_eq, euclidean_norm_sq_eq]
    have h0 : dist (projTorus2 x 0) (0 : UnitAddCircle) = |x 0| := by
      rw [projTorus2_apply, dist_zero_right]
      exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hx0)
    have h1 : dist (projTorus2 x 1) (0 : UnitAddCircle) = |x 1| := by
      rw [projTorus2_apply, dist_zero_right]
      exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hx1)
    rw [show (0 : UnitTorus2) 0 = 0 from rfl, show (0 : UnitTorus2) 1 = 0 from rfl, h0, h1,
      sq_abs, sq_abs]
  nlinarith [dist_nonneg (x := projTorus2 x) (y := (0 : UnitTorus2)), norm_nonneg x]

theorem dist_projTorus2_zero_of_mem_fundamentalSquare {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ fundamentalSquare) : dist (projTorus2 x) 0 = ‖x‖ := by
  rw [mem_fundamentalSquare_iff] at hx
  refine dist_projTorus2_zero_eq_norm ?_ ?_
  · exact abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  · exact abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩

theorem norm_liftTorus2 (z : UnitTorus2) : ‖liftTorus2 z‖ = dist z 0 := by
  rw [← dist_projTorus2_zero_of_mem_fundamentalSquare (liftTorus2_mem_fundamentalSquare z),
    projTorus2_liftTorus2]

private lemma measurePreserving_coe_Ico_unitAddCircle :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      ((volume : Measure ℝ).restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2)))
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have h1 := UnitAddCircle.measurePreserving_mk (-1 / 2 : ℝ)
  have hinterval : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hinterval] at h1
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  have hrest :
      (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) =
        (volume : Measure ℝ).restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2)) :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm)
  rwa [hrest, hvol] at h1

private lemma pi_restrict_Ico_eq :
    (Measure.pi fun _ : Fin 2 ↦
        (volume : Measure ℝ).restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) =
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hinter :
      Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)) =
        Set.univ.pi fun i : Fin 2 ↦ s i ∩ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
    ext x
    simp [forall_and]
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_apply (hs i)]

/-- Projection from the fundamental square `[-1/2, 1/2)²` preserves Lebesgue measure to
`unitTorus2Measure`. -/
theorem measurePreserving_projTorus2_fundamentalSquare :
    MeasurePreserving projTorus2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict fundamentalSquare)
      unitTorus2Measure := by
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hpre_box : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' box = fundamentalSquare := by
    ext x
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, mem_fundamentalSquare_iff,
      Fin.forall_fin_two]
    rfl
  have hstep1 :
      MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict fundamentalSquare)
        ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).restrict box) := by
    refine ⟨(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable, ?_⟩
    ext s hs
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable hs,
      Measure.restrict_apply ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable hs),
      Measure.restrict_apply hs, ← hpre_box, ← Set.preimage_inter]
    exact hmp.measure_preimage (hs.inter hbox_meas).nullMeasurableSet
  have hstep2 :
      MeasurePreserving (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ (x i : UnitAddCircle))
        ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).restrict box)
        (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    rw [← pi_restrict_Ico_eq]
    refine ⟨measurable_pi_iff.mpr fun i ↦
      AddCircle.measurable_mk'.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi fun _ ↦ AddCircle.measurable_mk'.aemeasurable]
    congr 1
    funext i
    exact measurePreserving_coe_Ico_unitAddCircle.map_eq
  have hcomp :
      projTorus2 =
        WithLp.toLp 2 ∘ (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ (x i : UnitAddCircle)) ∘
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm := by
    ext x i
    rfl
  rw [hcomp]
  exact (measurePreserving_toLp_unitTorus2.comp hstep2).comp hstep1

/-- The `unitTorus2Measure` of a measurable set equals the Lebesgue volume of its preimage inside
the fundamental square `[-1/2, 1/2)²`. -/
theorem unitTorus2Measure_eq_volume_preimage {S : Set UnitTorus2} (hS : MeasurableSet S) :
    unitTorus2Measure S =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (projTorus2 ⁻¹' S ∩ fundamentalSquare) := by
  have h := measurePreserving_projTorus2_fundamentalSquare.measure_preimage hS.nullMeasurableSet
  rw [Measure.restrict_apply (measurable_projTorus2 hS)] at h
  exact h.symm

private lemma closedBall_zero_diff_fundamentalSquare_ae_empty {r : ℝ} (hr : r ≤ 1 / 2) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r \ fundamentalSquare) = 0 := by
  have hsub :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r \ fundamentalSquare ⊆
        {WithLp.toLp 2 ![1 / 2, (0 : ℝ)], WithLp.toLp 2 ![(0 : ℝ), 1 / 2]} := by
    intro x ⟨hxball, hxn⟩
    have hnorm : ‖x‖ ≤ 1 / 2 := by
      have : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hxball
      linarith
    have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← euclidean_norm_sq_eq]
      nlinarith [norm_nonneg x]
    have hx0_ge : -1 / 2 ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
    have hx0_le : x 0 ≤ 1 / 2 := by nlinarith [sq_nonneg (x 1)]
    have hx1_ge : -1 / 2 ≤ x 1 := by nlinarith [sq_nonneg (x 0)]
    have hx1_le : x 1 ≤ 1 / 2 := by nlinarith [sq_nonneg (x 0)]
    rw [mem_fundamentalSquare_iff] at hxn
    simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hxn
    rcases hxn with (h | h) | (h | h)
    · linarith
    · have hx0 : x 0 = 1 / 2 := le_antisymm hx0_le h
      have hx1 : x 1 = 0 := by nlinarith
      left
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · linarith
    · have hx1 : x 1 = 1 / 2 := le_antisymm hx1_le h
      have hx0 : x 0 = 0 := by nlinarith
      right
      ext i
      fin_cases i <;> simp [hx0, hx1]
  refine measure_mono_null hsub ?_
  exact (Set.toFinite _).countable.measure_zero _

private lemma volume_inter_fundamentalSquare_of_subset_closedBall
    {A : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ} (hr : r ≤ 1 / 2)
    (hA : A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (A ∩ fundamentalSquare) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) A := by
  have hdiff :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (A \ fundamentalSquare) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left hA)
      (closedBall_zero_diff_fundamentalSquare_ae_empty hr)
  have hle1 : volume (A ∩ fundamentalSquare) ≤ volume A := measure_mono Set.inter_subset_left
  have hle2 : volume A ≤ volume (A ∩ fundamentalSquare) := by
    calc volume A
        ≤ volume ((A ∩ fundamentalSquare) ∪ (A \ fundamentalSquare)) :=
          measure_mono fun x hx ↦ by
            by_cases h : x ∈ fundamentalSquare
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
      _ ≤ volume (A ∩ fundamentalSquare) + volume (A \ fundamentalSquare) :=
          measure_union_le _ _
      _ = volume (A ∩ fundamentalSquare) := by rw [hdiff, add_zero]
  exact le_antisymm hle1 hle2

/-- Exact area of a closed disk of radius `0 ≤ r ≤ 1/2` on `UnitTorus2`: `μ(B(x, r)) = π r²`. -/
theorem unitTorus2Measure_real_closedBall (x : UnitTorus2) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) :
    unitTorus2Measure.real (Metric.closedBall x r) = Real.pi * r ^ 2 := by
  rw [unitTorus2Measure_real_closedBall_eq_zero, measureReal_def,
    unitTorus2Measure_eq_volume_preimage Metric.isClosed_closedBall.measurableSet]
  have hpre :
      projTorus2 ⁻¹' Metric.closedBall (0 : UnitTorus2) r ∩ fundamentalSquare =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ fundamentalSquare := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall]
    constructor
    · rintro ⟨hz1, hz2⟩
      rw [dist_projTorus2_zero_of_mem_fundamentalSquare hz2, ← dist_zero_right] at hz1
      exact ⟨hz1, hz2⟩
    · rintro ⟨hz1, hz2⟩
      rw [dist_projTorus2_zero_of_mem_fundamentalSquare hz2, ← dist_zero_right]
      exact ⟨hz1, hz2⟩
  rw [hpre, volume_inter_fundamentalSquare_of_subset_closedBall hr Set.Subset.rfl,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- For radius `r ≥ 1/2`, every closed disk on `UnitTorus2` has measure at least `π / 4`. -/
theorem pi_div_four_le_unitTorus2Measure_real_closedBall (x : UnitTorus2) {r : ℝ}
    (hr : 1 / 2 ≤ r) :
    Real.pi / 4 ≤ unitTorus2Measure.real (Metric.closedBall x r) := by
  have hhalf := unitTorus2Measure_real_closedBall x (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
  have hmono :
      unitTorus2Measure.real (Metric.closedBall x (1 / 2)) ≤
        unitTorus2Measure.real (Metric.closedBall x r) :=
    measureReal_mono (Metric.closedBall_subset_closedBall hr)
  linarith

/-! ### Euclidean Two-Disk Lens Area Formula -/

private noncomputable def planarRotation (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![c * p 0 - s * p 1, s * p 0 + c * p 1]
  invFun p := WithLp.toLp 2 ![c * p 0 + s * p 1, -s * p 0 + c * p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a p := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv p := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination p 0 * hcs
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination p 1 * hcs
  right_inv p := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination p 0 * hcs
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination p 1 * hcs
  norm_map' p := by
    change ‖WithLp.toLp 2 ![c * p 0 - s * p 1, s * p 0 + c * p 1]‖ = ‖p‖
    have hsq :
        ‖WithLp.toLp 2 ![c * p 0 - s * p 1, s * p 0 + c * p 1]‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [euclidean_norm_sq_eq, euclidean_norm_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c * p 0 - s * p 1, s * p 0 + c * p 1]),
      norm_nonneg p]

private lemma intervalIntegral_sqrt_sub_sq {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (har : a ≤ r) :
    ∫ t in a..r, Real.sqrt (r ^ 2 - t ^ 2) =
      (r ^ 2 * (Real.pi / 2) - a * Real.sqrt (r ^ 2 - a ^ 2) -
        r ^ 2 * Real.arcsin (a / r)) / 2 := by
  let F : ℝ → ℝ := fun t ↦ (t * Real.sqrt (r ^ 2 - t ^ 2) + r ^ 2 * Real.arcsin (t / r)) / 2
  have hcont : ContinuousOn F (Set.Icc a r) := by
    refine Continuous.continuousOn ?_
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo a r, HasDerivAt F (Real.sqrt (r ^ 2 - t ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < r ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdiv_ne_neg : t / r ≠ -1 := by
      intro heq
      have : t = -r := by
        have := (div_eq_iff hr.ne').mp heq
        linarith
      linarith [ht.1]
    have hdiv_ne_one : t / r ≠ 1 := by
      intro heq
      have : t = r := by
        have := (div_eq_iff hr.ne').mp heq
        linarith
      linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ ↦ r ^ 2 - u ^ 2) (-(2 * t)) t := by
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa using hpow.const_sub (r ^ 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (r ^ 2 - u ^ 2))
        (-(2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2))) t :=
      h1.sqrt ht_pos.ne'
    have h3 : HasDerivAt (fun u : ℝ ↦ u * Real.sqrt (r ^ 2 - u ^ 2))
        (1 * Real.sqrt (r ^ 2 - t ^ 2) +
          t * (-(2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2)))) t :=
      (hasDerivAt_id t).mul h2
    have h4 : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) t :=
      (hasDerivAt_id t).div_const r
    have h5 : HasDerivAt (fun u : ℝ ↦ Real.arcsin (u / r))
        ((1 / Real.sqrt (1 - (t / r) ^ 2)) * (1 / r)) t :=
      HasDerivAt.comp (h₂ := Real.arcsin) t (Real.hasDerivAt_arcsin hdiv_ne_neg hdiv_ne_one) h4
    have h6 : HasDerivAt (fun u : ℝ ↦ r ^ 2 * Real.arcsin (u / r))
        (r ^ 2 * ((1 / Real.sqrt (1 - (t / r) ^ 2)) * (1 / r))) t :=
      h5.const_mul (r ^ 2)
    have h7 : HasDerivAt F
        ((1 * Real.sqrt (r ^ 2 - t ^ 2) + t * (-(2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2))) +
          r ^ 2 * ((1 / Real.sqrt (1 - (t / r) ^ 2)) * (1 / r))) / 2) t :=
      (h3.add h6).div_const 2
    convert h7 using 1
    have hsqrt_pos : 0 < Real.sqrt (r ^ 2 - t ^ 2) := Real.sqrt_pos.mpr ht_pos
    have hsqrt_div : Real.sqrt (1 - (t / r) ^ 2) = Real.sqrt (r ^ 2 - t ^ 2) / r := by
      have hrew : 1 - (t / r) ^ 2 = (r ^ 2 - t ^ 2) / r ^ 2 := by
        field_simp
      rw [hrew, Real.sqrt_div ht_pos.le, Real.sqrt_sq hr.le]
    rw [hsqrt_div]
    have hsq_sqrt : Real.sqrt (r ^ 2 - t ^ 2) ^ 2 = r ^ 2 - t ^ 2 := Real.sq_sqrt ht_pos.le
    field_simp [hsqrt_pos.ne', hr.ne']
    nlinarith [hsq_sqrt]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (r ^ 2 - t ^ 2)) volume a r :=
    (Continuous.intervalIntegrable (by fun_prop) a r)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le har hcont hderiv hint]
  simp only [F, sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self hr.ne', Real.arcsin_one]
  ring

private lemma volume_real_twoDisk_centered {r d : ℝ} (hr : 0 < r) (hd0 : 0 ≤ d)
    (hdr : d ≤ 2 * r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.closedBall (WithLp.toLp 2 ![-d / 2, (0 : ℝ)]) r ∩
        Metric.closedBall (WithLp.toLp 2 ![d / 2, (0 : ℝ)]) r) =
      r ^ 2 * (2 * Real.arccos (d / r / 2) - Real.sin (2 * Real.arccos (d / r / 2))) := by
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-d / 2, (0 : ℝ)]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d / 2, (0 : ℝ)]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let S : Set (ℝ × ℝ) := {p | (|p.1| + d / 2) ^ 2 + p.2 ^ 2 ≤ r ^ 2}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ (|p.1| + d / 2) ^ 2 + p.2 ^ 2 := by fun_prop
    exact isClosed_le hcont continuous_const |>.measurableSet
  have hpre : e ⁻¹' S = Metric.closedBall a r ∩ Metric.closedBall b r := by
    ext p
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall]
    have hpa : dist p a ≤ r ↔ (p 0 + d / 2) ^ 2 + p 1 ^ 2 ≤ r ^ 2 := by
      rw [← sq_le_sq₀ dist_nonneg hr.le, euclidean_dist_sq_eq]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
      rw [show p 0 - -d / 2 = p 0 + d / 2 by ring]
    have hpb : dist p b ≤ r ↔ (p 0 - d / 2) ^ 2 + p 1 ^ 2 ≤ r ^ 2 := by
      rw [← sq_le_sq₀ dist_nonneg hr.le, euclidean_dist_sq_eq]
      simp [b]
    change (|p 0| + d / 2) ^ 2 + p 1 ^ 2 ≤ r ^ 2 ↔ dist p a ≤ r ∧ dist p b ≤ r
    rw [hpa, hpb]
    rcases le_total 0 (p 0) with hp0 | hp0
    · rw [abs_of_nonneg hp0]
      constructor
      · intro h
        exact ⟨h, by nlinarith⟩
      · rintro ⟨h, _⟩
        exact h
    · rw [abs_of_nonpos hp0]
      constructor
      · intro h
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨_, h⟩
        nlinarith
  have hvol_eq :
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (Metric.closedBall a r ∩ Metric.closedBall b r) =
        (volume : Measure (ℝ × ℝ)) S := by
    rw [← hpre]
    exact he_mp.measure_preimage hS_meas.nullMeasurableSet
  rw [measureReal_def, hvol_eq, Measure.volume_eq_prod, Measure.prod_apply hS_meas]
  set h : ℝ := r - d / 2 with hh_def
  have hh0 : 0 ≤ h := by linarith
  let g : ℝ → ℝ := fun u ↦ 2 * Real.sqrt (r ^ 2 - (|u| + d / 2) ^ 2)
  have hfiber : ∀ u : ℝ, (volume : Measure ℝ) (Prod.mk u ⁻¹' S) = ENNReal.ofReal (g u) := by
    intro u
    by_cases hu : |u| ≤ h
    · have hrad : 0 ≤ r ^ 2 - (|u| + d / 2) ^ 2 := by
        have hle : |u| + d / 2 ≤ r := by linarith
        nlinarith [abs_nonneg u]
      let w := Real.sqrt (r ^ 2 - (|u| + d / 2) ^ 2)
      have hset : Prod.mk u ⁻¹' S = Set.Icc (-w) w := by
        ext v
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Icc]
        have hw : w ^ 2 = r ^ 2 - (|u| + d / 2) ^ 2 := Real.sq_sqrt hrad
        have hw0 : 0 ≤ w := Real.sqrt_nonneg _
        constructor
        · intro hv
          have hv2 : v ^ 2 ≤ w ^ 2 := by linarith
          exact abs_le.mp (by nlinarith [sq_abs v, abs_nonneg v])
        · rintro ⟨hv1, hv2⟩
          have hv2' : v ^ 2 ≤ w ^ 2 := by nlinarith
          linarith
      rw [hset, Real.volume_Icc]
      congr 1
      simp only [g, w]
      ring
    · have hneg : r ^ 2 - (|u| + d / 2) ^ 2 < 0 := by
        have hgt : r < |u| + d / 2 := by linarith
        nlinarith [abs_nonneg u]
      have hset : Prod.mk u ⁻¹' S = ∅ := by
        ext v
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_le]
        nlinarith [sq_nonneg v]
      rw [hset, measure_empty]
      simp [g, Real.sqrt_eq_zero_of_nonpos hneg.le]
  simp_rw [hfiber]
  have hg_zero : ∀ u : ℝ, u ∉ Set.Icc (-h) h → ENNReal.ofReal (g u) = 0 := by
    intro u hu
    have hgt : h < |u| := by
      by_contra hle
      push Not at hle
      exact hu (abs_le.mp hle)
    have hneg : r ^ 2 - (|u| + d / 2) ^ 2 < 0 := by
      have : r < |u| + d / 2 := by linarith
      nlinarith [abs_nonneg u]
    simp [g, Real.sqrt_eq_zero_of_nonpos hneg.le]
  have hlint_eq :
      (∫⁻ u : ℝ, ENNReal.ofReal (g u)) =
        ∫⁻ u in Set.Icc (-h) h, ENNReal.ofReal (g u) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Icc (-h) h
    · simp [hu]
    · simp [hu, hg_zero u hu]
  rw [hlint_eq]
  have hg_cont : Continuous g := by fun_prop
  have hg_int : IntegrableOn g (Set.Icc (-h) h) volume :=
    hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hg_nonneg : ∀ᵐ u ∂volume.restrict (Set.Icc (-h) h), 0 ≤ g u :=
    Filter.Eventually.of_forall fun u ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun u _ ↦ by positivity)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hsplit :
      ∫ u in (-h)..h, g u = (∫ u in (-h)..0, g u) + ∫ u in 0..h, g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-h) 0) (hg_cont.intervalIntegrable 0 h)).symm
  have hsym : ∫ u in (-h)..0, g u = ∫ u in 0..h, g u := by
    have hneg := intervalIntegral.integral_comp_neg g (a := 0) (b := h)
    have heven : (fun u : ℝ ↦ g (-u)) = g := by
      ext u
      simp [g]
    rw [heven, neg_zero] at hneg
    exact hneg.symm
  rw [hsplit, hsym]
  have hpos_eq :
      ∫ u in (0 : ℝ)..h, g u = 2 * ∫ u in (0 : ℝ)..h, Real.sqrt (r ^ 2 - (u + d / 2) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hh0] at hu
    simp [g, abs_of_nonneg hu.1]
  rw [hpos_eq]
  have hshift :
      ∫ u in (0 : ℝ)..h, Real.sqrt (r ^ 2 - (u + d / 2) ^ 2) =
        ∫ t in (d / 2)..r, Real.sqrt (r ^ 2 - t ^ 2) := by
    have hs := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ Real.sqrt (r ^ 2 - t ^ 2)) (d / 2) (a := 0) (b := h)
    simpa [h] using hs
  rw [hshift, intervalIntegral_sqrt_sub_sq hr (by linarith) (by linarith)]
  set s : ℝ := d / r / 2
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    rw [div_le_one (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hr]
    linarith
  have hd_eq : d / 2 = r * s := by
    simp only [s]
    field_simp [hr.ne']
  have hsqrt_eq : Real.sqrt (r ^ 2 - (d / 2) ^ 2) = r * Real.sqrt (1 - s ^ 2) := by
    rw [hd_eq, show r ^ 2 - (r * s) ^ 2 = r ^ 2 * (1 - s ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have harcsin_eq : d / 2 / r = s := by
    simp only [s]
    ring
  rw [hsqrt_eq, harcsin_eq, Real.arccos_eq_pi_div_two_sub_arcsin, Real.sin_two_mul,
    ← Real.arccos_eq_pi_div_two_sub_arcsin, Real.sin_arccos,
    Real.cos_arccos (by linarith) hs1, Real.arccos_eq_pi_div_two_sub_arcsin, hd_eq]
  ring

/-- Exact area of the intersection of two closed Euclidean disks of radius `r > 0` in `ℝ²` whose
centers are at distance at most `2 * r`. -/
theorem euclidean_twoDisk_inter_volume_real (x y : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (hxy : dist x y ≤ 2 * r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.closedBall x r ∩ Metric.closedBall y r) =
      r ^ 2 * (2 * Real.arccos (dist x y / r / 2) -
        Real.sin (2 * Real.arccos (dist x y / r / 2))) := by
  by_cases hEq : x = y
  · subst hEq
    simp only [dist_self, zero_div, Real.arccos_zero]
    rw [Set.inter_self, measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2, Real.sin_pi]
    ring
  · set d : ℝ := dist x y
    have hd : 0 < d := dist_pos.mpr hEq
    let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (x + y)
    let e₁ : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (y - x)
    have he₁_norm : ‖e₁‖ = 1 := by
      simp only [e₁, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd]
      rw [← dist_eq_norm, dist_comm]
      exact inv_mul_cancel₀ hd.ne'
    have hcs : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
      rw [← euclidean_norm_sq_eq, he₁_norm, one_pow]
    let R := planarRotation (e₁ 0) (e₁ 1) hcs
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ R p + m
    have hT_mp : MeasurePreserving T volume volume :=
      (measurePreserving_add_right volume m).comp R.measurePreserving
    have hT_dist : ∀ p q, dist (T p) (T q) = dist p q := by
      intro p q
      simp only [T, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, R.norm_map]
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-d / 2, (0 : ℝ)]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d / 2, (0 : ℝ)]
    have hTa : T a = x := by
      ext i
      fin_cases i <;>
        simp [T, R, planarRotation, a, m, e₁] <;> field_simp [hd.ne'] <;> ring
    have hTb : T b = y := by
      ext i
      fin_cases i <;>
        simp [T, R, planarRotation, b, m, e₁] <;> field_simp [hd.ne'] <;> ring
    have hpre :
        T ⁻¹' (Metric.closedBall x r ∩ Metric.closedBall y r) =
          Metric.closedBall a r ∩ Metric.closedBall b r := by
      ext p
      simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_closedBall, ← hTa, ← hTb,
        hT_dist]
    have hmeas : MeasurableSet (Metric.closedBall x r ∩ Metric.closedBall y r) :=
      Metric.isClosed_closedBall.measurableSet.inter Metric.isClosed_closedBall.measurableSet
    have hvol := hT_mp.measure_preimage hmeas.nullMeasurableSet
    rw [hpre] at hvol
    rw [measureReal_def, ← hvol, ← measureReal_def]
    exact volume_real_twoDisk_centered hr hd.le hxy

/-! ### Torus Common and Exclusive Region Measures -/

private lemma commonRegionProb_eq_zero_sub (x y : UnitTorus2) (r : ℝ) :
    commonRegionProb x y r = commonRegionProb 0 (y - x) r := by
  rw [commonRegionProb_def, commonRegionProb_def]
  have hpre : (fun z : UnitTorus2 ↦ x + z) ⁻¹' commonRegion x y r = commonRegion 0 (y - x) r := by
    ext z
    simp only [Set.mem_preimage, mem_commonRegion_iff]
    have h1 : dist (x + z) x = dist z 0 := by
      rw [dist_eq_norm, dist_eq_norm]
      have : x + z - x = z - 0 := by abel
      rw [this]
    have h2 : dist (x + z) y = dist z (y - x) := by
      rw [dist_eq_norm, dist_eq_norm]
      have : x + z - y = z - (y - x) := by abel
      rw [this]
    rw [h1, h2]
  have hmeas := (measurePreserving_add_left_unitTorus2 x).measure_preimage
    (measurableSet_commonRegion x y r).nullMeasurableSet
  rw [hpre] at hmeas
  simp [Measure.real, hmeas]

/-- Lower bound on the common region measure on `UnitTorus2` by the Euclidean two-disk lens area
for all radii `0 < r ≤ 1/2` and `dist x y ≤ r`. -/
theorem torus_commonRegionProb_ge_lens {x y : UnitTorus2} {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) (hxy : dist x y ≤ r) :
    r ^ 2 * (2 * Real.arccos (dist x y / r / 2) -
        Real.sin (2 * Real.arccos (dist x y / r / 2))) ≤
      commonRegionProb x y r := by
  rw [commonRegionProb_eq_zero_sub]
  let y' : EuclideanSpace ℝ (Fin 2) := liftTorus2 (y - x)
  have hy'_dist : dist (0 : EuclideanSpace ℝ (Fin 2)) y' = dist x y := by
    rw [dist_zero_left, norm_liftTorus2, dist_zero_right, ← dist_eq_norm, dist_comm]
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ Metric.closedBall y' r
  have hA_sub : A ⊆ projTorus2 ⁻¹' commonRegion 0 (y - x) r := by
    intro z ⟨hz0, hzy⟩
    rw [Set.mem_preimage, mem_commonRegion_iff]
    refine ⟨?_, ?_⟩
    · calc dist (projTorus2 z) 0
          = dist (projTorus2 z) (projTorus2 0) := by rw [projTorus2_zero]
        _ ≤ dist z 0 := dist_projTorus2_le z 0
        _ ≤ r := by simpa [Metric.mem_closedBall] using hz0
    · calc dist (projTorus2 z) (y - x)
          = dist (projTorus2 z) (projTorus2 y') := by rw [projTorus2_liftTorus2]
        _ ≤ dist z y' := dist_projTorus2_le z y'
        _ ≤ r := by simpa [Metric.mem_closedBall] using hzy
  have hvol_le :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) A ≤
        unitTorus2Measure (commonRegion 0 (y - x) r) := by
    rw [unitTorus2Measure_eq_volume_preimage (measurableSet_commonRegion 0 (y - x) r),
      ← volume_inter_fundamentalSquare_of_subset_closedBall hr Set.inter_subset_left]
    exact measure_mono (Set.inter_subset_inter_left fundamentalSquare hA_sub)
  have hreal_le :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real A ≤
        commonRegionProb 0 (y - x) r := by
    rw [commonRegionProb_def, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hvol_le
  have hA_val := euclidean_twoDisk_inter_volume_real 0 y' hr0 (by linarith)
  rw [hy'_dist] at hA_val
  linarith

/-- Exact lens-area formula for the common region measure on `UnitTorus2` when `0 < r ≤ 1/3` and
`dist x y ≤ r`. -/
theorem torus_commonRegionProb_eq_lens {x y : UnitTorus2} {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 3) (hxy : dist x y ≤ r) :
    commonRegionProb x y r =
      r ^ 2 * (2 * Real.arccos (dist x y / r / 2) -
        Real.sin (2 * Real.arccos (dist x y / r / 2))) := by
  refine le_antisymm ?_ (torus_commonRegionProb_ge_lens hr0 (by linarith) hxy)
  rw [commonRegionProb_eq_zero_sub]
  let y' : EuclideanSpace ℝ (Fin 2) := liftTorus2 (y - x)
  have hy'_norm : ‖y'‖ ≤ r := by
    rw [norm_liftTorus2, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hxy
  have hy'_dist : dist (0 : EuclideanSpace ℝ (Fin 2)) y' = dist x y := by
    rw [dist_zero_left, norm_liftTorus2, dist_zero_right, ← dist_eq_norm, dist_comm]
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ Metric.closedBall y' r
  let exc : Set (EuclideanSpace ℝ (Fin 2)) :=
    {WithLp.toLp 2 ![1 / 3, (0 : ℝ)], WithLp.toLp 2 ![-1 / 3, (0 : ℝ)],
     WithLp.toLp 2 ![(0 : ℝ), 1 / 3], WithLp.toLp 2 ![(0 : ℝ), -1 / 3]}
  have hsub : projTorus2 ⁻¹' commonRegion 0 (y - x) r ∩ fundamentalSquare ⊆ A ∪ exc := by
    intro z ⟨hz_com, hz_sq⟩
    rw [Set.mem_preimage, mem_commonRegion_iff] at hz_com
    have hz_norm : ‖z‖ ≤ r := by
      rw [← dist_projTorus2_zero_of_mem_fundamentalSquare hz_sq]
      exact hz_com.1
    have hz_ball0 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm
    have hz_d : dist (projTorus2 z) (projTorus2 y') ≤ r := by
      simpa [y', projTorus2_liftTorus2] using hz_com.2
    have hcoord_le : ∀ (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |u i| ≤ ‖u‖ := by
      intro u i
      have hsq : u i ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [euclidean_norm_sq_eq]
        fin_cases i
        · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (u 1)]
        · simp only [Fin.mk_one]; nlinarith [sq_nonneg (u 0)]
      nlinarith [sq_abs (u i), abs_nonneg (u i), norm_nonneg u]
    have hwrap : ∀ (i : Fin 2), round (z i - y' i) ≠ 0 → |z i| = 1 / 3 := by
      intro i hki
      set ki : ℤ := round (z i - y' i)
      have hki_ge : (1 : ℝ) ≤ |(ki : ℝ)| := by exact_mod_cast Int.one_le_abs hki
      have hdi_eq : dist (projTorus2 z i) (projTorus2 y' i) = |z i - y' i - ki| := by
        rw [projTorus2_apply, projTorus2_apply, dist_eq_norm, ← AddCircle.coe_sub,
          UnitAddCircle.norm_eq]
      have hdi_le : |z i - y' i - ki| ≤ r := by
        rw [← hdi_eq]
        have hsq : dist (projTorus2 z i) (projTorus2 y' i) ^ 2 ≤ r ^ 2 := by
          have := unitTorus2_dist_sq_eq (projTorus2 z) (projTorus2 y')
          fin_cases i
          · simp only [Fin.zero_eta]
            nlinarith [sq_nonneg (dist (projTorus2 z 1) (projTorus2 y' 1)),
              dist_nonneg (x := projTorus2 z) (y := projTorus2 y')]
          · simp only [Fin.mk_one]
            nlinarith [sq_nonneg (dist (projTorus2 z 0) (projTorus2 y' 0)),
              dist_nonneg (x := projTorus2 z) (y := projTorus2 y')]
        nlinarith [dist_nonneg (x := projTorus2 z i) (y := projTorus2 y' i)]
      have htri : |(ki : ℝ)| ≤ |z i| + |y' i| + |z i - y' i - ki| := by
        have hrew : (ki : ℝ) = (z i - y' i) - (z i - y' i - ki) := by ring
        calc |(ki : ℝ)| = |(z i - y' i) - (z i - y' i - ki)| := by conv_lhs => rw [hrew]
          _ ≤ |z i - y' i| + |z i - y' i - ki| := abs_sub _ _
          _ ≤ |z i| + |y' i| + |z i - y' i - ki| := by linarith [abs_sub (z i) (y' i)]
      linarith [(hcoord_le z i).trans hz_norm, (hcoord_le y' i).trans hy'_norm]
    by_cases hk0 : round (z 0 - y' 0) = 0
    · by_cases hk1 : round (z 1 - y' 1) = 0
      · left
        refine ⟨hz_ball0, ?_⟩
        rw [Metric.mem_closedBall]
        have hsq : dist z y' ^ 2 ≤ r ^ 2 := by
          rw [euclidean_dist_sq_eq]
          have hd0 : (z 0 - y' 0) ^ 2 = dist (projTorus2 z 0) (projTorus2 y' 0) ^ 2 := by
            rw [projTorus2_apply, projTorus2_apply, dist_eq_norm, ← AddCircle.coe_sub,
              UnitAddCircle.norm_eq, hk0]
            simp [sq_abs]
          have hd1 : (z 1 - y' 1) ^ 2 = dist (projTorus2 z 1) (projTorus2 y' 1) ^ 2 := by
            rw [projTorus2_apply, projTorus2_apply, dist_eq_norm, ← AddCircle.coe_sub,
              UnitAddCircle.norm_eq, hk1]
            simp [sq_abs]
          rw [hd0, hd1, ← unitTorus2_dist_sq_eq]
          nlinarith [dist_nonneg (x := projTorus2 z) (y := projTorus2 y')]
        nlinarith [dist_nonneg (x := z) (y := y')]
      · right
        have hz1_abs : |z 1| = 1 / 3 := hwrap 1 hk1
        have hz0_eq : z 0 = 0 := by
          have hnsq : z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2 := by
            rw [← euclidean_norm_sq_eq]; nlinarith [norm_nonneg z]
          have hz1_sq : z 1 ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [← sq_abs, hz1_abs]
          nlinarith
        rcases eq_or_eq_neg_of_abs_eq hz1_abs with hz1_eq | hz1_eq
        · right; right; left; ext i; fin_cases i <;> simp [hz0_eq, hz1_eq]
        · right; right; right; ext i; fin_cases i <;> simp [hz0_eq, hz1_eq]; norm_num
    · right
      have hz0_abs : |z 0| = 1 / 3 := hwrap 0 hk0
      have hz1_eq : z 1 = 0 := by
        have hnsq : z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2 := by
          rw [← euclidean_norm_sq_eq]; nlinarith [norm_nonneg z]
        have hz0_sq : z 0 ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [← sq_abs, hz0_abs]
        nlinarith
      rcases eq_or_eq_neg_of_abs_eq hz0_abs with hz0_eq | hz0_eq
      · left; ext i; fin_cases i <;> simp [hz0_eq, hz1_eq]
      · right; left; ext i; fin_cases i <;> simp [hz0_eq, hz1_eq]; norm_num
  have hexc_zero : (volume : Measure (EuclideanSpace ℝ (Fin 2))) exc = 0 :=
    (Set.toFinite exc).countable.measure_zero _
  have hvol_le :
      unitTorus2Measure (commonRegion 0 (y - x) r) ≤
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) A := by
    rw [unitTorus2Measure_eq_volume_preimage (measurableSet_commonRegion 0 (y - x) r)]
    calc (volume : Measure (EuclideanSpace ℝ (Fin 2)))
            (projTorus2 ⁻¹' commonRegion 0 (y - x) r ∩ fundamentalSquare)
        ≤ volume (A ∪ exc) := measure_mono hsub
      _ ≤ volume A + volume exc := measure_union_le _ _
      _ = volume A := by rw [hexc_zero, add_zero]
  have hA_ne_top : (volume : Measure (EuclideanSpace ℝ (Fin 2))) A ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hreal_le :
      commonRegionProb 0 (y - x) r ≤ (volume : Measure (EuclideanSpace ℝ (Fin 2))).real A := by
    rw [commonRegionProb_def, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono hA_ne_top hvol_le
  have hA_val := euclidean_twoDisk_inter_volume_real 0 y' hr0 (by linarith)
  rw [hy'_dist] at hA_val
  linarith

/-- Repaired exact formula for the common region probability in terms of expected average degree
`δbar = (n - 1) π r²`, valid for `0 < r ≤ 1/3` and `dist x y ≤ r`. -/
theorem torus_commonRegionProb_eq {n : ℕ} (hn : 2 ≤ n) {r δbar : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 3) (hδ : δbar = ((n : ℝ) - 1) * Real.pi * r ^ 2)
    {x y : UnitTorus2} (hxy : dist x y ≤ r) :
    commonRegionProb x y r =
      δbar / (((n : ℝ) - 1) * Real.pi) *
        (2 * Real.arccos (dist x y / r / 2) -
          Real.sin (2 * Real.arccos (dist x y / r / 2))) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcoef : δbar / (((n : ℝ) - 1) * Real.pi) = r ^ 2 := by
    rw [hδ]
    field_simp [hn1.ne', Real.pi_pos.ne']
  rw [hcoef]
  exact torus_commonRegionProb_eq_lens hr0 hr hxy

/-- Exact formula for the exclusive region probability in terms of expected average degree
`δbar = (n - 1) π r²`, valid for all `0 ≤ r ≤ 1/2`. -/
theorem torus_exclRegionProb_eq {n : ℕ} (hn : 2 ≤ n) {r δbar : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hδ : δbar = ((n : ℝ) - 1) * Real.pi * r ^ 2)
    (x y : UnitTorus2) :
    exclRegionProb x y r = δbar / ((n : ℝ) - 1) - commonRegionProb x y r := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcoef : δbar / ((n : ℝ) - 1) = Real.pi * r ^ 2 := by
    rw [hδ]
    field_simp [hn1.ne']
  have hpart := commonRegionProb_add_exclRegionProb x y r
  rw [unitTorus2Measure_real_closedBall x hr0 hr] at hpart
  linarith

/-- Wrap-around counterexample for `1/3 < r ≤ 1/2`: at `r = 2/5`, `x = 0`, and
`y = projTorus2 (2/5, 0)`, we have `dist x y = 2/5 = r` while `commonRegionProb x y r` is strictly
larger than the Euclidean lens area. -/
theorem torus_commonRegionProb_counterexample :
    dist (0 : UnitTorus2) (projTorus2 (WithLp.toLp 2 ![2 / 5, (0 : ℝ)])) = 2 / 5 ∧
      (2 / 5 : ℝ) ^ 2 * (2 * Real.arccos (1 / 2) - Real.sin (2 * Real.arccos (1 / 2))) <
        commonRegionProb 0 (projTorus2 (WithLp.toLp 2 ![2 / 5, (0 : ℝ)])) (2 / 5) := by
  let y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, (0 : ℝ)]
  let y : UnitTorus2 := projTorus2 y'
  have hy'_sq : y' ∈ fundamentalSquare := by
    rw [mem_fundamentalSquare_iff]
    constructor <;> simp [y'] <;> norm_num
  have hnorm_y' : ‖y'‖ = 2 / 5 := by
    have hsq : ‖y'‖ ^ 2 = (2 / 5 : ℝ) ^ 2 := by rw [euclidean_norm_sq_eq]; simp [y']
    nlinarith [norm_nonneg y']
  have hdist : dist (0 : UnitTorus2) y = 2 / 5 := by
    rw [dist_comm, dist_projTorus2_zero_of_mem_fundamentalSquare hy'_sq, hnorm_y']
  refine ⟨hdist, ?_⟩
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 / 5) ∩ Metric.closedBall y' (2 / 5)
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-7 / 20, (0 : ℝ)]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c (1 / 40)
  have hU_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))) U :=
    Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self (by norm_num)⟩
  have hcoord : ∀ z ∈ U, |z 0 - (-7 / 20 : ℝ)| < 1 / 40 ∧ |z 1| < 1 / 40 := by
    intro z hz
    have hzc : dist z c < 1 / 40 := by simpa [U, Metric.mem_ball] using hz
    have hsq : (z 0 - (-7 / 20 : ℝ)) ^ 2 + z 1 ^ 2 < (1 / 40 : ℝ) ^ 2 := by
      have hdsq : dist z c ^ 2 = (z 0 - (-7 / 20 : ℝ)) ^ 2 + z 1 ^ 2 := by
        rw [euclidean_dist_sq_eq]; simp [c]
      nlinarith [dist_nonneg (x := z) (y := c)]
    exact ⟨by nlinarith [sq_abs (z 0 - (-7 / 20 : ℝ)), abs_nonneg (z 0 - (-7 / 20 : ℝ)),
        sq_nonneg (z 1)],
      by nlinarith [sq_abs (z 1), abs_nonneg (z 1), sq_nonneg (z 0 - (-7 / 20 : ℝ))]⟩
  have hU_sq : U ⊆ fundamentalSquare := by
    intro z hz
    obtain ⟨h0, h1⟩ := hcoord z hz
    rw [abs_lt] at h0 h1
    rw [mem_fundamentalSquare_iff]
    constructor <;> constructor <;> linarith
  have hU_pre : U ⊆ projTorus2 ⁻¹' commonRegion 0 y (2 / 5) := by
    intro z hz
    obtain ⟨h0, h1⟩ := hcoord z hz
    rw [abs_lt] at h0 h1
    rw [Set.mem_preimage, mem_commonRegion_iff]
    refine ⟨?_, ?_⟩
    · have hz_norm : dist z 0 ≤ 2 / 5 := by
        have hsq : dist z 0 ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
          rw [euclidean_dist_sq_eq]; simp only [PiLp.zero_apply, sub_zero]; nlinarith
        nlinarith [dist_nonneg (x := z) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
      calc dist (projTorus2 z) 0 = dist (projTorus2 z) (projTorus2 0) := by rw [projTorus2_zero]
        _ ≤ dist z 0 := dist_projTorus2_le z 0
        _ ≤ 2 / 5 := hz_norm
    · let yw : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 5, (0 : ℝ)]
      have hyw : projTorus2 yw = y := by
        ext i; fin_cases i
        · simp only [projTorus2_apply, y, y', yw]
          rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
          exact ⟨-1, by norm_num⟩
        · simp [projTorus2_apply, y, y', yw]
      have hzw : dist z yw ≤ 2 / 5 := by
        have hsq : dist z yw ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
          rw [euclidean_dist_sq_eq]
          simp only [yw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            sub_zero]
          nlinarith
        nlinarith [dist_nonneg (x := z) (y := yw)]
      calc dist (projTorus2 z) y = dist (projTorus2 z) (projTorus2 yw) := by rw [hyw]
        _ ≤ dist z yw := dist_projTorus2_le z yw
        _ ≤ 2 / 5 := hzw
  have hA_pre : A ⊆ projTorus2 ⁻¹' commonRegion 0 y (2 / 5) := by
    intro z ⟨hz0, hzy⟩
    rw [Set.mem_preimage, mem_commonRegion_iff]
    exact ⟨by rw [← projTorus2_zero]; exact (dist_projTorus2_le z 0).trans hz0,
      (dist_projTorus2_le z y').trans hzy⟩
  have hdisj : Disjoint (A ∩ fundamentalSquare) U := by
    rw [Set.disjoint_left]
    intro z hzA hzU
    obtain ⟨h0, _⟩ := hcoord z hzU
    rw [abs_lt] at h0
    have hzy : dist z y' ≤ 2 / 5 := by simpa [A, Metric.mem_closedBall] using hzA.1.2
    have hsq : (z 0 - 2 / 5) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
      have := euclidean_dist_sq_eq z y'
      simp only [y', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_zero] at this
      nlinarith [sq_nonneg (z 1), dist_nonneg (x := z) (y := y')]
    nlinarith
  have hsub_union :
      (A ∩ fundamentalSquare) ∪ U ⊆
        projTorus2 ⁻¹' commonRegion 0 y (2 / 5) ∩ fundamentalSquare :=
    Set.union_subset (Set.inter_subset_inter_left fundamentalSquare hA_pre)
      (Set.subset_inter hU_pre hU_sq)
  have hvol_add :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) A +
          (volume : Measure (EuclideanSpace ℝ (Fin 2))) U ≤
        unitTorus2Measure (commonRegion 0 y (2 / 5)) := by
    rw [unitTorus2Measure_eq_volume_preimage (measurableSet_commonRegion 0 y (2 / 5)),
      ← volume_inter_fundamentalSquare_of_subset_closedBall (by norm_num : (2 / 5 : ℝ) ≤ 1 / 2)
        Set.inter_subset_left,
      ← measure_union hdisj Metric.isOpen_ball.measurableSet]
    exact measure_mono hsub_union
  have htop : unitTorus2Measure (commonRegion 0 y (2 / 5)) ≠ ∞ := measure_ne_top _ _
  have hA_top : (volume : Measure (EuclideanSpace ℝ (Fin 2))) A ≠ ∞ :=
    ne_top_of_le_ne_top htop (le_trans le_self_add hvol_add)
  have hU_top : (volume : Measure (EuclideanSpace ℝ (Fin 2))) U ≠ ∞ :=
    ne_top_of_le_ne_top htop (le_trans le_add_self hvol_add)
  have hreal_lt :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real A < commonRegionProb 0 y (2 / 5) := by
    rw [commonRegionProb_def, measureReal_def, measureReal_def]
    have h1 := ENNReal.toReal_mono htop hvol_add
    rw [ENNReal.toReal_add hA_top hU_top] at h1
    have hU_real_pos : 0 < ((volume : Measure (EuclideanSpace ℝ (Fin 2))) U).toReal :=
      ENNReal.toReal_pos hU_pos.ne' hU_top
    linarith
  have hdy' : dist (0 : EuclideanSpace ℝ (Fin 2)) y' = 2 / 5 := by
    rw [dist_zero_left, hnorm_y']
  have hA_val :=
    euclidean_twoDisk_inter_volume_real 0 y' (by norm_num : (0 : ℝ) < 2 / 5) (by linarith)
  rw [hdy'] at hA_val
  norm_num at hA_val
  linarith

/-! ### Probability That the Common Region Dominates Each Exclusive Region -/

/-- Trigonometric lower bound: for `0 ≤ τ ≤ 4/5`,
`2 arccos(τ / 2) - sin(2 arccos(τ / 2)) ≥ π / 2`. -/
theorem two_arccos_sub_sin_ge_half_pi {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 4 / 5) :
    Real.pi / 2 ≤
      2 * Real.arccos (τ / 2) - Real.sin (2 * Real.arccos (τ / 2)) := by
  have hf_mono : Monotone fun θ : ℝ ↦ θ - Real.sin θ := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun θ ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ t - Real.sin t) (1 - Real.cos θ) θ :=
      (hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)
    rw [hd.deriv]
    linarith [Real.cos_le_one θ]
  have harccos_le : Real.arccos (2 / 5) ≤ Real.arccos (τ / 2) :=
    Real.strictAntiOn_arccos.antitoneOn ⟨by linarith [hτ0], by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by linarith)
  have hstep :
      2 * Real.arccos (2 / 5) - Real.sin (2 * Real.arccos (2 / 5)) ≤
        2 * Real.arccos (τ / 2) - Real.sin (2 * Real.arccos (τ / 2)) :=
    hf_mono (by linarith)
  have hsin_val :
      Real.sin (2 * Real.arccos (2 / 5)) = (4 / 25 : ℝ) * Real.sqrt 21 := by
    rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos (by norm_num) (by norm_num)]
    have hsqrt : Real.sqrt (1 - (2 / 5 : ℝ) ^ 2) = Real.sqrt 21 / 5 := by
      rw [show (1 - (2 / 5 : ℝ) ^ 2) = 21 / 5 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    ring
  have hsqrt21 : Real.sqrt 21 ≤ 4583 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsin_lb : (2 / 5 : ℝ) ≤ Real.sin (412 / 1000) := by
    have hgt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 412 / 1000)
    linarith [show (2 / 5 : ℝ) ≤ 412 / 1000 - (412 / 1000 : ℝ) ^ 3 / 6 by norm_num]
  have harcsin_ub : Real.arcsin (2 / 5) ≤ 412 / 1000 := by
    have hle := Real.arcsin_le_arcsin hsin_lb
    rw [Real.arcsin_sin (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_gt_d4])] at hle
    exact hle
  have hpi := Real.pi_gt_d4
  rw [hsin_val, Real.arccos_eq_pi_div_two_sub_arcsin] at hstep
  linarith

/-- For radius `r ≥ 1/2`, the common region always has measure at least as large as each exclusive
region regardless of the centers `x` and `y`. -/
theorem exclRegionProb_le_commonRegionProb_of_half_le (x y : UnitTorus2) {r : ℝ}
    (hr : 1 / 2 ≤ r) :
    exclRegionProb x y r ≤ commonRegionProb x y r := by
  have hsum := regionProbs_sum_eq_one x y r
  have hcomm := exclRegionProb_comm y x r
  have hout := outerRegionProb_nonneg x y r
  have hdisk := commonRegionProb_add_exclRegionProb x y r
  have hlb := pi_div_four_le_unitTorus2Measure_real_closedBall x hr
  have hpi := Real.pi_gt_d4
  linarith

/-- Pointwise geometric criterion: whenever `0 < r` and `dist x y ≤ 4/5 * r`, the common region
is at least as large as the exclusive region. -/
theorem exclRegionProb_le_commonRegionProb_of_dist_le {x y : UnitTorus2} {r : ℝ}
    (hr : 0 < r) (hxy : dist x y ≤ 4 / 5 * r) :
    exclRegionProb x y r ≤ commonRegionProb x y r := by
  rcases le_or_gt r (1 / 2) with hle | hgt
  · have hτ0 : 0 ≤ dist x y / r := div_nonneg dist_nonneg hr.le
    have hτ : dist x y / r ≤ 4 / 5 := (div_le_iff₀ hr).mpr hxy
    have htrig := two_arccos_sub_sin_ge_half_pi hτ0 hτ
    have hge := torus_commonRegionProb_ge_lens hr hle (by linarith)
    have hcommon_lb : r ^ 2 * (Real.pi / 2) ≤ commonRegionProb x y r :=
      le_trans (mul_le_mul_of_nonneg_left htrig (sq_nonneg r)) hge
    have hpart := commonRegionProb_add_exclRegionProb x y r
    rw [unitTorus2Measure_real_closedBall x hr.le hle] at hpart
    linarith
  · exact exclRegionProb_le_commonRegionProb_of_half_le x y hgt.le

private lemma uniformSampleMeasure_dist_le (n : ℕ) {u v : Fin n} (huv : u ≠ v) (s : ℝ) :
    ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
      {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ s} =
      unitTorus2Measure (Metric.closedBall (0 : UnitTorus2) s) := by
  let μ := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
  have hind : IndepFun (fun Ψ : Fin n → UnitTorus2 ↦ Ψ u) (fun Ψ ↦ Ψ v) μ :=
    (ProbabilityTheory.iIndepFun_eval_uniformSampleMeasure unitTorus2Measure).indepFun huv
  have hmap :
      μ.map (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u, Ψ v)) =
        unitTorus2Measure.prod unitTorus2Measure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply u).aemeasurable (measurable_pi_apply v).aemeasurable).mp hind,
      (ProbabilityTheory.measurePreserving_eval_uniformSampleMeasure unitTorus2Measure u).map_eq,
      (ProbabilityTheory.measurePreserving_eval_uniformSampleMeasure unitTorus2Measure v).map_eq]
  let D : Set (UnitTorus2 × UnitTorus2) := {p | dist p.1 p.2 ≤ s}
  have hD_meas : MeasurableSet D :=
    (isClosed_le continuous_dist continuous_const).measurableSet
  have hpre :
      (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u, Ψ v)) ⁻¹' D =
        {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ s} := rfl
  have hmeas_pair : Measurable fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u, Ψ v) :=
    (measurable_pi_apply u).prodMk (measurable_pi_apply v)
  calc μ {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ s}
      = (μ.map (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u, Ψ v))) D := by
        rw [Measure.map_apply hmeas_pair hD_meas, hpre]
    _ = (unitTorus2Measure.prod unitTorus2Measure) D := by rw [hmap]
    _ = ∫⁻ x : UnitTorus2, unitTorus2Measure (Prod.mk x ⁻¹' D) ∂unitTorus2Measure :=
        Measure.prod_apply hD_meas
    _ = ∫⁻ _x : UnitTorus2,
          unitTorus2Measure (Metric.closedBall (0 : UnitTorus2) s) ∂unitTorus2Measure := by
        refine lintegral_congr fun x ↦ ?_
        have hball : Prod.mk x ⁻¹' D = Metric.closedBall x s := by
          ext y
          simp [D, Metric.mem_closedBall, dist_comm]
        rw [hball, unitTorus2Measure_closedBall_eq_zero]
    _ = unitTorus2Measure (Metric.closedBall (0 : UnitTorus2) s) := by simp

/-- For distinct vertices `u ≠ v` drawn independently and uniformly on `UnitTorus2`, the
probability that `dist (Ψ u) (Ψ v) ≤ s` equals the measure of a closed disk of radius `s`. -/
theorem uniformSampleMeasure_real_dist_le (n : ℕ) {u v : Fin n} (huv : u ≠ v) (s : ℝ) :
    (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).real
      {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ s} =
      unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) s) := by
  simp [Measure.real, uniformSampleMeasure_dist_le n huv s]

/-- Ratio form of the large-shared-area bound for random geometric graphs on `UnitTorus2`:
the joint probability that `{u, v}` is an edge and `μ(R_{u \ v}) ≤ μ(R_{u ∩ v})` is at least
`(4/5)²` times the edge probability. -/
theorem prob_adj_and_commonRegion_ge_exclRegion (n : ℕ) {u v : Fin n} (huv : u ≠ v)
    {r : ℝ} (hr : 0 < r) :
    (4 / 5 : ℝ) ^ 2 *
        (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).real
          {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v} ≤
      (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).real
        {Ψ : Fin n → UnitTorus2 |
          (SimpleGraph.geometricGraph Ψ r).Adj u v ∧
            exclRegionProb (Ψ u) (Ψ v) r ≤ commonRegionProb (Ψ u) (Ψ v) r} := by
  let μ := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
  have hadj_eq :
      {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v} =
        {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ r} := by
    ext Ψ
    simp [SimpleGraph.geometricGraph_adj, huv]
  rcases le_or_gt r (1 / 2) with hle | hgt
  · have hsub :
        {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ 4 / 5 * r} ⊆
          {Ψ : Fin n → UnitTorus2 |
            (SimpleGraph.geometricGraph Ψ r).Adj u v ∧
              exclRegionProb (Ψ u) (Ψ v) r ≤ commonRegionProb (Ψ u) (Ψ v) r} := by
      intro Ψ hΨ
      dsimp only [Set.mem_ofPred_eq] at hΨ
      refine ⟨?_, exclRegionProb_le_commonRegionProb_of_dist_le hr hΨ⟩
      rw [SimpleGraph.geometricGraph_adj]
      exact ⟨huv, by linarith⟩
    have hmono :
        μ.real {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ 4 / 5 * r} ≤
          μ.real {Ψ : Fin n → UnitTorus2 |
            (SimpleGraph.geometricGraph Ψ r).Adj u v ∧
              exclRegionProb (Ψ u) (Ψ v) r ≤ commonRegionProb (Ψ u) (Ψ v) r} :=
      measureReal_mono hsub
    have hlhs :
        μ.real {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ 4 / 5 * r} =
          (4 / 5 : ℝ) ^ 2 *
            μ.real {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v} := by
      rw [hadj_eq, uniformSampleMeasure_real_dist_le n huv (4 / 5 * r),
        uniformSampleMeasure_real_dist_le n huv r,
        unitTorus2Measure_real_closedBall 0 (by positivity) (by linarith),
        unitTorus2Measure_real_closedBall 0 hr.le hle]
      ring
    linarith
  · have heq :
        {Ψ : Fin n → UnitTorus2 |
            (SimpleGraph.geometricGraph Ψ r).Adj u v ∧
              exclRegionProb (Ψ u) (Ψ v) r ≤ commonRegionProb (Ψ u) (Ψ v) r} =
          {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v} := by
      ext Ψ
      simp [exclRegionProb_le_commonRegionProb_of_half_le (Ψ u) (Ψ v) hgt.le]
    rw [heq]
    nlinarith [measureReal_nonneg (μ := μ)
      (s := {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v})]

/-- Conditioned on distinct vertices `u` and `v` being adjacent in a random geometric graph on
`UnitTorus2` with radius `r > 0`, the probability that `μ(R_{u \ v}) ≤ μ(R_{u ∩ v})` is at least
`(4/5)²`. -/
theorem prob_commonRegion_ge_exclRegion (n : ℕ) {u v : Fin n} (huv : u ≠ v)
    {r : ℝ} (hr : 0 < r) :
    (4 / 5 : ℝ) ^ 2 ≤
      (ProbabilityTheory.cond
        (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure)
        {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v}).real
        {Ψ : Fin n → UnitTorus2 |
          exclRegionProb (Ψ u) (Ψ v) r ≤ commonRegionProb (Ψ u) (Ψ v) r} := by
  let μ := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
  let E : Set (Fin n → UnitTorus2) :=
    {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v}
  let G : Set (Fin n → UnitTorus2) :=
    {Ψ : Fin n → UnitTorus2 | exclRegionProb (Ψ u) (Ψ v) r ≤ commonRegionProb (Ψ u) (Ψ v) r}
  have hE_eq : E = {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ r} := by
    ext Ψ
    simp [E, SimpleGraph.geometricGraph_adj, huv]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    have hcont : Continuous fun Ψ : Fin n → UnitTorus2 ↦ dist (Ψ u) (Ψ v) :=
      (continuous_apply u).dist (continuous_apply v)
    exact (isClosed_le hcont continuous_const).measurableSet
  have hE_pos : 0 < μ.real E := by
    rw [hE_eq, uniformSampleMeasure_real_dist_le n huv r]
    rcases le_or_gt r (1 / 2) with hle | hgt
    · rw [unitTorus2Measure_real_closedBall 0 hr.le hle]
      exact mul_pos Real.pi_pos (sq_pos_of_pos hr)
    · have hlb := pi_div_four_le_unitTorus2Measure_real_closedBall 0 hgt.le
      linarith [Real.pi_pos]
  have hcond : (μ[|E]).real G = μ.real (E ∩ G) / μ.real E := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hE_meas, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  change (4 / 5 : ℝ) ^ 2 ≤ (μ[|E]).real G
  rw [hcond, le_div_iff₀ hE_pos]
  exact prob_adj_and_commonRegion_ge_exclRegion n huv hr

end Papers.arxiv_2102_09856
