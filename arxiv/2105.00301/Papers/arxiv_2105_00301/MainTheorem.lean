module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrey Sanadhya, "A shrinking target theorem
   for ergodic transformations of the unit interval", arXiv:2105.00301,
   https://arxiv.org/abs/2105.00301, DOI: https://doi.org/10.3934/dcds.2022042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00301.AreaAndErrata
public import PaperLib.Dynamics.Surface.IntervalExchange
public import PaperLib.Dynamics.Teichmuller.VeechCriterion
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.IntervalExchangeBase

import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
import PaperLib.Dynamics.Ergodic.ProductSpectrum
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Proposition 3.6, Lemma 3.8, Main Theorem 2.5, and IET Corollary 2.6 (`arXiv:2105.00301`)

This module completes the formalization of Shrey Sanadhya, *"A shrinking target theorem for ergodic
transformations of the unit interval"* (`arXiv:2105.00301`):

1. **Circle-to-Euclidean ball bridge on `[0, 1)`**: `shrinkingTargetCircleSet`,
   `shrinkingTargetEuclideanSet`, and the shrinking-radius bridge showing both:
   - the circle metric implies the Euclidean metric whenever the rotated center stays away from
     `0/1` or by replacing the target ball with the interior circle ball shifted inward from `0/1`,
   - every Euclidean shrinking target contains a closed circle ball of radius `b n / 4` centered
     at the interior-shifted orbit point, whose measures and pairwise intersections work for
     **all** `f`.
2. **Proposition 3.6 (`prop_3_6_circle`, `prop_3_6_euclidean`)**: for every ergodic Lebesgue
   measure-preserving transformation `f : [0, 1) → [0, 1)` and thinned sequence `b'` (antitone,
   positive, divergent, `b' n < 1 / (16 * n)`), for `lebesgueIco`-almost every `α`, there exists a
   positive-measure set of `x ∈ [0, 1)` such that the shrinking target set has positive Lebesgue
   measure, proved via the paper's `1/t`-periodic set `A_t`, Lemma 3.7
   (`measure_inter_interval_gt_of_periodic`), and Lebesgue density theorem (`λ(A_1) = 1`).
3. **Lemma 3.8 (`lem_3_8_circle`, `lem_3_8_euclidean`)**: for almost every `α` and almost every `x`,
   the shrinking target set has full measure `1`, proved faithfully via the paper's Koopman-spectrum
   product-ergodicity proof (`Ergodic.ergodic_prod_iff_koopmanPointSpectrum_inter_eq_singleton`,
   `MeasurePreserving.countable_koopmanPointSpectrum`,
   `AddCircle.koopmanPointSpectrum_add_left_eq_range`,
   `Ergodic.ae_empty_or_univ_of_ae_le_preimage`).
4. **Theorem 2.5 (`shrinking_target_ergodic_unitInterval`, `shrinking_target_ergodic_unitCircle`)**:
   main theorem for **any** ergodic Lebesgue measure-preserving transformation `f : [0, 1) → [0, 1)`
   and **any** decreasing sequence of positive real numbers `{b_i}` with divergent sum.
5. **Corollary 2.6 (`shrinking_target_ergodic_iet`, `shrinking_target_ergodic_ietRestrictedMap`,
   `shrinking_target_ergodic_intervalExchange`)**: specialization to ergodic unit-length interval
   exchange transformations on `[0, 1)`.
6. **Non-vacuity witnesses**: joint verification on `doublingIco`, irrational `rotAlpha`, and
   `b n = 1 / (n + 1)`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2105_00301

/-! ### 1. Circle-to-Euclidean ball bridge on `[0, 1)` and measurability -/

section TargetSets

/-- Shrinking target set for the `UnitAddCircle` metric `d_𝕋` transported to `Set.Ico (0 : ℝ) 1`:
`{y ∈ [0, 1) | ∀ n ≥ 1, ∃ i ≥ n, d_𝕋(f^[i] y, R_α^[i] x) < b i}`. -/
def shrinkingTargetCircleSet (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ)
    (α : ℝ) (x : Set.Ico (0 : ℝ) 1) : Set (Set.Ico (0 : ℝ) 1) :=
  ⋂ n : ℕ, ⋃ i ≥ n + 1,
    {y : Set.Ico (0 : ℝ) 1 |
      icoUnitCircleEquiv (f^[i] y) ∈
        Metric.ball (icoUnitCircleEquiv ((rotAlpha α)^[i] x)) (b i)}

/-- Shrinking target set for the Euclidean interval metric on `Set.Ico (0 : ℝ) 1`:
`{y ∈ [0, 1) | ∀ n ≥ 1, ∃ i ≥ n, (f^[i] y : ℝ) ∈ Metric.ball ((rotAlpha α)^[i] x : ℝ) (b i)}`. -/
def shrinkingTargetEuclideanSet (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ)
    (α : ℝ) (x : Set.Ico (0 : ℝ) 1) : Set (Set.Ico (0 : ℝ) 1) :=
  ⋂ n : ℕ, ⋃ i ≥ n + 1,
    {y : Set.Ico (0 : ℝ) 1 |
      (f^[i] y : ℝ) ∈ Metric.ball (((rotAlpha α)^[i] x : Set.Ico (0 : ℝ) 1) : ℝ) (b i)}

lemma shrinkingTargetCircleSet_eq_zero_indexed (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b : ℕ → ℝ) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    shrinkingTargetCircleSet f b α x =
      ⋂ n : ℕ, ⋃ i ≥ n,
        {y : Set.Ico (0 : ℝ) 1 |
          icoUnitCircleEquiv (f^[i] y) ∈
            Metric.ball (icoUnitCircleEquiv ((rotAlpha α)^[i] x)) (b i)} :=
  iInter_iUnion_ge_succ_eq _

lemma shrinkingTargetEuclideanSet_eq_zero_indexed (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b : ℕ → ℝ) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    shrinkingTargetEuclideanSet f b α x =
      ⋂ n : ℕ, ⋃ i ≥ n,
        {y : Set.Ico (0 : ℝ) 1 |
          (f^[i] y : ℝ) ∈ Metric.ball (((rotAlpha α)^[i] x : Set.Ico (0 : ℝ) 1) : ℝ) (b i)} :=
  iInter_iUnion_ge_succ_eq _

lemma measurableSet_shrinkingTargetCircleSet {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Measurable f) (b : ℕ → ℝ) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    MeasurableSet (shrinkingTargetCircleSet f b α x) := by
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦
    MeasurableSet.iUnion fun _ ↦ ?_
  have hm : Measurable (fun y : Set.Ico (0 : ℝ) 1 ↦ icoUnitCircleEquiv (f^[i] y)) :=
    icoUnitCircleEquiv.measurable.comp (hf.iterate i)
  exact measurableSet_ball.preimage hm

lemma measurableSet_shrinkingTargetEuclideanSet {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Measurable f) (b : ℕ → ℝ) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    MeasurableSet (shrinkingTargetEuclideanSet f b α x) := by
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦
    MeasurableSet.iUnion fun _ ↦ ?_
  have hm : Measurable (fun y : Set.Ico (0 : ℝ) 1 ↦ (f^[i] y : ℝ)) :=
    measurable_subtype_coe.comp (hf.iterate i)
  exact measurableSet_ball.preimage hm

lemma shrinkingTargetCircleSet_mono {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    {b b' : ℕ → ℝ} (hbb' : ∀ i ≥ 1, b' i ≤ b i) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    shrinkingTargetCircleSet f b' α x ⊆ shrinkingTargetCircleSet f b α x := by
  intro y hy
  simp only [shrinkingTargetCircleSet, mem_iInter, mem_iUnion, mem_ofPred_eq,
    Metric.mem_ball] at hy ⊢
  intro n
  obtain ⟨i, hi, hdist⟩ := hy n
  exact ⟨i, hi, lt_of_lt_of_le hdist (hbb' i (by omega))⟩

lemma shrinkingTargetEuclideanSet_mono {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    {b b' : ℕ → ℝ} (hbb' : ∀ i ≥ 1, b' i ≤ b i) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    shrinkingTargetEuclideanSet f b' α x ⊆ shrinkingTargetEuclideanSet f b α x := by
  intro y hy
  simp only [shrinkingTargetEuclideanSet, mem_iInter, mem_iUnion, mem_ofPred_eq,
    Metric.mem_ball] at hy ⊢
  intro n
  obtain ⟨i, hi, hdist⟩ := hy n
  exact ⟨i, hi, lt_of_lt_of_le hdist (hbb' i (by omega))⟩

private lemma real_dist_lt_of_unitCircle_closedBall_mid {z w : Set.Ico (0 : ℝ) 1} {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hd : dist (icoUnitCircleEquiv z) ((w.1 + (if w.1 < 1 / 2 then r else -r) : ℝ) :
      UnitAddCircle) ≤ r / 2) :
    dist z.1 w.1 < 2 * r := by
  have hz0 : 0 ≤ z.1 := z.2.1
  have hz1 : z.1 < 1 := z.2.2
  have hw0 : 0 ≤ w.1 := w.2.1
  have hw1 : w.1 < 1 := w.2.2
  rw [icoUnitCircleEquiv_apply, dist_unitCircle_coe_le_iff] at hd
  rcases hd with ⟨m, hm⟩
  let s : ℝ := if w.1 < 1 / 2 then r else -r
  change |z.1 - (w.1 + s) - (m : ℝ)| ≤ r / 2 at hm
  have hbound : |z.1 - (w.1 + s)| < 1 - r / 2 := by
    by_cases hw_half : w.1 < 1 / 2
    · have hs : s = r := ite_eq_left hw_half
      rw [hs, abs_lt]
      constructor <;> linarith
    · have hw_ge : 1 / 2 ≤ w.1 := not_lt.mp hw_half
      have hs : s = -r := ite_eq_right hw_half
      rw [hs, abs_lt]
      constructor <;> linarith
  have hm_lt : |(m : ℝ)| < 1 := by
    have htri : |(m : ℝ)| ≤ |z.1 - (w.1 + s) - (m : ℝ)| + |z.1 - (w.1 + s)| := by
      have h1 : (m : ℝ) = (z.1 - (w.1 + s)) - (z.1 - (w.1 + s) - (m : ℝ)) := by ring
      calc |(m : ℝ)| = |(z.1 - (w.1 + s)) - (z.1 - (w.1 + s) - (m : ℝ))| := congrArg abs h1
        _ ≤ |z.1 - (w.1 + s)| + |z.1 - (w.1 + s) - (m : ℝ)| := abs_sub _ _
        _ = |z.1 - (w.1 + s) - (m : ℝ)| + |z.1 - (w.1 + s)| := add_comm _ _
    linarith
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
    have hge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
      rwa [Int.cast_abs] at this
    linarith
  rw [hm0, Int.cast_zero, sub_zero] at hm
  have hs_abs : |s| = r := by
    dsimp only [s]
    split_ifs <;> simp [abs_of_pos hr0]
  rw [Real.dist_eq]
  calc |z.1 - w.1|
      = |(z.1 - (w.1 + s)) + s| := by congr 1; ring
    _ ≤ |z.1 - (w.1 + s)| + |s| := abs_add_le _ _
    _ ≤ r / 2 + r := add_le_add hm hs_abs.le
    _ < 2 * r := by linarith

private lemma unitCircle_dist_lt_of_real_dist_lt {z w : Set.Ico (0 : ℝ) 1} {r : ℝ}
    (hz : dist z.1 w.1 < r) :
    dist (icoUnitCircleEquiv z) (icoUnitCircleEquiv w) < r := by
  rw [Real.dist_eq] at hz
  rw [icoUnitCircleEquiv_apply, icoUnitCircleEquiv_apply, dist_eq_norm,
    ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
  calc |z.1 - w.1 - (round ((1 : ℝ)⁻¹ * (z.1 - w.1)) : ℝ) * 1|
      ≤ |z.1 - w.1 - ((0 : ℤ) : ℝ)| := by
        simpa [inv_one, one_mul, mul_one] using round_le (z.1 - w.1) 0
    _ = |z.1 - w.1| := by simp
    _ < r := hz

lemma shrinkingTargetEuclideanSet_subset_circleSet (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b : ℕ → ℝ) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    shrinkingTargetEuclideanSet f b α x ⊆ shrinkingTargetCircleSet f b α x := by
  intro y hy
  simp only [shrinkingTargetEuclideanSet, shrinkingTargetCircleSet, mem_iInter, mem_iUnion,
    mem_ofPred_eq, Metric.mem_ball] at hy ⊢
  intro n
  obtain ⟨i, hi, hdist⟩ := hy n
  exact ⟨i, hi, unitCircle_dist_lt_of_real_dist_lt hdist⟩

end TargetSets

/-! ### 2. Proposition 3.6 (``) — exact periodic + Lebesgue density proof -/

section Proposition36

private noncomputable def shiftedEuclidCenter (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b' : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1) (n : ℕ) : ℝ :=
  let r := b' n / 4
  ((f^[n] y : Set.Ico (0 : ℝ) 1) : ℝ) +
    (if ((f^[n] y : Set.Ico (0 : ℝ) 1) : ℝ) < 1 / 2 then r else -r)

private def shiftedEuclidEvent (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b' : ℕ → ℝ)
    (y : Set.Ico (0 : ℝ) 1) (n : ℕ) : Set (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
  {p | (icoUnitCircleEquiv p.1 + n • icoUnitCircleEquiv p.2) ∈
    Metric.closedBall (shiftedEuclidCenter f b' y n : UnitAddCircle) (b' n / 8)}

private lemma measurableSet_shiftedEuclidEvent
    (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b' : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1) (n : ℕ) :
    MeasurableSet (shiftedEuclidEvent f b' y n) := by
  have hm : Measurable (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
      icoUnitCircleEquiv p.1 + n • icoUnitCircleEquiv p.2) :=
    (icoUnitCircleEquiv.measurable.comp measurable_fst).add
      ((continuous_nsmul n).measurable.comp (icoUnitCircleEquiv.measurable.comp measurable_snd))
  exact measurableSet_closedBall.preimage hm

private lemma measure_shiftedEuclidEvent_ennreal
    (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b' : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1)
    (n : ℕ) (hb : b' n ≤ 4) :
    (lebesgueIco.prod lebesgueIco) (shiftedEuclidEvent f b' y n) =
      ENNReal.ofReal (2 * (b' n / 8)) := by
  have hmp : MeasurePreserving
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        icoUnitCircleEquiv p.1 + n • icoUnitCircleEquiv p.2)
      (lebesgueIco.prod lebesgueIco) AddCircle.haarAddCircle :=
    (measurePreserving_add_nsmul_prod n).comp
      (measurePreserving_icoUnitCircleEquiv.prod measurePreserving_icoUnitCircleEquiv)
  change (lebesgueIco.prod lebesgueIco)
      ((fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        icoUnitCircleEquiv p.1 + n • icoUnitCircleEquiv p.2) ⁻¹'
        Metric.closedBall (shiftedEuclidCenter f b' y n : UnitAddCircle) (b' n / 8)) = _
  rw [hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    closedBall_unitAddCircle_measure (by linarith)]

private lemma measure_shiftedEuclidEvent
    (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b' : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1)
    (n : ℕ) (hb0 : 0 ≤ b' n) (hb : b' n ≤ 4) :
    (lebesgueIco.prod lebesgueIco) (shiftedEuclidEvent f b' y n) =
      ENNReal.ofReal (2 * (b' n / 8)) := by
  have hreal : (lebesgueIco.prod lebesgueIco).real (shiftedEuclidEvent f b' y n) =
      2 * (b' n / 8) := by
    rw [Measure.real, measure_shiftedEuclidEvent_ennreal f b' y n hb,
      ENNReal.toReal_ofReal (by linarith)]
  rw [← hreal, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma measure_shiftedEuclidEvent_inter_ennreal
    (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b' : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1)
    {j k : ℕ} (hjk : j < k) (hbj0 : 0 ≤ b' j) (hbj : b' j ≤ 4) (hbk : b' k ≤ 4) :
    (lebesgueIco.prod lebesgueIco)
        (shiftedEuclidEvent f b' y j ∩ shiftedEuclidEvent f b' y k) =
      ENNReal.ofReal (4 * (b' j / 8) * (b' k / 8)) := by
  have hmp : MeasurePreserving
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        phiJK j k (icoUnitCircleEquiv p.1, icoUnitCircleEquiv p.2))
      (lebesgueIco.prod lebesgueIco) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    (measurePreserving_phiJK hjk).comp
      (measurePreserving_icoUnitCircleEquiv.prod measurePreserving_icoUnitCircleEquiv)
  let B := Metric.closedBall (shiftedEuclidCenter f b' y j : UnitAddCircle) (b' j / 8) ×ˢ
    Metric.closedBall (shiftedEuclidCenter f b' y k : UnitAddCircle) (b' k / 8)
  have hB : MeasurableSet B := measurableSet_closedBall.prod measurableSet_closedBall
  have hpre : shiftedEuclidEvent f b' y j ∩ shiftedEuclidEvent f b' y k =
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        phiJK j k (icoUnitCircleEquiv p.1, icoUnitCircleEquiv p.2)) ⁻¹' B := by
    ext p
    simp [shiftedEuclidEvent, phiJK_apply, B, mem_inter_iff, mem_preimage, mem_prod]
  rw [hpre, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_prod,
    closedBall_unitAddCircle_measure (by linarith),
    closedBall_unitAddCircle_measure (by linarith),
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

private lemma measure_shiftedEuclidEvent_inter
    (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b' : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1)
    {j k : ℕ} (hjk : j < k) (hbj0 : 0 ≤ b' j) (hbj : b' j ≤ 4)
    (hbk0 : 0 ≤ b' k) (hbk : b' k ≤ 4) :
    (lebesgueIco.prod lebesgueIco)
        (shiftedEuclidEvent f b' y j ∩ shiftedEuclidEvent f b' y k) =
      ENNReal.ofReal (4 * (b' j / 8) * (b' k / 8)) := by
  have hreal : (lebesgueIco.prod lebesgueIco).real
      (shiftedEuclidEvent f b' y j ∩ shiftedEuclidEvent f b' y k) =
      4 * (b' j / 8) * (b' k / 8) := by
    rw [Measure.real, measure_shiftedEuclidEvent_inter_ennreal f b' y hjk hbj0 hbj hbk,
      ENNReal.toReal_ofReal (by positivity)]
  rw [← hreal, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma shiftedEuclidEvent_mem_euclidean_ball
    {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} {b' : ℕ → ℝ}
    (hb'_pos : ∀ n ≥ 1, 0 < b' n) (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ)))
    {x α y : Set.Ico (0 : ℝ) 1} {n : ℕ} (hn : 1 ≤ n)
    (hmem : (x, α) ∈ shiftedEuclidEvent f b' y n) :
    (f^[n] y : ℝ) ∈ Metric.ball (((rotAlpha α.1)^[n] x : Set.Ico (0 : ℝ) 1) : ℝ) (b' n) := by
  have hpos : 0 < b' n / 4 := by linarith [hb'_pos n hn]
  have hlt16 := hb'_lt n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt1 : b' n < 1 / 16 := by
    calc b' n < 1 / (16 * (n : ℝ)) := hlt16
      _ ≤ 1 / (16 * 1) := by gcongr
      _ = 1 / 16 := by norm_num
  have hle14 : b' n / 4 ≤ 1 / 4 := by linarith
  have hrot_all : ∀ k : ℕ, icoUnitCircleEquiv ((rotAlpha α.1)^[k] x) =
      icoUnitCircleEquiv x + k • icoUnitCircleEquiv α := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', icoUnitCircleEquiv_rotAlpha, ih,
        ← icoUnitCircleEquiv_apply α, succ_nsmul, add_left_comm,
        add_comm (m • icoUnitCircleEquiv α)]
  have hrot := hrot_all n
  simp only [shiftedEuclidEvent, mem_ofPred_eq, Metric.mem_closedBall, ← hrot,
    shiftedEuclidCenter] at hmem
  have hmem' : dist (icoUnitCircleEquiv ((rotAlpha α.1)^[n] x))
      ((((f^[n] y : Set.Ico (0 : ℝ) 1) : ℝ) +
        (if ((f^[n] y : Set.Ico (0 : ℝ) 1) : ℝ) < 1 / 2 then b' n / 4 else -(b' n / 4)) : ℝ) :
        UnitAddCircle) ≤ (b' n / 4) / 2 := by
    simpa [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hmem
  have hd : dist ((rotAlpha α.1)^[n] x : ℝ) (f^[n] y : ℝ) < 2 * (b' n / 4) :=
    real_dist_lt_of_unitCircle_closedBall_mid hpos hle14 hmem'
  rw [Metric.mem_ball, dist_comm]
  linarith [hb'_pos n hn]

private def subseqEuclidLimsup (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b' : ℕ → ℝ)
    (t : ℕ) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) : Set (Set.Ico (0 : ℝ) 1) :=
  ⋂ N₀ : ℕ, ⋃ n ≥ N₀ + 1,
    {y : Set.Ico (0 : ℝ) 1 |
      (f^[t * n] y : ℝ) ∈ Metric.ball (((rotAlpha α)^[t * n] x : Set.Ico (0 : ℝ) 1) : ℝ)
        (b' (t * n))}

private lemma subseqEuclidLimsup_one_eq (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b' : ℕ → ℝ) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    subseqEuclidLimsup f b' 1 α x = shrinkingTargetEuclideanSet f b' α x := by
  simp [subseqEuclidLimsup, shrinkingTargetEuclideanSet]

private lemma subseqEuclidLimsup_subset_one (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b' : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    subseqEuclidLimsup f b' t α x ⊆ shrinkingTargetEuclideanSet f b' α x := by
  intro y hy
  simp only [subseqEuclidLimsup, shrinkingTargetEuclideanSet, mem_iInter, mem_iUnion,
    mem_ofPred_eq, Metric.mem_ball] at hy ⊢
  intro N₀
  obtain ⟨n, hn, hball⟩ := hy N₀
  exact ⟨t * n, by nlinarith, hball⟩

private lemma subseqEuclidLimsup_periodic_eq {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    {b' : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) {α : ℝ} (x : Set.Ico (0 : ℝ) 1) :
    subseqEuclidLimsup f b' t (Int.fract (α + 1 / (t : ℝ))) x =
      subseqEuclidLimsup f b' t α x := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrot_eq : ∀ n : ℕ, (rotAlpha (Int.fract (α + 1 / (t : ℝ))))^[t * n] x =
      (rotAlpha α)^[t * n] x := fun n ↦ by
    apply Subtype.ext
    rw [coe_iterate_rotAlpha, coe_iterate_rotAlpha]
    have hdiff : (x.1 + ((t * n : ℕ) : ℝ) * Int.fract (α + 1 / (t : ℝ))) -
        (x.1 + ((t * n : ℕ) : ℝ) * α) =
        (((n : ℤ) - (t * n : ℤ) * ⌊α + 1 / (t : ℝ)⌋ : ℤ) : ℝ) := by
      simp only [Int.fract]
      push_cast
      field_simp [ht0]
      ring
    have heq : x.1 + ((t * n : ℕ) : ℝ) * Int.fract (α + 1 / (t : ℝ)) =
        (x.1 + ((t * n : ℕ) : ℝ) * α) +
          (((n : ℤ) - (t * n : ℤ) * ⌊α + 1 / (t : ℝ)⌋ : ℤ) : ℝ) := by
      linarith
    rw [heq, Int.fract_add_intCast]
  simp only [subseqEuclidLimsup, hrot_eq]

private lemma measurableSet_threeD_subseq_event {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Measurable f) (b' : ℕ → ℝ) (t n : ℕ) :
    MeasurableSet {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
      (f^[t * n] p.2.2 : ℝ) ∈
        Metric.ball (((rotAlpha p.1.1)^[t * n] p.2.1 : Set.Ico (0 : ℝ) 1) : ℝ) (b' (t * n))} := by
  have hm1 : Measurable (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
      (f^[t * n] p.2.2 : ℝ)) :=
    measurable_subtype_coe.comp ((hf.iterate (t * n)).comp (measurable_snd.comp measurable_snd))
  have hm2 : Measurable (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
      (((rotAlpha p.1.1)^[t * n] p.2.1 : Set.Ico (0 : ℝ) 1) : ℝ)) := by
    have heq : (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        (((rotAlpha p.1.1)^[t * n] p.2.1 : Set.Ico (0 : ℝ) 1) : ℝ)) =
        fun p ↦ Int.fract ((p.2.1 : ℝ) + ((t * n : ℕ) : ℝ) * (p.1 : ℝ)) := by
      ext p
      exact coe_iterate_rotAlpha p.1.1 (t * n) p.2.1
    rw [heq]
    exact (Measurable.fract <|
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).add
        (measurable_const.mul (measurable_subtype_coe.comp measurable_fst))))
  exact measurableSet_lt (hm1.dist hm2) measurable_const

private lemma measurableSet_threeD_subseq_limsup {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Measurable f) (b' : ℕ → ℝ) (t : ℕ) :
    MeasurableSet {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
      p.2.2 ∈ subseqEuclidLimsup f b' t p.1.1 p.2.1} := by
  have heq : {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
      p.2.2 ∈ subseqEuclidLimsup f b' t p.1.1 p.2.1} =
      ⋂ N₀ : ℕ, ⋃ n ≥ N₀ + 1,
        {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
          (f^[t * n] p.2.2 : ℝ) ∈
            Metric.ball (((rotAlpha p.1.1)^[t * n] p.2.1 : Set.Ico (0 : ℝ) 1) : ℝ)
              (b' (t * n))} := by
    ext p
    simp [subseqEuclidLimsup]
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_threeD_subseq_event hf b' t n

private lemma measure_subseqEuclidLimsup_goodAlpha_gt {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Measurable f) {b' : ℕ → ℝ} (hb'_anti : AntitoneOn b' (Set.Ici 1))
    (hb'_pos : ∀ n ≥ 1, 0 < b' n) (hb'_div : ¬ Summable b')
    (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ))) {t : ℕ} (ht : 1 ≤ t) :
    let At : Set (Set.Ico (0 : ℝ) 1) :=
      {α : Set.Ico (0 : ℝ) 1 | 0 < lebesgueIco {x : Set.Ico (0 : ℝ) 1 |
        0 < lebesgueIco (subseqEuclidLimsup f b' t α.1 x)}}
    MeasurableSet At ∧ (1 / 8 : ℝ) < lebesgueIco.real At := by
  intro At
  let W3 : Set (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
    {p | p.2.2 ∈ subseqEuclidLimsup f b' t p.1.1 p.2.1}
  have hW3 : MeasurableSet W3 := measurableSet_threeD_subseq_limsup hf b' t
  let μ3 := lebesgueIco.prod (lebesgueIco.prod lebesgueIco)
  have hμ3_ge : (ENNReal.ofReal (15 / 64) : ℝ≥0∞) ≤ μ3 W3 := by
    let e : (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) × Set.Ico (0 : ℝ) 1 ≃ᵐ
        Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 := MeasurableEquiv.prodAssoc
    have hmp_e : MeasurePreserving e ((lebesgueIco.prod lebesgueIco).prod lebesgueIco) μ3 :=
      measurePreserving_prodAssoc lebesgueIco lebesgueIco lebesgueIco
    let W' : Set ((Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) × Set.Ico (0 : ℝ) 1) :=
      (fun q ↦ ((q.1.2, q.1.1), q.2)) ⁻¹' (e ⁻¹' W3)
    have hmp_swap : MeasurePreserving
        (fun q : (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) × Set.Ico (0 : ℝ) 1 ↦
          ((q.1.2, q.1.1), q.2))
        ((lebesgueIco.prod lebesgueIco).prod lebesgueIco)
        ((lebesgueIco.prod lebesgueIco).prod lebesgueIco) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id lebesgueIco)
    have hW'_meas : MeasurableSet W' :=
      (hW3.preimage e.measurable).preimage hmp_swap.measurable
    have hW3_eq : μ3 W3 = ((lebesgueIco.prod lebesgueIco).prod lebesgueIco) W' := by
      rw [← hmp_e.measure_preimage hW3.nullMeasurableSet,
        ← hmp_swap.measure_preimage (hW3.preimage e.measurable).nullMeasurableSet]
    rw [hW3_eq, Measure.prod_apply_symm hW'_meas]
    have hsec : ∀ y : Set.Ico (0 : ℝ) 1,
        (ENNReal.ofReal (15 / 64) : ℝ≥0∞) ≤
          (lebesgueIco.prod lebesgueIco) ((fun p ↦ (p, y)) ⁻¹' W') := fun y ↦ by
      let rSeq : ℕ → ℝ := fun n ↦ b' n / 8
      have hr_anti : AntitoneOn rSeq (Set.Ici 1) := fun m hm n hn hmn ↦ by
        dsimp only [rSeq]; linarith [hb'_anti hm hn hmn]
      have hr_pos : ∀ n ≥ 1, 0 < rSeq n := fun n hn ↦ by dsimp only [rSeq]; linarith [hb'_pos n hn]
      have hr_div : ¬ Summable rSeq := fun hs ↦ by
        apply hb'_div
        exact (hs.mul_left 8).congr fun i ↦ by dsimp [rSeq]; ring
      have hr_lt : ∀ n ≥ 1, rSeq n < 1 / (16 * (n : ℝ)) := fun n hn ↦ by
        dsimp only [rSeq]
        have h1 := hb'_lt n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        linarith [show (0 : ℝ) < 1 / (16 * (n : ℝ)) by positivity]
      have hb_le4 : ∀ n ≥ 1, b' n ≤ 4 := fun n hn ↦ by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1 := hb'_lt n hn
        have h2 : 1 / (16 * (n : ℝ)) ≤ 1 / 16 :=
          one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hn1)
        linarith
      let E : ℕ → Set (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) := shiftedEuclidEvent f b' y
      let L : Set (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
        ⋂ N₀ : ℕ, ⋃ n ≥ N₀ + 1, E (t * n)
      have hL_sub : L ⊆ (fun p ↦ (p, y)) ⁻¹' W' := by
        intro ⟨x, α⟩ hmem
        simp only [L, mem_iInter, mem_iUnion] at hmem
        simp only [W', mem_preimage, e, W3, mem_ofPred_eq, subseqEuclidLimsup, mem_iInter,
          mem_iUnion]
        intro N₀
        obtain ⟨n, hn, hEn⟩ := hmem N₀
        have htn1 : 1 ≤ t * n := by nlinarith
        exact ⟨n, hn, shiftedEuclidEvent_mem_euclidean_ball hb'_pos hb'_lt htn1 hEn⟩
      have hTail_meas : ∀ N₀ : ℕ, (ENNReal.ofReal (15 / 64) : ℝ≥0∞) ≤
          (lebesgueIco.prod lebesgueIco) (⋃ n ≥ N₀ + 1, E (t * n)) := fun N₀ ↦ by
        obtain ⟨N, _, hN_ge⟩ := exists_biUnion_measure_ge_fifteen_sixtyfourths
          (μ := lebesgueIco.prod lebesgueIco) (measurableSet_shiftedEuclidEvent f b' y)
          hr_anti hr_pos hr_div hr_lt
          (fun n hn ↦ measure_shiftedEuclidEvent f b' y n (hb'_pos n hn).le (hb_le4 n hn))
          (fun j k hj hjk ↦ measure_shiftedEuclidEvent_inter f b' y hjk (hb'_pos j hj).le
            (hb_le4 j hj) (hb'_pos k (hj.trans hjk.le)).le (hb_le4 k (hj.trans hjk.le)))
          ht (N₀ := N₀ + 1) (by omega)
        have hsub : (⋃ n ∈ Finset.Icc (N₀ + 1) N, E (t * n)) ⊆ ⋃ n ≥ N₀ + 1, E (t * n) := by
          intro p hp
          simp only [mem_iUnion, Finset.mem_Icc] at hp ⊢
          rcases hp with ⟨n, hn, hpn⟩
          exact ⟨n, hn.1, hpn⟩
        have hreal_le : (15 / 64 : ℝ) ≤
            (lebesgueIco.prod lebesgueIco).real (⋃ n ≥ N₀ + 1, E (t * n)) :=
          hN_ge.trans (measureReal_mono hsub)
        have hfin := measure_ne_top (lebesgueIco.prod lebesgueIco) (⋃ n ≥ N₀ + 1, E (t * n))
        exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr hreal_le
      have hL_ge : (ENNReal.ofReal (15 / 64) : ℝ≥0∞) ≤ (lebesgueIco.prod lebesgueIco) L := by
        have hanti : Antitone (fun N₀ : ℕ ↦ ⋃ n ≥ N₀ + 1, E (t * n)) := fun a b hab ↦ by
          intro p hp
          simp only [mem_iUnion] at hp ⊢
          rcases hp with ⟨n, hn, hpn⟩
          exact ⟨n, by omega, hpn⟩
        have htend := tendsto_measure_iInter_atTop
          (μ := lebesgueIco.prod lebesgueIco) (s := fun N₀ : ℕ ↦ ⋃ n ≥ N₀ + 1, E (t * n))
          (fun N₀ ↦ NullMeasurableSet.iUnion fun n ↦ NullMeasurableSet.iUnion fun _ ↦
            (measurableSet_shiftedEuclidEvent f b' y (t * n)).nullMeasurableSet)
          hanti ⟨0, measure_ne_top _ _⟩
        exact ge_of_tendsto htend (Eventually.of_forall hTail_meas)
      exact hL_ge.trans (measure_mono hL_sub)
    calc (ENNReal.ofReal (15 / 64) : ℝ≥0∞)
        = ∫⁻ _ : Set.Ico (0 : ℝ) 1, ENNReal.ofReal (15 / 64) ∂lebesgueIco := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y : Set.Ico (0 : ℝ) 1,
            (lebesgueIco.prod lebesgueIco) ((fun p ↦ (p, y)) ⁻¹' W') ∂lebesgueIco :=
          lintegral_mono hsec
  let ϕ : Set.Ico (0 : ℝ) 1 → ℝ≥0∞ :=
    fun α ↦ (lebesgueIco.prod lebesgueIco) (Prod.mk α ⁻¹' W3)
  have hϕ_meas : Measurable ϕ := measurable_measure_prodMk_left hW3
  have hAt_eq : At = {α : Set.Ico (0 : ℝ) 1 | 0 < ϕ α} := by
    ext α
    have hsec : Prod.mk α ⁻¹' W3 =
        {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 | p.2 ∈ subseqEuclidLimsup f b' t α.1 p.1} := rfl
    have hsec_m : MeasurableSet (Prod.mk α ⁻¹' W3) := measurable_prodMk_left hW3
    have hprod_sec : ϕ α = ∫⁻ x : Set.Ico (0 : ℝ) 1,
        lebesgueIco (subseqEuclidLimsup f b' t α.1 x) ∂lebesgueIco := by
      rw [show ϕ α = (lebesgueIco.prod lebesgueIco) (Prod.mk α ⁻¹' W3) from rfl,
        Measure.prod_apply hsec_m]
      refine lintegral_congr fun x ↦ ?_
      rfl
    have hm_x : Measurable (fun x : Set.Ico (0 : ℝ) 1 ↦
        lebesgueIco (subseqEuclidLimsup f b' t α.1 x)) :=
      measurable_measure_prodMk_left hsec_m
    have hiff : 0 < ϕ α ↔
        0 < lebesgueIco {x : Set.Ico (0 : ℝ) 1 |
          0 < lebesgueIco (subseqEuclidLimsup f b' t α.1 x)} := by
      rw [hprod_sec, lintegral_pos_iff_support hm_x]
      simp [Function.support, pos_iff_ne_zero]
    exact hiff.symm
  have hAt_meas : MeasurableSet At := by
    rw [hAt_eq]
    exact measurableSet_lt measurable_const hϕ_meas
  have hμ3_eq : μ3 W3 = ∫⁻ α in At, ϕ α ∂lebesgueIco := by
    rw [Measure.prod_apply hW3, ← lintegral_add_compl ϕ hAt_meas]
    have hzero : ∫⁻ α in Atᶜ, ϕ α ∂lebesgueIco = 0 := by
      have h0 : ∀ α ∈ Atᶜ, ϕ α = 0 := fun α hα ↦ by
        rw [hAt_eq, mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hα
        exact hα
      exact setLIntegral_eq_zero hAt_meas.compl h0
    rw [hzero, add_zero]
  have hle_At : μ3 W3 ≤ lebesgueIco At := by
    rw [hμ3_eq]
    calc ∫⁻ α in At, ϕ α ∂lebesgueIco
        ≤ ∫⁻ _ in At, (1 : ℝ≥0∞) ∂lebesgueIco := setLIntegral_mono_ae measurable_const.aemeasurable
            <| Eventually.of_forall fun α _ ↦
              (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      _ = lebesgueIco At := by rw [setLIntegral_const, one_mul]
  have hAt_ge : ENNReal.ofReal (15 / 64) ≤ lebesgueIco At := hμ3_ge.trans hle_At
  have hAt_real : (15 / 64 : ℝ) ≤ lebesgueIco.real At :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hAt_ge
  exact ⟨hAt_meas, (by norm_num : (1 / 8 : ℝ) < 15 / 64).trans_le hAt_real⟩

private lemma volume_eq_one_of_periodic_family {B : ℕ → Set ℝ}
    (hB_sub : ∀ t, B t ⊆ Set.Ico (0 : ℝ) 1) (hB_meas : ∀ t ≥ 1, MeasurableSet (B t))
    (hB_vol : ∀ t ≥ 1, (1 / 8 : ℝ) < volume.real (B t))
    (hB_sub_one : ∀ t ≥ 1, B t ⊆ B 1)
    (hB_inv : ∀ t ≥ 1, ∀ α ∈ Set.Ico (0 : ℝ) 1,
      Int.fract (α + 1 / (t : ℝ)) ∈ B t ↔ α ∈ B t) :
    volume (Set.Ico (0 : ℝ) 1 \ B 1) = 0 := by
  by_contra hB1c_pos
  let S_diff : Set ℝ := Set.Ioo (0 : ℝ) 1 \ B 1
  have hS_pos : volume S_diff ≠ 0 := by
    have hsub : Set.Ico (0 : ℝ) 1 \ B 1 ⊆ S_diff ∪ {0} := by
      intro x ⟨hx, hxB⟩
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨hpos, hx.2⟩, hxB⟩
    intro h0
    exact hB1c_pos (measure_mono_null hsub (measure_union_null h0 Real.volume_singleton))
  have hae_dens := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) S_diff
  have hae_mem : ∀ᵐ x ∂volume.restrict S_diff, x ∈ S_diff :=
    ae_restrict_mem (s := S_diff) (measurableSet_Ioo.diff (hB_meas 1 le_rfl))
  have hex_dens : ∃ α₀ ∈ S_diff,
      Tendsto (fun r ↦ volume (S_diff ∩ Metric.closedBall α₀ r) / volume (Metric.closedBall α₀ r))
        (𝓝[>] 0) (𝓝 1) := by
    by_contra! hall
    have hae_false : ∀ᵐ _ ∂volume.restrict S_diff, False := by
      filter_upwards [hae_mem, hae_dens] with α hα hdens
      exact hall α hα hdens
    have hnull : (volume.restrict S_diff) {x : ℝ | ¬ False} = 0 := ae_iff.mp hae_false
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hnull
    exact hS_pos hnull
  obtain ⟨α₀, hα₀_mem, hα₀_dens⟩ := hex_dens
  have hα₀_pos : 0 < α₀ := hα₀_mem.1.1
  have hα₀_lt1 : α₀ < 1 := hα₀_mem.1.2
  let ε : ℝ := (99 / 101 : ℝ) * (1 / 8) / 2
  have hε_pos : 0 < ε := by norm_num [ε]
  have htend_real : Tendsto (fun r : ℝ ↦
      volume.real (S_diff ∩ Metric.closedBall α₀ r) / (2 * r)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp hα₀_dens
    have hev : (fun r : ℝ ↦
        (volume (S_diff ∩ Metric.closedBall α₀ r) /
          volume (Metric.closedBall α₀ r)).toReal) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦ volume.real (S_diff ∩ Metric.closedBall α₀ r) / (2 * r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [ENNReal.toReal_div, Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
      rfl
    simpa [Function.comp_def] using h1.congr' hev
  rw [Metric.tendsto_nhds] at htend_real
  have hsmall := (htend_real ε hε_pos).and (Ioo_mem_nhdsGT (lt_min hα₀_pos (sub_pos.mpr hα₀_lt1)))
  obtain ⟨r, ⟨hr_dens, hr_min⟩, hr_pos, hr_lt⟩ :=
    (hsmall.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hr_bounds : 0 ≤ α₀ - r ∧ α₀ + r ≤ 1 :=
    ⟨by linarith [(lt_min_iff.mp hr_min.2).1], by linarith [(lt_min_iff.mp hr_min.2).2]⟩
  have ht_ex : ∃ t : ℕ, 1 ≤ t ∧ 100 / (t : ℝ) < 2 * r ∧ 2 * r < 101 / (t : ℝ) := by
    have hr_pos' : 0 < 2 * r := by linarith
    let t₁ := Nat.floor (100 / (2 * r)) + 1
    have ht₁_gt : 100 / (2 * r) < (t₁ : ℝ) := by
      simpa [t₁] using Nat.lt_floor_add_one (100 / (2 * r))
    have ht₁_le : (t₁ : ℝ) ≤ 100 / (2 * r) + 1 := by
      have := Nat.floor_le (a := 100 / (2 * r)) (div_nonneg (by norm_num) hr_pos'.le)
      dsimp [t₁]; push_cast; linarith
    have ht₁_1 : 1 ≤ t₁ := by
      have h100 : (100 : ℝ) < 100 / (2 * r) := (lt_div_iff₀ hr_pos').mpr (by linarith)
      have : 100 < t₁ := by exact_mod_cast h100.trans ht₁_gt
      omega
    have ht₁R : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast (by omega : 0 < t₁)
    have hlow₁ : 100 / (t₁ : ℝ) < 2 * r := (div_lt_iff₀ ht₁R).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hr_pos').mp ht₁_gt)
    have hup₁ : 2 * r < 101 / (t₁ : ℝ) := by
      rw [lt_div_iff₀ ht₁R]
      calc (2 * r) * (t₁ : ℝ) ≤ (2 * r) * (100 / (2 * r) + 1) := by gcongr
        _ = 100 + 2 * r := by field_simp [hr_pos'.ne']
        _ < 101 := by linarith
    exact ⟨t₁, ht₁_1, hlow₁, hup₁⟩
  obtain ⟨t, ht1, ht_low, ht_up⟩ := ht_ex
  have hper_gt := measure_inter_interval_gt_of_periodic ht1 (hB_sub t) (hB_meas t ht1)
    (hB_inv t ht1) (by norm_num : (0 : ℝ) < 1 / 8) (hB_vol t ht1)
    hr_bounds.1 hr_bounds.2 (J := Metric.closedBall α₀ r)
    (fun z hz ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    (by linarith) (by linarith)
  have hB1_inter_gt : (99 / 101 : ℝ) * (1 / 8) * (2 * r) <
      volume.real (Metric.closedBall α₀ r ∩ B 1) := by
    have hsub_inter : Metric.closedBall α₀ r ∩ B t ⊆ Metric.closedBall α₀ r ∩ B 1 :=
      inter_subset_inter_right _ (hB_sub_one t ht1)
    have hfin : volume (Metric.closedBall α₀ r ∩ B 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top.ne)
        (measure_mono inter_subset_left)
    calc (99 / 101 : ℝ) * (1 / 8) * (2 * r)
        = (99 / 101 : ℝ) * (1 / 8) * ((α₀ + r) - (α₀ - r)) := by ring
      _ < volume.real (Metric.closedBall α₀ r ∩ B t) := hper_gt
      _ ≤ volume.real (Metric.closedBall α₀ r ∩ B 1) := measureReal_mono hsub_inter hfin
  have hratio_dens : 1 - ε < volume.real (S_diff ∩ Metric.closedBall α₀ r) / (2 * r) := by
    rw [Real.dist_eq, abs_lt] at hr_dens
    linarith [hr_dens.1]
  have hS_inter_gt : (1 - ε) * (2 * r) < volume.real (Metric.closedBall α₀ r ∩ S_diff) := by
    rw [inter_comm]
    exact (lt_div_iff₀ (by linarith)).mp hratio_dens
  have hsum_le : volume.real (Metric.closedBall α₀ r ∩ S_diff) +
      volume.real (Metric.closedBall α₀ r ∩ B 1) ≤ 2 * r := by
    have hdisj : Disjoint (Metric.closedBall α₀ r ∩ S_diff) (Metric.closedBall α₀ r ∩ B 1) :=
      Set.disjoint_left.mpr fun _ hzS hzB ↦ hzS.2.2 hzB.2
    have hfinS : volume (Metric.closedBall α₀ r ∩ S_diff) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top.ne)
        (measure_mono inter_subset_left)
    have hfinB : volume (Metric.closedBall α₀ r ∩ B 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top.ne)
        (measure_mono inter_subset_left)
    rw [← measureReal_union hdisj (measurableSet_closedBall.inter (hB_meas 1 le_rfl)) hfinS hfinB]
    have hball : volume.real (Metric.closedBall α₀ r) = 2 * r := by
      rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
    rw [← hball]
    exact measureReal_mono (union_subset inter_subset_left inter_subset_left)
      (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top.ne)
  have hsum_gt : 2 * r < volume.real (Metric.closedBall α₀ r ∩ S_diff) +
      volume.real (Metric.closedBall α₀ r ∩ B 1) := by
    calc 2 * r < (1 - ε) * (2 * r) + (99 / 101 : ℝ) * (1 / 8) * (2 * r) := by
          dsimp only [ε]; linarith
      _ < volume.real (Metric.closedBall α₀ r ∩ S_diff) +
          volume.real (Metric.closedBall α₀ r ∩ B 1) := add_lt_add hS_inter_gt hB1_inter_gt
  exact hsum_gt.not_ge hsum_le

/-- For every measurable map `f : [0, 1) → [0, 1)` and antitone positive divergent sequence `b'`
satisfying `b' n < 1 / (16 * n)`, for `lebesgueIco`-almost every `α`, the set of `x ∈ [0, 1)` for
which `shrinkingTargetEuclideanSet f b' α.1 x` has positive Lebesgue measure has positive
Lebesgue measure. -/
theorem prop_3_6_euclidean {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hf : Measurable f)
    {b' : ℕ → ℝ} (hb'_anti : AntitoneOn b' (Set.Ici 1)) (hb'_pos : ∀ n ≥ 1, 0 < b' n)
    (hb'_div : ¬ Summable b') (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ))) :
    ∀ᵐ α ∂lebesgueIco, 0 < lebesgueIco {x : Set.Ico (0 : ℝ) 1 |
      0 < lebesgueIco (shrinkingTargetEuclideanSet f b' α.1 x)} := by
  let A_ico : ℕ → Set (Set.Ico (0 : ℝ) 1) := fun t ↦
    {α : Set.Ico (0 : ℝ) 1 | 0 < lebesgueIco {x : Set.Ico (0 : ℝ) 1 |
      0 < lebesgueIco (subseqEuclidLimsup f b' t α.1 x)}}
  have hA_spec : ∀ t ≥ 1, MeasurableSet (A_ico t) ∧ (1 / 8 : ℝ) < lebesgueIco.real (A_ico t) :=
    fun t ht ↦ measure_subseqEuclidLimsup_goodAlpha_gt hf hb'_anti hb'_pos hb'_div hb'_lt ht
  have hA1_eq : A_ico 1 = {α : Set.Ico (0 : ℝ) 1 | 0 < lebesgueIco {x : Set.Ico (0 : ℝ) 1 |
      0 < lebesgueIco (shrinkingTargetEuclideanSet f b' α.1 x)}} := by
    ext α
    simp [A_ico, subseqEuclidLimsup_one_eq]
  rw [ae_iff]
  change lebesgueIco {α : Set.Ico (0 : ℝ) 1 | 0 < lebesgueIco {x : Set.Ico (0 : ℝ) 1 |
    0 < lebesgueIco (shrinkingTargetEuclideanSet f b' α.1 x)}}ᶜ = 0
  rw [← hA1_eq]
  let B : ℕ → Set ℝ := fun t ↦ Subtype.val '' A_ico t
  have hB_sub : ∀ t, B t ⊆ Set.Ico (0 : ℝ) 1 := fun t ↦
    Subtype.coe_image_subset (Set.Ico (0 : ℝ) 1) (A_ico t)
  have hB_meas : ∀ t ≥ 1, MeasurableSet (B t) := fun t ht ↦
    (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr (hA_spec t ht).1
  have hB_vol : ∀ t ≥ 1, (1 / 8 : ℝ) < volume.real (B t) := fun t ht ↦ by
    have heq : lebesgueIco.real (A_ico t) = volume.real (B t) := by
      rw [Measure.real, Measure.real, lebesgueIco_apply (hA_spec t ht).1]
    rw [← heq]
    exact (hA_spec t ht).2
  have hB_sub_one : ∀ t ≥ 1, B t ⊆ B 1 := fun t ht ↦ by
    rintro _ ⟨α, hα, rfl⟩
    refine ⟨α, ?_, rfl⟩
    have hsub_x : {x : Set.Ico (0 : ℝ) 1 |
        0 < lebesgueIco (subseqEuclidLimsup f b' t α.1 x)} ⊆
        {x : Set.Ico (0 : ℝ) 1 |
          0 < lebesgueIco (subseqEuclidLimsup f b' 1 α.1 x)} := fun x hx ↦ by
      rw [mem_ofPred_eq, subseqEuclidLimsup_one_eq]
      exact hx.trans_le (measure_mono (subseqEuclidLimsup_subset_one f b' ht α.1 x))
    exact hα.trans_le (measure_mono hsub_x)
  have hB_inv : ∀ t ≥ 1, ∀ α ∈ Set.Ico (0 : ℝ) 1,
      Int.fract (α + 1 / (t : ℝ)) ∈ B t ↔ α ∈ B t := fun t ht α hα ↦ by
    let α0 : Set.Ico (0 : ℝ) 1 := ⟨α, hα⟩
    let α' : Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract (α + 1 / (t : ℝ)), Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hmem0 : α ∈ B t ↔ α0 ∈ A_ico t :=
      ⟨fun ⟨β, hβ, hβα⟩ ↦ (Subtype.ext hβα : β = α0) ▸ hβ, fun h ↦ ⟨α0, h, rfl⟩⟩
    have hmem' : Int.fract (α + 1 / (t : ℝ)) ∈ B t ↔ α' ∈ A_ico t :=
      ⟨fun ⟨β, hβ, hβα⟩ ↦ (Subtype.ext hβα : β = α') ▸ hβ, fun h ↦ ⟨α', h, rfl⟩⟩
    have hsub_eq : ∀ x, subseqEuclidLimsup f b' t α'.1 x = subseqEuclidLimsup f b' t α0.1 x :=
      fun x ↦ subseqEuclidLimsup_periodic_eq ht x
    rw [hmem', hmem0]
    simp [A_ico, hsub_eq]
  have hnull := volume_eq_one_of_periodic_family hB_sub hB_meas hB_vol hB_sub_one hB_inv
  have himg : Subtype.val '' (A_ico 1)ᶜ = Set.Ico (0 : ℝ) 1 \ B 1 := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, hnot, rfl⟩
      exact ⟨hy, fun ⟨α, hα, hya⟩ ↦ hnot ((Subtype.ext hya : α = ⟨y, hy⟩) ▸ hα)⟩
    · rintro ⟨hy, hnot⟩
      exact ⟨⟨y, hy⟩, fun hmem ↦ hnot ⟨⟨y, hy⟩, hmem, rfl⟩, rfl⟩
  rw [lebesgueIco_apply (hA_spec 1 le_rfl).1.compl, himg]
  exact hnull

/-- Circle-metric positivity result: for every measurable map `f : [0, 1) → [0, 1)` and antitone
positive divergent sequence `b'` with `b' n < 1 / (16 * n)`, for `lebesgueIco`-almost every `α`,
the set of `x ∈ [0, 1)` for which `shrinkingTargetCircleSet f b' α.1 x` has positive measure
has positive Lebesgue measure. -/
theorem prop_3_6_circle {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hf : Measurable f)
    {b' : ℕ → ℝ} (hb'_anti : AntitoneOn b' (Set.Ici 1)) (hb'_pos : ∀ n ≥ 1, 0 < b' n)
    (hb'_div : ¬ Summable b') (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ))) :
    ∀ᵐ α ∂lebesgueIco, 0 < lebesgueIco {x : Set.Ico (0 : ℝ) 1 |
      0 < lebesgueIco (shrinkingTargetCircleSet f b' α.1 x)} := by
  filter_upwards [prop_3_6_euclidean hf hb'_anti hb'_pos hb'_div hb'_lt] with α hα
  refine hα.trans_le (measure_mono fun x hx ↦ ?_)
  exact hx.trans_le (measure_mono (shrinkingTargetEuclideanSet_subset_circleSet f b' α.1 x))

end Proposition36

/-! ### 3. Lemma 3.8 (``) — Koopman-spectrum product-ergodicity proof -/

section Lemma38

private lemma finite_fourier_coe_eq (n : ℤ) (hn : n ≠ 0) (c : ℂ) :
    ({α : Set.Ico (0 : ℝ) 1 | @fourier 1 n (icoUnitCircleEquiv α) = c}).Finite := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfin_circle : ({a : UnitAddCircle | @fourier 1 n a = c}).Finite := by
    by_cases hex : ∃ a₀ : UnitAddCircle, @fourier 1 n a₀ = c
    · rcases hex with ⟨a₀, ha₀⟩
      have hsub : {a : UnitAddCircle | @fourier 1 n a = c} ⊆
          (a₀ + ·) '' {b : UnitAddCircle | n.natAbs • b = 0} := fun a ha ↦ by
        refine ⟨a - a₀, ?_, add_sub_cancel a₀ a⟩
        rw [Set.mem_ofPred_eq] at ha ⊢
        have hfa : AddCircle.toCircle (n • a) = AddCircle.toCircle (n • a₀) := Subtype.ext <| by
          simpa only [fourier_apply] using ha.trans ha₀.symm
        have hnb : n • (a - a₀) = 0 := by
          refine AddCircle.injective_toCircle one_ne_zero (?_ : _ = AddCircle.toCircle 0)
          rw [smul_sub, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, hfa,
            mul_inv_cancel, AddCircle.toCircle_zero]
        rcases Int.natAbs_eq n with hpos | hneg
        · exact_mod_cast (hpos ▸ hnb)
        · have hneg' : -((n.natAbs : ℤ) • (a - a₀)) = 0 := by rwa [← neg_zsmul, ← hneg]
          exact_mod_cast neg_eq_zero.mp hneg'
      have htor : ({b : UnitAddCircle | n.natAbs • b = 0}).Finite :=
        AddCircle.finite_torsion (p := (1 : ℝ)) (Int.natAbs_pos.mpr hn)
      exact (htor.image (a₀ + ·)).subset hsub
    · push Not at hex
      exact Set.finite_empty.subset fun a ha ↦ False.elim (hex a ha)
  exact hfin_circle.preimage icoUnitCircleEquiv.injective.injOn

private lemma ae_ergodic_prod_rotAlpha {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Ergodic f lebesgueIco) :
    ∀ᵐ α ∂lebesgueIco, Irrational α.1 ∧
      Ergodic (Prod.map (rotAlpha α.1) f) (lebesgueIco.prod lebesgueIco) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcount : (koopmanPointSpectrum f lebesgueIco).Countable := by
    let g := icoUnitCircleEquiv ∘ f ∘ icoUnitCircleEquiv.symm
    have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
    have hg_mp : MeasurePreserving g (volume : Measure UnitAddCircle)
        (volume : Measure UnitAddCircle) := by
      rw [← hhaar]
      exact (measurePreserving_icoUnitCircleEquiv.comp hf.toMeasurePreserving).comp
        measurePreserving_icoUnitCircleEquiv_symm
    have hconj : koopmanPointSpectrum g (volume : Measure UnitAddCircle) =
        koopmanPointSpectrum f lebesgueIco := by
      rw [← hhaar]
      exact measurePreserving_icoUnitCircleEquiv.koopmanPointSpectrum_conjugate (T := f)
    have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    rw [← hconj]
    exact hg_mp.countable_koopmanPointSpectrum
  let bad : Set (Set.Ico (0 : ℝ) 1) :=
    ⋃ (n : ℤ) (_ : n ≠ 0), ⋃ c ∈ koopmanPointSpectrum f lebesgueIco,
      {α : Set.Ico (0 : ℝ) 1 | @fourier 1 n (icoUnitCircleEquiv α) = c}
  have hbad_cnt : bad.Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun hn ↦
      hcount.biUnion fun c _ ↦ (finite_fourier_coe_eq n hn c).countable
  have hae_not_bad : ∀ᵐ α ∂lebesgueIco, α ∉ bad := by
    rw [ae_iff]
    simpa [Set.compl_def] using hbad_cnt.measure_zero lebesgueIco
  filter_upwards [ae_irrational_lebesgueIco, hae_not_bad] with α hα_irr hα_nb
  refine ⟨hα_irr, ?_⟩
  have hrot_erg : Ergodic (rotAlpha α.1) lebesgueIco := ergodic_rotAlpha_of_irrational hα_irr
  rw [Ergodic.ergodic_prod_iff_koopmanPointSpectrum_inter_eq_singleton hrot_erg hf]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨one_mem_koopmanPointSpectrum _ (NeZero.ne lebesgueIco),
     one_mem_koopmanPointSpectrum _ (NeZero.ne lebesgueIco)⟩)
  intro c ⟨hc_rot, hc_f⟩
  have hspec_rot : koopmanPointSpectrum (rotAlpha α.1) lebesgueIco =
      Set.range (fun n : ℤ ↦ @fourier 1 n (icoUnitCircleEquiv α)) := by
    have hconj : icoUnitCircleEquiv ∘ rotAlpha α.1 ∘ icoUnitCircleEquiv.symm =
        (icoUnitCircleEquiv α + ·) := by
      ext θ
      rw [Function.comp_apply, Function.comp_apply, icoUnitCircleEquiv_rotAlpha,
        MeasurableEquiv.apply_symm_apply, icoUnitCircleEquiv_apply]
    have heq := measurePreserving_icoUnitCircleEquiv.koopmanPointSpectrum_conjugate
      (T := rotAlpha α.1)
    rw [hconj, AddCircle.koopmanPointSpectrum_add_left_eq_range (a := icoUnitCircleEquiv α)
      (by simpa only [icoUnitCircleEquiv_apply] using addOrderOf_coe_eq_zero_of_irrational hα_irr)]
      at heq
    exact heq.symm
  rw [hspec_rot] at hc_rot
  rcases hc_rot with ⟨n, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0; simp
  · exfalso
    exact hα_nb (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn0,
      Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hc_f, rfl⟩⟩⟩⟩)

private lemma sub_prod_preimage_shrinkingTargetEuclidean {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    {b' : ℕ → ℝ} (hb'_anti : AntitoneOn b' (Set.Ici 1)) (α : ℝ) :
    let H : Set (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
      {p | p.2 ∈ shrinkingTargetEuclideanSet f b' α p.1}
    H ⊆ Prod.map (rotAlpha α) f ⁻¹' H := by
  intro H ⟨x, y⟩ hxy
  simp only [H, mem_preimage, mem_ofPred_eq, shrinkingTargetEuclideanSet, mem_iInter,
    mem_iUnion, Metric.mem_ball, Prod.map_apply] at hxy ⊢
  intro n
  obtain ⟨i, hi, hball⟩ := hxy (n + 1)
  have him1 : 1 ≤ i - 1 := by omega
  have hi1 : 1 ≤ i := by omega
  refine ⟨i - 1, by omega, ?_⟩
  have hle : b' i ≤ b' (i - 1) := hb'_anti him1 hi1 (Nat.sub_le i 1)
  have hsucc : (i - 1).succ = i := by omega
  have hf_eq : f^[i - 1] (f y) = f^[i] y := by
    rw [← Function.iterate_succ_apply f (i - 1) y, hsucc]
  have hrot_eq : (rotAlpha α)^[i - 1] (rotAlpha α x) = (rotAlpha α)^[i] x := by
    rw [← Function.iterate_succ_apply (rotAlpha α) (i - 1) x, hsucc]
  rw [hf_eq, hrot_eq]
  exact hball.trans_le hle

/-- Full-measure zero-one amplification in the Euclidean `[0, 1)` metric: for every ergodic
Lebesgue measure-preserving transformation `f : [0, 1) → [0, 1)` and antitone positive divergent
sequence `b'` with `b' n < 1 / (16 * n)`, `lebesgueIco (shrinkingTargetEuclideanSet f b' α.1 x) = 1`
for almost every `α` and almost every `x`. -/
theorem lem_3_8_euclidean {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Ergodic f lebesgueIco) {b' : ℕ → ℝ} (hb'_anti : AntitoneOn b' (Set.Ici 1))
    (hb'_pos : ∀ n ≥ 1, 0 < b' n) (hb'_div : ¬ Summable b')
    (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ))) :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (shrinkingTargetEuclideanSet f b' α.1 x) = 1 := by
  have hae_pos := prop_3_6_euclidean hf.toMeasurePreserving.measurable
    hb'_anti hb'_pos hb'_div hb'_lt
  have hae_prod := ae_ergodic_prod_rotAlpha hf
  filter_upwards [hae_pos, hae_prod] with α hα_pos ⟨_, hα_erg⟩
  let H : Set (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
    {p | p.2 ∈ shrinkingTargetEuclideanSet f b' α.1 p.1}
  have hH_meas : MeasurableSet H := by
    have heq : H = ⋂ n : ℕ, ⋃ i ≥ n + 1,
        {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
          (f^[i] p.2 : ℝ) ∈ Metric.ball (((rotAlpha α.1)^[i] p.1 : Set.Ico (0 : ℝ) 1) : ℝ)
            (b' i)} := by
      ext p
      simp [H, shrinkingTargetEuclideanSet]
    rw [heq]
    refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ ?_
    have hm1 : Measurable (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        (f^[i] p.2 : ℝ)) :=
      measurable_subtype_coe.comp
        ((hf.toMeasurePreserving.measurable.iterate i).comp measurable_snd)
    have hm2 : Measurable (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        (((rotAlpha α.1)^[i] p.1 : Set.Ico (0 : ℝ) 1) : ℝ)) :=
      measurable_subtype_coe.comp (((measurable_rotAlpha α.1).iterate i).comp measurable_fst)
    exact measurableSet_lt (hm1.dist hm2) measurable_const
  have hH_sub : H ≤ᵐ[lebesgueIco.prod lebesgueIco] Prod.map (rotAlpha α.1) f ⁻¹' H :=
    Eventually.of_forall (sub_prod_preimage_shrinkingTargetEuclidean hb'_anti α.1)
  rcases hα_erg.ae_empty_or_univ_of_ae_le_preimage hH_meas.nullMeasurableSet hH_sub with
    h0 | h1
  · exfalso
    have hH_zero : (lebesgueIco.prod lebesgueIco) H = 0 := ae_eq_empty.mp h0
    rw [Measure.prod_apply hH_meas, lintegral_eq_zero_iff
      (measurable_measure_prodMk_left hH_meas)] at hH_zero
    have hfalse : ∀ᵐ x ∂lebesgueIco,
        x ∉ {x : Set.Ico (0 : ℝ) 1 |
          0 < lebesgueIco (shrinkingTargetEuclideanSet f b' α.1 x)} :=
      hH_zero.mono fun x hx ↦ by
        simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero]
        exact hx
    rw [ae_iff] at hfalse
    simp only [Classical.not_not, Set.ofPred_mem_eq] at hfalse
    rw [hfalse] at hα_pos
    exact (lt_irrefl (0 : ℝ≥0∞)) hα_pos
  · have hHc : (lebesgueIco.prod lebesgueIco) Hᶜ = 0 := ae_iff.mp (ae_eq_univ.mp h1)
    rw [Measure.prod_apply hH_meas.compl, lintegral_eq_zero_iff
      (measurable_measure_prodMk_left hH_meas.compl)] at hHc
    refine hHc.mono fun x hx ↦ ?_
    have hsec_m : MeasurableSet (shrinkingTargetEuclideanSet f b' α.1 x) :=
      measurableSet_shrinkingTargetEuclideanSet hf.toMeasurePreserving.measurable b' α.1 x
    have hc0 : lebesgueIco (shrinkingTargetEuclideanSet f b' α.1 x)ᶜ = 0 := hx
    have hadd := measure_add_measure_compl hsec_m (μ := lebesgueIco)
    rw [hc0, add_zero, measure_univ] at hadd
    exact hadd

/-- Circle-metric full-measure zero-one amplification: for every ergodic Lebesgue
measure-preserving transformation `f : [0, 1) → [0, 1)` and antitone positive divergent sequence
`b'` with `b' n < 1 / (16 * n)`, `lebesgueIco (shrinkingTargetCircleSet f b' α.1 x) = 1` for almost
every `α` and almost every `x`. -/
theorem lem_3_8_circle {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Ergodic f lebesgueIco) {b' : ℕ → ℝ} (hb'_anti : AntitoneOn b' (Set.Ici 1))
    (hb'_pos : ∀ n ≥ 1, 0 < b' n) (hb'_div : ¬ Summable b')
    (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ))) :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (shrinkingTargetCircleSet f b' α.1 x) = 1 := by
  filter_upwards [lem_3_8_euclidean hf hb'_anti hb'_pos hb'_div hb'_lt] with α hα
  filter_upwards [hα] with x hx
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    (hx.symm.le.trans (measure_mono (shrinkingTargetEuclideanSet_subset_circleSet f b' α.1 x)))

end Lemma38

/-! ### 4. Main Theorem (`Theorem \ref{Main}` / Theorem 2.5) and Corollary 2.6 -/

section MainResults

/-- Shrinking target theorem for ergodic transformations of `[0, 1)` (Euclidean metric):
for every ergodic Lebesgue measure-preserving transformation `f : [0, 1) → [0, 1)` and every
antitone sequence `b : ℕ → ℝ` of positive real numbers on `{n | 1 ≤ n}` with divergent sum,
`lebesgueIco (shrinkingTargetEuclideanSet f b α.1 x) = 1` for a.e. `α` and a.e. `x`. -/
theorem shrinking_target_ergodic_unitInterval {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Ergodic f lebesgueIco) {b : ℕ → ℝ} (hb_anti : AntitoneOn b (Set.Ici 1))
    (hb_pos : ∀ n ≥ 1, 0 < b n) (hb_div : ¬ Summable b) :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (shrinkingTargetEuclideanSet f b α.1 x) = 1 := by
  obtain ⟨b', hb'_anti, hb'_pos, hb'_div, _, hb'_lt, hb'_lt_b⟩ :=
    exists_shrinking_subseq hb_anti hb_pos hb_div
  filter_upwards [lem_3_8_euclidean hf hb'_anti hb'_pos hb'_div hb'_lt] with α hα
  filter_upwards [hα] with x hx
  refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
  calc (1 : ℝ≥0∞)
      = lebesgueIco (shrinkingTargetEuclideanSet f b' α.1 x) := hx.symm
    _ ≤ lebesgueIco (shrinkingTargetEuclideanSet f b α.1 x) :=
        measure_mono (shrinkingTargetEuclideanSet_mono (fun i hi ↦ (hb'_lt_b i hi).le) α.1 x)

/-- Shrinking target theorem for ergodic transformations of `[0, 1)` (`UnitAddCircle` metric):
for every ergodic Lebesgue measure-preserving transformation `f : [0, 1) → [0, 1)` and every
antitone sequence `b : ℕ → ℝ` of positive real numbers on `{n | 1 ≤ n}` with divergent sum,
`lebesgueIco (shrinkingTargetCircleSet f b α.1 x) = 1` for a.e. `α` and a.e. `x`. -/
theorem shrinking_target_ergodic_unitCircle {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Ergodic f lebesgueIco) {b : ℕ → ℝ} (hb_anti : AntitoneOn b (Set.Ici 1))
    (hb_pos : ∀ n ≥ 1, 0 < b n) (hb_div : ¬ Summable b) :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (shrinkingTargetCircleSet f b α.1 x) = 1 := by
  filter_upwards [shrinking_target_ergodic_unitInterval hf hb_anti hb_pos hb_div] with α hα
  filter_upwards [hα] with x hx
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    (hx.symm.le.trans (measure_mono (shrinkingTargetEuclideanSet_subset_circleSet f b α.1 x)))

/-- Ambient `ℝ` Lebesgue `volume` formulation of the shrinking target theorem on
`Set.Ico (0 : ℝ) 1`. -/
theorem shrinking_target_ergodic_unitInterval_volume {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : Ergodic f lebesgueIco) {b : ℕ → ℝ} (hb_anti : AntitoneOn b (Set.Ici 1))
    (hb_pos : ∀ n ≥ 1, 0 < b n) (hb_div : ¬ Summable b) :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      volume (Subtype.val '' shrinkingTargetEuclideanSet f b α.1 x) = 1 := by
  filter_upwards [shrinking_target_ergodic_unitInterval hf hb_anti hb_pos hb_div] with α hα
  filter_upwards [hα] with x hx
  rwa [← lebesgueIco_apply (measurableSet_shrinkingTargetEuclideanSet
    hf.toMeasurePreserving.measurable b α.1 x)]

private def ietToUnitIcoEquiv {𝒜 : Type*} [Fintype 𝒜] (ℓ : 𝒜 → ℝ)
    (hlen : Dynamics.ietTotalLength ℓ = 1) :
    Dynamics.ietInterval ℓ ≃ᵐ Set.Ico (0 : ℝ) 1 where
  toFun x := ⟨x.1, by have hx := Dynamics.mem_ietInterval_iff.mp x.2; rwa [hlen] at hx⟩
  invFun y := ⟨y.1, Dynamics.mem_ietInterval_iff.mpr (by rw [hlen]; exact y.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  measurable_toFun := measurable_subtype_coe.subtype_mk
  measurable_invFun := measurable_subtype_coe.subtype_mk

private lemma coe_ietToUnitIcoEquiv {𝒜 : Type*} [Fintype 𝒜] (ℓ : 𝒜 → ℝ)
    (hlen : Dynamics.ietTotalLength ℓ = 1) (x : Dynamics.ietInterval ℓ) :
    (ietToUnitIcoEquiv ℓ hlen x : ℝ) = (x : ℝ) := rfl

private lemma coe_ietToUnitIcoEquiv_symm {𝒜 : Type*} [Fintype 𝒜] (ℓ : 𝒜 → ℝ)
    (hlen : Dynamics.ietTotalLength ℓ = 1) (x : Set.Ico (0 : ℝ) 1) :
    ((ietToUnitIcoEquiv ℓ hlen).symm x : ℝ) = (x : ℝ) := rfl

private lemma measurePreserving_ietToUnitIcoEquiv {𝒜 : Type*} [Fintype 𝒜] (ℓ : 𝒜 → ℝ)
    (hlen : Dynamics.ietTotalLength ℓ = 1) :
    MeasurePreserving (ietToUnitIcoEquiv ℓ hlen)
      (Dynamics.ietSubtypeNormalizedVolume ℓ) lebesgueIco := by
  refine ⟨(ietToUnitIcoEquiv ℓ hlen).measurable, ?_⟩
  ext B hB
  rw [Measure.map_apply (ietToUnitIcoEquiv ℓ hlen).measurable hB,
    lebesgueIco_apply hB,
    Dynamics.ietSubtypeNormalizedVolume_apply ℓ
      (hB.preimage (ietToUnitIcoEquiv ℓ hlen).measurable),
    hlen, ENNReal.ofReal_one, inv_one, one_mul]
  congr 1
  ext r
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨x, hxB, rfl⟩
    exact ⟨ietToUnitIcoEquiv ℓ hlen x, hxB, (coe_ietToUnitIcoEquiv ℓ hlen x).symm⟩
  · rintro ⟨y, hyB, rfl⟩
    exact ⟨(ietToUnitIcoEquiv ℓ hlen).symm y, by simpa using hyB,
      coe_ietToUnitIcoEquiv_symm ℓ hlen y⟩

private noncomputable def ietRestrictedOnUnit {𝒜 : Type*} [Fintype 𝒜] (π : Dynamics.PermPair 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) (hlen : Dynamics.ietTotalLength ℓ = 1) :
    Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1 :=
  ietToUnitIcoEquiv ℓ hlen ∘ Dynamics.ietRestrictedMap π hℓ ∘ (ietToUnitIcoEquiv ℓ hlen).symm

private lemma ietRestrictedOnUnit_iterate_coe {𝒜 : Type*} [Fintype 𝒜] (π : Dynamics.PermPair 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) (hlen : Dynamics.ietTotalLength ℓ = 1)
    (n : ℕ) (y : Set.Ico (0 : ℝ) 1) :
    ((ietRestrictedOnUnit π hℓ hlen)^[n] y : ℝ) = (Dynamics.ietMap π ℓ)^[n] (y : ℝ) := by
  induction n generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (ietRestrictedOnUnit π hℓ hlen y)]
    rfl

/-- Shrinking target theorem for ergodic interval exchange transformations
(`Dynamics.ietRestrictedMap π hℓ` on `[0, 1)` with `ietTotalLength ℓ = 1`) and every antitone
sequence `b : ℕ → ℝ` of positive real numbers on `{n | 1 ≤ n}` with divergent sum:
the shrinking target set along irrational rotations has full measure `1` for a.e. `α` and
a.e. `x`. -/
theorem shrinking_target_ergodic_ietRestrictedMap {𝒜 : Type*} [Fintype 𝒜]
    (π : Dynamics.PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    (hlen : Dynamics.ietTotalLength ℓ = 1)
    (hT : Ergodic (Dynamics.ietRestrictedMap π hℓ) (Dynamics.ietSubtypeNormalizedVolume ℓ))
    {b : ℕ → ℝ} (hb_anti : AntitoneOn b (Set.Ici 1)) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_div : ¬ Summable b) :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (⋂ n : ℕ, ⋃ i ≥ n + 1,
        {y : Set.Ico (0 : ℝ) 1 |
          ((Dynamics.ietMap π ℓ)^[i] (y : ℝ)) ∈
            Metric.ball (((rotAlpha α.1)^[i] x : Set.Ico (0 : ℝ) 1) : ℝ) (b i)}) = 1 := by
  have hmp := measurePreserving_ietToUnitIcoEquiv ℓ hlen
  have hT_unit : Ergodic (ietRestrictedOnUnit π hℓ hlen) lebesgueIco :=
    (hmp.ergodic_conjugate_iff (f := Dynamics.ietRestrictedMap π hℓ)).mpr hT
  filter_upwards [shrinking_target_ergodic_unitInterval hT_unit hb_anti hb_pos hb_div] with α hα
  filter_upwards [hα] with x hx
  convert hx using 2
  ext y
  simp only [shrinkingTargetEuclideanSet, mem_iInter, mem_iUnion, mem_ofPred_eq, Metric.mem_ball,
    ietRestrictedOnUnit_iterate_coe]

/-- Shrinking target theorem for ergodic interval exchange transformations specialized to
single-permutation `Dynamics.ietEquiv` on `[0, 1)`. -/
theorem shrinking_target_ergodic_iet {n : ℕ} (σ : Equiv.Perm (Fin n)) {l : Fin n → ℝ}
    (hl : Dynamics.IsPosLengthVec l) (hlen : Dynamics.ietTotalLength l = 1)
    (hT : Ergodic (Dynamics.ietEquiv σ l hl) (Dynamics.ietSubtypeNormalizedVolume l))
    {b : ℕ → ℝ} (hb_anti : AntitoneOn b (Set.Ici 1)) (hb_pos : ∀ k ≥ 1, 0 < b k)
    (hb_div : ¬ Summable b) :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (⋂ m : ℕ, ⋃ i ≥ m + 1,
        {y : Set.Ico (0 : ℝ) 1 |
          ((Dynamics.ietMap (Dynamics.stdPermPair σ) l)^[i] (y : ℝ)) ∈
            Metric.ball (((rotAlpha α.1)^[i] x : Set.Ico (0 : ℝ) 1) : ℝ) (b i)}) = 1 :=
  shrinking_target_ergodic_ietRestrictedMap (Dynamics.stdPermPair σ) hl.nonneg hlen hT
    hb_anti hb_pos hb_div

/-- Shrinking target theorem for ergodic interval exchange transformations specialized to
`Dynamics.IntervalExchange` on `[0, 1)`. -/
theorem shrinking_target_ergodic_intervalExchange {d : ℕ} (T : Dynamics.IntervalExchange d)
    (hlen : T.totalLength = 1)
    (hT : Ergodic (fun y : Set.Ico (0 : ℝ) 1 ↦
      ⟨T y.1, by
        have hy : y.1 ∈ T.domain := by rw [Dynamics.IntervalExchange.domain_def, hlen]; exact y.2
        have hm := T.mapsTo_domain hy
        rwa [Dynamics.IntervalExchange.domain_def, hlen] at hm⟩)
      lebesgueIco)
    {b : ℕ → ℝ} (hb_anti : AntitoneOn b (Set.Ici 1)) (hb_pos : ∀ k ≥ 1, 0 < b k)
    (hb_div : ¬ Summable b) :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (⋂ m : ℕ, ⋃ i ≥ m + 1,
        {y : Set.Ico (0 : ℝ) 1 |
          ((T : ℝ → ℝ)^[i] (y : ℝ)) ∈
            Metric.ball (((rotAlpha α.1)^[i] x : Set.Ico (0 : ℝ) 1) : ℝ) (b i)}) = 1 := by
  let f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1 := fun y ↦
    ⟨T y.1, by
      have hy : y.1 ∈ T.domain := by rw [Dynamics.IntervalExchange.domain_def, hlen]; exact y.2
      have hm := T.mapsTo_domain hy
      rwa [Dynamics.IntervalExchange.domain_def, hlen] at hm⟩
  have hf_iter : ∀ (i : ℕ) (y : Set.Ico (0 : ℝ) 1), (f^[i] y : ℝ) = (T : ℝ → ℝ)^[i] y.1 := by
    intro i y
    induction i generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (f y)]
  filter_upwards [shrinking_target_ergodic_unitInterval hT hb_anti hb_pos hb_div] with α hα
  filter_upwards [hα] with x hx
  convert hx using 2
  ext y
  simp only [shrinkingTargetEuclideanSet, mem_iInter, mem_iUnion, mem_ofPred_eq, Metric.mem_ball]
  exact forall_congr' fun m ↦ exists_congr fun i ↦ exists_congr fun _ ↦ by
    change dist ((T : ℝ → ℝ)^[i] y.1) (((rotAlpha α.1)^[i] x : Set.Ico (0 : ℝ) 1) : ℝ) < b i ↔
      dist (f^[i] y : ℝ) (((rotAlpha α.1)^[i] x : Set.Ico (0 : ℝ) 1) : ℝ) < b i
    rw [hf_iter i y]

end MainResults

/-! ### 5. Intended-domain joint non-vacuity witnesses -/

section NonVacuity

private lemma divergent_inv_succ : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  intro h
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ)⁻¹)) := by
    rw [← summable_nat_add_iff 1]
    refine h.congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one, one_div]
  exact Real.not_summable_natCast_inv h1

/-- Joint intended-domain non-vacuity witness for `shrinking_target_ergodic_unitInterval` on the
Lebesgue-ergodic doubling map `doublingIco` and `b n = 1 / (n + 1)`. -/
theorem witness_shrinking_target_doubling :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (shrinkingTargetEuclideanSet doublingIco (fun n ↦ 1 / ((n : ℝ) + 1)) α.1 x) = 1 :=
  shrinking_target_ergodic_unitInterval ergodic_doublingIco
    (fun m hm n _ hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr))
    (fun n _ ↦ by positivity)
    divergent_inv_succ

/-- Joint intended-domain non-vacuity witness for `shrinking_target_ergodic_unitInterval` on the
ergodic irrational rotation `rotAlpha (Real.sqrt 2)` and `b n = 1 / (n + 1)`. -/
theorem witness_shrinking_target_irrational_rot :
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (shrinkingTargetEuclideanSet (rotAlpha (Real.sqrt 2))
        (fun n ↦ 1 / ((n : ℝ) + 1)) α.1 x) = 1 :=
  shrinking_target_ergodic_unitInterval (ergodic_rotAlpha_of_irrational irrational_sqrt_two)
    (fun m hm n _ hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr))
    (fun n _ ↦ by positivity)
    divergent_inv_succ

/-- Joint intended-domain non-vacuity witness for `shrinking_target_ergodic_iet` on an ergodic
unit-length 2-IET (`Equiv.swap 0 1` with lengths `1 - Real.sqrt 2 / 2` and `Real.sqrt 2 / 2`). -/
theorem witness_shrinking_target_ergodic_iet :
    let l : Fin 2 → ℝ := ![1 - Real.sqrt 2 / 2, Real.sqrt 2 / 2]
    ∀ᵐ α ∂lebesgueIco, ∀ᵐ x ∂lebesgueIco,
      lebesgueIco (⋂ m : ℕ, ⋃ i ≥ m + 1,
        {y : Set.Ico (0 : ℝ) 1 |
          ((Dynamics.ietMap (Dynamics.stdPermPair (Equiv.swap (0 : Fin 2) 1)) l)^[i]
            (y : ℝ)) ∈
            Metric.ball (((rotAlpha α.1)^[i] x : Set.Ico (0 : ℝ) 1) : ℝ)
              (1 / ((i : ℝ) + 1))}) = 1 := by
  intro l
  have hl : Dynamics.IsPosLengthVec l := fun i ↦ by
    fin_cases i
    · have hs : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      change 0 < 1 - Real.sqrt 2 / 2
      linarith
    · change 0 < Real.sqrt 2 / 2
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  have hlen : Dynamics.ietTotalLength l = 1 := by
    rw [Dynamics.ietTotalLength_apply]
    simp [Fin.sum_univ_two, l]
  have hsum1 : l 0 + l 1 = 1 := by simp [l]
  have hirr : Irrational (l 1 / (l 0 + l 1)) := by
    rw [hsum1, div_one]
    have hmul := irrational_sqrt_two.mul_ratCast (q := (1 / 2 : ℚ)) (by norm_num)
    simpa [l, div_eq_mul_inv] using hmul
  have hT : Ergodic (Dynamics.ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl)
      (Dynamics.ietSubtypeNormalizedVolume l) :=
    (Dynamics.ergodic_swap_fin_two_iff_irrational l hl).mpr hirr
  exact shrinking_target_ergodic_iet (Equiv.swap (0 : Fin 2) 1) hl hlen hT
    (fun m hm n _ hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr))
    (fun n _ ↦ by positivity)
    divergent_inv_succ

end NonVacuity

end Papers.arxiv_2105_00301

