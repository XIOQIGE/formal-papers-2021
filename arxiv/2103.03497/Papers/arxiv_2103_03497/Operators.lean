module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Zhou, "Multiagent based state
   transition algorithm for global optimization", arXiv:2103.03497v1,
   https://arxiv.org/abs/2103.03497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2103_03497.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.MeasureTheory.Measure.Real

/-!
# Guaranteed-Optimality MASTA Operators

This module formalizes Section III.B of Xiaojun Zhou, *Multiagent based state transition algorithm
for global optimization* (`arXiv:2103.03497v1`), covering the four population-distribution
operators designed to preserve symmetry, broaden exploration, decouple coordinate rates, and
contract rotation neighborhoods around the incumbent best solution `best`.

## Main declarations

* `Papers.«arxiv-2103.03497».symmetryOp`, `fixedRateStep_mem_openSegment_pos`,
  `fixedRateStep_mem_openSegment_neg`, `symmetricAugment`, `IsSymmetricAround`, and
  `map_fixedRate_uniformMeasure`: reflection around `best`, open line-segment geometry for
  `0 < η < 1` vs `-1 < η < 0`, population symmetry augmentation with centroid at `best`, symmetry
  preservation under fixed-rate maps and averaging, and pushforward of centered uniform
  distributions.
* `Papers.«arxiv-2103.03497».convexCombStep`, `convexCombStep_mem_convexHull`, and
  `norm_convexCombStep_sub_le`: three-point convex combination update (`eq_convex_combination`),
  hull membership, and contraction radius bounds.
* `Papers.«arxiv-2103.03497».elementwiseLinearStep`, `elementwiseLinearSeq`,
  `tendsto_elementwiseLinearSeq`, `norm_elementwiseLinearStep_sub_le`, and
  `elementwiseConvexStep`: coordinatewise linear and convex MASTA operators
  (`eq_linear_elementwise`, `eq_elementwise_convex`).
* `Papers.«arxiv-2103.03497».rotationStep`, `norm_rotationStep_unit_matrix`,
  `norm_rotationStep_sub_le`, `rotationSeq`, and `tendsto_rotationSeq_of_lt_one`: normalized
  matrix rotation transformation around `best`, closed-ball contraction, and convergence.

## Source correspondence

* `MASTA.tex` (`arXiv:2103.03497v1`, Section III.B lines 736–891):
  symmetry operation (Eq. (15)), convex combination (`eq_convex_combination`), elementwise linear
  and convex operations (`eq_linear_elementwise`, `eq_elementwise_convex`), and rotation
  transformation (Eqs. (19)–(20)).
-/

public section

noncomputable section

open Filter MeasureTheory

open scoped Topology ENNReal

namespace Papers.arxiv_2103_03497

section SymmetryOperation

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Symmetry operation reflecting a candidate solution `x` across the incumbent best solution
`best`: `symmetryOp best x = 2 • best - x` (`MASTA.tex`, Eq. (15)). -/
def symmetryOp (best x : E) : E :=
  (2 : ℝ) • best - x

theorem symmetryOp_def (best x : E) :
    symmetryOp best x = (2 : ℝ) • best - x := by
  rw [symmetryOp]

@[simp]
theorem symmetryOp_involutive (best x : E) :
    symmetryOp best (symmetryOp best x) = x := by
  rw [symmetryOp_def, symmetryOp_def]
  module

@[simp]
theorem symmetryOp_self (best : E) : symmetryOp best best = best := by
  rw [symmetryOp_def]
  module

/-- Defining reflection identity: `overline{x} - best = best - x` (`MASTA.tex:742`). -/
theorem symmetryOp_sub (best x : E) : symmetryOp best x - best = best - x := by
  rw [symmetryOp_def]
  module

/-- Midpoint of `x` and its reflection `symmetryOp best x` is `best`. -/
theorem symmetryOp_midpoint (best x : E) : (1 / 2 : ℝ) • (x + symmetryOp best x) = best := by
  rw [symmetryOp_def]
  module

/-- Action of `symmetryOp` on a single fixed-rate step (`MASTA.tex:788`):
`2 best - (η x + (1 - η) best) = best - η (x - best)`. -/
theorem symmetryOp_fixedRateStep (η : ℝ) (best x : E) :
    symmetryOp best (η • x + (1 - η) • best) = best - η • (x - best) := by
  rw [symmetryOp_def]
  module

/-- When `0 < η < 1`, the fixed-rate step `η • x + (1 - η) • best` lies on the open line segment
between `x` and `best` (`MASTA.tex:741`). -/
theorem fixedRateStep_mem_openSegment_pos {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (best x : E) :
    η • x + (1 - η) • best ∈ openSegment ℝ x best :=
  ⟨η, 1 - η, h0, sub_pos.mpr h1, add_sub_cancel η 1, rfl⟩

/-- When `-1 < η < 0`, the fixed-rate step `η • x + (1 - η) • best` lies on the open line segment
between `best` and the symmetric point `symmetryOp best x = 2 • best - x` (`MASTA.tex:741-742`). -/
theorem fixedRateStep_mem_openSegment_neg {η : ℝ} (hneg1 : -1 < η) (h0 : η < 0) (best x : E) :
    η • x + (1 - η) • best ∈ openSegment ℝ best (symmetryOp best x) := by
  refine ⟨1 + η, -η, by linarith, by linarith, by ring, ?_⟩
  rw [symmetryOp_def]
  module

/-- Symmetrically augmented population combining each agent `pop i` with its reflection
`symmetryOp best (pop i)`. -/
def symmetricAugment (best : E) {N : ℕ} (pop : Fin N → E) : Fin N ⊕ Fin N → E :=
  Sum.elim pop (fun i ↦ symmetryOp best (pop i))

theorem symmetricAugment_def (best : E) {N : ℕ} (pop : Fin N → E) :
    symmetricAugment best pop = Sum.elim pop (fun i ↦ symmetryOp best (pop i)) := by
  rw [symmetricAugment]

@[simp]
theorem symmetricAugment_inl (best : E) {N : ℕ} (pop : Fin N → E) (i : Fin N) :
    symmetricAugment best pop (Sum.inl i) = pop i := by
  rw [symmetricAugment_def, Sum.elim_inl]

@[simp]
theorem symmetricAugment_inr (best : E) {N : ℕ} (pop : Fin N → E) (i : Fin N) :
    symmetricAugment best pop (Sum.inr i) = symmetryOp best (pop i) := by
  rw [symmetricAugment_def, Sum.elim_inr]

/-- The sum of the symmetrically augmented population equals `(2 * N) • best`. -/
theorem sum_symmetricAugment (best : E) {N : ℕ} (pop : Fin N → E) :
    ∑ z, symmetricAugment best pop z = (2 * (N : ℝ)) • best := by
  rw [symmetricAugment_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  have hpair : ∀ i : Fin N, pop i + symmetryOp best (pop i) = (2 : ℝ) • best := by
    intro i
    rw [symmetryOp_def]
    module
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (N : ℝ) 2]

/-- Whenever the population size `N` is positive, the centroid of the symmetrically augmented
population is exactly `best`. -/
theorem centroid_symmetricAugment (best : E) {N : ℕ} (hN : 0 < N) (pop : Fin N → E) :
    (2 * (N : ℝ))⁻¹ • ∑ z, symmetricAugment best pop z = best := by
  rw [sum_symmetricAugment, smul_smul]
  have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hne, one_smul]

end Algebraic

section NormedAndMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetry preserves Euclidean/normed distance to `best`. -/
theorem norm_symmetryOp_sub (best x : E) : ‖symmetryOp best x - best‖ = ‖x - best‖ := by
  rw [symmetryOp_sub, norm_sub_rev]

/-- Symmetry commutes with the varying-rate MASTA trajectory `varyingRateSeq`. -/
theorem symmetryOp_varyingRateSeq (η : ℕ → ℝ) (best x₀ : E) (k : ℕ) :
    symmetryOp best (varyingRateSeq η best x₀ k) =
      varyingRateSeq η best (symmetryOp best x₀) k := by
  rw [varyingRateSeq_eq, varyingRateSeq_eq, symmetryOp_def, symmetryOp_def]
  module

theorem continuous_symmetryOp (best : E) : Continuous (symmetryOp best : E → E) := by
  have h : (symmetryOp best : E → E) = fun x ↦ (2 : ℝ) • best - x :=
    funext (symmetryOp_def best)
  rw [h]
  fun_prop

theorem measurable_symmetryOp [MeasurableSpace E] [BorelSpace E] (best : E) :
    Measurable (symmetryOp best : E → E) :=
  (continuous_symmetryOp best).measurable

/-- A measure `μ` is symmetric around `best` if pushing forward by `symmetryOp best` preserves
`μ`. -/
def IsSymmetricAround [MeasurableSpace E] (best : E) (μ : Measure E) : Prop :=
  μ.map (symmetryOp best) = μ

theorem isSymmetricAround_def [MeasurableSpace E] (best : E) (μ : Measure E) :
    IsSymmetricAround best μ ↔ μ.map (symmetryOp best) = μ := by
  rw [IsSymmetricAround]

/-- Fixed-rate updates preserve symmetry around `best` (`MASTA.tex:762`). -/
theorem isSymmetricAround_fixedRate_map [MeasurableSpace E] [BorelSpace E] {best : E}
    {μ : Measure E} (hμ : IsSymmetricAround best μ) (η : ℝ) :
    IsSymmetricAround best (μ.map (fun x ↦ η • x + (1 - η) • best)) := by
  rw [isSymmetricAround_def] at hμ ⊢
  have hf_meas : Measurable (fun x : E ↦ η • x + (1 - η) • best) := by fun_prop
  have hS_meas : Measurable (symmetryOp best : E → E) := measurable_symmetryOp best
  have hcomm : (symmetryOp best) ∘ (fun x : E ↦ η • x + (1 - η) • best) =
      (fun x : E ↦ η • x + (1 - η) • best) ∘ (symmetryOp best) := by
    ext x
    simp only [Function.comp_apply, symmetryOp_def]
    module
  rw [Measure.map_map hS_meas hf_meas, hcomm, ← Measure.map_map hf_meas hS_meas, hμ]

/-- Symmetrizing any measure `μ` by averaging with its reflection produces a measure symmetric
around `best`. -/
theorem isSymmetricAround_avg [MeasurableSpace E] {best : E} {μ : Measure E}
    (hS : Measurable (symmetryOp best : E → E)) :
    IsSymmetricAround best ((1 / 2 : ℝ≥0∞) • (μ + μ.map (symmetryOp best))) := by
  rw [isSymmetricAround_def, Measure.map_smul, Measure.map_add _ _ hS,
    Measure.map_map hS hS]
  · have hid : (symmetryOp best ∘ symmetryOp best : E → E) = id := by
      ext x
      exact symmetryOp_involutive best x
    rw [hid, Measure.map_id, add_comm]
  · exact hS.aemeasurable

/-- Averaging a probability measure with its reflection yields a probability measure. -/
theorem isProbabilityMeasure_symmetricAvg [MeasurableSpace E] {best : E} {μ : Measure E}
    [IsProbabilityMeasure μ] (hS : Measurable (symmetryOp best : E → E)) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (μ + μ.map (symmetryOp best))) := by
  refine ⟨?_⟩
  rw [_root_.smul_apply, _root_.add_apply, Measure.map_apply hS MeasurableSet.univ,
    Set.preimage_univ, measure_univ, smul_eq_mul, one_div, ← two_mul, mul_one]
  exact ENNReal.inv_mul_cancel two_ne_zero (by norm_num)

/-- Pushing forward a uniform distribution centered at `best` by a nonzero fixed-rate step
produces a uniform distribution centered at `best` with radius `|η| * r`. -/
theorem map_fixedRate_uniformMeasure {best r η : ℝ} (hr : 0 < r) (hη : η ≠ 0) :
    (TauCeti.Probability.uniformMeasure (best - r) (best + r)).map
        (fun x ↦ η * x + (1 - η) * best) =
      TauCeti.Probability.uniformMeasure (best - |η| * r) (best + |η| * r) := by
  let f : ℝ → ℝ := fun x ↦ η * x + (1 - η) * best
  have hf_meas : Measurable f := by fun_prop
  have hlen : (best + r) - (best - r) = 2 * r := by ring
  have hlen' : (best + |η| * r) - (best - |η| * r) = 2 * |η| * r := by ring
  have hmap_vol : volume.map f = ENNReal.ofReal |η⁻¹| • volume :=
    TauCeti.map_volume_mul_add hη ((1 - η) * best)
  have hcoeff :
      (ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal |η⁻¹| =
        (ENNReal.ofReal (2 * |η| * r))⁻¹ := by
    have h1 : 0 < 2 * r := by positivity
    have h2 : 0 < |η| := abs_pos.mpr hη
    rw [abs_inv, ← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    field_simp
  rw [TauCeti.Probability.uniformMeasure_eq_smul, TauCeti.Probability.uniformMeasure_eq_smul,
    hlen, hlen', Measure.map_smul]
  swap
  · exact hf_meas.aemeasurable
  rcases lt_or_gt_of_ne hη with hη_neg | hη_pos
  · have hpre : f ⁻¹' Set.Ico (best - |η| * r) (best + |η| * r) =
        Set.Ioc (best - r) (best + r) := by
      ext x
      simp only [f, Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc, abs_of_neg hη_neg]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : η * r ≤ η * (x - best) := by linarith
        have h2' : η * (x - best) < -(η * r) := by linarith
        constructor <;> nlinarith
      · rintro ⟨h1, h2⟩
        have h1' : -r < x - best := by linarith
        have h2' : x - best ≤ r := by linarith
        constructor <;> nlinarith
    rw [← hpre, ← Measure.restrict_map hf_meas measurableSet_Ico, hmap_vol,
      Measure.restrict_smul, Measure.restrict_congr_set Ico_ae_eq_Ioc, smul_smul, hcoeff]
  · have hpre : f ⁻¹' Set.Ioc (best - |η| * r) (best + |η| * r) =
        Set.Ioc (best - r) (best + r) := by
      ext x
      simp only [f, Set.mem_preimage, Set.mem_Ioc, abs_of_pos hη_pos]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : -(η * r) < η * (x - best) := by linarith
        have h2' : η * (x - best) ≤ η * r := by linarith
        constructor <;> nlinarith
      · rintro ⟨h1, h2⟩
        have h1' : -r < x - best := by linarith
        have h2' : x - best ≤ r := by linarith
        constructor <;> nlinarith
    rw [← hpre, ← Measure.restrict_map hf_meas measurableSet_Ioc, hmap_vol,
      Measure.restrict_smul, smul_smul, hcoeff]

/-- Every centered uniform distribution `uniformMeasure (best - r) (best + r)` is symmetric
around `best`. -/
theorem isSymmetricAround_uniformMeasure {best r : ℝ} (hr : 0 < r) :
    IsSymmetricAround best (TauCeti.Probability.uniformMeasure (best - r) (best + r)) := by
  rw [isSymmetricAround_def]
  have hS : (symmetryOp best : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * x + (1 - (-1 : ℝ)) * best := by
    ext x
    rw [symmetryOp_def, smul_eq_mul]
    ring
  rw [hS]
  simpa using map_fixedRate_uniformMeasure (best := best) (r := r) (η := -1) hr (by norm_num)

end NormedAndMeasure

end SymmetryOperation

section ConvexCombination

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Three-point convex combination update (`eq_convex_combination`):
`x_{k+1} = η • x + ζ • y + (1 - η - ζ) • best`. -/
def convexCombStep (η ζ : ℝ) (x y best : E) : E :=
  η • x + ζ • y + (1 - η - ζ) • best

theorem convexCombStep_def (η ζ : ℝ) (x y best : E) :
    convexCombStep η ζ x y best = η • x + ζ • y + (1 - η - ζ) • best := by
  rw [convexCombStep]

/-- Deviation of `convexCombStep` from `best`. -/
theorem convexCombStep_sub_best (η ζ : ℝ) (x y best : E) :
    convexCombStep η ζ x y best - best = η • (x - best) + ζ • (y - best) := by
  rw [convexCombStep_def]
  module

/-- When `0 ≤ η`, `0 ≤ ζ`, and `η + ζ ≤ 1`, `convexCombStep η ζ x y best` lies in the convex
hull of `{x, y, best}` (`MASTA.tex:829`). -/
theorem convexCombStep_mem_convexHull {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hsum : η + ζ ≤ 1) (x y best : E) :
    convexCombStep η ζ x y best ∈ convexHull ℝ ({x, y, best} : Set E) := by
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨Fin 3, inferInstance, ![η, ζ, 1 - η - ζ], ![x, y, best], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three, convexCombStep_def]

end Algebraic

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triangle-inequality bound on the displacement of `convexCombStep` from `best`. -/
theorem norm_convexCombStep_sub_le (η ζ : ℝ) (x y best : E) :
    ‖convexCombStep η ζ x y best - best‖ ≤ |η| * ‖x - best‖ + |ζ| * ‖y - best‖ := by
  rw [convexCombStep_sub_best]
  calc
    ‖η • (x - best) + ζ • (y - best)‖
      ≤ ‖η • (x - best)‖ + ‖ζ • (y - best)‖ := norm_add_le _ _
    _ = |η| * ‖x - best‖ + |ζ| * ‖y - best‖ := by
        simp [norm_smul, Real.norm_eq_abs]

/-- Contraction radius bound for nonnegative convex combination weights `η + ζ ≤ c`. -/
theorem norm_convexCombStep_sub_le_mul {η ζ c R : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hsum : η + ζ ≤ c) {x y best : E} (hx : ‖x - best‖ ≤ R) (hy : ‖y - best‖ ≤ R) :
    ‖convexCombStep η ζ x y best - best‖ ≤ c * R := by
  have hR : 0 ≤ R := (norm_nonneg (x - best)).trans hx
  calc
    ‖convexCombStep η ζ x y best - best‖
      ≤ |η| * ‖x - best‖ + |ζ| * ‖y - best‖ := norm_convexCombStep_sub_le η ζ x y best
    _ = η * ‖x - best‖ + ζ * ‖y - best‖ := by rw [abs_of_nonneg hη, abs_of_nonneg hζ]
    _ ≤ η * R + ζ * R := by gcongr
    _ = (η + ζ) * R := by ring
    _ ≤ c * R := by gcongr

theorem convexCombStep_mem_closedBall {η ζ c R : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hsum : η + ζ ≤ c) {x y best : E} (hx : ‖x - best‖ ≤ R) (hy : ‖y - best‖ ≤ R) :
    convexCombStep η ζ x y best ∈ Metric.closedBall best (c * R) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_convexCombStep_sub_le_mul hη hζ hsum hx hy

end Normed

end ConvexCombination

section ElementwiseOperations

/-- Elementwise linear MASTA step (`eq_linear_elementwise`):
`x'_{d} = best_d + η_d (x_d - best_d)`. -/
def elementwiseLinearStep {n : ℕ} (η : Fin n → ℝ)
    (x best : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun d ↦ best d + η d * (x d - best d))

theorem elementwiseLinearStep_def {n : ℕ} (η : Fin n → ℝ)
    (x best : EuclideanSpace ℝ (Fin n)) :
    elementwiseLinearStep η x best =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun d ↦ best d + η d * (x d - best d)) := by
  rw [elementwiseLinearStep]

@[simp]
theorem elementwiseLinearStep_apply {n : ℕ} (η : Fin n → ℝ)
    (x best : EuclideanSpace ℝ (Fin n)) (d : Fin n) :
    elementwiseLinearStep η x best d = best d + η d * (x d - best d) := by
  rw [elementwiseLinearStep_def]
  rfl

/-- Iterated elementwise linear MASTA sequence with coordinate-dependent schedule `η k d`. -/
def elementwiseLinearSeq {n : ℕ} (η : ℕ → Fin n → ℝ)
    (best x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => elementwiseLinearStep (η k) (elementwiseLinearSeq η best x₀ k) best

@[simp]
theorem elementwiseLinearSeq_zero {n : ℕ} (η : ℕ → Fin n → ℝ)
    (best x₀ : EuclideanSpace ℝ (Fin n)) :
    elementwiseLinearSeq η best x₀ 0 = x₀ := by
  rw [elementwiseLinearSeq]

@[simp]
theorem elementwiseLinearSeq_succ {n : ℕ} (η : ℕ → Fin n → ℝ)
    (best x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    elementwiseLinearSeq η best x₀ (k + 1) =
      elementwiseLinearStep (η k) (elementwiseLinearSeq η best x₀ k) best := by
  rw [elementwiseLinearSeq]

/-- Coordinatewise closed form of `elementwiseLinearSeq`:
`x_{k,d} = best_d + (∏_{j < k} η_{j,d}) (x_{0,d} - best_d)`. -/
theorem elementwiseLinearSeq_apply {n : ℕ} (η : ℕ → Fin n → ℝ)
    (best x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (d : Fin n) :
    elementwiseLinearSeq η best x₀ k d =
      best d + (∏ j ∈ Finset.range k, η j d) * (x₀ d - best d) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [elementwiseLinearSeq_succ, elementwiseLinearStep_apply, ih, Finset.prod_range_succ]
      ring

/-- Elementwise convergence theorem: if each coordinate product `∏_{j < k} η_{j,d}` tends to `0`,
then `elementwiseLinearSeq η best x₀` converges to `best` in `EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_elementwiseLinearSeq {n : ℕ} {η : ℕ → Fin n → ℝ}
    (hη : ∀ d, Tendsto (fun k ↦ ∏ j ∈ Finset.range k, η j d) atTop (𝓝 0))
    (best x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (elementwiseLinearSeq η best x₀) atTop (𝓝 best) := by
  have hpi : Tendsto (fun k d ↦ elementwiseLinearSeq η best x₀ k d) atTop
      (𝓝 (fun d ↦ best d)) := by
    refine tendsto_pi_nhds.mpr fun d ↦ ?_
    have hmul : Tendsto (fun k ↦ (∏ j ∈ Finset.range k, η j d) * (x₀ d - best d))
        atTop (𝓝 (0 * (x₀ d - best d))) :=
      (hη d).mul tendsto_const_nhds
    rw [zero_mul] at hmul
    have hadd : Tendsto (fun k ↦ best d + (∏ j ∈ Finset.range k, η j d) * (x₀ d - best d))
        atTop (𝓝 (best d + 0)) :=
      tendsto_const_nhds.add hmul
    rw [add_zero] at hadd
    exact hadd.congr (fun k ↦ (elementwiseLinearSeq_apply η best x₀ k d).symm)
  have hcont :
      Tendsto (fun k ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
          (fun d ↦ elementwiseLinearSeq η best x₀ k d))
        atTop (𝓝 ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun d ↦ best d))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto _ |>.comp hpi
  simpa using hcont

/-- Constant-schedule specialization of `tendsto_elementwiseLinearSeq`: if `∀ d, |η₀ d| < 1`,
the elementwise linear MASTA sequence converges to `best`. -/
theorem tendsto_elementwiseLinearSeq_const {n : ℕ} {η₀ : Fin n → ℝ}
    (hη : ∀ d, |η₀ d| < 1) (best x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (elementwiseLinearSeq (fun _ ↦ η₀) best x₀) atTop (𝓝 best) := by
  refine tendsto_elementwiseLinearSeq (fun d ↦ ?_) best x₀
  simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hη d)

/-- Euclidean contraction bound for `elementwiseLinearStep` when `∀ d, |η d| ≤ c`. -/
theorem norm_elementwiseLinearStep_sub_le {n : ℕ} {η : Fin n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hη : ∀ d, |η d| ≤ c) (x best : EuclideanSpace ℝ (Fin n)) :
    ‖elementwiseLinearStep η x best - best‖ ≤ c * ‖x - best‖ := by
  have hsq : ‖elementwiseLinearStep η x best - best‖ ^ 2 ≤ (c * ‖x - best‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    simp only [PiLp.sub_apply, elementwiseLinearStep_apply, add_sub_cancel_left, Real.norm_eq_abs,
      sq_abs]
    rw [mul_pow]
    have hη_sq : η d ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hc]; exact hη d)
    exact mul_le_mul_of_nonneg_right hη_sq (sq_nonneg _)
  exact abs_le_of_sq_le_sq' hsq (mul_nonneg hc (norm_nonneg _)) |>.2

/-- Elementwise convex combination MASTA step (`eq_elementwise_convex`, Remark 1):
`x'_{d} = best_d + η_d (x_d - best_d) + ζ_d (y_d - best_d)`. -/
def elementwiseConvexStep {n : ℕ} (η ζ : Fin n → ℝ)
    (x y best : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun d ↦ best d + η d * (x d - best d) + ζ d * (y d - best d))

theorem elementwiseConvexStep_def {n : ℕ} (η ζ : Fin n → ℝ)
    (x y best : EuclideanSpace ℝ (Fin n)) :
    elementwiseConvexStep η ζ x y best =
      (EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun d ↦ best d + η d * (x d - best d) + ζ d * (y d - best d)) := by
  rw [elementwiseConvexStep]

@[simp]
theorem elementwiseConvexStep_apply {n : ℕ} (η ζ : Fin n → ℝ)
    (x y best : EuclideanSpace ℝ (Fin n)) (d : Fin n) :
    elementwiseConvexStep η ζ x y best d =
      best d + η d * (x d - best d) + ζ d * (y d - best d) := by
  rw [elementwiseConvexStep_def]
  rfl

/-- Each coordinate of `elementwiseConvexStep` equals the 1D `convexCombStep` in that
coordinate. -/
theorem elementwiseConvexStep_apply_eq_convexCombStep {n : ℕ} (η ζ : Fin n → ℝ)
    (x y best : EuclideanSpace ℝ (Fin n)) (d : Fin n) :
    elementwiseConvexStep η ζ x y best d =
      convexCombStep (η d) (ζ d) (x d) (y d) (best d) := by
  rw [elementwiseConvexStep_apply, convexCombStep_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- When `0 ≤ η d`, `0 ≤ ζ d`, and `η d + ζ d ≤ 1`, the `d`-th coordinate of
`elementwiseConvexStep` lies in the convex hull of `{x d, y d, best d}`. -/
theorem elementwiseConvexStep_apply_mem_convexHull {n : ℕ} {η ζ : Fin n → ℝ}
    {x y best : EuclideanSpace ℝ (Fin n)} {d : Fin n}
    (hη : 0 ≤ η d) (hζ : 0 ≤ ζ d) (hsum : η d + ζ d ≤ 1) :
    elementwiseConvexStep η ζ x y best d ∈ convexHull ℝ ({x d, y d, best d} : Set ℝ) := by
  rw [elementwiseConvexStep_apply_eq_convexCombStep]
  exact convexCombStep_mem_convexHull hη hζ hsum (x d) (y d) (best d)

end ElementwiseOperations

section RotationTransformation

/-- MASTA rotation transformation around `best` (`MASTA.tex`, Eq. (19)):
`best + (η / ‖R‖) • (R * (x - best))`, where `‖R‖` is the Euclidean (`ℓ² → ℓ²`) operator norm. -/
def rotationStep {n : ℕ} (η : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x best : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  best + (η / ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖) •
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R (x - best))

theorem rotationStep_def {n : ℕ} (η : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x best : EuclideanSpace ℝ (Fin n)) :
    rotationStep η R x best =
      best + (η / ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖) •
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R (x - best)) := by
  rw [rotationStep]

theorem rotationStep_sub_best {n : ℕ} (η : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x best : EuclideanSpace ℝ (Fin n)) :
    rotationStep η R x best - best =
      (η / ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖) •
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R (x - best)) := by
  rw [rotationStep_def, add_sub_cancel_left]

/-- For any nonzero matrix `R`, normalizing `Matrix.toEuclideanCLM R` by its operator norm yields
a unit-norm operator. -/
theorem norm_rotationStep_unit_matrix {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ≠ 0) :
    ‖‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖⁻¹ •
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖ = 1 := by
  have hT : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R ≠ 0 := by
    intro h0
    apply hR
    exact Matrix.toEuclideanCLM.injective (by simpa using h0)
  have hpos : 0 < ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖ := norm_pos_iff.mpr hT
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Hypersphere contraction inequality for `rotationStep` (`MASTA.tex`, Eq. (20)):
for `0 ≤ η`, `‖rotationStep η R x best - best‖ ≤ η * ‖x - best‖`. -/
theorem norm_rotationStep_sub_le {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (R : Matrix (Fin n) (Fin n) ℝ) (x best : EuclideanSpace ℝ (Fin n)) :
    ‖rotationStep η R x best - best‖ ≤ η * ‖x - best‖ := by
  rw [rotationStep_sub_best]
  set T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R
  by_cases hT : ‖T‖ = 0
  · simp [hT, mul_nonneg hη (norm_nonneg _)]
  · have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hη hpos.le)]
    calc
      (η / ‖T‖) * ‖T (x - best)‖
        ≤ (η / ‖T‖) * (‖T‖ * ‖x - best‖) := by
            gcongr
            exact T.le_opNorm (x - best)
      _ = η * ‖x - best‖ := by
            field_simp [hT]

/-- Closed-ball formulation of Eq. (20): `rotationStep η R x best` lies in the closed ball of
radius `η * ‖x - best‖` centered at `best`. -/
theorem rotationStep_mem_closedBall {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (R : Matrix (Fin n) (Fin n) ℝ) (x best : EuclideanSpace ℝ (Fin n)) :
    rotationStep η R x best ∈ Metric.closedBall best (η * ‖x - best‖) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_rotationStep_sub_le hη R x best

/-- Iterated MASTA rotation sequence with step-dependent random matrices `R k`. -/
def rotationSeq {n : ℕ} (η : ℝ) (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (best x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => rotationStep η (R k) (rotationSeq η R best x₀ k) best

@[simp]
theorem rotationSeq_zero {n : ℕ} (η : ℝ) (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (best x₀ : EuclideanSpace ℝ (Fin n)) :
    rotationSeq η R best x₀ 0 = x₀ := by
  rw [rotationSeq]

@[simp]
theorem rotationSeq_succ {n : ℕ} (η : ℝ) (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (best x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    rotationSeq η R best x₀ (k + 1) =
      rotationStep η (R k) (rotationSeq η R best x₀ k) best := by
  rw [rotationSeq]

/-- Geometric error bound for `rotationSeq`: `‖x_k - best‖ ≤ η^k ‖x₀ - best‖` for `0 ≤ η`. -/
theorem norm_rotationSeq_sub_le {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (R : ℕ → Matrix (Fin n) (Fin n) ℝ) (best x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖rotationSeq η R best x₀ k - best‖ ≤ η ^ k * ‖x₀ - best‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [rotationSeq_succ, pow_succ']
      calc
        ‖rotationStep η (R k) (rotationSeq η R best x₀ k) best - best‖
          ≤ η * ‖rotationSeq η R best x₀ k - best‖ :=
              norm_rotationStep_sub_le hη (R k) _ best
        _ ≤ η * (η ^ k * ‖x₀ - best‖) := by gcongr
        _ = (η * η ^ k) * ‖x₀ - best‖ := by ring

/-- When `0 ≤ η < 1`, the iterated rotation sequence converges to `best` regardless of the
matrix sequence `R`. -/
theorem tendsto_rotationSeq_of_lt_one {n : ℕ} {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (R : ℕ → Matrix (Fin n) (Fin n) ℝ) (best x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (rotationSeq η R best x₀) atTop (𝓝 best) := by
  have hpow : Tendsto (fun k : ℕ ↦ η ^ k * ‖x₀ - best‖) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hη₀ hη₁).mul_const ‖x₀ - best‖
    simpa only [zero_mul] using h
  have hnorm : Tendsto (fun k ↦ ‖rotationSeq η R best x₀ k - best‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (norm_rotationSeq_sub_le hη₀ R best x₀) hpow
  rw [tendsto_sub_nhds_zero_iff.symm]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end RotationTransformation

end Papers.arxiv_2103_03497
