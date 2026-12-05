module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ben-Naim, P. L. Krapivsky, "Monotonicity
   in the averaging process", arXiv:2109.06984 (v1), https://arxiv.org/abs/2109.06984, DOI:
   https://doi.org/10.1088/1751-8121/ac354f. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2109_06984.AveragingProcess

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Monotonic Agents, Master Equations, and Self-Similar Scaling

This module formalizes the linear kinetic rate equations for monotonically decreasing agents,
reflection symmetry for monotonically increasing agents, the total monotonic fraction rate
equation, universal exponential-to-unity bounds, the large-opinion multiplicative cascade, the
self-similar scaling eigenvalue problem, and the left- and right-tail algebraic asymptotics from
Section 3 and Appendix A of E. Ben-Naim and P. L. Krapivsky, *Monotonicity in the averaging
process* (`arXiv:2109.06984v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_06984.partialMonotonicOp` and `Papers.arxiv_2109_06984.monotonicOp`:
  linear kinetic rate operators governing the monotonic agent density `M(v, t)` under partial
  averaging (`\eqref{Mvt-eq-p}`) and pure averaging (`\eqref{Mvt-eq}`).
- `Papers.arxiv_2109_06984.monotonicOp_reflect`: dual rate equation for monotonically
  increasing agents `M(-v, t)` when the opinion density `F` is even.
- `Papers.arxiv_2109_06984.integral_monotonicOp_eq`: total monotonic fraction rate equation
  `dM/dt = -∫ du M(u, t) ∫_u^∞ dv F(v, t)` (`\eqref{Mt-eq}`).
- `Papers.arxiv_2109_06984.monotonicFraction_le_one`,
  `Papers.arxiv_2109_06984.exp_neg_le_monotonicFraction`, and
  `Papers.arxiv_2109_06984.nonInteractingDensity_deriv`: universal bounds `e^{-t} ≤ M(t) ≤ 1`
  for `0 ≤ t`.
- `Papers.arxiv_2109_06984.cascadeOp` and `Papers.arxiv_2109_06984.partialCascadeOp`:
  large-`v` multiplicative cascade operators (`\eqref{cascade-eq}`).
- `Papers.arxiv_2109_06984.selfSimilarMonotonic`,
  `Papers.arxiv_2109_06984.integral_selfSimilarMonotonic_eq`,
  `Papers.arxiv_2109_06984.monotonicScalingOp`, and
  `Papers.arxiv_2109_06984.selfSimilarMonotonic_solves_iff`: self-similar scaling ansatz
  `\eqref{Mvt-scaling}`, integrated decay `∫ dv M(v, t) = A e^{-α t}` (`\eqref{Mt}`), and linear
  integro-differential eigenvalue equation `\eqref{MV-eq}`.
- `Papers.arxiv_2109_06984.monotonicTailScalingOp`,
  `Papers.arxiv_2109_06984.selfSimilarMonotonic_solves_cascade_iff`,
  `Papers.arxiv_2109_06984.selfSimilarMonotonicPartial`, and
  `Papers.arxiv_2109_06984.selfSimilarMonotonicPartial_solves_cascade_iff`:
  difference-differential scaling tail equations for pure (`\eqref{MV-tail-eq}`) and partial
  averaging (`\eqref{alpha-nu-p}`).
- `Papers.arxiv_2109_06984.integral_Ioi_scaling_eq_Iic`,
  `Papers.arxiv_2109_06984.tendsto_rpow_mul_integral_Ioi_right`,
  `Papers.arxiv_2109_06984.tendsto_rpow_mul_integral_Ioi_rpow_right`,
  `Papers.arxiv_2109_06984.leftTailPowerLaw_ode`,
  `Papers.arxiv_2109_06984.tendsto_rpow_mul_integral_Iic_left`, and
  `Papers.arxiv_2109_06984.tendsto_rpow_mul_monotonicScalingOp_left`: right-tail cascade
  asymptotics `2 ∫_V^∞ ℳ(U) ℱ(2V - U) dU ~ 2 ℳ(2V)` (`V → +∞`) and left-tail change of variables
  `U = 2V - W`, algebraic tail `ℳ(V) ~ (-V)^{-(5 - 4α)}`, and asymptotic negligibility as
  `V → -∞` (`\eqref{cascade-eq}`, `\eqref{MV-tail-eq}`, `\eqref{MV-tails}`).
- `Papers.arxiv_2109_06984.monotonicPosFraction`,
  `Papers.arxiv_2109_06984.monotonicNegFraction`, and
  `Papers.arxiv_2109_06984.monotonicPosFraction_add_monotonicNegFraction_eq_one`: positive and
  negative monotonic opinion fractions `M_+ + M_- = 1` (`\eqref{M+}`).

## Source correspondence

- `\eqref{Mvt-eq}` (`monotonicity.tex:203`): `monotonicOp`.
- `\eqref{Mt-eq}` (`monotonicity.tex:217`): `integral_monotonicOp_eq`.
- `\eqref{cascade-eq}` (`monotonicity.tex:236`): `cascadeOp`,
  `tendsto_rpow_mul_integral_Ioi_right`, `tendsto_rpow_mul_integral_Ioi_rpow_right`.
- `\eqref{Mvt-scaling}` (`monotonicity.tex:269`): `selfSimilarMonotonic`.
- `\eqref{MV-tail-eq}` (`monotonicity.tex:282`): `monotonicTailScalingOp`,
  `tendsto_rpow_mul_integral_Ioi_rpow_right`.
- `\eqref{MV-eq}` (`monotonicity.tex:329`): `monotonicScalingOp`.
- `\eqref{MV-tails}` (`monotonicity.tex:354`): `integral_Ioi_scaling_eq_Iic`,
  `leftTailPowerLaw_ode`, `tendsto_rpow_mul_integral_Iic_left`,
  `tendsto_rpow_mul_monotonicScalingOp_left`.
- `\eqref{M+}` (`monotonicity.tex:378`): `monotonicPosFraction`, `monotonicNegFraction`,
  `monotonicPosFraction_add_monotonicNegFraction_eq_one`.
- `\eqref{Mvt-eq-p}` (`monotonicity.tex:634`): `partialMonotonicOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06984

open MeasureTheory Topology

/-! ### Monotonic Agent Linear Kinetic Operators -/

/-- Right-hand side `(1 / q) ∫_v^∞ du M(u) F((v - p u) / q) - M(v)` with `q = 1 - p` of the
linear rate equation for monotonic agents under partial averaging (`\eqref{Mvt-eq-p}`). -/
@[expose] noncomputable def partialMonotonicOp (p : ℝ) (M F : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / (1 - p)) * (∫ u in Set.Ioi v, M u * F ((v - p * u) / (1 - p))) - M v

/-- Evaluation lemma for `partialMonotonicOp`. -/
@[simp]
theorem partialMonotonicOp_apply (p : ℝ) (M F : ℝ → ℝ) (v : ℝ) :
    partialMonotonicOp p M F v =
      (1 / (1 - p)) * (∫ u in Set.Ioi v, M u * F ((v - p * u) / (1 - p))) - M v :=
  rfl

/-- Right-hand side `2 ∫_v^∞ du M(u) F(2v - u) - M(v)` of the linear rate equation for
monotonic agents under pure averaging (`\eqref{Mvt-eq}`). -/
@[expose] noncomputable def monotonicOp (M F : ℝ → ℝ) (v : ℝ) : ℝ :=
  (2 * ∫ u in Set.Ioi v, M u * F (2 * v - u)) - M v

/-- Evaluation lemma for `monotonicOp`. -/
@[simp]
theorem monotonicOp_apply (M F : ℝ → ℝ) (v : ℝ) :
    monotonicOp M F v = (2 * ∫ u in Set.Ioi v, M u * F (2 * v - u)) - M v :=
  rfl

/-- At `p = 1/2`, the partial averaging monotonic operator specializes to `monotonicOp`. -/
theorem partialMonotonicOp_half (M F : ℝ → ℝ) (v : ℝ) :
    partialMonotonicOp (1 / 2) M F v = monotonicOp M F v := by
  simp only [partialMonotonicOp_apply, monotonicOp_apply]
  have h1 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [h1]
  congr 2
  refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Set.Ioi v)) fun u _ ↦ ?_
  congr 1
  have h2 : (v - 1 / 2 * u) / (1 - 1 / 2) = 2 * v - u := by ring
  rw [h2]

/-- Dual symmetry for monotonically increasing agents: when `F` is even, `M(-v)` satisfies the
reflected rate equation with integration over `(-∞, v]`. -/
theorem monotonicOp_reflect {M F : ℝ → ℝ} (heven : ∀ x : ℝ, F (-x) = F x) (v : ℝ) :
    monotonicOp M F (-v) = (2 * ∫ u in Set.Iic v, M (-u) * F (2 * v - u)) - M (-v) := by
  simp only [monotonicOp_apply]
  congr 2
  have hneg :
      (∫ u in Set.Ioi (-v), M u * F (2 * -v - u)) =
        ∫ u in Set.Iio v, M (-u) * F (2 * v - u) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
    have hrefl := Measure.integral_comp_mul_left
      ((Set.Ioi (-v)).indicator fun u : ℝ ↦ M u * F (2 * -v - u)) (-1 : ℝ)
    have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
    rw [hnorm, one_smul] at hrefl
    rw [← hrefl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hmem : (-1 : ℝ) * u ∈ Set.Ioi (-v) ↔ u ∈ Set.Iio v := by
      simp only [Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    by_cases hu : u ∈ Set.Iio v
    · have hu' : (-1 : ℝ) * u ∈ Set.Ioi (-v) := hmem.mpr hu
      simp only [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
      have harg : 2 * -v - -1 * u = -(2 * v - u) := by ring
      have hneg_u : (-1 : ℝ) * u = -u := by ring
      rw [harg, hneg_u, heven (2 * v - u)]
    · have hu' : (-1 : ℝ) * u ∉ Set.Ioi (-v) := fun h ↦ hu (hmem.mp h)
      simp only [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
  rw [hneg, integral_Iic_eq_integral_Iio]

/-! ### Total Monotonic Fraction Rate Equation and Universal Bounds -/

private lemma integrable_comp_two_sub {F : ℝ → ℝ} (hF : Integrable F) (u : ℝ) :
    Integrable (fun v : ℝ ↦ F (2 * v - u)) := by
  have h1 : Integrable (fun y : ℝ ↦ F (2 * y)) := hF.comp_mul_left' (by norm_num)
  have h2 : Integrable (fun v : ℝ ↦ F (2 * (v - u / 2))) := h1.comp_sub_right (u / 2)
  refine h2.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  congr 1
  ring

private lemma two_mul_integral_Iio_two_sub {F : ℝ → ℝ} (u : ℝ) :
    2 * ∫ v in Set.Iio u, F (2 * v - u) = ∫ w in Set.Iio u, F w := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
  have hscale := Measure.integral_comp_mul_left
    ((Set.Iio u).indicator fun v : ℝ ↦ F (2 * v - u)) (2⁻¹ : ℝ)
  have hnorm : |(2⁻¹ : ℝ)⁻¹| = 2 := by norm_num
  rw [hnorm, smul_eq_mul] at hscale
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun w : ℝ ↦ (Set.Iio u).indicator (fun v : ℝ ↦ F (2 * v - u)) (2⁻¹ * w)) u
  rw [← hscale, ← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  have hmem : 2⁻¹ * (w + u) ∈ Set.Iio u ↔ w ∈ Set.Iio u := by
    simp only [Set.mem_Iio]
    constructor <;> intro h <;> linarith
  by_cases hw : w ∈ Set.Iio u
  · have hw' : 2⁻¹ * (w + u) ∈ Set.Iio u := hmem.mpr hw
    simp only [Set.indicator_of_mem hw', Set.indicator_of_mem hw]
    congr 1
    ring
  · have hw' : 2⁻¹ * (w + u) ∉ Set.Iio u := fun h ↦ hw (hmem.mp h)
    simp only [Set.indicator_of_notMem hw', Set.indicator_of_notMem hw]

private lemma two_mul_integral_two_sub {F : ℝ → ℝ} (u : ℝ) :
    2 * ∫ v : ℝ, F (2 * v - u) = ∫ w : ℝ, F w := by
  have hscale := Measure.integral_comp_mul_left (fun v : ℝ ↦ F (2 * v - u)) (2⁻¹ : ℝ)
  have hnorm : |(2⁻¹ : ℝ)⁻¹| = 2 := by norm_num
  rw [hnorm, smul_eq_mul] at hscale
  have hshift := integral_add_right_eq_self (μ := volume) (fun w : ℝ ↦ F (2 * (2⁻¹ * w) - u)) u
  rw [← hscale, ← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  congr 1
  ring

private lemma quasiMeasurePreserving_two_sub_prod :
    QuasiMeasurePreserving (fun a : ℝ × ℝ ↦ 2 * a.2 - a.1) (volume.prod volume) volume := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun a ↦ (2 * a.2, a.1)
      invFun := fun a ↦ (a.2, 2⁻¹ * a.1)
      left_inv := fun a ↦ Prod.ext rfl (by ring)
      right_inv := fun a ↦ Prod.ext (by ring) rfl
      map_add' := fun a b ↦ Prod.ext (by dsimp; ring) rfl
      map_smul' := fun r a ↦ Prod.ext (by simp; ring) rfl }
  have hdet : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have h1 : QuasiMeasurePreserving (fun a : ℝ × ℝ ↦ (2 * a.2, a.1))
      (volume.prod volume) (volume.prod volume) :=
    Measure.LinearMap.quasiMeasurePreserving (volume.prod volume) e.toLinearMap hdet
  have h2 : QuasiMeasurePreserving (fun b : ℝ × ℝ ↦ b.1 - b.2) (volume.prod volume) volume :=
    quasiMeasurePreserving_sub volume volume
  have hcomp :
      (fun a : ℝ × ℝ ↦ 2 * a.2 - a.1) =
        (fun b : ℝ × ℝ ↦ b.1 - b.2) ∘ (fun a : ℝ × ℝ ↦ (2 * a.2, a.1)) := by
    ext a
    simp
  rw [hcomp]
  exact h2.comp h1

private lemma integrable_prod_monotonic {M F : ℝ → ℝ} (hM : Integrable M) (hF : Integrable F) :
    Integrable (Function.uncurry fun v u : ℝ ↦ M u * F (2 * v - u)) (volume.prod volume) := by
  have huv :
      Integrable (Function.uncurry fun u v : ℝ ↦ M u * F (2 * v - u)) (volume.prod volume) := by
    have hasm :
        AEStronglyMeasurable
          (Function.uncurry fun u v : ℝ ↦ M u * F (2 * v - u)) (volume.prod volume) :=
      (hM.aestronglyMeasurable.comp_fst).mul
        (hF.aestronglyMeasurable.comp_quasiMeasurePreserving
          quasiMeasurePreserving_two_sub_prod)
    rw [integrable_prod_iff hasm]
    refine ⟨Filter.Eventually.of_forall fun u ↦ ?_, ?_⟩
    · simpa [Function.uncurry] using (integrable_comp_two_sub hF u).const_mul (M u)
    · have hnorm :
          (fun u : ℝ ↦ ∫ v : ℝ, ‖Function.uncurry (fun u v : ℝ ↦ M u * F (2 * v - u)) (u, v)‖) =
            fun u : ℝ ↦ (2⁻¹ * ∫ w : ℝ, ‖F w‖) * ‖M u‖ := by
        ext u
        simp only [Function.uncurry, norm_mul, integral_const_mul]
        have h2 := two_mul_integral_two_sub (F := fun w ↦ ‖F w‖) u
        have h2' : (∫ v : ℝ, ‖F (2 * v - u)‖) = 2⁻¹ * ∫ w : ℝ, ‖F w‖ := by linarith
        rw [h2', mul_comm]
      rw [hnorm]
      exact hM.norm.const_mul _
  exact huv.swap

private lemma integrable_prod_upper_triangle {M F : ℝ → ℝ} (hM : Integrable M) (hF : Integrable F) :
    Integrable (Function.uncurry fun v u : ℝ ↦ if v < u then M u * F (2 * v - u) else 0)
      (volume.prod volume) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS : MeasurableSet S := isOpen_lt continuous_fst continuous_snd |>.measurableSet
  have hind :
      (Function.uncurry fun v u : ℝ ↦ if v < u then M u * F (2 * v - u) else 0) =
        S.indicator (Function.uncurry fun v u : ℝ ↦ M u * F (2 * v - u)) := by
    ext ⟨v, u⟩
    by_cases hvu : v < u <;> simp [S, Function.uncurry, hvu]
  rw [hind]
  exact (integrable_prod_monotonic hM hF).indicator hS

private lemma integral_upper_triangle_u (M F : ℝ → ℝ) (v : ℝ) :
    (∫ u : ℝ, if v < u then M u * F (2 * v - u) else 0) =
      ∫ u in Set.Ioi v, M u * F (2 * v - u) := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hvu : v < u <;> simp [hvu]

private lemma integral_upper_triangle_v (M F : ℝ → ℝ) (u : ℝ) :
    (∫ v : ℝ, if v < u then M u * F (2 * v - u) else 0) =
      M u * ∫ v in Set.Iio u, F (2 * v - u) := by
  rw [← integral_const_mul, ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  by_cases hvu : v < u <;> simp [hvu]

private lemma aestronglyMeasurable_mul_Iio {M F : ℝ → ℝ} (hM : Integrable M) (hF : Integrable F) :
    AEStronglyMeasurable (fun u : ℝ ↦ M u * ∫ w in Set.Iio u, F w) volume := by
  have h1 :=
    (integrable_prod_upper_triangle hM hF).swap.integral_prod_left.aestronglyMeasurable.const_mul
      (2 : ℝ)
  refine h1.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.uncurry, Function.comp_apply, Prod.swap]
  rw [integral_upper_triangle_v, ← mul_assoc, mul_comm 2 (M u), mul_assoc,
    two_mul_integral_Iio_two_sub]

/-- Total monotonic fraction rate equation (`\eqref{Mt-eq}`): integrating `monotonicOp M F` over
all opinions yields `dM/dt = -∫ du M(u) ∫_u^∞ dw F(w)` when `M, F ≥ 0` and `∫ F = 1`. -/
theorem integral_monotonicOp_eq {M F : ℝ → ℝ} (hM : Integrable M) (hF : Integrable F)
    (hM_nonneg : ∀ u : ℝ, 0 ≤ M u) (hF_nonneg : ∀ w : ℝ, 0 ≤ F w)
    (hF_mass : (∫ w : ℝ, F w) = 1) :
    (∫ v : ℝ, monotonicOp M F v) = -∫ u : ℝ, M u * ∫ w in Set.Ioi u, F w := by
  let SG : ℝ → ℝ → ℝ := fun v u ↦ if v < u then M u * F (2 * v - u) else 0
  have hSG_int : Integrable (Function.uncurry SG) (volume.prod volume) :=
    integrable_prod_upper_triangle hM hF
  have hleft_int : Integrable (fun v : ℝ ↦ ∫ u in Set.Ioi v, M u * F (2 * v - u)) := by
    refine hSG_int.integral_prod_left.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    exact integral_upper_triangle_u M F v
  have hswap :
      (∫ v : ℝ, ∫ u in Set.Ioi v, M u * F (2 * v - u)) =
        ∫ u : ℝ, M u * ∫ v in Set.Iio u, F (2 * v - u) := by
    have hs := integral_integral_swap hSG_int
    have hL : (∫ v : ℝ, ∫ u : ℝ, SG v u) = ∫ v : ℝ, ∫ u in Set.Ioi v, M u * F (2 * v - u) :=
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ integral_upper_triangle_u M F v)
    have hR : (∫ u : ℝ, ∫ v : ℝ, SG v u) = ∫ u : ℝ, M u * ∫ v in Set.Iio u, F (2 * v - u) :=
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦ integral_upper_triangle_v M F u)
    rw [← hL, ← hR, hs]
  have htail_compl : ∀ u : ℝ, (∫ w in Set.Iio u, F w) - 1 = -(∫ w in Set.Ioi u, F w) := by
    intro u
    have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic u)) hF
    rw [Set.compl_Iic, integral_Iic_eq_integral_Iio, hF_mass] at hsplit
    linarith
  have hprod_int : Integrable (fun u : ℝ ↦ M u * ∫ w in Set.Iio u, F w) := by
    refine hM.mono' (aestronglyMeasurable_mul_Iio hM hF) (Filter.Eventually.of_forall fun u ↦ ?_)
    have hIio_nonneg : 0 ≤ ∫ w in Set.Iio u, F w :=
      setIntegral_nonneg measurableSet_Iio fun w _ ↦ hF_nonneg w
    have hIio_le : (∫ w in Set.Iio u, F w) ≤ 1 := by
      rw [← hF_mass]
      exact setIntegral_le_integral hF (Filter.Eventually.of_forall hF_nonneg)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg u), abs_of_nonneg hIio_nonneg]
    exact mul_le_of_le_one_right (hM_nonneg u) hIio_le
  have hsub_op :
      (∫ v : ℝ, monotonicOp M F v) =
        2 * (∫ v : ℝ, ∫ u in Set.Ioi v, M u * F (2 * v - u)) - ∫ u : ℝ, M u := by
    have hfn :
        (fun v : ℝ ↦ monotonicOp M F v) =
          fun v : ℝ ↦ 2 * (∫ u in Set.Ioi v, M u * F (2 * v - u)) - M v := by
      ext v
      rfl
    rw [hfn, integral_sub (hleft_int.const_mul 2) hM, integral_const_mul]
  calc
    (∫ v : ℝ, monotonicOp M F v) =
        2 * (∫ u : ℝ, M u * ∫ v in Set.Iio u, F (2 * v - u)) - ∫ u : ℝ, M u := by
      rw [hsub_op, hswap]
    _ = (∫ u : ℝ, M u * ∫ w in Set.Iio u, F w) - ∫ u : ℝ, M u := by
      rw [← integral_const_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [← mul_assoc, mul_comm 2 (M u), mul_assoc, two_mul_integral_Iio_two_sub]
    _ = ∫ u : ℝ, (M u * (∫ w in Set.Iio u, F w) - M u) :=
      (integral_sub hprod_int hM).symm
    _ = ∫ u : ℝ, M u * (-(∫ w in Set.Ioi u, F w)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      have hfactor : M u * (∫ w in Set.Iio u, F w) - M u = M u * ((∫ w in Set.Iio u, F w) - 1) := by
        ring
      rw [hfactor, htail_compl]
    _ = -∫ u : ℝ, M u * ∫ w in Set.Ioi u, F w := by
      have hneg :
          (fun u : ℝ ↦ M u * (-(∫ w in Set.Ioi u, F w))) =
            fun u : ℝ ↦ -(M u * ∫ w in Set.Ioi u, F w) := by
        ext u
        ring
      rw [hneg, integral_neg]

/-- Density `N(t) = e^{-t}` of agents experiencing zero interactions up to time `t`. -/
@[expose] noncomputable def nonInteractingDensity (t : ℝ) : ℝ :=
  Real.exp (-t)

/-- Evaluation lemma for `nonInteractingDensity`. -/
@[simp]
theorem nonInteractingDensity_apply (t : ℝ) :
    nonInteractingDensity t = Real.exp (-t) :=
  rfl

/-- At `t = 0`, all agents are noninteracting: `N(0) = 1`. -/
theorem nonInteractingDensity_zero : nonInteractingDensity 0 = 1 := by
  simp [nonInteractingDensity_apply]

/-- Since agents interact at unit rate, the noninteracting density satisfies `dN/dt = -N(t)`. -/
theorem nonInteractingDensity_deriv (t : ℝ) :
    HasDerivAt nonInteractingDensity (-nonInteractingDensity t) t := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id t).neg.exp
  have h' : HasDerivAt nonInteractingDensity (Real.exp (-t) * (-1)) t := h
  convert h' using 1
  simp [nonInteractingDensity_apply]

/-- Upper bound `M(t) ≤ 1`: follows from `M(v, t) ≤ F(v, t)` and normalization `∫ F = 1`. -/
theorem monotonicFraction_le_one {M_v F_v : ℝ → ℝ} (hM : Integrable M_v) (hF : Integrable F_v)
    (hle : ∀ v : ℝ, M_v v ≤ F_v v) (hF_mass : (∫ v : ℝ, F_v v) = 1) :
    (∫ v : ℝ, M_v v) ≤ 1 := by
  calc
    (∫ v : ℝ, M_v v) ≤ ∫ v : ℝ, F_v v := integral_mono hM hF hle
    _ = 1 := hF_mass

/-- The monotonic fraction rate satisfies `-∫ M(u) du ≤ -∫ M(u) (∫_u^∞ F(w) dw) du` when
`M ≥ 0`, `F ≥ 0`, and `∫ F = 1`. -/
theorem neg_integral_le_neg_integral_mul_tail {M F : ℝ → ℝ} (hM : Integrable M)
    (hF : Integrable F) (hM_nonneg : ∀ u : ℝ, 0 ≤ M u) (hF_nonneg : ∀ w : ℝ, 0 ≤ F w)
    (hF_mass : (∫ w : ℝ, F w) = 1) :
    -(∫ u : ℝ, M u) ≤ -∫ u : ℝ, M u * ∫ w in Set.Ioi u, F w := by
  have hprod_int : Integrable (fun u : ℝ ↦ M u * ∫ w in Set.Ioi u, F w) := by
    have hasm : AEStronglyMeasurable (fun u : ℝ ↦ M u * ∫ w in Set.Ioi u, F w) volume := by
      have hsub :
          (fun u : ℝ ↦ M u * ∫ w in Set.Ioi u, F w) =
            fun u : ℝ ↦ M u - M u * ∫ w in Set.Iio u, F w := by
        ext u
        have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic u)) hF
        rw [Set.compl_Iic, integral_Iic_eq_integral_Iio, hF_mass] at hsplit
        have htail : (∫ w in Set.Ioi u, F w) = 1 - ∫ w in Set.Iio u, F w := by linarith
        rw [htail]
        ring
      rw [hsub]
      exact hM.aestronglyMeasurable.sub (aestronglyMeasurable_mul_Iio hM hF)
    refine hM.mono' hasm (Filter.Eventually.of_forall fun u ↦ ?_)
    have hIoi_nonneg : 0 ≤ ∫ w in Set.Ioi u, F w :=
      setIntegral_nonneg measurableSet_Ioi fun w _ ↦ hF_nonneg w
    have hIoi_le : (∫ w in Set.Ioi u, F w) ≤ 1 := by
      rw [← hF_mass]
      exact setIntegral_le_integral hF (Filter.Eventually.of_forall hF_nonneg)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg u), abs_of_nonneg hIoi_nonneg]
    exact mul_le_of_le_one_right (hM_nonneg u) hIoi_le
  have hle : (∫ u : ℝ, M u * ∫ w in Set.Ioi u, F w) ≤ ∫ u : ℝ, M u := by
    refine integral_mono hprod_int hM fun u ↦ ?_
    have hIoi_le : (∫ w in Set.Ioi u, F w) ≤ 1 := by
      rw [← hF_mass]
      exact setIntegral_le_integral hF (Filter.Eventually.of_forall hF_nonneg)
    exact mul_le_of_le_one_right (hM_nonneg u) hIoi_le
  linarith

/-- Lower bound `e^{-t} ≤ M(t)` for `0 ≤ t`: follows from `M(0) = 1` and `dM/dt ≥ -M(t)`
(noninteracting agents decay as `N(t) = e^{-t}` and are necessarily monotonic). -/
theorem exp_neg_le_monotonicFraction {M M' : ℝ → ℝ} (h0 : M 0 = 1)
    (hderiv : ∀ s : ℝ, HasDerivAt M (M' s) s)
    (hbound : ∀ s : ℝ, 0 ≤ s → -M s ≤ M' s) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ M t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp s * M s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.exp s * (M s + M' s)) s := by
    intro s
    convert (Real.hasDerivAt_exp s).mul (hderiv s) using 1
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun s _ ↦ (hg_deriv s).differentiableAt.continuousAt.continuousWithinAt
    · exact fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg_deriv s).deriv]
      have hs0 : 0 ≤ s := (interior_subset hs).1
      exact mul_nonneg (Real.exp_nonneg s) (by linarith [hbound s hs0])
  have h0t : g 0 ≤ g t :=
    hg_mono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [g, Real.exp_zero, one_mul, h0] at h0t
  calc
    Real.exp (-t) = Real.exp (-t) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-t) * (Real.exp t * M t) :=
      mul_le_mul_of_nonneg_left h0t (Real.exp_nonneg (-t))
    _ = (Real.exp (-t) * Real.exp t) * M t := (mul_assoc _ _ _).symm
    _ = M t := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### Large-Opinion Multiplicative Cascade Operators -/

/-- Large-`v` multiplicative cascade operator `2 M(2v) - M(v)` (`\eqref{cascade-eq}`). -/
@[expose] noncomputable def cascadeOp (M : ℝ → ℝ) (v : ℝ) : ℝ :=
  2 * M (2 * v) - M v

/-- Evaluation lemma for `cascadeOp`. -/
@[simp]
theorem cascadeOp_apply (M : ℝ → ℝ) (v : ℝ) :
    cascadeOp M v = 2 * M (2 * v) - M v :=
  rfl

/-- Large-`v` multiplicative cascade operator `(1 / p) M(v / p) - M(v)` for partial averaging
with parameter `p` (Appendix A). -/
@[expose] noncomputable def partialCascadeOp (p : ℝ) (M : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / p) * M (v / p) - M v

/-- Evaluation lemma for `partialCascadeOp`. -/
@[simp]
theorem partialCascadeOp_apply (p : ℝ) (M : ℝ → ℝ) (v : ℝ) :
    partialCascadeOp p M v = (1 / p) * M (v / p) - M v :=
  rfl

/-- At `p = 1/2`, the partial cascade operator specializes to `cascadeOp`. -/
theorem partialCascadeOp_half (M : ℝ → ℝ) (v : ℝ) :
    partialCascadeOp (1 / 2) M v = cascadeOp M v := by
  simp only [partialCascadeOp_apply, cascadeOp_apply]
  have h1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have h2 : v / (1 / 2) = 2 * v := by ring
  rw [h1, h2]

/-! ### Self-Similar Scaling Ansatz and Eigenvalue Operators -/

/-- Self-similar scaling ansatz `M(v, t) = e^{-α t} e^{t / 4} ℳ(v e^{t / 4})`
(`\eqref{Mvt-scaling}`). -/
@[expose] noncomputable def selfSimilarMonotonic (α : ℝ) (ℳ : ℝ → ℝ) (v t : ℝ) : ℝ :=
  Real.exp (-α * t) * Real.exp (t / 4) * ℳ (v * Real.exp (t / 4))

/-- Evaluation lemma for `selfSimilarMonotonic`. -/
@[simp]
theorem selfSimilarMonotonic_apply (α : ℝ) (ℳ : ℝ → ℝ) (v t : ℝ) :
    selfSimilarMonotonic α ℳ v t =
      Real.exp (-α * t) * Real.exp (t / 4) * ℳ (v * Real.exp (t / 4)) :=
  rfl

/-- Linear integro-differential scaling operator
`2 ∫_V^∞ dU ℳ(U) ℱ(2V - U) - ((V / 4) ℳ'(V) + (5 / 4 - α) ℳ(V))` (`\eqref{MV-eq}`). -/
@[expose] noncomputable def monotonicScalingOp (α : ℝ) (ℳ ℱ : ℝ → ℝ) (V : ℝ) : ℝ :=
  (2 * ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U)) - ((V / 4) * deriv ℳ V + (5 / 4 - α) * ℳ V)

/-- Evaluation lemma for `monotonicScalingOp`. -/
@[simp]
theorem monotonicScalingOp_apply (α : ℝ) (ℳ ℱ : ℝ → ℝ) (V : ℝ) :
    monotonicScalingOp α ℳ ℱ V =
      (2 * ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U)) - ((V / 4) * deriv ℳ V + (5 / 4 - α) * ℳ V) :=
  rfl

private lemma selfSimilarMonotonic_deriv {α : ℝ} {ℳ : ℝ → ℝ} {v t : ℝ}
    (hℳ : DifferentiableAt ℝ ℳ (v * Real.exp (t / 4))) :
    deriv (fun s ↦ selfSimilarMonotonic α ℳ v s) t =
      Real.exp (-α * t) * Real.exp (t / 4) *
        ((v * Real.exp (t / 4) / 4) * deriv ℳ (v * Real.exp (t / 4)) +
          (1 / 4 - α) * ℳ (v * Real.exp (t / 4))) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s) * Real.exp (s / 4))
      (Real.exp (-α * t) * (-α) * Real.exp (t / 4) +
        Real.exp (-α * t) * (Real.exp (t / 4) * (1 / 4))) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-α)).exp
    have hb : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 4)) (Real.exp (t / 4) * (1 / 4)) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) t := by
        simpa using (hasDerivAt_id t).div_const (4 : ℝ)
      simpa using hdiv.exp
    exact ha.mul hb
  have h2 : HasDerivAt (fun s : ℝ ↦ ℳ (v * Real.exp (s / 4)))
      (deriv ℳ (v * Real.exp (t / 4)) * (v * (Real.exp (t / 4) * (1 / 4)))) t := by
    have harg : HasDerivAt (fun s : ℝ ↦ v * Real.exp (s / 4))
        (v * (Real.exp (t / 4) * (1 / 4))) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) t := by
        simpa using (hasDerivAt_id t).div_const (4 : ℝ)
      exact (hdiv.exp).const_mul v
    exact hℳ.hasDerivAt.comp t harg
  have hprod :
      HasDerivAt (fun s : ℝ ↦ selfSimilarMonotonic α ℳ v s)
        ((Real.exp (-α * t) * (-α) * Real.exp (t / 4) +
            Real.exp (-α * t) * (Real.exp (t / 4) * (1 / 4))) * ℳ (v * Real.exp (t / 4)) +
          (Real.exp (-α * t) * Real.exp (t / 4)) *
            (deriv ℳ (v * Real.exp (t / 4)) * (v * (Real.exp (t / 4) * (1 / 4))))) t :=
    h1.mul h2
  rw [hprod.deriv]
  ring

/-- The self-similar ansatz `M(v, t) = e^{-α t} e^{t / 4} ℳ(v e^{t / 4})` solves the linear
rate equation `\eqref{Mvt-eq}` with `F(w, t) = e^{t / 4} ℱ(w e^{t / 4})` if and only if
`ℳ` satisfies the scaling eigenvalue equation `monotonicScalingOp α ℳ ℱ V = 0` (`\eqref{MV-eq}`)
at `V = v e^{t / 4}`. -/
theorem selfSimilarMonotonic_solves_iff {α : ℝ} {ℳ : ℝ → ℝ} (ℱ : ℝ → ℝ) {v t : ℝ}
    (hℳ : DifferentiableAt ℝ ℳ (v * Real.exp (t / 4))) :
    deriv (fun s ↦ selfSimilarMonotonic α ℳ v s) t =
      monotonicOp (fun u ↦ selfSimilarMonotonic α ℳ u t)
        (fun w ↦ Real.exp (t / 4) * ℱ (w * Real.exp (t / 4))) v ↔
        monotonicScalingOp α ℳ ℱ (v * Real.exp (t / 4)) = 0 := by
  set s : ℝ := Real.exp (t / 4)
  set V : ℝ := v * s
  have hs_pos : 0 < s := Real.exp_pos (t / 4)
  have hfactor_pos : 0 < Real.exp (-α * t) * s := mul_pos (Real.exp_pos (-α * t)) hs_pos
  have hint_scale :
      s * (∫ u in Set.Ioi v, ℳ (u * s) * ℱ ((2 * v - u) * s)) =
        ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left
      ((Set.Ioi V).indicator fun U : ℝ ↦ ℳ U * ℱ (2 * V - U)) s
    have hnorm : |s⁻¹| = s⁻¹ := by rw [abs_inv, abs_of_pos hs_pos]
    rw [hnorm, smul_eq_mul] at hcomp
    have hrewr :
        (∫ u : ℝ, (Set.Ioi V).indicator (fun U : ℝ ↦ ℳ U * ℱ (2 * V - U)) (s * u)) =
          ∫ u : ℝ, (Set.Ioi v).indicator (fun u : ℝ ↦ ℳ (u * s) * ℱ ((2 * v - u) * s)) u := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      have hmem : s * u ∈ Set.Ioi V ↔ u ∈ Set.Ioi v := by
        simp only [Set.mem_Ioi, V]
        constructor
        · intro h
          have h' : s * v < s * u := by linarith
          exact lt_of_mul_lt_mul_left h' hs_pos.le
        · intro h
          have h' : s * v < s * u := mul_lt_mul_of_pos_left h hs_pos
          linarith
      by_cases hu : u ∈ Set.Ioi v
      · have hu' : s * u ∈ Set.Ioi V := hmem.mpr hu
        simp only [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
        have h1 : s * u = u * s := mul_comm s u
        have h2 : 2 * V - s * u = (2 * v - u) * s := by dsimp only [V]; ring
        rw [h2, h1]
      · have hu' : s * u ∉ Set.Ioi V := fun h ↦ hu (hmem.mp h)
        simp only [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
    rw [hrewr] at hcomp
    calc
      s * (∫ u : ℝ, (Set.Ioi v).indicator (fun u : ℝ ↦ ℳ (u * s) * ℱ ((2 * v - u) * s)) u) =
          s * (s⁻¹ * ∫ U : ℝ, (Set.Ioi V).indicator (fun U : ℝ ↦ ℳ U * ℱ (2 * V - U)) U) := by
        rw [← hcomp]
      _ = ∫ U : ℝ, (Set.Ioi V).indicator (fun U : ℝ ↦ ℳ U * ℱ (2 * V - U)) U := by
        rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  have hrhs :
      monotonicOp (fun u ↦ selfSimilarMonotonic α ℳ u t)
          (fun w ↦ s * ℱ (w * s)) v =
        Real.exp (-α * t) * s *
          ((2 * ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U)) - ℳ V) := by
    simp only [monotonicOp_apply, selfSimilarMonotonic_apply]
    have hpull :
        (∫ u in Set.Ioi v,
          Real.exp (-α * t) * s * ℳ (u * s) * (s * ℱ ((2 * v - u) * s))) =
          (Real.exp (-α * t) * s) *
            (s * ∫ u in Set.Ioi v, ℳ (u * s) * ℱ ((2 * v - u) * s)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Set.Ioi v)) fun u _ ↦ ?_
      ring
    change (2 * ∫ u in Set.Ioi v,
        Real.exp (-α * t) * s * ℳ (u * s) * (s * ℱ ((2 * v - u) * s))) -
      Real.exp (-α * t) * s * ℳ V = _
    rw [hpull, hint_scale]
    ring
  rw [selfSimilarMonotonic_deriv hℳ, hrhs]
  change Real.exp (-α * t) * s * ((V / 4) * deriv ℳ V + (1 / 4 - α) * ℳ V) =
    Real.exp (-α * t) * s * ((2 * ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U)) - ℳ V) ↔
      monotonicScalingOp α ℳ ℱ V = 0
  constructor
  · intro heq
    have hcancel :
        (V / 4) * deriv ℳ V + (1 / 4 - α) * ℳ V =
          (2 * ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U)) - ℳ V :=
      mul_left_cancel₀ hfactor_pos.ne' heq
    simp only [monotonicScalingOp_apply]
    linarith
  · intro hzero
    simp only [monotonicScalingOp_apply] at hzero
    congr 1
    linarith

/-- Difference-differential scaling tail operator
`2 ℳ(2V) - ((V / 4) ℳ'(V) + (5 / 4 - α) ℳ(V))` (`\eqref{MV-tail-eq}`). -/
@[expose] noncomputable def monotonicTailScalingOp (α : ℝ) (ℳ : ℝ → ℝ) (V : ℝ) : ℝ :=
  2 * ℳ (2 * V) - ((V / 4) * deriv ℳ V + (5 / 4 - α) * ℳ V)

/-- Evaluation lemma for `monotonicTailScalingOp`. -/
@[simp]
theorem monotonicTailScalingOp_apply (α : ℝ) (ℳ : ℝ → ℝ) (V : ℝ) :
    monotonicTailScalingOp α ℳ V =
      2 * ℳ (2 * V) - ((V / 4) * deriv ℳ V + (5 / 4 - α) * ℳ V) :=
  rfl

/-- The self-similar ansatz `M(v, t) = e^{-α t} e^{t / 4} ℳ(v e^{t / 4})` solves the cascade
equation `\eqref{cascade-eq}` if and only if `ℳ` solves `monotonicTailScalingOp α ℳ V = 0`
(`\eqref{MV-tail-eq}`) at `V = v e^{t / 4}`. -/
theorem selfSimilarMonotonic_solves_cascade_iff {α : ℝ} {ℳ : ℝ → ℝ} {v t : ℝ}
    (hℳ : DifferentiableAt ℝ ℳ (v * Real.exp (t / 4))) :
    deriv (fun s ↦ selfSimilarMonotonic α ℳ v s) t =
      cascadeOp (fun u ↦ selfSimilarMonotonic α ℳ u t) v ↔
        monotonicTailScalingOp α ℳ (v * Real.exp (t / 4)) = 0 := by
  set s : ℝ := Real.exp (t / 4)
  set V : ℝ := v * s
  have hfactor_pos : 0 < Real.exp (-α * t) * s :=
    mul_pos (Real.exp_pos (-α * t)) (Real.exp_pos (t / 4))
  have hrhs :
      cascadeOp (fun u ↦ selfSimilarMonotonic α ℳ u t) v =
        Real.exp (-α * t) * s * (2 * ℳ (2 * V) - ℳ V) := by
    simp only [cascadeOp_apply, selfSimilarMonotonic_apply, s, V]
    have h2v : 2 * v * Real.exp (t / 4) = 2 * (v * Real.exp (t / 4)) := by ring
    rw [h2v]
    ring
  rw [selfSimilarMonotonic_deriv hℳ, hrhs]
  change Real.exp (-α * t) * s * ((V / 4) * deriv ℳ V + (1 / 4 - α) * ℳ V) =
    Real.exp (-α * t) * s * (2 * ℳ (2 * V) - ℳ V) ↔
      monotonicTailScalingOp α ℳ V = 0
  constructor
  · intro heq
    have hcancel :
        (V / 4) * deriv ℳ V + (1 / 4 - α) * ℳ V = 2 * ℳ (2 * V) - ℳ V :=
      mul_left_cancel₀ hfactor_pos.ne' heq
    simp only [monotonicTailScalingOp_apply]
    linarith
  · intro hzero
    simp only [monotonicTailScalingOp_apply] at hzero
    congr 1
    linarith

/-- Integrating the self-similar monotonic density `M(v, t) = e^{-α t} e^{t / 4} ℳ(v e^{t / 4})`
over all opinions yields `∫ dv M(v, t) = (∫ dV ℳ(V)) e^{-α t}`
(`\eqref{Mt}`, `\eqref{Mvt-scaling}`). -/
theorem integral_selfSimilarMonotonic_eq (α : ℝ) (ℳ : ℝ → ℝ) (t : ℝ) :
    (∫ v : ℝ, selfSimilarMonotonic α ℳ v t) = (∫ V : ℝ, ℳ V) * Real.exp (-α * t) := by
  set s : ℝ := Real.exp (t / 4)
  have hs : 0 < s := Real.exp_pos (t / 4)
  have hcomp := Measure.integral_comp_mul_left ℳ s
  have hnorm : |s⁻¹| = s⁻¹ := by rw [abs_inv, abs_of_pos hs]
  rw [hnorm, smul_eq_mul] at hcomp
  have hrew :
      (∫ v : ℝ, selfSimilarMonotonic α ℳ v t) =
        (Real.exp (-α * t) * s) * ∫ v : ℝ, ℳ (s * v) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [selfSimilarMonotonic_apply, s]
    have hv : v * Real.exp (t / 4) = Real.exp (t / 4) * v := mul_comm v _
    rw [hv]
  rw [hrew, hcomp]
  calc
    (Real.exp (-α * t) * s) * (s⁻¹ * ∫ V : ℝ, ℳ V) =
        (s * s⁻¹) * ((∫ V : ℝ, ℳ V) * Real.exp (-α * t)) := by
      ring
    _ = (∫ V : ℝ, ℳ V) * Real.exp (-α * t) := by
      rw [mul_inv_cancel₀ hs.ne', one_mul]

/-- Self-similar monotonic scaling ansatz
`M(v, t) = e^{-α t} e^{p(1-p)t} ℳ(v e^{p(1-p)t})` for partial averaging
(`monotonicity.tex:639-641`). -/
@[expose] noncomputable def selfSimilarMonotonicPartial (p α : ℝ) (ℳ : ℝ → ℝ) (v t : ℝ) : ℝ :=
  Real.exp (-α * t) * Real.exp (p * (1 - p) * t) * ℳ (v * Real.exp (p * (1 - p) * t))

/-- Evaluation lemma for `selfSimilarMonotonicPartial`. -/
@[simp]
theorem selfSimilarMonotonicPartial_apply (p α : ℝ) (ℳ : ℝ → ℝ) (v t : ℝ) :
    selfSimilarMonotonicPartial p α ℳ v t =
      Real.exp (-α * t) * Real.exp (p * (1 - p) * t) * ℳ (v * Real.exp (p * (1 - p) * t)) :=
  rfl

/-- Difference-differential scaling tail operator
`(1 / p) ℳ(V / p) - (p (1 - p) V ℳ'(V) + (1 + p (1 - p) - α) ℳ(V))` for partial averaging
(`monotonicity.tex:639-646`). -/
@[expose] noncomputable def partialMonotonicTailScalingOp (p α : ℝ) (ℳ : ℝ → ℝ) (V : ℝ) : ℝ :=
  (1 / p) * ℳ (V / p) - (p * (1 - p) * V * deriv ℳ V + (1 + p * (1 - p) - α) * ℳ V)

/-- Evaluation lemma for `partialMonotonicTailScalingOp`. -/
@[simp]
theorem partialMonotonicTailScalingOp_apply (p α : ℝ) (ℳ : ℝ → ℝ) (V : ℝ) :
    partialMonotonicTailScalingOp p α ℳ V =
      (1 / p) * ℳ (V / p) - (p * (1 - p) * V * deriv ℳ V + (1 + p * (1 - p) - α) * ℳ V) :=
  rfl

/-- Under partial averaging, `selfSimilarMonotonicPartial p α ℳ` solves the large-`v` cascade
equation `∂_t M = partialCascadeOp p M` if and only if `ℳ` solves
`partialMonotonicTailScalingOp p α ℳ V = 0` at `V = v e^{p(1-p)t}` (Appendix A). -/
theorem selfSimilarMonotonicPartial_solves_cascade_iff {p α : ℝ} {ℳ : ℝ → ℝ} {v t : ℝ}
    (hℳ : DifferentiableAt ℝ ℳ (v * Real.exp (p * (1 - p) * t))) :
    deriv (fun s ↦ selfSimilarMonotonicPartial p α ℳ v s) t =
      partialCascadeOp p (fun u ↦ selfSimilarMonotonicPartial p α ℳ u t) v ↔
        partialMonotonicTailScalingOp p α ℳ (v * Real.exp (p * (1 - p) * t)) = 0 := by
  set c : ℝ := p * (1 - p)
  set s : ℝ := Real.exp (c * t)
  set V : ℝ := v * s
  have hfactor_pos : 0 < Real.exp (-α * t) * s :=
    mul_pos (Real.exp_pos (-α * t)) (Real.exp_pos (c * t))
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-α * r) * Real.exp (c * r))
      (Real.exp (-α * t) * (-α) * Real.exp (c * t) +
        Real.exp (-α * t) * (Real.exp (c * t) * c)) t := by
    have ha : HasDerivAt (fun r : ℝ ↦ Real.exp (-α * r)) (Real.exp (-α * t) * (-α)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-α)).exp
    have hb : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    exact ha.mul hb
  have h2 : HasDerivAt (fun r : ℝ ↦ ℳ (v * Real.exp (c * r)))
      (deriv ℳ V * (v * (Real.exp (c * t) * c))) t := by
    have harg : HasDerivAt (fun r : ℝ ↦ v * Real.exp (c * r)) (v * (Real.exp (c * t) * c)) t := by
      have hb : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * t) * c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).exp
      exact hb.const_mul v
    exact hℳ.hasDerivAt.comp t harg
  have hderiv :
      deriv (fun r ↦ selfSimilarMonotonicPartial p α ℳ v r) t =
        Real.exp (-α * t) * s * (c * V * deriv ℳ V + (c - α) * ℳ V) := by
    have hprod :
        HasDerivAt (fun r ↦ selfSimilarMonotonicPartial p α ℳ v r)
          ((Real.exp (-α * t) * (-α) * Real.exp (c * t) +
              Real.exp (-α * t) * (Real.exp (c * t) * c)) * ℳ V +
            (Real.exp (-α * t) * Real.exp (c * t)) *
              (deriv ℳ V * (v * (Real.exp (c * t) * c)))) t :=
      h1.mul h2
    rw [hprod.deriv]
    dsimp only [s, V]
    ring
  have hrhs :
      partialCascadeOp p (fun u ↦ selfSimilarMonotonicPartial p α ℳ u t) v =
        Real.exp (-α * t) * s * ((1 / p) * ℳ (V / p) - ℳ V) := by
    simp only [partialCascadeOp_apply, selfSimilarMonotonicPartial_apply, c, s, V]
    have hvp : v / p * Real.exp (p * (1 - p) * t) = v * Real.exp (p * (1 - p) * t) / p :=
      div_mul_eq_mul_div v p _
    rw [hvp]
    ring
  rw [hderiv, hrhs]
  change Real.exp (-α * t) * s * (c * V * deriv ℳ V + (c - α) * ℳ V) =
    Real.exp (-α * t) * s * ((1 / p) * ℳ (V / p) - ℳ V) ↔
      partialMonotonicTailScalingOp p α ℳ V = 0
  constructor
  · intro heq
    have hcancel := mul_left_cancel₀ hfactor_pos.ne' heq
    simp only [partialMonotonicTailScalingOp_apply, c] at hcancel ⊢
    linarith
  · intro hzero
    simp only [partialMonotonicTailScalingOp_apply, c] at hzero ⊢
    congr 1
    linarith

/-! ### Negative-`V` Tail Change of Variables, Power Law, and Opinion Split -/

/-- Change of variables `U = 2V - W` in the scaling gain integral (`\eqref{MV-tails}`):
`2 ∫_V^∞ dU ℳ(U) ℱ(2V - U) = 2 ∫_{-∞}^V dW ℳ(2V - W) ℱ(W)`. -/
theorem integral_Ioi_scaling_eq_Iic (ℳ ℱ : ℝ → ℝ) (V : ℝ) :
    2 * ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U) =
      2 * ∫ W in Set.Iic V, ℳ (2 * V - W) * ℱ W := by
  congr 1
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Iio]
  have hrefl := Measure.integral_comp_mul_left
    ((Set.Ioi V).indicator fun U : ℝ ↦ ℳ U * ℱ (2 * V - U)) (-1 : ℝ)
  have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [hnorm, one_smul] at hrefl
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun W : ℝ ↦ (Set.Ioi V).indicator (fun U : ℝ ↦ ℳ U * ℱ (2 * V - U)) (-1 * W)) (-(2 * V))
  rw [← hrefl, ← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  have hmem : (-1 : ℝ) * (W + -(2 * V)) ∈ Set.Ioi V ↔ W ∈ Set.Iio V := by
    simp only [Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  by_cases hW : W ∈ Set.Iio V
  · have hW' : (-1 : ℝ) * (W + -(2 * V)) ∈ Set.Ioi V := hmem.mpr hW
    simp only [Set.indicator_of_mem hW', Set.indicator_of_mem hW]
    have harg1 : (-1 : ℝ) * (W + -(2 * V)) = 2 * V - W := by ring
    have harg2 : 2 * V - (2 * V - W) = W := by ring
    rw [harg1, harg2]
  · have hW' : (-1 : ℝ) * (W + -(2 * V)) ∉ Set.Ioi V := fun h ↦ hW (hmem.mp h)
    simp only [Set.indicator_of_notMem hW', Set.indicator_of_notMem hW]

/-- Derivative of the left-tail algebraic profile `V ↦ C (-V)^{-(5 - 4α)}` for `V < 0`. -/
theorem leftTailPowerLaw_hasDerivAt (C α : ℝ) {V : ℝ} (hV : V < 0) :
    HasDerivAt (fun x : ℝ ↦ C * (-x) ^ (-(5 - 4 * α)))
      (C * ((5 - 4 * α) * (-V) ^ (-(5 - 4 * α) - 1))) V := by
  have hneg : 0 < -V := neg_pos.mpr hV
  have hrpow :
      HasDerivAt (fun y : ℝ ↦ y ^ (-(5 - 4 * α)))
        (-(5 - 4 * α) * (-V) ^ (-(5 - 4 * α) - 1)) (-V) :=
    Real.hasDerivAt_rpow_const (Or.inl hneg.ne')
  have hcomp :
      HasDerivAt (fun x : ℝ ↦ (-x) ^ (-(5 - 4 * α)))
        ((-(5 - 4 * α) * (-V) ^ (-(5 - 4 * α) - 1)) * (-1)) V :=
    hrpow.comp V (hasDerivAt_id V).neg
  convert hcomp.const_mul C using 1
  ring

/-- Exact negative-`V` power-law asymptotic solution `ℳ(V) = C (-V)^{-(5 - 4α)}` satisfies
the asymptotic ODE `V ℳ'(V) + (5 - 4α) ℳ(V) = 0` for all `V < 0` (`\eqref{MV-tails}`). -/
theorem leftTailPowerLaw_ode (C α : ℝ) {V : ℝ} (hV : V < 0) :
    V * deriv (fun x : ℝ ↦ C * (-x) ^ (-(5 - 4 * α))) V +
      (5 - 4 * α) * (C * (-V) ^ (-(5 - 4 * α))) = 0 := by
  have hneg : 0 < -V := neg_pos.mpr hV
  rw [(leftTailPowerLaw_hasDerivAt C α hV).deriv]
  have h1 : (-V) ^ (1 : ℝ) = -V := Real.rpow_one (-V)
  have hpow : (-V) * (-V) ^ (-(5 - 4 * α) - 1) = (-V) ^ (-(5 - 4 * α)) := by
    calc
      (-V) * (-V) ^ (-(5 - 4 * α) - 1) =
          (-V) ^ (1 : ℝ) * (-V) ^ (-(5 - 4 * α) - 1) := by rw [h1]
      _ = (-V) ^ (1 + (-(5 - 4 * α) - 1)) := (Real.rpow_add hneg _ _).symm
      _ = (-V) ^ (-(5 - 4 * α)) := by congr 1; ring
  calc
    V * (C * ((5 - 4 * α) * (-V) ^ (-(5 - 4 * α) - 1))) +
        (5 - 4 * α) * (C * (-V) ^ (-(5 - 4 * α))) =
        -C * (5 - 4 * α) * ((-V) * (-V) ^ (-(5 - 4 * α) - 1)) +
          (5 - 4 * α) * (C * (-V) ^ (-(5 - 4 * α))) := by ring
    _ = 0 := by rw [hpow]; ring

private lemma integrableOn_neg_rpow_four_Iic {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun W : ℝ ↦ (-W) ^ (-4 : ℝ)) (Set.Iic (-R)) := by
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have hint_pos : IntegrableOn (fun x : ℝ ↦ x ^ (-4 : ℝ)) (Set.Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  rw [← integrable_indicator_iff measurableSet_Iio]
  have hcomp :
      Integrable (fun W : ℝ ↦ (Set.Ioi R).indicator (fun x : ℝ ↦ x ^ (-4 : ℝ)) (-W)) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hint_pos).comp_neg
  refine hcomp.congr (Filter.Eventually.of_forall fun W ↦ ?_)
  by_cases hW : W < -R
  · have hW' : R < -W := by linarith
    simp [Set.mem_Iio.mpr hW, Set.mem_Ioi.mpr hW']
  · have hW' : ¬ R < -W := by linarith
    simp [hW, hW']

/-- Large-`V` multiplicative cascade asymptotic (`\eqref{cascade-eq}`, `\eqref{MV-tail-eq}`,
`\eqref{MV-tails}`): if `X^ν ℳ(X) → C` as `X → +∞` (`ν ≥ 0`) and `ℱ` is normalized
(`∫ ℱ = 1`), then `(2 V)^ν ∫_V^∞ dU ℳ(U) ℱ(2 V - U) → C` as `V → +∞`, i.e.,
`2 ∫_V^∞ dU ℳ(U) ℱ(2 V - U) ~ 2 ℳ(2 V)`. -/
theorem tendsto_rpow_mul_integral_Ioi_right {ν C : ℝ} (hν : 0 ≤ ν) {ℳ ℱ : ℝ → ℝ}
    (hℳ_meas : AEStronglyMeasurable ℳ volume)
    (hℳ_tail : Filter.Tendsto (fun X : ℝ ↦ X ^ ν * ℳ X) Filter.atTop (𝓝 C))
    (hℱ : Integrable ℱ) (hmass : (∫ W : ℝ, ℱ W) = 1) :
    Filter.Tendsto (fun V : ℝ ↦ (2 * V) ^ ν * ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U))
      Filter.atTop (𝓝 C) := by
  have hev_tail : ∀ᶠ X : ℝ in Filter.atTop, ‖X ^ ν * ℳ X‖ ≤ |C| + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hℳ_tail 1 zero_lt_one] with X hX
    have htri := norm_sub_norm_le (X ^ ν * ℳ X) C
    rw [Real.dist_eq] at hX
    simp only [Real.norm_eq_abs] at htri ⊢
    linarith
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hev_tail
  let R₀ : ℝ := max R₁ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let BM : ℝ := |C| + 1
  have hBM_nonneg : 0 ≤ BM := by positivity
  let g : ℝ → ℝ → ℝ := fun V W ↦
    (Set.Iic V).indicator (fun W ↦ (2 * V) ^ ν * (ℳ (2 * V - W) * ℱ W)) W
  have hrew :
      (fun V : ℝ ↦ (2 * V) ^ ν * ∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U)) =
        fun V : ℝ ↦ ∫ W : ℝ, g V W := by
    ext V
    have hswap :
        (∫ U in Set.Ioi V, ℳ U * ℱ (2 * V - U)) =
          ∫ W in Set.Iic V, ℳ (2 * V - W) * ℱ W := by
      have h2 := integral_Ioi_scaling_eq_Iic ℳ ℱ V
      linarith
    rw [hswap, ← integral_indicator measurableSet_Iic, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only [g]
    by_cases hW : W ∈ Set.Iic V <;> simp [hW]
  rw [hrew]
  have hmeas : ∀ V : ℝ, AEStronglyMeasurable (g V) volume := by
    intro V
    have hqmp : QuasiMeasurePreserving (fun W : ℝ ↦ 2 * V - W) volume volume :=
      (Measure.measurePreserving_sub_left volume (2 * V)).quasiMeasurePreserving
    exact ((hℳ_meas.comp_quasiMeasurePreserving hqmp).mul
      hℱ.aestronglyMeasurable).const_mul ((2 * V) ^ ν) |>.indicator measurableSet_Iic
  have hbound :
      ∀ᶠ V : ℝ in Filter.atTop, ∀ᵐ W : ℝ, ‖g V W‖ ≤ (2 ^ ν * BM) * ‖ℱ W‖ := by
    filter_upwards [Filter.eventually_ge_atTop R₀] with V hV
    refine Filter.Eventually.of_forall fun W ↦ ?_
    dsimp only [g]
    by_cases hW : W ∈ Set.Iic V
    · rw [Set.indicator_of_mem hW]
      have hWV : W ≤ V := Set.mem_Iic.mp hW
      have hV_pos : 0 < V := lt_of_lt_of_le hR₀_pos hV
      have h2V_pos : 0 < 2 * V := by linarith
      have hX_ge : R₀ ≤ 2 * V - W := by linarith
      have hX_pos : 0 < 2 * V - W := lt_of_lt_of_le hR₀_pos hX_ge
      have hX_ge_R₁ : R₁ ≤ 2 * V - W := le_trans (le_max_left _ _) hX_ge
      have htail_X : ‖(2 * V - W) ^ ν * ℳ (2 * V - W)‖ ≤ BM := hR₁ (2 * V - W) hX_ge_R₁
      have hratio_le : (2 * V) / (2 * V - W) ≤ 2 := by
        rw [div_le_iff₀ hX_pos]
        linarith
      have hrpow_ratio : ((2 * V) / (2 * V - W)) ^ ν ≤ 2 ^ ν :=
        Real.rpow_le_rpow (by positivity) hratio_le hν
      have hdecomp :
          (2 * V) ^ ν * (ℳ (2 * V - W) * ℱ W) =
            ((2 * V) / (2 * V - W)) ^ ν * (((2 * V - W) ^ ν * ℳ (2 * V - W)) * ℱ W) := by
        have hcancel : (2 * V - W) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hX_pos ν).ne'
        rw [Real.div_rpow h2V_pos.le hX_pos.le]
        field_simp [hcancel]
      rw [hdecomp, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) ν)]
      calc
        ((2 * V) / (2 * V - W)) ^ ν * (‖(2 * V - W) ^ ν * ℳ (2 * V - W)‖ * ‖ℱ W‖) ≤
            2 ^ ν * (BM * ‖ℱ W‖) :=
          mul_le_mul hrpow_ratio
            (mul_le_mul_of_nonneg_right htail_X (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Real.rpow_nonneg zero_le_two ν)
        _ = (2 ^ ν * BM) * ‖ℱ W‖ := by ring
    · rw [Set.indicator_of_notMem hW, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two ν) hBM_nonneg) (norm_nonneg _)
  have hlim : ∀ᵐ W : ℝ, Filter.Tendsto (fun V : ℝ ↦ g V W) Filter.atTop (𝓝 (C * ℱ W)) := by
    refine Filter.Eventually.of_forall fun W ↦ ?_
    have hev_V : ∀ᶠ V : ℝ in Filter.atTop, g V W =
        ((2 * V) / (2 * V - W)) ^ ν * ((2 * V - W) ^ ν * ℳ (2 * V - W)) * ℱ W := by
      filter_upwards [Filter.eventually_gt_atTop (max W 1)] with V hV
      have hWV : W < V := lt_of_le_of_lt (le_max_left _ _) hV
      have hV1 : 1 < V := lt_of_le_of_lt (le_max_right _ _) hV
      have h2V_pos : 0 < 2 * V := by linarith
      have hX_pos : 0 < 2 * V - W := by linarith
      have hcancel : (2 * V - W) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hX_pos ν).ne'
      dsimp only [g]
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hWV.le), Real.div_rpow h2V_pos.le hX_pos.le]
      field_simp [hcancel]
    rw [Filter.tendsto_congr' hev_V]
    have h2V_top : Filter.Tendsto (fun V : ℝ ↦ 2 * V) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two Filter.tendsto_id
    have hX_top : Filter.Tendsto (fun V : ℝ ↦ 2 * V - W) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add h2V_top tendsto_const_nhds
    have hdiv_zero : Filter.Tendsto (fun V : ℝ ↦ W / (2 * V - W)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hX_top
    have hratio_one : Filter.Tendsto (fun V : ℝ ↦ (2 * V) / (2 * V - W)) Filter.atTop (𝓝 1) := by
      have hev_r : ∀ᶠ V : ℝ in Filter.atTop, (2 * V) / (2 * V - W) = 1 + W / (2 * V - W) := by
        filter_upwards [Filter.eventually_gt_atTop (max W 1)] with V hV
        have hWV : W < V := lt_of_le_of_lt (le_max_left _ _) hV
        have hV1 : 1 < V := lt_of_le_of_lt (le_max_right _ _) hV
        have hX_ne : 2 * V - W ≠ 0 := by linarith
        field_simp [hX_ne]
        ring
      rw [Filter.tendsto_congr' hev_r]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv_zero
    have hrpow_one :
        Filter.Tendsto (fun V : ℝ ↦ ((2 * V) / (2 * V - W)) ^ ν) Filter.atTop (𝓝 1) := by
      have hcont := (Real.continuousAt_rpow_const 1 ν (Or.inl one_ne_zero)).tendsto.comp hratio_one
      simpa only [Function.comp_def, Real.one_rpow] using hcont
    have hM_lim :
        Filter.Tendsto (fun V : ℝ ↦ (2 * V - W) ^ ν * ℳ (2 * V - W)) Filter.atTop (𝓝 C) :=
      hℳ_tail.comp hX_top
    have hprod := (hrpow_one.mul hM_lim).mul (tendsto_const_nhds (x := ℱ W))
    simpa using hprod
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun W : ℝ ↦ (2 ^ ν * BM) * ‖ℱ W‖)
    (Filter.Eventually.of_forall hmeas) hbound (hℱ.norm.const_mul _) hlim
  rw [integral_const_mul, hmass, mul_one] at hdct
  exact hdct

/-- Pure power-law specialization of the large-`V` multiplicative cascade (`\eqref{cascade-eq}`,
`\eqref{MV-tail-eq}`): for `ℳ(U) = C U^{-ν}` (`ν ≥ 0`) and normalized `ℱ` (`∫ ℱ = 1`),
`(2 V)^ν (2 ∫_V^∞ dU (C U^{-ν}) ℱ(2 V - U)) → 2 C` as `V → +∞`, matching `(2 V)^ν (2 ℳ(2 V))`. -/
theorem tendsto_rpow_mul_integral_Ioi_rpow_right {ν C : ℝ} (hν : 0 ≤ ν) {ℱ : ℝ → ℝ}
    (hℱ : Integrable ℱ) (hmass : (∫ W : ℝ, ℱ W) = 1) :
    Filter.Tendsto
      (fun V : ℝ ↦ (2 * V) ^ ν * (2 * ∫ U in Set.Ioi V, (C * U ^ (-ν)) * ℱ (2 * V - U)))
      Filter.atTop (𝓝 (2 * C)) := by
  have hmeas : AEStronglyMeasurable (fun X : ℝ ↦ C * X ^ (-ν)) volume :=
    (measurable_id.pow_const (-ν)).aestronglyMeasurable.const_mul C
  have htail : Filter.Tendsto (fun X : ℝ ↦ X ^ ν * (C * X ^ (-ν))) Filter.atTop (𝓝 C) := by
    have hev : ∀ᶠ X : ℝ in Filter.atTop, X ^ ν * (C * X ^ (-ν)) = C := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
      rw [mul_left_comm, ← Real.rpow_add hX, add_neg_cancel, Real.rpow_zero, mul_one]
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev)
  have h1 := tendsto_rpow_mul_integral_Ioi_right hν hmeas htail hℱ hmass
  have hrew :
      (fun V : ℝ ↦ (2 * V) ^ ν * (2 * ∫ U in Set.Ioi V, (C * U ^ (-ν)) * ℱ (2 * V - U))) =
        fun V : ℝ ↦ 2 * ((2 * V) ^ ν * ∫ U in Set.Ioi V, (C * U ^ (-ν)) * ℱ (2 * V - U)) := by
    ext V; ring
  rw [hrew]
  exact h1.const_mul 2

private lemma integrable_comp_two_sub_left {ℳ : ℝ → ℝ} (hℳ : Integrable ℳ) (V : ℝ) :
    Integrable (fun W : ℝ ↦ ℳ (2 * V - W)) := by
  have h1 : Integrable (fun x : ℝ ↦ ℳ (-x)) := hℳ.comp_neg
  have h2 : Integrable (fun W : ℝ ↦ ℳ (-(W - 2 * V))) := h1.comp_sub_right (2 * V)
  refine h2.congr (Filter.Eventually.of_forall fun W ↦ ?_)
  dsimp only
  congr 1
  ring

private lemma integral_norm_comp_two_sub_left {ℳ : ℝ → ℝ} (V : ℝ) :
    (∫ W : ℝ, ‖ℳ (2 * V - W)‖) = ∫ U : ℝ, ‖ℳ U‖ := by
  have h1 : (∫ W : ℝ, ‖ℳ (2 * V - W)‖) = ∫ W : ℝ, ‖ℳ (-(W - 2 * V))‖ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    congr 2
    ring
  rw [h1, integral_sub_right_eq_self (μ := volume) (fun x : ℝ ↦ ‖ℳ (-x)‖) (2 * V)]
  have hrefl := Measure.integral_comp_mul_left (fun x : ℝ ↦ ‖ℳ x‖) (-1 : ℝ)
  have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [hnorm, one_smul] at hrefl
  refine Eq.trans ?_ hrefl
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  ring

/-- Left-tail integral negligibility (`\eqref{MV-tails}`, `monotonicity.tex:342-349`): on the
reflected domain `W ∈ (-∞, V]` with `V < 0` (`U = 2V - W`), if `ℳ` and `ℱ` are integrable with
`‖ℳ(X)‖ ≤ C_M (-X)^{-γ}` for `X ≤ -R_M` (`0 ≤ γ < 4`) and `‖ℱ(W)‖ ≤ C_F (-W)^{-4}` for
`W ≤ -R_F`, then `(-V)^γ ∫_{-∞}^V dW ℳ(2 V - W) ℱ(W) → 0` as `V → -∞`. -/
theorem tendsto_rpow_mul_integral_Iic_left {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ4 : γ < 4) {ℳ ℱ : ℝ → ℝ}
    (hℳ : Integrable ℳ)
    (hℳ_bound : ∃ R_M > 0, ∃ C_M ≥ 0, ∀ X ≤ -R_M, ‖ℳ X‖ ≤ C_M * (-X) ^ (-γ))
    (hℱ : Integrable ℱ)
    (hℱ_bound : ∃ R_F > 0, ∃ C_F ≥ 0, ∀ W ≤ -R_F, ‖ℱ W‖ ≤ C_F * (-W) ^ (-4 : ℝ)) :
    Filter.Tendsto (fun V : ℝ ↦ (-V) ^ γ * ∫ W in Set.Iic V, ℳ (2 * V - W) * ℱ W)
      Filter.atBot (𝓝 0) := by
  obtain ⟨R_M, hRM_pos, C_M, hCM_nonneg, hM_le⟩ := hℳ_bound
  obtain ⟨R_F, hRF_pos, C_F, hCF_nonneg, hF_le⟩ := hℱ_bound
  let R₀ : ℝ := max R_M R_F
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hRM_pos (le_max_left _ _)
  have htail_F : Filter.Tendsto (fun V : ℝ ↦ ∫ W in Set.Iic V, ‖ℱ W‖) Filter.atBot (𝓝 0) := by
    let gF : ℝ → ℝ → ℝ := fun V W ↦ (Set.Iic V).indicator (fun W ↦ ‖ℱ W‖) W
    have hrewF : (fun V : ℝ ↦ ∫ W in Set.Iic V, ‖ℱ W‖) = fun V : ℝ ↦ ∫ W : ℝ, gF V W := by
      ext V
      rw [← integral_indicator measurableSet_Iic]
    rw [hrewF]
    have hmeasF : ∀ V : ℝ, AEStronglyMeasurable (gF V) volume := fun _ ↦
      hℱ.norm.aestronglyMeasurable.indicator measurableSet_Iic
    have hboundF : ∀ᶠ V : ℝ in Filter.atBot, ∀ᵐ W : ℝ, ‖gF V W‖ ≤ ‖ℱ W‖ := by
      refine Filter.Eventually.of_forall fun V ↦ Filter.Eventually.of_forall fun W ↦ ?_
      dsimp only [gF]
      by_cases hW : W ∈ Set.Iic V <;> simp [hW]
    have hlimF : ∀ᵐ W : ℝ, Filter.Tendsto (fun V : ℝ ↦ gF V W) Filter.atBot (𝓝 0) := by
      refine Filter.Eventually.of_forall fun W ↦ ?_
      have hevW : ∀ᶠ V : ℝ in Filter.atBot, gF V W = 0 := by
        filter_upwards [Filter.eventually_lt_atBot W] with V hV
        dsimp only [gF]
        rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr hV)]
      exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hevW)
    simpa using MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun W : ℝ ↦ ‖ℱ W‖) (Filter.Eventually.of_forall hmeasF) hboundF hℱ.norm hlimF
  have hterm1 :
      Filter.Tendsto
        (fun V : ℝ ↦ (C_M * 2 ^ γ) * ∫ W in Set.Iic V, ‖ℱ W‖) Filter.atBot (𝓝 0) := by
    simpa using htail_F.const_mul (C_M * 2 ^ γ)
  have hterm2 :
      Filter.Tendsto
        (fun V : ℝ ↦ (C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (γ - 4)) Filter.atBot (𝓝 0) := by
    have hpos4 : 0 < 4 - γ := by linarith
    have hneg_top : Filter.Tendsto (fun V : ℝ ↦ -V) Filter.atBot Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop
    have hrpow_zero : Filter.Tendsto (fun V : ℝ ↦ (-V) ^ (-(4 - γ))) Filter.atBot (𝓝 0) :=
      (tendsto_rpow_neg_atTop hpos4).comp hneg_top
    have hrew_exp :
        (fun V : ℝ ↦ (C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (γ - 4)) =
          fun V : ℝ ↦ (C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (-(4 - γ)) := by
      ext V
      congr 2
      ring
    rw [hrew_exp]
    simpa using hrpow_zero.const_mul (C_F * ∫ U : ℝ, ‖ℳ U‖)
  refine squeeze_zero_norm' ?_ (by simpa using hterm1.add hterm2)
  filter_upwards [Filter.eventually_le_atBot (-(2 * R₀))] with V hV
  have hnegV_pos : 0 < -V := by linarith
  have hsplit_set : Set.Iic V = Set.Iio (3 * V / 2) ∪ Set.Icc (3 * V / 2) V := by
    ext W
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    constructor
    · intro hWV
      by_cases hlt : W < 3 * V / 2
      · exact Or.inl hlt
      · exact Or.inr ⟨not_lt.mp hlt, hWV⟩
    · rintro (hlt | ⟨_, hWV⟩)
      · linarith
      · exact hWV
  have hdisj : Disjoint (Set.Iio (3 * V / 2)) (Set.Icc (3 * V / 2) V) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1
  have hasm_prod : AEStronglyMeasurable (fun W : ℝ ↦ ℳ (2 * V - W) * ℱ W) volume :=
    (integrable_comp_two_sub_left hℳ V).aestronglyMeasurable.mul hℱ.aestronglyMeasurable
  have hint_left : IntegrableOn (fun W : ℝ ↦ ℳ (2 * V - W) * ℱ W) (Set.Iio (3 * V / 2)) := by
    refine ((integrable_comp_two_sub_left hℳ V).norm.const_mul
      (C_F * (-V) ^ (-4 : ℝ))).integrableOn.mono' hasm_prod.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with W hW
    have hW_lt : W < 3 * V / 2 := Set.mem_Iio.mp hW
    have hnegW_pos : 0 < -W := by linarith
    have hW_le_RF : W ≤ -R_F := by
      have : -R₀ ≤ -R_F := neg_le_neg (le_max_right _ _)
      linarith
    have hnegV_le_negW : -V ≤ -W := by linarith
    have hrpow_F : (-W) ^ (-4 : ℝ) ≤ (-V) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg hnegW_pos.le, Real.rpow_neg hnegV_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnegV_pos 4)
        (Real.rpow_le_rpow hnegV_pos.le hnegV_le_negW (by norm_num))
    rw [norm_mul, mul_comm (C_F * (-V) ^ (-4 : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact le_trans (hF_le W hW_le_RF) (mul_le_mul_of_nonneg_left hrpow_F hCF_nonneg)
  have hint_mid : IntegrableOn (fun W : ℝ ↦ ℳ (2 * V - W) * ℱ W) (Set.Icc (3 * V / 2) V) := by
    refine (hℱ.norm.const_mul (C_M * 2 ^ γ * (-V) ^ (-γ))).integrableOn.mono'
      hasm_prod.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with W hW
    obtain ⟨hW_lo, hW_hi⟩ := Set.mem_Icc.mp hW
    have hX_le : 2 * V - W ≤ V / 2 := by linarith
    have hnegX_ge : -V / 2 ≤ -(2 * V - W) := by linarith
    have hnegV2_pos : 0 < -V / 2 := by linarith
    have hX_le_RM : 2 * V - W ≤ -R_M := by
      have : -R₀ ≤ -R_M := neg_le_neg (le_max_left _ _)
      linarith
    have hrpow_M : (-(2 * V - W)) ^ (-γ) ≤ (-V / 2) ^ (-γ) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hnegV2_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnegV2_pos γ)
        (Real.rpow_le_rpow hnegV2_pos.le hnegX_ge hγ0)
    have hhalf_pow : (-V / 2) ^ (-γ) = 2 ^ γ * (-V) ^ (-γ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hnegV_pos.le (by positivity : (0 : ℝ) ≤ 2⁻¹),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      ‖ℳ (2 * V - W)‖ ≤ C_M * (-(2 * V - W)) ^ (-γ) := hM_le (2 * V - W) hX_le_RM
      _ ≤ C_M * (-V / 2) ^ (-γ) := mul_le_mul_of_nonneg_left hrpow_M hCM_nonneg
      _ = C_M * 2 ^ γ * (-V) ^ (-γ) := by rw [hhalf_pow]; ring
  have hbnd_left :
      ‖∫ W in Set.Iio (3 * V / 2), ℳ (2 * V - W) * ℱ W‖ ≤
        (C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (-4 : ℝ) := by
    calc
      ‖∫ W in Set.Iio (3 * V / 2), ℳ (2 * V - W) * ℱ W‖ ≤
          ∫ W in Set.Iio (3 * V / 2), ‖ℳ (2 * V - W) * ℱ W‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ W in Set.Iio (3 * V / 2), (C_F * (-V) ^ (-4 : ℝ)) * ‖ℳ (2 * V - W)‖ := by
        refine setIntegral_mono_on hint_left.norm
          ((integrable_comp_two_sub_left hℳ V).norm.const_mul _).integrableOn
          measurableSet_Iio fun W hW ↦ ?_
        have hW_lt : W < 3 * V / 2 := Set.mem_Iio.mp hW
        have hnegW_pos : 0 < -W := by linarith
        have hW_le_RF : W ≤ -R_F := by
          have : -R₀ ≤ -R_F := neg_le_neg (le_max_right _ _)
          linarith
        have hnegV_le_negW : -V ≤ -W := by linarith
        have hrpow_F : (-W) ^ (-4 : ℝ) ≤ (-V) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg hnegW_pos.le, Real.rpow_neg hnegV_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hnegV_pos 4)
            (Real.rpow_le_rpow hnegV_pos.le hnegV_le_negW (by norm_num))
        rw [norm_mul, mul_comm (C_F * (-V) ^ (-4 : ℝ))]
        exact mul_le_mul_of_nonneg_left
          (le_trans (hF_le W hW_le_RF) (mul_le_mul_of_nonneg_left hrpow_F hCF_nonneg))
          (norm_nonneg _)
      _ ≤ ∫ W : ℝ, (C_F * (-V) ^ (-4 : ℝ)) * ‖ℳ (2 * V - W)‖ :=
        setIntegral_le_integral ((integrable_comp_two_sub_left hℳ V).norm.const_mul _)
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg
            (mul_nonneg hCF_nonneg (Real.rpow_nonneg hnegV_pos.le (-4 : ℝ))) (norm_nonneg _))
      _ = (C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (-4 : ℝ) := by
        rw [integral_const_mul, integral_norm_comp_two_sub_left]
        ring
  have hbnd_mid :
      ‖∫ W in Set.Icc (3 * V / 2) V, ℳ (2 * V - W) * ℱ W‖ ≤
        (C_M * 2 ^ γ * (-V) ^ (-γ)) * ∫ W in Set.Iic V, ‖ℱ W‖ := by
    calc
      ‖∫ W in Set.Icc (3 * V / 2) V, ℳ (2 * V - W) * ℱ W‖ ≤
          ∫ W in Set.Icc (3 * V / 2) V, ‖ℳ (2 * V - W) * ℱ W‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ W in Set.Icc (3 * V / 2) V, (C_M * 2 ^ γ * (-V) ^ (-γ)) * ‖ℱ W‖ := by
        refine setIntegral_mono_on hint_mid.norm
          (hℱ.norm.const_mul _).integrableOn measurableSet_Icc fun W hW ↦ ?_
        obtain ⟨hW_lo, _⟩ := Set.mem_Icc.mp hW
        have hX_le : 2 * V - W ≤ V / 2 := by linarith
        have hnegX_ge : -V / 2 ≤ -(2 * V - W) := by linarith
        have hnegV2_pos : 0 < -V / 2 := by linarith
        have hX_le_RM : 2 * V - W ≤ -R_M := by
          have : -R₀ ≤ -R_M := neg_le_neg (le_max_left _ _)
          linarith
        have hrpow_M : (-(2 * V - W)) ^ (-γ) ≤ (-V / 2) ^ (-γ) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hnegV2_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hnegV2_pos γ)
            (Real.rpow_le_rpow hnegV2_pos.le hnegX_ge hγ0)
        have hhalf_pow : (-V / 2) ^ (-γ) = 2 ^ γ * (-V) ^ (-γ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hnegV_pos.le (by positivity : (0 : ℝ) ≤ 2⁻¹),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc
          ‖ℳ (2 * V - W)‖ ≤ C_M * (-(2 * V - W)) ^ (-γ) := hM_le (2 * V - W) hX_le_RM
          _ ≤ C_M * (-V / 2) ^ (-γ) := mul_le_mul_of_nonneg_left hrpow_M hCM_nonneg
          _ = C_M * 2 ^ γ * (-V) ^ (-γ) := by rw [hhalf_pow]; ring
      _ ≤ ∫ W in Set.Iic V, (C_M * 2 ^ γ * (-V) ^ (-γ)) * ‖ℱ W‖ :=
        setIntegral_mono_set (hℱ.norm.const_mul _).integrableOn
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg
            (mul_nonneg (mul_nonneg hCM_nonneg (Real.rpow_nonneg zero_le_two γ))
              (Real.rpow_nonneg hnegV_pos.le (-γ))) (norm_nonneg _))
          (Filter.Eventually.of_forall fun W hW ↦ (Set.mem_Icc.mp hW).2)
      _ = (C_M * 2 ^ γ * (-V) ^ (-γ)) * ∫ W in Set.Iic V, ‖ℱ W‖ :=
        integral_const_mul _ _
  conv_lhs =>
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Icc hint_left hint_mid]
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hnegV_pos.le γ)]
  have htri := norm_add_le
    (∫ W in Set.Iio (3 * V / 2), ℳ (2 * V - W) * ℱ W)
    (∫ W in Set.Icc (3 * V / 2) V, ℳ (2 * V - W) * ℱ W)
  have hmul_tri := mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hbnd_left hbnd_mid))
    (Real.rpow_nonneg hnegV_pos.le γ)
  have h1_simp :
      (-V) ^ γ * ((C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (-4 : ℝ)) =
        (C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (γ - 4) := by
    calc
      (-V) ^ γ * ((C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (-4 : ℝ)) =
          (C_F * ∫ U : ℝ, ‖ℳ U‖) * ((-V) ^ γ * (-V) ^ (-4 : ℝ)) := by ring
      _ = (C_F * ∫ U : ℝ, ‖ℳ U‖) * (-V) ^ (γ - 4) := by
        rw [← Real.rpow_add hnegV_pos, sub_eq_add_neg]
  have h2_simp :
      (-V) ^ γ * ((C_M * 2 ^ γ * (-V) ^ (-γ)) * ∫ W in Set.Iic V, ‖ℱ W‖) =
        (C_M * 2 ^ γ) * ∫ W in Set.Iic V, ‖ℱ W‖ := by
    calc
      (-V) ^ γ * ((C_M * 2 ^ γ * (-V) ^ (-γ)) * ∫ W in Set.Iic V, ‖ℱ W‖) =
          (C_M * 2 ^ γ) * ((-V) ^ γ * (-V) ^ (-γ)) * ∫ W in Set.Iic V, ‖ℱ W‖ := by ring
      _ = (C_M * 2 ^ γ) * ∫ W in Set.Iic V, ‖ℱ W‖ := by
        rw [← Real.rpow_add hnegV_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  simp only [Real.norm_eq_abs] at h1_simp h2_simp hmul_tri ⊢
  linarith

/-- Asymptotic left-tail solution (`\eqref{MV-tails}`, `monotonicity.tex:342-359`): for
`1 < 4 * α` and `α ≤ 5 / 4` (in particular `α = alphaStar`), any integrable `ℳ` matching
`ℳ(x) = C (-x)^{-(5 - 4α)}` for `x ≤ -R_M` (`R_M > 0`), and any integrable `ℱ` decaying at least
as `(-W)^{-4}` as `W → -∞`, `(-V)^{5 - 4α} monotonicScalingOp α ℳ ℱ V → 0` as `V → -∞`. -/
theorem tendsto_rpow_mul_monotonicScalingOp_left {C α R_M : ℝ} (hα1 : 1 < 4 * α)
    (hα5 : α ≤ 5 / 4) (hRM : 0 < R_M) {ℳ ℱ : ℝ → ℝ} (hℳ : Integrable ℳ)
    (hℳ_tail : ∀ x ≤ -R_M, ℳ x = C * (-x) ^ (-(5 - 4 * α))) (hℱ : Integrable ℱ)
    (hℱ_bound : ∃ R_F > 0, ∃ C_F ≥ 0, ∀ W ≤ -R_F, ‖ℱ W‖ ≤ C_F * (-W) ^ (-4 : ℝ)) :
    Filter.Tendsto
      (fun V : ℝ ↦ (-V) ^ (5 - 4 * α) * monotonicScalingOp α ℳ ℱ V)
      Filter.atBot (𝓝 0) := by
  have hγ0 : 0 ≤ 5 - 4 * α := by linarith
  have hγ4 : 5 - 4 * α < 4 := by linarith
  have hℳ_bound :
      ∃ R_M' > 0, ∃ C_M ≥ 0, ∀ X ≤ -R_M', ‖ℳ X‖ ≤ C_M * (-X) ^ (-(5 - 4 * α)) := by
    refine ⟨R_M, hRM, |C|, abs_nonneg C, fun X hX ↦ ?_⟩
    have hnegX_pos : 0 < -X := by linarith
    rw [hℳ_tail X hX, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg hnegX_pos.le _)]
  have hlim := tendsto_rpow_mul_integral_Iic_left hγ0 hγ4 hℳ hℳ_bound hℱ hℱ_bound
  have hev :
      ∀ᶠ V : ℝ in Filter.atBot,
        (-V) ^ (5 - 4 * α) * monotonicScalingOp α ℳ ℱ V =
          2 * ((-V) ^ (5 - 4 * α) * ∫ W in Set.Iic V, ℳ (2 * V - W) * ℱ W) := by
    filter_upwards [Filter.eventually_lt_atBot (-R_M)] with V hV
    have hV_neg : V < 0 := by linarith
    have hV_lt : V < -R_M := hV
    have hev_nhds : ℳ =ᶠ[𝓝 V] fun x : ℝ ↦ C * (-x) ^ (-(5 - 4 * α)) := by
      filter_upwards [eventually_lt_nhds hV_lt] with x hx
      exact hℳ_tail x hx.le
    have hderiv_eq : deriv ℳ V = deriv (fun x : ℝ ↦ C * (-x) ^ (-(5 - 4 * α))) V :=
      hev_nhds.deriv_eq
    have hode := leftTailPowerLaw_ode C α hV_neg
    simp only [monotonicScalingOp_apply]
    rw [integral_Ioi_scaling_eq_Iic, hderiv_eq, hℳ_tail V hV_lt.le]
    have hlin :
        (2 * ∫ W in Set.Iic V, ℳ (2 * V - W) * ℱ W) -
            ((V / 4) * deriv (fun x : ℝ ↦ C * (-x) ^ (-(5 - 4 * α))) V +
              (5 / 4 - α) * (C * (-V) ^ (-(5 - 4 * α)))) =
          2 * ∫ W in Set.Iic V, ℳ (2 * V - W) * ℱ W := by
      linarith
    rw [hlin]
    ring
  rw [Filter.tendsto_congr' hev]
  simpa using hlim.const_mul 2

/-- Fraction `M_+ = ∫_0^∞ dV ℳ(V)` of monotonic agents with positive scaled opinion
(`\eqref{M+}`). -/
@[expose] noncomputable def monotonicPosFraction (ℳ : ℝ → ℝ) : ℝ :=
  ∫ V in Set.Ioi 0, ℳ V

/-- Evaluation lemma for `monotonicPosFraction`. -/
@[simp]
theorem monotonicPosFraction_apply (ℳ : ℝ → ℝ) :
    monotonicPosFraction ℳ = ∫ V in Set.Ioi 0, ℳ V :=
  rfl

/-- Fraction `M_- = ∫_{-∞}^0 dV ℳ(V)` of monotonic agents with negative scaled opinion
(`\eqref{M+}`). -/
@[expose] noncomputable def monotonicNegFraction (ℳ : ℝ → ℝ) : ℝ :=
  ∫ V in Set.Iic 0, ℳ V

/-- Evaluation lemma for `monotonicNegFraction`. -/
@[simp]
theorem monotonicNegFraction_apply (ℳ : ℝ → ℝ) :
    monotonicNegFraction ℳ = ∫ V in Set.Iic 0, ℳ V :=
  rfl

/-- For a normalized scaling density `∫_{-∞}^∞ dV ℳ(V) = 1`, the positive and negative
monotonic fractions satisfy `M_+ + M_- = 1` (`\eqref{M+}`). -/
theorem monotonicPosFraction_add_monotonicNegFraction_eq_one {ℳ : ℝ → ℝ} (hℳ : Integrable ℳ)
    (hℳ_mass : (∫ V : ℝ, ℳ V) = 1) :
    monotonicPosFraction ℳ + monotonicNegFraction ℳ = 1 := by
  simp only [monotonicPosFraction_apply, monotonicNegFraction_apply]
  rw [add_comm]
  have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) hℳ
  rw [Set.compl_Iic, hℳ_mass] at hsplit
  exact hsplit

/-- Complementary identity `M_- = 1 - M_+` for a normalized monotonic scaling density
(`\eqref{M+}`). -/
theorem monotonicNegFraction_eq_one_sub {ℳ : ℝ → ℝ} (hℳ : Integrable ℳ)
    (hℳ_mass : (∫ V : ℝ, ℳ V) = 1) :
    monotonicNegFraction ℳ = 1 - monotonicPosFraction ℳ := by
  linarith [monotonicPosFraction_add_monotonicNegFraction_eq_one hℳ hℳ_mass]

end Papers.arxiv_2109_06984
