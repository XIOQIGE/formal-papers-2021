module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SolidKernels
public import Papers.arxiv_2108_00247.IndexRaisingBound

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Intertwining Operator $L^1$ Boundedness on the Solid Paraboloid

Formalizes the polar-coordinate and zonal measure bridges together with Proposition 4.6
(`\label{eq:Tbg-bddVV}`, `main.tex:1349--1411`) of Yuan Xu,
*Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), proved under standard Lean
axioms:

* `solidBetaMeasure`, `solidBetaMeasure_def`, `isProbabilityMeasure_solidBetaMeasure`,
  `ae_mem_Ioo_solidBetaMeasure`, `ae_mem_closedBall_ballJacobiMeasure`, and
  `stronglyMeasurable_uncurry_solidTransOp`: radial Beta measure and measurability bridges for
  `solidTransOp`.
* Proposition 4.6 (`solidTransOp_zero_l1_le`, `solidTransOp_l1_bdd`,
  `solidTransOp_raw_l1_bdd`): $L^1(\mathbb{V}^{d+1}; W_{\beta, \gamma, \mu})$ boundedness of
  `solidTransOp` (with sharp norm `≤ 1` when `β = 0`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 1. Measure Bridges and Proposition 4.6 (`solidTransOp` $L^1$ Boundedness) -/

/-- Normalized Beta probability measure on `(0, 1)` with density proportional to
`t ^ α * (1 - t) ^ γ`. -/
def solidBetaMeasure (α γ : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
    ENNReal.ofReal (Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ))

/-- Definitional unfolding of `solidBetaMeasure`. -/
theorem solidBetaMeasure_def (α γ : ℝ) :
    solidBetaMeasure α γ = ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity
      fun t ↦ ENNReal.ofReal (Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ)) := by
  rfl

/-- `solidBetaMeasure α γ` is a probability measure for `-1 < α` and `-1 < γ`. -/
lemma isProbabilityMeasure_solidBetaMeasure {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    IsProbabilityMeasure (solidBetaMeasure α γ) := by
  refine ⟨?_⟩
  rw [solidBetaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hc := Polynomial.jacobiBetaConst_pos hα hγ
  have hint_iv : IntervalIntegrable (fun t : ℝ ↦ t ^ α * (1 - t) ^ γ) volume 0 1 := by
    by_contra hni; have h := Polynomial.intervalIntegral_rpow_one_sub_rpow hα hγ
    rw [intervalIntegral.integral_undef hni] at h; exact (inv_ne_zero hc.ne') h.symm
  have hint_on : IntegrableOn
      (fun t : ℝ ↦ Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ))
      (Set.Ioo (0 : ℝ) 1) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hint_iv.const_mul _
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ mul_nonneg hc.le
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    Polynomial.intervalIntegral_rpow_one_sub_rpow hα hγ, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one]

/-- Almost every point under `solidBetaMeasure α γ` lies in `Set.Ioo 0 1`. -/
lemma ae_mem_Ioo_solidBetaMeasure (α γ : ℝ) :
    ∀ᵐ s ∂(solidBetaMeasure α γ), s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [solidBetaMeasure_def]
  exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioo)

private lemma integral_solidBetaMeasure {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (f : ℝ → ℝ) :
    ∫ s, f s ∂(solidBetaMeasure α γ) =
      Polynomial.jacobiBetaConst α γ * ∫ s in (0 : ℝ)..1, f s * (s ^ α * (1 - s) ^ γ) := by
  rw [solidBetaMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hnn : 0 ≤ Polynomial.jacobiBetaConst α γ * (s ^ α * (1 - s) ^ γ) :=
    mul_nonneg (Polynomial.jacobiBetaConst_pos hα hγ).le
      (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]; ring

private noncomputable def scaledJacobiMeasure (α : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Polynomial.gegenbauerWeightConst α) •
    Polynomial.jacobiMeasure (α - 1 / 2) (α - 1 / 2)

private lemma measurable_jacobiWeight (a b : ℝ) :
    Measurable (Polynomial.jacobiWeight a b) := by
  rw [show Polynomial.jacobiWeight a b = fun x : ℝ ↦ (1 - x) ^ a * (1 + x) ^ b from
    funext (Polynomial.jacobiWeight_def a b)]
  fun_prop

private lemma jacobiWeight_symm_eq {α t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Polynomial.jacobiWeight (α - 1 / 2) (α - 1 / 2) t = (1 - t ^ 2) ^ (α - 1 / 2) := by
  rw [Polynomial.jacobiWeight_def, ← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]
  congr 1; ring

private lemma isProbabilityMeasure_scaledJacobiMeasure {α : ℝ} (hα : -1 / 2 < α) :
    IsProbabilityMeasure (scaledJacobiMeasure α) := by
  have : IsFiniteMeasure (Polynomial.jacobiMeasure (α - 1 / 2) (α - 1 / 2)) :=
    Polynomial.isFiniteMeasure_jacobiMeasure (by linarith) (by linarith)
  refine ⟨?_⟩
  rw [scaledJacobiMeasure, smul_apply, smul_eq_mul]
  have hreal : (Polynomial.jacobiMeasure (α - 1 / 2) (α - 1 / 2)).real Set.univ =
      (Polynomial.gegenbauerWeightConst α)⁻¹ := by
    have hi := Polynomial.integral_jacobiMeasure_eq_intervalIntegral (α - 1 / 2) (α - 1 / 2)
      (fun _ ↦ 1)
    simp only [integral_const, smul_eq_mul, mul_one] at hi
    have hcongr : ∫ x in (-1 : ℝ)..1, Polynomial.jacobiWeight (α - 1 / 2) (α - 1 / 2) x =
        ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (α - 1 / 2) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        exact jacobiWeight_symm_eq hx
    rw [hi, hcongr, Polynomial.intervalIntegral_one_sub_sq_rpow hα]
  have h1 : (Polynomial.jacobiMeasure (α - 1 / 2) (α - 1 / 2)) Set.univ =
      ENNReal.ofReal (Polynomial.gegenbauerWeightConst α)⁻¹ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def, hreal]
  rw [h1, ← ENNReal.ofReal_mul (Polynomial.gegenbauerWeightConst_pos hα).le,
    mul_inv_cancel₀ (Polynomial.gegenbauerWeightConst_pos hα).ne', ENNReal.ofReal_one]

private lemma integral_scaledJacobiMeasure {α : ℝ} (hα : -1 / 2 < α) (f : ℝ → ℝ) :
    ∫ t, f t ∂(scaledJacobiMeasure α) =
      Polynomial.gegenbauerWeightConst α *
        ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (α - 1 / 2) := by
  have : IsFiniteMeasure (Polynomial.jacobiMeasure (α - 1 / 2) (α - 1 / 2)) :=
    Polynomial.isFiniteMeasure_jacobiMeasure (by linarith) (by linarith)
  rw [scaledJacobiMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (Polynomial.gegenbauerWeightConst_pos hα).le, smul_eq_mul,
    Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
  congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [jacobiWeight_symm_eq ht, mul_comm]

private lemma integrable_scaledJacobiMeasure_iff {α : ℝ} (hα : -1 / 2 < α) {f : ℝ → ℝ} :
    Integrable f (scaledJacobiMeasure α) ↔
      Integrable f (Polynomial.jacobiMeasure (α - 1 / 2) (α - 1 / 2)) :=
  integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (Polynomial.gegenbauerWeightConst_pos hα)).ne' ENNReal.ofReal_ne_top

private lemma integrableOn_Ioo_of_integrable_scaledJacobiMeasure {α : ℝ} (hα : -1 / 2 < α)
    {f : ℝ → ℝ} (hf : Integrable f (scaledJacobiMeasure α)) :
    IntegrableOn (fun t ↦ |f t| * (1 - t ^ 2) ^ (α - 1 / 2)) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hjm := (integrable_scaledJacobiMeasure_iff hα).mp hf
  have hm := measurable_jacobiWeight (α - 1 / 2) (α - 1 / 2)
  rw [Polynomial.jacobiMeasure_def, integrable_withDensity_iff hm.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hjm
  refine (hjm.norm.mono_measure (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)).congr
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_))
  have hnn := Polynomial.jacobiWeight_nonneg (α - 1 / 2) (α - 1 / 2) (Set.Ioo_subset_Icc_self ht)
  dsimp only; rw [norm_mul, Real.norm_eq_abs, ENNReal.toReal_ofReal hnn, Real.norm_of_nonneg hnn,
    jacobiWeight_symm_eq (Set.Ioo_subset_Icc_self ht), mul_comm]

private lemma integrable_scaledJacobiMeasure_of_integrableOn {α : ℝ} (hα : -1 / 2 < α)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hf_on : IntegrableOn (fun t ↦ |f t| * (1 - t ^ 2) ^ (α - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume) :
    Integrable f (scaledJacobiMeasure α) := by
  rw [integrable_scaledJacobiMeasure_iff hα, Polynomial.jacobiMeasure_def]
  have hm := measurable_jacobiWeight (α - 1 / 2) (α - 1 / 2)
  rw [integrable_withDensity_iff hm.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo]
  refine hf_on.mono'
    (hf_meas.mul (ENNReal.measurable_toReal.comp hm.ennreal_ofReal).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hnn := Polynomial.jacobiWeight_nonneg (α - 1 / 2) (α - 1 / 2) (Set.Ioo_subset_Icc_self ht)
  rw [Real.norm_eq_abs, abs_mul, ENNReal.toReal_ofReal hnn, abs_of_nonneg hnn,
    jacobiWeight_symm_eq (Set.Ioo_subset_Icc_self ht), mul_comm]

private lemma measurePreserving_parabolicPolar {α γ : ℝ} (hγ : -1 < γ) (hα : -1 / 2 < α) :
    MeasurePreserving (fun st : ℝ × ℝ ↦ (Real.sqrt st.1 * st.2, st.1))
      ((solidBetaMeasure α γ).prod (scaledJacobiMeasure α))
      (ParabolicBiangle.parabolicMeasure γ α) := by
  have : IsProbabilityMeasure (solidBetaMeasure α γ) :=
    isProbabilityMeasure_solidBetaMeasure (by linarith) hγ
  have : IsProbabilityMeasure (scaledJacobiMeasure α) :=
    isProbabilityMeasure_scaledJacobiMeasure hα
  have : IsProbabilityMeasure (ParabolicBiangle.parabolicMeasure γ α) :=
    ParabolicBiangle.isProbabilityMeasure_parabolicMeasure hγ hα
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun st ↦ (Real.sqrt st.1 * st.2, st.1)
  have hΨ : Measurable Ψ := by fun_prop
  refine ⟨hΨ, ?_⟩
  have := Measure.isFiniteMeasure_map ((solidBetaMeasure α γ).prod (scaledJacobiMeasure α)) Ψ
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [MeasureTheory.integral_map hΨ.aemeasurable f.continuous.aestronglyMeasurable,
    MeasureTheory.integral_prod (fun x ↦ f (Ψ x)) ((f.integrable _).comp_measurable hΨ)]
  have hL : (∫ s, ∫ t, f (Ψ (s, t)) ∂(scaledJacobiMeasure α) ∂(solidBetaMeasure α γ)) =
      Polynomial.jacobiBetaConst α γ * Polynomial.gegenbauerWeightConst α *
        ∫ s in (0 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
          f (Real.sqrt s * t, s) * (1 - t ^ 2) ^ (α - 1 / 2) * (s ^ α * (1 - s) ^ γ) := by
    simp_rw [integral_scaledJacobiMeasure hα, integral_solidBetaMeasure (by linarith) hγ]
    have hin (s : ℝ) : (Polynomial.gegenbauerWeightConst α *
          ∫ t in (-1 : ℝ)..1, f (Ψ (s, t)) * (1 - t ^ 2) ^ (α - 1 / 2)) *
          (s ^ α * (1 - s) ^ γ) =
        Polynomial.gegenbauerWeightConst α * ((∫ t in (-1 : ℝ)..1,
          f (Real.sqrt s * t, s) * (1 - t ^ 2) ^ (α - 1 / 2)) * (s ^ α * (1 - s) ^ γ)) := by
      dsimp only [Ψ]; ring
    simp_rw [hin, intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  have hR : (∫ z, f z ∂(ParabolicBiangle.parabolicMeasure γ α)) =
      ParabolicBiangle.parabolicNormConst γ α *
        ∫ s in (0 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
          f (t * Real.sqrt s, s) * ParabolicBiangle.parabolicWeight γ α (t * Real.sqrt s, s) *
            Real.sqrt s := by
    rw [ParabolicBiangle.integral_parabolicMeasure_eq hγ hα]
    congr 1; exact ParabolicBiangle.integral_parabolicBiangle_eq
      (ParabolicBiangle.integrableOn_mul_parabolicWeight hγ hα f.continuous.continuousOn)
  rw [hL, hR, ParabolicBiangle.parabolicNormConst_def,
    mul_comm (Polynomial.gegenbauerWeightConst α)]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with s _ hs
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hs_pos : 0 < s := hs.1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [ParabolicBiangle.parabolicWeight_def, mul_pow, Real.sq_sqrt hs_pos.le,
    show s - t ^ 2 * s = s * (1 - t ^ 2) by ring,
    Real.mul_rpow hs_pos.le (by nlinarith [ht.1, ht.2]), mul_comm (Real.sqrt s) t]
  have hpow : s ^ (α - 1 / 2) * Real.sqrt s = s ^ α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]; congr 1; ring
  calc f (t * Real.sqrt s, s) * (1 - t ^ 2) ^ (α - 1 / 2) * (s ^ α * (1 - s) ^ γ)
      = f (t * Real.sqrt s, s) * (1 - t ^ 2) ^ (α - 1 / 2) *
          ((s ^ (α - 1 / 2) * Real.sqrt s) * (1 - s) ^ γ) := by rw [hpow]
    _ = f (t * Real.sqrt s, s) * ((1 - s) ^ γ *
          (s ^ (α - 1 / 2) * (1 - t ^ 2) ^ (α - 1 / 2))) * Real.sqrt s := by ring

/-- Almost every point under `UnitBallJacobi.ballJacobiMeasure d μ` lies in the closed unit ball
`Metric.closedBall 0 1`. -/
lemma ae_mem_closedBall_ballJacobiMeasure (d : ℕ) (μ : ℝ) :
    ∀ᵐ y ∂(UnitBallJacobi.ballJacobiMeasure d μ),
      y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [UnitBallJacobi.ballJacobiMeasure_def]
  exact Filter.Eventually.mono
    (withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_ball))
    fun _ hy ↦ Metric.ball_subset_closedBall hy

private lemma midpoint_map_ballJacobiMeasure_zero {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (1 / 2 : ℝ≥0∞) •
        (Measure.map (fun u ↦ ⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2))
            (UnitBallJacobi.ballJacobiMeasure d 0) +
          Measure.map (fun u ↦ ⟪u, v⟫ - Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2))
            (UnitBallJacobi.ballJacobiMeasure d 0)) =
      scaledJacobiMeasure (((d : ℝ) - 1) / 2) := by
  let φp : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ ⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2)
  let φm : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ ⟪u, v⟫ - Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2)
  have hd_cast : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα : -1 / 2 < ((d : ℝ) - 1) / 2 := by linarith
  have : IsProbabilityMeasure (UnitBallJacobi.ballJacobiMeasure d 0) :=
    UnitBallJacobi.isProbabilityMeasure_ballJacobiMeasure d (by norm_num)
  have hφp : Measurable φp := by fun_prop
  have hφm : Measurable φm := by fun_prop
  have : IsProbabilityMeasure (Measure.map φp (UnitBallJacobi.ballJacobiMeasure d 0)) :=
    ⟨by rw [Measure.map_apply hφp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (Measure.map φm (UnitBallJacobi.ballJacobiMeasure d 0)) :=
    ⟨by rw [Measure.map_apply hφm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (scaledJacobiMeasure (((d : ℝ) - 1) / 2)) :=
    isProbabilityMeasure_scaledJacobiMeasure hα
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (Measure.map φp (UnitBallJacobi.ballJacobiMeasure d 0) +
        Measure.map φm (UnitBallJacobi.ballJacobiMeasure d 0))) := ⟨by simp⟩
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hint_p : Integrable (fun u ↦ f (φp u)) (UnitBallJacobi.ballJacobiMeasure d 0) :=
    (f.integrable _).comp_measurable hφp
  have hint_m : Integrable (fun u ↦ f (φm u)) (UnitBallJacobi.ballJacobiMeasure d 0) :=
    (f.integrable _).comp_measurable hφm
  rw [integral_smul_measure, integral_add_measure (f.integrable _) (f.integrable _),
    integral_map hφp.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hφm.aemeasurable f.continuous.aestronglyMeasurable,
    show ENNReal.toReal (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ) by norm_num, smul_eq_mul]
  rw [← integral_add hint_p hint_m, ← integral_const_mul,
    show (fun u ↦ (1 / 2 : ℝ) * (f (φp u) + f (φm u))) =
      fun u ↦ (f (φp u) + f (φm u)) / 2 from funext fun _ ↦ by ring,
    UnitBallJacobi.ballJacobi_zonal_integral_zero hd hv f.continuous.continuousOn,
    integral_scaledJacobiMeasure hα]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show (((d : ℝ) - 1) / 2 - 1 / 2) = ((d : ℝ) - 2) / 2 by ring]

private lemma measurable_solidScaledPoint (d : ℕ) : Measurable (solidScaledPoint d) := by
  rw [show solidScaledPoint d = fun p ↦ if p.1.2 = 0 then 0 else (Real.sqrt p.1.2)⁻¹ • p.1.1 from
    funext (solidScaledPoint_def d)]
  exact Measurable.ite ((measurable_snd.comp measurable_subtype_coe) (measurableSet_singleton 0))
    measurable_const (by fun_prop)

/-- Joint strong measurability of `Function.uncurry (solidTransOp d β γ μ g)` whenever `g` is
jointly measurable. -/
lemma stronglyMeasurable_uncurry_solidTransOp (d : ℕ) (β γ μ : ℝ)
    {g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} (hg : Measurable (Function.uncurry g)) :
    StronglyMeasurable (Function.uncurry (solidTransOp d β γ μ g)) := by
  have hfst : Measurable fun pq : paraboloidSolid d × paraboloidSolid d ↦
      (Real.sqrt pq.1.1.2, pq.1.1.2) := by fun_prop
  have hsnd : Measurable fun pq : paraboloidSolid d × paraboloidSolid d ↦ pq.2.1.2 := by fun_prop
  have hxi0 : Measurable fun x : (paraboloidSolid d × paraboloidSolid d) × ℝ ↦
      solidXi0 d x.1.1 x.1.2 x.2 := by
    have hp : Measurable fun x : (paraboloidSolid d × paraboloidSolid d) × ℝ ↦
        solidScaledPoint d x.1.1 :=
      (measurable_solidScaledPoint d).comp (measurable_fst.comp measurable_fst)
    have hq : Measurable fun x : (paraboloidSolid d × paraboloidSolid d) × ℝ ↦
        solidScaledPoint d x.1.2 :=
      (measurable_solidScaledPoint d).comp (measurable_snd.comp measurable_fst)
    simp only [solidXi0_apply]; fun_prop
  let Φ₀ : (paraboloidSolid d × paraboloidSolid d) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦
    ((Real.sqrt x.1.1.1.2, x.1.1.1.2),
      (Real.sqrt x.1.2.1.2 * solidXi0 d x.1.1 x.1.2 x.2, x.1.2.1.2))
  have hm_Φ₀ : Measurable Φ₀ :=
    (hfst.comp measurable_fst).prodMk (((hsnd.comp measurable_fst).sqrt.mul hxi0).prodMk
      (hsnd.comp measurable_fst))
  let Φ₂ : ((((paraboloidSolid d × paraboloidSolid d) × ℝ) × ℝ) × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun x ↦ ((Real.sqrt x.1.1.1.1.1.2, x.1.1.1.1.1.2),
      (Real.sqrt x.1.1.1.2.1.2 * solidXi d x.1.1.1.1 x.1.1.1.2 x.1.2 x.2 x.1.1.2,
        x.1.1.1.2.1.2))
  have hm_Φ₂ : Measurable Φ₂ := by
    have hxi : Measurable fun x : (((paraboloidSolid d × paraboloidSolid d) × ℝ) × ℝ) × ℝ ↦
        solidXi d x.1.1.1.1 x.1.1.1.2 x.1.2 x.2 x.1.1.2 := by
      simp only [solidXi_apply]
      have h0 : Measurable fun x : (((paraboloidSolid d × paraboloidSolid d) × ℝ) × ℝ) × ℝ ↦
          solidXi0 d x.1.1.1.1 x.1.1.1.2 x.1.1.2 :=
        hxi0.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      fun_prop
    have hpq : Measurable fun x : (((paraboloidSolid d × paraboloidSolid d) × ℝ) × ℝ) × ℝ ↦
        x.1.1.1 := measurable_fst.comp (measurable_fst.comp measurable_fst)
    exact (hfst.comp hpq).prodMk (((hsnd.comp hpq).sqrt.mul hxi).prodMk (hsnd.comp hpq))
  let μI := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  by_cases hβ : β = 0 <;> by_cases hμ : μ = 0
  · subst hβ hμ
    rw [show Function.uncurry (solidTransOp d 0 γ 0 g) = fun pq ↦
        (Function.uncurry g (Φ₀ (pq, 1)) + Function.uncurry g (Φ₀ (pq, -1))) / 2 from
      funext fun pq ↦ solidTransOp_zero_zero d γ g pq.1 pq.2]
    exact (((hg.comp (hm_Φ₀.comp (measurable_id.prodMk measurable_const))).add
      (hg.comp (hm_Φ₀.comp (measurable_id.prodMk measurable_const)))).div_const
      2).stronglyMeasurable
  · subst hβ
    rw [show Function.uncurry (solidTransOp d 0 γ μ g) = fun pq ↦
        Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u in Set.Ioc (-1 : ℝ) 1,
          Function.uncurry g (Φ₀ (pq, u)) * (1 - u ^ 2) ^ (μ - 1) from funext fun pq ↦ by
      rw [Function.uncurry_apply_pair, solidTransOp_zero_pos d γ hμ,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; rfl]
    have hsm : StronglyMeasurable fun x : (paraboloidSolid d × paraboloidSolid d) × ℝ ↦
        Function.uncurry g (Φ₀ x) * (1 - x.2 ^ 2) ^ (μ - 1) :=
      ((hg.comp hm_Φ₀).mul ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const _))
        |>.stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := μI)).const_mul _
  · subst hμ
    let br (u : ℝ) : paraboloidSolid d × paraboloidSolid d → ℝ := fun pq ↦
      ∫ z₁ in Set.Ioc (-1 : ℝ) 1, ∫ z₂ in Set.Ioc (-1 : ℝ) 1,
        Function.uncurry g (Φ₂ (((pq, u), z₁), z₂)) *
          (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2)
    have hbr (u : ℝ) : StronglyMeasurable (br u) := by
      have hm_u : Measurable fun x : ((paraboloidSolid d × paraboloidSolid d) × ℝ) × ℝ ↦
          (((x.1.1, u), x.1.2), x.2) := by fun_prop
      have hsm : StronglyMeasurable fun x : ((paraboloidSolid d × paraboloidSolid d) × ℝ) × ℝ ↦
          Function.uncurry g (Φ₂ (((x.1.1, u), x.1.2), x.2)) *
            (1 - x.1.2) ^ (((d : ℝ) - 1) / 2) * (1 + x.1.2) ^ (β - 1) *
            (1 - x.2 ^ 2) ^ (β - 1 / 2) :=
        ((((hg.comp (hm_Φ₂.comp hm_u)).mul (by fun_prop)).mul (by fun_prop)).mul
          ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const _)).stronglyMeasurable
      exact (hsm.integral_prod_right' (ν := μI)).integral_prod_right' (ν := μI)
    rw [show Function.uncurry (solidTransOp d β γ 0 g) = fun pq ↦
        Polynomial.jacobiWeightNormConst (((d : ℝ) - 1) / 2) (β - 1) *
          Polynomial.gegenbauerWeightConst β * ((br 1 pq + br (-1) pq) * (1 / 2 : ℝ)) from
      funext fun pq ↦ by
        rw [Function.uncurry_apply_pair, solidTransOp_pos_zero d hβ γ]
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        dsimp only [br, Φ₂]; simp only [Function.uncurry_apply_pair]; ring]
    exact (((hbr 1).add (hbr (-1))).mul_const (1 / 2 : ℝ)).const_mul _
  · rw [show Function.uncurry (solidTransOp d β γ μ g) = fun pq ↦
        Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
          Polynomial.gegenbauerWeightConst β * Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          ∫ u in Set.Ioc (-1 : ℝ) 1, ∫ z₁ in Set.Ioc (-1 : ℝ) 1, ∫ z₂ in Set.Ioc (-1 : ℝ) 1,
            Function.uncurry g (Φ₂ (((pq, u), z₁), z₂)) *
              (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2) * (1 - u ^ 2) ^ (μ - 1) from
      funext fun pq ↦ by
        rw [Function.uncurry_apply_pair, solidTransOp_pos_pos d hβ γ hμ]
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; rfl]
    have hsm : StronglyMeasurable fun x :
        (((paraboloidSolid d × paraboloidSolid d) × ℝ) × ℝ) × ℝ ↦
          Function.uncurry g (Φ₂ x) *
            (1 - x.1.2) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + x.1.2) ^ (β - 1) *
            (1 - x.2 ^ 2) ^ (β - 1 / 2) * (1 - x.1.1.2 ^ 2) ^ (μ - 1) :=
      (((((hg.comp hm_Φ₂).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)).mul
        ((measurable_const.sub ((measurable_snd.comp (measurable_fst.comp
          measurable_fst)).pow_const 2)).pow_const _)).stronglyMeasurable
    exact (((hsm.integral_prod_right' (ν := μI)).integral_prod_right'
      (ν := μI)).integral_prod_right' (ν := μI)).const_mul _

private lemma intervalIntegrable_one_sub_sq_rpow {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ α) volume (-1) 1 := by
  refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := α) (β := α) hα hα
    (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const).congr fun r hr ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
  rw [mul_one, ← Real.mul_rpow (by linarith [hr.2]) (by linarith [hr.1])]; congr 1; ring

private lemma intervalIntegrable_jacobiWeight_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun z : ℝ ↦ (1 - z) ^ a * (1 + z) ^ b) volume (-1) 1 :=
  (Polynomial.intervalIntegrable_jacobiWeight_mul (α := a) (β := b) ha hb
    (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const).congr fun _ _ ↦ by simp

private lemma zonal_pos_integrable_and_le {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.closedBall 0 1) {h : ℝ → ℝ}
    (hh_meas : Measurable h)
    (hh_int : Integrable h (scaledJacobiMeasure (μ + ((d : ℝ) - 1) / 2))) :
    let J := fun u : EuclideanSpace ℝ (Fin d) ↦ Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
      ∫ r in (-1 : ℝ)..1,
        h (⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) * r) *
          (1 - r ^ 2) ^ (μ - 1)
    Integrable J (UnitBallJacobi.ballJacobiMeasure d μ) ∧
      ∫ u, |J u| ∂(UnitBallJacobi.ballJacobiMeasure d μ) ≤
        ∫ t, |h t| ∂(scaledJacobiMeasure (μ + ((d : ℝ) - 1) / 2)) := by
  let lam : ℝ := μ + ((d : ℝ) - 1) / 2
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlam : -1 / 2 < lam := by dsimp only [lam]; linarith
  have hc_pos := Polynomial.gegenbauerWeightConst_pos (lam := μ - 1 / 2) (by linarith)
  have : IsProbabilityMeasure (scaledJacobiMeasure lam) :=
    isProbabilityMeasure_scaledJacobiMeasure hlam
  let arg (u : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
    ⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) * r
  let Jof (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
    Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
      ∫ r in (-1 : ℝ)..1, f (arg u r) * (1 - r ^ 2) ^ (μ - 1)
  have hJ_sm (f : ℝ → ℝ) (hf : Measurable f) : StronglyMeasurable (Jof f) := by
    refine StronglyMeasurable.const_mul ?_ _
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hm_arg : Measurable fun ur : EuclideanSpace ℝ (Fin d) × ℝ ↦ arg ur.1 ur.2 := by
      change Measurable fun ur : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ⟪ur.1, v⟫ + Real.sqrt (1 - ‖ur.1‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) * ur.2
      fun_prop
    exact (((hf.comp hm_arg).mul ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const
      _)).stronglyMeasurable).integral_prod_right'
  have hnonneg_case : ∀ {f : ℝ → ℝ}, Measurable f → (∀ t, 0 ≤ f t) →
      Integrable f (scaledJacobiMeasure lam) →
      Integrable (Jof f) (UnitBallJacobi.ballJacobiMeasure d μ) ∧
        ∫ u, Jof f u ∂(UnitBallJacobi.ballJacobiMeasure d μ) =
          ∫ t, f t ∂(scaledJacobiMeasure lam) := by
    intro f hf_meas hf_nn hf_int
    let f1 : ℝ → ℝ := fun t ↦ f t + 1
    have hlam_eq : μ + ((d : ℝ) - 2) / 2 = lam - 1 / 2 := by dsimp only [lam]; ring
    have hf1_jm : Integrable f1
        (Polynomial.jacobiMeasure (μ + ((d : ℝ) - 2) / 2) (μ + ((d : ℝ) - 2) / 2)) := by
      rw [hlam_eq]
      exact (integrable_scaledJacobiMeasure_iff hlam).mp (hf_int.add (integrable_const 1))
    have hid1 := UnitBallJacobi.ballJacobi_zonal_integral_pos_of_integrable hμ hv hf1_jm
    rw [← integral_const_mul, hlam_eq, show μ + ((d : ℝ) - 1) / 2 = lam by rfl,
      ← integral_scaledJacobiMeasure hlam f1] at hid1
    have h1_le : 1 ≤ ∫ t, f1 t ∂(scaledJacobiMeasure lam) := by
      have hi : ∫ t, f1 t ∂(scaledJacobiMeasure lam) =
          (∫ t, f t ∂(scaledJacobiMeasure lam)) + 1 := by
        simpa [f1] using integral_add hf_int (integrable_const 1)
      linarith [integral_nonneg (f := f) (μ := scaledJacobiMeasure lam) hf_nn]
    have hJ1_int : Integrable (Jof f1) (UnitBallJacobi.ballJacobiMeasure d μ) := by
      by_contra hnot; have h0 := integral_undef hnot; linarith [hid1]
    have hJ_nn (u) : 0 ≤ Jof f u := mul_nonneg hc_pos.le
      (intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun r hr ↦
        mul_nonneg (hf_nn _) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))
    have hJ1_nn (u) : 0 ≤ Jof f1 u := mul_nonneg hc_pos.le
      (intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun r hr ↦
        mul_nonneg (by linarith [hf_nn (arg u r)])
          (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))
    have hJ_le (u) : Jof f u ≤ Jof f1 u := by
      by_cases hint :
          IntervalIntegrable (fun r ↦ f (arg u r) * (1 - r ^ 2) ^ (μ - 1)) volume (-1) 1
      · refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hw_i := (intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by norm_num : (-1 : ℝ) ≤ 1)).mp
          (intervalIntegrable_one_sub_sq_rpow (α := μ - 1) (by linarith))
        have hint_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by norm_num : (-1 : ℝ) ≤ 1)).mp hint
        refine integral_mono_ae hint_ioc ((hint_ioc.add hw_i).congr
          (Filter.Eventually.of_forall fun r ↦ by simp only [Pi.add_apply, f1]; ring)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have h1r : 0 ≤ (1 - r ^ 2) ^ (μ - 1) := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _
        dsimp only [f1]; linarith
      · rw [show Jof f u = 0 from by
          dsimp only [Jof]; rw [intervalIntegral.integral_undef hint, mul_zero]]
        exact hJ1_nn u
    refine ⟨hJ1_int.mono (hJ_sm f hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (hJ_nn u), Real.norm_of_nonneg (hJ1_nn u)]; exact hJ_le u), ?_⟩
    have hf_jm : Integrable f
        (Polynomial.jacobiMeasure (μ + ((d : ℝ) - 2) / 2) (μ + ((d : ℝ) - 2) / 2)) := by
      rw [hlam_eq]; exact (integrable_scaledJacobiMeasure_iff hlam).mp hf_int
    have hid := UnitBallJacobi.ballJacobi_zonal_integral_pos_of_integrable hμ hv hf_jm
    rwa [← integral_const_mul, hlam_eq, show μ + ((d : ℝ) - 1) / 2 = lam by rfl,
      ← integral_scaledJacobiMeasure hlam f] at hid
  let habs_fn : ℝ → ℝ := fun t ↦ |h t|
  obtain ⟨hJ_abs_int, hJ_abs_eq⟩ := hnonneg_case
    (continuous_abs.measurable.comp hh_meas) (fun _ ↦ abs_nonneg _) hh_int.abs
  have hpt (u) : |Jof h u| ≤ Jof habs_fn u := by
    by_cases hint :
        IntervalIntegrable (fun r ↦ h (arg u r) * (1 - r ^ 2) ^ (μ - 1)) volume (-1) 1
    · dsimp only [Jof, habs_fn]; rw [abs_mul, abs_of_pos hc_pos]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      calc ‖∫ r in Set.Ioc (-1 : ℝ) 1, h (arg u r) * (1 - r ^ 2) ^ (μ - 1)‖
          ≤ ∫ r in Set.Ioc (-1 : ℝ) 1, ‖h (arg u r) * (1 - r ^ 2) ^ (μ - 1)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ r in Set.Ioc (-1 : ℝ) 1, |h (arg u r)| * (1 - r ^ 2) ^ (μ - 1) :=
            setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)]
    · rw [show Jof h u = 0 from by
          dsimp only [Jof]; rw [intervalIntegral.integral_undef hint, mul_zero], abs_zero]
      exact mul_nonneg hc_pos.le (intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1)
        fun r hr ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))
  have hJh_int : Integrable (Jof h) (UnitBallJacobi.ballJacobiMeasure d μ) :=
    hJ_abs_int.mono (hJ_sm h hh_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ by
      have hpt_u := hpt u
      dsimp only [habs_fn] at hpt_u
      change |Jof h u| ≤ ‖Jof (fun t ↦ |h t|) u‖
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (abs_nonneg _) hpt_u)]
      exact hpt_u)
  exact ⟨hJh_int, (integral_mono hJh_int.abs hJ_abs_int hpt).trans_eq hJ_abs_eq⟩

private lemma zonal_enorm_lintegral_le {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 ≤ μ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.closedBall 0 1) {h : ℝ → ℝ}
    (hh_meas : Measurable h)
    (hh_int : Integrable h (scaledJacobiMeasure (μ + ((d : ℝ) - 1) / 2))) :
    ∫⁻ u, ‖(if μ = 0 then
        (h (⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2)) +
          h (⟪u, v⟫ - Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2))) / 2
      else Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ r in (-1 : ℝ)..1,
        h (⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) * r) *
          (1 - r ^ 2) ^ (μ - 1))‖ₑ ∂(UnitBallJacobi.ballJacobiMeasure d μ) ≤
      ∫⁻ w, ‖h w‖ₑ ∂(scaledJacobiMeasure (μ + ((d : ℝ) - 1) / 2)) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp only [zero_add, ite_true]
    let φp : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ ⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2)
    let φm : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ ⟪u, v⟫ - Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2)
    have hφp : Measurable φp := by fun_prop
    have hφm : Measurable φm := by fun_prop
    let gp : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u ↦ ‖h (φp u)‖ₑ
    let gm : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u ↦ ‖h (φm u)‖ₑ
    have hpm : Measurable gp := (hh_meas.comp hφp).eNorm
    have hmm : Measurable gm := (hh_meas.comp hφm).eNorm
    have hpt (u) : ‖(h (φp u) + h (φm u)) / 2‖ₑ ≤ (1 / 2 : ℝ≥0∞) * (gp u + gm u) := by
      dsimp only [gp, gm]
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      have hdiv : |(h (φp u) + h (φm u)) / 2| ≤ (1 / 2 : ℝ) * (|h (φp u)| + |h (φm u)|) := by
        rw [abs_div, abs_two]; linarith [abs_add_le (h (φp u)) (h (φm u))]
      refine (ENNReal.ofReal_le_ofReal hdiv).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
    calc ∫⁻ u, ‖(h (φp u) + h (φm u)) / 2‖ₑ ∂(UnitBallJacobi.ballJacobiMeasure d 0)
        ≤ ∫⁻ u, (1 / 2 : ℝ≥0∞) * (gp u + gm u) ∂(UnitBallJacobi.ballJacobiMeasure d 0) :=
          lintegral_mono hpt
      _ = (1 / 2 : ℝ≥0∞) * ((∫⁻ u, gp u ∂(UnitBallJacobi.ballJacobiMeasure d 0)) +
            ∫⁻ u, gm u ∂(UnitBallJacobi.ballJacobiMeasure d 0)) := by
          change ∫⁻ u, (1 / 2 : ℝ≥0∞) * (gp + gm) u ∂(UnitBallJacobi.ballJacobiMeasure d 0) = _
          rw [lintegral_const_mul _ (hpm.add hmm)]
          simp only [Pi.add_apply]
          rw [lintegral_add_left hpm]
      _ = ∫⁻ w, ‖h w‖ₑ
            ∂((1 / 2 : ℝ≥0∞) • (Measure.map φp (UnitBallJacobi.ballJacobiMeasure d 0) +
              Measure.map φm (UnitBallJacobi.ballJacobiMeasure d 0))) := by
          rw [lintegral_smul_measure, lintegral_add_measure,
            lintegral_map hh_meas.eNorm hφp, lintegral_map hh_meas.eNorm hφm, smul_eq_mul]
      _ = ∫⁻ w, ‖h w‖ₑ ∂(scaledJacobiMeasure (((d : ℝ) - 1) / 2)) := by
          rw [midpoint_map_ballJacobiMeasure_zero hd hv]
  · simp only [hμ_pos.ne', ite_false]
    obtain ⟨hJ_int, hJ_le⟩ := zonal_pos_integrable_and_le hμ_pos hv hh_meas hh_int
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hJ_int,
      ← ofReal_integral_norm_eq_lintegral_eNorm hh_int]
    simpa [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hJ_le

private lemma solidXi0_paraboloidSolidClamp {d : ℕ} (p : paraboloidSolid d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.closedBall 0 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (paraboloidSolidClamp d u s).1.2 = s ∧
      ∀ r : ℝ, solidXi0 d p (paraboloidSolidClamp d u s) r =
        ⟪u, solidScaledPoint d p⟫ +
          Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) * r := by
  have hΦeq := paraboloidSolidClamp_of_mem d hu ⟨hs.1.le, hs.2.le⟩
  have hsnd : (paraboloidSolidClamp d u s).1.2 = s :=
    (congrArg (fun x : paraboloidSolid d ↦ x.1.2) hΦeq).trans
      ((congrArg Prod.snd (coe_paraboloidSolidMk d u hu s _)).trans (by simp))
  have hsp : solidScaledPoint d (paraboloidSolidClamp d u s) = u := by
    rw [hΦeq]; exact solidScaledPoint_paraboloidSolidMk d u hu ⟨hs.1.le, hs.2.le⟩ hs.1
  refine ⟨hsnd, fun r ↦ ?_⟩
  rw [solidXi0_apply, hsp, real_inner_comm (solidScaledPoint d p) u]; ring

private lemma solidTransOp_l1_of_slice_bound {d : ℕ} {β γ μ C : ℝ}
    (hγ : -1 < γ) (hμ : -1 / 2 < μ) (hC_pos : 0 < C)
    (hbm : -1 / 2 < β + μ + ((d : ℝ) - 1) / 2)
    (p : paraboloidSolid d) {H : ℝ × ℝ → ℝ} (hH_meas : Measurable H)
    (hH_int : Integrable H (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)))
    (hslice : ∀ᵐ s ∂(solidBetaMeasure (β + μ + ((d : ℝ) - 1) / 2) γ),
      ∫⁻ u, ‖solidTransOp d β γ μ (fun _ ↦ H) p (paraboloidSolidClamp d u s)‖ₑ
          ∂(UnitBallJacobi.ballJacobiMeasure d μ) ≤
        ENNReal.ofReal C *
          ∫⁻ y, ‖H (Real.sqrt s * y, s)‖ₑ
            ∂(scaledJacobiMeasure (β + μ + ((d : ℝ) - 1) / 2))) :
    Integrable (fun q ↦ solidTransOp d β γ μ (fun _ ↦ H) p q)
        (paraboloidSolidMeasure d β γ μ) ∧
      ∫ q, |solidTransOp d β γ μ (fun _ ↦ H) p q| ∂(paraboloidSolidMeasure d β γ μ) ≤
        C * ∫ z, |H z| ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) := by
  let b : ℝ := β + μ + ((d : ℝ) - 1) / 2
  have hb1 : -1 < b := by dsimp only [b]; linarith
  have : IsProbabilityMeasure (solidBetaMeasure b γ) :=
    isProbabilityMeasure_solidBetaMeasure hb1 hγ
  have : IsProbabilityMeasure (UnitBallJacobi.ballJacobiMeasure d μ) :=
    UnitBallJacobi.isProbabilityMeasure_ballJacobiMeasure d hμ
  have : IsProbabilityMeasure (scaledJacobiMeasure b) :=
    isProbabilityMeasure_scaledJacobiMeasure hbm
  have hmp := measurePreserving_parabolicPolar hγ hbm
  let T : paraboloidSolid d → ℝ := fun q ↦ solidTransOp d β γ μ (fun _ ↦ H) p q
  have hH2 : Measurable (Function.uncurry fun (_ : ℝ × ℝ) ↦ H) := hH_meas.comp measurable_snd
  have hT_sm : StronglyMeasurable T :=
    (stronglyMeasurable_uncurry_solidTransOp d β γ μ hH2).comp_measurable
      (measurable_const.prodMk measurable_id)
  let Φc : EuclideanSpace ℝ (Fin d) × ℝ → paraboloidSolid d :=
    fun ys ↦ paraboloidSolidClamp d ys.1 ys.2
  have hΦc_meas : Measurable Φc := (continuous_paraboloidSolidClamp d).measurable
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun st ↦ (Real.sqrt st.1 * st.2, st.1)
  have hT_lint : ∫⁻ q, ‖T q‖ₑ ∂(paraboloidSolidMeasure d β γ μ) ≤
      ENNReal.ofReal C * ∫⁻ z, ‖H z‖ₑ ∂(ParabolicBiangle.parabolicMeasure γ b) := by
    have hm_eq : paraboloidSolidMeasure d β γ μ =
        Measure.map Φc ((UnitBallJacobi.ballJacobiMeasure d μ).prod (solidBetaMeasure b γ)) := by
      rw [paraboloidSolidMeasure_def, solidBetaMeasure_def]
    rw [hm_eq, lintegral_map hT_sm.measurable.eNorm hΦc_meas,
      lintegral_prod_symm (fun a ↦ ‖T (Φc a)‖ₑ) (hT_sm.measurable.eNorm.comp hΦc_meas).aemeasurable]
    calc ∫⁻ s, ∫⁻ u, ‖T (Φc (u, s))‖ₑ
            ∂(UnitBallJacobi.ballJacobiMeasure d μ) ∂(solidBetaMeasure b γ)
        ≤ ∫⁻ s, ENNReal.ofReal C *
            ∫⁻ y, ‖H (Ψ (s, y))‖ₑ ∂(scaledJacobiMeasure b) ∂(solidBetaMeasure b γ) :=
          lintegral_mono_ae hslice
      _ = ENNReal.ofReal C *
            ∫⁻ s, ∫⁻ y, ‖H (Ψ (s, y))‖ₑ ∂(scaledJacobiMeasure b) ∂(solidBetaMeasure b γ) :=
          lintegral_const_mul _ ((hH_meas.comp hmp.measurable).eNorm.lintegral_prod_right')
      _ = ENNReal.ofReal C *
            ∫⁻ st : ℝ × ℝ, ‖H (Ψ st)‖ₑ ∂((solidBetaMeasure b γ).prod (scaledJacobiMeasure b)) :=
          congrArg _ (lintegral_prod _ (hH_meas.comp hmp.measurable).eNorm.aemeasurable).symm
      _ = ENNReal.ofReal C * ∫⁻ z, ‖H z‖ₑ ∂(ParabolicBiangle.parabolicMeasure γ b) := by
          have hl := lintegral_map (μ := (solidBetaMeasure b γ).prod (scaledJacobiMeasure b))
            hH_meas.eNorm hmp.measurable
          rw [hmp.map_eq] at hl
          exact congrArg (ENNReal.ofReal C * ·) hl.symm
  have hT_int : Integrable T (paraboloidSolidMeasure d β γ μ) :=
    ⟨hT_sm.aestronglyMeasurable,
      lt_of_le_of_lt hT_lint (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH_int.2)⟩
  refine ⟨hT_int, ?_⟩
  have h1 : ENNReal.ofReal (∫ q, |T q| ∂(paraboloidSolidMeasure d β γ μ)) =
      ∫⁻ q, ‖T q‖ₑ ∂(paraboloidSolidMeasure d β γ μ) := by
    simpa [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hT_int
  have h2 : ENNReal.ofReal (∫ z, |H z| ∂(ParabolicBiangle.parabolicMeasure γ b)) =
      ∫⁻ z, ‖H z‖ₑ ∂(ParabolicBiangle.parabolicMeasure γ b) := by
    simpa [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hH_int
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (integral_nonneg fun _ ↦ abs_nonneg _)),
    h1, ENNReal.ofReal_mul hC_pos.le, h2]
  exact hT_lint

private lemma solidTransOp_zero_l1_le_of_measurable {d : ℕ} (hd : 2 ≤ d) {γ μ : ℝ} (hγ : -1 < γ)
    (hμ : 0 ≤ μ) (p : paraboloidSolid d) {H : ℝ × ℝ → ℝ} (hH_meas : Measurable H)
    (hH_int : Integrable H (ParabolicBiangle.parabolicMeasure γ (μ + ((d : ℝ) - 1) / 2))) :
    Integrable (fun q ↦ solidTransOp d 0 γ μ (fun _ ↦ H) p q) (paraboloidSolidMeasure d 0 γ μ) ∧
      ∫ q, |solidTransOp d 0 γ μ (fun _ ↦ H) p q| ∂(paraboloidSolidMeasure d 0 γ μ) ≤
        ∫ z, |H z| ∂(ParabolicBiangle.parabolicMeasure γ (μ + ((d : ℝ) - 1) / 2)) := by
  let lam : ℝ := μ + ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : -1 / 2 < lam := by dsimp only [lam]; linarith
  have : IsProbabilityMeasure (solidBetaMeasure lam γ) :=
    isProbabilityMeasure_solidBetaMeasure (by dsimp only [lam]; linarith) hγ
  have : IsProbabilityMeasure (scaledJacobiMeasure lam) :=
    isProbabilityMeasure_scaledJacobiMeasure hlam
  have hH_prod := (measurePreserving_parabolicPolar hγ hlam).integrable_comp_of_integrable hH_int
  have hslice : ∀ᵐ s ∂(solidBetaMeasure (0 + lam) γ),
      ∫⁻ u, ‖solidTransOp d 0 γ μ (fun _ ↦ H) p (paraboloidSolidClamp d u s)‖ₑ
          ∂(UnitBallJacobi.ballJacobiMeasure d μ) ≤
        ENNReal.ofReal 1 * ∫⁻ w, ‖H (Real.sqrt s * w, s)‖ₑ ∂(scaledJacobiMeasure (0 + lam)) := by
    rw [zero_add]
    filter_upwards [ae_mem_Ioo_solidBetaMeasure lam γ, hH_prod.prod_right_ae] with s hs hs_int
    let hs_fn : ℝ → ℝ := fun w ↦ H (Real.sqrt s * w, s)
    have hhs_meas : Measurable hs_fn :=
      hH_meas.comp ((measurable_const.mul measurable_id).prodMk measurable_const)
    have hae_u : ∀ᵐ u ∂(UnitBallJacobi.ballJacobiMeasure d μ),
        solidTransOp d 0 γ μ (fun _ ↦ H) p (paraboloidSolidClamp d u s) =
        if μ = 0 then
          (hs_fn (⟪u, solidScaledPoint d p⟫ +
              Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2)) +
            hs_fn (⟪u, solidScaledPoint d p⟫ -
              Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2))) / 2
        else Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ r in (-1 : ℝ)..1,
          hs_fn (⟪u, solidScaledPoint d p⟫ +
              Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) * r) *
            (1 - r ^ 2) ^ (μ - 1) := by
      filter_upwards [ae_mem_closedBall_ballJacobiMeasure d μ] with u hu
      obtain ⟨hsnd, hxi⟩ := solidXi0_paraboloidSolidClamp p hu hs
      rcases eq_or_lt_of_le hμ with rfl | hμ_pos
      · simp only [ite_true, solidTransOp_zero_zero, hsnd, hxi, mul_one, mul_neg_one,
          ← sub_eq_add_neg]; rfl
      · simp only [hμ_pos.ne', ite_false, solidTransOp_zero_pos d γ hμ_pos.ne', hsnd, hxi]; rfl
    rw [lintegral_congr_ae (hae_u.mono fun _ h ↦ congrArg eNorm h), ENNReal.ofReal_one, one_mul]
    exact zonal_enorm_lintegral_le (by omega) hμ (solidScaledPoint_mem_closedBall d p)
      hhs_meas hs_int
  have hslice0 : ∀ᵐ s ∂(solidBetaMeasure (0 + μ + ((d : ℝ) - 1) / 2) γ),
      ∫⁻ u, ‖solidTransOp d 0 γ μ (fun _ ↦ H) p (paraboloidSolidClamp d u s)‖ₑ
          ∂(UnitBallJacobi.ballJacobiMeasure d μ) ≤
        ENNReal.ofReal 1 * ∫⁻ y, ‖H (Real.sqrt s * y, s)‖ₑ
          ∂(scaledJacobiMeasure (0 + μ + ((d : ℝ) - 1) / 2)) := by
    rwa [show (0 : ℝ) + μ + ((d : ℝ) - 1) / 2 = 0 + lam by dsimp only [lam]; ring]
  have hres := solidTransOp_l1_of_slice_bound hγ (by linarith) one_pos
    (by dsimp only [lam] at hlam; linarith) p hH_meas (by simpa only [zero_add] using hH_int)
    hslice0
  exact ⟨hres.1, by simpa only [zero_add, one_mul] using hres.2⟩

private lemma solidTransOp_pos_l1_bdd_of_measurable {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : -1 < γ) (hμ : 0 ≤ μ) :
    ∃ C > (0 : ℝ), ∀ (p : paraboloidSolid d) {H : ℝ × ℝ → ℝ}, Measurable H →
      Integrable H (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) →
      Integrable (fun q ↦ solidTransOp d β γ μ (fun _ ↦ H) p q)
          (paraboloidSolidMeasure d β γ μ) ∧
        ∫ q, |solidTransOp d β γ μ (fun _ ↦ H) p q| ∂(paraboloidSolidMeasure d β γ μ) ≤
          C * ∫ z, |H z| ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) := by
  let lam : ℝ := μ + ((d : ℝ) - 1) / 2
  let b : ℝ := β + μ + ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 ≤ lam := by dsimp only [lam]; linarith
  have hlam_gt : -1 / 2 < lam := by dsimp only [lam]; linarith
  have hb : -1 / 2 < b := by dsimp only [b]; linarith
  have : IsProbabilityMeasure (solidBetaMeasure b γ) :=
    isProbabilityMeasure_solidBetaMeasure (by dsimp only [b]; linarith) hγ
  have : IsProbabilityMeasure (scaledJacobiMeasure b) := isProbabilityMeasure_scaledJacobiMeasure hb
  have : IsProbabilityMeasure (scaledJacobiMeasure lam) :=
    isProbabilityMeasure_scaledJacobiMeasure hlam_gt
  let Cβ : ℝ := Polynomial.jacobiWeightNormConst lam (β - 1) * Polynomial.gegenbauerWeightConst β
  have hCβ_pos : 0 < Cβ := mul_pos
    (Polynomial.jacobiWeightNormConst_pos (by linarith) (by linarith))
    (Polynomial.gegenbauerWeightConst_pos (by linarith))
  let C : ℝ := Polynomial.gegenbauerWeightConst lam * Cβ *
    tripleIntegralBoundConst lam β / Polynomial.gegenbauerWeightConst b
  have hC_pos : 0 < C := div_pos (mul_pos (mul_pos (Polynomial.gegenbauerWeightConst_pos hlam_gt)
    hCβ_pos) (tripleIntegralBoundConst_pos hlam hβ)) (Polynomial.gegenbauerWeightConst_pos hb)
  refine ⟨C, hC_pos, fun p {H} hH_meas hH_int ↦ ?_⟩
  have hH_prod := (measurePreserving_parabolicPolar hγ hb).integrable_comp_of_integrable hH_int
  have hslice : ∀ᵐ s ∂(solidBetaMeasure b γ),
      ∫⁻ u, ‖solidTransOp d β γ μ (fun _ ↦ H) p (paraboloidSolidClamp d u s)‖ₑ
          ∂(UnitBallJacobi.ballJacobiMeasure d μ) ≤
        ENNReal.ofReal C * ∫⁻ y, ‖H (Real.sqrt s * y, s)‖ₑ ∂(scaledJacobiMeasure b) := by
    filter_upwards [ae_mem_Ioo_solidBetaMeasure b γ, hH_prod.prod_right_ae]
      with s hs hs_int
    let hs_fn : ℝ → ℝ := fun y ↦ H (Real.sqrt s * y, s)
    have hhs_int : Integrable hs_fn (scaledJacobiMeasure b) := hs_int
    have hhs_meas : Measurable hs_fn :=
      hH_meas.comp ((measurable_const.mul measurable_id).prodMk measurable_const)
    have hhs_on : IntegrableOn (fun y ↦ |hs_fn y| * (1 - y ^ 2) ^ (lam + β - 1 / 2))
        (Set.Ioo (-1 : ℝ) 1) volume := by
      simpa only [show lam + β - 1 / 2 = b - 1 / 2 by dsimp only [b, lam]; ring] using
        integrableOn_Ioo_of_integrable_scaledJacobiMeasure hb hhs_int
    let Is : ℝ → ℝ := fun w ↦ Cβ * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
      hs_fn ((1 - z₁) / 2 * w + (1 + z₁) / 2 * z₂) *
        (1 - z₁) ^ lam * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2)
    have hIs_sm : StronglyMeasurable Is := by
      refine StronglyMeasurable.const_mul ?_ _
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      let μI := volume.restrict (Set.Ioc (-1 : ℝ) 1)
      have hm_arg : Measurable fun q : (ℝ × ℝ) × ℝ ↦
          (1 - q.1.2) / 2 * q.1.1 + (1 + q.1.2) / 2 * q.2 := by fun_prop
      have h3 : StronglyMeasurable fun q : (ℝ × ℝ) × ℝ ↦
          hs_fn ((1 - q.1.2) / 2 * q.1.1 + (1 + q.1.2) / 2 * q.2) *
            (1 - q.1.2) ^ lam * (1 + q.1.2) ^ (β - 1) * (1 - q.2 ^ 2) ^ (β - 1 / 2) :=
        ((((hhs_meas.comp hm_arg).mul
          ((measurable_const.sub (measurable_snd.comp measurable_fst)).pow_const lam)).mul
          ((measurable_const.add (measurable_snd.comp measurable_fst)).pow_const (β - 1))).mul
          ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const (β - 1 / 2)))
          |>.stronglyMeasurable
      exact (h3.integral_prod_right' (ν := μI)).integral_prod_right' (ν := μI)
    have hIs_on : IntegrableOn (fun w ↦ |Is w| * (1 - w ^ 2) ^ (lam - 1 / 2))
        (Set.Ioo (-1 : ℝ) 1) volume := by
      refine ((integrableOn_outer_triple_convex_comb hlam hβ hhs_meas.aestronglyMeasurable
        hhs_on).const_mul Cβ).mono' (((continuous_abs.measurable.comp hIs_sm.measurable).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).aestronglyMeasurable)
        ?_
      filter_upwards [ae_integrableOn_inner_convex_comb hlam hβ hhs_meas.aestronglyMeasurable
        hhs_on, ae_restrict_mem measurableSet_Ioo] with w hw_in hw_mem
      have hw_rpow_nn : 0 ≤ (1 - w ^ 2) ^ (lam - 1 / 2) :=
        Real.rpow_nonneg (by nlinarith [hw_mem.1, hw_mem.2]) _
      have hrhs_pull : (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            |hs_fn ((1 - z₁) / 2 * w + (1 + z₁) / 2 * z₂)| *
              (1 - z₁) ^ lam * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2) *
              (1 - w ^ 2) ^ (lam - 1 / 2)) =
          (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            |hs_fn ((1 - z₁) / 2 * w + (1 + z₁) / 2 * z₂)| *
              (1 - z₁) ^ lam * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2)) *
            (1 - w ^ 2) ^ (lam - 1 / 2) := by
        simp_rw [intervalIntegral.integral_mul_const]
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hw_rpow_nn, hrhs_pull]
      dsimp only [Is]; rw [abs_mul, abs_of_pos hCβ_pos, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hw_rpow_nn) hCβ_pos.le
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hw_in
      let μI := volume.restrict (Set.Ioo (-1 : ℝ) 1)
      have hnorm_eq : (fun q : ℝ × ℝ ↦
          ‖hs_fn ((1 - q.1) / 2 * w + (1 + q.1) / 2 * q.2) *
            (1 - q.1) ^ lam * (1 + q.1) ^ (β - 1) * (1 - q.2 ^ 2) ^ (β - 1 / 2)‖) =ᵐ[μI.prod μI]
          fun q : ℝ × ℝ ↦
            |hs_fn ((1 - q.1) / 2 * w + (1 + q.1) / 2 * q.2)| *
              (1 - q.1) ^ lam * (1 + q.1) ^ (β - 1) * (1 - q.2 ^ 2) ^ (β - 1 / 2) :=
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))).mono
          fun q ⟨hq1, hq2⟩ ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (by linarith [hq1.2]) _),
              abs_of_nonneg (Real.rpow_nonneg (by linarith [hq1.1]) _),
              abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hq2.1, hq2.2]) _)]
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      rw [← integral_prod _ hw_in, ← Real.norm_eq_abs,
        ← integral_prod _ (hw_in.norm.congr hnorm_eq), ← integral_congr_ae hnorm_eq]
      exact norm_integral_le_integral_norm _
    have hIs_int : Integrable Is (scaledJacobiMeasure lam) :=
      integrable_scaledJacobiMeasure_of_integrableOn hlam_gt hIs_sm.aestronglyMeasurable hIs_on
    have hae_u : ∀ᵐ u ∂(UnitBallJacobi.ballJacobiMeasure d μ),
        solidTransOp d β γ μ (fun _ ↦ H) p (paraboloidSolidClamp d u s) =
        if μ = 0 then
          (Is (⟪u, solidScaledPoint d p⟫ +
              Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2)) +
            Is (⟪u, solidScaledPoint d p⟫ -
              Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2))) / 2
        else Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ r in (-1 : ℝ)..1,
          Is (⟪u, solidScaledPoint d p⟫ +
              Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) * r) *
            (1 - r ^ 2) ^ (μ - 1) := by
      filter_upwards [ae_mem_closedBall_ballJacobiMeasure d μ] with u hu
      obtain ⟨hsnd, hxi0⟩ := solidXi0_paraboloidSolidClamp p hu hs
      rcases eq_or_lt_of_le hμ with rfl | hμ_pos
      · simp only [ite_true, solidTransOp_pos_zero d hβ.ne' γ, hsnd]
        dsimp only [Is, Cβ, hs_fn, lam]; rw [zero_add]
        simp only [solidXi_apply, hxi0, mul_one, mul_neg_one, ← sub_eq_add_neg]; ring
      · simp only [hμ_pos.ne', ite_false, solidTransOp_pos_pos d hβ.ne' γ hμ_pos.ne', hsnd]
        dsimp only [Is, Cβ, hs_fn, lam]
        rw [mul_comm (Polynomial.jacobiWeightNormConst _ _ * _)
            (Polynomial.gegenbauerWeightConst _),
          mul_assoc (Polynomial.gegenbauerWeightConst _)]
        congr 1; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        have hpull : (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            H (Real.sqrt s * solidXi d p (paraboloidSolidClamp d u s) z₁ z₂ r, s) *
              (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2) * (1 - r ^ 2) ^ (μ - 1)) =
            (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
              H (Real.sqrt s * ((1 - z₁) / 2 * (⟪u, solidScaledPoint d p⟫ +
                  Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) * r) +
                (1 + z₁) / 2 * z₂), s) *
                (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
                (1 - z₂ ^ 2) ^ (β - 1 / 2)) * (1 - r ^ 2) ^ (μ - 1) := by
          rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun z₁ _ ↦ ?_
          rw [← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun z₂ _ ↦ by rw [solidXi_apply, hxi0]
        rw [mul_assoc (Polynomial.jacobiWeightNormConst _ _ * _) _ _, ← hpull]
    have hIs_lint : ∫⁻ w, ‖Is w‖ₑ ∂(scaledJacobiMeasure lam) ≤
        ENNReal.ofReal C * ∫⁻ y, ‖hs_fn y‖ₑ ∂(scaledJacobiMeasure b) := by
      have hreal : ∫ w, |Is w| ∂(scaledJacobiMeasure lam) ≤
          C * ∫ y, |hs_fn y| ∂(scaledJacobiMeasure b) := by
        rw [integral_scaledJacobiMeasure hlam_gt, integral_scaledJacobiMeasure hb]
        have hinner_abs := abs_inner_triple_integral_convex_comb_le hlam hβ
          hhs_meas.aestronglyMeasurable hhs_on
        have hL_eq : Polynomial.gegenbauerWeightConst lam *
            ∫ w in (-1 : ℝ)..1, |Is w| * (1 - w ^ 2) ^ (lam - 1 / 2) =
            Polynomial.gegenbauerWeightConst lam * Cβ *
              ∫ w in (-1 : ℝ)..1,
                |∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
                  hs_fn ((1 - z₁) / 2 * w + (1 + z₁) / 2 * z₂) *
                    (1 - z₁) ^ lam * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2)| *
                  (1 - w ^ 2) ^ (lam - 1 / 2) := by
          rw [mul_assoc (Polynomial.gegenbauerWeightConst lam)]; congr 1
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun w _ ↦ ?_
          dsimp only [Is]; rw [abs_mul, abs_of_pos hCβ_pos]; ring
        rw [hL_eq]
        calc Polynomial.gegenbauerWeightConst lam * Cβ * _
            ≤ Polynomial.gegenbauerWeightConst lam * Cβ *
                (tripleIntegralBoundConst lam β *
                  ∫ y in (-1 : ℝ)..1, |hs_fn y| * (1 - y ^ 2) ^ (lam + β - 1 / 2)) :=
              mul_le_mul_of_nonneg_left hinner_abs (mul_nonneg
                (Polynomial.gegenbauerWeightConst_pos hlam_gt).le hCβ_pos.le)
          _ = C * (Polynomial.gegenbauerWeightConst b *
                ∫ y in (-1 : ℝ)..1, |hs_fn y| * (1 - y ^ 2) ^ (b - 1 / 2)) := by
              have hgb_ne := (Polynomial.gegenbauerWeightConst_pos hb).ne'
              rw [show lam + β - 1 / 2 = b - 1 / 2 by dsimp only [b, lam]; ring]
              dsimp only [C]; field_simp [hgb_ne]
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hIs_int,
        ← ofReal_integral_norm_eq_lintegral_eNorm hhs_int, ← ENNReal.ofReal_mul hC_pos.le]
      simpa [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hreal
    rw [lintegral_congr_ae (hae_u.mono fun _ h ↦ congrArg eNorm h)]
    exact (zonal_enorm_lintegral_le (by omega) hμ (solidScaledPoint_mem_closedBall d p)
      hIs_sm.measurable hIs_int).trans hIs_lint
  exact solidTransOp_l1_of_slice_bound hγ (by linarith) hC_pos hb p hH_meas hH_int hslice

private lemma ae_notMem_of_ind_eq_zero {α : Type*} [MeasurableSpace α]
    {σ : Measure α} {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) {F : α → ℝ × ℝ}
    (hF : Measurable F) {w : α → ℝ} (hw_int : Integrable w σ) (hw_pos : ∀ᵐ x ∂σ, 0 < w x)
    (h0 : ∫ x, N.indicator (fun _ ↦ (1 : ℝ)) (F x) * w x ∂σ = 0) :
    ∀ᵐ x ∂σ, F x ∉ N := by
  let indN : ℝ × ℝ → ℝ := N.indicator (fun _ ↦ (1 : ℝ))
  have hF_int : Integrable (fun x ↦ indN (F x) * w x) σ :=
    hw_int.mono' (((measurable_const.indicator hN).comp hF).aestronglyMeasurable.mul
      hw_int.aestronglyMeasurable) (hw_pos.mono fun x hx ↦ by
      have hle : indN (F x) ≤ 1 := by dsimp [indN]; by_cases hm : F x ∈ N <;> simp [hm]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
        abs_of_nonneg hx.le]
      exact mul_le_of_le_one_left hx.le hle)
  have hF_nn : 0 ≤ᵐ[σ] fun x ↦ indN (F x) * w x :=
    hw_pos.mono fun _ hx ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hx.le
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hF_nn hF_int).mp h0, hw_pos]
    with x hx0 hwx hmem
  dsimp only [Pi.zero_apply, indN] at hx0
  rw [Set.indicator_of_mem hmem, one_mul] at hx0; exact hwx.ne' hx0

private lemma double_jacobi_ind_eq {a β : ℝ} (ha : -1 < a) (hβ : 0 < β)
    {G G' : ℝ × ℝ → ℝ} {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) (hGG' : ∀ z, z ∉ N → G z = G' z)
    {F : ℝ → ℝ → ℝ × ℝ} (hF : Measurable (Function.uncurry F))
    (h0 : ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1, N.indicator (fun _ ↦ (1 : ℝ)) (F z₁ z₂) *
        (1 - z₁) ^ a * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2) = 0) :
    ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1, G (F z₁ z₂) *
        (1 - z₁) ^ a * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2) =
      ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1, G' (F z₁ z₂) *
        (1 - z₁) ^ a * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2) := by
  let μI := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  let w₂ : ℝ → ℝ → ℝ := fun z₁ z₂ ↦
    (1 - z₁) ^ a * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2)
  have hw₂_int : Integrable (Function.uncurry w₂) (μI.prod μI) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      (intervalIntegrable_jacobiWeight_rpow ha (by linarith))).mul_prod
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (intervalIntegrable_one_sub_sq_rpow (by linarith)))
  have hw₂_pos : ∀ᵐ z ∂(μI.prod μI), 0 < w₂ z.1 z.2 :=
    ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))).mono
      fun z ⟨hz1, hz2⟩ ↦ by
        have : 0 < 1 - z.1 := by linarith [hz1.2]
        have : 0 < 1 + z.1 := by linarith [hz1.1]
        have : 0 < 1 - z.2 ^ 2 := by nlinarith [hz2.1, hz2.2]
        dsimp only [w₂]; positivity
  have hF_int : Integrable (fun z : ℝ × ℝ ↦
      N.indicator (fun _ ↦ (1 : ℝ)) (F z.1 z.2) * w₂ z.1 z.2) (μI.prod μI) :=
    hw₂_int.mono' (((measurable_const.indicator hN).comp hF).aestronglyMeasurable.mul
      hw₂_int.aestronglyMeasurable) (hw₂_pos.mono fun z hz ↦ by
      have hle : N.indicator (fun _ ↦ (1 : ℝ)) (F z.1 z.2) ≤ 1 := by
        by_cases hm : F z.1 z.2 ∈ N <;> simp [hm]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), abs_of_nonneg hz.le]
      exact mul_le_of_le_one_left hz.le hle)
  have hprod0 : ∫ z : ℝ × ℝ, N.indicator (fun _ ↦ (1 : ℝ)) (F z.1 z.2) * w₂ z.1 z.2
      ∂(μI.prod μI) = 0 := by
    rw [integral_prod _ hF_int]
    simpa only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, w₂, mul_assoc] using h0
  have h_slice := Measure.ae_ae_of_ae_prod (ae_notMem_of_ind_eq_zero hN hF hw₂_int hw₂_pos hprod0)
  dsimp only [μI] at h_slice
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_slice
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h_slice] with z₁ hz₁ hm₁
  have hz₁' : ∀ᵐ z₂ ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)), F z₁ z₂ ∉ N := hz₁ hm₁
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hz₁'] with z₂ hz₂ hm₂
  rw [hGG' _ (hz₂ hm₂)]

private lemma ae_solidTransOp_eq_of_ind_eq_zero {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (p q : paraboloidSolid d) {G G' : ℝ × ℝ → ℝ}
    {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) (hGG' : ∀ z, z ∉ N → G z = G' z)
    (h0 : solidTransOp d β γ μ (fun _ ↦ N.indicator (fun _ ↦ (1 : ℝ))) p q = 0) :
    solidTransOp d β γ μ (fun _ ↦ G) p q = solidTransOp d β γ μ (fun _ ↦ G') p q := by
  let indN : ℝ × ℝ → ℝ := N.indicator (fun _ ↦ (1 : ℝ))
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let μI : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hw_rpow {α : ℝ} (hα : -1 < α) : Integrable (fun r : ℝ ↦ (1 - r ^ 2) ^ α) μI :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      (intervalIntegrable_one_sub_sq_rpow hα)
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos <;> rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp only [solidTransOp_zero_zero] at h0 ⊢
    have hnn (u) : 0 ≤ indN (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hn (u) (hu : indN (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) = 0) :
        (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) ∉ N := fun hm ↦ by
      dsimp only [indN] at hu; rw [Set.indicator_of_mem hm] at hu; norm_num at hu
    rw [hGG' _ (hn 1 (by linarith [hnn 1, hnn (-1)])),
      hGG' _ (hn (-1) (by linarith [hnn 1, hnn (-1)]))]
  · simp only [solidTransOp_zero_pos d γ hμ_pos.ne'] at h0 ⊢
    have hc_pos := Polynomial.gegenbauerWeightConst_pos (lam := μ - 1 / 2) (by linarith)
    have hF : Measurable fun u : ℝ ↦ (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) := by
      simp only [solidXi0_apply]; fun_prop
    have hw_pos : ∀ᵐ u ∂μI, 0 < (1 - u ^ 2) ^ (μ - 1) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
        Real.rpow_pos_of_pos (by nlinarith [hu.1, hu.2]) _
    have hint0 : ∫ u in Set.Ioo (-1 : ℝ) 1,
        indN (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) * (1 - u ^ 2) ^ (μ - 1) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      exact (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
    have hae := ae_notMem_of_ind_eq_zero hN hF (hw_rpow (α := μ - 1) (by linarith)) hw_pos hint0
    dsimp only [μI] at hae; rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with u hu hm
    rw [hGG' _ (hu hm)]
  · simp only [solidTransOp_pos_zero d hβ_pos.ne' γ] at h0 ⊢
    have hCβ_pos : 0 < Polynomial.jacobiWeightNormConst (((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β := mul_pos
      (Polynomial.jacobiWeightNormConst_pos (by linarith) (by linarith))
      (Polynomial.gegenbauerWeightConst_pos (by linarith))
    have hmul0 : Polynomial.jacobiWeightNormConst (((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β *
        ((∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            indN (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ 1, q.1.2) *
              (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2)) +
          (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            indN (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ (-1), q.1.2) *
              (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2))) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (by norm_num)
    have hsum0 := (mul_eq_zero.mp hmul0).resolve_left hCβ_pos.ne'
    have hbr_nn (u : ℝ) : 0 ≤ ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        indN (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
          (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2) :=
      intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun z₁ hz1 ↦
        intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun z₂ hz2 ↦
          mul_nonneg (mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Real.rpow_nonneg (by linarith [hz1.2]) _))
            (Real.rpow_nonneg (by linarith [hz1.1]) _))
            (Real.rpow_nonneg (by nlinarith [hz2.1, hz2.2]) _)
    have hm_u (u : ℝ) : Measurable (Function.uncurry fun z₁ z₂ ↦
        (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2)) := by
      simp only [solidXi_apply, solidXi0_apply]; fun_prop
    rw [double_jacobi_ind_eq (by linarith) hβ_pos hN hGG' (hm_u 1)
        (by linarith [hbr_nn 1, hbr_nn (-1)]),
      double_jacobi_ind_eq (by linarith) hβ_pos hN hGG' (hm_u (-1))
        (by linarith [hbr_nn 1, hbr_nn (-1)])]
  · simp only [solidTransOp_pos_pos d hβ_pos.ne' γ hμ_pos.ne'] at h0 ⊢
    have hC3_pos : 0 < Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β * Polynomial.gegenbauerWeightConst (μ - 1 / 2) :=
      mul_pos (mul_pos (Polynomial.jacobiWeightNormConst_pos (by linarith) (by linarith))
        (Polynomial.gegenbauerWeightConst_pos (by linarith)))
        (Polynomial.gegenbauerWeightConst_pos (by linarith))
    let w₂ : ℝ → ℝ → ℝ := fun z₁ z₂ ↦
      (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2)
    have hw₂_int : Integrable (Function.uncurry w₂) (μI.prod μI) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (intervalIntegrable_jacobiWeight_rpow (by linarith) (by linarith))).mul_prod
        (hw_rpow (α := β - 1 / 2) (by linarith))
    have hw₂_pos : ∀ᵐ z ∂(μI.prod μI), 0 < w₂ z.1 z.2 :=
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))).mono
        fun z ⟨hz1, hz2⟩ ↦ by
          have : 0 < 1 - z.1 := by linarith [hz1.2]
          have : 0 < 1 + z.1 := by linarith [hz1.1]
          have : 0 < 1 - z.2 ^ 2 := by nlinarith [hz2.1, hz2.2]
          dsimp only [w₂]; positivity
    let w₃ : ℝ × ℝ × ℝ → ℝ := fun x ↦ (1 - x.1 ^ 2) ^ (μ - 1) * w₂ x.2.1 x.2.2
    have hw₃_int : Integrable w₃ (μI.prod (μI.prod μI)) :=
      (hw_rpow (α := μ - 1) (by linarith)).mul_prod hw₂_int
    have hw₃_pos : ∀ᵐ x ∂(μI.prod (μI.prod μI)), 0 < w₃ x :=
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
        (Measure.quasiMeasurePreserving_snd.ae hw₂_pos)).mono fun _ ⟨hx1, hx2⟩ ↦
        mul_pos (Real.rpow_pos_of_pos (by nlinarith [hx1.1, hx1.2]) _) hx2
    have hΦ : Measurable fun x : ℝ × ℝ × ℝ ↦
        (Real.sqrt q.1.2 * solidXi d p q x.2.1 x.2.2 x.1, q.1.2) := by
      simp only [solidXi_apply, solidXi0_apply]; fun_prop
    have hF_int : Integrable (fun x ↦ indN (Real.sqrt q.1.2 * solidXi d p q x.2.1 x.2.2 x.1,
        q.1.2) * w₃ x) (μI.prod (μI.prod μI)) := hw₃_int.mono'
      (((measurable_const.indicator hN).comp hΦ).aestronglyMeasurable.mul
        hw₃_int.aestronglyMeasurable) (hw₃_pos.mono fun x hx ↦ by
        have hle : indN (Real.sqrt q.1.2 * solidXi d p q x.2.1 x.2.2 x.1, q.1.2) ≤ 1 := by
          dsimp only [indN]
          exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), abs_of_nonneg hx.le]
        exact mul_le_of_le_one_left hx.le hle)
    have hprod0 : ∫ x, indN (Real.sqrt q.1.2 * solidXi d p q x.2.1 x.2.2 x.1, q.1.2) * w₃ x
        ∂(μI.prod (μI.prod μI)) = 0 := by
      rw [integral_prod _ hF_int]
      have h2 : ∀ᵐ u ∂μI, (∫ yz : ℝ × ℝ,
            indN (Real.sqrt q.1.2 * solidXi d p q yz.1 yz.2 u, q.1.2) * w₃ (u, yz)
            ∂(μI.prod μI)) =
          ∫ z₁ in Set.Ioo (-1 : ℝ) 1, ∫ z₂ in Set.Ioo (-1 : ℝ) 1,
            indN (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
              w₂ z₁ z₂ * (1 - u ^ 2) ^ (μ - 1) :=
        hF_int.prod_right_ae.mono fun u hu ↦ by
          rw [integral_prod _ hu]
          exact integral_congr_ae (ae_of_all _ fun z₁ ↦ integral_congr_ae (ae_of_all _ fun z₂ ↦ by
            dsimp only [w₃]; ring))
      rw [integral_congr_ae h2]
      simpa only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, indN, w₂, mul_assoc] using
        (mul_eq_zero.mp h0).resolve_left hC3_pos.ne'
    have h_slice := Measure.ae_ae_of_ae_prod (ae_notMem_of_ind_eq_zero hN hΦ hw₃_int hw₃_pos hprod0)
    dsimp only [μI] at h_slice
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_slice
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h_slice] with u hu hm_u
    have hu' := Measure.ae_ae_of_ae_prod (hu hm_u)
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hu'] with z₁ hz₁ hm₁
    have hz₁' : ∀ᵐ z₂ ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)),
        (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) ∉ N := hz₁ hm₁
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hz₁'] with z₂ hz₂ hm₂
    rw [hGG' _ (hz₂ hm₂)]

private lemma solidTransOp_l1_of_measurable_bound {d : ℕ} (hd : 2 ≤ d) {β γ μ C : ℝ}
    (hβ : 0 ≤ β) (hγ : -1 < γ) (hμ : 0 ≤ μ)
    (p : paraboloidSolid d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hg : Integrable (g (Real.sqrt p.1.2, p.1.2))
      (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)))
    (hbound : ∀ {H : ℝ × ℝ → ℝ}, Measurable H →
      Integrable H (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) →
      Integrable (fun q ↦ solidTransOp d β γ μ (fun _ ↦ H) p q)
          (paraboloidSolidMeasure d β γ μ) ∧
        ∫ q, |solidTransOp d β γ μ (fun _ ↦ H) p q| ∂(paraboloidSolidMeasure d β γ μ) ≤
          C * ∫ z, |H z| ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2))) :
    Integrable (fun q ↦ solidTransOp d β γ μ g p q) (paraboloidSolidMeasure d β γ μ) ∧
      ∫ q, |solidTransOp d β γ μ g p q| ∂(paraboloidSolidMeasure d β γ μ) ≤
        C * ∫ z, |g (Real.sqrt p.1.2, p.1.2) z|
          ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) := by
  let b : ℝ := β + μ + ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : IsProbabilityMeasure (ParabolicBiangle.parabolicMeasure γ b) :=
    ParabolicBiangle.isProbabilityMeasure_parabolicMeasure hγ (by dsimp only [b]; linarith)
  let G : ℝ × ℝ → ℝ := g (Real.sqrt p.1.2, p.1.2)
  let G' : ℝ × ℝ → ℝ := hg.aestronglyMeasurable.mk G
  have hG'_meas : Measurable G' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae_G : G =ᵐ[ParabolicBiangle.parabolicMeasure γ b] G' := hg.aestronglyMeasurable.ae_eq_mk
  let N : Set (ℝ × ℝ) := toMeasurable (ParabolicBiangle.parabolicMeasure γ b) {z | G z ≠ G' z}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_sub : {z | G z ≠ G' z} ⊆ N := subset_toMeasurable _ _
  have hN_null : ParabolicBiangle.parabolicMeasure γ b N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hae_G
  let indN : ℝ × ℝ → ℝ := N.indicator (fun _ ↦ (1 : ℝ))
  have hindN_zero : ∫ z, |indN z| ∂(ParabolicBiangle.parabolicMeasure γ b) = 0 := by
    have hcongr : (fun z ↦ |indN z|) = N.indicator (fun _ ↦ (1 : ℝ)) := by
      ext z; by_cases hz : z ∈ N <;> simp [indN, hz]
    rw [hcongr, integral_indicator hN_meas, setIntegral_const, smul_eq_mul,
      Measure.real_def, hN_null, ENNReal.toReal_zero, zero_mul]
  obtain ⟨hTN_int, hTN_le⟩ := hbound (measurable_const.indicator hN_meas)
    ((integrable_const (1 : ℝ)).indicator hN_meas)
  rw [hindN_zero, mul_zero] at hTN_le
  have hTN_ae0 : (fun q ↦ solidTransOp d β γ μ (fun _ ↦ indN) p q) =ᵐ[
      paraboloidSolidMeasure d β γ μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hTN_int.abs).mp (le_antisymm hTN_le (integral_nonneg fun _ ↦ abs_nonneg _)) |>.mono
      fun _ hq ↦ abs_eq_zero.mp hq
  have hae_T : (fun q ↦ solidTransOp d β γ μ g p q) =ᵐ[paraboloidSolidMeasure d β γ μ]
      fun q ↦ solidTransOp d β γ μ (fun _ ↦ G') p q := by
    filter_upwards [hTN_ae0] with q hq0
    rw [show solidTransOp d β γ μ g p q = solidTransOp d β γ μ (fun _ ↦ G) p q by
      simp only [solidTransOp_def, G]]
    exact ae_solidTransOp_eq_of_ind_eq_zero hd hβ γ hμ p q hN_meas
      (fun z hz ↦ by by_contra hne; exact hz (hN_sub hne)) hq0
  obtain ⟨hT'_int, hT'_le⟩ := hbound hG'_meas (hg.congr hae_G)
  refine ⟨hT'_int.congr hae_T.symm, ?_⟩
  rw [integral_congr_ae (hae_T.mono fun _ h ↦ congrArg abs h),
    integral_congr_ae (hae_G.mono fun _ h ↦ congrArg abs h)]
  exact hT'_le

/-- **Proposition 4.6 (`β = 0` sharp $L^1$ bound)** (`main.tex:1370-1390`): for `2 ≤ d`, `-1 < γ`,
`0 ≤ μ`, `p : paraboloidSolid d`, and `g` with `g (√p.2, p.2) ∈ L¹`, `solidTransOp d 0 γ μ g p`
is integrable and bounded in $L^1$ norm by `1` times the slice norm. -/
theorem solidTransOp_zero_l1_le {d : ℕ} (hd : 2 ≤ d) {γ μ : ℝ} (hγ : -1 < γ) (hμ : 0 ≤ μ)
    (p : paraboloidSolid d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hg : Integrable (g (Real.sqrt p.1.2, p.1.2))
      (ParabolicBiangle.parabolicMeasure γ (μ + ((d : ℝ) - 1) / 2))) :
    Integrable (fun q ↦ solidTransOp d 0 γ μ g p q) (paraboloidSolidMeasure d 0 γ μ) ∧
      ∫ q, |solidTransOp d 0 γ μ g p q| ∂(paraboloidSolidMeasure d 0 γ μ) ≤
        ∫ z, |g (Real.sqrt p.1.2, p.1.2) z|
          ∂(ParabolicBiangle.parabolicMeasure γ (μ + ((d : ℝ) - 1) / 2)) := by
  have hg' : Integrable (g (Real.sqrt p.1.2, p.1.2))
      (ParabolicBiangle.parabolicMeasure γ (0 + μ + ((d : ℝ) - 1) / 2)) := by
    simpa only [zero_add] using hg
  have hres := solidTransOp_l1_of_measurable_bound (C := 1) hd le_rfl hγ hμ p g hg'
    fun {H} hH_meas hH_int ↦ by
      have hH_int' : Integrable H (ParabolicBiangle.parabolicMeasure γ (μ + ((d : ℝ) - 1) / 2)) :=
        by simpa only [zero_add] using hH_int
      obtain ⟨h1, h2⟩ := solidTransOp_zero_l1_le_of_measurable hd hγ hμ p hH_meas hH_int'
      exact ⟨h1, by simpa only [zero_add, one_mul] using h2⟩
  exact ⟨hres.1, by simpa only [zero_add, one_mul] using hres.2⟩

/-- **Proposition 4.6** (`\label{eq:Tbg-bddVV}`, `main.tex:1349-1411`): uniform $L^1$ boundedness
of `solidTransOp d β γ μ` for `2 ≤ d`, `0 ≤ β`, `-1 < γ`, and `0 ≤ μ`, requiring only
`Integrable (g (Real.sqrt p.1.2, p.1.2))`. -/
theorem solidTransOp_l1_bdd {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ} (hβ : 0 ≤ β) (hγ : -1 < γ)
    (hμ : 0 ≤ μ) :
    ∃ C > (0 : ℝ), ∀ (p : paraboloidSolid d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      Integrable (g (Real.sqrt p.1.2, p.1.2))
        (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) →
      Integrable (fun q ↦ solidTransOp d β γ μ g p q) (paraboloidSolidMeasure d β γ μ) ∧
        ∫ q, |solidTransOp d β γ μ g p q| ∂(paraboloidSolidMeasure d β γ μ) ≤
          C * ∫ z, |g (Real.sqrt p.1.2, p.1.2) z|
            ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · refine ⟨1, one_pos, fun p g hg ↦ ?_⟩
    rw [zero_add] at hg ⊢
    obtain ⟨h1, h2⟩ := solidTransOp_zero_l1_le hd hγ hμ p g hg
    exact ⟨h1, by rw [one_mul]; exact h2⟩
  · obtain ⟨C, hC_pos, hC⟩ := solidTransOp_pos_l1_bdd_of_measurable hd hβ_pos hγ hμ
    refine ⟨C, hC_pos, fun p g hg ↦ solidTransOp_l1_of_measurable_bound hd hβ_pos.le hγ hμ
      p g hg fun {H} hH_meas hH_int ↦ hC p hH_meas hH_int⟩

/-- Raw-weight `(4.10)` form of Proposition 4.6 on `paraboloidSolid d`. -/
theorem solidTransOp_raw_l1_bdd {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ} (hβ : 0 ≤ β) (hγ : -1 < γ)
    (hμ : 0 ≤ μ) :
    ∃ C > (0 : ℝ), ∀ (p : paraboloidSolid d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      IntegrableOn (fun z ↦ g (Real.sqrt p.1.2, p.1.2) z *
          ParabolicBiangle.parabolicWeight γ (β + μ + ((d : ℝ) - 1) / 2) z)
        ParabolicBiangle.parabolicBiangle volume →
      ∫ q in paraboloidSolid d,
          Function.extend (Subtype.val : paraboloidSolid d → EuclideanSpace ℝ (Fin d) × ℝ)
            (fun r ↦ |solidTransOp d β γ μ g p r|) (fun _ ↦ 0) q *
            paraboloidSolidWeight β γ μ q ≤
        C * ∫ z in ParabolicBiangle.parabolicBiangle,
          |g (Real.sqrt p.1.2, p.1.2) z| *
            ParabolicBiangle.parabolicWeight γ (β + μ + ((d : ℝ) - 1) / 2) z := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := β + μ + ((d : ℝ) - 1) / 2
  have hb : -1 / 2 < b := by dsimp only [b]; linarith
  have hβμ : -(((d : ℝ) + 1) / 2) < β + μ := by linarith
  have hμ' : -1 / 2 < μ := by linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := solidTransOp_l1_bdd hd hβ hγ hμ
  have hsn_pos := paraboloidSolidNormConst_pos hβμ hγ hμ'
  have hpn_pos := ParabolicBiangle.parabolicNormConst_pos hγ hb
  refine ⟨C₀ * (ParabolicBiangle.parabolicNormConst γ b / paraboloidSolidNormConst d β γ μ),
    by positivity, fun p g hg_on ↦ ?_⟩
  have hg_meas : Integrable (g (Real.sqrt p.1.2, p.1.2))
      (ParabolicBiangle.parabolicMeasure γ b) := by
    rw [ParabolicBiangle.parabolicMeasure_def, integrable_withDensity_iff
      ((ParabolicBiangle.measurable_parabolicWeight γ b).const_mul _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← IntegrableOn]
    refine IntegrableOn.congr_fun (hg_on.const_mul (ParabolicBiangle.parabolicNormConst γ b))
      (fun z hz ↦ ?_) ParabolicBiangle.measurableSet_parabolicBiangle
    have hnn := mul_nonneg hpn_pos.le (ParabolicBiangle.parabolicWeight_nonneg γ b hz)
    simp only [ENNReal.toReal_ofReal hnn]; ring
  have hbound := (hC₀ p g hg_meas).2
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    Function.extend (Subtype.val : paraboloidSolid d → EuclideanSpace ℝ (Fin d) × ℝ)
      (fun r ↦ |solidTransOp d β γ μ g p r|) (fun _ ↦ 0)
  have hL : ∫ q : paraboloidSolid d, |solidTransOp d β γ μ g p q|
        ∂(paraboloidSolidMeasure d β γ μ) =
      paraboloidSolidNormConst d β γ μ *
        ∫ q in paraboloidSolid d, F q * paraboloidSolidWeight β γ μ q := by
    have hcongr : (fun q : paraboloidSolid d ↦ |solidTransOp d β γ μ g p q|) = fun q ↦ F q.1 :=
      funext fun q ↦
        (Subtype.coe_injective.extend_apply (fun r ↦ |solidTransOp d β γ μ g p r|)
          (fun _ ↦ 0) q).symm
    rw [hcongr, integral_paraboloidSolidMeasure_eq_setIntegral (by omega) hβμ hγ hμ' F]
  rw [hL, ParabolicBiangle.integral_parabolicMeasure_eq hγ hb, ← le_div_iff₀' hsn_pos] at hbound
  exact hbound.trans_eq (by ring)

end Papers.arxiv_2108_00247
