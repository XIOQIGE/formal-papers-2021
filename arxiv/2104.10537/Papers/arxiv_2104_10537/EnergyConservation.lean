module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Papers.arxiv_2104_10537.EnergyPotential
public import Papers.arxiv_2104_10537.MomentumConservation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Papers.arxiv_2104_10537.EntropyCondition

/-!
# Radon--Nikodym Kinetic Energy Law $dE = \frac{1}{2} u^2 \, dm$

This module completes the Radon--Nikodym kinetic energy identity for the 1D pressureless gas
dynamics initial-boundary value problem (`arXiv:2104.10537v1`, Lemma `` part (ii))
under standard Lean axioms. Starting from the Stieltjes variation decomposition of
`energyPotential`, it proves symmetric ball-ratio convergence to $\frac{1}{2} u^2$, establishes
the almost-everywhere Radon--Nikodym relation against `interiorMassMeasure`, derives the
set-integral and signed-measure `withDensityᵥ` representations on $(0, R]$, and proves the
distributional integration-by-parts identity
$\int \varphi \cdot \frac{1}{2} u^2 \, dm = -\int \varphi' E \, dx$ on $(0, \infty)$.

## Main declarations

- `tendsto_energy_mass_ball_ratio`, `rnDeriv_energyPos_sub_energyNeg_ae_eq`,
  `rightLim_energyPotential_sub_eq_setIntegral_half_sq_velocity`: symmetric ball-ratio derivative,
  a.e. difference of Radon--Nikodym derivatives, and the fundamental integral identity
  $E^+(b, t) - E^+(a, t) = \int_{(a, b]} \frac{1}{2} u(x, t)^2 \, dm(dx, t)$.
- `isFiniteMeasure_energyPos_restrict`, `isFiniteMeasure_energyNeg_restrict`,
  `energySignedMeasureOn`, `energySignedMeasureOn_def`, `energySignedMeasureOn_Ioc`,
  `integrable_half_sq_velocity_restrict_Ioc`, `energySignedMeasureOn_eq_withDensityᵥ`,
  `rnDeriv_energySignedMeasureOn_ae_eq_half_sq_velocity`: local signed Stieltjes energy measure
  on $(0, R]$, its exact `withDensityᵥ` representation, and $dE = \frac{1}{2} u^2 \, dm$ a.e.
- `integral_half_sq_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul`: $C^1_c((0, \infty))$
  integration by parts $\int \varphi(x) \cdot \frac{1}{2} u(x, t)^2 \, dm(dx, t) =
  -\int \varphi'(x) E(x, t) \, dx$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Lemma `` part (ii) (lines 928--1014): `tendsto_energy_mass_ball_ratio`,
    `rnDeriv_energyPos_sub_energyNeg_ae_eq`,
    `rightLim_energyPotential_sub_eq_setIntegral_half_sq_velocity`, `energySignedMeasureOn`,
    `rnDeriv_energySignedMeasureOn_ae_eq_half_sq_velocity`,
    `integral_half_sq_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Monotone Left-Limit, Stieltjes Integration-by-Parts, and Energy Squeeze Helpers -/

section LocalHelpers

private lemma tendsto_leftLim_nhdsLT_of_monotone {g : ℝ → ℝ} (hg : Monotone g) (x : ℝ) :
    Tendsto (Function.leftLim g) (𝓝[<] x) (𝓝 (Function.leftLim g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := (Metric.tendsto_nhds.mp (hg.tendsto_leftLim x)) ε hε
  obtain ⟨δ, hδ, hIoo⟩ := Metric.mem_nhdsWithin_iff.mp hlim
  set y := x - δ / 2
  have hyx : y < x := by dsimp only [y]; linarith
  have hy : dist (g y) (Function.leftLim g x) < ε := by
    refine hIoo ⟨?_, hyx⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : |y - x| = δ / 2 := by
      rw [show y - x = -(δ / 2) by dsimp only [y]; ring, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  filter_upwards [Ioo_mem_nhdsLT hyx] with z hz
  have h1 : g y ≤ Function.leftLim g z := hg.le_leftLim hz.1
  have h2 : Function.leftLim g z ≤ Function.leftLim g x :=
    (hg.leftLim_le le_rfl).trans (hg.le_leftLim hz.2)
  rw [Real.dist_eq] at hy ⊢
  rw [abs_lt] at hy ⊢
  exact ⟨by linarith, by linarith⟩

private lemma signedMeasure_ext_of_Ioc (μ₁ μ₂ ν₁ ν₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ a b : ℝ, a < b →
      (μ₁.toSignedMeasure - μ₂.toSignedMeasure) (Set.Ioc a b) =
        (ν₁.toSignedMeasure - ν₂.toSignedMeasure) (Set.Ioc a b)) :
    μ₁.toSignedMeasure - μ₂.toSignedMeasure = ν₁.toSignedMeasure - ν₂.toSignedMeasure := by
  have hmeas_eq : μ₁ + ν₂ = ν₁ + μ₂ := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    have hev := h a b hab
    simp only [Measure.toSignedMeasure_sub_apply measurableSet_Ioc, Measure.real_def] at hev
    have hreal : (μ₁ (Set.Ioc a b)).toReal + (ν₂ (Set.Ioc a b)).toReal =
        (ν₁ (Set.Ioc a b)).toReal + (μ₂ (Set.Ioc a b)).toReal := by linarith
    rw [FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
      ← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact hreal
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [Measure.toSignedMeasure_sub_apply hs, Measure.toSignedMeasure_sub_apply hs,
    Measure.real_def, Measure.real_def, Measure.real_def, Measure.real_def]
  have heq : μ₁ s + ν₂ s = ν₁ s + μ₂ s := by
    simpa only [FunLike.coe_add, Pi.add_apply] using DFunLike.congr_fun hmeas_eq s
  have heq_real : (μ₁ s + ν₂ s).toReal = (ν₁ s + μ₂ s).toReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at heq_real
  linarith

private lemma integral_stieltjes_restrict_Ioi_eq_neg_integral_deriv_mul (f : StieltjesFunction ℝ)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0) :
    (∫ x, φ x ∂(f.measure.restrict (Set.Ioi 0))) = -∫ x, deriv φ x * f x := by
  let μ := f.measure
  have hderiv_cont : Continuous (deriv φ) := hφ_diff.continuous_deriv_one
  have hsupp_deriv : tsupport (deriv φ) ⊆ tsupport φ := tsupport_deriv_subset
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hφ_supp.isCompact.isBounded
  set B := max 1 (R + 1)
  have hB_pos : (0 : ℝ) < B := by positivity
  have htsupp_Ioo : tsupport φ ⊆ Set.Ioo 0 B := fun x hx ↦ by
    have hball := hR_sub hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    exact ⟨hφ_pos hx, lt_of_le_of_lt ((le_abs_self x).trans hball)
      ((lt_add_one R).trans_le (le_max_right 1 (R + 1)))⟩
  have hφ_zero_out : ∀ x ∉ Set.Ioc (0 : ℝ) B, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ⟨(htsupp_Ioo hmem).1, (htsupp_Ioo hmem).2.le⟩
  have hdφ_zero_out : ∀ x ∉ Set.Ioc (0 : ℝ) B, deriv φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx ⟨(htsupp_Ioo (hsupp_deriv hmem)).1, (htsupp_Ioo (hsupp_deriv hmem)).2.le⟩
  have hφ_B : φ B = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ (htsupp_Ioo hmem).2.ne rfl
  have hμ_fin : IsFiniteMeasure (μ.restrict (Set.Ioc 0 B)) := ⟨by simp [μ]⟩
  have hvol_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) B)) := ⟨by simp⟩
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ C ≥ 0, ∀ y, |deriv φ y| ≤ C := by
    have hcomp_d : HasCompactSupport (deriv φ) :=
      HasCompactSupport.of_support_subset_isCompact hφ_supp
        ((subset_tsupport _).trans hsupp_deriv)
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
      (hcomp_d.isCompact.image hderiv_cont).isBounded
    refine ⟨max 0 M, le_max_left 0 M, fun y ↦ ?_⟩
    by_cases hy_mem : y ∈ tsupport (deriv φ)
    · have hm := hM (Set.mem_image_of_mem _ hy_mem)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      exact hm.trans (le_max_right 0 M)
    · rw [image_eq_zero_of_notMem_tsupport hy_mem, abs_zero]
      exact le_max_left 0 M
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 ∧ p.2 ≤ B then deriv φ p.2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
      (hderiv_cont.measurable.comp measurable_snd) measurable_const
  have hK_int : Integrable K ((μ.restrict (Set.Ioc 0 B)).prod (volume.restrict (Set.Ioc 0 B))) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable Cφ
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [K]; split_ifs <;> simp [Real.norm_eq_abs, hCφ0, hCφ p.2]
  have hftc : ∀ x ∈ Set.Ioc (0 : ℝ) B, φ x = -∫ y in Set.Ioc (0 : ℝ) B, K (x, y) := by
    intro x hx
    have hdiff_on : ∀ y ∈ Set.uIcc x B, DifferentiableAt ℝ φ y :=
      fun y _ ↦ (hφ_diff.differentiable (by norm_num)).differentiableAt
    have hsub := intervalIntegral.integral_deriv_eq_sub hdiff_on
      (hderiv_cont.intervalIntegrable x B)
    rw [hφ_B, zero_sub, intervalIntegral.integral_of_le hx.2] at hsub
    have hIcc_eq : (∫ y in Set.Ioc x B, deriv φ y) = ∫ y in Set.Icc x B, deriv φ y :=
      MeasureTheory.integral_Icc_eq_integral_Ioc.symm
    have hind : (∫ y in Set.Icc x B, deriv φ y) =
        ∫ y in Set.Ioc (0 : ℝ) B, (Set.Icc x B).indicator (deriv φ) y := by
      have heq_set : Set.Ioc (0 : ℝ) B ∩ Set.Icc x B = Set.Icc x B :=
        Set.inter_eq_right.mpr fun z hz ↦ ⟨hx.1.trans_le hz.1, hz.2⟩
      rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, heq_set]
    have hK_ind : ∀ y ∈ Set.Ioc (0 : ℝ) B, K (x, y) = (Set.Icc x B).indicator (deriv φ) y :=
      fun y _ ↦ by simp [K, Set.indicator_apply, Set.mem_Icc]
    rw [hIcc_eq, hind, ← MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hK_ind] at hsub
    linarith
  have hlhs : (∫ x, φ x ∂(μ.restrict (Set.Ioi 0))) = ∫ x in Set.Ioc (0 : ℝ) B, φ x ∂μ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxB : x ∈ Set.Ioc (0 : ℝ) B
    · simp [Set.indicator_of_mem hxB, Set.indicator_of_mem (Set.mem_Ioi.mpr hxB.1)]
    · simp only [Set.indicator_of_notMem hxB]
      by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
      · simp [Set.indicator_of_mem hx0, hφ_zero_out x hxB]
      · simp [Set.indicator_of_notMem hx0]
  have hfub : (∫ x in Set.Ioc (0 : ℝ) B, φ x ∂μ) =
      -∫ y in Set.Ioc (0 : ℝ) B, deriv φ y * (f y - f 0) := by
    have hstep1 : (∫ x in Set.Ioc (0 : ℝ) B, φ x ∂μ) =
        -∫ x in Set.Ioc (0 : ℝ) B, (∫ y in Set.Ioc (0 : ℝ) B, K (x, y)) ∂μ := by
      rw [← MeasureTheory.integral_neg]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hftc x hx
    rw [hstep1, ← MeasureTheory.integral_prod K hK_int, MeasureTheory.integral_prod_symm K hK_int]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hKy : ∀ x ∈ Set.Ioc (0 : ℝ) B,
        K (x, y) = (Set.Ioc 0 y).indicator (fun _ ↦ deriv φ y) x := fun x hx ↦ by
      simp only [K, Set.indicator_apply, Set.mem_Ioc]
      by_cases hxy : x ≤ y <;> simp [hxy, hy.2, hx.1]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hKy,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      show Set.Ioc (0 : ℝ) B ∩ Set.Ioc 0 y = Set.Ioc 0 y from
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc le_rfl hy.2),
      MeasureTheory.setIntegral_const, Measure.real_def, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (f.mono hy.1.le)), smul_eq_mul, mul_comm]
  have hdφ_zero : ∫ y in Set.Ioc (0 : ℝ) B, deriv φ y = 0 := by
    have hφ_0 : φ 0 = 0 := hφ_zero_out 0 (by simp)
    have hdiff_on : ∀ y ∈ Set.uIcc (0 : ℝ) B, DifferentiableAt ℝ φ y :=
      fun y _ ↦ (hφ_diff.differentiable (by norm_num)).differentiableAt
    have hsub := intervalIntegral.integral_deriv_eq_sub hdiff_on
      (hderiv_cont.intervalIntegrable 0 B)
    rw [hφ_B, hφ_0, sub_self, intervalIntegral.integral_of_le hB_pos.le] at hsub
    exact hsub
  have hint_dφ : IntegrableOn (deriv φ) (Set.Ioc 0 B) volume := hderiv_cont.integrableOn_Ioc
  have hint_df : IntegrableOn (fun y ↦ deriv φ y * f y) (Set.Ioc 0 B) volume := by
    set Cf := max |f 0| |f B|
    refine Integrable.of_bound
      ((hderiv_cont.measurable.mul f.mono.measurable).aestronglyMeasurable) (Cφ * Cf) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hCφ y) (abs_le (a := f y) (b := Cf) |>.mpr ⟨?_, ?_⟩)
      (abs_nonneg _) hCφ0
    · linarith [f.mono hy.1.le, neg_abs_le (f 0), le_max_left |f 0| |f B|]
    · linarith [f.mono hy.2, le_abs_self (f B), le_max_right |f 0| |f B|]
  have hsub_int : (∫ y in Set.Ioc (0 : ℝ) B, deriv φ y * (f y - f 0)) =
      ∫ y in Set.Ioc (0 : ℝ) B, deriv φ y * f y := by
    have heq : (fun y ↦ deriv φ y * (f y - f 0)) =
        fun y ↦ deriv φ y * f y - deriv φ y * f 0 := by ext y; ring
    rw [heq, MeasureTheory.integral_sub hint_df (hint_dφ.mul_const (f 0)),
      MeasureTheory.integral_mul_const, hdφ_zero, zero_mul, sub_zero]
  have hfull : (∫ y in Set.Ioc (0 : ℝ) B, deriv φ y * f y) = ∫ y, deriv φ y * f y := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ioc (0 : ℝ) B <;> simp [hy, hdφ_zero_out y]
  rw [hlhs, hfub, hsub_int, hfull]

private lemma integrable_deriv_mul_stieltjes (f : StieltjesFunction ℝ) {φ : ℝ → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x ↦ deriv φ x * f x) volume := by
  have hcomp_d : HasCompactSupport (deriv φ) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp
      ((subset_tsupport _).trans tsupport_deriv_subset)
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hcomp_d.isCompact.isBounded
  set Cf := max |f (-R)| |f R|
  refine (((hφ_diff.continuous_deriv_one.norm.integrable_of_hasCompactSupport
      hcomp_d.norm).mul_const Cf)).mono'
    (hφ_diff.continuous_deriv_one.measurable.mul f.mono.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport (deriv φ)
  · have hball := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have hIcc := abs_le.mp hball
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (deriv φ x)]
    refine mul_le_mul_of_nonneg_left (abs_le (a := f x) (b := Cf) |>.mpr ⟨?_, ?_⟩)
      (norm_nonneg _)
    · linarith [f.mono hIcc.1, neg_abs_le (f (-R)), le_max_left |f (-R)| |f R|]
    · linarith [f.mono hIcc.2, le_abs_self (f R), le_max_right |f (-R)| |f R|]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end LocalHelpers

/-! ### 2. Symmetric Ball Ratio, Radon Decomposition, and `dE = (1/2) u^2 dm` -/

section EnergyRadonDecomposition

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

private lemma abs_initEnergy_sub_half_mul_initMomentum_le {t y₁ y₂ u_x δ₁ : ℝ}
    (ht : 0 < t) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂)
    (hvel : ∀ η ∈ Set.Ioo y₁ y₂,
      |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t - u_x| ≤ δ₁) :
    |(1 / 2 : ℝ) * (∫ η in y₁..y₂,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) -
        (1 / 2 : ℝ) * u_x * (∫ η in y₁..y₂, ρ₀ η * u₀ η)| ≤
      (1 / 2) * (velocitySupBound u₀ u_b * δ₁) * (∫ η in y₁..y₂, ρ₀ η) := by
  set V := velocitySupBound u₀ u_b
  obtain ⟨hV1, hu₀_le, _⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV0 : 0 ≤ V := zero_le_one.trans hV1
  have hy₂ : 0 ≤ y₂ := hy₁.trans hy
  have hint_E : IntervalIntegrable (fun η ↦
      ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)
      volume y₁ y₂ :=
    (intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy₂).mono_set
      (by rw [Set.uIcc_of_le hy₂, Set.uIcc_of_le hy]; exact Set.Icc_subset_Icc hy₁ le_rfl)
  have hint_q : IntervalIntegrable (fun η ↦ ρ₀ η * u₀ η) volume y₁ y₂ :=
    (intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ hy₂).congr
      fun η _ ↦ mul_comm _ _
  have hint_ρ := intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂
  have hmul_q : (∫ η in y₁..y₂, ρ₀ η * u₀ η * u_x) = (∫ η in y₁..y₂, ρ₀ η * u₀ η) * u_x :=
    intervalIntegral.integral_mul_const _ _
  rw [show (1 / 2 : ℝ) * (∫ η in y₁..y₂,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) -
      (1 / 2 : ℝ) * u_x * (∫ η in y₁..y₂, ρ₀ η * u₀ η) =
      (1 / 2) * ((∫ η in y₁..y₂,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) -
        ∫ η in y₁..y₂, ρ₀ η * u₀ η * u_x) by rw [hmul_q]; ring,
    ← intervalIntegral.integral_sub hint_E (hint_q.mul_const u_x),
    show (∫ η in y₁..y₂,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t -
          ρ₀ η * u₀ η * u_x) =
      ∫ η in y₁..y₂,
        ρ₀ η * u₀ η * (velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t - u_x) from
      intervalIntegral.integral_congr fun η _ ↦ by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← Real.norm_eq_abs]
  have hnorm : ‖∫ η in Set.Ioo y₁ y₂,
      ρ₀ η * u₀ η * (velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t - u_x)‖ ≤
      ∫ η in Set.Ioo y₁ y₂, (V * δ₁) * ρ₀ η := by
    refine MeasureTheory.norm_integral_le_of_norm_le
      ((hint_ρ.1.mono_set Set.Ioo_subset_Ioc_self).const_mul (V * δ₁)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    have hη0 : 0 ≤ η := hy₁.trans hη.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hρ₀_pos η hη0)]
    calc
      ρ₀ η * |u₀ η| * |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t - u_x|
        ≤ ρ₀ η * V * δ₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hu₀_le η hη0) (hρ₀_pos η hη0).le)
            (hvel η hη) (abs_nonneg _) (mul_nonneg (hρ₀_pos η hη0).le hV0)
      _ = (V * δ₁) * ρ₀ η := by ring
  rw [MeasureTheory.integral_const_mul] at hnorm
  linarith

private lemma abs_bdryEnergy_sub_half_mul_bdryMomentum_le {t τ₂ τ₁ u_x δ₁ : ℝ}
    (ht : 0 < t) (hτ₂ : 0 ≤ τ₂) (hτ : τ₂ ≤ τ₁)
    (hvel : ∀ ξ ∈ Set.Ioo τ₂ τ₁,
      |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t - u_x| ≤ δ₁) :
    |(1 / 2 : ℝ) * (∫ ξ in τ₂..τ₁,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
        (1 / 2 : ℝ) * u_x * (∫ ξ in τ₂..τ₁, ρ_b ξ * u_b ξ ^ 2)| ≤
      (1 / 2) * (velocitySupBound u₀ u_b * δ₁) * (∫ ξ in τ₂..τ₁, ρ_b ξ * u_b ξ) := by
  set V := velocitySupBound u₀ u_b
  obtain ⟨hV1, _, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV0 : 0 ≤ V := zero_le_one.trans hV1
  have hτ₁ : 0 ≤ τ₁ := hτ₂.trans hτ
  have hint_E : IntervalIntegrable (fun ξ ↦
      ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)
      volume τ₂ τ₁ :=
    (intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ₁).mono_set
      (by rw [Set.uIcc_of_le hτ₁, Set.uIcc_of_le hτ]; exact Set.Icc_subset_Icc hτ₂ le_rfl)
  have hint_q := intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₂ hτ₁
  have hint_m := intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₂ hτ₁
  have hmul_q : (∫ ξ in τ₂..τ₁, ρ_b ξ * u_b ξ ^ 2 * u_x) =
      (∫ ξ in τ₂..τ₁, ρ_b ξ * u_b ξ ^ 2) * u_x := intervalIntegral.integral_mul_const _ _
  rw [show (1 / 2 : ℝ) * (∫ ξ in τ₂..τ₁,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
      (1 / 2 : ℝ) * u_x * (∫ ξ in τ₂..τ₁, ρ_b ξ * u_b ξ ^ 2) =
      (1 / 2) * ((∫ ξ in τ₂..τ₁,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
        ∫ ξ in τ₂..τ₁, ρ_b ξ * u_b ξ ^ 2 * u_x) by rw [hmul_q]; ring,
    ← intervalIntegral.integral_sub hint_E (hint_q.mul_const u_x),
    show (∫ ξ in τ₂..τ₁,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t -
          ρ_b ξ * u_b ξ ^ 2 * u_x) =
      ∫ ξ in τ₂..τ₁,
        ρ_b ξ * u_b ξ ^ 2 *
          (velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t - u_x) from
      intervalIntegral.integral_congr fun ξ _ ↦ by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← Real.norm_eq_abs]
  have hnorm : ‖∫ ξ in Set.Ioo τ₂ τ₁,
      ρ_b ξ * u_b ξ ^ 2 *
        (velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t - u_x)‖ ≤
      ∫ ξ in Set.Ioo τ₂ τ₁, (V * δ₁) * (ρ_b ξ * u_b ξ) := by
    refine MeasureTheory.norm_integral_le_of_norm_le
      ((hint_m.1.mono_set Set.Ioo_subset_Ioc_self).const_mul (V * δ₁)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    have hξ0 : 0 ≤ ξ := hτ₂.trans hξ.1.le
    have hρ_pos := hρb_pos ξ hξ0
    have hu_pos := hub_pos ξ hξ0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hρ_pos,
      abs_of_nonneg (sq_nonneg (u_b ξ))]
    calc
      ρ_b ξ * u_b ξ ^ 2 * |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t - u_x|
        = (ρ_b ξ * u_b ξ) * u_b ξ *
            |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t - u_x| := by ring
      _ ≤ (ρ_b ξ * u_b ξ) * V * δ₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hub_le ξ hξ0) (mul_pos hρ_pos hu_pos).le)
            (hvel ξ hξ) (abs_nonneg _) (mul_nonneg (mul_pos hρ_pos hu_pos).le hV0)
      _ = (V * δ₁) * (ρ_b ξ * u_b ξ) := by ring
  rw [MeasureTheory.integral_const_mul] at hnorm
  linarith

private lemma continuousAt_velocity_of_mass_no_jump {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hjump_eq : Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x =
      Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x) :
    ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x := by
  refine (continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).mpr ?_
  rcases lt_trichotomy (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with
    hlt | heq | hgt
  · refine Or.inl ⟨hlt, ?_⟩
    by_contra hne
    have hlt_y : yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t :=
      lt_of_le_of_ne (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) hne
    have hpos_m := initShock_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hlt_y
    have hd := densityMeasure_singleton_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le hlt
    rw [densityMeasure_singleton, hjump_eq, sub_self, ENNReal.ofReal_zero] at hd
    exact (ENNReal.ofReal_pos.mpr hpos_m).ne' hd.symm
  · refine Or.inr (Or.inr ⟨heq, ?_⟩)
    by_contra hne
    have hne' : yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0 := by tauto
    have hpos_m := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hne'
    have hd := densityMeasure_singleton_of_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le heq
    rw [densityMeasure_singleton, hjump_eq, sub_self, ENNReal.ofReal_zero] at hd
    rw [add_comm] at hpos_m
    exact (ENNReal.ofReal_pos.mpr hpos_m).ne' hd.symm
  · refine Or.inr (Or.inl ⟨hgt, ?_⟩)
    by_contra hne
    have hlt_τ : tauMin ρ_b u_b x t < tauMax ρ_b u_b x t :=
      lt_of_le_of_ne
        (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t) hne
    have hpos_m := bdryShock_denom_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx.le hlt_τ
    have hd := densityMeasure_singleton_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le hgt
    rw [densityMeasure_singleton, hjump_eq, sub_self, ENNReal.ofReal_zero] at hd
    exact (ENNReal.ofReal_pos.mpr hpos_m).ne' hd.symm

/-- Pointwise symmetric ball-ratio derivative at every point `x > 0` (`t > 0`) in the support of
`interiorMassMeasure`: the ratio of kinetic energy increment to mass increment across
`[x - r, x + r]` converges to `(1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2` as `r → 0⁺`. -/
theorem tendsto_energy_mass_ball_ratio {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hx_supp : x ∈ (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).support) :
    Tendsto (fun r ↦
      (Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
        Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
      (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
        Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)))
      (𝓝[>] 0) (𝓝 ((1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2)) := by
  let f_m := massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hΔm_pos : ∀ r ∈ Set.Ioo 0 x,
      0 < Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
        Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r) := fun r hr ↦ by
    have hpos_ball : 0 < interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (Metric.closedBall x r) :=
      (Measure.mem_support_iff_forall x).mp hx_supp _ (Metric.closedBall_mem_nhds x hr.1)
    have hsub_Ioi : Set.Icc (x - r) (x + r) ⊆ Set.Ioi 0 :=
      fun z hz ↦ (sub_pos.mpr hr.2).trans_le hz.1
    rw [Real.closedBall_eq_Icc, interiorMassMeasure_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_self_of_subset_left hsub_Ioi,
      densityMeasure_def, StieltjesFunction.measure_Icc,
      leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (x - r), massStieltjes_apply,
      ENNReal.ofReal_pos] at hpos_ball
    exact hpos_ball
  have hjump_nn : 0 ≤ Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
      Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x :=
    sub_nonneg.mpr ((monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).leftLim_le_rightLim le_rfl)
  rcases hjump_nn.eq_or_lt with hjump_zero | hjump_pos
  · have hjump_eq : Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x =
        Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x := by linarith
    have hcont := continuousAt_velocity_of_mass_no_jump hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hjump_eq
    have hmom := tendsto_momentum_mass_ball_ratio hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hx_supp
    set u_x := velocity ρ₀ u₀ ρ_b u_b x t
    have hdiff_zero : Tendsto (fun r ↦
        (Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
          Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
        (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) -
        (1 / 2) * u_x *
          ((Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
            Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
          (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
            Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r))))
        (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set V := velocitySupBound u₀ u_b
      have hV1 : 1 ≤ V := (velocitySupBound_spec hu₀_bdd hub_bdd).1
      have hV_pos : 0 < V := zero_lt_one.trans_le hV1
      set δ₁ := ε / V
      have hδ₁ : 0 < δ₁ := div_pos hε hV_pos
      obtain ⟨δ, hδ, hball_u⟩ := Metric.continuousAt_iff.mp hcont δ₁ hδ₁
      have hvel_Icc : ∀ r < δ, ∀ z ∈ Set.Icc (x - r) (x + r),
          |velocity ρ₀ u₀ ρ_b u_b z t - u_x| ≤ δ₁ := fun r hrδ z hz ↦ by
        have hdist : dist z x < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        exact (by simpa [Real.dist_eq] using hball_u hdist :
          |velocity ρ₀ u₀ ρ_b u_b z t - u_x| < δ₁).le
      have hadd_gt : Tendsto (fun r : ℝ ↦ x + r) (𝓝[>] 0) (𝓝[>] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
            (by simp))
          (by filter_upwards [self_mem_nhdsWithin] with r hr
              exact Set.mem_Ioi.mpr (lt_add_of_pos_right x (Set.mem_Ioi.mp hr)))
      have hsub_lt : Tendsto (fun r : ℝ ↦ x - r) (𝓝[>] 0) (𝓝[<] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
            (by simp))
          (by filter_upwards [self_mem_nhdsWithin] with r hr
              exact Set.mem_Iio.mpr (sub_lt_self x (Set.mem_Ioi.mp hr)))
      have hVδ : (1 / 2) * (V * δ₁) = ε / 2 := by
        dsimp only [δ₁]; rw [mul_div_cancel₀ _ hV_pos.ne']; ring
      have hev_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo 0 x ∧
          |(Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) -
            (1 / 2) * u_x *
              (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
                Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r))| ≤
            (ε / 2) *
              (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
                Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) := by
        rcases lt_trichotomy (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with
          hlt | heq | hgt
        · have hcont_GF : ContinuousAt
              (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) x :=
            ((((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
              (continuous_id.prodMk continuous_const).continuousOn
              fun _ hz ↦ ⟨hz, ht.le⟩) x hx.le).continuousAt (Ici_mem_nhds hx)).sub
              ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
                (continuous_id.prodMk continuous_const)).continuousAt
          have hev_lt : ∀ᶠ z in 𝓝 x, initPotential ρ₀ u₀ z t < bdryPotential ρ_b u_b z t :=
            (hcont_GF.eventually (lt_mem_nhds (sub_pos.mpr hlt))).mono fun _ hz ↦ sub_pos.mp hz
          filter_upwards [Ioo_mem_nhdsGT (lt_min hx hδ),
            (hadd_gt.mono_right nhdsWithin_le_nhds).eventually hev_lt,
            (hsub_lt.mono_right nhdsWithin_le_nhds).eventually hev_lt] with r hr hlt_p hlt_m
          have hr_x : r ∈ Set.Ioo 0 x := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
          have hr_δ : r < δ := hr.2.trans_le (min_le_right _ _)
          refine ⟨hr_x, ?_⟩
          have hpos_m : 0 < x - r := sub_pos.mpr hr_x.2
          have hpos_p : 0 < x + r := by linarith [hr_x.1]
          rw [rightLim_eq_of_tendsto (tendsto_energyPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le ht hlt_p.le),
              leftLim_eq_of_tendsto (tendsto_energyPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht hlt_m),
              energyPotential_of_pos_of_le hpos_m hlt_m.le,
              rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le hlt_p.le),
              leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht.le hlt_m),
              momentumPotential_of_pos_of_le hpos_m hlt_m.le,
              rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le hlt_p.le),
              leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht.le hlt_m),
              massPotential_of_pos_of_le hpos_m hlt_m.le]
          set y₁ := yMin ρ₀ u₀ (x - r) t
          set y₂ := yMax ρ₀ u₀ (x + r) t
          have hy₁0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x - r) t
          have hy₂0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x + r) t
          have hy_le : y₁ ≤ y₂ :=
            (monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
              (by linarith [hr_x.1] : x - r ≤ x + r)).trans
              (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x + r) t)
          rw [← mul_sub,
            intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy₂0)
              (intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy₁0),
            intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂0 |>.congr
                fun η _ ↦ mul_comm _ _)
              (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁0 |>.congr
                fun η _ ↦ mul_comm _ _),
            intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₂0)
              (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₁0)]
          rw [← hVδ]
          refine abs_initEnergy_sub_half_mul_initMomentum_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy₁0 hy_le
            fun η hη ↦ hvel_Icc r hr_δ _ ?_
          exact initCharCurve_mem_Icc_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hpos_m
            (by linarith [hr_x.1]) hlt_m hlt_p.le hη
        · filter_upwards [Ioo_mem_nhdsGT (lt_min hx hδ)] with r hr
          have hr_x : r ∈ Set.Ioo 0 x := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
          have hr_δ : r < δ := hr.2.trans_le (min_le_right _ _)
          refine ⟨hr_x, ?_⟩
          have hpos_m : 0 < x - r := sub_pos.mpr hr_x.2
          have hpos_p : 0 < x + r := by linarith [hr_x.1]
          have hle_p : initPotential ρ₀ u₀ (x + r) t ≤ bdryPotential ρ_b u_b (x + r) t :=
            ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
              (by linarith [hr_x.1] : x ≤ x + r)).trans heq.le).trans
              (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
                hx.le hpos_p.le (by linarith [hr_x.1]))
          have hle_m : bdryPotential ρ_b u_b (x - r) t ≤ initPotential ρ₀ u₀ (x - r) t :=
            ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
              hpos_m.le hx.le (by linarith [hr_x.1])).trans heq.symm.le).trans
              (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
                (by linarith [hr_x.1]))
          rw [rightLim_eq_of_tendsto (tendsto_energyPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le ht hle_p),
              leftLim_eq_of_tendsto (tendsto_energyPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht hle_m),
              rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le hle_p),
              leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht.le hle_m),
              rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le hle_p),
              leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht.le hle_m),
              sub_neg_eq_add, sub_neg_eq_add]
          set y₂ := yMax ρ₀ u₀ (x + r) t
          set τ₁ := tauMax ρ_b u_b (x - r) t
          have hy₂0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x + r) t
          have hτ₁0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m.le t
          have hb_i := abs_initEnergy_sub_half_mul_initMomentum_le hρ₀_meas hu₀_meas hρ₀_pos
            hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht le_rfl hy₂0
            fun η hη ↦ hvel_Icc r hr_δ _
              (initCharCurve_mem_Icc_of_bdry_le_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hpos_m
                (by linarith [hr_x.1]) hle_m hle_p hη)
          have hb_b := abs_bdryEnergy_sub_half_mul_bdryMomentum_le hρ₀_meas hu₀_meas hρ₀_pos
            hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht le_rfl hτ₁0
            fun ξ hξ ↦ hvel_Icc r hr_δ _
              (bdryCharCurve_mem_Icc_of_bdry_le_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m.le
                (by linarith [hr_x.1]) ht hle_m hle_p hξ)
          rw [show (1 / 2 : ℝ) * (∫ η in (0 : ℝ)..y₂,
                ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) -
              -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..τ₁,
                ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
              (1 / 2) * u_x * ((∫ η in (0 : ℝ)..y₂, ρ₀ η * u₀ η) +
                ∫ ξ in (0 : ℝ)..τ₁, ρ_b ξ * u_b ξ ^ 2) =
              ((1 / 2 : ℝ) * (∫ η in (0 : ℝ)..y₂,
                ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) -
                (1 / 2) * u_x * ∫ η in (0 : ℝ)..y₂, ρ₀ η * u₀ η) +
              ((1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..τ₁,
                ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
                (1 / 2) * u_x * ∫ ξ in (0 : ℝ)..τ₁, ρ_b ξ * u_b ξ ^ 2) by ring]
          calc
            |_ + _| ≤ |_| + |_| := abs_add_le _ _
            _ ≤ (1 / 2) * (V * δ₁) * (∫ η in (0 : ℝ)..y₂, ρ₀ η) +
                  (1 / 2) * (V * δ₁) * (∫ ξ in (0 : ℝ)..τ₁, ρ_b ξ * u_b ξ) :=
                add_le_add hb_i hb_b
            _ = (ε / 2) * ((∫ η in (0 : ℝ)..y₂, ρ₀ η) +
                  ∫ ξ in (0 : ℝ)..τ₁, ρ_b ξ * u_b ξ) := by rw [hVδ]; ring
        · have hcont_FG : ContinuousAt
              (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) x :=
            ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
              (continuous_id.prodMk continuous_const)).continuousAt.sub
              ((((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
                (continuous_id.prodMk continuous_const).continuousOn
                fun _ hz ↦ ⟨hz, ht.le⟩) x hx.le).continuousAt (Ici_mem_nhds hx))
          have hev_gt : ∀ᶠ z in 𝓝 x, bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t :=
            (hcont_FG.eventually (lt_mem_nhds (sub_pos.mpr hgt))).mono fun _ hz ↦ sub_pos.mp hz
          filter_upwards [Ioo_mem_nhdsGT (lt_min hx hδ),
            (hadd_gt.mono_right nhdsWithin_le_nhds).eventually hev_gt,
            (hsub_lt.mono_right nhdsWithin_le_nhds).eventually hev_gt] with r hr hgt_p hgt_m
          have hr_x : r ∈ Set.Ioo 0 x := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
          have hr_δ : r < δ := hr.2.trans_le (min_le_right _ _)
          refine ⟨hr_x, ?_⟩
          have hpos_m : 0 < x - r := sub_pos.mpr hr_x.2
          have hpos_p : 0 < x + r := by linarith [hr_x.1]
          rw [rightLim_eq_of_tendsto (tendsto_energyPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le ht hgt_p),
              leftLim_eq_of_tendsto (tendsto_energyPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht hgt_m.le),
              energyPotential_of_bdry_lt hpos_p.le hgt_p,
              rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le ht.le hgt_p),
              leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht.le hgt_m.le),
              momentumPotential_of_bdry_lt hpos_p.le hgt_p, neg_sub_neg,
              rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_p.le ht.le hgt_p),
              leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
                hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hpos_m ht.le hgt_m.le),
              massPotential_of_bdry_lt hpos_p.le hgt_p, neg_sub_neg]
          set τ₂ := tauMin ρ_b u_b (x + r) t
          set τ₁ := tauMax ρ_b u_b (x - r) t
          have hτ₂0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_p.le t
          have hτ₁0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m.le t
          have hτ_le : τ₂ ≤ τ₁ :=
            (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_p.le t).trans
              (antitoneOn_tauMax_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
                hpos_m.le hpos_p.le (by linarith [hr_x.1]))
          rw [show -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..τ₂,
                ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
              -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..τ₁,
                ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) =
              (1 / 2 : ℝ) * ((∫ ξ in (0 : ℝ)..τ₁,
                ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
                (∫ ξ in (0 : ℝ)..τ₂,
                ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)) by
                ring,
            intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ₁0)
              (intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ₂0),
            intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁0)
              (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₂0),
            intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₁0)
              (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₂0),
            ← hVδ]
          refine abs_bdryEnergy_sub_half_mul_bdryMomentum_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ₂0 hτ_le
            fun ξ hξ ↦ hvel_Icc r hr_δ _ ?_
          exact bdryCharCurve_mem_Icc_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m.le
            (by linarith [hr_x.1]) ht hgt_m.le hgt_p hξ
      filter_upwards [hev_bound] with r ⟨hr_x, hbd⟩
      have hΔm := hΔm_pos r hr_x
      rw [Real.dist_eq, sub_zero,
        show (Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
            (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) -
            (1 / 2) * u_x *
              ((Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
                Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
              (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
                Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r))) =
          ((Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) -
            (1 / 2) * u_x *
              (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
                Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r))) /
          (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
            Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) by ring,
        abs_div, abs_of_pos hΔm]
      exact ((div_le_iff₀ hΔm).mpr (by linarith)).trans_lt (half_lt_self hε)
    have hlim := hdiff_zero.add (hmom.const_mul ((1 / 2) * u_x))
    simpa [u_x, pow_two, mul_assoc] using hlim
  · have hadd_gt : Tendsto (fun r : ℝ ↦ x + r) (𝓝[>] 0) (𝓝[≥] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (by filter_upwards [self_mem_nhdsWithin] with r hr
            exact Set.mem_Ici.mpr (le_add_of_nonneg_right (Set.mem_Ioi.mp hr).le))
    have hsub_lt : Tendsto (fun r : ℝ ↦ x - r) (𝓝[>] 0) (𝓝[<] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (by filter_upwards [self_mem_nhdsWithin] with r hr
            exact Set.mem_Iio.mpr (sub_lt_self x (Set.mem_Ioi.mp hr)))
    let f_p := energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
    let f_n := energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
    have hE_right : Tendsto
        (fun r ↦ Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x + r))
        (𝓝[>] 0)
        (𝓝 (Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
      have heq_fn : ∀ z, Function.rightLim (fun w ↦ energyPotential ρ₀ u₀ ρ_b u_b w t) z =
          f_p z - f_n z := fun z ↦
        (energyPosStieltjes_sub_energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht z).symm
      simp_rw [heq_fn]
      exact ((f_p.right_continuous x).tendsto.comp hadd_gt).sub
        ((f_n.right_continuous x).tendsto.comp hadd_gt)
    have hE_left : Tendsto
        (fun r ↦ Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (x - r))
        (𝓝[>] 0)
        (𝓝 (Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
      have hlim_sub : Tendsto (fun r ↦ Function.leftLim f_p (x - r) - Function.leftLim f_n (x - r))
          (𝓝[>] 0) (𝓝 (Function.leftLim f_p x - Function.leftLim f_n x)) :=
        ((tendsto_leftLim_nhdsLT_of_monotone f_p.mono x).comp hsub_lt).sub
          ((tendsto_leftLim_nhdsLT_of_monotone f_n.mono x).comp hsub_lt)
      have hgoal_eq : Function.leftLim f_p x - Function.leftLim f_n x =
          Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x := by
        have hp := leftLim_energyPosStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
        have hn := leftLim_energyNegStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
        change Function.leftLim f_p x = _ at hp
        change Function.leftLim f_n x = _ at hn
        linarith
      rw [← hgoal_eq]
      refine hlim_sub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx] with r hr
      have hp := leftLim_energyPosStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (sub_pos.mpr hr.2) ht
      have hn := leftLim_energyNegStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (sub_pos.mpr hr.2) ht
      change Function.leftLim f_p (x - r) = _ at hp
      change Function.leftLim f_n (x - r) = _ at hn
      linarith
    have hm_right : Tendsto
        (fun r ↦ Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r))
        (𝓝[>] 0)
        (𝓝 (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x)) :=
      (f_m.right_continuous x).tendsto.comp hadd_gt
    have hm_left : Tendsto
        (fun r ↦ Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r))
        (𝓝[>] 0)
        (𝓝 (Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
      have hcomp := (tendsto_leftLim_nhdsLT_of_monotone f_m.mono x).comp hsub_lt
      rw [show Function.leftLim f_m x =
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x from
        leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x] at hcomp
      refine hcomp.congr' ?_
      filter_upwards with r
      exact leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (x - r)
    have hrh := rightLim_energyPotential_sub_leftLim hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
    have hlim_div := (hE_right.sub hE_left).div (hm_right.sub hm_left) hjump_pos.ne'
    rwa [hrh, mul_div_cancel_right₀ _ hjump_pos.ne'] at hlim_div

private lemma energyMeasures_locallyFinite_and_ac {t : ℝ} (ht : 0 < t) :
    IsLocallyFiniteMeasure (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) ∧
      IsLocallyFiniteMeasure (energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht) ∧
      IsLocallyFiniteMeasure (energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht) ∧
      (energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht ≪
        interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) ∧
      (energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht ≪
        interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
  have hsum := energyPosMeasure_add_energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hloc_m : IsLocallyFiniteMeasure (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
    have := isLocallyFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    rw [interiorMassMeasure_def]
    exact Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  have hloc_c : IsLocallyFiniteMeasure
      ((Real.toNNReal (velocitySupBound u₀ u_b ^ 2 / 2) : ℝ≥0∞) •
        interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) :=
    Measure.isLocallyFiniteMeasure_smul _ ENNReal.coe_ne_top
  have hle_p : energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht ≤
      (Real.toNNReal (velocitySupBound u₀ u_b ^ 2 / 2) : ℝ≥0∞) •
        interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t :=
    (Measure.le_add_right le_rfl).trans (by simpa [NNReal.smul_def] using hsum.le)
  have hle_n : energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht ≤
      (Real.toNNReal (velocitySupBound u₀ u_b ^ 2 / 2) : ℝ≥0∞) •
        interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t :=
    (Measure.le_add_left le_rfl).trans (by simpa [NNReal.smul_def] using hsum.le)
  exact ⟨hloc_m, Measure.isLocallyFiniteMeasure_of_le hle_p,
    Measure.isLocallyFiniteMeasure_of_le hle_n,
    hle_p.absolutelyContinuous.trans Measure.smul_absolutelyContinuous,
    hle_n.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩

/-- Almost-everywhere Radon--Nikodym identity for the positive and negative parts of `dE`:
`(ν₊.rnDeriv μ_m).toReal - (ν₋.rnDeriv μ_m).toReal =ᵐ[μ_m] (1 / 2) * (velocity · t) ^ 2` for
`t > 0`. -/
theorem rnDeriv_energyPos_sub_energyNeg_ae_eq {t : ℝ} (ht : 0 < t) :
    (fun x ↦
      ((energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).rnDeriv
        (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x).toReal -
      ((energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).rnDeriv
        (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x).toReal) =ᵐ[
      interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t]
      fun x ↦ (1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2 := by
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let ν_p := energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  let ν_n := energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  obtain ⟨hloc_m, hloc_p, hloc_n, _, _⟩ := energyMeasures_locallyFinite_and_ac hρ₀_meas hu₀_meas
    hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hae_pos : ∀ᵐ x ∂μ_m, x ∈ Set.Ioi (0 : ℝ) := by
    dsimp only [μ_m]; rw [interiorMassMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [hae_pos, μ_m.support_mem_ae, Besicovitch.ae_tendsto_rnDeriv ν_p μ_m,
    Besicovitch.ae_tendsto_rnDeriv ν_n μ_m, ν_p.rnDeriv_lt_top μ_m, ν_n.rnDeriv_lt_top μ_m] with
    x hx hx_supp hlim_p hlim_n hfin_p hfin_n
  have hlim_diff : Tendsto
      (fun r ↦ (ν_p (Metric.closedBall x r) / μ_m (Metric.closedBall x r)).toReal -
        (ν_n (Metric.closedBall x r) / μ_m (Metric.closedBall x r)).toReal) (𝓝[>] 0)
      (𝓝 ((ν_p.rnDeriv μ_m x).toReal - (ν_n.rnDeriv μ_m x).toReal)) :=
    ((ENNReal.tendsto_toReal hfin_p.ne).comp hlim_p).sub
      ((ENNReal.tendsto_toReal hfin_n.ne).comp hlim_n)
  have hlim_e := tendsto_energy_mass_ball_ratio hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hx_supp
  refine tendsto_nhds_unique hlim_diff (hlim_e.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hx] with r hr
  have hpos_m : 0 < x - r := sub_pos.mpr hr.2
  have hsub_Ioi : Metric.closedBall x r ⊆ Set.Ioi 0 := by
    rw [Real.closedBall_eq_Icc]; exact fun z hz ↦ hpos_m.trans_le hz.1
  let f_p := energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  let f_n := energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  have hball_pos : 0 < μ_m (Metric.closedBall x r) :=
    (Measure.mem_support_iff_forall x).mp hx_supp _ (Metric.closedBall_mem_nhds x hr.1)
  have hμ_eq : μ_m (Metric.closedBall x r) =
      ENNReal.ofReal (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
        Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) := by
    dsimp only [μ_m]
    rw [interiorMassMeasure_def, Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_self_of_subset_left hsub_Ioi, Real.closedBall_eq_Icc, densityMeasure_def,
      StieltjesFunction.measure_Icc,
      leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (x - r), massStieltjes_apply]
  have hΔm_pos : 0 < Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
      Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r) := by
    rwa [hμ_eq, ENNReal.ofReal_pos] at hball_pos
  have hνp_eq : ν_p (Metric.closedBall x r) =
      ENNReal.ofReal (f_p (x + r) - Function.leftLim f_p (x - r)) := by
    dsimp only [ν_p]
    rw [energyPosMeasure_def, Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_self_of_subset_left hsub_Ioi, Real.closedBall_eq_Icc,
      StieltjesFunction.measure_Icc]
  have hνn_eq : ν_n (Metric.closedBall x r) =
      ENNReal.ofReal (f_n (x + r) - Function.leftLim f_n (x - r)) := by
    dsimp only [ν_n]
    rw [energyNegMeasure_def, Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_self_of_subset_left hsub_Ioi, Real.closedBall_eq_Icc,
      StieltjesFunction.measure_Icc]
  have hfp_nn : 0 ≤ f_p (x + r) - Function.leftLim f_p (x - r) :=
    sub_nonneg.mpr ((f_p.mono.leftLim_le le_rfl).trans (f_p.mono (by linarith [hr.1])))
  have hfn_nn : 0 ≤ f_n (x + r) - Function.leftLim f_n (x - r) :=
    sub_nonneg.mpr ((f_n.mono.leftLim_le le_rfl).trans (f_n.mono (by linarith [hr.1])))
  rw [hμ_eq, hνp_eq, hνn_eq,
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hfp_nn,
    ENNReal.toReal_ofReal hfn_nn, ENNReal.toReal_ofReal hΔm_pos.le, ← sub_div]
  congr 1
  have hp_r := energyPosStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht (x + r)
  have hn_r := energyNegStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht (x + r)
  have hp_l := leftLim_energyPosStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m ht
  have hn_l := leftLim_energyNegStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m ht
  change f_p (x + r) = _ at hp_r; change f_n (x + r) = _ at hn_r
  change Function.leftLim f_p (x - r) = _ at hp_l; change Function.leftLim f_n (x - r) = _ at hn_l
  linarith

/-- Fundamental integral identity for $dE = \frac{1}{2} u^2 \, dm$ on $(0, \infty)$: for every
`t > 0` and `0 ≤ a ≤ b`,
`E⁺(b, t) - E⁺(a, t) = ∫ x in Set.Ioc a b, (1 / 2) * (velocity x t) ^ 2 ∂(interiorMassMeasure t)`.
-/
theorem rightLim_energyPotential_sub_eq_setIntegral_half_sq_velocity {t a b : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) b -
      Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) a =
      ∫ x in Set.Ioc a b, (1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let ν_p := energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  let ν_n := energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  obtain ⟨hloc_m, hloc_p, hloc_n, hac_p, hac_n⟩ := energyMeasures_locallyFinite_and_ac hρ₀_meas
    hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hνp_ne : ν_p (Set.Ioc a b) ≠ ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  have hνn_ne : ν_n (Set.Ioc a b) ≠ ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  have hint_p : IntegrableOn (fun x ↦ (ν_p.rnDeriv μ_m x).toReal) (Set.Ioc a b) μ_m :=
    ⟨(ν_p.measurable_rnDeriv μ_m).ennreal_toReal.aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top
        (ν_p.lintegral_rnDeriv_lt_top_of_measure_ne_top μ_m hνp_ne).ne⟩
  have hint_n : IntegrableOn (fun x ↦ (ν_n.rnDeriv μ_m x).toReal) (Set.Ioc a b) μ_m :=
    ⟨(ν_n.measurable_rnDeriv μ_m).ennreal_toReal.aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top
        (ν_n.lintegral_rnDeriv_lt_top_of_measure_ne_top μ_m hνn_ne).ne⟩
  have hp_int := MeasureTheory.setIntegral_rnDeriv_smul hac_p
    (s := Set.Ioc a b) measurableSet_Ioc (f := fun _ : ℝ ↦ (1 : ℝ))
  have hn_int := MeasureTheory.setIntegral_rnDeriv_smul hac_n
    (s := Set.Ioc a b) measurableSet_Ioc (f := fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, MeasureTheory.setIntegral_const, Measure.real_def]
    at hp_int hn_int
  have hae := rnDeriv_energyPos_sub_energyNeg_ae_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  rw [← MeasureTheory.integral_congr_ae (ae_restrict_of_ae hae),
    MeasureTheory.integral_sub hint_p hint_n, hp_int, hn_int]
  let f_p := energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  let f_n := energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  have hνp_val : (ν_p (Set.Ioc a b)).toReal = f_p b - f_p a := by
    rw [show ν_p = energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht from rfl,
      energyPosMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht ha,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (f_p.mono hab))]
  have hνn_val : (ν_n (Set.Ioc a b)).toReal = f_n b - f_n a := by
    rw [show ν_n = energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht from rfl,
      energyNegMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht ha,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (f_n.mono hab))]
  rw [hνp_val, hνn_val, sub_sub_sub_comm,
    energyPosStieltjes_sub_energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht b,
    energyPosStieltjes_sub_energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht a]

/-- Finiteness of `(energyPosMeasure t ht).restrict (Set.Ioc 0 R)`. -/
theorem isFiniteMeasure_energyPos_restrict (t : ℝ) (ht : 0 < t) (R : ℝ) :
    IsFiniteMeasure ((energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).restrict (Set.Ioc 0 R)) := by
  refine ⟨lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, energyPosMeasure_def]
  exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp)

/-- Finiteness of `(energyNegMeasure t ht).restrict (Set.Ioc 0 R)`. -/
theorem isFiniteMeasure_energyNeg_restrict (t : ℝ) (ht : 0 < t) (R : ℝ) :
    IsFiniteMeasure ((energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).restrict (Set.Ioc 0 R)) := by
  refine ⟨lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, energyNegMeasure_def]
  exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp)

/-- Genuine local signed Stieltjes measure $dE(\cdot, t)$ on $(0, R]$, constructed directly from
the monotone variation decomposition of `energyPotential`. -/
noncomputable def energySignedMeasureOn (t : ℝ) (ht : 0 < t) (R : ℝ) : SignedMeasure ℝ :=
  @Measure.toSignedMeasure _ _
    ((energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).restrict (Set.Ioc 0 R))
    (isFiniteMeasure_energyPos_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R) -
  @Measure.toSignedMeasure _ _
    ((energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).restrict (Set.Ioc 0 R))
    (isFiniteMeasure_energyNeg_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R)

/-- Unfolding equation for `energySignedMeasureOn`. -/
theorem energySignedMeasureOn_def (t : ℝ) (ht : 0 < t) (R : ℝ) :
    energySignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R =
    @Measure.toSignedMeasure _ _
      ((energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).restrict (Set.Ioc 0 R))
      (isFiniteMeasure_energyPos_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R) -
    @Measure.toSignedMeasure _ _
      ((energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).restrict (Set.Ioc 0 R))
      (isFiniteMeasure_energyNeg_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R) := by rfl

/-- On every sub-interval `(a, b] ⊆ (0, R]` (`0 ≤ a ≤ b ≤ R`, `t > 0`),
`energySignedMeasureOn t ht R (Set.Ioc a b) = E⁺(b, t) - E⁺(a, t)`. -/
theorem energySignedMeasureOn_Ioc {t : ℝ} (ht : 0 < t) {R a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbR : b ≤ R) :
    energySignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R (Set.Ioc a b) =
      Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) b -
        Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) a := by
  have := isFiniteMeasure_energyPos_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R
  have := isFiniteMeasure_energyNeg_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R
  have hsub_R : Set.Ioc a b ⊆ Set.Ioc 0 R := fun z hz ↦ ⟨ha.trans_lt hz.1, hz.2.trans hbR⟩
  rw [energySignedMeasureOn_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
    Measure.real_def, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_self_of_subset_left hsub_R,
    energyPosMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht ha,
    energyNegMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht ha]
  let f_p := energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  let f_n := energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (f_p.mono hab)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (f_n.mono hab)), sub_sub_sub_comm,
    energyPosStieltjes_sub_energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht b,
    energyPosStieltjes_sub_energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht a]

/-- Integrability of `(1 / 2) * (velocity · t) ^ 2` against
`(interiorMassMeasure t).restrict (Set.Ioc 0 R)` for every `t > 0` and `R : ℝ`. -/
theorem integrable_half_sq_velocity_restrict_Ioc {t : ℝ} (ht : 0 < t) (R : ℝ) :
    Integrable (fun x ↦ (1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2)
      ((interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)) := by
  let μ_R := (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)
  have hfin : IsFiniteMeasure μ_R := by
    refine ⟨lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, interiorMassMeasure_def]
    exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp [densityMeasure_def])
  obtain ⟨hV1, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV_pos : 0 < velocitySupBound u₀ u_b := zero_lt_one.trans_le hV1
  have hm_u := measurable_ite_velocity_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
  have hm_sq : Measurable (fun x : ℝ ↦
      (1 / 2 : ℝ) * (if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) ^ 2) :=
    measurable_const.mul (hm_u.pow_const 2)
  have hae_mem : ∀ᵐ x ∂μ_R, 0 < x := by
    dsimp only [μ_R]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hx.1
  refine (Integrable.of_bound hm_sq.aestronglyMeasurable (velocitySupBound u₀ u_b ^ 2 / 2) ?_).congr
    ?_
  · filter_upwards [hae_mem] with x hx
    rw [show (if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) = velocity ρ₀ u₀ ρ_b u_b x t from
      ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    have hb := abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hV_pos.le hV_pos hu₀_le hub_le hx.le ht
    rw [max_self] at hb
    have hsq : |velocity ρ₀ u₀ ρ_b u_b x t| ^ 2 ≤ velocitySupBound u₀ u_b ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb 2
    linarith
  · filter_upwards [hae_mem] with x hx
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]

/-- Exact signed-measure representation
`energySignedMeasureOn t ht R = μ_R.withDensityᵥ (fun x ↦ (1 / 2) * (velocity x t) ^ 2)` for
every `t > 0` and `R : ℝ`. -/
theorem energySignedMeasureOn_eq_withDensityᵥ {t : ℝ} (ht : 0 < t) (R : ℝ) :
    energySignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R =
    ((interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict
          (Set.Ioc 0 R)).withDensityᵥ
      (fun x ↦ (1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2) := by
  have := isFiniteMeasure_energyPos_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R
  have := isFiniteMeasure_energyNeg_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R
  let μ_R := (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)
  have hint := integrable_half_sq_velocity_restrict_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht R
  have := isFiniteMeasure_withDensity_ofReal hint.2
  have := isFiniteMeasure_withDensity_ofReal hint.neg.2
  rw [energySignedMeasureOn_def,
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hint]
  refine signedMeasure_ext_of_Ioc _ _ _ _ fun a b _ ↦ ?_
  rw [← withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hint,
    withDensityᵥ_apply hint measurableSet_Ioc, ← energySignedMeasureOn_def]
  have h_inter : Set.Ioc a b ∩ Set.Ioc 0 R = Set.Ioc (max a 0) (min b R) :=
    Set.Ioc_inter_Ioc
  rcases le_or_gt (min b R) (max a 0) with h_emp | h_nonemp
  · have hemp_set : Set.Ioc a b ∩ Set.Ioc 0 R = ∅ := by
      rw [h_inter, Set.Ioc_eq_empty (not_lt.mpr h_emp)]
    rw [energySignedMeasureOn_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
      Measure.real_def, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
      Measure.restrict_apply measurableSet_Ioc, hemp_set, measure_empty, measure_empty,
      ENNReal.toReal_zero, sub_self]
    rw [Measure.restrict_restrict measurableSet_Ioc, hemp_set, Measure.restrict_empty,
      integral_zero_measure]
  · have h_sub_a : 0 ≤ max a 0 := le_max_right a 0
    have h_le_R : min b R ≤ R := min_le_right b R
    have hlhs : energySignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R (Set.Ioc a b) =
        energySignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R
            (Set.Ioc (max a 0) (min b R)) := by
      rw [energySignedMeasureOn_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
        Measure.toSignedMeasure_sub_apply measurableSet_Ioc, Measure.real_def, Measure.real_def,
        Measure.real_def, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Ioc, h_inter,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc (le_max_right a 0) (min_le_right b R))]
    rw [hlhs, energySignedMeasureOn_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht h_sub_a h_nonemp.le h_le_R,
      rightLim_energyPotential_sub_eq_setIntegral_half_sq_velocity hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht h_sub_a h_nonemp.le]
    rw [Measure.restrict_restrict measurableSet_Ioc, h_inter]

/-- Radon--Nikodym identity $dE = \frac{1}{2} u^2 \, dm$ on $(0, R]$: for every `t > 0` and
`R : ℝ`, the signed Radon--Nikodym derivative of `energySignedMeasureOn t ht R` with respect to
`(interiorMassMeasure t).restrict (Set.Ioc 0 R)` equals `(1 / 2) * (velocity · t) ^ 2` almost
everywhere. -/
theorem rnDeriv_energySignedMeasureOn_ae_eq_half_sq_velocity {t : ℝ} (ht : 0 < t) (R : ℝ) :
    SignedMeasure.rnDeriv
      (energySignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R)
      ((interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)) =ᵐ[
      (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)]
      fun x ↦ (1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2 := by
  have hint := integrable_half_sq_velocity_restrict_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht R
  refine (SignedMeasure.eq_rnDeriv 0 _ hint VectorMeasure.MutuallySingular.zero_left ?_).symm
  rw [zero_add]
  exact energySignedMeasureOn_eq_withDensityᵥ hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht R

/-- Distributional derivative / integration by parts identity $\partial_x E = \frac{1}{2} u^2 \, dm$
on $(0, \infty)$: for every `t > 0` and every `C¹` test function `φ : ℝ → ℝ` with compact support
in `(0, ∞)`,
`∫ x, φ x * ((1 / 2) * velocity x t ^ 2) ∂(interiorMassMeasure t) = -∫ x, deriv φ x * E(x, t)`.
-/
theorem integral_half_sq_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul
    {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_pos : tsupport φ ⊆ Set.Ioi 0) :
    (∫ x, φ x * ((1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2)
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      -∫ x, deriv φ x * energyPotential ρ₀ u₀ ρ_b u_b x t := by
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let f_p := energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  let f_n := energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  let ν_p := energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  let ν_n := energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht
  obtain ⟨hloc_m, hloc_p, hloc_n, hac_p, hac_n⟩ := energyMeasures_locallyFinite_and_ac hρ₀_meas
    hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hibp_p := integral_stieltjes_restrict_Ioi_eq_neg_integral_deriv_mul f_p hφ_diff hφ_supp
    hφ_pos
  have hibp_n := integral_stieltjes_restrict_Ioi_eq_neg_integral_deriv_mul f_n hφ_diff hφ_supp
    hφ_pos
  have hrn_p := MeasureTheory.integral_rnDeriv_smul hac_p (f := φ)
  have hrn_n := MeasureTheory.integral_rnDeriv_smul hac_n (f := φ)
  simp only [smul_eq_mul] at hrn_p hrn_n
  have hint_φ_p : Integrable (fun x ↦ (ν_p.rnDeriv μ_m x).toReal * φ x) μ_m :=
    (MeasureTheory.integrable_rnDeriv_smul_iff hac_p).mpr
      (hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp)
  have hint_φ_n : Integrable (fun x ↦ (ν_n.rnDeriv μ_m x).toReal * φ x) μ_m :=
    (MeasureTheory.integrable_rnDeriv_smul_iff hac_n).mpr
      (hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp)
  have hae_e := rnDeriv_energyPos_sub_energyNeg_ae_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hlhs : (∫ x, φ x * ((1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2) ∂μ_m) =
      (∫ x, φ x ∂ν_p) - ∫ x, φ x ∂ν_n := by
    rw [← hrn_p, ← hrn_n, ← MeasureTheory.integral_sub hint_φ_p hint_φ_n]
    refine MeasureTheory.integral_congr_ae (hae_e.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [← hx]; ring
  have hint_df_p := integrable_deriv_mul_stieltjes f_p hφ_diff hφ_supp
  have hint_df_n := integrable_deriv_mul_stieltjes f_n hφ_diff hφ_supp
  rw [hlhs]
  dsimp only [ν_p, ν_n]
  rw [energyPosMeasure_def, energyNegMeasure_def, hibp_p, hibp_n, neg_sub_neg,
    ← neg_sub, ← MeasureTheory.integral_sub hint_df_p hint_df_n]
  congr 1
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_eq_rightLim_energyPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht] with x hx
  have hsub := energyPosStieltjes_sub_energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  change f_p x - f_n x = _ at hsub
  rw [← mul_sub, hsub, hx]

end EnergyRadonDecomposition

end Papers.arxiv_2104_10537
