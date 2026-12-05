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
public import Papers.arxiv_2104_10537.MomentumMeasure

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Radon--Nikodym Momentum Law and Distributional Continuity Equation

This module constructs the local signed momentum measure `momentumSignedMeasureOn` on $(0, R]$,
proves its Radon--Nikodym identity $dq = u \, dm$ on $(0, R]$ and the integration-by-parts
formula $\int \varphi u \, dm = -\int \varphi_x q \, dx$ on $(0, \infty)$, and establishes the
distributional potential equation $\iint (\varphi_t m - \varphi u \, dm) = 0$ and the weak
continuity equation $\iint (\varphi_t + \varphi_x u) \, dm \, dt = 0$ on $(0, \infty)^2$
(`arXiv:2104.10537v1`) under standard Lean axioms.

## Main declarations

- `momentumSignedMeasureOn`, `momentumSignedMeasureOn_def`, `momentumSignedMeasureOn_Ioc`,
  `integrable_velocity_restrict_Ioc`, `momentumSignedMeasureOn_eq_withDensityᵥ`,
  `rnDeriv_momentumSignedMeasureOn_ae_eq_velocity`: local signed Stieltjes momentum measure on
  $(0, R]$, its exact `withDensityᵥ` representation, and $dq = u \, dm$ a.e.
- `integral_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul`: $C^1_c((0, \infty))$
  integration by parts $\int \varphi(x) u(x, t)\, dm(dx, t) = -\int \varphi'(x) q(x, t)\, dx$.
- `weak_system_m_first_eq`, `weak_continuity_eq_interiorMassMeasure`: weak potential continuity
  equation (`\eqref{e3.22}`, first equation of `\eqref{system_m}`) and weak continuity equation
  $\partial_t \rho + \partial_x (\rho u) = 0$ (`\eqref{e1.1}`) on $(0, \infty)^2$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Lemma `` part (i) (lines 928--983): `momentumSignedMeasureOn`,
    `rnDeriv_momentumSignedMeasureOn_ae_eq_velocity`,
    `integral_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul`.
  - Equation `\eqref{e3.22}` and first equations of `\eqref{system_m}` and `\eqref{e1.1}`
    (lines 80--84, 120--123, 1121--1127): `weak_system_m_first_eq`,
    `weak_continuity_eq_interiorMassMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Integration-by-Parts, Signed Measure, and Test-Box Helpers -/

section LocalHelpers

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

private lemma exists_compact_box_Ioi_prod {φ : ℝ × ℝ → ℝ}
    (hφ_supp : HasCompactSupport φ) (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, 0 < a₁ ∧ a₁ < b₁ ∧ 0 < a₂ ∧ a₂ < b₂ ∧
      tsupport φ ⊆ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ := by
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by simp [hemp]⟩
  · have hK : IsCompact (tsupport φ) := hφ_supp
    obtain ⟨p₁, hp₁, hmin₁⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨q₁, hq₁, hmax₁⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
    obtain ⟨p₂, hp₂, hmin₂⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨q₂, hq₂, hmax₂⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
    have hp₁_pos : 0 < p₁.1 := (hφ_pos hp₁).1
    have hp₂_pos : 0 < p₂.2 := (hφ_pos hp₂).2
    have hle₁ : p₁.1 ≤ q₁.1 := hmin₁ hq₁
    have hle₂ : p₂.2 ≤ q₂.2 := hmin₂ hq₂
    refine ⟨p₁.1 / 2, q₁.1 + 1, p₂.2 / 2, q₂.2 + 1, by linarith, by linarith,
      by linarith, by linarith, fun z hz ↦ Set.mem_prod.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · linarith [show p₁.1 ≤ z.1 from hmin₁ hz]
    · linarith [show z.1 ≤ q₁.1 from hmax₁ hz]
    · linarith [show p₂.2 ≤ z.2 from hmin₂ hz]
    · linarith [show z.2 ≤ q₂.2 from hmax₂ hz]

end LocalHelpers

/-! ### 2. Local Signed Momentum Measure, `dq = u dm`, and Weak Continuity -/

section RadonNikodymAndContinuity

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

/-- Finiteness of `(momentumPosMeasure t).restrict (Set.Ioc 0 R)`. -/
theorem isFiniteMeasure_momentumPos_restrict (t R : ℝ) :
    IsFiniteMeasure ((momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)) := by
  refine ⟨lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, momentumPosMeasure_def]
  exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp)

/-- Finiteness of `(momentumNegMeasure t).restrict (Set.Ioc 0 R)`. -/
theorem isFiniteMeasure_momentumNeg_restrict (t R : ℝ) :
    IsFiniteMeasure ((momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)) := by
  refine ⟨lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, momentumNegMeasure_def]
  exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp)

/-- Genuine local signed Stieltjes measure $dq(\cdot, t)$ on $(0, R]$, constructed directly from
the monotone variation decomposition of `momentumPotential` without reference to `velocity`. -/
noncomputable def momentumSignedMeasureOn (t R : ℝ) : SignedMeasure ℝ :=
  @Measure.toSignedMeasure _ _
    ((momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R))
    (isFiniteMeasure_momentumPos_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R) -
  @Measure.toSignedMeasure _ _
    ((momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R))
    (isFiniteMeasure_momentumNeg_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R)

/-- Unfolding equation for `momentumSignedMeasureOn`. -/
theorem momentumSignedMeasureOn_def (t R : ℝ) :
    momentumSignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R =
    @Measure.toSignedMeasure _ _
      ((momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R))
      (isFiniteMeasure_momentumPos_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R) -
    @Measure.toSignedMeasure _ _
      ((momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R))
      (isFiniteMeasure_momentumNeg_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R) := by rfl

/-- On every sub-interval `(a, b] ⊆ (0, R]` (`0 ≤ a ≤ b ≤ R`, `t ≥ 0`),
`momentumSignedMeasureOn t R (Set.Ioc a b) = q⁺(b, t) - q⁺(a, t)`. -/
theorem momentumSignedMeasureOn_Ioc {t R a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbR : b ≤ R) :
    momentumSignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R (Set.Ioc a b) =
      Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) b -
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) a := by
  have := isFiniteMeasure_momentumPos_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R
  have := isFiniteMeasure_momentumNeg_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R
  have hsub_R : Set.Ioc a b ⊆ Set.Ioc 0 R := fun z hz ↦ ⟨ha.trans_lt hz.1, hz.2.trans hbR⟩
  rw [momentumSignedMeasureOn_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
    Measure.real_def, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_self_of_subset_left hsub_R,
    momentumPosMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha,
    momentumNegMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha]
  let f_p := momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let f_n := momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (f_p.mono hab)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (f_n.mono hab)), sub_sub_sub_comm,
    momentumPosStieltjes_sub_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht b,
    momentumPosStieltjes_sub_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht a]

/-- Integrability of `velocity · t` against `(interiorMassMeasure t).restrict (Set.Ioc 0 R)` for
every `t > 0` and `R : ℝ`. -/
theorem integrable_velocity_restrict_Ioc {t : ℝ} (ht : 0 < t) (R : ℝ) :
    Integrable (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t)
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
  have hae_mem : ∀ᵐ x ∂μ_R, 0 < x := by
    dsimp only [μ_R]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hx.1
  refine (Integrable.of_bound hm_u.aestronglyMeasurable (velocitySupBound u₀ u_b) ?_).congr ?_
  · filter_upwards [hae_mem] with x hx
    rw [show (if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) = velocity ρ₀ u₀ ρ_b u_b x t from
      ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, Real.norm_eq_abs]
    have hb := abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hV_pos.le hV_pos hu₀_le hub_le hx.le ht
    rwa [max_self] at hb
  · filter_upwards [hae_mem] with x hx
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx.le h

/-- Exact signed-measure representation `momentumSignedMeasureOn t R = μ_R.withDensityᵥ (u · t)`
for every `t > 0` and `R : ℝ`. -/
theorem momentumSignedMeasureOn_eq_withDensityᵥ {t : ℝ} (ht : 0 < t) (R : ℝ) :
    momentumSignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R =
    ((interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict
          (Set.Ioc 0 R)).withDensityᵥ (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) := by
  have := isFiniteMeasure_momentumPos_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R
  have := isFiniteMeasure_momentumNeg_restrict hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R
  let μ_R := (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)
  have hint := integrable_velocity_restrict_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht R
  have := isFiniteMeasure_withDensity_ofReal hint.2
  have := isFiniteMeasure_withDensity_ofReal hint.neg.2
  rw [momentumSignedMeasureOn_def,
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hint]
  refine signedMeasure_ext_of_Ioc _ _ _ _ fun a b _ ↦ ?_
  rw [← withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hint,
    withDensityᵥ_apply hint measurableSet_Ioc, ← momentumSignedMeasureOn_def]
  have h_inter : Set.Ioc a b ∩ Set.Ioc 0 R = Set.Ioc (max a 0) (min b R) :=
    Set.Ioc_inter_Ioc
  rcases le_or_gt (min b R) (max a 0) with h_emp | h_nonemp
  · have hemp_set : Set.Ioc a b ∩ Set.Ioc 0 R = ∅ := by
      rw [h_inter, Set.Ioc_eq_empty (not_lt.mpr h_emp)]
    rw [momentumSignedMeasureOn_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
      Measure.real_def, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
      Measure.restrict_apply measurableSet_Ioc, hemp_set, measure_empty, measure_empty,
      ENNReal.toReal_zero, sub_self]
    rw [Measure.restrict_restrict measurableSet_Ioc, hemp_set, Measure.restrict_empty,
      integral_zero_measure]
  · have h_sub_a : 0 ≤ max a 0 := le_max_right a 0
    have h_le_R : min b R ≤ R := min_le_right b R
    have hlhs : momentumSignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R (Set.Ioc a b) =
        momentumSignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R
            (Set.Ioc (max a 0) (min b R)) := by
      rw [momentumSignedMeasureOn_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
        Measure.toSignedMeasure_sub_apply measurableSet_Ioc, Measure.real_def, Measure.real_def,
        Measure.real_def, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Ioc, h_inter,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc (le_max_right a 0) (min_le_right b R))]
    rw [hlhs, momentumSignedMeasureOn_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le h_sub_a h_nonemp.le h_le_R,
      rightLim_momentumPotential_sub_eq_setIntegral_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht h_sub_a h_nonemp.le]
    rw [Measure.restrict_restrict measurableSet_Ioc, h_inter]

/-- Radon--Nikodym identity $dq = u \, dm$ on $(0, R]$: for every `t > 0` and `R : ℝ`, the
signed Radon--Nikodym derivative of `momentumSignedMeasureOn t R` with respect to
`(interiorMassMeasure t).restrict (Set.Ioc 0 R)` equals `velocity · t` almost everywhere. -/
theorem rnDeriv_momentumSignedMeasureOn_ae_eq_velocity {t : ℝ} (ht : 0 < t) (R : ℝ) :
    SignedMeasure.rnDeriv
      (momentumSignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R)
      ((interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)) =ᵐ[
      (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)]
      fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t := by
  have hint := integrable_velocity_restrict_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht R
  refine (SignedMeasure.eq_rnDeriv 0 _ hint VectorMeasure.MutuallySingular.zero_left ?_).symm
  rw [zero_add]
  exact momentumSignedMeasureOn_eq_withDensityᵥ hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht R

/-- Distributional derivative / integration by parts identity $\partial_x q = u \, dm$ on
$(0, \infty)$: for every `t > 0` and every `C¹` test function `φ : ℝ → ℝ` with compact support in
`(0, ∞)`, `∫ x, φ x * velocity x t ∂(interiorMassMeasure t) = -∫ x, deriv φ x * q(x, t)`. -/
theorem integral_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0) :
    (∫ x, φ x * velocity ρ₀ u₀ ρ_b u_b x t
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      -∫ x, deriv φ x * momentumPotential ρ₀ u₀ ρ_b u_b x t := by
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let f_p := momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let f_n := momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let ν_p := momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let ν_n := momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hsum := momentumPosMeasure_add_momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
  set c : ℝ≥0 := Real.toNNReal (velocitySupBound u₀ u_b)
  have hloc_m : IsLocallyFiniteMeasure μ_m := by
    have := isLocallyFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    exact Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  have hloc_c : IsLocallyFiniteMeasure ((c : ℝ≥0∞) • μ_m) :=
    Measure.isLocallyFiniteMeasure_smul μ_m ENNReal.coe_ne_top
  have hle_p : ν_p ≤ (c : ℝ≥0∞) • μ_m :=
    (Measure.le_add_right le_rfl).trans (by simpa [NNReal.smul_def] using hsum.le)
  have hle_n : ν_n ≤ (c : ℝ≥0∞) • μ_m :=
    (Measure.le_add_left le_rfl).trans (by simpa [NNReal.smul_def] using hsum.le)
  have hloc_p : IsLocallyFiniteMeasure ν_p := Measure.isLocallyFiniteMeasure_of_le hle_p
  have hloc_n : IsLocallyFiniteMeasure ν_n := Measure.isLocallyFiniteMeasure_of_le hle_n
  have hibp_p := integral_stieltjes_restrict_Ioi_eq_neg_integral_deriv_mul f_p hφ_diff hφ_supp
    hφ_pos
  have hibp_n := integral_stieltjes_restrict_Ioi_eq_neg_integral_deriv_mul f_n hφ_diff hφ_supp
    hφ_pos
  have hrn_p := MeasureTheory.integral_rnDeriv_smul
    (hle_p.absolutelyContinuous.trans Measure.smul_absolutelyContinuous) (f := φ)
  have hrn_n := MeasureTheory.integral_rnDeriv_smul
    (hle_n.absolutelyContinuous.trans Measure.smul_absolutelyContinuous) (f := φ)
  simp only [smul_eq_mul] at hrn_p hrn_n
  have hint_φ_p : Integrable (fun x ↦ (ν_p.rnDeriv μ_m x).toReal * φ x) μ_m :=
    (MeasureTheory.integrable_rnDeriv_smul_iff
      (hle_p.absolutelyContinuous.trans Measure.smul_absolutelyContinuous)).mpr
      (hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp)
  have hint_φ_n : Integrable (fun x ↦ (ν_n.rnDeriv μ_m x).toReal * φ x) μ_m :=
    (MeasureTheory.integrable_rnDeriv_smul_iff
      (hle_n.absolutelyContinuous.trans Measure.smul_absolutelyContinuous)).mpr
      (hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp)
  have hae_u := rnDeriv_momentumPos_sub_momentumNeg_ae_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hlhs : (∫ x, φ x * velocity ρ₀ u₀ ρ_b u_b x t ∂μ_m) =
      (∫ x, φ x ∂ν_p) - ∫ x, φ x ∂ν_n := by
    rw [← hrn_p, ← hrn_n, ← MeasureTheory.integral_sub hint_φ_p hint_φ_n]
    refine MeasureTheory.integral_congr_ae (hae_u.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [← hx]; ring
  have hint_df_p := integrable_deriv_mul_stieltjes f_p hφ_diff hφ_supp
  have hint_df_n := integrable_deriv_mul_stieltjes f_n hφ_diff hφ_supp
  rw [hlhs]
  dsimp only [ν_p, ν_n]
  rw [momentumPosMeasure_def, momentumNegMeasure_def, hibp_p, hibp_n, neg_sub_neg,
    ← neg_sub, ← MeasureTheory.integral_sub hint_df_p hint_df_n]
  congr 1
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_eq_rightLim_momentumPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le] with x hx
  have hsub := momentumPosStieltjes_sub_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le x
  change f_p x - f_n x = _ at hsub
  rw [← mul_sub, hsub, hx]

/-- First equation of the potential-measure system `\eqref{system_m}` (`\eqref{e3.22}`): for every
`C²` test function `φ : ℝ × ℝ → ℝ` with compact support contained in `(0, ∞)²`,
`(∫ p, ∂_t φ(p) * m(p.1, p.2)) - (∫ t in Ioi 0, ∫ x, φ(x, t) * u(x, t) ∂(interiorMassMeasure t))
= 0`. -/
theorem weak_system_m_first_eq {φ : ℝ × ℝ → ℝ} (hφ_diff : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    (∫ p, fderiv ℝ φ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2) -
      (∫ t in Set.Ioi 0, ∫ x, φ (x, t) * velocity ρ₀ u₀ ρ_b u_b x t
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) = 0 := by
  have hpot := integral_fderiv_massPotential_add_momentumPotential_eq_zero hρ₀_meas hu₀_meas
    hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hφ_diff hφ_supp
    hφ_pos
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hsupp⟩ :=
    exists_compact_box_Ioi_prod hφ_supp hφ_pos
  have hfderiv_zero : ∀ p ∉ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂, fderiv ℝ φ p = 0 := fun p hp ↦ by
    have hnot : p ∉ tsupport φ := fun hm ↦
      hp ⟨⟨(hsupp hm).1.1, (hsupp hm).1.2.le⟩, ⟨(hsupp hm).2.1, (hsupp hm).2.2.le⟩⟩
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      (by filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with _ hw
          exact image_eq_zero_of_notMem_tsupport hw)).fderiv
  have hφ_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_diff.fderiv_right (by norm_num)
  let Q : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2
  have hQ_int : Integrable Q volume := by
    have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
    set V := velocitySupBound u₀ u_b
    set Cq := max (|momentumPotential ρ₀ u₀ ρ_b u_b 0 a₂| +
        V * (massPotential ρ₀ u₀ ρ_b u_b b₁ a₂ - massPotential ρ₀ u₀ ρ_b u_b 0 a₂))
      (|momentumPotential ρ₀ u₀ ρ_b u_b 0 b₂| +
        V * (massPotential ρ₀ u₀ ρ_b u_b b₁ b₂ - massPotential ρ₀ u₀ ρ_b u_b 0 b₂))
    have hclamp : Measurable (fun p : ℝ × ℝ ↦
        (⟨(p.1, max 0 p.2), trivial, le_max_left 0 p.2⟩ :
          ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)))) :=
      ((continuous_fst.prodMk (continuous_const.max continuous_snd)).subtype_mk
        fun p ↦ ⟨trivial, le_max_left 0 p.2⟩).measurable
    have hQ_meas : Measurable (fun p : ℝ × ℝ ↦
        fderiv ℝ φ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 (max 0 p.2)) :=
      (hφ_c1.continuous.clm_apply continuous_const).measurable.mul
        ((measurable_momentumPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp hclamp)
    have hcont_fd : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      hφ_c1.continuous.clm_apply continuous_const
    have hcomp_fd : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      HasCompactSupport.of_support_subset_isCompact hK_box fun p hp ↦ by
        by_contra hnot
        have hf0 : fderiv ℝ φ p = 0 := hfderiv_zero p fun hm ↦
          hnot ⟨⟨hm.1.1.le, hm.1.2⟩, ⟨hm.2.1.le, hm.2.2⟩⟩
        exact hp (by simp [hf0])
    refine ((hcont_fd.norm.integrable_of_hasCompactSupport hcomp_fd.norm).mul_const Cq).mono'
      (hQ_meas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
        · simp [Q, max_eq_right (ha₂.le.trans hp.2.1)]
        · have hf0 : fderiv ℝ φ p = 0 := hfderiv_zero p fun hm ↦
            hp ⟨⟨hm.1.1.le, hm.1.2⟩, ⟨hm.2.1.le, hm.2.2⟩⟩
          simp [Q, hf0]))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    · have hx_pos : 0 < p.1 := ha₁.trans_le hp.1.1
      have hanti := antitone_momentumPotential_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos
      have hq_a₂ : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 a₂| ≤ Cq := by
        have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
          hx_pos.le (t := a₂)
        rw [max_self] at hb
        have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd a₂ hp.1.2
        have hV0 : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
        refine (le_trans ?_ (le_max_left _ _))
        linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b p.1 a₂)
          (momentumPotential ρ₀ u₀ ρ_b u_b 0 a₂), mul_le_mul_of_nonneg_left hm_le hV0]
      have hq_b₂ : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 b₂| ≤ Cq := by
        have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
          hx_pos.le (t := b₂)
        rw [max_self] at hb
        have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd b₂ hp.1.2
        have hV0 : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
        refine (le_trans ?_ (le_max_right _ _))
        linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b p.1 b₂)
          (momentumPotential ρ₀ u₀ ρ_b u_b 0 b₂), mul_le_mul_of_nonneg_left hm_le hV0]
      have hq_t : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ Cq := abs_le.mpr
        ⟨by linarith [hanti hp.2.2, (abs_le.mp hq_b₂).1],
          by linarith [hanti hp.2.1, (abs_le.mp hq_a₂).2]⟩
      dsimp only [Q]
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs ((fderiv ℝ φ p) (1, 0))]
      exact mul_le_mul_of_nonneg_left hq_t (norm_nonneg _)
    · have hf0 : fderiv ℝ φ p = 0 := hfderiv_zero p fun hm ↦
        hp ⟨⟨hm.1.1.le, hm.1.2⟩, ⟨hm.2.1.le, hm.2.2⟩⟩
      simp [Q, hf0]
  have hfub : (∫ p, Q p) = ∫ t in Set.Ioi 0, ∫ x, Q (x, t) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm Q hQ_int,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      have hz : ∀ x, Q (x, t) = 0 := fun x ↦ by
        have hf0 : fderiv ℝ φ (x, t) = 0 := hfderiv_zero (x, t) fun hm ↦
          ht (Set.mem_Ioi.mpr (ha₂.trans hm.2.1))
        simp [Q, hf0]
      simp [hz]
  have hslice : ∀ t ∈ Set.Ioi (0 : ℝ), (∫ x, Q (x, t)) =
      -∫ x, φ (x, t) * velocity ρ₀ u₀ ρ_b u_b x t
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
    intro t ht
    let φ_t : ℝ → ℝ := fun x ↦ φ (x, t)
    have hφt_diff : ContDiff ℝ 1 φ_t :=
      (hφ_diff.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
    have hsub_supp : tsupport φ_t ⊆ Set.Icc a₁ b₁ := fun x hx ↦ by
      have hm := hsupp (tsupport_comp_subset_preimage φ
        (continuous_id.prodMk continuous_const) hx)
      exact ⟨hm.1.1.le, hm.1.2.le⟩
    have hφt_supp : HasCompactSupport φ_t :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans hsub_supp)
    have hφt_pos : tsupport φ_t ⊆ Set.Ioi 0 := fun x hx ↦ ha₁.trans_le (hsub_supp hx).1
    have hibp := integral_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hφt_diff
      hφt_supp hφt_pos
    rw [hibp, neg_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hd : HasDerivAt φ_t (fderiv ℝ φ (x, t) (1, 0)) x :=
      ((hφ_diff.of_le one_le_two).differentiable (by norm_num)).differentiableAt.hasFDerivAt
        (x := (x, t)).comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t)) |>.congr_deriv (by simp)
    dsimp only [Q]; rw [hd.deriv]
  change (∫ p, fderiv ℝ φ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2) + ∫ p, Q p = 0 at hpot
  rw [hfub, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hslice,
    MeasureTheory.integral_neg] at hpot
  linarith

/-- Distributional continuity equation $\partial_t \rho + \partial_x (\rho u) = 0$ on
$(0, \infty)^2$ (first eq of `\eqref{e1.1}`): for every `C³` test function `φ : ℝ × ℝ → ℝ`
compactly supported in `(0, ∞)²`,
`∫ t in Ioi 0, (∫ x, (∂_t φ(x, t) + ∂_x φ(x, t) * u(x, t)) ∂(interiorMassMeasure t)) = 0`. -/
theorem weak_continuity_eq_interiorMassMeasure {φ : ℝ × ℝ → ℝ} (hφ_diff : ContDiff ℝ 3 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    (∫ t in Set.Ioi 0,
      ∫ x, (fderiv ℝ φ (x, t) (0, 1) +
        fderiv ℝ φ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t)
          ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) = 0 := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0)
  have hφ_fderiv_c2 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ_diff.fderiv_right (by norm_num)
  have hψ_diff : ContDiff ℝ 2 ψ := hφ_fderiv_c2.clm_apply contDiff_const
  have hsupp_sub : Function.support ψ ⊆ tsupport φ := fun p hp ↦ by
    by_contra hnot
    have hf0 : fderiv ℝ φ p = 0 :=
      ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
        (by filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with _ hw
            exact image_eq_zero_of_notMem_tsupport hw)).fderiv
    exact hp (by simp [ψ, hf0])
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp hsupp_sub
  have hψ_pos : tsupport ψ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    (closure_minimal hsupp_sub (isClosed_tsupport φ)).trans hφ_pos
  have hsys := weak_system_m_first_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hψ_diff hψ_supp hψ_pos
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hsupp⟩ :=
    exists_compact_box_Ioi_prod hφ_supp hφ_pos
  let M_term : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ ψ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2
  have hM_zero : ∀ p ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, fderiv ℝ ψ p = 0 := fun p hp ↦ by
    have hnot : p ∉ tsupport ψ := fun hm ↦ by
      have h := hsupp (closure_minimal hsupp_sub (isClosed_tsupport φ) hm)
      exact hp ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      (by filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with _ hw
          exact image_eq_zero_of_notMem_tsupport hw)).fderiv
  have hM_int : Integrable M_term volume := by
    have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
    have hcont_fd : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p (0, 1)) :=
      (hψ_diff.fderiv_right (by norm_num) : ContDiff ℝ 1 (fderiv ℝ ψ)).continuous.clm_apply
        continuous_const
    have hcomp_fd : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p (0, 1)) :=
      HasCompactSupport.of_support_subset_isCompact hK_box fun p hp ↦ by
        by_contra hnot; exact hp (by simp [hM_zero p hnot])
    have hclamp : Measurable (fun p : ℝ × ℝ ↦
        (⟨(p.1, max 0 p.2), trivial, le_max_left 0 p.2⟩ :
          ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)))) :=
      ((continuous_fst.prodMk (continuous_const.max continuous_snd)).subtype_mk
        fun p ↦ ⟨trivial, le_max_left 0 p.2⟩).measurable
    have hM_meas : Measurable (fun p : ℝ × ℝ ↦
        fderiv ℝ ψ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 (max 0 p.2)) :=
      hcont_fd.measurable.mul
        ((measurable_massPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp hclamp)
    obtain ⟨Kμ, hKμ⟩ := exists_lipschitzOnWith_combinedPotential_Icc hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (b₁ + 1) b₂
    set Cm := max (∫ η in (0 : ℝ)..b₂, ρ_b η * u_b η) (Kμ : ℝ)
    have hCm0 : 0 ≤ Cm := le_trans (NNReal.coe_nonneg Kμ) (le_max_right _ _)
    refine ((hcont_fd.norm.integrable_of_hasCompactSupport hcomp_fd.norm).mul_const Cm).mono'
      (hM_meas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
        · simp [M_term, max_eq_right (ha₂.le.trans hp.2.1)]
        · simp [M_term, hM_zero p hp]))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    · have hx_pos : 0 < p.1 := ha₁.trans_le hp.1.1
      have ht0 : 0 ≤ p.2 := ha₂.le.trans hp.2.1
      have hm_low : -∫ η in (0 : ℝ)..b₂, ρ_b η * u_b η ≤
          massPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
        have hm0 : massPotential ρ₀ u₀ ρ_b u_b 0 p.2 ≤
            massPotential ρ₀ u₀ ρ_b u_b p.1 p.2 :=
          monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd p.2 hx_pos.le
        rw [massPotential_zero] at hm0
        have hτ_le := (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          le_rfl p.2).trans (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          le_rfl ht0)
        have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl p.2
        have hint_b := intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd
          le_rfl (ha₂.le.trans hab₂.le)
        have hmono_b : ∫ η in (0 : ℝ)..tauMin ρ_b u_b 0 p.2, ρ_b η * u_b η ≤
            ∫ η in (0 : ℝ)..b₂, ρ_b η * u_b η :=
          intervalIntegral.integral_mono_interval le_rfl hτ0 (hτ_le.trans hp.2.2)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
                exact mul_nonneg (hρb_pos η hη.1.le).le (hub_pos η hη.1.le).le) hint_b
        linarith
      have hm_up : massPotential ρ₀ u₀ ρ_b u_b p.1 p.2 ≤ (Kμ : ℝ) := by
        have hsub := (combinedPotential_sub_space_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos (by linarith : 0 < p.1 + 1)
          p.2).2
        have hp_mem : (p.1, p.2) ∈ Set.Icc 0 (b₁ + 1) ×ˢ Set.Icc 0 b₂ :=
          ⟨⟨hx_pos.le, by linarith [hp.1.2]⟩, ⟨ht0, hp.2.2⟩⟩
        have hp1_mem : (p.1 + 1, p.2) ∈ Set.Icc 0 (b₁ + 1) ×ˢ Set.Icc 0 b₂ :=
          ⟨⟨by linarith [hx_pos], by linarith [hp.1.2]⟩, ⟨ht0, hp.2.2⟩⟩
        have hdist := hKμ.dist_le_mul (p.1 + 1, p.2) hp1_mem (p.1, p.2) hp_mem
        have hd_pt : dist (p.1 + 1, p.2) (p.1, p.2) = 1 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          norm_num
        rw [hd_pt, mul_one, Real.dist_eq] at hdist
        have hneg : combinedPotential ρ₀ u₀ ρ_b u_b (p.1 + 1) p.2 -
            combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2 ≤
            -massPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
          linarith
        linarith [neg_abs_le (combinedPotential ρ₀ u₀ ρ_b u_b (p.1 + 1) p.2 -
          combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2)]
      have hb_m : |massPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ Cm :=
        abs_le.mpr ⟨by linarith [le_max_left (∫ η in (0 : ℝ)..b₂, ρ_b η * u_b η) (Kμ : ℝ)],
          by linarith [le_max_right (∫ η in (0 : ℝ)..b₂, ρ_b η * u_b η) (Kμ : ℝ)]⟩
      dsimp only [M_term]
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs ((fderiv ℝ ψ p) (0, 1))]
      exact mul_le_mul_of_nonneg_left hb_m (norm_nonneg _)
    · simp [M_term, hM_zero p hp]
  have hfub_M : (∫ p, M_term p) = ∫ t in Set.Ioi 0, ∫ x, M_term (x, t) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm M_term hM_int,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      have hz : ∀ x, M_term (x, t) = 0 := fun x ↦ by
        have hf0 : fderiv ℝ ψ (x, t) = 0 := hM_zero (x, t) fun hm ↦
          ht (Set.mem_Ioi.mpr (ha₂.trans_le hm.2.1))
        simp [M_term, hf0]
      simp [hz]
  have hslice_M : ∀ t ∈ Set.Ioi (0 : ℝ), (∫ x, M_term (x, t)) =
      -∫ x, fderiv ℝ φ (x, t) (0, 1)
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
    intro t ht
    let η_t : ℝ → ℝ := fun x ↦ fderiv ℝ φ (x, t) (0, 1)
    have hη_diff : ContDiff ℝ 1 η_t :=
      ((hφ_fderiv_c2.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)).clm_apply
        contDiff_const
    have hsupp_η : Function.support η_t ⊆ Set.Icc a₁ b₁ := fun x hx ↦ by
      by_contra hnot
      have hp_not : (x, t) ∉ tsupport φ := fun hm ↦
        hnot ⟨(hsupp hm).1.1.le, (hsupp hm).1.2.le⟩
      have hf0 : fderiv ℝ φ (x, t) = 0 :=
        ((hasFDerivAt_const (0 : ℝ) (x, t)).congr_of_eventuallyEq
          (by filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp_not] with _ hw
              exact image_eq_zero_of_notMem_tsupport hw)).fderiv
      exact hx (by simp [η_t, hf0])
    have hη_supp : HasCompactSupport η_t :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_η
    have hη_pos : tsupport η_t ⊆ Set.Ioi 0 := fun x hx ↦
      ha₁.trans_le ((closure_minimal hsupp_η isCompact_Icc.isClosed) hx).1
    have hibp := integral_interiorMassMeasure_eq_neg_integral_deriv_mul hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hη_diff
      hη_supp hη_pos
    rw [hibp, neg_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hd_η : HasDerivAt η_t (fderiv ℝ (fderiv ℝ φ) (x, t) (1, 0) (0, 1)) x :=
      (((hφ_fderiv_c2.of_le one_le_two).differentiable (by norm_num)).differentiableAt.hasFDerivAt
        (x := (x, t)).comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t))).clm_apply
        (hasDerivAt_const x ((0 : ℝ), (1 : ℝ))) |>.congr_deriv (by simp)
    have hd_ψ : fderiv ℝ ψ (x, t) (0, 1) = fderiv ℝ (fderiv ℝ φ) (x, t) (0, 1) (1, 0) := by
      have hf : HasFDerivAt ψ ((fderiv ℝ (fderiv ℝ φ) (x, t)).flip (1, 0)) (x, t) :=
        (((hφ_fderiv_c2.of_le one_le_two).differentiable (by norm_num)).differentiableAt.hasFDerivAt
          (x := (x, t))).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (x, t))
          |>.congr_fderiv (by simp)
      simpa using DFunLike.congr_fun hf.fderiv (0, 1)
    have hsymm : fderiv ℝ (fderiv ℝ φ) (x, t) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ φ) (x, t) (1, 0) (0, 1) :=
      ((hφ_diff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt.isSymmSndFDerivAt
        (by simp)).eq (0, 1) (1, 0)
    dsimp only [M_term]; rw [hd_ψ, hsymm, hd_η.deriv]
  change (∫ p, M_term p) - _ = 0 at hsys
  rw [hfub_M, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hslice_M,
    MeasureTheory.integral_neg] at hsys
  have hcombine : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ x, (fderiv ℝ φ (x, t) (0, 1) +
          fderiv ℝ φ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t)
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      (∫ x, fderiv ℝ φ (x, t) (0, 1)
          ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) +
        (∫ x, ψ (x, t) * velocity ρ₀ u₀ ρ_b u_b x t
          ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
    intro t ht
    let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    have hloc_m : IsLocallyFiniteMeasure μ_m := by
      have := isLocallyFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
      exact Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
    have hsupp₁ : HasCompactSupport (fun x ↦ fderiv ℝ φ (x, t) (0, 1)) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦ by
        by_contra hnot
        have hp_not : (x, t) ∉ tsupport φ := fun hm ↦
          hnot ⟨(hsupp hm).1.1.le, (hsupp hm).1.2.le⟩
        have hf0 : fderiv ℝ φ (x, t) = 0 :=
          ((hasFDerivAt_const (0 : ℝ) (x, t)).congr_of_eventuallyEq
            (by filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp_not] with _ hw
                exact image_eq_zero_of_notMem_tsupport hw)).fderiv
        exact hx (by simp [hf0])
    have hint₁ : Integrable (fun x ↦ fderiv ℝ φ (x, t) (0, 1)) μ_m :=
      (((hφ_fderiv_c2.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const).integrable_of_hasCompactSupport hsupp₁)
    have hsupp₂ : Function.support (fun x ↦ ψ (x, t) * velocity ρ₀ u₀ ρ_b u_b x t) ⊆
        Set.Ioc 0 b₁ := fun x hx ↦ by
      have hψ_ne : ψ (x, t) ≠ 0 := fun h0 ↦ hx (by simp [h0])
      have hm := hsupp (hsupp_sub hψ_ne)
      exact ⟨ha₁.trans hm.1.1, hm.1.2.le⟩
    have hint₂ : Integrable (fun x ↦ ψ (x, t) * velocity ρ₀ u₀ ρ_b u_b x t) μ_m := by
      refine (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp₂).mp ?_
      have hcont_ψ : ContinuousOn (fun x ↦ ψ (x, t)) (Set.Icc 0 b₁) :=
        (hψ_diff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      obtain ⟨Cψ, hCψ⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
        (isCompact_Icc.image_of_continuousOn hcont_ψ).isBounded
      have hint_u := integrable_velocity_restrict_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht b₁
      have hmeas_prod : Measurable (fun x ↦ ψ (x, t) *
          if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) :=
        (hψ_diff.continuous.comp (continuous_id.prodMk (continuous_const (y := t)))).measurable.mul
          (measurable_ite_velocity_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le)
      refine (hint_u.norm.const_mul (max 0 Cψ)).mono'
        (hmeas_prod.aestronglyMeasurable.congr
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              have hite : (if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) =
                  velocity ρ₀ u₀ ρ_b u_b x t := ite_eq_left_iff.mpr fun h ↦ absurd hx.1.le h
              rw [hite]))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hm_img := hCψ ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm_img
      exact mul_le_mul_of_nonneg_right (hm_img.trans (le_max_right 0 Cψ)) (abs_nonneg _)
    exact MeasureTheory.integral_add hint₁ hint₂
  have hint_t₁ : IntegrableOn (fun t ↦ ∫ x, fderiv ℝ φ (x, t) (0, 1)
      ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) (Set.Ioi 0) volume := by
    rw [Measure.volume_eq_prod] at hM_int
    have hsub := hM_int.integral_prod_right.integrableOn (s := Set.Ioi 0)
    exact hsub.neg.congr_fun
      (fun t ht ↦ by dsimp only [Pi.neg_apply]; rw [hslice_M t ht, neg_neg])
      measurableSet_Ioi
  have hint_t₂ : IntegrableOn (fun t ↦ ∫ x, ψ (x, t) * velocity ρ₀ u₀ ρ_b u_b x t
      ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) (Set.Ioi 0) volume := by
    let Qψ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ ψ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2
    obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
    set V := velocitySupBound u₀ u_b
    set Cq := max (|momentumPotential ρ₀ u₀ ρ_b u_b 0 a₂| +
        V * (massPotential ρ₀ u₀ ρ_b u_b b₁ a₂ - massPotential ρ₀ u₀ ρ_b u_b 0 a₂))
      (|momentumPotential ρ₀ u₀ ρ_b u_b 0 b₂| +
        V * (massPotential ρ₀ u₀ ρ_b u_b b₁ b₂ - massPotential ρ₀ u₀ ρ_b u_b 0 b₂))
    have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
    have hcont_fd : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p (1, 0)) :=
      (hψ_diff.fderiv_right (by norm_num) : ContDiff ℝ 1 (fderiv ℝ ψ)).continuous.clm_apply
        continuous_const
    have hcomp_fd : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p (1, 0)) :=
      HasCompactSupport.of_support_subset_isCompact hK_box fun p hp ↦ by
        by_contra hnot; exact hp (by simp [hM_zero p hnot])
    have hclamp : Measurable (fun p : ℝ × ℝ ↦
        (⟨(p.1, max 0 p.2), trivial, le_max_left 0 p.2⟩ :
          ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)))) :=
      ((continuous_fst.prodMk (continuous_const.max continuous_snd)).subtype_mk
        fun p ↦ ⟨trivial, le_max_left 0 p.2⟩).measurable
    have hQψ_meas : Measurable (fun p : ℝ × ℝ ↦
        fderiv ℝ ψ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 (max 0 p.2)) :=
      hcont_fd.measurable.mul
        ((measurable_momentumPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp hclamp)
    have hQψ_int : Integrable Qψ volume := by
      refine ((hcont_fd.norm.integrable_of_hasCompactSupport hcomp_fd.norm).mul_const Cq).mono'
        (hQψ_meas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun p ↦ by
          by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
          · simp [Qψ, max_eq_right (ha₂.le.trans hp.2.1)]
          · simp [Qψ, hM_zero p hp]))
        (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
      · have hx_pos : 0 < p.1 := ha₁.trans_le hp.1.1
        have hanti := antitone_momentumPotential_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos
        have hV0 : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
        have hq_a₂ : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 a₂| ≤ Cq := by
          have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
            hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
            hx_pos.le (t := a₂)
          rw [max_self] at hb
          have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd a₂ hp.1.2
          refine le_trans ?_ (le_max_left _ _)
          linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b p.1 a₂)
            (momentumPotential ρ₀ u₀ ρ_b u_b 0 a₂), mul_le_mul_of_nonneg_left hm_le hV0]
        have hq_b₂ : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 b₂| ≤ Cq := by
          have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
            hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
            hx_pos.le (t := b₂)
          rw [max_self] at hb
          have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd b₂ hp.1.2
          refine le_trans ?_ (le_max_right _ _)
          linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b p.1 b₂)
            (momentumPotential ρ₀ u₀ ρ_b u_b 0 b₂), mul_le_mul_of_nonneg_left hm_le hV0]
        have hq_t : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ Cq := abs_le.mpr
          ⟨by linarith [hanti hp.2.2, (abs_le.mp hq_b₂).1],
            by linarith [hanti hp.2.1, (abs_le.mp hq_a₂).2]⟩
        dsimp only [Qψ]
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs ((fderiv ℝ ψ p) (1, 0))]
        exact mul_le_mul_of_nonneg_left hq_t (norm_nonneg _)
      · simp [Qψ, hM_zero p hp]
    rw [Measure.volume_eq_prod] at hQψ_int
    have hsub := hQψ_int.integral_prod_right.integrableOn (s := Set.Ioi 0)
    refine hsub.neg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    let ψ_t : ℝ → ℝ := fun x ↦ ψ (x, t)
    have hψt_diff : ContDiff ℝ 1 ψ_t :=
      (hψ_diff.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
    have hsub_s : Function.support ψ_t ⊆ Set.Icc a₁ b₁ := fun x hx ↦ by
      have hm := hsupp (hsupp_sub hx)
      exact ⟨hm.1.1.le, hm.1.2.le⟩
    have hψt_supp : HasCompactSupport ψ_t :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub_s
    have hψt_pos : tsupport ψ_t ⊆ Set.Ioi 0 := fun x hx ↦
      ha₁.trans_le ((closure_minimal hsub_s isCompact_Icc.isClosed) hx).1
    rw [integral_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hψt_diff
      hψt_supp hψt_pos]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hd : HasDerivAt ψ_t (fderiv ℝ ψ (x, t) (1, 0)) x := by
      have hf := ((hψ_diff.of_le one_le_two).differentiable (by norm_num)).differentiableAt
        (x := (x, t)).hasFDerivAt
      have hcomp := hf.comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t))
      refine hcomp.congr_deriv ?_
      change (fderiv ℝ ψ (x, t)) (1, 0) = (fderiv ℝ ψ (x, t)) (1, 0)
      rfl
    dsimp only [Qψ]; rw [hd.deriv]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcombine,
    MeasureTheory.integral_add hint_t₁ hint_t₂]
  linarith

end RadonNikodymAndContinuity

end Papers.arxiv_2104_10537
