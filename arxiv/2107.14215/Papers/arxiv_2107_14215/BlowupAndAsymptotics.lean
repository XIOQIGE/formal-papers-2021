module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Pan Shi, Julian Adamek,
   Martin Kunz, Peter Wittwer, "A new nonlinear instability for scalar fields", arXiv:2107.14215
   (v2), https://arxiv.org/abs/2107.14215, DOI: https://doi.org/10.1103/PhysRevD.105.L021304.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14215.ReductionAndODE

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Finite-Time Blow-Up, Gamma Evaluation, Critical Exponents, and Non-Quadratic Asymptotics

This module completes the formalization of Section "Mathematical results"
(``, `Blowup-PRL/main.tex:289-343`) of
*A new non-linear instability for scalar fields* (`arXiv:2107.14215v2`).

## Main declarations

* `Papers.arxiv_2107_14215.blowupRescaledVar_cubed` and
  `Papers.arxiv_2107_14215.quadrature_change_of_variables`: the dimensionless substitution
  $s(\kappa) = (\frac{8}{3 C})^{1/3} \kappa$ satisfying $s^3 = \frac{8}{3} \frac{\kappa^3}{C}$ and
  transforming the quadrature integral `` (`Blowup-PRL/main.tex:287-292`).
* `Papers.arxiv_2107_14215.integrableOn_inv_sqrt_one_add_cube_Ioi`,
  `Papers.arxiv_2107_14215.blowupTimeBound_pos`,
  `Papers.arxiv_2107_14215.time_le_blowupTimeBound`, and
  `Papers.arxiv_2107_14215.not_exists_global_solution_curvatureODE`: convergence of
  $\int_{s_0}^\infty \frac{ds}{\sqrt{1 + s^3}}$, positivity and finiteness of the blow-up time
  bound $\tau \le \tau_b$ (``), and non-existence of global-in-time $C^2$
  solutions on $[0, \infty)$ for $\kappa'(0) > 0$, $C > 0$ (`Blowup-PRL/main.tex:289-293`).
* `Papers.arxiv_2107_14215.integral_Ioi_zero_inv_sqrt_one_add_cube`,
  `Papers.arxiv_2107_14215.blowupTimeBound_zero_eq_cosmologicalBlowupTime`, and
  `Papers.arxiv_2107_14215.eq_cosmologicalBlowupTime_of_tendsto_atTop`: evaluation of
  $\int_0^\infty \frac{ds}{\sqrt{1 + s^3}} = \frac{1}{3} B(\frac{1}{3}, \frac{1}{6}) =
  \frac{2 \Gamma(1/3) \Gamma(7/6)}{\sqrt{\pi}}$, the closed-form cosmological blow-up time
  ``, and exact identification $\tau_b = \mathrm{cosmologicalBlowupTime}\;
  (\kappa'(0))$ for any cosmological solution blowing up at $\tau_b$
  (`Blowup-PRL/main.tex:294-297`).
* `Papers.arxiv_2107_14215.strictAntiOn_cosmologicalBlowupTime_Ioi`: strict monotonic decrease
  of $\tau_b \propto \kappa'(0)^{-1/3}$ with initial curvature growth rate
  (`Blowup-PRL/main.tex:307-309`).
* `Papers.arxiv_2107_14215.blowupCurvatureProfile_satisfiesCurvatureODEOn`,
  `Papers.arxiv_2107_14215.blowupCurvatureProfile_critical_exponent_limit`,
  `Papers.arxiv_2107_14215.integral_Ioi_inv_sqrt_eight_thirds_cube`,
  `Papers.arxiv_2107_14215.tendsto_sub_sq_mul_of_tendsto_atTop`, and
  `Papers.arxiv_2107_14215.tendsto_div_blowupCurvatureProfile_of_tendsto_atTop`: verification that
  $\kappa(\tau) = \frac{3}{2(\tau - \tau_b)^2}$ (``) solves
  $\kappa'' = 4 \kappa^2$, the asymptotic tail integral
  $\int_\kappa^\infty \frac{du}{\sqrt{\frac{8}{3} u^3}} = \sqrt{\frac{3}{2}} \kappa^{-1/2}$, and
  the universal critical-exponent-$2$ blow-up asymptotic
  $(\tau_b - \tau)^2 \kappa(\tau) \to \frac{3}{2}$ as $\tau \to \tau_b^-$ for all blowing-up
  solutions (`Blowup-PRL/main.tex:298-302`).
* `Papers.arxiv_2107_14215.quarticRadialExpansion_pde_residual`,
  `Papers.arxiv_2107_14215.criticalExponentBeta_quadratic_eq`,
  `Papers.arxiv_2107_14215.criticalExponentBeta_bounds`,
  `Papers.arxiv_2107_14215.leadingQuadraticCoeff_satisfies_ode`,
  `Papers.arxiv_2107_14215.not_literalLeadingQuadraticCoeff_satisfies_ode`,
  `Papers.arxiv_2107_14215.quarticCoeffProfile_satisfies_ode`, and
  `Papers.arxiv_2107_14215.not_literalQuarticCoeffProfile_satisfies_ode`: the non-quadratic
  radial expansion $\pi(\tau, r) = b(\tau) \frac{r^2}{2} + d(\tau) \frac{r^4}{4!}$, the critical
  exponent $\beta = \frac{-5 + \sqrt{97}}{4} \in (1.212, 1.213)$, and both the counterexamples to
  the literal expressions in `Blowup-PRL/main.tex:316-319` and the verified proofs of their sharp
  repairs (`Blowup-PRL/main.tex:310-325`, `README.md` `## Formalization Notes`).

## Source correspondence

* Section "Mathematical results" (``, `Blowup-PRL/main.tex:289-343`):
  * `` (`Blowup-PRL/main.tex:289-293`) -> `blowupRescaledVar_cubed`,
    `quadrature_change_of_variables`, `integrableOn_inv_sqrt_one_add_cube_Ioi`,
    `blowupTimeBound_pos`, `time_le_blowupTimeBound`, `not_exists_global_solution_curvatureODE`
  * `` (`Blowup-PRL/main.tex:294-297, 307-309`) ->
    `integral_Ioi_zero_inv_sqrt_one_add_cube`,
    `blowupTimeBound_zero_eq_cosmologicalBlowupTime`,
    `eq_cosmologicalBlowupTime_of_tendsto_atTop`, `strictAntiOn_cosmologicalBlowupTime_Ioi`
  * `` (`Blowup-PRL/main.tex:298-302`) ->
    `blowupCurvatureProfile_satisfiesCurvatureODEOn`,
    `blowupCurvatureProfile_critical_exponent_limit`,
    `integral_Ioi_inv_sqrt_eight_thirds_cube`, `tendsto_sub_sq_mul_of_tendsto_atTop`,
    `tendsto_div_blowupCurvatureProfile_of_tendsto_atTop`
  * `` (`Blowup-PRL/main.tex:310-325`) -> `quarticRadialExpansion_pde_residual`,
    `criticalExponentBeta_quadratic_eq`, `criticalExponentBeta_bounds`,
    `leadingQuadraticCoeff_satisfies_ode`, `not_literalLeadingQuadraticCoeff_satisfies_ode`,
    `quarticCoeffProfile_satisfies_ode`, `not_literalQuarticCoeffProfile_satisfies_ode`
-/

public section

namespace Papers.arxiv_2107_14215

open MeasureTheory Set Filter ProbabilityTheory
open scoped Real InnerProductSpace Topology

/-! ### Section 1: Change of Variables and Finite-Time Blow-Up Bound (``) -/

/-- For $C > 0$, the rescaled integration variable $s(\kappa) = (\frac{8}{3 C})^{1/3} \kappa$
satisfies $s(\kappa)^3 = \frac{8}{3 C} \kappa^3 = \frac{8}{3} \frac{\kappa^3}{C}$
(`Blowup-PRL/main.tex:289`). -/
theorem blowupRescaledVar_cubed {C : ℝ} (hC : 0 < C) (κ : ℝ) :
    blowupRescaledVar C κ ^ 3 = 8 / (3 * C) * κ ^ 3 := by
  rw [blowupRescaledVar_apply, mul_pow]
  have hpos : 0 ≤ 8 / (3 * C) := by positivity
  have hcube : ((8 / (3 * C)) ^ (1 / 3 : ℝ)) ^ 3 = 8 / (3 * C) := by
    rw [← Real.rpow_natCast ((8 / (3 * C)) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hpos]
    norm_num
  rw [hcube]

/-- **Quadrature change of variables (`Blowup-PRL/main.tex:287-291`)**:
for $C > 0$, substituting $s = (\frac{8}{3 C})^{1/3} \kappa$ transforms the quadrature integral
$$\int_{\kappa_0}^{\kappa_1} \frac{d\kappa}{\sqrt{C + \frac{8}{3} \kappa^3}} =
  \left(\frac{3}{8}\right)^{1/3} \left(\frac{1}{C}\right)^{1/6}
  \int_{s(\kappa_0)}^{s(\kappa_1)} \frac{ds}{\sqrt{1 + s^3}}.$$ -/
theorem quadrature_change_of_variables {C : ℝ} (hC : 0 < C) (κ0 κ1 : ℝ) :
    (∫ κ in κ0..κ1, 1 / Real.sqrt (C + 8 / 3 * κ ^ 3)) =
      (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
        ∫ s in blowupRescaledVar C κ0..blowupRescaledVar C κ1, 1 / Real.sqrt (1 + s ^ 3) := by
  set α : ℝ := (8 / (3 * C)) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := by
    dsimp [α]
    positivity
  have hrew : ∀ κ : ℝ,
      1 / Real.sqrt (C + 8 / 3 * κ ^ 3) =
        (1 / Real.sqrt C) * (1 / Real.sqrt (1 + (α * κ) ^ 3)) := by
    intro κ
    have hcube : (α * κ) ^ 3 = 8 / (3 * C) * κ ^ 3 := by
      rw [← blowupRescaledVar_apply C κ]
      exact blowupRescaledVar_cubed hC κ
    have hfac : C + 8 / 3 * κ ^ 3 = C * (1 + (α * κ) ^ 3) := by
      rw [hcube]
      field_simp [hC.ne']
    rw [hfac, Real.sqrt_mul hC.le, one_div_mul_one_div]
  have hint1 : (∫ κ in κ0..κ1, 1 / Real.sqrt (C + 8 / 3 * κ ^ 3)) =
      (1 / Real.sqrt C) * ∫ κ in κ0..κ1, 1 / Real.sqrt (1 + (α * κ) ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun κ _ ↦ hrew κ
  rw [hint1]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun s : ℝ ↦ 1 / Real.sqrt (1 + s ^ 3)) (a := κ0) (b := κ1) hα_pos.ne'
  rw [smul_eq_mul] at hcomp
  rw [blowupRescaledVar_apply, blowupRescaledVar_apply]
  change (1 / Real.sqrt C) * ∫ κ in κ0..κ1, 1 / Real.sqrt (1 + (α * κ) ^ 3) =
    (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
      ∫ s in α * κ0..α * κ1, 1 / Real.sqrt (1 + s ^ 3)
  rw [hcomp, ← mul_assoc]
  congr 1
  have hα_inv : α⁻¹ = (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * C ^ (1 / 3 : ℝ) := by
    dsimp [α]
    rw [← Real.inv_rpow (by positivity), inv_div,
      show (3 * C) / 8 = (3 / 8 : ℝ) * C by ring,
      Real.mul_rpow (by positivity) hC.le]
  have hC_pow : (1 / Real.sqrt C) * C ^ (1 / 3 : ℝ) = (1 / C) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hC.le, ← Real.rpow_add hC,
      show -(1 / 2 : ℝ) + 1 / 3 = -(1 / 6 : ℝ) by ring,
      Real.rpow_neg hC.le, ← Real.inv_rpow hC.le, ← one_div]
  calc
    1 / Real.sqrt C * α⁻¹ =
        (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * ((1 / Real.sqrt C) * C ^ (1 / 3 : ℝ)) := by
      rw [hα_inv]
      ring
    _ = (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) := by
      rw [hC_pow]

/-- The improper integral $\int_0^\infty \frac{ds}{\sqrt{1 + s^3}}$ converges on $(0, \infty)$
(`Blowup-PRL/main.tex:290-293`). -/
theorem integrableOn_inv_sqrt_one_add_cube_Ioi_zero :
    IntegrableOn (fun s : ℝ ↦ 1 / Real.sqrt (1 + s ^ 3)) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ 1 / Real.sqrt (1 + s ^ 3)) (Ioc 0 1) := by
    refine ContinuousOn.integrableOn_Icc (fun s hs ↦ ?_) |>.mono_set Ioc_subset_Icc_self
    have hpos : 0 < 1 + s ^ 3 := by
      have : 0 ≤ s ^ 3 := pow_nonneg hs.1 3
      linarith
    exact ContinuousAt.continuousWithinAt
      (continuousAt_const.div (Continuous.continuousAt (by fun_prop))
        (Real.sqrt_pos.mpr hpos).ne')
  have h2 : IntegrableOn (fun s : ℝ ↦ 1 / Real.sqrt (1 + s ^ 3)) (Ioi 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s (hs : 1 < s) ↦ ?_) measurableSet_Ioi
      have hpos : 0 < 1 + s ^ 3 := by positivity
      exact ContinuousAt.continuousWithinAt
        (continuousAt_const.div (Continuous.continuousAt (by fun_prop))
          (Real.sqrt_pos.mpr hpos).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := zero_lt_one.trans hs
      have hle : Real.sqrt (s ^ 3) ≤ Real.sqrt (1 + s ^ 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have hpow : (Real.sqrt (s ^ 3))⁻¹ = s ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast s 3, ← Real.rpow_mul hs0.le,
           ← Real.rpow_neg hs0.le]
        congr 1
        norm_num
      rw [Real.norm_of_nonneg (by positivity), one_div, ← hpow]
      exact inv_anti₀ (by positivity) hle
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2

/-- For any lower limit $s_0 > -1$, the improper blow-up integral
$\int_{s_0}^\infty \frac{ds}{\sqrt{1 + s^3}}$ converges (``,
`Blowup-PRL/main.tex:290-293`). -/
theorem integrableOn_inv_sqrt_one_add_cube_Ioi {s0 : ℝ} (hs0 : -1 < s0) :
    IntegrableOn (fun s : ℝ ↦ 1 / Real.sqrt (1 + s ^ 3)) (Ioi s0) := by
  by_cases h0 : 0 ≤ s0
  · exact integrableOn_inv_sqrt_one_add_cube_Ioi_zero.mono_set (Ioi_subset_Ioi h0)
  · have h0' : s0 < 0 := lt_of_not_ge h0
    have hleft : IntegrableOn (fun s : ℝ ↦ 1 / Real.sqrt (1 + s ^ 3)) (Ioc s0 0) := by
      refine (ContinuousOn.integrableOn_Icc fun s hs ↦ ?_).mono_set Ioc_subset_Icc_self
      have hcube : -1 < s ^ 3 := by
        have h1 : (-1 : ℝ) ^ 3 < s ^ 3 :=
          Odd.strictMono_pow (by decide : Odd 3) (hs0.trans_le hs.1)
        linarith
      exact ContinuousAt.continuousWithinAt
        (continuousAt_const.div (Continuous.continuousAt (by fun_prop))
          (Real.sqrt_pos.mpr (by linarith)).ne')
    have hunion : Ioc s0 0 ∪ Ioi 0 = Ioi s0 := Ioc_union_Ioi_eq_Ioi h0'.le
    rw [← hunion]
    exact hleft.union integrableOn_inv_sqrt_one_add_cube_Ioi_zero

/-- For $C > 0$ and $s(\kappa_0) > -1$, the finite blow-up time bound ``
(`Blowup-PRL/main.tex:290-292`) is strictly positive. -/
theorem blowupTimeBound_pos {C κ0 : ℝ} (hC : 0 < C) (hs0 : -1 < blowupRescaledVar C κ0) :
    0 < blowupTimeBound C κ0 := by
  rw [blowupTimeBound_def]
  set s0 := blowupRescaledVar C κ0
  have hsupp : Ioi (max s0 0) ⊆
      Function.support (fun s : ℝ ↦ 1 / Real.sqrt (1 + s ^ 3)) ∩ Ioi s0 := by
    intro s (hs : max s0 0 < s)
    have hs_pos : 0 < s := (le_max_right s0 0).trans_lt hs
    refine ⟨?_, (le_max_left s0 0).trans_lt hs⟩
    have hpos : 0 < 1 + s ^ 3 := by positivity
    exact (one_div_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hint_pos : 0 < ∫ s in Ioi s0, 1 / Real.sqrt (1 + s ^ 3) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ by positivity) (integrableOn_inv_sqrt_one_add_cube_Ioi hs0)]
    exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsupp)
  exact mul_pos (by positivity) hint_pos

/-- **Finite-time blow-up bound (``, `Blowup-PRL/main.tex:289-293`)**:
along any $C^2$ solution $\kappa$ of $\kappa''(\tau) = 4 \kappa(\tau)^2$ on an open convex time
domain $U \supseteq [0, \tau]$ ($\tau \ge 0$) with $\kappa'(0) > 0$ and positive energy constant
$C = \kappa'(0)^2 - \frac{8}{3} \kappa(0)^3 > 0$, the elapsed time $\tau$ equals the rescaled
integral up to $s(\kappa(\tau))$ and is bounded by the finite blow-up time
$\tau_b = \mathrm{blowupTimeBound}\;C\;(\kappa(0))$:
$$\tau = \left(\frac{3}{8}\right)^{1/3} \left(\frac{1}{C}\right)^{1/6}
  \int_{s(\kappa(0))}^{s(\kappa(\tau))} \frac{ds}{\sqrt{1 + s^3}} \le \tau_b.$$ -/
theorem time_le_blowupTimeBound {κ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hODE : SatisfiesCurvatureODEOn κ U)
    (hdiff1 : DifferentiableOn ℝ κ U)
    (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hIcc : Icc 0 τ ⊆ U)
    (hd0 : 0 < deriv κ 0)
    (hC : 0 < curvatureEnergyConstant (κ 0) (deriv κ 0)) :
    τ = (3 / 8 : ℝ) ^ (1 / 3 : ℝ) *
        (1 / curvatureEnergyConstant (κ 0) (deriv κ 0)) ^ (1 / 6 : ℝ) *
        (∫ s in blowupRescaledVar (curvatureEnergyConstant (κ 0) (deriv κ 0)) (κ 0)..
            blowupRescaledVar (curvatureEnergyConstant (κ 0) (deriv κ 0)) (κ τ),
          1 / Real.sqrt (1 + s ^ 3)) ∧
      τ ≤ blowupTimeBound (curvatureEnergyConstant (κ 0) (deriv κ 0)) (κ 0) := by
  set C := curvatureEnergyConstant (κ 0) (deriv κ 0)
  have hs0 : -1 < blowupRescaledVar C (κ 0) := by
    have hcube : -1 < blowupRescaledVar C (κ 0) ^ 3 := by
      rw [blowupRescaledVar_cubed hC (κ 0)]
      have h1 : 1 + 8 / (3 * C) * κ 0 ^ 3 = deriv κ 0 ^ 2 / C := by
        field_simp [hC.ne']
        rw [show C = deriv κ 0 ^ 2 - 8 / 3 * κ 0 ^ 3 from curvatureEnergyConstant_apply _ _]
        ring
      have h2 : 0 < 1 + 8 / (3 * C) * κ 0 ^ 3 := by
        rw [h1]
        exact div_pos (sq_pos_of_pos hd0) hC
      linarith
    by_contra hle
    have hpow : blowupRescaledVar C (κ 0) ^ 3 ≤ (-1 : ℝ) ^ 3 :=
      (Odd.pow_le_pow (by decide : Odd 3)).mpr (not_lt.mp hle)
    linarith
  have hquad := curvature_quadrature_eq hU hconv hODE hdiff1 hdiff2 hτ0 hIcc hd0
  have hchg := quadrature_change_of_variables hC (κ 0) (κ τ)
  have hτ_eq : τ = (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
      ∫ s in blowupRescaledVar C (κ 0)..blowupRescaledVar C (κ τ),
        1 / Real.sqrt (1 + s ^ 3) := hquad.symm.trans hchg
  refine ⟨hτ_eq, ?_⟩
  have h0U : (0 : ℝ) ∈ U := hIcc ⟨le_rfl, hτ0⟩
  have hτU : τ ∈ U := hIcc ⟨hτ0, le_rfl⟩
  obtain ⟨_, hsm⟩ := curvature_deriv_pos_and_strictMono hconv hODE hdiff1 hdiff2 h0U hd0
  have hκ_le : κ 0 ≤ κ τ :=
    hsm.monotoneOn ⟨h0U, le_rfl⟩ ⟨hτU, hτ0⟩ hτ0
  have hs_le : blowupRescaledVar C (κ 0) ≤ blowupRescaledVar C (κ τ) := by
    rw [blowupRescaledVar_apply, blowupRescaledVar_apply]
    exact mul_le_mul_of_nonneg_left hκ_le (by positivity)
  calc
    τ = (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
        ∫ s in blowupRescaledVar C (κ 0)..blowupRescaledVar C (κ τ),
          1 / Real.sqrt (1 + s ^ 3) := hτ_eq
    _ ≤ blowupTimeBound C (κ 0) := by
      rw [blowupTimeBound_def, intervalIntegral.integral_of_le hs_le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine setIntegral_mono_set (integrableOn_inv_sqrt_one_add_cube_Ioi hs0) ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        positivity
      · exact Eventually.of_forall fun s hs ↦ hs.1

/-! ### Section 2: Exact Beta/Gamma Evaluation of ``
(`Blowup-PRL/main.tex:294-297`) -/

/-- Exact evaluation of the improper cubic elliptic integral via Euler's Beta and Gamma functions:
$$\int_0^\infty \frac{ds}{\sqrt{1 + s^3}} = \frac{1}{3} B\left(\frac{1}{3}, \frac{1}{6}\right)
  = \frac{2 \Gamma(1/3) \Gamma(7/6)}{\sqrt{\pi}}$$
(``, `Blowup-PRL/main.tex:295-297`). -/
theorem integral_Ioi_zero_inv_sqrt_one_add_cube :
    (∫ s in Ioi (0 : ℝ), 1 / Real.sqrt (1 + s ^ 3)) =
      2 * Real.Gamma (1 / 3) * Real.Gamma (7 / 6) / Real.sqrt Real.pi := by
  have hbeta := TauCeti.integral_rpow_mul_one_add_rpow
    (a := 1 / 3) (b := 1 / 6) (by norm_num) (by norm_num)
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ y ^ ((1 / 3 : ℝ) - 1) * (1 + y) ^ (-((1 / 3 : ℝ) + 1 / 6)))
    (by norm_num : (0 : ℝ) < 3)
  rw [hbeta] at hcomp
  have hcongr : (∫ x in Ioi (0 : ℝ),
      (3 * x ^ ((3 : ℝ) - 1)) •
        ((x ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1) * (1 + x ^ (3 : ℝ)) ^ (-((1 / 3 : ℝ) + 1 / 6)))) =
      3 * ∫ s in Ioi (0 : ℝ), 1 / Real.sqrt (1 + s ^ 3) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hpow1 : s ^ ((3 : ℝ) - 1) * (s ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1) = 1 := by
      rw [← Real.rpow_mul hs.le, ← Real.rpow_add hs]
      norm_num
    have hpow2 : (1 + s ^ (3 : ℝ)) ^ (-((1 / 3 : ℝ) + 1 / 6)) = 1 / Real.sqrt (1 + s ^ 3) := by
      have hs3 : s ^ (3 : ℝ) = s ^ (3 : ℕ) := Real.rpow_natCast s 3
      have hpos : 0 ≤ 1 + s ^ 3 := by positivity
      rw [hs3, show -((1 / 3 : ℝ) + 1 / 6) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hpos, ← Real.sqrt_eq_rpow, one_div]
    rw [smul_eq_mul, mul_assoc 3, ← mul_assoc (s ^ ((3 : ℝ) - 1)), hpow1, one_mul, hpow2]
  rw [hcongr] at hcomp
  have hI : (∫ s in Ioi (0 : ℝ), 1 / Real.sqrt (1 + s ^ 3)) = beta (1 / 3) (1 / 6) / 3 := by
    linarith
  rw [hI, ProbabilityTheory.beta, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by ring,
    Real.Gamma_one_half_eq]
  have hG76 : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
    rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by ring, Real.Gamma_add_one (by norm_num)]
  rw [hG76]
  ring

/-- **Cosmological blow-up time formula (``, `Blowup-PRL/main.tex:294-297`)**:
when $\kappa(0) = 0$ and $\kappa'(0) > 0$, we have $C = \kappa'(0)^2 > 0$ and $s(\kappa(0)) = 0$,
and the general blow-up time bound `` evaluates to
$$\tau_b = \left(\frac{3}{8}\right)^{1/3} \left(\frac{1}{\kappa'(0)}\right)^{1/3}
  \frac{2 \Gamma(1/3) \Gamma(7/6)}{\sqrt{\pi}}.$$ -/
theorem blowupTimeBound_zero_eq_cosmologicalBlowupTime {dκ0 : ℝ} (hd : 0 < dκ0) :
    blowupTimeBound (curvatureEnergyConstant 0 dκ0) 0 = cosmologicalBlowupTime dκ0 := by
  rw [blowupTimeBound_def, curvatureEnergyConstant_zero_left, blowupRescaledVar_zero,
    integral_Ioi_zero_inv_sqrt_one_add_cube, cosmologicalBlowupTime_def]
  congr 2
  have hd_pos : 0 ≤ 1 / dκ0 := by positivity
  rw [show 1 / dκ0 ^ 2 = (1 / dκ0) ^ (2 : ℕ) by ring,
    ← Real.rpow_natCast (1 / dκ0) 2, ← Real.rpow_mul hd_pos]
  norm_num

/-- **Exact cosmological blow-up time identification (``,
`Blowup-PRL/main.tex:294-297`)**:
if a $C^2$ solution $\kappa$ of $\kappa'' = 4 \kappa^2$ on an open neighborhood
$U \supseteq [0, \tau_b)$ ($\tau_b > 0$) with cosmological initial data $\kappa(0) = 0$ and
$\kappa'(0) > 0$ blows up at $\tau_b$ ($\kappa(\tau) \to +\infty$ as $\tau \to \tau_b^-$), then
$\tau_b$ equals the exact Gamma-function formula `cosmologicalBlowupTime (deriv κ 0)`. -/
theorem eq_cosmologicalBlowupTime_of_tendsto_atTop {κ : ℝ → ℝ} {τb : ℝ} {U : Set ℝ}
    (hτb : 0 < τb) (hU : IsOpen U) (hsub : Ico 0 τb ⊆ U)
    (hODE : SatisfiesCurvatureODEOn κ U)
    (hdiff1 : DifferentiableOn ℝ κ U) (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (h0 : κ 0 = 0) (hd0 : 0 < deriv κ 0) (hblow : Tendsto κ (𝓝[<] τb) atTop) :
    τb = cosmologicalBlowupTime (deriv κ 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 (hsub ⟨le_rfl, hτb⟩)
  let U0 : Set ℝ := Ioo (-δ) τb
  have hU0_sub : U0 ⊆ U := by
    intro t ⟨ht1, ht2⟩
    rcases lt_or_ge t 0 with ht_neg | ht_nonneg
    · exact hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ⟨ht1, by linarith⟩)
    · exact hsub ⟨ht_nonneg, ht2⟩
  have hODE0 : SatisfiesCurvatureODEOn κ U0 :=
    (satisfiesCurvatureODEOn_iff _ _).mpr fun t ht ↦
      (satisfiesCurvatureODEOn_iff _ _).mp hODE t (hU0_sub ht)
  set C := curvatureEnergyConstant (κ 0) (deriv κ 0)
  have hC : 0 < C := by
    dsimp [C]
    rw [h0, curvatureEnergyConstant_zero_left]
    positivity
  have heq : ∀ τ ∈ Ico 0 τb,
      τ = (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
        ∫ s in (0 : ℝ)..blowupRescaledVar C (κ τ), 1 / Real.sqrt (1 + s ^ 3) := by
    intro τ hτ
    have hIcc : Icc 0 τ ⊆ U0 := fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt hτ.2⟩
    have htb := (time_le_blowupTimeBound isOpen_Ioo (convex_Ioo (-δ) τb) hODE0
      (hdiff1.mono hU0_sub) (hdiff2.mono hU0_sub) hτ.1 hIcc hd0 hC).1
    simpa [C, h0, blowupRescaledVar_zero] using htb
  have htend_lhs : Tendsto (fun τ : ℝ ↦ τ) (𝓝[<] τb) (𝓝 τb) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htend_var : Tendsto (fun τ : ℝ ↦ blowupRescaledVar C (κ τ)) (𝓝[<] τb) atTop := by
    have hc : (0 : ℝ) < (8 / (3 * C)) ^ (1 / 3 : ℝ) := by positivity
    simpa [blowupRescaledVar_apply] using Tendsto.const_mul_atTop hc hblow
  have htend_int : Tendsto
      (fun τ : ℝ ↦ (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
        ∫ s in (0 : ℝ)..blowupRescaledVar C (κ τ), 1 / Real.sqrt (1 + s ^ 3))
      (𝓝[<] τb) (𝓝 (cosmologicalBlowupTime (deriv κ 0))) := by
    have hint := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      integrableOn_inv_sqrt_one_add_cube_Ioi_zero htend_var).const_mul
      ((3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ))
    have hcosmo : (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
        ∫ s in Ioi (0 : ℝ), 1 / Real.sqrt (1 + s ^ 3) = cosmologicalBlowupTime (deriv κ 0) := by
      have h0' := blowupTimeBound_zero_eq_cosmologicalBlowupTime hd0
      rw [blowupTimeBound_def, blowupRescaledVar_zero] at h0'
      simpa [C, h0] using h0'
    rwa [hcosmo] at hint
  have hev : (fun τ : ℝ ↦ τ) =ᶠ[𝓝[<] τb] fun τ : ℝ ↦
      (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
        ∫ s in (0 : ℝ)..blowupRescaledVar C (κ τ), 1 / Real.sqrt (1 + s ^ 3) := by
    filter_upwards [Ico_mem_nhdsLT hτb] with τ hτ
    exact heq τ hτ
  exact tendsto_nhds_unique (htend_lhs.congr' hev) htend_int

/-- For any positive initial curvature rate $\kappa'(0) > 0$, the cosmological blow-up time
`` is strictly positive (`Blowup-PRL/main.tex:295-297`). -/
theorem cosmologicalBlowupTime_pos {dκ0 : ℝ} (hd : 0 < dκ0) :
    0 < cosmologicalBlowupTime dκ0 := by
  rw [cosmologicalBlowupTime_def]
  have hG1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Real.Gamma (7 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- **Faster blow-up for higher initial curvature/density (`Blowup-PRL/main.tex:307-309`)**:
the cosmological blow-up time $\tau_b(\kappa'(0)) \propto \kappa'(0)^{-1/3}$ is strictly
decreasing on $(0, \infty)$, so a larger initial curvature growth rate $\kappa'(0)$ produces a
strictly smaller blow-up time $\tau_b$. -/
theorem strictAntiOn_cosmologicalBlowupTime_Ioi :
    StrictAntiOn cosmologicalBlowupTime (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [cosmologicalBlowupTime_def, cosmologicalBlowupTime_def]
  have hG1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Real.Gamma (7 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hinv : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
  have hrpow : (1 / y) ^ (1 / 3 : ℝ) < (1 / x) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) hinv (by norm_num)
  have h1 : (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / y) ^ (1 / 3 : ℝ) <
      (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / x) ^ (1 / 3 : ℝ) :=
    mul_lt_mul_of_pos_left hrpow (by positivity)
  exact mul_lt_mul_of_pos_right h1 (by positivity)

/-- **Non-existence of global-in-time solutions (`Blowup-PRL/main.tex:276-297`)**:
no $C^2$ function $\kappa : \mathbb{R} \to \mathbb{R}$ with $\kappa(0) = 0$ and $\kappa'(0) > 0$
can satisfy $\kappa''(\tau) = 4 \kappa(\tau)^2$ on all of $[0, \infty)$ (or on any open convex
domain $U \supseteq [0, \tau_b + 1]$). -/
theorem not_exists_global_solution_curvatureODE {κ : ℝ → ℝ}
    (hODE : SatisfiesCurvatureODE κ)
    (hdiff1 : Differentiable ℝ κ)
    (hdiff2 : Differentiable ℝ (deriv κ))
    (h0 : κ 0 = 0) (hd0 : 0 < deriv κ 0) : False := by
  set τb := cosmologicalBlowupTime (deriv κ 0)
  have hτb_pos : 0 < τb := cosmologicalBlowupTime_pos hd0
  have hODEOn : SatisfiesCurvatureODEOn κ univ :=
    (satisfiesCurvatureODEOn_iff κ univ).mpr fun t _ ↦ (satisfiesCurvatureODE_iff κ).mp hODE t
  have hC : 0 < curvatureEnergyConstant (κ 0) (deriv κ 0) := by
    rw [h0, curvatureEnergyConstant_zero_left]
    positivity
  have hbound := (time_le_blowupTimeBound isOpen_univ convex_univ hODEOn
    hdiff1.differentiableOn hdiff2.differentiableOn (τ := τb + 1) (by linarith)
    (subset_univ _) hd0 hC).2
  rw [h0, blowupTimeBound_zero_eq_cosmologicalBlowupTime hd0] at hbound
  linarith

/-! ### Section 3: Explicit Blow-Up Profile (``,
  `Blowup-PRL/main.tex:298-302`) -/

/-- Helper computing `HasDerivAt` for the explicit blow-up profile
$\kappa(\tau) = \frac{3}{2(\tau - \tau_b)^2}$ away from $\tau = \tau_b$. -/
private lemma hasDerivAt_blowupCurvatureProfile {τb τ : ℝ} (hτ : τ ≠ τb) :
    HasDerivAt (blowupCurvatureProfile τb) (-3 / (τ - τb) ^ 3) τ := by
  have hsub : τ - τb ≠ 0 := sub_ne_zero.mpr hτ
  have h1 : HasDerivAt (fun t : ℝ ↦ t - τb) 1 τ := (hasDerivAt_id τ).sub_const τb
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - τb) ^ 2) (2 * (τ - τb) ^ (2 - 1) * 1) τ :=
    h1.pow 2
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (t - τb) ^ 2)
      (2 * (2 * (τ - τb) ^ (2 - 1) * 1)) τ := h2.const_mul 2
  have h4 := (hasDerivAt_const τ (3 : ℝ)).div h3 (by positivity : 2 * (τ - τb) ^ 2 ≠ 0)
  have hfun : blowupCurvatureProfile τb = fun t : ℝ ↦ 3 / (2 * (t - τb) ^ 2) :=
    funext (blowupCurvatureProfile_apply τb)
  rw [hfun]
  refine h4.congr_deriv ?_
  field_simp [hsub]
  ring

/-- First time derivative of the explicit blow-up profile ``:
$\frac{d}{d\tau}\left(\frac{3}{2(\tau - \tau_b)^2}\right) = \frac{-3}{(\tau - \tau_b)^3}$
for $\tau \ne \tau_b$ (`Blowup-PRL/main.tex:299-302`). -/
theorem deriv_blowupCurvatureProfile {τb τ : ℝ} (hτ : τ ≠ τb) :
    deriv (blowupCurvatureProfile τb) τ = -3 / (τ - τb) ^ 3 :=
  (hasDerivAt_blowupCurvatureProfile hτ).deriv

/-- Second time derivative of the explicit blow-up profile ``:
$\frac{d^2}{d\tau^2}\left(\frac{3}{2(\tau - \tau_b)^2}\right) = \frac{9}{(\tau - \tau_b)^4}$
for $\tau \ne \tau_b$ (`Blowup-PRL/main.tex:299-302`). -/
theorem iteratedDeriv_two_blowupCurvatureProfile {τb τ : ℝ} (hτ : τ ≠ τb) :
    iteratedDeriv 2 (blowupCurvatureProfile τb) τ = 9 / (τ - τb) ^ 4 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hsub : τ - τb ≠ 0 := sub_ne_zero.mpr hτ
  have hev : deriv (blowupCurvatureProfile τb) =ᶠ[𝓝 τ] fun t : ℝ ↦ -3 / (t - τb) ^ 3 := by
    filter_upwards [isOpen_ne.mem_nhds hτ] with t ht
    exact deriv_blowupCurvatureProfile ht
  have h1 : HasDerivAt (fun t : ℝ ↦ t - τb) 1 τ := (hasDerivAt_id τ).sub_const τb
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - τb) ^ 3) (3 * (τ - τb) ^ (3 - 1) * 1) τ :=
    h1.pow 3
  have h3 : HasDerivAt (fun t : ℝ ↦ -3 / (t - τb) ^ 3) _ τ :=
    (hasDerivAt_const τ (-3 : ℝ)).div h2 (pow_ne_zero 3 hsub)
  have h4 : HasDerivAt (deriv (blowupCurvatureProfile τb)) (9 / (τ - τb) ^ 4) τ := by
    refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hsub]
    ring
  exact h4.deriv

/-- **Verification of the explicit blow-up solution (``,
`Blowup-PRL/main.tex:299-302`)**:
$\kappa(\tau) = \frac{3}{2(\tau - \tau_b)^2}$ satisfies the nonlinear curvature ODE
$\partial_\tau^2 \kappa(\tau) = 4 [\kappa(\tau)]^2$ on $\mathbb{R} \setminus \{\tau_b\}$, with
vanishing energy constant $C = \kappa'(\tau_0)^2 - \frac{8}{3} \kappa(\tau_0)^3 = 0$ at every
initial time $\tau_0 \ne \tau_b$. -/
theorem blowupCurvatureProfile_satisfiesCurvatureODEOn (τb : ℝ) :
    SatisfiesCurvatureODEOn (blowupCurvatureProfile τb) {τ : ℝ | τ ≠ τb} ∧
      ∀ τ0 ≠ τb,
        curvatureEnergyConstant (blowupCurvatureProfile τb τ0)
          (deriv (blowupCurvatureProfile τb) τ0) = 0 := by
  rw [satisfiesCurvatureODEOn_iff]
  refine ⟨fun τ (hτ : τ ≠ τb) ↦ ?_, fun τ0 hτ0 ↦ ?_⟩
  · rw [iteratedDeriv_two_blowupCurvatureProfile hτ, blowupCurvatureProfile_apply]
    have hsub : τ - τb ≠ 0 := sub_ne_zero.mpr hτ
    field_simp [hsub]
    ring
  · rw [curvatureEnergyConstant_apply, blowupCurvatureProfile_apply,
      deriv_blowupCurvatureProfile hτ0]
    have hsub : τ0 - τb ≠ 0 := sub_ne_zero.mpr hτ0
    field_simp [hsub]
    ring

/-- **Critical exponent 2 of `` (`Blowup-PRL/main.tex:299-302, 310`)**:
for $\tau \ne \tau_b$, $(\tau - \tau_b)^2 \kappa(\tau) = \frac{3}{2}$, and as $\tau \to \tau_b$
within $\mathbb{R} \setminus \{\tau_b\}$, $\kappa(\tau) \to +\infty$. -/
theorem blowupCurvatureProfile_critical_exponent_limit (τb : ℝ) :
    (∀ τ ≠ τb, (τ - τb) ^ 2 * blowupCurvatureProfile τb τ = 3 / 2) ∧
      Tendsto (blowupCurvatureProfile τb) (𝓝[≠] τb) atTop := by
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · rw [blowupCurvatureProfile_apply]
    have hsub : (τ - τb) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hτ)
    field_simp [hsub]
  · have hsub_zero : Tendsto (fun τ : ℝ ↦ 2 * (τ - τb) ^ 2) (𝓝[≠] τb) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun τ (hτ : τ ≠ τb) ↦ ?_⟩
      · have hc : Continuous (fun τ : ℝ ↦ 2 * (τ - τb) ^ 2) := by fun_prop
        simpa using hc.tendsto τb |>.mono_left nhdsWithin_le_nhds
      · change 0 < 2 * (τ - τb) ^ 2
        have hne : τ - τb ≠ 0 := sub_ne_zero.mpr hτ
        positivity
    have hinv := tendsto_inv_nhdsGT_zero.comp hsub_zero
    have hpos : (0 : ℝ) < 3 := by norm_num
    refine (Tendsto.const_mul_atTop hpos hinv).congr fun τ ↦ ?_
    rw [Function.comp_apply, blowupCurvatureProfile_apply, div_eq_mul_inv]

/-- **Asymptotic tail integral near blow-up (`Blowup-PRL/main.tex:287-302`)**:
for $\kappa > 0$, the leading asymptotic tail of the quadrature integral satisfies
$$\int_\kappa^\infty \frac{du}{\sqrt{\frac{8}{3} u^3}} = \sqrt{\frac{3}{2}} \, \kappa^{-1/2}.$$ -/
theorem integral_Ioi_inv_sqrt_eight_thirds_cube {κ : ℝ} (hκ : 0 < κ) :
    (∫ u in Ioi κ, 1 / Real.sqrt (8 / 3 * u ^ 3)) =
      Real.sqrt (3 / 2) * κ ^ (-(1 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ -Real.sqrt (3 / 2) * u ^ (-(1 / 2 : ℝ))
  let g' : ℝ → ℝ := fun u ↦ 1 / Real.sqrt (8 / 3 * u ^ 3)
  have hderiv : ∀ u ∈ Ici κ, HasDerivAt g (g' u) u := by
    intro u (hu : κ ≤ u)
    have hu_pos : 0 < u := hκ.trans_le hu
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
    have h2 := h1.const_mul (-Real.sqrt (3 / 2))
    refine h2.congr_deriv ?_
    dsimp [g']
    have hpow : u ^ (-(1 / 2 : ℝ) - 1) = 1 / Real.sqrt (u ^ 3) := by
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring, Real.rpow_neg hu_pos.le,
        one_div, Real.sqrt_eq_rpow, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu_pos.le]
      norm_num
    have hsqrt : Real.sqrt (3 / 2) * (1 / 2) = 1 / Real.sqrt (8 / 3) := by
      have h83 : (8 / 3 : ℝ) = 4 * (2 / 3) := by ring
      rw [h83, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num)]
      have h2_pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have h3_pos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h2_pos, h3_pos]
    rw [hpow, Real.sqrt_mul (by norm_num), ← one_div_mul_one_div, ← hsqrt]
    ring
  have hg'_nonneg : ∀ u ∈ Ioi κ, 0 ≤ g' u := by
    intro u _
    dsimp [g']
    positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa [g] using h0.const_mul (-Real.sqrt (3 / 2))
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg hlim
  dsimp [g, g'] at hint
  linarith

private lemma integrableOn_inv_sqrt_eight_thirds_cube {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun u : ℝ ↦ 1 / Real.sqrt (8 / 3 * u ^ 3)) (Ioi κ) := by
  have hpow : IntegrableOn (fun u : ℝ ↦ (1 / Real.sqrt (8 / 3)) * u ^ (-(3 / 2 : ℝ))) (Ioi κ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hκ).const_mul
      (1 / Real.sqrt (8 / 3))
  refine hpow.congr_fun (fun u (hu : κ < u) ↦ ?_) measurableSet_Ioi
  have hu_pos : 0 < u := hκ.trans hu
  have hsqrt : Real.sqrt (u ^ 3) = u ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu_pos.le]
    norm_num
  dsimp only
  rw [Real.sqrt_mul (by norm_num), hsqrt, Real.rpow_neg hu_pos.le, ← one_div,
    one_div_mul_one_div]

private lemma shifted_curvature_quadrature {κ : ℝ → ℝ} {a τb : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Ico a τb ⊆ U)
    (hODE : SatisfiesCurvatureODEOn κ (Ico a τb))
    (hdiff1 : DifferentiableOn ℝ κ U) (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo a τb) (hd_t0 : 0 < deriv κ t0)
    {t : ℝ} (ht : t ∈ Ico t0 τb) {T : ℝ} (hT : T ∈ Ico t τb) :
    (∫ u in κ t..κ T,
      1 / Real.sqrt (curvatureEnergyConstant (κ t0) (deriv κ t0) + 8 / 3 * u ^ 3)) =
      T - t := by
  have ht_Ioo : t ∈ Ioo a τb := ⟨ht0.1.trans_le ht.1, ht.2⟩
  have hIoo_sub : Ioo a τb ⊆ U := Ioo_subset_Ico_self.trans hsub
  have hODE_Ioo : SatisfiesCurvatureODEOn κ (Ioo a τb) :=
    (satisfiesCurvatureODEOn_iff _ _).mpr fun s hs ↦
      (satisfiesCurvatureODEOn_iff _ _).mp hODE s (Ioo_subset_Ico_self hs)
  have hE_const : curvatureEnergyConstant (κ t) (deriv κ t) =
      curvatureEnergyConstant (κ t0) (deriv κ t0) := by
    have hEdiff : DifferentiableOn ℝ (curvatureMechanicalEnergy κ) (Ioo a τb) := by
      have hfun : curvatureMechanicalEnergy κ =
          fun s : ℝ ↦ 1 / 2 * deriv κ s ^ 2 - 4 / 3 * κ s ^ 3 :=
        funext (curvatureMechanicalEnergy_apply κ)
      rw [hfun]
      intro s hs
      have h1 : DifferentiableAt ℝ κ s := hdiff1.differentiableAt (hU.mem_nhds (hIoo_sub hs))
      have h2 : DifferentiableAt ℝ (deriv κ) s :=
        hdiff2.differentiableAt (hU.mem_nhds (hIoo_sub hs))
      exact (((h2.pow 2).const_mul (1 / 2 : ℝ)).sub
        ((h1.pow 3).const_mul (4 / 3 : ℝ))).differentiableWithinAt
    have hc := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a τb).isPreconnected hEdiff
      (fun s hs ↦ deriv_curvatureMechanicalEnergy_eq_zero isOpen_Ioo hODE_Ioo
        (hdiff1.mono hIoo_sub) (hdiff2.mono hIoo_sub) hs) ht_Ioo ht0
    simp only [curvatureMechanicalEnergy_apply, curvatureEnergyConstant_apply] at hc ⊢
    linarith
  let κs : ℝ → ℝ := fun s ↦ κ (t + s)
  let Us : Set ℝ := Ioo (a - t) (τb - t)
  have hUs_sub : ∀ s ∈ Us, t + s ∈ Ioo a τb := fun s ⟨hs1, hs2⟩ ↦ ⟨by linarith, by linarith⟩
  have hUs_subU : ∀ s ∈ Us, t + s ∈ U := fun s hs ↦ hIoo_sub (hUs_sub s hs)
  have hdiff1s : DifferentiableOn ℝ κs Us := fun s hs ↦
    ((hdiff1.differentiableAt (hU.mem_nhds (hUs_subU s hs))).hasDerivAt.comp s
      ((hasDerivAt_id s).const_add t)).differentiableAt.differentiableWithinAt
  have hderivs : ∀ s ∈ Us, deriv κs s = deriv κ (t + s) := fun s hs ↦ by
    have hc := (hdiff1.differentiableAt (hU.mem_nhds (hUs_subU s hs))).hasDerivAt.comp s
      ((hasDerivAt_id s).const_add t)
    simpa [κs, Function.comp_def, mul_one] using hc.deriv
  have hderiv2s : ∀ s ∈ Us, HasDerivAt (deriv κs) (4 * κs s ^ 2) s := by
    intro s hs
    have hev : deriv κs =ᶠ[𝓝 s] fun u : ℝ ↦ deriv κ (t + u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact hderivs u hu
    have h2_at : DifferentiableAt ℝ (deriv κ) (t + s) :=
      hdiff2.differentiableAt (hU.mem_nhds (hUs_subU s hs))
    have hc := h2_at.hasDerivAt.comp s ((hasDerivAt_id s).const_add t)
    have hode_pt :=
      (satisfiesCurvatureODEOn_iff _ _).mp hODE (t + s) (Ioo_subset_Ico_self (hUs_sub s hs))
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hode_pt
    have hc' : HasDerivAt (fun u : ℝ ↦ deriv κ (t + u)) (4 * κs s ^ 2) s := by
      refine hc.congr_deriv ?_
      simpa [κs, mul_one] using hode_pt
    exact hc'.congr_of_eventuallyEq hev
  have hdiff2s : DifferentiableOn ℝ (deriv κs) Us :=
    fun s hs ↦ (hderiv2s s hs).differentiableAt.differentiableWithinAt
  have hODEs : SatisfiesCurvatureODEOn κs Us := by
    rw [satisfiesCurvatureODEOn_iff]
    intro s hs
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hderiv2s s hs).deriv
  have hdmono : MonotoneOn (deriv κ) (Ico a τb) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico a τb) (hdiff2.mono hsub).continuousOn
      (hdiff2.mono (interior_subset.trans hsub)) fun s hs ↦ ?_
    have heq := (satisfiesCurvatureODEOn_iff _ _).mp hODE s (interior_subset hs)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
    rw [heq]
    positivity
  have hd_t : 0 < deriv κ t :=
    lt_of_lt_of_le hd_t0 (hdmono (Ioo_subset_Ico_self ht0) (Ioo_subset_Ico_self ht_Ioo) ht.1)
  have h0Us : (0 : ℝ) ∈ Us := ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
  have hd_s0 : 0 < deriv κs 0 := by
    rw [hderivs 0 h0Us, add_zero]
    exact hd_t
  have hIcc : Icc 0 (T - t) ⊆ Us := fun s ⟨hs1, hs2⟩ ↦
    ⟨by linarith [ht_Ioo.1], by linarith [hT.2]⟩
  have hquad := curvature_quadrature_eq isOpen_Ioo (convex_Ioo (a - t) (τb - t))
    hODEs hdiff1s hdiff2s (sub_nonneg.mpr hT.1) hIcc hd_s0
  have hκs0 : κs 0 = κ t := by simp [κs]
  have hκsT : κs (T - t) = κ T := by simp [κs]
  have hd_eq : deriv κs 0 = deriv κ t := by rw [hderivs 0 h0Us, add_zero]
  rwa [hκs0, hκsT, hd_eq, hE_const] at hquad

/-- **Universal critical-exponent-$2$ blow-up asymptotic (``,
`Blowup-PRL/main.tex:298-302`)**: for any $a < \tau_b$, open set $U \supseteq [a, \tau_b)$, and
$C^2$ solution $\kappa$ of $\kappa''(\tau) = 4 \kappa(\tau)^2$ on $[a, \tau_b)$ blowing up at
$\tau_b$ ($\kappa(\tau) \to +\infty$ as $\tau \to \tau_b^-$),
$$(\tau_b - \tau)^2 \kappa(\tau) \longrightarrow \frac{3}{2} \qquad (\tau \to \tau_b^-).$$ -/
theorem tendsto_sub_sq_mul_of_tendsto_atTop {κ : ℝ → ℝ} {a τb : ℝ} {U : Set ℝ}
    (ha : a < τb) (hU : IsOpen U) (hsub : Ico a τb ⊆ U)
    (hODE : SatisfiesCurvatureODEOn κ (Ico a τb))
    (hdiff1 : DifferentiableOn ℝ κ U) (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (hblow : Tendsto κ (𝓝[<] τb) atTop) :
    Tendsto (fun τ : ℝ ↦ (τb - τ) ^ 2 * κ τ) (𝓝[<] τb) (𝓝 (3 / 2)) := by
  have hdmono : MonotoneOn (deriv κ) (Ico a τb) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico a τb) (hdiff2.mono hsub).continuousOn
      (hdiff2.mono (interior_subset.trans hsub)) fun s hs ↦ ?_
    have heq := (satisfiesCurvatureODEOn_iff _ _).mp hODE s (interior_subset hs)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
    rw [heq]
    positivity
  have hslope : ∃ t0 ∈ Ioo a τb, 0 < deriv κ t0 := by
    have hev_a : ∀ᶠ t : ℝ in 𝓝[<] τb, t ∈ Ioo a τb ∧ 0 < κ t :=
      Filter.Eventually.and (Ioo_mem_nhdsLT ha) (hblow.eventually_gt_atTop 0)
    obtain ⟨ta, hta_mem, hta_pos⟩ := hev_a.exists
    have hev_b : ∀ᶠ t : ℝ in 𝓝[<] τb, t ∈ Ioo ta τb ∧ κ ta < κ t :=
      Filter.Eventually.and (Ioo_mem_nhdsLT hta_mem.2) (hblow.eventually_gt_atTop (κ ta))
    obtain ⟨tb, htb_mem, htb_gt⟩ := hev_b.exists
    have hIcc_ab : Icc ta tb ⊆ U := fun s hs ↦
      hsub ⟨hta_mem.1.le.trans hs.1, hs.2.trans_lt htb_mem.2⟩
    obtain ⟨tc, htc_mem, htc_slope⟩ := exists_deriv_eq_slope κ htb_mem.1
      (hdiff1.mono hIcc_ab).continuousOn (hdiff1.mono (Ioo_subset_Icc_self.trans hIcc_ab))
    refine ⟨tc, ⟨hta_mem.1.trans htc_mem.1, htc_mem.2.trans htb_mem.2⟩, ?_⟩
    rw [htc_slope]
    exact div_pos (sub_pos.mpr htb_gt) (sub_pos.mpr htb_mem.1)
  obtain ⟨t_pos, ht_pos_Ioo, hd_t_pos⟩ := hslope
  have hev_t0 : ∀ᶠ t : ℝ in 𝓝[<] τb, t ∈ Ioo t_pos τb ∧ 1 ≤ κ t :=
    Filter.Eventually.and (Ioo_mem_nhdsLT ht_pos_Ioo.2) (hblow.eventually_ge_atTop 1)
  obtain ⟨t0, ht0_mem, hκ0_ge⟩ := hev_t0.exists
  have ht0 : t0 ∈ Ioo a τb := ⟨ht_pos_Ioo.1.trans ht0_mem.1, ht0_mem.2⟩
  have hd_t0 : 0 < deriv κ t0 := lt_of_lt_of_le hd_t_pos
    (hdmono (Ioo_subset_Ico_self ht_pos_Ioo) (Ioo_subset_Ico_self ht0) ht0_mem.1.le)
  have hsm : StrictMonoOn κ (Ico t0 τb) := by
    have hIco_sub : Ico t0 τb ⊆ Ico a τb := fun s hs ↦ ⟨ht0.1.le.trans hs.1, hs.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Ico t0 τb)
      (hdiff1.mono (hIco_sub.trans hsub)).continuousOn fun s hs ↦ ?_
    have hs_Ico : s ∈ Ico t0 τb := interior_subset hs
    exact lt_of_lt_of_le hd_t0 (hdmono (Ioo_subset_Ico_self ht0) (hIco_sub hs_Ico) hs_Ico.1)
  set C0 := curvatureEnergyConstant (κ t0) (deriv κ t0)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := min (1 / 4 : ℝ) (δ / 6)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le2 : ε ≤ δ / 6 := min_le_right _ _
  let u0 : ℝ := max 1 (|C0| / ε)
  have hev_t1 : ∀ᶠ t : ℝ in 𝓝[<] τb, t ∈ Ico t0 τb ∧ u0 ≤ κ t :=
    Filter.Eventually.and (Ico_mem_nhdsLT ht0.2) (hblow.eventually_ge_atTop u0)
  obtain ⟨t1, ht1_mem, ht1_κ⟩ := hev_t1.exists
  filter_upwards [Ico_mem_nhdsLT ht1_mem.2] with t (ht : t ∈ Ico t1 τb)
  have ht_Ico : t ∈ Ico t0 τb := ⟨ht1_mem.1.trans ht.1, ht.2⟩
  have hκt_ge_u0 : u0 ≤ κ t := ht1_κ.trans (hsm.monotoneOn ht1_mem ht_Ico ht.1)
  have hκt_ge_one : 1 ≤ κ t := (le_max_left 1 (|C0| / ε)).trans hκt_ge_u0
  have hκt_pos : 0 < κ t := lt_of_lt_of_le zero_lt_one hκt_ge_one
  have hrad_cmp : ∀ u ∈ Ioi (κ t),
      (1 - ε) * (8 / 3 * u ^ 3) ≤ C0 + 8 / 3 * u ^ 3 ∧
      C0 + 8 / 3 * u ^ 3 ≤ (1 + ε) * (8 / 3 * u ^ 3) := by
    intro u (hu : κ t < u)
    have hu1 : 1 ≤ u := hκt_ge_one.trans hu.le
    have hu3 : u ≤ u ^ 3 := by nlinarith [sq_nonneg u]
    have hC_le : |C0| ≤ ε * (8 / 3 * u ^ 3) := by
      have h1 : |C0| / ε ≤ u0 := le_max_right _ _
      have h2 : |C0| / ε ≤ u ^ 3 := h1.trans (hκt_ge_u0.trans (hu.le.trans hu3))
      have h3 : |C0| / ε ≤ 8 / 3 * u ^ 3 := by linarith
      calc
        |C0| = ε * (|C0| / ε) := (mul_div_cancel₀ _ hε_pos.ne').symm
        _ ≤ ε * (8 / 3 * u ^ 3) := mul_le_mul_of_nonneg_left h3 hε_pos.le
    have hlo : -(ε * (8 / 3 * u ^ 3)) ≤ C0 := neg_le_of_abs_le hC_le
    have hhi : C0 ≤ ε * (8 / 3 * u ^ 3) := le_of_abs_le hC_le
    constructor <;> linarith
  have hpt_cmp : ∀ u ∈ Ioi (κ t),
      (1 / Real.sqrt (1 + ε)) * (1 / Real.sqrt (8 / 3 * u ^ 3)) ≤
          1 / Real.sqrt (C0 + 8 / 3 * u ^ 3) ∧
        1 / Real.sqrt (C0 + 8 / 3 * u ^ 3) ≤
          (1 / Real.sqrt (1 - ε)) * (1 / Real.sqrt (8 / 3 * u ^ 3)) := by
    intro u hu
    have hu_pos : 0 < u := hκt_pos.trans hu
    have h1m_pos : 0 < 1 - ε := by linarith
    have h1p_pos : 0 < 1 + ε := by linarith
    have h83_pos : 0 < 8 / 3 * u ^ 3 := by positivity
    obtain ⟨hlo, hhi⟩ := hrad_cmp u hu
    have hrad_pos : 0 < C0 + 8 / 3 * u ^ 3 := lt_of_lt_of_le (mul_pos h1m_pos h83_pos) hlo
    constructor
    · rw [one_div_mul_one_div, ← Real.sqrt_mul h1p_pos.le]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrad_pos) (Real.sqrt_le_sqrt hhi)
    · rw [one_div_mul_one_div, ← Real.sqrt_mul h1m_pos.le]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos h1m_pos h83_pos))
        (Real.sqrt_le_sqrt hlo)
  have hf_int : IntegrableOn (fun u : ℝ ↦ 1 / Real.sqrt (C0 + 8 / 3 * u ^ 3)) (Ioi (κ t)) := by
    have hdom := (integrableOn_inv_sqrt_eight_thirds_cube hκt_pos).const_mul (1 / Real.sqrt (1 - ε))
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u (hu : κ t < u) ↦ ?_) measurableSet_Ioi
      have hu_pos : 0 < u := hκt_pos.trans hu
      have h1m_pos : 0 < 1 - ε := by linarith
      have hrad_pos : 0 < C0 + 8 / 3 * u ^ 3 :=
        lt_of_lt_of_le (mul_pos h1m_pos (by positivity)) (hrad_cmp u hu).1
      exact ContinuousAt.continuousWithinAt
        (continuousAt_const.div (Continuous.continuousAt (by fun_prop))
          (Real.sqrt_pos.mpr hrad_pos).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact (hpt_cmp u hu).2
  have hI_eq : τb - t = ∫ u in Ioi (κ t), 1 / Real.sqrt (C0 + 8 / 3 * u ^ 3) := by
    have htend1 : Tendsto (fun T : ℝ ↦ T - t) (𝓝[<] τb) (𝓝 (τb - t)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    have hevT : (fun T : ℝ ↦ T - t) =ᶠ[𝓝[<] τb] fun T : ℝ ↦
        ∫ u in κ t..κ T, 1 / Real.sqrt (C0 + 8 / 3 * u ^ 3) := by
      filter_upwards [Ico_mem_nhdsLT ht.2] with T hT
      exact (shifted_curvature_quadrature hU hsub hODE hdiff1 hdiff2 ht0 hd_t0 ht_Ico hT).symm
    have htend2 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (κ t) hf_int hblow
    exact tendsto_nhds_unique (htend1.congr' hevT) htend2
  have hI_lo : (1 / Real.sqrt (1 + ε)) * (Real.sqrt (3 / 2) * κ t ^ (-(1 / 2 : ℝ))) ≤
      τb - t := by
    rw [hI_eq, ← integral_Ioi_inv_sqrt_eight_thirds_cube hκt_pos, ← integral_const_mul]
    exact MeasureTheory.setIntegral_mono_of_nonneg
      (fun u _ ↦ by positivity) (fun u hu ↦ (hpt_cmp u hu).1) hf_int
  have hI_hi : τb - t ≤
      (1 / Real.sqrt (1 - ε)) * (Real.sqrt (3 / 2) * κ t ^ (-(1 / 2 : ℝ))) := by
    rw [hI_eq, ← integral_Ioi_inv_sqrt_eight_thirds_cube hκt_pos, ← integral_const_mul]
    exact MeasureTheory.setIntegral_mono_of_nonneg
      (fun u _ ↦ by positivity) (fun u hu ↦ (hpt_cmp u hu).2)
      ((integrableOn_inv_sqrt_eight_thirds_cube hκt_pos).const_mul (1 / Real.sqrt (1 - ε)))
  have hκ_inv : (κ t ^ (-(1 / 2 : ℝ))) ^ 2 = (κ t)⁻¹ := by
    rw [← Real.rpow_natCast (κ t ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hκt_pos.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hsq_lo : (3 / 2 : ℝ) / (1 + ε) ≤ (τb - t) ^ 2 * κ t := by
    have hpow := pow_le_pow_left₀ (by positivity) hI_lo 2
    rw [mul_pow, mul_pow, one_div_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by norm_num), hκ_inv] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hκt_pos.le
    have hsimp : 1 / (1 + ε) * (3 / 2 * (κ t)⁻¹) * κ t = (3 / 2 : ℝ) / (1 + ε) := by
      field_simp [(by linarith : 1 + ε ≠ 0), hκt_pos.ne']
    linarith
  have hsq_hi : (τb - t) ^ 2 * κ t ≤ (3 / 2 : ℝ) / (1 - ε) := by
    have hpow := pow_le_pow_left₀ (by linarith [ht.2]) hI_hi 2
    rw [mul_pow, mul_pow, one_div_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by norm_num), hκ_inv] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hκt_pos.le
    have hsimp : 1 / (1 - ε) * (3 / 2 * (κ t)⁻¹) * κ t = (3 / 2 : ℝ) / (1 - ε) := by
      field_simp [(by linarith : 1 - ε ≠ 0), hκt_pos.ne']
    linarith
  have herr_hi : (3 / 2 : ℝ) / (1 - ε) - 3 / 2 < δ := by
    have h1m : 3 / 4 ≤ 1 - ε := by linarith
    have h2 : (3 / 2 : ℝ) / (1 - ε) - 3 / 2 = (3 / 2 * ε) / (1 - ε) := by
      field_simp [(by linarith : 1 - ε ≠ 0)]
      ring
    have h3 : (3 / 2 * ε) / (1 - ε) ≤ (δ / 4) / (3 / 4) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) h1m
    linarith
  have herr_lo : 3 / 2 - (3 / 2 : ℝ) / (1 + ε) < δ := by
    have h1p : (1 : ℝ) ≤ 1 + ε := by linarith
    have h2 : 3 / 2 - (3 / 2 : ℝ) / (1 + ε) = (3 / 2 * ε) / (1 + ε) := by
      field_simp [(by linarith : 1 + ε ≠ 0)]
      ring
    have h3 : (3 / 2 * ε) / (1 + ε) ≤ (δ / 4) / 1 :=
      div_le_div₀ (by positivity) (by linarith) zero_lt_one h1p
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- Ratio form of the universal critical-exponent-$2$ blow-up asymptotic
(`Blowup-PRL/main.tex:299-302`):
under the hypotheses of `tendsto_sub_sq_mul_of_tendsto_atTop`,
$\kappa(\tau) / \frac{3}{2(\tau - \tau_b)^2} \to 1$ as $\tau \to \tau_b^-$. -/
theorem tendsto_div_blowupCurvatureProfile_of_tendsto_atTop {κ : ℝ → ℝ} {a τb : ℝ} {U : Set ℝ}
    (ha : a < τb) (hU : IsOpen U) (hsub : Ico a τb ⊆ U)
    (hODE : SatisfiesCurvatureODEOn κ (Ico a τb))
    (hdiff1 : DifferentiableOn ℝ κ U) (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (hblow : Tendsto κ (𝓝[<] τb) atTop) :
    Tendsto (fun τ : ℝ ↦ κ τ / blowupCurvatureProfile τb τ) (𝓝[<] τb) (𝓝 1) := by
  have hlim :=
    (tendsto_sub_sq_mul_of_tendsto_atTop ha hU hsub hODE hdiff1 hdiff2 hblow).div_const (3 / 2 : ℝ)
  have hcongr : (fun τ : ℝ ↦ ((τb - τ) ^ 2 * κ τ) / (3 / 2)) =
      fun τ : ℝ ↦ κ τ / blowupCurvatureProfile τb τ := by
    ext τ
    rw [blowupCurvatureProfile_apply, show (τ - τb) ^ 2 = (τb - τ) ^ 2 by ring,
      div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  rw [hcongr, div_self (by norm_num)] at hlim
  exact hlim

/-! ### Section 4: Non-Quadratic Radial Expansion and Critical Exponent (``) -/

/-- Radial Taylor coefficients of the two-term expansion
$\pi(\tau, r) = b(\tau) \frac{r^2}{2} + d(\tau) \frac{r^4}{4!}$ (`Blowup-PRL/main.tex:313-315`):
at $r = 0$, $\pi(\tau, 0) = 0$, $\partial_r \pi(\tau, 0) = 0$, and
$\partial_r^2 \pi(\tau, 0) = b(\tau)$. -/
theorem quarticRadialExpansion_at_zero (b d : ℝ → ℝ) (τ : ℝ) :
    quarticRadialExpansion b d (τ, 0) = 0 ∧
      radialDeriv (quarticRadialExpansion b d) τ 0 = 0 ∧
      secondRadialDeriv (quarticRadialExpansion b d) τ 0 = b τ := by
  have hq_r : (fun s : ℝ ↦ quarticRadialExpansion b d (τ, s)) =
      fun s : ℝ ↦ b τ * (s ^ 2 / 2) + d τ * (s ^ 4 / 24) :=
    funext (quarticRadialExpansion_apply b d τ)
  have hdr : ∀ r : ℝ,
      radialDeriv (quarticRadialExpansion b d) τ r = b τ * r + d τ * (r ^ 3 / 6) := by
    intro r
    rw [radialDeriv_apply, hq_r]
    have h1 : HasDerivAt (fun s : ℝ ↦ b τ * (s ^ 2 / 2)) (b τ * r) r :=
      (((hasDerivAt_pow 2 r).div_const 2).const_mul (b τ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ d τ * (s ^ 4 / 24)) (d τ * (r ^ 3 / 6)) r :=
      (((hasDerivAt_pow 4 r).div_const 24).const_mul (d τ)).congr_deriv (by ring)
    have h12 : HasDerivAt (fun s : ℝ ↦ b τ * (s ^ 2 / 2) + d τ * (s ^ 4 / 24))
        (b τ * r + d τ * (r ^ 3 / 6)) r := h1.add h2
    exact h12.deriv
  have hd2r : ∀ r : ℝ,
      secondRadialDeriv (quarticRadialExpansion b d) τ r = b τ + d τ * (r ^ 2 / 2) := by
    intro r
    rw [secondRadialDeriv_apply, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun s : ℝ ↦ quarticRadialExpansion b d (τ, s)) =
        fun s : ℝ ↦ b τ * s + d τ * (s ^ 3 / 6) := by
      ext s
      rw [← radialDeriv_apply]
      exact hdr s
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ b τ * s) (b τ) r := by
      simpa using (hasDerivAt_id r).const_mul (b τ)
    have h2 : HasDerivAt (fun s : ℝ ↦ d τ * (s ^ 3 / 6)) (d τ * (r ^ 2 / 2)) r :=
      (((hasDerivAt_pow 3 r).div_const 6).const_mul (d τ)).congr_deriv (by ring)
    have h12 : HasDerivAt (fun s : ℝ ↦ b τ * s + d τ * (s ^ 3 / 6))
        (b τ + d τ * (r ^ 2 / 2)) r := h1.add h2
    exact h12.deriv
  refine ⟨by simp [quarticRadialExpansion_apply], ?_, ?_⟩
  · rw [hdr 0]; ring
  · rw [hd2r 0]; ring

/-- **PDE residual of the quartic radial Taylor expansion (`Blowup-PRL/main.tex:313-321`)**:
for any $C^2$ coefficient functions $b, d : \mathbb{R} \to \mathbb{R}$ on an open set $U$,
$\pi(\tau, r) = b(\tau) \frac{r^2}{2} + d(\tau) \frac{r^4}{4!}$ satisfies
$$\partial_\tau^2 \pi(\tau, r) - (\partial_r \pi(\tau, r))^2 =
  \bigl(b''(\tau) - 2 b(\tau)^2\bigr) \frac{r^2}{2} +
  \bigl(d''(\tau) - 8 b(\tau) d(\tau)\bigr) \frac{r^4}{24} -
  \frac{1}{36} d(\tau)^2 r^6,$$
so matching the $r^2/2$ and $r^4/4!$ powers yields the coupled ODE hierarchy
$b''(\tau) = 2 b(\tau)^2$ and $d''(\tau) = 8 b(\tau) d(\tau)$. -/
theorem quarticRadialExpansion_pde_residual {b d : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hb1 : DifferentiableOn ℝ b U) (hb2 : DifferentiableOn ℝ (deriv b) U)
    (hd1 : DifferentiableOn ℝ d U) (hd2 : DifferentiableOn ℝ (deriv d) U)
    {τ : ℝ} (hτ : τ ∈ U) (r : ℝ) :
    secondTimeDeriv (quarticRadialExpansion b d) τ r -
        radialDeriv (quarticRadialExpansion b d) τ r ^ 2 =
      (iteratedDeriv 2 b τ - 2 * b τ ^ 2) * (r ^ 2 / 2) +
        (iteratedDeriv 2 d τ - 8 * b τ * d τ) * (r ^ 4 / 24) -
        1 / 36 * d τ ^ 2 * r ^ 6 := by
  have hdr : radialDeriv (quarticRadialExpansion b d) τ r = b τ * r + d τ * (r ^ 3 / 6) := by
    have hq_r : (fun s : ℝ ↦ quarticRadialExpansion b d (τ, s)) =
        fun s : ℝ ↦ b τ * (s ^ 2 / 2) + d τ * (s ^ 4 / 24) :=
      funext (quarticRadialExpansion_apply b d τ)
    rw [radialDeriv_apply, hq_r]
    have h1 : HasDerivAt (fun s : ℝ ↦ b τ * (s ^ 2 / 2)) (b τ * r) r :=
      (((hasDerivAt_pow 2 r).div_const 2).const_mul (b τ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ d τ * (s ^ 4 / 24)) (d τ * (r ^ 3 / 6)) r :=
      (((hasDerivAt_pow 4 r).div_const 24).const_mul (d τ)).congr_deriv (by ring)
    have h12 : HasDerivAt (fun s : ℝ ↦ b τ * (s ^ 2 / 2) + d τ * (s ^ 4 / 24))
        (b τ * r + d τ * (r ^ 3 / 6)) r := h1.add h2
    exact h12.deriv
  have hdt1 : ∀ t ∈ U,
      deriv (fun s : ℝ ↦ quarticRadialExpansion b d (s, r)) t =
        deriv b t * (r ^ 2 / 2) + deriv d t * (r ^ 4 / 24) := by
    intro t ht
    have hq_t : (fun s : ℝ ↦ quarticRadialExpansion b d (s, r)) =
        fun s : ℝ ↦ b s * (r ^ 2 / 2) + d s * (r ^ 4 / 24) :=
      funext fun s ↦ quarticRadialExpansion_apply b d s r
    rw [hq_t]
    have hb_at := (hb1.differentiableAt (hU.mem_nhds ht)).hasDerivAt.mul_const (r ^ 2 / 2)
    have hd_at := (hd1.differentiableAt (hU.mem_nhds ht)).hasDerivAt.mul_const (r ^ 4 / 24)
    have hbd : HasDerivAt (fun s : ℝ ↦ b s * (r ^ 2 / 2) + d s * (r ^ 4 / 24))
        (deriv b t * (r ^ 2 / 2) + deriv d t * (r ^ 4 / 24)) t := hb_at.add hd_at
    exact hbd.deriv
  have hdt2 : secondTimeDeriv (quarticRadialExpansion b d) τ r =
      iteratedDeriv 2 b τ * (r ^ 2 / 2) + iteratedDeriv 2 d τ * (r ^ 4 / 24) := by
    rw [secondTimeDeriv_apply, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun s : ℝ ↦ quarticRadialExpansion b d (s, r)) =ᶠ[𝓝 τ]
        fun t : ℝ ↦ deriv b t * (r ^ 2 / 2) + deriv d t * (r ^ 4 / 24) := by
      filter_upwards [hU.mem_nhds hτ] with t ht
      exact hdt1 t ht
    have hb2_at := (hb2.differentiableAt (hU.mem_nhds hτ)).hasDerivAt.mul_const (r ^ 2 / 2)
    have hd2_at := (hd2.differentiableAt (hU.mem_nhds hτ)).hasDerivAt.mul_const (r ^ 4 / 24)
    have hbd2 : HasDerivAt (fun t : ℝ ↦ deriv b t * (r ^ 2 / 2) + deriv d t * (r ^ 4 / 24))
        (deriv (deriv b) τ * (r ^ 2 / 2) + deriv (deriv d) τ * (r ^ 4 / 24)) τ :=
      hb2_at.add hd2_at
    exact (hbd2.congr_of_eventuallyEq hev).deriv
  rw [hdt2, hdr]
  ring

/-- **Repaired leading quadratic coefficient (`Blowup-PRL/main.tex:314-316`, `README.md`
`## Formalization Notes`)**:
$b(\tau) = 2 \kappa(\tau) = \frac{3}{(\tau - \tau_b)^2}$ satisfies the $r^2/2$-order ODE
$b''(\tau) = 2 b(\tau)^2$ for all $\tau \ne \tau_b$. -/
theorem leadingQuadraticCoeff_satisfies_ode {τb τ : ℝ} (hτ : τ ≠ τb) :
    iteratedDeriv 2 (leadingQuadraticCoeff τb) τ = 2 * leadingQuadraticCoeff τb τ ^ 2 := by
  have hfun : leadingQuadraticCoeff τb = fun t : ℝ ↦ 2 * blowupCurvatureProfile τb t :=
    funext (leadingQuadraticCoeff_eq_two_mul_blowupCurvatureProfile τb)
  have hLHS : iteratedDeriv 2 (leadingQuadraticCoeff τb) τ =
      2 * iteratedDeriv 2 (blowupCurvatureProfile τb) τ := by
    rw [hfun, iteratedDeriv_const_mul_field 2 (blowupCurvatureProfile τb)]
  have hODE :=
    ((satisfiesCurvatureODEOn_iff _ _).mp (blowupCurvatureProfile_satisfiesCurvatureODEOn τb).1)
      τ hτ
  rw [hLHS, hODE, leadingQuadraticCoeff_eq_two_mul_blowupCurvatureProfile]
  ring

/-- **Counterexample to the literal $b(\tau)$ coefficient (`Blowup-PRL/main.tex:316`,
`README.md` `## Formalization Notes`)**:
the literal printed expression $b_{\mathrm{lit}}(\tau) = \frac{3/2}{(\tau - \tau_b)^2}$
(which omits the factor of $2$ from $\kappa(\tau) r^2 = b(\tau) \frac{r^2}{2}$) has
$b_{\mathrm{lit}}''(\tau) = \frac{9}{(\tau - \tau_b)^4} \ne \frac{9}{2(\tau - \tau_b)^4} =
2 b_{\mathrm{lit}}(\tau)^2$ for all $\tau \ne \tau_b$. -/
theorem not_literalLeadingQuadraticCoeff_satisfies_ode {τb τ : ℝ} (hτ : τ ≠ τb) :
    iteratedDeriv 2 (literalLeadingQuadraticCoeff τb) τ ≠
      2 * literalLeadingQuadraticCoeff τb τ ^ 2 := by
  have hfun : literalLeadingQuadraticCoeff τb = blowupCurvatureProfile τb := by
    ext t
    rw [literalLeadingQuadraticCoeff_apply, blowupCurvatureProfile_apply, div_div]
  rw [hfun, iteratedDeriv_two_blowupCurvatureProfile hτ, blowupCurvatureProfile_apply]
  have hsub : (τ - τb) ^ 4 > 0 := Even.pow_pos (by decide : Even 4) (sub_ne_zero.mpr hτ)
  intro heq
  have hmul : 9 / (τ - τb) ^ 4 * (τ - τb) ^ 4 =
      2 * (3 / (2 * (τ - τb) ^ 2)) ^ 2 * (τ - τb) ^ 4 :=
    congrArg (· * (τ - τb) ^ 4) heq
  have hsub2 : τ - τb ≠ 0 := sub_ne_zero.mpr hτ
  have h1 : 9 / (τ - τb) ^ 4 * (τ - τb) ^ 4 = 9 := div_mul_cancel₀ 9 hsub.ne'
  have h2 : 2 * (3 / (2 * (τ - τb) ^ 2)) ^ 2 * (τ - τb) ^ 4 = 9 / 2 := by
    field_simp [hsub2]
    ring
  linarith

/-- **Characteristic polynomial of the critical exponent $\beta$ (`Blowup-PRL/main.tex:318-324`)**:
$\beta = \frac{-5 + \sqrt{97}}{4}$ is the positive root of $2 \beta^2 + 5 \beta - 9 = 0$, and
consequently satisfies the Euler-Cauchy indicial equation $(2 \beta + 2)(2 \beta + 3) = 24$,
whereas the literal exponent $2 \beta - 2$ has $(2 \beta - 2)(2 \beta - 1) = 20 - 16 \beta \ne 24$.
-/
theorem criticalExponentBeta_quadratic_eq :
    2 * criticalExponentBeta ^ 2 + 5 * criticalExponentBeta - 9 = 0 ∧
      (2 * criticalExponentBeta + 2) * (2 * criticalExponentBeta + 3) = 24 ∧
      (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 1) ≠ 24 ∧
      (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 1) ≠ 12 := by
  have hsq : Real.sqrt 97 ^ 2 = 97 := Real.sq_sqrt (by norm_num)
  have hquad : 2 * criticalExponentBeta ^ 2 + 5 * criticalExponentBeta - 9 = 0 := by
    rw [criticalExponentBeta_def]
    calc
      2 * ((-5 + Real.sqrt 97) / 4) ^ 2 + 5 * ((-5 + Real.sqrt 97) / 4) - 9 =
          (Real.sqrt 97 ^ 2 - 97) / 8 := by ring
      _ = 0 := by rw [hsq]; ring
  have hind : (2 * criticalExponentBeta + 2) * (2 * criticalExponentBeta + 3) = 24 := by
    linarith [show (2 * criticalExponentBeta + 2) * (2 * criticalExponentBeta + 3) - 24 =
      2 * (2 * criticalExponentBeta ^ 2 + 5 * criticalExponentBeta - 9) by ring]
  have hpos : 1 < criticalExponentBeta := by
    rw [criticalExponentBeta_def]
    have h9 : (9 : ℝ) < Real.sqrt 97 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlit : (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 1) =
      20 - 16 * criticalExponentBeta := by
    linarith [show (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 1) -
      (20 - 16 * criticalExponentBeta) =
      2 * (2 * criticalExponentBeta ^ 2 + 5 * criticalExponentBeta - 9) by ring]
  refine ⟨hquad, hind, ?_, ?_⟩ <;> rw [hlit] <;> linarith

/-- Numerical enclosure $1.212 < \beta < 1.213$ confirming
$\beta = -1.25 + \sqrt{97}/4 = 1.212\ldots$ (`Blowup-PRL/main.tex:321-324`). -/
theorem criticalExponentBeta_bounds :
    (1.212 : ℝ) < criticalExponentBeta ∧ criticalExponentBeta < 1.213 := by
  rw [criticalExponentBeta_def]
  have hlo : (9.848 : ℝ) < Real.sqrt 97 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9.848)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 97 < (9.852 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9.852)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Helper computing the second time derivative of $f_p(\tau) = c_4 / (\tau_b - \tau)^p$ for
$\tau < \tau_b$: $f_p''(\tau) = p (p + 1) c_4 (\tau_b - \tau)^{-p - 2}$. -/
private lemma iteratedDeriv_two_inv_sub_rpow (c4 τb p : ℝ) {τ : ℝ} (hτ : τ < τb) :
    iteratedDeriv 2 (fun t : ℝ ↦ c4 / (τb - t) ^ p) τ =
      p * (p + 1) * c4 / (τb - τ) ^ (p + 2) := by
  have h1 : ∀ t < τb,
      HasDerivAt (fun s : ℝ ↦ c4 / (τb - s) ^ p) (p * c4 * (τb - t) ^ (-p - 1)) t := by
    intro t ht
    have hpos : 0 < τb - t := sub_pos.mpr ht
    have hfun : (fun s : ℝ ↦ c4 / (τb - s) ^ p) =ᶠ[𝓝 t]
        fun s : ℝ ↦ c4 * (τb - s) ^ (-p) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < τb)
      rw [Real.rpow_neg (sub_pos.mpr hs).le, div_eq_mul_inv]
    have hsub : HasDerivAt (fun s : ℝ ↦ τb - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub τb
    have hrp0 : HasDerivAt (fun s : ℝ ↦ (τb - s) ^ (-p))
        (-1 * (-p) * (τb - t) ^ (-p - 1)) t :=
      hsub.rpow_const (p := -p) (Or.inl hpos.ne')
    have hrp := hrp0.const_mul c4
    refine (hrp.congr_of_eventuallyEq hfun).congr_deriv ?_
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (fun s : ℝ ↦ c4 / (τb - s) ^ p) =ᶠ[𝓝 τ]
      fun t : ℝ ↦ p * c4 * (τb - t) ^ (-p - 1) := by
    filter_upwards [isOpen_Iio.mem_nhds hτ] with t (ht : t < τb)
    exact (h1 t ht).deriv
  have hpos : 0 < τb - τ := sub_pos.mpr hτ
  have hsub : HasDerivAt (fun s : ℝ ↦ τb - s) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub τb
  have hrp0 : HasDerivAt (fun s : ℝ ↦ (τb - s) ^ (-p - 1))
      (-1 * (-p - 1) * (τb - τ) ^ (-p - 1 - 1)) τ :=
    hsub.rpow_const (p := -p - 1) (Or.inl hpos.ne')
  have hrp := hrp0.const_mul (p * c4)
  have h2 : HasDerivAt (deriv (fun s : ℝ ↦ c4 / (τb - s) ^ p))
      (p * (p + 1) * c4 / (τb - τ) ^ (p + 2)) τ := by
    refine (hrp.congr_of_eventuallyEq hev).congr_deriv ?_
    have hexp : (-p - 1 : ℝ) - 1 = -(p + 2) := by ring
    rw [hexp, Real.rpow_neg hpos.le, div_eq_mul_inv]
    ring
  exact h2.deriv

/-- **Sharp repair of the quartic coefficient scaling (``,
`Blowup-PRL/main.tex:317-321`, `README.md` `## Formalization Notes`)**:
for any $c_4 \in \mathbb{R}$ and $\tau < \tau_b$, the repaired self-similar quartic profile
$$d(\tau) = \frac{c_4}{(\tau_b - \tau)^{2\beta + 2}}, \qquad \beta = \frac{-5 + \sqrt{97}}{4},$$
satisfies the $r^4/4!$-order ODE $d''(\tau) = 8 b(\tau) d(\tau)$ with
$b(\tau) = \frac{3}{(\tau - \tau_b)^2}$. -/
theorem quarticCoeffProfile_satisfies_ode (c4 τb : ℝ) {τ : ℝ} (hτ : τ < τb) :
    iteratedDeriv 2 (quarticCoeffProfile c4 τb) τ =
      8 * leadingQuadraticCoeff τb τ * quarticCoeffProfile c4 τb τ := by
  have hpos : 0 < τb - τ := sub_pos.mpr hτ
  have hd2 := iteratedDeriv_two_inv_sub_rpow c4 τb (2 * criticalExponentBeta + 2) hτ
  have hfun : quarticCoeffProfile c4 τb =
      fun t : ℝ ↦ c4 / (τb - t) ^ (2 * criticalExponentBeta + 2) :=
    funext (quarticCoeffProfile_apply c4 τb)
  have hLHS : iteratedDeriv 2 (quarticCoeffProfile c4 τb) τ =
      (2 * criticalExponentBeta + 2) * (2 * criticalExponentBeta + 2 + 1) * c4 /
        (τb - τ) ^ (2 * criticalExponentBeta + 2 + 2) := by
    rw [hfun, hd2]
  rw [hLHS, leadingQuadraticCoeff_apply, quarticCoeffProfile_apply]
  have hind : (2 * criticalExponentBeta + 2) * (2 * criticalExponentBeta + 2 + 1) = 24 := by
    rw [show 2 * criticalExponentBeta + 2 + 1 = 2 * criticalExponentBeta + 3 by ring]
    exact criticalExponentBeta_quadratic_eq.2.1
  rw [hind, show (τ - τb) ^ 2 = (τb - τ) ^ 2 by ring,
    Real.rpow_add hpos, Real.rpow_two]
  field_simp [hpos.ne', (Real.rpow_pos_of_pos hpos (2 * criticalExponentBeta + 2)).ne']
  ring

/-- **Counterexample to the literal `` exponent $2\beta - 2$
(`Blowup-PRL/main.tex:318`, `README.md` `## Formalization Notes`)**:
for any nonzero constant $c_4 \ne 0$ and $\tau < \tau_b$, the literal printed profile
$d_{\mathrm{lit}}(\tau) = \frac{c_4}{(\tau_b - \tau)^{2\beta - 2}}$ does not satisfy the
$r^4/4!$-order equation $d''(\tau) = 8 b(\tau) d(\tau)$ under either the repaired leading profile
$b(\tau) = \frac{3}{(\tau - \tau_b)^2}$ or the literal printed profile
$b_{\mathrm{lit}}(\tau) = \frac{3/2}{(\tau - \tau_b)^2}$. -/
theorem not_literalQuarticCoeffProfile_satisfies_ode {c4 : ℝ} (hc4 : c4 ≠ 0) (τb : ℝ)
    {τ : ℝ} (hτ : τ < τb) :
    iteratedDeriv 2 (literalQuarticCoeffProfile c4 τb) τ ≠
        8 * leadingQuadraticCoeff τb τ * literalQuarticCoeffProfile c4 τb τ ∧
      iteratedDeriv 2 (literalQuarticCoeffProfile c4 τb) τ ≠
        8 * literalLeadingQuadraticCoeff τb τ * literalQuarticCoeffProfile c4 τb τ := by
  have hpos : 0 < τb - τ := sub_pos.mpr hτ
  have hd2 := iteratedDeriv_two_inv_sub_rpow c4 τb (2 * criticalExponentBeta - 2) hτ
  have hfun : literalQuarticCoeffProfile c4 τb =
      fun t : ℝ ↦ c4 / (τb - t) ^ (2 * criticalExponentBeta - 2) :=
    funext (literalQuarticCoeffProfile_apply c4 τb)
  have hLHS : iteratedDeriv 2 (literalQuarticCoeffProfile c4 τb) τ =
      (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 2 + 1) * c4 /
        (τb - τ) ^ (2 * criticalExponentBeta - 2 + 2) := by
    rw [hfun, hd2]
  rw [hLHS, leadingQuadraticCoeff_apply, literalLeadingQuadraticCoeff_apply,
    literalQuarticCoeffProfile_apply]
  have hsub : 2 * criticalExponentBeta - 2 + 1 = 2 * criticalExponentBeta - 1 := by ring
  rw [hsub, show (τ - τb) ^ 2 = (τb - τ) ^ 2 by ring,
    Real.rpow_add hpos, Real.rpow_two]
  have hrp_ne : (τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2 ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hpos _).ne' (pow_ne_zero 2 hpos.ne')
  obtain ⟨_, _, hne24, hne12⟩ := criticalExponentBeta_quadratic_eq
  constructor <;> intro heq
  · have hmul := congrArg (· * ((τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2)) heq
    have hL : (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 1) * c4 /
        ((τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2) *
        ((τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2) =
        (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 1) * c4 :=
      div_mul_cancel₀ _ hrp_ne
    have hR : 8 * (3 / (τb - τ) ^ 2) * (c4 / (τb - τ) ^ (2 * criticalExponentBeta - 2)) *
        ((τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2) = 24 * c4 := by
      field_simp [(Real.rpow_pos_of_pos hpos (2 * criticalExponentBeta - 2)).ne', hpos.ne']
      ring
    rw [hL, hR] at hmul
    exact hne24 (mul_right_cancel₀ hc4 hmul)
  · have hmul := congrArg (· * ((τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2)) heq
    have hL : (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 1) * c4 /
        ((τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2) *
        ((τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2) =
        (2 * criticalExponentBeta - 2) * (2 * criticalExponentBeta - 1) * c4 :=
      div_mul_cancel₀ _ hrp_ne
    have hR : 8 * (3 / 2 / (τb - τ) ^ 2) * (c4 / (τb - τ) ^ (2 * criticalExponentBeta - 2)) *
        ((τb - τ) ^ (2 * criticalExponentBeta - 2) * (τb - τ) ^ 2) = 12 * c4 := by
      field_simp [(Real.rpow_pos_of_pos hpos (2 * criticalExponentBeta - 2)).ne', hpos.ne']
      ring
    rw [hL, hR] at hmul
    exact hne12 (mul_right_cancel₀ hc4 hmul)

/-! ### Section 5: Joint Non-Vacuity on 3+1-Dimensional Spherically Symmetric Fields -/

/-- **End-to-end 3+1-dimensional spherically symmetric blow-up instantiation
(`Blowup-PRL/main.tex:245-302`)**:
on concrete $(3+1)$-dimensional spacetime $\mathbb{R} \times \mathbb{R}^3$
(`EuclideanSpace ℝ (Fin 3)`), for any blow-up time $\tau_b > 0$ and center $x_* \in \mathbb{R}^3$,
the spherically symmetric scalar field
$$\Pi(\tau, x) = \kappa(\tau) \|x - x_*\|^2, \qquad
  \kappa(\tau) = \frac{3}{2(\tau - \tau_b)^2},$$
simultaneously satisfies:
1. the $(3+1)$-dimensional nonlinear PDE
   $\partial_\tau^2 \Pi(\tau, x) = \|\vec{\nabla}_x \Pi(\tau, x)\|^2$ on
   $(-\infty, \tau_b) \times \mathbb{R}^3$,
2. stationarity of the minimum point $\Pi(\tau, x_*) = 0$ and $\vec{\nabla}_x \Pi(\tau, x_*) = 0$,
3. the first integral conservation law and exact quadrature identity
   $\int_{\kappa(0)}^{\kappa(\tau)} \frac{du}{\sqrt{C + \frac{8}{3} u^3}} = \tau$ for all
   $\tau \in [0, \tau_b)$, and
4. finite-time blow-up $\kappa(\tau) \to +\infty$ as $\tau \to \tau_b$. -/
theorem exists_threeDim_sphericallySymmetric_blowup_solution (τb : ℝ) (hτb : 0 < τb)
    (xStar : EuclideanSpace ℝ (Fin 3)) :
    let κ := blowupCurvatureProfile τb
    let pi := quadraticRadialAnsatz κ
    let Pi := sphericallySymmetricField xStar pi
    (∀ τ < τb, ∀ x : EuclideanSpace ℝ (Fin 3),
      secondTimeDeriv Pi τ x = ‖spatialGradient Pi τ x‖ ^ 2) ∧
    (∀ τ : ℝ, Pi (τ, xStar) = 0 ∧ spatialGradient Pi τ xStar = 0) ∧
    (∀ τ ∈ Ico (0 : ℝ) τb,
      (∫ u in κ 0..κ τ, 1 / Real.sqrt (curvatureEnergyConstant (κ 0) (deriv κ 0) + 8 / 3 * u ^ 3)) =
        τ) ∧
    Tendsto κ (𝓝[≠] τb) atTop := by
  intro κ pi Pi
  have hpi_diff : ∀ τ r : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ pi (τ, s)) r := by
    intro τ r
    have hfun : (fun s : ℝ ↦ pi (τ, s)) = fun s : ℝ ↦ κ τ * s ^ 2 :=
      funext (quadraticRadialAnsatz_apply κ τ)
    rw [hfun]
    fun_prop
  have hdr0 : ∀ τ : ℝ, radialDeriv pi τ 0 = 0 := by
    intro τ
    simp [pi]
  have hODE_pt :=
    (satisfiesCurvatureODEOn_iff _ _).mp (blowupCurvatureProfile_satisfiesCurvatureODEOn τb).1
  refine ⟨?_, ?_, ?_, (blowupCurvatureProfile_critical_exponent_limit τb).2⟩
  · intro τ hτ x
    rw [norm_spatialGradient_sq_sphericallySymmetricField xStar pi hpi_diff hdr0 τ x]
    have h2 : secondTimeDeriv Pi τ x = secondTimeDeriv pi τ ‖x - xStar‖ := by
      simp only [secondTimeDeriv_apply]
      congr 1
      ext t
      exact sphericallySymmetricField_apply xStar pi t x
    rw [h2, secondTimeDeriv_quadraticRadialAnsatz, radialDeriv_quadraticRadialAnsatz,
      hODE_pt τ hτ.ne]
    ring
  · intro τ
    refine ⟨?_, spatialGradient_sphericallySymmetricField_center xStar pi τ (hpi_diff τ 0) (hdr0 τ)⟩
    simp [Pi, pi]
  · intro τ hτ
    have hU : IsOpen (Iio τb) := isOpen_Iio
    have hconv : Convex ℝ (Iio τb) := convex_Iio τb
    have hODE : SatisfiesCurvatureODEOn κ (Iio τb) :=
      (satisfiesCurvatureODEOn_iff _ _).mpr fun t (ht : t < τb) ↦ hODE_pt t ht.ne
    have hdiff1 : DifferentiableOn ℝ κ (Iio τb) := fun t (ht : t < τb) ↦
      (hasDerivAt_blowupCurvatureProfile ht.ne).differentiableAt.differentiableWithinAt
    have hdiff2 : DifferentiableOn ℝ (deriv κ) (Iio τb) := by
      intro t (ht : t < τb)
      have hev : deriv κ =ᶠ[𝓝 t] fun s : ℝ ↦ -3 / (s - τb) ^ 3 := by
        filter_upwards [isOpen_ne.mem_nhds ht.ne] with s hs
        exact deriv_blowupCurvatureProfile hs
      have hsub : t - τb ≠ 0 := sub_ne_zero.mpr ht.ne
      have hd : DifferentiableAt ℝ (fun s : ℝ ↦ -3 / (s - τb) ^ 3) t := by
        refine DifferentiableAt.div (differentiableAt_const _) (by fun_prop) (pow_ne_zero 3 hsub)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    have hd0 : 0 < deriv κ 0 := by
      change 0 < deriv (blowupCurvatureProfile τb) 0
      rw [deriv_blowupCurvatureProfile hτb.ne]
      have hneg : (0 - τb) ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) (by linarith)
      exact div_pos_of_neg_of_neg (by norm_num) hneg
    have hIcc : Icc 0 τ ⊆ Iio τb := fun s hs ↦ lt_of_le_of_lt hs.2 hτ.2
    exact curvature_quadrature_eq hU hconv hODE hdiff1 hdiff2 hτ.1 hIcc hd0

end Papers.arxiv_2107_14215
