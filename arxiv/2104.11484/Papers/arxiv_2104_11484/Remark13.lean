/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongho Chae, In-Jee Jeong, "Preservation of log-Hölder coefficients of the vorticity in the
transport equation", arXiv:2104.11484, https://arxiv.org/abs/2104.11484, DOI:
https://doi.org/10.1016/j.jde.2022.11.017. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2104_11484.Euler3D
public import Papers.arxiv_2104_11484.Transport

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2104_11484.Counterexamples

/-!
# Remark 1.3 (2D Odd-Odd Biot–Savart Divergence) and 3D Euler Vortex-Stretching Sharpness

Formalization of Remark 1.3 and a 3D Euler vortex-stretching sharpness witness accompanying
Dongho Chae and In-Jee Jeong, *Preservation of log-Hölder coefficients of the vorticity in the
transport equation* (`arXiv:2104.11484`, J. Differential Equations, 2023):

1. **Remark 1.3 (2D odd-odd symmetry and Biot–Savart divergence)**:
   `particleFlow_zero_of_axis_vanishing`, `particleFlow_firstQuadrant_invariance`,
   `logHolder_lower_bound_preserved_firstQuadrant`, `lintegral_biotSavart_firstQuadrant_eq_top`,
   `not_integrableOn_biotSavart_firstQuadrant`, and `not_integrableOn_biotSavart_euler2D_odd_odd`
   show that for an $L^1(0, b; \mathrm{Lip}(\mathbb{R}^2))$ velocity field vanishing normally on
   both axes, the origin is fixed, $(\mathbb{R}_+)^2$ is flow-invariant, a first-quadrant lower
   bound $\omega_0(x) \ge c (\log(1/\|x\|))^{-\gamma}$ persists near $0$, and for $0 < \gamma \le 1$
   the Biot–Savart gradient integral $\int_{(\mathbb{R}_+)^2 \cap B_{r_1}(0)} (y_0 y_1 / \|y\|^4)
   \omega(y, t)\,dy$ diverges to $+\infty$.
2. **3D Euler vortex-stretching sharpness (`exists_euler3D_logHolder_growth_witness`)**:
   An explicit divergence-free 2.5D hyperbolic-strain solution $(u, \omega)$ of 3D Euler with
   $u \in L^1(0, 1; C^1(\mathbb{R}^3) \cap \mathrm{Lip}(\mathbb{R}^3))$ and rough initial vorticity
   satisfies $[\omega_0]_{(\log(1/s))^{-\gamma}; 0} = 1$ while
   $[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = e^t$ on $[0, 1]$.

Uses only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_11484

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Remark 1.3: Odd-odd 2D symmetry and first-quadrant Biot–Savart divergence -/

section Remark13

/-- For a 2D velocity field vanishing normally on both coordinate axes, the origin is fixed by the
particle trajectory flow on $[0, b]$. -/
theorem particleFlow_zero_of_axis_vanishing {u : ℝ → E₂ → E₂} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (hu0 : ∀ t ∈ Icc 0 b, ∀ x : E₂, x 0 = 0 → u t x 0 = 0)
    (hu1 : ∀ t ∈ Icc 0 b, ∀ x : E₂, x 1 = 0 → u t x 1 = 0) :
    ∀ t ∈ Icc 0 b, particleFlow hu 0 t = 0 := by
  intro t ht
  have hsol : ∀ r ∈ Icc 0 b, (0 : E₂) = 0 + ∫ s in (0 : ℝ)..r, u s 0 := fun r hr ↦ by
    have hcongr : EqOn (fun s ↦ u s 0) (fun _ ↦ (0 : E₂)) (uIcc 0 r) := fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs
      ext i; fin_cases i
      · exact hu0 s ⟨hs.1, hs.2.trans hr.2⟩ 0 rfl
      · exact hu1 s ⟨hs.1, hs.2.trans hr.2⟩ 0 rfl
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero]
  exact (hu.eqOn_forwardSol_of_eq_add_intervalIntegral continuousOn_const hsol ht).symm

private lemma fin2_eq_smul_single {i : Fin 2} {z : E₂} (hz : z i = 0) :
    z = z (i + 1) • EuclideanSpace.single (i + 1) (1 : ℝ) := by
  ext k; fin_cases i <;> fin_cases k <;> simp_all

private lemma isCaratheodoryLipschitzOn_axis {u : ℝ → E₂ → E₂} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (i : Fin 2) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s (y : ℝ) ↦ u s (y • EuclideanSpace.single (i + 1) (1 : ℝ)) (i + 1)) 0 b L := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hu.le, hu.integrableOn_bound, hu.ae_nonneg, fun y ↦ ?_, ?_, ?_⟩
  · exact (EuclideanSpace.proj (i + 1) : E₂ →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable _)
  · simp only [zero_smul]
    exact (EuclideanSpace.proj (i + 1) : E₂ →L[ℝ] ℝ).integrable_comp hu.integrableOn_zero
  · filter_upwards [hu.ae_lipschitz] with s hs y₁ y₂
    have h1 := PiLp.norm_apply_le (u s (y₁ • EuclideanSpace.single (i + 1) (1 : ℝ)) -
      u s (y₂ • EuclideanSpace.single (i + 1) (1 : ℝ))) (i + 1)
    have h2 : ‖y₁ • EuclideanSpace.single (i + 1) (1 : ℝ) -
        y₂ • EuclideanSpace.single (i + 1) (1 : ℝ)‖ = ‖y₁ - y₂‖ := by
      rw [← sub_smul, norm_smul]; simp
    exact h1.trans ((hs _ _).trans_eq (by rw [h2]))

private lemma particleFlow_coord_zero_of_initial_zero {u : ℝ → E₂ → E₂} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {i : Fin 2}
    (hui : ∀ t ∈ Icc 0 b, ∀ x : E₂, x i = 0 → u t x i = 0)
    {x : E₂} (hx : x i = 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    (particleFlow hu x t) i = 0 := by
  have hji : i ≠ i + 1 := by fin_cases i <;> decide
  let hv := isCaratheodoryLipschitzOn_axis hu i
  let ψ : ℝ → E₂ := fun s ↦ hv.forwardSol (x (i + 1)) s • EuclideanSpace.single (i + 1) (1 : ℝ)
  have hψ_sol : ∀ r ∈ Icc 0 b, ψ r = x + ∫ s in (0 : ℝ)..r, u s (ψ s) := fun r hr ↦ by
    have hcongr : EqOn (fun s ↦ u s (ψ s))
        (fun s ↦ u s (ψ s) (i + 1) • EuclideanSpace.single (i + 1) (1 : ℝ)) (uIcc 0 r) :=
      fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs
        exact fin2_eq_smul_single (hui s ⟨hs.1, hs.2.trans hr.2⟩ (ψ s) (by simp [ψ, hji]))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
      fin2_eq_smul_single hx, ← add_smul]
    exact congrArg (· • EuclideanSpace.single (i + 1) (1 : ℝ))
      (hv.forwardSol_eq_add_intervalIntegral (x (i + 1)) r hr)
  have hψ_cont : ContinuousOn ψ (Icc 0 b) :=
    (hv.continuousOn_forwardSol (x (i + 1))).smul continuousOn_const
  rw [particleFlow_def, ← hu.eqOn_forwardSol_of_eq_add_intervalIntegral hψ_cont hψ_sol ht]
  simp [ψ, hji]

private lemma initial_coord_zero_of_particleFlow_zero {u : ℝ → E₂ → E₂} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {i : Fin 2}
    (hui : ∀ t ∈ Icc 0 b, ∀ x : E₂, x i = 0 → u t x i = 0)
    {x : E₂} {s₁ : ℝ} (hs₁ : s₁ ∈ Icc 0 b) (hzero : (particleFlow hu x s₁) i = 0) :
    x i = 0 := by
  have hji : i ≠ i + 1 := by fin_cases i <;> decide
  let hu' := isCaratheodoryLipschitzOn_mono hu hs₁.1 (Icc_subset_Icc_right hs₁.2)
  let hv' := isCaratheodoryLipschitzOn_mono (isCaratheodoryLipschitzOn_axis hu i)
    hs₁.1 (Icc_subset_Icc_right hs₁.2)
  let ψ : ℝ → E₂ := fun s ↦
    hv'.backwardSol ((particleFlow hu x s₁) (i + 1)) s • EuclideanSpace.single (i + 1) (1 : ℝ)
  have hψ_cont : ContinuousOn ψ (Icc 0 s₁) :=
    (hv'.continuousOn_backwardSol _).smul continuousOn_const
  have hψ_sol : ∀ r ∈ Icc 0 s₁,
      ψ r = particleFlow hu x s₁ - ∫ s in r..s₁, u s (ψ s) := fun r hr ↦ by
    have hcongr : EqOn (fun s ↦ u s (ψ s))
        (fun s ↦ u s (ψ s) (i + 1) • EuclideanSpace.single (i + 1) (1 : ℝ)) (uIcc r s₁) :=
      fun s hs ↦ by
        rw [uIcc_of_le hr.2] at hs
        exact fin2_eq_smul_single
          (hui s ⟨hr.1.trans hs.1, hs.2.trans hs₁.2⟩ (ψ s) (by simp [ψ, hji]))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
      fin2_eq_smul_single hzero, ← sub_smul]
    exact congrArg (· • EuclideanSpace.single (i + 1) (1 : ℝ))
      (hv'.backwardSol_eq_sub_intervalIntegral _ r hr)
  have hφ_hint := hu'.integrableOn_comp
    ((continuousOn_particleFlow hu x).mono (Icc_subset_Icc_right hs₁.2))
  have hφ_sol : ∀ r ∈ Icc 0 s₁,
      particleFlow hu x r = particleFlow hu x s₁ - ∫ s in r..s₁, u s (particleFlow hu x s) := by
    intro r hr
    have h1 := particleFlow_eq_add_intervalIntegral hu x (Icc_subset_Icc_right hs₁.2 hr)
    have h2 := particleFlow_eq_add_intervalIntegral hu x hs₁
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hφ_hint.mono_set (Icc_subset_Icc_right hr.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
        (hφ_hint.mono_set (Icc_subset_Icc_left hr.1)))
    rw [h2, ← hadj, h1]; abel
  have h0 : (0 : ℝ) ∈ Icc 0 s₁ := left_mem_Icc.mpr hs₁.1
  have hx_eq : x = ψ 0 := by
    rw [← particleFlow_zero hu x,
      hu'.eqOn_backwardSol_of_eq_sub_intervalIntegral
        ((continuousOn_particleFlow hu x).mono (Icc_subset_Icc_right hs₁.2)) hφ_sol h0,
      ← hu'.eqOn_backwardSol_of_eq_sub_intervalIntegral hψ_cont hψ_sol h0]
  rw [hx_eq]; simp [ψ, hji]

private lemma particleFlow_coord_pos_iff {u : ℝ → E₂ → E₂} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {i : Fin 2}
    (hui : ∀ t ∈ Icc 0 b, ∀ x : E₂, x i = 0 → u t x i = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) (x : E₂) :
    0 < (particleFlow hu x t) i ↔ 0 < x i := by
  have hcont : ContinuousOn (fun s ↦ (particleFlow hu x s) i) (Icc 0 t) :=
    (EuclideanSpace.proj i : E₂ →L[ℝ] ℝ).continuous.comp_continuousOn
      ((continuousOn_particleFlow hu x).mono (Icc_subset_Icc_right ht.2))
  constructor
  · intro hpos; by_contra hle; push Not at hle
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc ht.1 hcont
      (by rw [particleFlow_zero]; exact ⟨hle, hpos.le⟩)
    have hx0 := initial_coord_zero_of_particleFlow_zero hu hui
      (Icc_subset_Icc_right ht.2 hs₁) hs₁_eq
    linarith [particleFlow_coord_zero_of_initial_zero hu hui hx0 ht]
  · intro hpos; by_contra hle; push Not at hle
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc' ht.1 hcont
      (by rw [particleFlow_zero]; exact ⟨hle, hpos.le⟩)
    linarith [initial_coord_zero_of_particleFlow_zero hu hui (Icc_subset_Icc_right ht.2 hs₁) hs₁_eq]

/-- **First-quadrant invariance under odd-odd 2D flows:**
for an $L^1$-Carathéodory–Lipschitz velocity field $u$ on $[0, b]$ whose normal component vanishes
along both coordinate axes, the particle trajectory map $\varphi(\cdot, t)$ preserves the open
first quadrant $\{x \in \mathbb{R}^2 : x_0 > 0,\, x_1 > 0\}$. -/
theorem particleFlow_firstQuadrant_invariance {u : ℝ → E₂ → E₂} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (hu0 : ∀ t ∈ Icc 0 b, ∀ x : E₂, x 0 = 0 → u t x 0 = 0)
    (hu1 : ∀ t ∈ Icc 0 b, ∀ x : E₂, x 1 = 0 → u t x 1 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) (x : E₂) :
    (0 < (particleFlow hu x t) 0 ∧ 0 < (particleFlow hu x t) 1) ↔ (0 < x 0 ∧ 0 < x 1) :=
  and_congr (particleFlow_coord_pos_iff hu hu0 ht x) (particleFlow_coord_pos_iff hu hu1 ht x)

/-- **Persistence of first-quadrant log-Hölder lower bounds:**
if $\omega_0(x) \ge c (\log(1/\|x\|))^{-\gamma}$ near the origin in the open first quadrant and
$\omega_t(\varphi(x, t)) = \omega_0(x)$ for a 2D $L^1$-Carathéodory–Lipschitz flow vanishing
normally on both axes, then $\omega_t(y) \ge (c / 2) (\log(1/\|y\|))^{-\gamma}$ on a smaller
first-quadrant ball around the origin. -/
theorem logHolder_lower_bound_preserved_firstQuadrant {u : ℝ → E₂ → E₂} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (hu0 : ∀ t ∈ Icc 0 b, ∀ x : E₂, x 0 = 0 → u t x 0 = 0)
    (hu1 : ∀ t ∈ Icc 0 b, ∀ x : E₂, x 1 = 0 → u t x 1 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) {ω₀ ωt : E₂ → ℝ}
    (hlag : ∀ x : E₂, ωt (particleFlow hu x t) = ω₀ x)
    {γ c r₀ : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hlow : ∀ x : E₂, 0 < x 0 → 0 < x 1 → x ∈ ball 0 r₀ → c * logHolderModulus γ ‖x‖ ≤ ω₀ x) :
    ∃ r₁ > 0, ∀ y : E₂, 0 < y 0 → 0 < y 1 → y ∈ ball 0 r₁ →
      (c / 2) * logHolderModulus γ ‖y‖ ≤ ωt y := by
  set I : ℝ := ∫ s in (0 : ℝ)..t, L s
  set μ : ℝ := Real.exp I
  have hI_nn : 0 ≤ I := integral_lipschitz_nonneg hu ht
  have hμ_pos : 0 < μ := Real.exp_pos I
  set α : ℝ := (2 : ℝ) ^ (1 / γ) - 1
  have hα_pos : 0 < α := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hγ))
  set r₁ : ℝ := min (r₀ / (2 * μ)) (min (1 / (2 * μ)) (Real.exp (-(I / α + 1))))
  refine ⟨r₁, lt_min (by positivity) (lt_min (by positivity) (Real.exp_pos _)),
    fun y hy0 hy1 hy_ball ↦ ?_⟩
  let x : E₂ := (particleFlowEquiv hu ht).symm y
  have hΦx : particleFlow hu x t = y := by
    rw [← particleFlowEquiv_apply hu ht x]; exact (particleFlowEquiv hu ht).apply_symm_apply y
  have hbi := particleFlow_biLipschitz_bounds hu ht x 0
  rw [hΦx, particleFlow_zero_of_axis_vanishing hu hu0 hu1 t ht, sub_zero, sub_zero] at hbi
  have hx_pos : 0 < x 0 ∧ 0 < x 1 :=
    (particleFlow_firstQuadrant_invariance hu hu0 hu1 ht x).mp (hΦx.symm ▸ ⟨hy0, hy1⟩)
  have hy_pos : 0 < ‖y‖ := by
    have := PiLp.norm_apply_le y (0 : Fin 2); rw [Real.norm_eq_abs,
      abs_of_pos hy0] at this; linarith
  have hx_norm_pos : 0 < ‖x‖ := by
    have := PiLp.norm_apply_le x (0 : Fin 2)
    rw [Real.norm_eq_abs, abs_of_pos hx_pos.1] at this; linarith
  rw [mem_ball, dist_zero_right] at hy_ball
  have hx_le : ‖x‖ ≤ μ * ‖y‖ := by have h1 := hbi.1; rw [inv_mul_le_iff₀ hμ_pos] at h1; linarith
  have hx_ball : x ∈ ball (0 : E₂) r₀ := by
    rw [mem_ball, dist_zero_right]
    have hlt := mul_lt_mul_of_pos_left (hy_ball.trans_le (min_le_left _ _)) hμ_pos
    rw [show μ * (r₀ / (2 * μ)) = r₀ / 2 by field_simp [hμ_pos.ne']] at hlt; linarith
  have hx_lt_one : ‖x‖ < 1 := by
    have hlt := mul_lt_mul_of_pos_left
      (hy_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hμ_pos
    rw [show μ * (1 / (2 * μ)) = 1 / 2 by field_simp [hμ_pos.ne']] at hlt; linarith
  have hlogx_pos : 0 < Real.log (1 / ‖x‖) := Real.log_pos ((one_lt_div hx_norm_pos).mpr hx_lt_one)
  have hlogy_gt : I / α + 1 < Real.log (1 / ‖y‖) := by
    have hlt := Real.log_lt_log hy_pos
      (hy_ball.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.log_exp] at hlt; rw [one_div, Real.log_inv]; linarith
  have hlogy_pos : 0 < Real.log (1 / ‖y‖) := by linarith [div_nonneg hI_nn hα_pos.le]
  have hlogx_le : Real.log (1 / ‖x‖) ≤ (2 : ℝ) ^ (1 / γ) * Real.log (1 / ‖y‖) := by
    have hinv_le : 1 / ‖x‖ ≤ μ * (1 / ‖y‖) := by
      rw [mul_one_div, div_le_div_iff₀ hx_norm_pos hy_pos, one_mul]; linarith [hbi.2]
    have h1 := Real.log_le_log (one_div_pos.mpr hx_norm_pos) hinv_le
    rw [Real.log_mul hμ_pos.ne' (one_div_pos.mpr hy_pos).ne', Real.log_exp] at h1
    have hI_le : I ≤ α * Real.log (1 / ‖y‖) :=
      ((div_lt_iff₀ hα_pos).mp (by linarith)).le.trans_eq (mul_comm _ _)
    have hα1 : α + 1 = (2 : ℝ) ^ (1 / γ) := by simp [α]
    nlinarith
  have hmod_le : (1 / 2 : ℝ) * logHolderModulus γ ‖y‖ ≤ logHolderModulus γ ‖x‖ := by
    rw [logHolderModulus_def, logHolderModulus_def]
    have hrpow := Real.rpow_le_rpow_of_nonpos hlogx_pos hlogx_le (neg_nonpos.mpr hγ.le)
    rw [Real.mul_rpow (by positivity) hlogy_pos.le, ← Real.rpow_mul (by norm_num),
      show 1 / γ * -γ = -1 by field_simp [hγ.ne'], Real.rpow_neg_one, ← one_div] at hrpow
    exact hrpow
  have hω_eq : ωt y = ω₀ x := by rw [← hΦx, hlag x]
  rw [hω_eq]
  calc (c / 2) * logHolderModulus γ ‖y‖
    _ = c * ((1 / 2 : ℝ) * logHolderModulus γ ‖y‖) := by ring
    _ ≤ c * logHolderModulus γ ‖x‖ := mul_le_mul_of_nonneg_left hmod_le hc.le
    _ ≤ ω₀ x := hlow x hx_pos.1 hx_pos.2 hx_ball

private lemma continuousOn_inv_log_rpow {γ a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (fun r : ℝ ↦ (r * (Real.log (1 / r)) ^ γ)⁻¹) (Icc a b) := by
  intro r hr
  have hr_pos : 0 < r := ha.trans_le hr.1
  have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr_pos).mpr (hr.2.trans_lt hb))
  have hlog_c : ContinuousAt (fun s ↦ Real.log (1 / s)) r :=
    (Real.continuousAt_log (one_div_pos.mpr hr_pos).ne').comp
      (continuousAt_const.div continuousAt_id hr_pos.ne')
  exact ((continuousAt_id.mul (hlog_c.rpow continuousAt_const (Or.inl hlog_pos.ne'))).inv₀
    (mul_ne_zero hr_pos.ne' (Real.rpow_pos_of_pos hlog_pos γ).ne')).continuousWithinAt

/-- **Divergence of the first-quadrant Biot–Savart gradient integral (`γ ≤ 1`):**
whenever $0 < \gamma \le 1$ and $\omega(y) \ge c (\log(1/\|y\|))^{-\gamma}$ near the origin in the
open first quadrant, the Lebesgue integral of $(y_0 y_1 / \|y\|^4) \omega(y)$ over
$(\mathbb{R}_+)^2 \cap B_{r_1}(0)$ equals $+\infty$. -/
theorem lintegral_biotSavart_firstQuadrant_eq_top {γ c r₁ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 < c) (hr₁ : 0 < r₁)
    {ω : E₂ → ℝ}
    (hlow : ∀ y : E₂, 0 < y 0 → 0 < y 1 → y ∈ ball 0 r₁ → c * logHolderModulus γ ‖y‖ ≤ ω y) :
    (∫⁻ y in {y : E₂ | 0 < y 0 ∧ 0 < y 1} ∩ ball 0 r₁,
      ENNReal.ofReal (y 0 * y 1 / ‖y‖ ^ 4 * ω y)) = ⊤ := by
  set δ : ℝ := min (r₁ / 2) (Real.exp (-1) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₁) (half_pos (Real.exp_pos (-1)))
  have h2δ_le_r1 : 2 * δ ≤ r₁ := by linarith [min_le_left (r₁ / 2) (Real.exp (-1) / 2)]
  have h2δ_le_exp : 2 * δ ≤ Real.exp (-1) := by linarith [min_le_right (r₁ / 2) (Real.exp (-1) / 2)]
  have hδ_lt_exp : δ < Real.exp (-1) := by linarith
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let e : E₂ ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))
  let S : Set E₂ := {y : E₂ | 0 < y 0 ∧ 0 < y 1} ∩ ball 0 r₁
  let f : E₂ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (y 0 * y 1 / ‖y‖ ^ 4 * ω y)
  have hS_meas : MeasurableSet S := by
    have h0 : MeasurableSet {y : E₂ | 0 < y 0} :=
      measurableSet_lt measurable_const (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).measurable
    have h1 : MeasurableSet {y : E₂ | 0 < y 1} :=
      measurableSet_lt measurable_const (EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).measurable
    exact (h0.inter h1).inter measurableSet_ball
  have hlower : ∀ ε ∈ Ioo (0 : ℝ) δ,
      ENNReal.ofReal ((c / 16) * ∫ r in ε..δ, (r * (Real.log (1 / r)) ^ γ)⁻¹) ≤
        ∫⁻ y in S, f y := by
    intro ε hε
    let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo ε δ ∧ p.2 ∈ Ioo (p.1 / 2) p.1}
    have hW_meas : MeasurableSet W :=
      (measurableSet_Ioo.preimage measurable_fst).inter
        ((measurableSet_lt (measurable_fst.div_const 2) measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((c / 8) * (r ^ 2 * (Real.log (1 / r)) ^ γ)⁻¹)
    have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_id.pow_const 2).mul
        ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const γ)).inv)
    have hpoint : ∀ y : E₂, (e ⁻¹' W).indicator (fun y ↦ g (y 0)) y ≤ S.indicator f y := by
      intro y
      by_cases hyW : y ∈ e ⁻¹' W
      · have hy0_mem : y 0 ∈ Ioo ε δ := hyW.1
        have hy1_mem : y 1 ∈ Ioo (y 0 / 2) (y 0) := hyW.2
        have hy0_pos : 0 < y 0 := hε.1.trans hy0_mem.1
        have hy1_pos : 0 < y 1 := (half_pos hy0_pos).trans hy1_mem.1
        have hsq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hsq_le : ‖y‖ ^ 2 ≤ 2 * (y 0) ^ 2 := by nlinarith [hy1_mem.2, hy1_pos]
        have hnorm_lt_2δ : ‖y‖ < 2 * δ := by
          have : ‖y‖ ^ 2 < (2 * δ) ^ 2 := by nlinarith [hy0_mem.2, hy0_pos, hδ_pos]
          nlinarith [norm_nonneg y, hδ_pos]
        have hy_ball : y ∈ ball (0 : E₂) r₁ := by rw [mem_ball, dist_zero_right]; linarith
        simp only [indicator_of_mem hyW,
          indicator_of_mem (show y ∈ S from ⟨⟨hy0_pos, hy1_pos⟩, hy_ball⟩), g, f]
        refine ENNReal.ofReal_le_ofReal ?_
        have hy0_le : y 0 ≤ ‖y‖ := by
          have h1 := PiLp.norm_apply_le y (0 : Fin 2)
          rwa [Real.norm_eq_abs, abs_of_pos hy0_pos] at h1
        have hnorm_pos : 0 < ‖y‖ := hy0_pos.trans_le hy0_le
        have hlog_n : 0 < Real.log (1 / ‖y‖) := Real.log_pos
          ((one_lt_div hnorm_pos).mpr (hnorm_lt_2δ.trans (h2δ_le_exp.trans_lt hexp_lt_one)))
        have hlog_le : Real.log (1 / ‖y‖) ≤ Real.log (1 / y 0) :=
          Real.log_le_log (one_div_pos.mpr hnorm_pos) (one_div_le_one_div_of_le hy0_pos hy0_le)
        have hlog_y0 : 0 < Real.log (1 / y 0) := hlog_n.trans_le hlog_le
        have hmod_le : logHolderModulus γ (y 0) ≤ logHolderModulus γ ‖y‖ := by
          rw [logHolderModulus_def, logHolderModulus_def]
          exact Real.rpow_le_rpow_of_nonpos hlog_n hlog_le (neg_nonpos.mpr hγ0.le)
        have hpow4 : ‖y‖ ^ 4 ≤ 4 * (y 0) ^ 4 := by
          rw [show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg ‖y‖, sq_nonneg (y 0)]
        have hkern : 1 / (8 * (y 0) ^ 2) ≤ y 0 * y 1 / ‖y‖ ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 1 * ‖y‖ ^ 4 ≤ 4 * (y 0) ^ 4 := by linarith
            _ = (y 0 / 2) * (8 * (y 0) ^ 3) := by ring
            _ ≤ y 1 * (8 * (y 0) ^ 3) := mul_le_mul_of_nonneg_right hy1_mem.1.le (by positivity)
            _ = y 0 * y 1 * (8 * (y 0) ^ 2) := by ring
        have hrew : (c / 8) * ((y 0) ^ 2 * (Real.log (1 / y 0)) ^ γ)⁻¹ =
            1 / (8 * (y 0) ^ 2) * (c * logHolderModulus γ (y 0)) := by
          rw [logHolderModulus_def, Real.rpow_neg hlog_y0.le]
          field_simp [hy0_pos.ne', (Real.rpow_pos_of_pos hlog_y0 γ).ne']
        rw [hrew]
        exact mul_le_mul hkern
          ((mul_le_mul_of_nonneg_left hmod_le hc.le).trans (hlow y hy0_pos hy1_pos hy_ball))
          (mul_nonneg hc.le (Real.rpow_pos_of_pos hlog_y0 _).le)
          (div_nonneg (mul_nonneg hy0_pos.le hy1_pos.le) (by positivity))
      · simp [indicator_of_notMem hyW]
    have hstep1 : ∫⁻ y, (e ⁻¹' W).indicator (fun y ↦ g (y 0)) y ≤ ∫⁻ y in S, f y := by
      rw [← lintegral_indicator hS_meas]; exact lintegral_mono hpoint
    have hstep2 : ∫⁻ y, (e ⁻¹' W).indicator (fun y ↦ g (y 0)) y =
        ∫⁻ p : ℝ × ℝ, W.indicator (fun p ↦ g p.1) p := by
      have hcomp : ∀ y : E₂, (e ⁻¹' W).indicator (fun y ↦ g (y 0)) y =
          (W.indicator (fun p : ℝ × ℝ ↦ g p.1)) (e y) := fun y ↦ by
        by_cases hy : y ∈ e ⁻¹' W
        · have hy' : e y ∈ W := hy
          rw [indicator_of_mem hy, indicator_of_mem hy']; rfl
        · simp [indicator_of_notMem hy, indicator_of_notMem (show e y ∉ W from hy)]
      simp_rw [hcomp]; exact he.lintegral_comp_emb e.measurableEmbedding _
    have hstep3 : ∫⁻ p : ℝ × ℝ, W.indicator (fun p ↦ g p.1) p =
        ∫⁻ r in Ioo ε δ, ENNReal.ofReal ((c / 16) * (r * (Real.log (1 / r)) ^ γ)⁻¹) := by
      have hind_meas : Measurable (W.indicator (fun p : ℝ × ℝ ↦ g p.1)) :=
        (hg_meas.comp measurable_fst).indicator hW_meas
      rw [Measure.volume_eq_prod, lintegral_prod _ hind_meas.aemeasurable]
      have hinner : ∀ r : ℝ, ∫⁻ z : ℝ, W.indicator (fun p : ℝ × ℝ ↦ g p.1) (r, z) =
          (Ioo ε δ).indicator
            (fun r ↦ ENNReal.ofReal ((c / 16) * (r * (Real.log (1 / r)) ^ γ)⁻¹)) r := by
        intro r
        by_cases hr : r ∈ Ioo ε δ
        · have hr_pos : 0 < r := hε.1.trans hr.1
          have hlog_pos : 0 < Real.log (1 / r) :=
            Real.log_pos ((one_lt_div hr_pos).mpr (hr.2.trans (hδ_lt_exp.trans hexp_lt_one)))
          have heq_z : (fun z : ℝ ↦ W.indicator (fun p : ℝ × ℝ ↦ g p.1) (r, z)) =
              (Ioo (r / 2) r).indicator (fun _ ↦ g r) := by
            ext z; by_cases hz : z ∈ Ioo (r / 2) r
            · simp [indicator_of_mem (show (r, z) ∈ W from ⟨hr, hz⟩), indicator_of_mem hz]
            · simp [indicator_of_notMem (show (r, z) ∉ W from fun h ↦ hz h.2),
              indicator_of_notMem hz]
          rw [heq_z, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            indicator_of_mem hr, show r - r / 2 =
              r / 2 by ring, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hr_pos.ne', (Real.rpow_pos_of_pos hlog_pos γ).ne']; ring
        · have heq_z : (fun z : ℝ ↦ W.indicator (fun p : ℝ × ℝ ↦ g p.1) (r, z)) = fun _ ↦ 0 := by
            ext z; simp [indicator_of_notMem (show (r, z) ∉ W from fun h ↦ hr h.1)]
          rw [heq_z, lintegral_zero, indicator_of_notMem hr]
      simp_rw [hinner]; rw [lintegral_indicator measurableSet_Ioo]
    have hint_eq : ENNReal.ofReal ((c / 16) * ∫ r in ε..δ, (r * (Real.log (1 / r)) ^ γ)⁻¹) =
        ∫⁻ r in Ioo ε δ, ENNReal.ofReal ((c / 16) * (r * (Real.log (1 / r)) ^ γ)⁻¹) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hε.2.le,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ofReal_integral_eq_lintegral_ofReal]
      · exact ((continuousOn_inv_log_rpow hε.1 (hδ_lt_exp.trans hexp_lt_one)).const_mul
          (c / 16)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr_pos : 0 < r := hε.1.trans hr.1
        have hlog_pos : 0 < Real.log (1 / r) :=
          Real.log_pos ((one_lt_div hr_pos).mpr (hr.2.trans (hδ_lt_exp.trans hexp_lt_one)))
        exact mul_nonneg (by positivity)
          (inv_nonneg.mpr (mul_nonneg hr_pos.le (Real.rpow_pos_of_pos hlog_pos γ).le))
    exact (by rw [hstep2, hstep3, ← hint_eq] : _ = _).trans_le hstep1
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  set C : ℝ := ∫ r in δ..(Real.exp (-1)), (r * (Real.log (1 / r)) ^ γ)⁻¹
  have htend : Tendsto
      (fun ε : ℝ ↦ (c / 16) * ((∫ r in ε..(Real.exp (-1)), (r * (Real.log (1 / r)) ^ γ)⁻¹) - C))
      (𝓝[>] 0) atTop :=
    ((tendsto_integral_inv_mul_log_rpow_atTop hγ1).atTop_add tendsto_const_nhds).const_mul_atTop
      (by positivity)
  have hev_M : ∀ᶠ ε : ℝ in 𝓝[>] 0, (M : ℝ) ≤
      (c / 16) * ((∫ r in ε..(Real.exp (-1)), (r * (Real.log (1 / r)) ^ γ)⁻¹) - C) :=
    htend (Ici_mem_atTop (M : ℝ))
  obtain ⟨ε, hε_M, hε_mem⟩ := (hev_M.and (Ioo_mem_nhdsGT hδ_pos)).exists
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hε_mem.2.le).mpr
      (continuousOn_inv_log_rpow hε_mem.1 (hδ_lt_exp.trans hexp_lt_one)).integrableOn_Icc)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hδ_lt_exp.le).mpr
      (continuousOn_inv_log_rpow hδ_pos hexp_lt_one).integrableOn_Icc)
  have hsub : (∫ r in ε..δ, (r * (Real.log (1 / r)) ^ γ)⁻¹) =
      (∫ r in ε..(Real.exp (-1)), (r * (Real.log (1 / r)) ^ γ)⁻¹) - C := by linarith
  have hle_M : (M : ℝ≥0∞) ≤
      ENNReal.ofReal ((c / 16) * ∫ r in ε..δ, (r * (Real.log (1 / r)) ^ γ)⁻¹) := by
    rw [hsub, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hε_M
  exact hle_M.trans (hlower ε hε_mem)

/-- **Non-integrability of the first-quadrant Biot–Savart gradient integrand (`γ ≤ 1`).** -/
theorem not_integrableOn_biotSavart_firstQuadrant {γ c r₁ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 < c) (hr₁ : 0 < r₁)
    {ω : E₂ → ℝ}
    (hlow : ∀ y : E₂, 0 < y 0 → 0 < y 1 → y ∈ ball 0 r₁ → c * logHolderModulus γ ‖y‖ ≤ ω y) :
    ¬ IntegrableOn (fun y : E₂ ↦ y 0 * y 1 / ‖y‖ ^ 4 * ω y)
      ({y : E₂ | 0 < y 0 ∧ 0 < y 1} ∩ ball 0 r₁) := by
  intro hint
  have hle : (∫⁻ y in {y : E₂ | 0 < y 0 ∧ 0 < y 1} ∩ ball 0 r₁,
      ENNReal.ofReal (y 0 * y 1 / ‖y‖ ^ 4 * ω y)) ≤
      ∫⁻ y in {y : E₂ | 0 < y 0 ∧ 0 < y 1} ∩ ball 0 r₁, ‖y 0 * y 1 / ‖y‖ ^ 4 * ω y‖ₑ :=
    lintegral_mono fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [lintegral_biotSavart_firstQuadrant_eq_top hγ0 hγ1 hc hr₁ hlow] at hle
  exact not_top_lt (hle.trans_lt hint.2)

/-- **Remark 1.3 corollary for odd-odd Lagrangian 2D Euler vorticity:**
for any $0 < \gamma \le 1$, if $(u, \omega)$ is a Lagrangian 2D Euler vorticity solution on
$[0, b]$ with $u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^2))$ vanishing normally along both axes and
$\omega_0(x) \ge c (\log(1/\|x\|))^{-\gamma}$ near $0$ in $(\mathbb{R}_+)^2$, then at every
$t \in [0, b]$ the first-quadrant Biot–Savart gradient integrand $(y_0 y_1 / \|y\|^4) \omega(y, t)$
fails to be Lebesgue integrable on $(\mathbb{R}_+)^2 \cap B_{r_1}(0)$ for some $r_1 > 0$. -/
theorem not_integrableOn_biotSavart_euler2D_odd_odd {ω₀ : E₂ → ℝ} {b : ℝ} {L : ℝ → ℝ}
    {u : ℝ → E₂ → E₂} (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {ωv : ℝ → E₂ → ℝ}
    (heuler : IsLagrangianEuler2DVorticityOn ω₀ b u hu ωv)
    (hu0 : ∀ t ∈ Icc 0 b, ∀ x : E₂, x 0 = 0 → u t x 0 = 0)
    (hu1 : ∀ t ∈ Icc 0 b, ∀ x : E₂, x 1 = 0 → u t x 1 = 0)
    {γ c r₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hlow : ∀ x : E₂, 0 < x 0 → 0 < x 1 → x ∈ ball 0 r₀ → c * logHolderModulus γ ‖x‖ ≤ ω₀ x)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ∃ r₁ > 0, ¬ IntegrableOn (fun y : E₂ ↦ y 0 * y 1 / ‖y‖ ^ 4 * ωv t y)
      ({y : E₂ | 0 < y 0 ∧ 0 < y 1} ∩ ball 0 r₁) := by
  obtain ⟨r₁, hr₁, hlow_t⟩ := logHolder_lower_bound_preserved_firstQuadrant hu hu0 hu1 ht
    (heuler.2 t ht) hγ0 hc hr₀ hlow
  exact ⟨r₁, hr₁, not_integrableOn_biotSavart_firstQuadrant hγ0 hγ1 (half_pos hc) hr₁ hlow_t⟩

end Remark13

/-! ### 2. 3D Euler vortex-stretching sharpness witness -/

section Euler3DSharpness

private def stretchProfile (γ s : ℝ) : ℝ :=
  if s = 0 then 0 else ((1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / s ^ 2)) ^ (-γ)

private lemma stretchProfile_gt_one {s : ℝ} (hs : s ≠ 0) :
    1 < (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / s ^ 2) := by
  have hlog : 2 < Real.log (Real.exp 2 + 1 / s ^ 2) :=
    (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2)
      (lt_add_of_pos_right _ (by positivity)))
  linarith

private lemma stretchProfile_bounds {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    0 ≤ stretchProfile γ s ∧ stretchProfile γ s ≤ 1 := by
  by_cases hs : s = 0
  · simp [stretchProfile, hs]
  · simp only [stretchProfile, hs, ↓reduceIte]
    exact ⟨(Real.rpow_pos_of_pos (zero_lt_one.trans (stretchProfile_gt_one hs)) _).le,
      (Real.rpow_le_rpow_of_nonpos zero_lt_one (stretchProfile_gt_one hs).le
        (neg_nonpos.mpr hγ.le)).trans_eq (Real.one_rpow _)⟩

private lemma contDiffAt_stretchProfile (γ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ 1 (stretchProfile γ) s := by
  have harg : ContDiffAt ℝ 1 (fun z : ℝ ↦ Real.exp 2 + 1 / z ^ 2) s :=
    contDiffAt_const.add (contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hs))
  have hlog : ContDiffAt ℝ 1 (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / z ^ 2)) s :=
    contDiffAt_const.mul (harg.log (by positivity))
  refine (hlog.rpow_const_of_ne (p := -γ)
    (zero_lt_one.trans (stretchProfile_gt_one hs)).ne').congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
  simp [stretchProfile, show z ≠ 0 from hz]

private lemma continuous_stretchProfile {γ : ℝ} (hγ : 0 < γ) : Continuous (stretchProfile γ) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs; rw [ContinuousAt, show stretchProfile γ 0 = 0 by simp [stretchProfile]]
    have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.pow 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y (hy : y ≠ 0) ↦ sq_pos_of_ne_zero hy)
    have hlog : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / y ^ 2))
        (𝓝[≠] (0 : ℝ)) atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop
        (by simpa only [Function.comp_def,
          one_div] using tendsto_inv_nhdsGT_zero.comp hsq))).const_mul_atTop
        (by norm_num)
    have hpow : Tendsto (stretchProfile γ) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hγ).comp hlog).congr'
        (by filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0); simp [stretchProfile, hy])
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hpow ε hε)] with y hy
    by_cases hy0 : y = 0 <;> [simp [hy0, stretchProfile, hε]; exact hy hy0]
  · exact (contDiffAt_stretchProfile γ hs).continuousAt

private lemma tendsto_stretchProfile_div_logHolderModulus (γ : ℝ) :
    Tendsto (fun s : ℝ ↦ stretchProfile γ s / logHolderModulus γ s) (𝓝[>] 0) (𝓝 1) := by
  have hinv : Tendsto (fun s : ℝ ↦ 1 / s) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 / s)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hnum : Tendsto (fun s : ℝ ↦ Real.log (1 + Real.exp 2 * s ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 + Real.exp 2 * s ^ 2) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := Real.exp 2)).mul (((continuous_id (X := ℝ)).pow 2).tendsto 0))
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2; exact h2.mono_left nhdsWithin_le_nhds
  have hbase : Tendsto
      (fun s : ℝ ↦ 1 + Real.log (1 + Real.exp 2 * s ^ 2) / (2 * Real.log (1 / s)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hnum.div_atTop (hlog.const_mul_atTop two_pos))
  have hrpow : Tendsto
      (fun s : ℝ ↦ (1 + Real.log (1 + Real.exp 2 * s ^ 2) / (2 * Real.log (1 / s))) ^ (-γ))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.one_rpow] using hbase.rpow (tendsto_const_nhds (x := -γ)) (Or.inl one_ne_zero)
  refine hrpow.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  have hlog_pos : 0 < Real.log (1 / s) := Real.log_pos ((one_lt_div hs.1).mpr (by linarith [hs.2]))
  have hprod : Real.exp 2 + 1 / s ^ 2 = (1 / s) ^ 2 * (1 + Real.exp 2 * s ^ 2) := by
    field_simp [hs.1.ne']; ring
  have hpos2 : 0 < 1 + Real.exp 2 * s ^ 2 := by nlinarith [Real.exp_pos 2, sq_nonneg s]
  have hlog_eq : (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / s ^ 2) =
      Real.log (1 / s) * (1 + Real.log (1 + Real.exp 2 * s ^ 2) / (2 * Real.log (1 / s))) := by
    rw [hprod, Real.log_mul (pow_pos (one_div_pos.mpr hs.1) 2).ne' hpos2.ne', Real.log_pow]
    push_cast; field_simp [hlog_pos.ne']
  have hnn : 0 ≤ Real.log (1 + Real.exp 2 * s ^ 2) :=
    Real.log_nonneg (by nlinarith [Real.exp_pos 2, sq_nonneg s])
  simp only [stretchProfile, hs.1.ne', ↓reduceIte, logHolderModulus_def]
  rw [hlog_eq, Real.mul_rpow hlog_pos.le (by positivity)]
  field_simp [(Real.rpow_pos_of_pos hlog_pos _).ne']

private def stretchPrim (γ y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, stretchProfile γ s

private lemma hasDerivAt_stretchPrim {γ : ℝ} (hγ : 0 < γ) (y : ℝ) :
    HasDerivAt (stretchPrim γ) (stretchProfile γ y) y :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_stretchProfile hγ).intervalIntegrable 0 y)
    (continuous_stretchProfile hγ).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_stretchProfile hγ).continuousAt

private def hypA : E₃ →L[ℝ] E₃ :=
  (EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)) -
  (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))

private def hypB : E₃ →L[ℝ] E₃ :=
  (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 (1 : ℝ))

private def hypU (γ t : ℝ) (x : E₃) : E₃ :=
  hypA x + stretchPrim γ (Real.exp t * x 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma hasFDerivAt_hypU {γ : ℝ} (hγ : 0 < γ) (t : ℝ) (x : E₃) :
    HasFDerivAt (hypU γ t)
      (hypA + (Real.exp t * stretchProfile γ (Real.exp t * x 1)) • hypB) x := by
  have hlin : HasFDerivAt (fun y : E₃ ↦ Real.exp t * y 1)
      (Real.exp t • (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).hasFDerivAt.const_mul (Real.exp t)
  have hcomp := (hasDerivAt_stretchPrim hγ (Real.exp t * x 1)).comp_hasFDerivAt x hlin
  have hsmul : HasFDerivAt (fun y : E₃ ↦
      stretchPrim γ (Real.exp t * y 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((Real.exp t * stretchProfile γ (Real.exp t * x 1)) • hypB) x := by
    refine (hcomp.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).congr_fderiv ?_
    ext v i
    simp [hypB]
    ring
  exact hypA.hasFDerivAt.add hsmul

private lemma spatialCurl_hypU {γ : ℝ} (hγ : 0 < γ) (t : ℝ) (x : E₃) :
    TauCeti.PDE.spatialCurl (hypU γ t) x =
      (Real.exp t * stretchProfile γ (Real.exp t * x 1)) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hEntry : ∀ k j : Fin 3,
      PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ hypU γ t y k) x =
        if k = 0 ∧ j = 0 then 1 else if k = 1 ∧ j = 1 then -1
        else if k = 2 ∧ j = 1 then Real.exp t * stretchProfile γ (Real.exp t * x 1) else 0 := by
    intro k j
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, show (fun y : E₃ ↦ hypU γ t y k) =
      (EuclideanSpace.proj k : E₃ →L[ℝ] ℝ) ∘ hypU γ t from rfl,
      fderiv_comp x (EuclideanSpace.proj k : E₃ →L[ℝ] ℝ).differentiableAt
        (hasFDerivAt_hypU hγ t x).differentiableAt, ContinuousLinearMap.fderiv,
      (hasFDerivAt_hypU hγ t x).fderiv]
    change (hypA (EuclideanSpace.single j (1 : ℝ)) +
      ((Real.exp t * stretchProfile γ (Real.exp t * x 1)) • hypB)
        (EuclideanSpace.single j (1 : ℝ))) k = _
    fin_cases k <;> fin_cases j <;> simp [hypA, hypB]
  ext i; fin_cases i
  · simp [TauCeti.PDE.spatialCurl_apply_zero, hEntry]
  · simp [TauCeti.PDE.spatialCurl_apply_one, hEntry]
  · simp [TauCeti.PDE.spatialCurl_apply_two, hEntry]

private lemma hypU_isCaratheodoryLipschitzOn {γ : ℝ} (hγ : 0 < γ) :
    ODE.IsCaratheodoryLipschitzOn (hypU γ) 0 1 (fun t ↦ 1 + Real.exp t) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨zero_le_one, (continuous_const.add Real.continuous_exp).continuousOn.integrableOn_Icc,
    Eventually.of_forall fun t ↦ by positivity, fun x ↦ ?_, ?_,
    Eventually.of_forall fun t x y ↦ ?_⟩
  · have hprim : Continuous (stretchPrim γ) :=
      continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_stretchPrim hγ y).continuousAt
    exact (continuous_const.add
      ((hprim.comp (Real.continuous_exp.mul continuous_const)).smul
        continuous_const)).aestronglyMeasurable
  · have hu0 : (fun t : ℝ ↦ hypU γ t 0) = 0 := by ext t i; simp [hypU, stretchPrim]
    rw [hu0]; exact integrableOn_zero
  · have hdiff : hypU γ t x - hypU γ t y = hypA (x - y) +
        (stretchPrim γ (Real.exp t * x 1) - stretchPrim γ (Real.exp t * y 1)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by simp [hypU, map_sub, sub_smul]; abel
    rw [hdiff]
    have hA : ‖hypA (x - y)‖ ≤ ‖x - y‖ := by
      have hsq : ‖hypA (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_three]
        have h0 : (hypA (x - y)) 0 = (x - y) 0 := by simp [hypA]
        have h1 : (hypA (x - y)) 1 = -(x - y) 1 := by simp [hypA]
        have h2 : (hypA (x - y)) 2 = 0 := by simp [hypA]
        rw [h0, h1, h2]; simp only [Real.norm_eq_abs, sq_abs, abs_neg]
        nlinarith [sq_nonneg ((x - y) 2)]
      nlinarith [norm_nonneg (hypA (x - y)), norm_nonneg (x - y)]
    have hprim_lip : |stretchPrim γ (Real.exp t * x 1) - stretchPrim γ (Real.exp t * y 1)| ≤
        |Real.exp t * x 1 - Real.exp t * y 1| := by
      have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := stretchPrim γ)
        (fun z _ ↦ (hasDerivAt_stretchPrim hγ z).differentiableAt)
        (fun z _ ↦ by
          rw [(hasDerivAt_stretchPrim hγ z).deriv,
            Real.norm_of_nonneg (stretchProfile_bounds hγ z).1]
          exact (stretchProfile_bounds hγ z).2)
        (mem_univ (Real.exp t * y 1)) (mem_univ (Real.exp t * x 1))
      simpa only [Real.norm_eq_abs, one_mul] using h
    have hB : ‖(stretchPrim γ (Real.exp t * x 1) - stretchPrim γ (Real.exp t * y 1)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ ≤ Real.exp t * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, show ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 by simp,
        mul_one]
      have hc : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 3)
      calc _ ≤ |Real.exp t * x 1 - Real.exp t * y 1| := hprim_lip
        _ = Real.exp t * |x 1 - y 1| := by rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos t)]
        _ ≤ Real.exp t * ‖x - y‖ := mul_le_mul_of_nonneg_left hc (Real.exp_pos t).le
    calc ‖hypA (x - y) + _‖ ≤ ‖hypA (x - y)‖ + ‖_‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + Real.exp t * ‖x - y‖ := add_le_add hA hB
      _ = (1 + Real.exp t) * ‖x - y‖ := by ring

private lemma particleFlow_hypU_eq {γ : ℝ} (hγ : 0 < γ)
    (hu : ODE.IsCaratheodoryLipschitzOn (hypU γ) 0 1 (fun t ↦ 1 + Real.exp t))
    (a : E₃) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    particleFlow hu a t =
      WithLp.toLp 2 ![Real.exp t * a 0, Real.exp (-t) * a 1, a 2 + t * stretchPrim γ (a 1)] := by
  let ψ : ℝ → E₃ := fun r ↦
    (Real.exp r * a 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (Real.exp (-r) * a 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    (a 2 + r * stretchPrim γ (a 1)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (hypU γ r (ψ r)) r := fun r ↦ by
    have h0 := (Real.hasDerivAt_exp r).mul_const (a 0)
    have h1 : HasDerivAt (fun s ↦ Real.exp (-s) * a 1) (-(Real.exp (-r) * a 1)) r :=
      (((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).mul_const (a 1)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ a 2 + s * stretchPrim γ (a 1)) (stretchPrim γ (a 1)) r :=
      ((hasDerivAt_const r (a 2)).add
        ((hasDerivAt_id r).mul_const (stretchPrim γ (a 1)))).congr_deriv (by ring)
    refine (((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_deriv ?_
    ext i
    have hmul : Real.exp r * (Real.exp (-r) * a 1) = a 1 := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    fin_cases i <;> simp [hypU, hypA, ψ, hmul]
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun r ↦ (hψ_deriv r).continuousAt
  have hu_cont : Continuous (fun r ↦ hypU γ r (ψ r)) :=
    (hypA.continuous.comp hψ_cont).add
      (((continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_stretchPrim hγ y).continuousAt).comp
        (Real.continuous_exp.mul
          ((EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).continuous.comp hψ_cont))).smul
        continuous_const)
  have hψ_sol : ∀ r ∈ Icc (0 : ℝ) 1, ψ r = a + ∫ s in (0 : ℝ)..r, hypU γ s (ψ s) := fun r _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ_deriv s)
      (hu_cont.intervalIntegrable 0 r), show ψ 0 = a by ext i; fin_cases i <;> simp [ψ]]; abel
  rw [particleFlow_def,
    (hu.eqOn_forwardSol_of_eq_add_intervalIntegral hψ_cont.continuousOn hψ_sol ht).symm]
  ext i; fin_cases i <;> simp [ψ]

private lemma logHolderCoeff_stretchOmega0_eq_one {γ : ℝ} (hγ : 0 < γ) :
    logHolderCoeff γ (fun x : E₃ ↦ stretchProfile γ (x 1) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by
  let ω₀ : E₃ → E₃ := fun x ↦ stretchProfile γ (x 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hω₀0 : ω₀ 0 = 0 := by simp [ω₀, stretchProfile]
  apply le_antisymm
  · rw [logHolderCoeff_def, modulusCoeff_def]
    refine iInf₂_le_of_le (1 / 2) (by norm_num) ?_
    rw [ballModulusSup_def]
    refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
    rw [mem_ball, dist_zero_right] at hx
    change ENNReal.ofReal (‖ω₀ x - ω₀ 0‖ / logHolderModulus γ (dist x 0)) ≤ 1
    rw [hω₀0, sub_zero, dist_zero_right, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hlog_pos : 0 < Real.log (1 / ‖x‖) := Real.log_pos ((one_lt_div hnx_pos).mpr (by linarith))
    have hmod_pos : 0 < logHolderModulus γ ‖x‖ := Real.rpow_pos_of_pos hlog_pos _
    rw [div_le_one hmod_pos]
    by_cases hx1 : x 1 = 0
    · simp [ω₀, hx1, stretchProfile, hmod_pos.le]
    · have habs_le : |x 1| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 3)
      have hsq : (1 / ‖x‖) ^ 2 ≤ Real.exp 2 + 1 / (x 1) ^ 2 := by
        have h1 : 1 / ‖x‖ ^ 2 ≤ 1 / (x 1) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_ne_zero hx1)
            (by nlinarith [sq_abs (x 1), abs_nonneg (x 1), hnx_pos])
        rw [div_pow, one_pow]; linarith [Real.exp_pos 2]
      have hlog_le := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at hlog_le; push_cast at hlog_le
      have hnorm_ω : ‖ω₀ x‖ = stretchProfile γ (x 1) := by
        rw [norm_smul, Real.norm_of_nonneg (stretchProfile_bounds hγ _).1]; simp
      rw [hnorm_ω]
      simp only [stretchProfile, hx1, ↓reduceIte, logHolderModulus_def]
      exact Real.rpow_le_rpow_of_nonpos hlog_pos (by linarith) (neg_nonpos.mpr hγ.le)
  · rw [logHolderCoeff_def, modulusCoeff_def]
    refine le_iInf₂ fun r hr ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < min (ε : ℝ) (1 / 2) := lt_min (NNReal.coe_pos.mpr hε) (by norm_num)
    obtain ⟨s, hs_gt, hs_mem⟩ :=
      (((tendsto_stretchProfile_div_logHolderModulus γ).eventually
        (Ioi_mem_nhds (show 1 - min (ε : ℝ) (1 / 2) < 1 by linarith))).and
        (Ioo_mem_nhdsGT hr)).exists
    let z : E₃ := EuclideanSpace.single (1 : Fin 3) s
    have hnz : ‖z‖ = s := by simp [z, abs_of_pos hs_mem.1]
    have hz_ne : z ≠ 0 := by
      intro h; have := congrArg (fun p : E₃ ↦ p 1) h; simp [z] at this; linarith [hs_mem.1]
    have hle_sup : ENNReal.ofReal (1 - min (ε : ℝ) (1 / 2)) ≤
        ballModulusSup (logHolderModulus γ) ω₀ 0 r := by
      rw [ballModulusSup_def]
      refine le_iSup₂_of_le z (by rw [mem_ball, dist_zero_right, hnz]; exact hs_mem.2)
        (le_iSup_of_le hz_ne ?_)
      rw [dist_zero_right, hnz, hω₀0, sub_zero]
      have hz1 : z 1 = s := by simp [z]
      have hnorm_z : ‖ω₀ z‖ = stretchProfile γ s := by
        dsimp only [ω₀]; rw [hz1, norm_smul,
          Real.norm_of_nonneg (stretchProfile_bounds hγ s).1]; simp
      rw [hnorm_z]; exact ENNReal.ofReal_le_ofReal hs_gt.le
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - min (ε : ℝ) (1 / 2) + min (ε : ℝ) (1 / 2)) := by
          simp [ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 - min (ε : ℝ) (1 / 2)) + ENNReal.ofReal (min (ε : ℝ) (1 / 2)) :=
          ENNReal.ofReal_add (by linarith [min_le_right (ε : ℝ) (1 / 2)]) hε'.le
      _ ≤ ballModulusSup (logHolderModulus γ) ω₀ 0 r + (ε : ℝ≥0∞) := by
          gcongr
          exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_coe_nnreal

/-- **3D Euler vortex-stretching sharpness witness:**
for every $\gamma > 0$, there exists an explicit divergence-free 2.5D hyperbolic-strain solution
$(u, \omega)$ of the 3D incompressible Euler equations on $[0, 2) \times \mathbb{R}^3$ with
$u \in L^1(0, 1; \mathrm{Lip}(\mathbb{R}^3))$, jointly continuous spatial Jacobian $D_x u$, rough
(non-differentiable at $0$) initial vorticity satisfying $[\omega_0]_{(\log(1/s))^{-\gamma}; 0} =
1$,
and exponential growth of the pointwise log-Hölder coefficient along the origin trajectory:
$$[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = e^t \qquad \forall t \in [0, 1].$$ -/
theorem exists_euler3D_logHolder_growth_witness {γ : ℝ} (hγ : 0 < γ) :
    ∃ (u : ℝ → E₃ → E₃) (L : ℝ → ℝ) (hu : ODE.IsCaratheodoryLipschitzOn u 0 1 L)
      (S : Set (ℝ × E₃)) (ω₀ : E₃ → E₃) (ω : ℝ → E₃ → E₃),
      ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 1 ×ˢ univ) ∧
      IsEuler3DVorticityOn ω₀ 2 S u ω ∧
      Dense {x : E₃ | ∀ s ∈ Ioc 0 1, (s, particleFlow hu x s) ∉ S} ∧
      IsLagrangianEuler3DVorticityOn ω₀ 1 u hu ω ∧
      ¬ DifferentiableAt ℝ ω₀ 0 ∧
      logHolderCoeff γ ω₀ 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        logHolderCoeff γ (ω t) (particleFlow hu 0 t) = ENNReal.ofReal (Real.exp t) := by
  let u : ℝ → E₃ → E₃ := hypU γ
  let L : ℝ → ℝ := fun t ↦ 1 + Real.exp t
  let S : Set (ℝ × E₃) := {p : ℝ × E₃ | p.2 1 = 0}
  let ω₀ : E₃ → E₃ := fun x ↦ stretchProfile γ (x 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let ω : ℝ → E₃ → E₃ := fun t x ↦
    (Real.exp t * stretchProfile γ (Real.exp t * x 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hu : ODE.IsCaratheodoryLipschitzOn u 0 1 L := hypU_isCaratheodoryLipschitzOn hγ
  have hp1_cont : Continuous (fun p : ℝ × E₃ ↦ p.2 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).continuous.comp continuous_snd
  have hg_cont : Continuous (fun p : ℝ × E₃ ↦
      Real.exp p.1 * stretchProfile γ (Real.exp p.1 * p.2 1)) :=
    (Real.continuous_exp.comp continuous_fst).mul
      ((continuous_stretchProfile hγ).comp ((Real.continuous_exp.comp continuous_fst).mul hp1_cont))
  have hdu_cont : ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 1 ×ˢ univ) := by
    rw [show (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) =
      fun p ↦ hypA + (Real.exp p.1 * stretchProfile γ (Real.exp p.1 * p.2 1)) • hypB from
      funext fun p ↦ (hasFDerivAt_hypU hγ p.1 p.2).fderiv]
    exact (continuous_const.add (hg_cont.smul continuous_const)).continuousOn
  have heuler : IsEuler3DVorticityOn ω₀ 2 S u ω := by
    refine ⟨by norm_num, fun x ↦ by simp [ω, ω₀], (hg_cont.smul continuous_const).continuousOn,
      ?_, ?_, ?_⟩
    · rintro ⟨t, x⟩ ⟨_, hnotS⟩
      have hx1 : x 1 ≠ 0 := hnotS
      have hexp_cd : ContDiffAt ℝ 1 (fun p : ℝ × E₃ ↦ Real.exp p.1) (t, x) :=
        Real.contDiff_exp.contDiffAt.comp (t, x) contDiffAt_fst
      have hp1_cd : ContDiffAt ℝ 1 (fun p : ℝ × E₃ ↦ p.2 1) (t, x) :=
        (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).contDiff.contDiffAt.comp (t, x)
          contDiffAt_snd
      have hf_cd := (contDiffAt_stretchProfile γ (mul_ne_zero (Real.exp_ne_zero t) hx1)).comp
        (t, x) (hexp_cd.mul hp1_cd)
      exact (hexp_cd.mul hf_cd).smul contDiffAt_const
    · intro t _
      refine ⟨⟨fun x _ ↦ (hasFDerivAt_hypU hγ t x).differentiableAt.differentiableWithinAt,
        fun x _ ↦ ?_⟩, fun x ↦ spatialCurl_hypU hγ t x⟩
      rw [TauCeti.PDE.pointwiseDiv_apply, (hasFDerivAt_hypU hγ t x).fderiv,
        LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.trace, Fin.sum_univ_three]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]; simp [hypA, hypB]
    · intro t _ x hnotS
      have hx1 : x 1 ≠ 0 := hnotS
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E₃) (p := (t, x))).exp
      have h2 := ((EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ E₃)).hasFDerivAt (x := (t, x))
      have hf_d := ((contDiffAt_stretchProfile γ
        (mul_ne_zero (Real.exp_ne_zero t) hx1)).differentiableAt one_ne_zero).hasDerivAt
      have hω_fd := (h1.mul (hf_d.comp_hasFDerivAt (t, x) (h1.mul h2))).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      have hfderiv : fderiv ℝ (Function.uncurry ω) (t, x) = _ := hω_fd.fderiv
      rw [hfderiv, TauCeti.PDE.directionalConvection_apply, (hasFDerivAt_hypU hγ t x).fderiv]
      ext i; fin_cases i <;> simp [u, hypU, hypA, hypB, ω]; ring
  have hdense : Dense {x : E₃ | ∀ s ∈ Ioc 0 1, (s, particleFlow hu x s) ∉ S} := by
    rw [Metric.dense_iff]; intro x r hr
    by_cases hx1 : x 1 = 0
    · refine ⟨x + (r / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ), ?_, fun s hs ↦ ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le]
        simpa using half_lt_self hr
      · rw [particleFlow_hypU_eq hγ hu _ (Ioc_subset_Icc_self hs)]
        change Real.exp (-s) * (x + (r / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 ≠ 0
        simp [hx1, (Real.exp_pos _).ne', (half_pos hr).ne']
    · refine ⟨x, mem_ball_self hr, fun s hs ↦ ?_⟩
      rw [particleFlow_hypU_eq hγ hu _ (Ioc_subset_Icc_self hs)]
      exact mul_ne_zero (Real.exp_ne_zero (-s)) hx1
  have hlag := heuler.toLagrangian hu (by norm_num : (1 : ℝ) < 2) hdu_cont hdense
  have hcoeff0 : logHolderCoeff γ ω₀ 0 = 1 := logHolderCoeff_stretchOmega0_eq_one hγ
  have hnot_diff : ¬ DifferentiableAt ℝ ω₀ 0 := by
    intro hdiff
    obtain ⟨C, hC⟩ := hdiff.hasFDerivAt.isBigO_sub.bound
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
    have hholder_lt : holderCoeff 1 ω₀ 0 < ⊤ := by
      refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := max C 0))
      rw [holderCoeff_def, modulusCoeff_def]
      refine iInf₂_le_of_le δ hδ ?_
      rw [ballModulusSup_def]
      refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
      rw [Real.rpow_one, dist_zero_right]
      have h1 := hball (mem_ball.mp hx); rw [sub_zero] at h1
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (norm_pos_iff.mpr hne)).mpr
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))))
    have h0 := Metric.logHolderCoeff_eq_zero_of_holderCoeff_lt_top (γ := γ) zero_lt_one hholder_lt
    rw [hcoeff0] at h0; exact one_ne_zero h0
  refine ⟨u, L, hu, S, ω₀, ω, hdu_cont, heuler, hdense, hlag, hnot_diff, hcoeff0, fun t ht ↦ ?_⟩
  have h0_flow : particleFlow hu 0 t = 0 := by
    rw [particleFlow_hypU_eq hγ hu 0 ht]; ext i; fin_cases i <;> simp [stretchPrim]
  rw [h0_flow]
  let φ : E₃ ≃ E₃ :=
    { toFun := fun y ↦ Real.exp t • y
      invFun := fun y ↦ Real.exp (-t) • y
      left_inv := fun y ↦ by dsimp only; rw [smul_smul, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_smul]
      right_inv := fun y ↦ by dsimp only; rw [smul_smul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_smul] }
  have hω_eq : ω t = Real.exp t • (ω₀ ∘ φ) := by ext y i; simp [ω, ω₀, φ, smul_smul]
  have h1_le : 1 ≤ Real.exp t := Real.one_le_exp ht.1
  have hupper : ∀ x y : E₃, dist (φ x) (φ y) ≤ Real.exp t * dist x y := fun x y ↦ by
    simp [φ, dist_eq_norm, ← smul_sub, norm_smul, abs_of_pos (Real.exp_pos t)]
  have hlower : ∀ x y : E₃, dist x y ≤ Real.exp t * dist (φ x) (φ y) := fun x y ↦ by
    simp only [φ, Equiv.coe_fn_mk, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t)]
    have hsq : 1 ≤ Real.exp t * Real.exp t := by nlinarith
    calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
      _ ≤ (Real.exp t * Real.exp t) * ‖x - y‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      _ = Real.exp t * (Real.exp t * ‖x - y‖) := mul_assoc _ _ _
  have hcomp_coeff : logHolderCoeff γ (ω₀ ∘ φ) 0 = 1 := by
    rw [logHolderCoeff_comp_equiv_eq hγ h1_le φ hupper hlower ω₀ 0]; simpa [φ] using hcoeff0
  rw [hω_eq, logHolderCoeff_def, modulusCoeff_smul, abs_of_pos (Real.exp_pos t),
    ← logHolderCoeff_def, hcomp_coeff, mul_one]

end Euler3DSharpness

end Papers.arxiv_2104_11484
