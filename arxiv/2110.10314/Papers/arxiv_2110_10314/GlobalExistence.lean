module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar and Hailiang Liu,
"Global dynamics of the Euler-alignment system with weakly singular kernel",
arXiv:2110.10314 (v1), https://arxiv.org/abs/2110.10314.
Original paper copyright (c) 2021 Manas Bhatnagar and Hailiang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PDE.EulerAlignment.Defs
public import Papers.arxiv_2110_10314.LevelSetOpt
public import Papers.arxiv_2110_10314.TanReview

import PaperLib.Analysis.PDE.EulerAlignment.Characteristics
import PaperLib.Analysis.PDE.EulerAlignment.Conservation
import PaperLib.Analysis.PDE.EulerAlignment.RiccatiBarriers
import PaperLib.Analysis.PDE.EulerAlignment.Uniqueness
import PaperLib.Analysis.PDE.EulerAlignment.WellPosednessPillar
import Papers.arxiv_2110_10314.AprioriBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Existence, Tan ODE Barrier, and Theorem 1.2 Well-Posedness

Global-in-time smooth `1`-periodic well-posedness results for the 1D Euler-alignment system
(`arXiv:2110.10314v1`), proved by pairing unconditional a priori estimates (`AprioriBounds`,
`TanReview`) with the periodic Beale–Kato–Majda continuation and uniqueness framework
(`PaperLib.Analysis.PDE.EulerAlignment.{Uniqueness,WellPosednessPillar}`):

* Compatible initial velocity reconstruction `recoveredInitialVelocity` solving
  `∂ₓ u₀ + ψ * ρ₀ = G₀` for periodic effective-flux initial data `(ρ₀, G₀)`.
* Section 2 nonlinear ODE barrier (`density_le_max_tan_rpow_barrier`) and Theorem 1.1
  (``) global existence for Tan's algebraically singular kernels.
* Theorem 1.2 (``) global existence, uniqueness, and optimized superlevel bounds for
  arbitrary nonnegative `ψ ∈ L¹(𝕋)` (with the `ψ ∈ L^∞` specialization and the periodic
  `C₀ > ‖ψ‖₁` impossibility theorem).

## Main declarations

* `Papers.arxiv_2110_10314.recoveredInitialVelocity`,
  `Papers.arxiv_2110_10314.recoveredInitialVelocity_def`,
  `Papers.arxiv_2110_10314.recoveredInitialVelocity_apply`,
  `Papers.arxiv_2110_10314.recoveredInitialVelocity_spec`
* `Papers.arxiv_2110_10314.density_le_max_tan_rpow_barrier`,
  `Papers.arxiv_2110_10314.tan20_apriori_bounds_via_ode_barrier`,
  `Papers.arxiv_2110_10314.tan20_bkm_bound_via_ode_barrier`,
  `Papers.arxiv_2110_10314.tan20_global_smooth_periodic_sol`,
  `Papers.arxiv_2110_10314.tan20_global_smooth_periodic_effective_sol_of_compatible`
* `Papers.arxiv_2110_10314.theorem1_2_global_smooth_periodic_sol`,
  `Papers.arxiv_2110_10314.theorem1_2_global_smooth_periodic_effective_sol`,
  `Papers.arxiv_2110_10314.not_exists_globalSmoothPeriodicAlignmentSol_with_lpNorm_one_lt`,
  `Papers.arxiv_2110_10314.theorem1_2_global_smooth_periodic_sol_of_memLp_top`

## Source correspondence

* `main.tex` (`arXiv:2110.10314v1`):
  * Theorem 1.1 (``, lines 162–175) and Section 2 (``, lines
    311–326): `tan20_*`, `density_le_max_tan_rpow_barrier`.
  * Theorem 1.2 (``, lines 177–210): `theorem1_2_global_smooth_periodic_*`,
    `not_exists_globalSmoothPeriodicAlignmentSol_with_lpNorm_one_lt`.

## Formalization notes

* On `𝕋 = ℝ/ℤ`, `1`-periodicity forces `C₀ ≤ ‖ψ‖₁` whenever `0 ≤ ρ₀` and `0 ≤ G₀`
  (`not_exists_globalSmoothPeriodicAlignmentSol_with_lpNorm_one_lt`), so the periodic `C₀ > ‖ψ‖₁`
  sub-branch of Theorem 1.2 (`main.tex` line 197) is unreachable (see `README.md`
  `## Formalization Notes` §2).
-/

public section

namespace Papers.arxiv_2110_10314

open Filter Function MeasureTheory PDE.EulerAlignment Set
open scoped ContDiff ENNReal Topology

/-! ### Part 1. Periodic effective-flux initial velocity reconstruction -/

section InitialVelocityRecovery

/-- Reconstructed initial velocity `u₀(x) = ∫_0^x (G₀(y) - (ψ * ρ₀)(y)) dy` satisfying
`∂ₓ u₀ + ψ * ρ₀ = G₀`. -/
noncomputable def recoveredInitialVelocity (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, (G₀ y - torusConv ψ ρ₀ y)

theorem recoveredInitialVelocity_def (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ) :
    recoveredInitialVelocity ψ ρ₀ G₀ =
      fun x ↦ ∫ y in (0 : ℝ)..x, (G₀ y - torusConv ψ ρ₀ y) := by rfl

@[simp, grind =]
theorem recoveredInitialVelocity_apply (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ) (x : ℝ) :
    recoveredInitialVelocity ψ ρ₀ G₀ x =
      ∫ y in (0 : ℝ)..x, (G₀ y - torusConv ψ ρ₀ y) := by rfl

/-- Smoothness, `1`-periodicity, and `torusEffectiveFlux` recovery for `recoveredInitialVelocity`
under the necessary period-mean compatibility condition
`∫_{-1/2}^{1/2} G₀ = (∫ z, ψ z) * ∫_{-1/2}^{1/2} ρ₀`. -/
theorem recoveredInitialVelocity_spec {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hG₀_smooth : ContDiff ℝ ∞ G₀)
    (hρ₀_per : Periodic ρ₀ 1) (hG₀_per : Periodic G₀ 1)
    (hcompat : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) =
      (∫ z : UnitAddCircle, ψ z) * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x) :
    ContDiff ℝ ∞ (recoveredInitialVelocity ψ ρ₀ G₀) ∧
      Periodic (recoveredInitialVelocity ψ ρ₀ G₀) 1 ∧
      torusEffectiveFlux ψ ρ₀ (recoveredInitialVelocity ψ ρ₀ G₀) = G₀ := by
  let h : ℝ → ℝ := fun y ↦ G₀ y - torusConv ψ ρ₀ y
  have hh_smooth : ContDiff ℝ ∞ h :=
    hG₀_smooth.sub (contDiff_torusConv hψ_int hρ₀_smooth hρ₀_per)
  have hh_cont : Continuous h := hh_smooth.continuous
  have hderiv : ∀ x : ℝ, HasDerivAt (recoveredInitialVelocity ψ ρ₀ G₀) (h x) x := fun x ↦ by
    rw [recoveredInitialVelocity_def]
    exact intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      hh_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hh_cont.continuousAt
  have hdiff : Differentiable ℝ (recoveredInitialVelocity ψ ρ₀ G₀) :=
    fun x ↦ (hderiv x).differentiableAt
  have hu_smooth : ContDiff ℝ ∞ (recoveredInitialVelocity ψ ρ₀ G₀) := by
    have hderiv_eq : deriv (recoveredInitialVelocity ψ ρ₀ G₀) = h :=
      funext fun x ↦ (hderiv x).deriv
    refine contDiff_infty.mpr fun n ↦ ?_
    cases n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ m =>
      push_cast; rw [contDiff_succ_iff_deriv]
      exact ⟨hdiff, by simp, hderiv_eq ▸ hh_smooth.of_le (by simp)⟩
  have hh_per : Periodic h 1 := fun y ↦ by
    dsimp only [h]
    rw [hG₀_per y, periodic_torusConv ψ hρ₀_per y]
  have hconv_cont : Continuous (torusConv ψ ρ₀) :=
    continuous_torusConv hψ_int hρ₀_smooth.continuous hρ₀_per
  have havg_zero : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h y) = 0 := by
    dsimp only [h]
    rw [intervalIntegral.integral_sub (hG₀_smooth.continuous.intervalIntegrable _ _)
        (hconv_cont.intervalIntegrable _ _),
      integral_torusConv hψ_int hρ₀_smooth.continuous hρ₀_per, hcompat, sub_self]
  have hu_per : Periodic (recoveredInitialVelocity ψ ρ₀ G₀) 1 := fun x ↦ by
    change (∫ y in (0 : ℝ)..(x + 1), h y) = ∫ y in (0 : ℝ)..x, h y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hh_cont.intervalIntegrable 0 x)
      (hh_cont.intervalIntegrable x (x + 1))]
    have hshift := hh_per.intervalIntegral_add_eq x (-1 / 2)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, havg_zero] at hshift
    rw [hshift, add_zero]
  have hflux_eq : torusEffectiveFlux ψ ρ₀ (recoveredInitialVelocity ψ ρ₀ G₀) = G₀ := by
    ext x; rw [torusEffectiveFlux_apply, (hderiv x).deriv]; dsimp only [h]; ring
  exact ⟨hu_smooth, hu_per, hflux_eq⟩

end InitialVelocityRecovery

/-! ### Part 2. Section 2 Tan ODE barrier and Theorem 1.1 (``) -/

section TanSectionTwoGlobal

private lemma continuous_slice_of_contDiffOn_ge {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun x : ℝ ↦ f (t, x)) :=
  hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

private lemma continuousOn_ciSup_abs_periodic_ge {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hf_per : ∀ t ∈ Icc 0 T, Periodic (fun x : ℝ ↦ f (t, x)) 1) :
    ContinuousOn (fun t : ℝ ↦ ⨆ x : ℝ, |f (t, x)|) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have huc : UniformContinuousOn (fun q : ℝ × ℝ ↦ |f q|) (Icc 0 T ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hf_cont.abs.mono (prod_mono_right (subset_univ _)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have hsup_diff : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, dist s₁ s₂ < δ →
      (⨆ x : ℝ, |f (s₁, x)|) ≤ (⨆ x : ℝ, |f (s₂, x)|) + ε / 2 := by
    intro s₁ hs₁ s₂ hs₂ hs_dist
    have hbdd₂ : BddAbove (range fun x : ℝ ↦ |f (s₂, x)|) :=
      bddAbove_range_of_continuous_periodic
        (hf_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨hs₂, mem_univ x⟩).abs ((hf_per s₂ hs₂).comp abs)
    refine ciSup_le fun x ↦ ?_
    let y : ℝ := Int.fract x
    have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hper_eq : ∀ s ∈ Icc 0 T, |f (s, y)| = |f (s, x)| := fun s hs ↦ by
      have hpy : f (s, y) = f (s, x) := by
        dsimp only [y]
        rw [Int.fract, show (⌊x⌋ : ℝ) = ⌊x⌋ • (1 : ℝ) by simp, (hf_per s hs).sub_zsmul_eq]
      rw [hpy]
    have hclose : |(|f (s₁, y)| - |f (s₂, y)|)| < ε / 2 := by
      refine hδ (s₁, y) ⟨hs₁, hy_mem⟩ (s₂, y) ⟨hs₂, hy_mem⟩ ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hs_dist
    have hy₂ : |f (s₂, y)| ≤ ⨆ z : ℝ, |f (s₂, z)| := le_ciSup hbdd₂ y
    have h1 := (le_abs_self _).trans hclose.le
    rw [← hper_eq s₁ hs₁]
    linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · linarith [hsup_diff t₀ ht₀ t ht (dist_comm t t₀ ▸ hdist), half_lt_self hε]
  · have hswap := hsup_diff t ht t₀ ht₀ hdist
    linarith [half_lt_self hε]

private lemma periodic_eq_fract_ge {f : ℝ → ℝ} (hf : Periodic f 1) (x : ℝ) :
    f (Int.fract x) = f x := by
  rw [Int.fract, show (⌊x⌋ : ℝ) = ⌊x⌋ • (1 : ℝ) by simp, hf.sub_zsmul_eq]

private lemma bkm_bound_of_uniform_sol_bounds {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) {ρ₀ u₀ : ℝ → ℝ} {T Bρ BG : ℝ}
    (hBρ : 0 ≤ Bρ) (hBG : 0 ≤ BG)
    (hbnds : ∀ T₁ ∈ Ioc 0 T, ∀ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₁ ρ u →
      ∀ t ∈ Icc 0 T₁, ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧ ρ (t, x) ≤ Bρ ∧
        0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
        torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤ BG) :
    HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T (T * (Bρ + BG)) := by
  rw [hasUniformSmoothAlignmentBKMBound_iff]
  intro T₁ hT₁ ρ u hsol
  have heff := (hsol.isSmoothPeriodicEffectiveSolOn hψ_int).isClassicalPeriodicEffectiveSolOn
  let G : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp heff with ⟨_, hρ_cd, _, hG_cd, hper, _, _⟩
  have hcont_ρ : ContinuousOn (fun t : ℝ ↦ ⨆ x : ℝ, |ρ (t, x)|) (Icc 0 T₁) :=
    continuousOn_ciSup_abs_periodic_ge hρ_cd.continuousOn fun t ht ↦ (hper t ht).1
  have hcont_G : ContinuousOn (fun t : ℝ ↦ ⨆ x : ℝ, |G (t, x)|) (Icc 0 T₁) :=
    continuousOn_ciSup_abs_periodic_ge hG_cd.continuousOn fun t ht ↦ (hper t ht).2.2
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|)) volume 0 T₁ :=
    (hcont_ρ.add hcont_G).intervalIntegrable_of_Icc hT₁.1.le
  have hpt_le : ∀ t ∈ Icc 0 T₁,
      (⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|) ≤ Bρ + BG := fun t ht ↦ by
    have h1 : (⨆ x : ℝ, |ρ (t, x)|) ≤ Bρ := ciSup_le fun x ↦ by
      have htx := hbnds T₁ hT₁ ρ u hsol t ht x
      rw [abs_of_nonneg htx.1]; exact htx.2.1
    have h2 : (⨆ x : ℝ, |G (t, x)|) ≤ BG := ciSup_le fun x ↦ by
      have htx := hbnds T₁ hT₁ ρ u hsol t ht x
      rw [abs_of_nonneg htx.2.2.1]; exact htx.2.2.2
    exact add_le_add h1 h2
  calc
    (∫ t in (0 : ℝ)..T₁, ((⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|)))
      ≤ ∫ _t in (0 : ℝ)..T₁, (Bρ + BG) :=
          intervalIntegral.integral_mono_on hT₁.1.le hint_lhs intervalIntegrable_const hpt_le
    _ = T₁ * (Bρ + BG) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ T * (Bρ + BG) := mul_le_mul_of_nonneg_right hT₁.2 (add_nonneg hBρ hBG)

/-- **Section 2 ODE Comparison Barrier** (`main.tex` line 324): under C. Tan's near-origin and
away-from-origin kernel upper bounds, if `0 < ⨅ x, G₀ x` and `∃ x₀, 0 < ρ₀ x₀`, any classical
`1`-periodic effective-flux solution on `[0, T]` satisfies
`ρ(t, x) ≤ max (⨆ y, ρ₀ y) ((C₁ / C₀) ^ (1 / (1 - s)))`. -/
theorem density_le_max_tan_rpow_barrier {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T Λ K_out r₀ s : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out)
    (hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → ψ z ≤ Λ * ‖z‖ ^ (-s))
    (hψ_far : ∀ z : UnitAddCircle, r₀ < ‖z‖ → ψ z ≤ K_out)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x)
    (hρ₀_ex : ∃ x₀ : ℝ, 0 < ρ₀ x₀) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤
      max (⨆ y : ℝ, ρ₀ y)
        ((tanNonlinearMaxConst Λ K_out r₀ s (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) /
          initialRatioInf G₀ ρ₀) ^ (1 / (1 - s))) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, hG_cd, hper, hinit, _⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hρ₀_eq : ρ₀ = fun x ↦ ρ (0, x) := funext fun x ↦ (hinit x).1.symm
  have hG₀_eq : G₀ = fun x ↦ G (0, x) := funext fun x ↦ (hinit x).2.symm
  have hρ₀_cont : Continuous ρ₀ := hρ₀_eq ▸ continuous_slice_of_contDiffOn_ge hρ_cd h0
  have hG₀_cont : Continuous G₀ := hG₀_eq ▸ continuous_slice_of_contDiffOn_ge hG_cd h0
  have hρ₀_per : Periodic ρ₀ 1 := hρ₀_eq ▸ (hper 0 h0).1
  have hG₀_per : Periodic G₀ 1 := hG₀_eq ▸ (hper 0 h0).2.2
  have hρ₀_bdd : BddAbove (range ρ₀) := bddAbove_range_of_continuous_periodic hρ₀_cont hρ₀_per
  obtain ⟨δ, hδ_pos, hδ⟩ := (exists_pos_lb_of_ciInf_pos_periodic hG₀_cont hG₀_per).mp hG₀_pos
  set R₀ : ℝ := ⨆ y : ℝ, ρ₀ y
  have hR₀_nn : 0 ≤ R₀ := le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0)
  set C₀ : ℝ := initialRatioInf G₀ ρ₀
  have hC₀_pos : 0 < C₀ := initialRatioInf_pos hρ₀_ex
    ⟨max R₀ 1, by positivity, fun y ↦ (le_ciSup hρ₀_bdd y).trans (le_max_left _ 1)⟩
    ⟨δ, hδ_pos, hδ⟩
  set M : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hρ₀_nn y
  set C₁ : ℝ := tanNonlinearMaxConst Λ K_out r₀ s M
  have hC₁_nn : 0 ≤ C₁ := tanNonlinearMaxConst_nonneg hΛ hK hs₁ hM_nn
  set B : ℝ := max R₀ ((C₁ / C₀) ^ (1 / (1 - s)))
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  intro t ht x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra! hgt
  set A : ℝ := B + ε
  have hA_gt_R₀ : R₀ < A := (le_max_left _ _).trans_lt (lt_add_of_pos_right B hε)
  have hA_pos : 0 < A := hR₀_nn.trans_lt hA_gt_R₀
  have hA_gt_pow : (C₁ / C₀) ^ (1 / (1 - s)) < A :=
    (le_max_right _ _).trans_lt (lt_add_of_pos_right B hε)
  have hA_ode_neg : -C₀ * A ^ 2 + C₁ * A ^ (1 + s) < 0 := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hC₁_nn hC₀_pos.le) _)
      hA_gt_pow h1s
    have hpow_eq : ((C₁ / C₀) ^ (1 / (1 - s))) ^ (1 - s) = C₁ / C₀ := by
      rw [← Real.rpow_mul (div_nonneg hC₁_nn hC₀_pos.le),
        show (1 / (1 - s)) * (1 - s) = 1 by field_simp [h1s.ne'], Real.rpow_one]
    rw [hpow_eq, div_lt_iff₀ hC₀_pos] at hpow
    have hmul := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hA_pos (1 + s))
    have hexp : A ^ (1 - s) * A ^ (1 + s) = A ^ 2 := by
      rw [← Real.rpow_add hA_pos, show (1 - s) + (1 + s) = (2 : ℝ) by ring, Real.rpow_two]
    have hmul_eq : C₀ * A ^ (1 - s) * A ^ (1 + s) = C₀ * A ^ 2 := by rw [mul_assoc, hexp]
    linarith
  let K : Set (ℝ × ℝ) := {q ∈ Icc 0 T ×ˢ Icc (0 : ℝ) 1 | A ≤ ρ q}
  have hK_closed : IsClosed K :=
    (hρ_cd.continuousOn.mono (prod_mono_right (subset_univ _))).preimage_isClosed_of_isClosed
      (isCompact_Icc.prod isCompact_Icc).isClosed isClosed_Ici
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed fun _ hq ↦ hq.1
  let S : Set ℝ := Prod.fst '' K
  have hS_comp : IsCompact S := hK_comp.image continuous_fst
  have hS_ne : S.Nonempty := by
    refine ⟨t, (t, Int.fract x), ⟨⟨ht, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩, rfl⟩
    rw [periodic_eq_fract_ge (hper t ht).1 x]
    exact hgt.le
  obtain ⟨⟨t₁, x₁⟩, hq₁, ht₁_eq⟩ := hS_comp.sInf_mem hS_ne
  have ht₁_sInf : t₁ = sInf S := ht₁_eq
  have ht₁_icc : t₁ ∈ Icc 0 T := hq₁.1.1
  have ht₁_pos : 0 < t₁ := by
    rcases ht₁_icc.1.eq_or_lt with ht0 | hpos
    · exfalso
      have h0le : ρ (0, x₁) ≤ R₀ := (hinit x₁).1 ▸ le_ciSup hρ₀_bdd x₁
      have hAle : A ≤ ρ (0, x₁) := ht0 ▸ hq₁.2
      linarith
    · exact hpos
  have hbefore : ∀ τ ∈ Ico 0 t₁, ∀ y : ℝ, ρ (τ, y) < A := fun τ hτ y ↦ by
    by_contra! hle
    have hτ_icc : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.le.trans ht₁_icc.2⟩
    have hτS : τ ∈ S := ⟨(τ, Int.fract y),
      ⟨⟨hτ_icc, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩,
        by rwa [periodic_eq_fract_ge (hper τ hτ_icc).1 y]⟩, rfl⟩
    exact not_lt_of_ge (ht₁_sInf ▸ csInf_le hS_comp.bddBelow hτS) hτ.2
  have hle_at_t₁ : ∀ y : ℝ, ρ (t₁, y) ≤ A := fun y ↦ by
    have hcont_y : ContinuousOn (fun τ ↦ ρ (τ, y)) (Icc 0 t₁) :=
      hρ_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨Icc_subset_Icc_right ht₁_icc.2 hτ, mem_univ y⟩
    have htend : Tendsto (fun τ ↦ ρ (τ, y)) (𝓝[<] t₁) (𝓝 (ρ (t₁, y))) :=
      (hcont_y t₁ (right_mem_Icc.mpr ht₁_pos.le)).mono_left <| nhdsWithin_le_iff.mpr
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos) fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le⟩)
    exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos) fun τ hτ ↦
      (hbefore τ ⟨hτ.1.le, hτ.2⟩ y).le)
  have hρ_t₁_eq : ρ (t₁, x₁) = A := le_antisymm (hle_at_t₁ x₁) hq₁.2
  have hmax_t₁ : ∀ y : ℝ, ρ (t₁, y) ≤ ρ (t₁, x₁) := fun y ↦ (hle_at_t₁ y).trans_eq hρ_t₁_eq.symm
  obtain ⟨dρ, hdρ_deriv, hdρ_ineq⟩ := hasDerivWithinAt_density_at_max_le_rpow hsol hψ_int hψ_nn
    hs₀ hs₁ hr₀_pos hr₀_half hΛ hK hψ_near hψ_far hρ₀_nn hG₀_pos ht₁_icc hmax_t₁
  have hdρ_nn : 0 ≤ dρ := by
    have hslope : Tendsto (slope (fun τ ↦ ρ (τ, x₁)) t₁) (𝓝[<] t₁) (𝓝 dρ) := by
      refine (hasDerivWithinAt_iff_tendsto_slope.mp
        (hdρ_deriv.mono (Icc_subset_Icc_right ht₁_icc.2))).mono_left ?_
      rw [nhdsWithin_le_iff]
      exact Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos) fun τ hτ ↦
        ⟨⟨hτ.1.le, hτ.2.le⟩, hτ.2.ne⟩
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with τ hτ
    have hnum : ρ (τ, x₁) - ρ (t₁, x₁) ≤ 0 := by linarith [hbefore τ ⟨hτ.1.le, hτ.2⟩ x₁]
    have hden : τ - t₁ < 0 := sub_neg.mpr hτ.2
    simpa only [slope_def_field] using div_nonneg_of_nonpos hnum hden.le
  rw [hρ_t₁_eq] at hdρ_ineq
  dsimp only [C₀, C₁, M] at hA_ode_neg
  linarith

/-- **Section 2 ODE-Barrier A Priori Bounds** (``): when `∃ x₀, 0 < ρ₀ x₀` and
`0 < ⨅ x, G₀ x`, Tan's nonlinear ODE comparison gives explicit uniform bounds on `ρ` and `G` over
`[0, T] × ℝ`. -/
theorem tan20_apriori_bounds_via_ode_barrier {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T Λ K_out r₀ s : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out)
    (hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → ψ z ≤ Λ * ‖z‖ ^ (-s))
    (hψ_far : ∀ z : UnitAddCircle, r₀ < ‖z‖ → ψ z ≤ K_out)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x)
    (hρ₀_ex : ∃ x₀ : ℝ, 0 < ρ₀ x₀) :
    let Bρ : ℝ := max (⨆ y : ℝ, ρ₀ y)
      ((tanNonlinearMaxConst Λ K_out r₀ s (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) /
        initialRatioInf G₀ ρ₀) ^ (1 / (1 - s)))
    let BG : ℝ := max (⨆ y : ℝ, G₀ y) (lpNorm ψ 1 (volume : Measure UnitAddCircle) * Bρ)
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x) ∧ ρ (t, x) ≤ Bρ ∧ 0 ≤ G (t, x) ∧ G (t, x) ≤ BG := by
  intro Bρ BG
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, hG_cd, hper, hinit, _⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hρ₀_eq : ρ₀ = fun x ↦ ρ (0, x) := funext fun x ↦ (hinit x).1.symm
  have hG₀_eq : G₀ = fun x ↦ G (0, x) := funext fun x ↦ (hinit x).2.symm
  have hρ₀_cont : Continuous ρ₀ := hρ₀_eq ▸ continuous_slice_of_contDiffOn_ge hρ_cd h0
  have hG₀_cont : Continuous G₀ := hG₀_eq ▸ continuous_slice_of_contDiffOn_ge hG_cd h0
  have hρ₀_per : Periodic ρ₀ 1 := hρ₀_eq ▸ (hper 0 h0).1
  have hG₀_per : Periodic G₀ 1 := hG₀_eq ▸ (hper 0 h0).2.2
  have hρ₀_bdd : BddAbove (range ρ₀) := bddAbove_range_of_continuous_periodic hρ₀_cont hρ₀_per
  have hG₀_bdd : BddAbove (range G₀) := bddAbove_range_of_continuous_periodic hG₀_cont hG₀_per
  have hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x :=
    fun x ↦ ((ciInf_pos_iff_forall_pos_of_periodic hG₀_cont hG₀_per).mp hG₀_pos x).le
  have hBρ_nn : 0 ≤ Bρ := le_max_of_le_left (le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0))
  have hγ_nn : 0 ≤ lpNorm ψ 1 (volume : Measure UnitAddCircle) * Bρ :=
    mul_nonneg lpNorm_nonneg hBρ_nn
  have hρ_le := density_le_max_tan_rpow_barrier hsol hψ_int hψ_nn hs₀ hs₁ hr₀_pos hr₀_half
    hΛ hK hψ_near hψ_far hρ₀_nn hG₀_pos hρ₀_ex
  have hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      torusConv ψ (fun y ↦ ρ (t, y)) x ≤ lpNorm ψ 1 (volume : Measure UnitAddCircle) * Bρ :=
    fun t ht x ↦ (torusConv_le_lpNorm_one_mul_ciSup hψ_int
      (continuous_slice_of_contDiffOn_ge hρ_cd ht) (hper t ht).1
      (density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn t ht) x).trans
      (mul_le_mul_of_nonneg_left (ciSup_le (hρ_le t ht)) lpNorm_nonneg)
  have hG_bar := (flux_le_max_of_conv_le_periodic hsol hγ_nn hG₀_nn (le_ciSup hG₀_bdd) hconv).2
  exact fun t ht x ↦
    ⟨density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn t ht x, hρ_le t ht x,
      flux_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hG₀_nn t ht x,
      (le_abs_self _).trans (hG_bar t ht x)⟩

/-- Uniform Beale–Kato–Majda continuation bound (`eq. (2.1)`) derived via Tan's Section 2 nonlinear
ODE comparison barrier without invoking Section 3 superlevel optimization. -/
theorem tan20_bkm_bound_via_ode_barrier {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {s r₀ Λ K_out : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out)
    (hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → ψ z ≤ Λ * ‖z‖ ^ (-s))
    (hψ_far : ∀ z : UnitAddCircle, r₀ < ‖z‖ → ψ z ≤ K_out)
    {ρ₀ u₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x)
    (T : ℝ) :
    ∃ B : ℝ, HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T B := by
  let G₀ : ℝ → ℝ := torusEffectiveFlux ψ ρ₀ u₀
  have hG₀_cont : Continuous G₀ := by
    rw [show G₀ = _ from torusEffectiveFlux_def ψ ρ₀ u₀]
    exact (hu₀_smooth.of_le (by simp)).continuous_deriv_one.add
      (continuous_torusConv hψ_int hρ₀_smooth.continuous hρ₀_per)
  have hG₀_per : Periodic G₀ 1 := periodic_torusEffectiveFlux ψ hρ₀_per hu₀_per
  have hG₀_bdd : BddAbove (range G₀) := bddAbove_range_of_continuous_periodic hG₀_cont hG₀_per
  have hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x :=
    fun x ↦ ((ciInf_pos_iff_forall_pos_of_periodic hG₀_cont hG₀_per).mp hG₀_pos x).le
  have hρ₀_bdd : BddAbove (range ρ₀) :=
    bddAbove_range_of_continuous_periodic hρ₀_smooth.continuous hρ₀_per
  by_cases hρ₀_ex : ∃ x₀ : ℝ, 0 < ρ₀ x₀
  · set Bρ : ℝ := max (⨆ y : ℝ, ρ₀ y)
      ((tanNonlinearMaxConst Λ K_out r₀ s (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) /
        initialRatioInf G₀ ρ₀) ^ (1 / (1 - s)))
    set BG : ℝ := max (⨆ y : ℝ, G₀ y) (lpNorm ψ 1 (volume : Measure UnitAddCircle) * Bρ)
    have hBρ_nn : 0 ≤ Bρ := le_max_of_le_left (le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0))
    have hBG_nn : 0 ≤ BG := le_max_of_le_right (mul_nonneg lpNorm_nonneg hBρ_nn)
    refine ⟨T * (Bρ + BG), bkm_bound_of_uniform_sol_bounds hψ_int hBρ_nn hBG_nn
      fun T₁ _ ρ u hsol ↦ ?_⟩
    exact tan20_apriori_bounds_via_ode_barrier
      (hsol.isSmoothPeriodicEffectiveSolOn hψ_int).isClassicalPeriodicEffectiveSolOn
      hψ_int hψ_nn hs₀ hs₁ hr₀_pos hr₀_half hΛ hK hψ_near hψ_far hρ₀_nn hG₀_pos hρ₀_ex
  · push Not at hρ₀_ex
    have hρ₀_zero : ∀ x : ℝ, ρ₀ x = 0 := fun x ↦ le_antisymm (hρ₀_ex x) (hρ₀_nn x)
    set BG : ℝ := ⨆ y : ℝ, G₀ y
    have hBG_nn : 0 ≤ BG := le_ciSup_of_le hG₀_bdd 0 (hG₀_nn 0)
    refine ⟨T * (0 + BG), bkm_bound_of_uniform_sol_bounds hψ_int le_rfl hBG_nn
      fun T₁ _ ρ u hsol t ht x ↦ ?_⟩
    have heff := (hsol.isSmoothPeriodicEffectiveSolOn hψ_int).isClassicalPeriodicEffectiveSolOn
    have hρ_zero : ∀ s ∈ Icc 0 T₁, ∀ y : ℝ, ρ (s, y) = 0 := fun s hs y ↦ by
      obtain ⟨x₀, rfl⟩ := (bijective_alignCharFlow_of_periodic heff hs).2 y
      exact density_along_alignCharFlow_eq_zero_periodic heff (hρ₀_zero x₀) hs
    have hconv : ∀ s ∈ Icc 0 T₁, ∀ y : ℝ, torusConv ψ (fun z ↦ ρ (s, z)) y ≤ 0 := fun s hs y ↦ by
      have heq : (fun z ↦ ρ (s, z)) = 0 := funext fun z ↦ hρ_zero s hs z
      rw [heq, torusConv_zero_right, Pi.zero_apply]
    have hG_bar :=
      (flux_le_max_of_conv_le_periodic heff le_rfl hG₀_nn (le_ciSup hG₀_bdd) hconv).2 t ht x
    exact ⟨(hρ_zero t ht x).ge, (hρ_zero t ht x).le,
      flux_nonneg_of_isClassicalPeriodicEffectiveSolOn heff hG₀_nn t ht x,
      ((le_abs_self _).trans hG_bar).trans_eq (max_eq_left hBG_nn)⟩

/-- **Theorem 1.1** (``, velocity formulation): for any `ψ ∈ L¹(𝕋)` (`ψ ≥ 0` a.e.)
satisfying Tan's near-origin singularity bound `ψ z ≤ Λ ‖z‖ ^ (-s)` (`0 < s < 1`) and
away-from-origin bound `ψ z ≤ K_out`, and any smooth `1`-periodic `(ρ₀, u₀)` with `0 ≤ ρ₀` and
`0 < ⨅ x, G₀ x`, there exists a unique global smooth `1`-periodic solution `(ρ, u)` on `[0, +∞)`. -/
theorem tan20_global_smooth_periodic_sol {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {s r₀ Λ K_out : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out)
    (hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → ψ z ≤ Λ * ‖z‖ ^ (-s))
    (hψ_far : ∀ z : UnitAddCircle, r₀ < ‖z‖ → ψ z ≤ K_out)
    {ρ₀ u₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u ∧
      (∀ ρ' u' : ℝ × ℝ → ℝ, IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ' u' →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, ρ' (t, x) = ρ (t, x) ∧ u' (t, x) = u (t, x)) := by
  obtain ⟨ρ, u, hsol⟩ := exists_isGlobalSmoothPeriodicAlignmentSol_of_hasUniformBKMBound
    hψ_int hψ_nn hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn
    fun T _ ↦ tan20_bkm_bound_via_ode_barrier hψ_int hψ_nn hs₀ hs₁ hr₀_pos hr₀_half hΛ hK
      hψ_near hψ_far hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hG₀_pos T
  exact ⟨ρ, u, hsol, fun ρ' u' hsol' t ht x ↦ hsol'.eq_on_Ici hψ_int hsol ht x⟩

/-- **Theorem 1.1** (``, effective-flux `(ρ₀, G₀)` formulation): under the necessary
period-mean compatibility `∫_{-1/2}^{1/2} G₀ = (∫ z, ψ z) * ∫_{-1/2}^{1/2} ρ₀`, compatible smooth
`1`-periodic data `(ρ₀, G₀)` with `0 ≤ ρ₀` and `0 < ⨅ x, G₀ x` launch a global smooth `1`-periodic
effective-flux solution `(ρ, u, G)` on `[0, +∞) × ℝ`. -/
theorem tan20_global_smooth_periodic_effective_sol_of_compatible {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {s r₀ Λ K_out : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out)
    (hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → ψ z ≤ Λ * ‖z‖ ^ (-s))
    (hψ_far : ∀ z : UnitAddCircle, r₀ < ‖z‖ → ψ z ≤ K_out)
    {ρ₀ G₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hG₀_smooth : ContDiff ℝ ∞ G₀)
    (hρ₀_per : Periodic ρ₀ 1) (hG₀_per : Periodic G₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x)
    (hcompat : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) =
      (∫ z : UnitAddCircle, ψ z) * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u
        (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) := by
  let u₀ := recoveredInitialVelocity ψ ρ₀ G₀
  obtain ⟨hu₀_smooth, hu₀_per, hu₀_flux⟩ :=
    recoveredInitialVelocity_spec hψ_int hρ₀_smooth hG₀_smooth hρ₀_per hG₀_per hcompat
  have hG₀_pos' : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x := by
    dsimp only [u₀]; rwa [hu₀_flux]
  obtain ⟨ρ, u, hsol, _⟩ := tan20_global_smooth_periodic_sol hψ_int hψ_nn hs₀ hs₁ hr₀_pos
    hr₀_half hΛ hK hψ_near hψ_far hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hG₀_pos'
  have heff := hsol.isGlobalSmoothPeriodicEffectiveSol hψ_int
  have heff' : IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u
      (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) := by
    rwa [hu₀_flux] at heff
  exact ⟨ρ, u, heff'⟩

end TanSectionTwoGlobal

/-! ### Part 3. Theorem 1.2 Global Existence, Uniqueness, and Bounds (``) -/

section TheoremOnePointTwoGlobal

/-- **Theorem 1.2** (``, velocity formulation): for any nonnegative kernel
`ψ ∈ L¹(𝕋)` (with no singularity restriction) and any smooth `1`-periodic `(ρ₀, u₀)` satisfying
`0 ≤ ρ₀` and `0 < ⨅ x, torusEffectiveFlux ψ ρ₀ u₀ x`, there exists a unique global smooth
`1`-periodic solution `(ρ, u)` on `[0, +∞) × ℝ`, obeying the exact superlevel density and
effective-flux bounds with `densityBeta` and `fluxGamma`. -/
theorem theorem1_2_global_smooth_periodic_sol {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u ∧
      (∀ ρ' u' : ℝ × ℝ → ℝ, IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ' u' →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, ρ' (t, x) = ρ (t, x) ∧ u' (t, x) = u (t, x)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧
        ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
          (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
            (initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀)) ∧
        0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
        torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
          max (⨆ y : ℝ, torusEffectiveFlux ψ ρ₀ u₀ y)
            (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
              (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
                (initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀)))) := by
  obtain ⟨ρ, u, hsol⟩ := exists_isGlobalSmoothPeriodicAlignmentSol_of_hasUniformBKMBound
    hψ_int hψ_nn hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn
    fun T _ ↦ ⟨_, hasUniformSmoothAlignmentBKMBound_of_flux_pos hψ_int hψ_nn hρ₀_nn hG₀_pos⟩
  exact ⟨ρ, u, hsol, fun ρ' u' hsol' t ht x ↦ hsol'.eq_on_Ici hψ_int hsol ht x,
    apriori_bounds_of_isGlobalSmoothPeriodicAlignmentSol hsol hψ_int hψ_nn hρ₀_nn hG₀_pos⟩

/-- **Theorem 1.2** (``, effective-flux `(ρ₀, G₀)` formulation): for any nonnegative
`ψ ∈ L¹(𝕋)` and smooth `1`-periodic `(ρ₀, G₀)` satisfying `0 ≤ ρ₀`, `0 < ⨅ x, G₀ x`, and period-mean
compatibility `∫_{-1/2}^{1/2} G₀ = (∫ z, ψ z) * ∫_{-1/2}^{1/2} ρ₀`, there exists a global smooth
`1`-periodic effective-flux solution `(ρ, u, G)` on `[0, +∞) × ℝ` satisfying the exact `densityBeta`
and `fluxGamma` bounds. -/
theorem theorem1_2_global_smooth_periodic_effective_sol {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ G₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hG₀_smooth : ContDiff ℝ ∞ G₀)
    (hρ₀_per : Periodic ρ₀ 1) (hG₀_per : Periodic G₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x)
    (hcompat : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) =
      (∫ z : UnitAddCircle, ψ z) * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u
        (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧
        ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
          (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
            (initialRatioInf G₀ ρ₀)) ∧
        0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
        torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
          max (⨆ y : ℝ, G₀ y)
            (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
              (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
                (initialRatioInf G₀ ρ₀)))) := by
  let u₀ := recoveredInitialVelocity ψ ρ₀ G₀
  obtain ⟨hu₀_smooth, hu₀_per, hu₀_flux⟩ :=
    recoveredInitialVelocity_spec hψ_int hρ₀_smooth hG₀_smooth hρ₀_per hG₀_per hcompat
  have hG₀_pos' : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x := by
    dsimp only [u₀]; rwa [hu₀_flux]
  obtain ⟨ρ, u, hsol, _, hbnds⟩ := theorem1_2_global_smooth_periodic_sol hψ_int hψ_nn
    hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hG₀_pos'
  have heff := hsol.isGlobalSmoothPeriodicEffectiveSol hψ_int
  have heff' : IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u
      (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) := by
    rwa [hu₀_flux] at heff
  have hbnds' : ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
      0 ≤ ρ (t, x) ∧
      ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
        (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
          (initialRatioInf G₀ ρ₀)) ∧
      0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
      torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
        max (⨆ y : ℝ, G₀ y)
          (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
            (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
              (initialRatioInf G₀ ρ₀))) := by
    rwa [hu₀_flux] at hbnds
  exact ⟨ρ, u, heff', hbnds'⟩

/-- **Theorem 1.2 Periodic `C₀ > ‖ψ‖₁` Obstruction** (`main.tex` line 197): on `UnitAddCircle`, no
global smooth `1`-periodic solution `(ρ, u)` with `0 ≤ ρ₀` and `0 ≤ torusEffectiveFlux ψ ρ₀ u₀`
can satisfy `‖ψ‖_{L¹(𝕋)} < initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀` (under standard Lean
axioms). -/
theorem not_exists_globalSmoothPeriodicAlignmentSol_with_lpNorm_one_lt
    {ψ : UnitAddCircle → ℝ} (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ) :
    ¬ ∃ (ρ₀ u₀ : ℝ → ℝ) (ρ u : ℝ × ℝ → ℝ),
      IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u ∧
      (∀ x : ℝ, 0 ≤ ρ₀ x) ∧ (∀ x : ℝ, 0 ≤ torusEffectiveFlux ψ ρ₀ u₀ x) ∧
      lpNorm ψ 1 (volume : Measure UnitAddCircle) <
        initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀ := by
  rintro ⟨ρ₀, u₀, ρ, u, hsol, hρ₀_nn, hG₀_nn, hlt⟩
  have heff :=
    (hsol.isGlobalSmoothPeriodicEffectiveSol hψ_int).isClassicalPeriodicEffectiveSolOn
      (T := 1) zero_lt_one
  exact not_exists_classicalPeriodicEffectiveSolOn_of_lpNorm_one_lt hψ_int hψ_nn
    ⟨ρ₀, torusEffectiveFlux ψ ρ₀ u₀, 1, ρ, u, _, heff, hρ₀_nn, hG₀_nn, hlt⟩

/-- **Theorem 1.2, Bounded-Kernel Specialization** (`ψ ∈ L^∞(𝕋)`): global smooth `(ρ, u)` obeys
`ρ ≤ max (⨆ y, ρ₀ y) (M * ‖ψ‖_∞ / C₀)` and `G ≤ max (⨆ y, G₀ y) (M * ‖ψ‖_∞)`. -/
theorem theorem1_2_global_smooth_periodic_sol_of_memLp_top {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hψ_top : MemLp ψ ∞ (volume : Measure UnitAddCircle))
    {ρ₀ u₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    (hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u ∧
      (∀ ρ' u' : ℝ × ℝ → ℝ, IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ' u' →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, ρ' (t, x) = ρ (t, x) ∧ u' (t, x) = u (t, x)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧
        ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
          ((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
            lpNorm ψ ∞ (volume : Measure UnitAddCircle) /
              initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀) ∧
        0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
        torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
          max (⨆ y : ℝ, torusEffectiveFlux ψ ρ₀ u₀ y)
            ((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
              lpNorm ψ ∞ (volume : Measure UnitAddCircle))) := by
  obtain ⟨ρ, u, hsol, huniq, hbnds⟩ := theorem1_2_global_smooth_periodic_sol hψ_int hψ_nn
    hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hG₀_pos
  have hM_nn : 0 ≤ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y :=
    intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hρ₀_nn y
  have hC₀_nn : 0 ≤ initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀ :=
    (exists_pos_density_and_initialRatioInf_pos_of_flux_pos hψ_int hψ_nn
      hρ₀_smooth.continuous hρ₀_per hρ₀_nn (hu₀_smooth.of_le (by simp)) hu₀_per hG₀_pos).2.2.1.le
  refine ⟨ρ, u, hsol, huniq, fun t ht x ↦ ?_⟩
  have htx := hbnds t ht x
  refine ⟨htx.1, htx.2.1.trans (max_le_max_left _
    (densityBeta_le_div_of_memLp_top hM_nn hC₀_nn hψ_top)), htx.2.2.1, ?_⟩
  have hG := htx.2.2.2
  rwa [fluxGamma_of_memLp_top hψ_top] at hG

end TheoremOnePointTwoGlobal

end Papers.arxiv_2110_10314
