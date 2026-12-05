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

import PaperLib.Analysis.PDE.EulerAlignment.Characteristics
import PaperLib.Analysis.PDE.EulerAlignment.Conservation
import PaperLib.Analysis.PDE.EulerAlignment.RiccatiBarriers
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Section 2 Convolution Estimates, Finite-Time Blowup, and Section 3 A Priori Bounds

Superlevel-set splitting and Young convolution bounds on the unit torus, finite-time blowup for
negative initial effective flux (`Remark 1.3`), the three-step bootstrap and superlevel refinement
for density and effective flux (`Section 3`), global smooth solution bounds (`Theorem 1.2`),
the periodic `C₀ > ‖ψ‖₁` impossibility theorem paired with the whole-line `C₀ > ‖ψ‖₁` maximum
principle, and the uniform Beale–Kato–Majda continuation bound (`eq. (2.1)`) for
`arXiv:2110.10314v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_10314.torusConv_le_superlevel_split`,
  `Papers.arxiv_2110_10314.torusConv_le_lpNorm_one_mul_ciSup`,
  `Papers.arxiv_2110_10314.torusConv_le_lpNorm_top_mul_mass`
* `Papers.arxiv_2110_10314.exists_blowup_time_of_ciInf_flux_neg_periodic`,
  `Papers.arxiv_2110_10314.exists_blowup_time_of_flux_neg_line`
* `Papers.arxiv_2110_10314.density_le_max_two_mul_div_of_four_mul_lt`,
  `Papers.arxiv_2110_10314
    .density_le_max_densityBoundQuotient_of_isClassicalPeriodicEffectiveSolOn`,
  `Papers.arxiv_2110_10314.densityBoundQuotient_lt_step1_of_four_mul_lt`
* `Papers.arxiv_2110_10314.density_le_max_densityBeta_of_isClassicalPeriodicEffectiveSolOn`,
  `Papers.arxiv_2110_10314.flux_le_max_fluxGamma_of_isClassicalPeriodicEffectiveSolOn`,
  `Papers.arxiv_2110_10314.apriori_bounds_of_isClassicalPeriodicEffectiveSolOn`
* `Papers.arxiv_2110_10314
    .initialRatioInf_le_lpNorm_one_of_isClassicalPeriodicEffectiveSolOn`,
  `Papers.arxiv_2110_10314.not_exists_classicalPeriodicEffectiveSolOn_of_lpNorm_one_lt`,
  `Papers.arxiv_2110_10314.density_le_sup_of_isClassicalLineEffectiveSolOn_of_lpNorm_one_lt`,
  `Papers.arxiv_2110_10314.lineRatioGtL1Witness_satisfies_maximum_principle`
* `Papers.arxiv_2110_10314.flux_le_max_of_memLp_top`,
  `Papers.arxiv_2110_10314.apriori_bounds_of_isGlobalSmoothPeriodicEffectiveSol`,
  `Papers.arxiv_2110_10314.apriori_bounds_of_isGlobalSmoothPeriodicAlignmentSol`,
  `Papers.arxiv_2110_10314.hasUniformSmoothAlignmentBKMBound_of_flux_pos`

## Source correspondence

* `main.tex` (`arXiv:2110.10314v1`): ``,
  `Remark 1.3`, ``, ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``.

## Formalization notes

* On `𝕋 = ℝ/ℤ`, `1`-periodicity forces `C₀ ≤ ‖ψ‖₁` whenever `0 ≤ ρ₀` and `0 ≤ G₀`
  (`not_exists_classicalPeriodicEffectiveSolOn_of_lpNorm_one_lt`), so the `C₀ > ‖ψ‖₁` branch
  (`main.tex` lines 197, 496–499) is non-vacuous only on `ℝ` (see `README.md`
  `## Formalization Notes` §2).
-/

public section

namespace Papers.arxiv_2110_10314

open Filter Function MeasureTheory PDE.EulerAlignment Set
open scoped ContDiff ENNReal Topology

/-! ### Part 1. Torus convolution splitting bounds and finite-time blowup -/

section TorusConvolutionBounds

private lemma ae_nonneg_lift_of_nonneg {ρ : ℝ → ℝ} (hρ_per : Periodic ρ 1)
    (hρ_nn : ∀ x : ℝ, 0 ≤ ρ x) :
    0 ≤ᵐ[(volume : Measure UnitAddCircle)] hρ_per.lift :=
  Filter.Eventually.of_forall fun z ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    simpa [hρ_per.lift_coe] using hρ_nn y

private lemma lpNorm_top_lift_eq_ciSup_of_nonneg {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ_per : Periodic ρ 1) (hρ_nn : ∀ x : ℝ, 0 ≤ ρ x) :
    lpNorm hρ_per.lift ∞ (volume : Measure UnitAddCircle) = ⨆ y : ℝ, ρ y := by
  rw [lpNorm_top_lift_eq_ciSup_abs hρ_cont hρ_per]
  congr 1; ext y; exact abs_of_nonneg (hρ_nn y)

private lemma lpNorm_one_lift_eq_intervalIntegral_of_nonneg {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ_per : Periodic ρ 1) (hρ_nn : ∀ x : ℝ, 0 ≤ ρ x) :
    lpNorm hρ_per.lift 1 (volume : Measure UnitAddCircle) =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ y := by
  rw [MeasureTheory.lpNorm_one_eq_integral_of_ae_nonneg
    (integrable_lift_of_continuous hρ_cont hρ_per) (ae_nonneg_lift_of_nonneg hρ_per hρ_nn),
    integral_lift_eq_intervalIntegral hρ_per]

/-- Superlevel-set splitting bound for periodic torus convolution (`eq. (3.3)` ``):
for `ψ ∈ L¹(𝕋)` with `ψ ≥ 0` a.e., continuous `1`-periodic `ρ ≥ 0` of period mass `M`, and `k ≥ 0`,
`torusConv ψ ρ x ≤ (⨆ y : ℝ, ρ y) * (∫ z in superlevelSet ψ k, ψ z) + M * k`. -/
theorem torusConv_le_superlevel_split {ψ : UnitAddCircle → ℝ} {ρ : ℝ → ℝ} {M k : ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ_cont : Continuous ρ) (hρ_per : Periodic ρ 1) (hρ_nn : ∀ x : ℝ, 0 ≤ ρ x)
    (hM : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ x) = M) (hk : 0 ≤ k) (x : ℝ) :
    torusConv ψ ρ x ≤
      (⨆ y : ℝ, ρ y) * (∫ z in MeasureTheory.superlevelSet ψ k, ψ z) + M * k := by
  rw [torusConv_eq_scalarConv_lift ψ hρ_per x,
    ← lpNorm_top_lift_eq_ciSup_of_nonneg hρ_cont hρ_per hρ_nn]
  exact MeasureTheory.scalarConv_le_superlevel_split_eq hψ_int hψ_nn
    (integrable_lift_of_continuous hρ_cont hρ_per) (memLp_top_lift_of_continuous hρ_cont hρ_per)
    (ae_nonneg_lift_of_nonneg hρ_per hρ_nn)
    ((integral_lift_eq_intervalIntegral hρ_per).trans hM) hk (x : UnitAddCircle)

/-- Young `L¹(𝕋)`-`L^∞(𝕋)` upper bound `torusConv ψ ρ x ≤ ‖ψ‖_{L¹(𝕋)} * ⨆ y, ρ y` for nonnegative
`ψ ∈ L¹(𝕋)` and continuous `1`-periodic `ρ ≥ 0`. -/
theorem torusConv_le_lpNorm_one_mul_ciSup {ψ : UnitAddCircle → ℝ} {ρ : ℝ → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hρ_cont : Continuous ρ) (hρ_per : Periodic ρ 1) (hρ_nn : ∀ x : ℝ, 0 ≤ ρ x) (x : ℝ) :
    torusConv ψ ρ x ≤ lpNorm ψ 1 (volume : Measure UnitAddCircle) * ⨆ y : ℝ, ρ y := by
  refine (le_abs_self _).trans ?_
  rw [torusConv_eq_scalarConv_lift ψ hρ_per x,
    ← lpNorm_top_lift_eq_ciSup_of_nonneg hρ_cont hρ_per hρ_nn]
  exact MeasureTheory.abs_scalarConv_le_lpNorm_one_mul_lpNorm_top hψ_int
    (memLp_top_lift_of_continuous hρ_cont hρ_per) (x : UnitAddCircle)

/-- Young `L^∞(𝕋)`-`L¹(𝕋)` upper bound `torusConv ψ ρ x ≤ ‖ψ‖_{L^∞(𝕋)} * M` for `ψ ∈ L^∞(𝕋)` and
continuous `1`-periodic `ρ ≥ 0` of period mass `M`. -/
theorem torusConv_le_lpNorm_top_mul_mass {ψ : UnitAddCircle → ℝ} {ρ : ℝ → ℝ} {M : ℝ}
    (hψ_top : MemLp ψ ∞ (volume : Measure UnitAddCircle))
    (hρ_cont : Continuous ρ) (hρ_per : Periodic ρ 1) (hρ_nn : ∀ x : ℝ, 0 ≤ ρ x)
    (hM : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ x) = M) (x : ℝ) :
    torusConv ψ ρ x ≤ lpNorm ψ ∞ (volume : Measure UnitAddCircle) * M := by
  refine (le_abs_self _).trans ?_
  rw [torusConv_eq_scalarConv_lift ψ hρ_per x, ← hM,
    ← lpNorm_one_lift_eq_intervalIntegral_of_nonneg hρ_cont hρ_per hρ_nn]
  exact MeasureTheory.abs_scalarConv_le_lpNorm_top_mul_lpNorm_one hψ_top
    (integrable_lift_of_continuous hρ_cont hρ_per) (x : UnitAddCircle)

/-- Finite-time blowup in the periodic supercritical regime (`Remark 1.3`): if `⨅ x, G₀ x < 0` for
continuous `1`-periodic `G₀`, then there exists `T_blowup > 0` such that no classical `1`-periodic
effective-flux solution exists on `[0, T]` for any `T ≥ T_blowup`. -/
theorem exists_blowup_time_of_ciInf_flux_neg_periodic {ψ : UnitAddCircle → ℝ}
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {ρ₀ G₀ : ℝ → ℝ} (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    (hG₀_cont : Continuous G₀) (hG₀_per : Periodic G₀ 1) (hG₀_neg : (⨅ x : ℝ, G₀ x) < 0) :
    ∃ T_blowup > 0, ∀ T ≥ T_blowup,
      ¬ ∃ ρ u G : ℝ × ℝ → ℝ, IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G := by
  have hG₀_bdd : BddBelow (range G₀) := bddBelow_range_of_continuous_periodic hG₀_cont hG₀_per
  have hex : ∃ x₀ : ℝ, G₀ x₀ < 0 := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (le_ciInf hno) hG₀_neg
  obtain ⟨x₀, hx₀⟩ := hex
  exact ⟨1 / |G₀ x₀|, div_pos zero_lt_one (abs_pos.mpr hx₀.ne),
    fun T hT ↦ not_exists_classicalPeriodicEffectiveSolOn_of_G0_neg hψ_nn hρ₀_nn hx₀ hT⟩

/-- Finite-time blowup on the whole line (`Remark 1.3`): if `G₀ x₀ < 0` at some `x₀ : ℝ`, then
there exists `T_blowup > 0` such that no classical whole-line effective-flux solution exists on
`[0, T]` for any `T ≥ T_blowup`. -/
theorem exists_blowup_time_of_flux_neg_line {ψ ρ₀ G₀ : ℝ → ℝ}
    (hψ_nn : 0 ≤ᵐ[volume] ψ) (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_neg : ∃ x₀ : ℝ, G₀ x₀ < 0) :
    ∃ T_blowup > 0, ∀ T ≥ T_blowup,
      ¬ ∃ ρ u G : ℝ × ℝ → ℝ, IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G := by
  obtain ⟨x₀, hx₀⟩ := hG₀_neg
  exact ⟨1 / |G₀ x₀|, div_pos zero_lt_one (abs_pos.mpr hx₀.ne),
    fun T hT ↦ not_exists_classicalLineEffectiveSolOn_of_G0_neg hψ_nn hρ₀_nn hx₀ hT⟩

end TorusConvolutionBounds

/-! ### Part 2. Section 3 Step 1 (Bootstrap) and Step 2 (Superlevel Refinement) -/

section BootstrapAndRefinement

private lemma continuous_slice_of_contDiffOn {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun x : ℝ ↦ f (t, x)) :=
  hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

private lemma initial_data_regularity_of_sol {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x) :
    Continuous ρ₀ ∧ Periodic ρ₀ 1 ∧ Continuous G₀ ∧ Periodic G₀ 1 ∧ ∀ x : ℝ, 0 ≤ G₀ x := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, _, hG_cd, hper, hinit, _⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hρ₀_eq : ρ₀ = fun x ↦ ρ (0, x) := funext fun x ↦ (hinit x).1.symm
  have hG₀_eq : G₀ = fun x ↦ G (0, x) := funext fun x ↦ (hinit x).2.symm
  have hρ₀_cont : Continuous ρ₀ := hρ₀_eq ▸ continuous_slice_of_contDiffOn hρ_cd h0
  have hG₀_cont : Continuous G₀ := hG₀_eq ▸ continuous_slice_of_contDiffOn hG_cd h0
  have hρ₀_per : Periodic ρ₀ 1 := hρ₀_eq ▸ (hper 0 h0).1
  have hG₀_per : Periodic G₀ 1 := hG₀_eq ▸ (hper 0 h0).2.2
  obtain ⟨δ, hδ_pos, hδ⟩ := (exists_pos_lb_of_ciInf_pos_periodic hG₀_cont hG₀_per).mp hG₀_pos
  exact ⟨hρ₀_cont, hρ₀_per, hG₀_cont, hG₀_per, fun x ↦ hδ_pos.le.trans (hδ x)⟩

private lemma isClassicalPeriodicEffectiveSolOn_mono {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ}
    {T t₁ : ℝ} {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (ht₁_pos : 0 < t₁) (ht₁_le : t₁ ≤ T) :
    IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ t₁ ρ u G := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with
    ⟨_, hρ_cd, hu_cd, hG_cd, hper, hinit, hpde⟩
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁_le
  have hslab : Icc 0 t₁ ×ˢ (univ : Set ℝ) ⊆ Icc 0 T ×ˢ univ := prod_mono_left hsub
  refine isClassicalPeriodicEffectiveSolOn_iff.mpr
    ⟨ht₁_pos, hρ_cd.mono hslab, hu_cd.mono hslab, hG_cd.mono hslab,
      fun t ht ↦ hper t (hsub ht), hinit, fun t ht x ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hpde t (hsub ht) x
  exact ⟨h1.mono hsub, h2.mono hsub, h3⟩

private lemma periodic_le_of_Icc_zero_one {f : ℝ → ℝ} (hf_per : Periodic f 1) {B : ℝ}
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ B) (x : ℝ) : f x ≤ B := by
  have hy_mem : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hy_eq : f (Int.fract x) = f x := by
    rw [Int.fract, show (⌊x⌋ : ℝ) = ⌊x⌋ • (1 : ℝ) by simp, hf_per.sub_zsmul_eq]
  exact hy_eq ▸ hB (Int.fract x) hy_mem

private lemma density_zero_of_initial_zero {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀_zero : ∀ x : ℝ, ρ₀ x = 0) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : ρ (t, x) = 0 := by
  obtain ⟨x₀, rfl⟩ := (bijective_alignCharFlow_of_periodic hsol ht).2 x
  exact density_along_alignCharFlow_eq_zero_periodic hsol (hρ₀_zero x₀) ht

private lemma density_step_of_conv_bound {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T M C₀ k A : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x)
    (hM : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) = M)
    (hC₀_eq : C₀ = initialRatioInf G₀ ρ₀)
    (hC₀ : 0 < C₀) (hk_nn : 0 ≤ k) (hA_nn : 0 ≤ A)
    (hρ_le : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤ A) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤
      max (⨆ y : ℝ, ρ₀ y)
        ((A * (∫ z in MeasureTheory.superlevelSet ψ k, ψ z) + M * k) / C₀) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, _, hper, hinit, _⟩
  have hρ₀_eq : ρ₀ = fun x ↦ ρ (0, x) := funext fun x ↦ (hinit x).1.symm
  have hρ₀_cont : Continuous ρ₀ :=
    hρ₀_eq ▸ continuous_slice_of_contDiffOn hρ_cd (left_mem_Icc.mpr hT.le)
  have hρ₀_per : Periodic ρ₀ 1 := hρ₀_eq ▸ (hper 0 (left_mem_Icc.mpr hT.le)).1
  have hρ₀_bdd : BddAbove (range ρ₀) := bddAbove_range_of_continuous_periodic hρ₀_cont hρ₀_per
  set I_k : ℝ := ∫ z in MeasureTheory.superlevelSet ψ k, ψ z
  have hIk_nn : 0 ≤ I_k := integral_nonneg_of_ae (ae_restrict_of_ae hψ_nn)
  have hM_nn : 0 ≤ M := hM ▸ intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hρ₀_nn y
  set b : ℝ := A * I_k + M * k
  have hb_nn : 0 ≤ b := add_nonneg (mul_nonneg hA_nn hIk_nn) (mul_nonneg hM_nn hk_nn)
  have hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ, torusConv ψ (fun y ↦ ρ (t, y)) x ≤ b := fun t ht x ↦ by
    have hsplit := torusConv_le_superlevel_split hψ_int hψ_nn
      (continuous_slice_of_contDiffOn hρ_cd ht) (hper t ht).1
      (density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn t ht)
      ((periodicMass_const_of_isClassicalPeriodicEffectiveSolOn hsol ht).trans hM) hk_nn x
    have hsup_le : (⨆ y : ℝ, ρ (t, y)) ≤ A := ciSup_le (hρ_le t ht)
    exact hsplit.trans (add_le_add (mul_le_mul_of_nonneg_right hsup_le hIk_nn) le_rfl)
  have hbar := (density_le_max_div_of_conv_le_periodic hsol hC₀ hb_nn hρ₀_nn
    (le_ciSup hρ₀_bdd)
    (fun x hx ↦ hC₀_eq ▸ initialRatioInf_le_div hx fun y _ ↦ hG₀_nn y)
    hconv).2
  exact fun t ht x ↦ (le_abs_self _).trans (hbar t ht x)

private lemma initial_data_pos_ratio_of_sol {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x)
    {x₀ : ℝ} (hx₀ : 0 < ρ₀ x₀) :
    Continuous ρ₀ ∧ Periodic ρ₀ 1 ∧ Continuous G₀ ∧ Periodic G₀ 1 ∧ (∀ x : ℝ, 0 ≤ G₀ x) ∧
      BddAbove (range ρ₀) ∧ 0 < initialRatioInf G₀ ρ₀ := by
  obtain ⟨hρ₀_cont, hρ₀_per, hG₀_cont, hG₀_per, hG₀_nn⟩ :=
    initial_data_regularity_of_sol hsol hG₀_pos
  have hρ₀_bdd : BddAbove (range ρ₀) := bddAbove_range_of_continuous_periodic hρ₀_cont hρ₀_per
  obtain ⟨δ, hδ_pos, hδ⟩ := (exists_pos_lb_of_ciInf_pos_periodic hG₀_cont hG₀_per).mp hG₀_pos
  have hR₀_nn : 0 ≤ ⨆ y : ℝ, ρ₀ y := le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0)
  have hC₀_pos : 0 < initialRatioInf G₀ ρ₀ := initialRatioInf_pos ⟨x₀, hx₀⟩
    ⟨max (⨆ y : ℝ, ρ₀ y) 1, by positivity,
      fun x ↦ (le_ciSup hρ₀_bdd x).trans (le_max_left _ 1)⟩
    ⟨δ, hδ_pos, hδ⟩
  exact ⟨hρ₀_cont, hρ₀_per, hG₀_cont, hG₀_per, hG₀_nn, hρ₀_bdd, hC₀_pos⟩

/-- **Section 3, Step 1** (``): for any classical `1`-periodic effective-flux
solution on `[0, T]` with `0 < ⨅ x, G₀ x` and any `k ≥ 0` satisfying
`4 * ∫_{ψ ≥ k} ψ < C₀`, `ρ(t, x) ≤ max (⨆ y, ρ₀ y) (2 * M * k / C₀)` on `[0, T] × ℝ`. -/
theorem density_le_max_two_mul_div_of_four_mul_lt {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ}
    {T k : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x)
    (hk_nn : 0 ≤ k)
    (hk_adm : 4 * (∫ z in MeasureTheory.superlevelSet ψ k, ψ z) < initialRatioInf G₀ ρ₀) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤
      max (⨆ y : ℝ, ρ₀ y)
        (2 * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) * k / initialRatioInf G₀ ρ₀) := by
  set M : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y
  set C₀ : ℝ := initialRatioInf G₀ ρ₀
  set R₀ : ℝ := ⨆ y : ℝ, ρ₀ y
  set a : ℝ := max R₀ (2 * M * k / C₀)
  by_cases hρ₀_ex : ∃ x₀ : ℝ, 0 < ρ₀ x₀
  · obtain ⟨x₀, hx₀⟩ := hρ₀_ex
    obtain ⟨_, _, _, _, hG₀_nn, hρ₀_bdd, hC₀_pos⟩ :=
      initial_data_pos_ratio_of_sol hsol hρ₀_nn hG₀_pos hx₀
    have ha_nn : 0 ≤ a := le_max_of_le_left (le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0))
    have ha_pos : 0 < a := lt_of_lt_of_le hx₀ ((le_ciSup hρ₀_bdd x₀).trans (le_max_left _ _))
    set I_k : ℝ := ∫ z in MeasureTheory.superlevelSet ψ k, ψ z
    have hIk_nn : 0 ≤ I_k := integral_nonneg_of_ae (ae_restrict_of_ae hψ_nn)
    have hboot : ∀ T' : ℝ, 0 < T' → T' ≤ T →
        (∀ t ∈ Icc 0 T', ∀ x : ℝ, ρ (t, x) ≤ 2 * a) →
        ∀ t ∈ Icc 0 T', ∀ x : ℝ, ρ (t, x) ≤ a := fun T' hT'_pos hT'_le h2a t ht x ↦ by
      have hstep := density_step_of_conv_bound
        (isClassicalPeriodicEffectiveSolOn_mono hsol hT'_pos hT'_le)
        hψ_int hψ_nn hρ₀_nn hG₀_nn rfl rfl hC₀_pos hk_nn (by positivity) h2a t ht x
      refine hstep.trans (max_le (le_max_left _ _) ?_)
      have hnum : 2 * a * I_k + M * k ≤ a * C₀ := by
        have h1 : 2 * a * I_k ≤ a * (C₀ / 2) := by nlinarith [show 4 * I_k < C₀ from hk_adm]
        have h2 : M * k ≤ a * (C₀ / 2) := by
          have hdiv := (div_le_iff₀ hC₀_pos).mp ((le_max_right R₀ (2 * M * k / C₀)) : _ ≤ a)
          linarith
        linarith
      exact (div_le_iff₀ hC₀_pos).mpr hnum
    rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, _, hper, hinit, _⟩
    let K : Set (ℝ × ℝ) := {q ∈ Icc 0 T ×ˢ Icc (0 : ℝ) 1 | 2 * a ≤ ρ q}
    have hK_closed : IsClosed K :=
      (hρ_cd.continuousOn.mono (prod_mono_right (subset_univ _))).preimage_isClosed_of_isClosed
        (isCompact_Icc.prod isCompact_Icc).isClosed isClosed_Ici
    have hK_comp : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed fun _ hq ↦ hq.1
    let S : Set ℝ := Prod.fst '' K
    have hS_comp : IsCompact S := hK_comp.image continuous_fst
    by_cases hS_ne : S.Nonempty
    · exfalso
      obtain ⟨⟨t₁, x₁⟩, hq₁, ht₁_eq⟩ := hS_comp.sInf_mem hS_ne
      have ht₁_sInf : t₁ = sInf S := ht₁_eq
      have ht₁_pos : 0 < t₁ := by
        rcases hq₁.1.1.1.eq_or_lt with ht0 | hpos
        · exfalso
          have hle0 : ρ (0, x₁) ≤ a := ((hinit x₁).1 ▸ le_ciSup hρ₀_bdd x₁).trans (le_max_left _ _)
          linarith [show 2 * a ≤ ρ (0, x₁) from ht0 ▸ hq₁.2]
        · exact hpos
      have h_before : ∀ t ∈ Ico 0 t₁, ∀ x : ℝ, ρ (t, x) ≤ 2 * a := fun t ht x ↦
        periodic_le_of_Icc_zero_one
          (hper t (Icc_subset_Icc_right hq₁.1.1.2 (Ico_subset_Icc_self ht))).1
          (fun y hy ↦ by
            by_contra hgt; push Not at hgt
            have htS : t ∈ S :=
              ⟨(t, y), ⟨⟨Icc_subset_Icc_right hq₁.1.1.2 (Ico_subset_Icc_self ht), hy⟩, hgt.le⟩,
                rfl⟩
            exact not_lt_of_ge (ht₁_sInf ▸ csInf_le hS_comp.bddBelow htS) ht.2) x
      have h_upto : ∀ t ∈ Icc 0 t₁, ∀ x : ℝ, ρ (t, x) ≤ 2 * a := fun t ht x ↦ by
        rcases ht.2.eq_or_lt with ht_eq | hlt
        · rw [ht_eq]
          have hcont_x : ContinuousOn (fun s ↦ ρ (s, x)) (Icc 0 t₁) :=
            hρ_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨Icc_subset_Icc_right hq₁.1.1.2 hs, mem_univ x⟩
          have htend_s : Tendsto (fun s ↦ ρ (s, x)) (𝓝[<] t₁) (𝓝 (ρ (t₁, x))) :=
            (hcont_x t₁ (right_mem_Icc.mpr ht₁_pos.le)).mono_left <|
              nhdsWithin_le_iff.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos)
                fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
          exact le_of_tendsto htend_s (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos)
            fun s hs ↦ h_before s ⟨hs.1.le, hs.2⟩ x)
        · exact h_before t ⟨ht.1, hlt⟩ x
      have hle_a := hboot t₁ ht₁_pos hq₁.1.1.2 h_upto t₁ (right_mem_Icc.mpr ht₁_pos.le) x₁
      linarith [hq₁.2]
    · rw [not_nonempty_iff_eq_empty] at hS_ne
      have h2a_all : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤ 2 * a := fun t ht x ↦
        periodic_le_of_Icc_zero_one (hper t ht).1 (fun y hy ↦ by
          by_contra hgt; push Not at hgt
          have htS : t ∈ S := ⟨(t, y), ⟨⟨ht, hy⟩, hgt.le⟩, rfl⟩
          simp [hS_ne] at htS) x
      exact hboot T hT le_rfl h2a_all
  · push Not at hρ₀_ex
    have hρ₀_zero : ∀ x : ℝ, ρ₀ x = 0 := fun x ↦ le_antisymm (hρ₀_ex x) (hρ₀_nn x)
    have ha_nn : 0 ≤ a := le_max_of_le_left (by simp [R₀, hρ₀_zero])
    exact fun t ht x ↦ (density_zero_of_initial_zero hsol hρ₀_zero ht x).le.trans ha_nn

private lemma exists_density_upper_bound_of_isClassicalPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x) :
    ∃ A ≥ 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤ A := by
  by_cases hρ₀_ex : ∃ x₀ : ℝ, 0 < ρ₀ x₀
  · obtain ⟨x₀, hx₀⟩ := hρ₀_ex
    obtain ⟨_, _, _, _, _, hρ₀_bdd, hC₀_pos⟩ :=
      initial_data_pos_ratio_of_sol hsol hρ₀_nn hG₀_pos hx₀
    obtain ⟨k₀, hk₀_nn, hk₀⟩ := MeasureTheory.exists_setIntegral_superlevelSet_lt hψ_int
      (div_pos hC₀_pos (by norm_num : (0 : ℝ) < 4))
    have hadm : 4 * (∫ z in MeasureTheory.superlevelSet ψ k₀, ψ z) < initialRatioInf G₀ ρ₀ := by
      linarith [hk₀ k₀ le_rfl]
    let A := max (⨆ y : ℝ, ρ₀ y)
      (2 * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) * k₀ / initialRatioInf G₀ ρ₀)
    have hA_nn : 0 ≤ A := le_max_of_le_left (le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0))
    exact ⟨A, hA_nn,
      density_le_max_two_mul_div_of_four_mul_lt hsol hψ_int hψ_nn hρ₀_nn hG₀_pos hk₀_nn hadm⟩
  · push Not at hρ₀_ex
    have hρ₀_zero : ∀ x : ℝ, ρ₀ x = 0 := fun x ↦ le_antisymm (hρ₀_ex x) (hρ₀_nn x)
    exact ⟨0, le_rfl, fun t ht x ↦ (density_zero_of_initial_zero hsol hρ₀_zero ht x).le⟩

/-- **Section 3, Step 2** (``): for any admissible cut height `k ≥ 0`
satisfying `∫_{ψ ≥ k} ψ < C₀`, `ρ(t, x) ≤ max (⨆ y, ρ₀ y) (densityBoundQuotient volume ψ M C₀ k)`
on `[0, T] × ℝ`. -/
theorem density_le_max_densityBoundQuotient_of_isClassicalPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T k : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x)
    (hk_nn : 0 ≤ k)
    (hadm : (∫ z in MeasureTheory.superlevelSet ψ k, ψ z) < initialRatioInf G₀ ρ₀) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤
      max (⨆ y : ℝ, ρ₀ y)
        (densityBoundQuotient volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
          (initialRatioInf G₀ ρ₀) k) := by
  set M : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y
  set C₀ : ℝ := initialRatioInf G₀ ρ₀
  set R₀ : ℝ := ⨆ y : ℝ, ρ₀ y
  set B : ℝ := max R₀ (densityBoundQuotient volume ψ M C₀ k)
  by_cases hρ₀_ex : ∃ x₀ : ℝ, 0 < ρ₀ x₀
  · obtain ⟨x₀, hx₀⟩ := hρ₀_ex
    obtain ⟨_, _, _, _, hG₀_nn, hρ₀_bdd, hC₀_pos⟩ :=
      initial_data_pos_ratio_of_sol hsol hρ₀_nn hG₀_pos hx₀
    have hB_nn : 0 ≤ B := le_max_of_le_left (le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0))
    obtain ⟨A, hA_nn, hA⟩ := exists_density_upper_bound_of_isClassicalPeriodicEffectiveSolOn
      hsol hψ_int hψ_nn hρ₀_nn hG₀_pos
    set I_k : ℝ := ∫ z in MeasureTheory.superlevelSet ψ k, ψ z
    have hIk_nn : 0 ≤ I_k := integral_nonneg_of_ae (ae_restrict_of_ae hψ_nn)
    set q : ℝ := I_k / C₀
    have hq_nn : 0 ≤ q := div_nonneg hIk_nn hC₀_pos.le
    have hq_lt : q < 1 := (div_lt_one hC₀_pos).mpr hadm
    set D : ℝ := max (A - B) 0
    have hD_nn : 0 ≤ D := le_max_right _ _
    have hB_fp : (B * I_k + M * k) / C₀ ≤ B := by
      rw [div_le_iff₀ hC₀_pos]
      have hQ : M * k / (C₀ - I_k) ≤ B := by
        have h1 : densityBoundQuotient volume ψ M C₀ k ≤ B := le_max_right R₀ _
        rwa [densityBoundQuotient_apply] at h1
      have hQ' := (div_le_iff₀ (sub_pos.mpr hadm)).mp hQ
      nlinarith
    have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤ B + q ^ n * D := by
      intro n
      induction n with
      | zero =>
        intro t ht x; simp only [pow_zero, one_mul]
        have hAB : A ≤ B + D := by linarith [le_max_left (A - B) 0]
        exact (hA t ht x).trans hAB
      | succ n ih =>
        intro t ht x
        have hbd_nn : 0 ≤ B + q ^ n * D := add_nonneg hB_nn (mul_nonneg (pow_nonneg hq_nn n) hD_nn)
        have hstep : ρ (t, x) ≤ max R₀ (((B + q ^ n * D) * I_k + M * k) / C₀) :=
          density_step_of_conv_bound hsol hψ_int hψ_nn hρ₀_nn hG₀_nn rfl rfl
            hC₀_pos hk_nn hbd_nn ih t ht x
        refine hstep.trans (max_le (le_add_of_le_of_nonneg (le_max_left _ _)
          (mul_nonneg (pow_nonneg hq_nn _) hD_nn)) ?_)
        have hlin : ((B + q ^ n * D) * I_k + M * k) / C₀ =
            (B * I_k + M * k) / C₀ + q ^ (n + 1) * D := by
          dsimp only [q]; rw [pow_succ]; ring
        linarith
    intro t ht x
    have htend : Tendsto (fun n : ℕ ↦ B + q ^ n * D) atTop (𝓝 B) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const D)
    exact ge_of_tendsto' htend fun n ↦ hiter n t ht x
  · push Not at hρ₀_ex
    have hρ₀_zero : ∀ x : ℝ, ρ₀ x = 0 := fun x ↦ le_antisymm (hρ₀_ex x) (hρ₀_nn x)
    have hB_nn : 0 ≤ B := le_max_of_le_left (by simp [R₀, hρ₀_zero])
    exact fun t ht x ↦ (density_zero_of_initial_zero hsol hρ₀_zero ht x).le.trans hB_nn

/-- Strict improvement of the Step 2 quotient bound `densityBoundQuotient volume ψ M C₀ k` over
the Step 1 rough bound `2 * M * k / C₀` whenever `0 < M`, `0 < k`, and `4 * ∫_{ψ ≥ k} ψ < C₀`. -/
theorem densityBoundQuotient_lt_step1_of_four_mul_lt {ψ : UnitAddCircle → ℝ}
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {M C₀ k : ℝ} (hM : 0 < M) (hk : 0 < k)
    (h4I : 4 * (∫ z in MeasureTheory.superlevelSet ψ k, ψ z) < C₀) :
    densityBoundQuotient volume ψ M C₀ k < 2 * M * k / C₀ :=
  densityBoundQuotient_lt_two_mul_div hM hk
    (integral_nonneg_of_ae (ae_restrict_of_ae hψ_nn)) h4I

end BootstrapAndRefinement

/-! ### Part 3. Theorem 1.2 A Priori Bounds, Special Cases, and Uniform BKM Bound -/

section TheoremOnePointTwoBounds

/-- **Section 3, Step 3 (``)**: optimized density bound
`ρ(t, x) ≤ max (⨆ y, ρ₀ y) (densityBeta volume ψ M C₀)` on `[0, T] × ℝ`. -/
theorem density_le_max_densityBeta_of_isClassicalPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤
      max (⨆ y : ℝ, ρ₀ y)
        (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
          (initialRatioInf G₀ ρ₀)) := by
  set M : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y
  set C₀ : ℝ := initialRatioInf G₀ ρ₀
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hρ₀_nn y
  by_cases hρ₀_ex : ∃ x₀ : ℝ, 0 < ρ₀ x₀
  · obtain ⟨x₀, hx₀⟩ := hρ₀_ex
    obtain ⟨_, _, _, _, _, _, hC₀_pos⟩ :=
      initial_data_pos_ratio_of_sol hsol hρ₀_nn hG₀_pos hx₀
    exact fun t ht x ↦ le_max_densityBeta_of_forall_admissible hψ_int hψ_nn hM_nn hC₀_pos
      fun k hk hadm ↦ density_le_max_densityBoundQuotient_of_isClassicalPeriodicEffectiveSolOn
        hsol hψ_int hψ_nn hρ₀_nn hG₀_pos hk hadm t ht x
  · push Not at hρ₀_ex
    have hρ₀_zero : ∀ x : ℝ, ρ₀ x = 0 := fun x ↦ le_antisymm (hρ₀_ex x) (hρ₀_nn x)
    obtain ⟨_, _, _, _, hG₀_nn⟩ := initial_data_regularity_of_sol hsol hG₀_pos
    have hC₀_nn : 0 ≤ C₀ := initialRatioInf_nonneg fun x _ ↦ hG₀_nn x
    have hmax_nn : 0 ≤ max (⨆ y : ℝ, ρ₀ y) (densityBeta volume ψ M C₀) :=
      le_max_of_le_right (densityBeta_nonneg hM_nn hC₀_nn)
    exact fun t ht x ↦ (density_zero_of_initial_zero hsol hρ₀_zero ht x).le.trans hmax_nn

/-- **Section 3, Step 3 (``)**: effective-flux upper bound
`G(t, x) ≤ max (⨆ y, G₀ y) (fluxGamma volume ψ M (⨆ y, ρ₀ y) (densityBeta volume ψ M C₀))`
on `[0, T] × ℝ`. -/
theorem flux_le_max_fluxGamma_of_isClassicalPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, G (t, x) ≤
      max (⨆ y : ℝ, G₀ y)
        (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
          (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
            (initialRatioInf G₀ ρ₀))) := by
  obtain ⟨hρ₀_cont, hρ₀_per, hG₀_cont, hG₀_per, hG₀_nn⟩ :=
    initial_data_regularity_of_sol hsol hG₀_pos
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨_, hρ_cd, _, _, hper, _, _⟩
  have hρ₀_bdd : BddAbove (range ρ₀) := bddAbove_range_of_continuous_periodic hρ₀_cont hρ₀_per
  have hG₀_bdd : BddAbove (range G₀) := bddAbove_range_of_continuous_periodic hG₀_cont hG₀_per
  set M : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y
  set C₀ : ℝ := initialRatioInf G₀ ρ₀
  set R₀ : ℝ := ⨆ y : ℝ, ρ₀ y
  set β : ℝ := densityBeta volume ψ M C₀
  set γ : ℝ := fluxGamma volume ψ M R₀ β
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hρ₀_nn y
  have hβ_nn : 0 ≤ β := densityBeta_nonneg hM_nn (initialRatioInf_nonneg fun x _ ↦ hG₀_nn x)
  have hγ_nn : 0 ≤ γ := fluxGamma_nonneg hM_nn hβ_nn
  have hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ, torusConv ψ (fun y ↦ ρ (t, y)) x ≤ γ := by
    intro t ht x
    have hρ_cont_t : Continuous (fun y : ℝ ↦ ρ (t, y)) := continuous_slice_of_contDiffOn hρ_cd ht
    have hρ_nn_t : ∀ y : ℝ, 0 ≤ ρ (t, y) :=
      density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn t ht
    by_cases hψ_top : MemLp ψ ∞ (volume : Measure UnitAddCircle)
    · dsimp only [γ]; rw [fluxGamma_of_memLp_top hψ_top, mul_comm M]
      exact torusConv_le_lpNorm_top_mul_mass hψ_top hρ_cont_t (hper t ht).1 hρ_nn_t
        (periodicMass_const_of_isClassicalPeriodicEffectiveSolOn hsol ht) x
    · dsimp only [γ]; rw [fluxGamma_of_not_memLp_top hψ_top]
      have hρ_bound := density_le_max_densityBeta_of_isClassicalPeriodicEffectiveSolOn
        hsol hψ_int hψ_nn hρ₀_nn hG₀_pos t ht
      exact (torusConv_le_lpNorm_one_mul_ciSup hψ_int hρ_cont_t (hper t ht).1 hρ_nn_t x).trans
        (mul_le_mul_of_nonneg_left (ciSup_le hρ_bound) lpNorm_nonneg)
  have hbar := (flux_le_max_of_conv_le_periodic hsol hγ_nn hG₀_nn (le_ciSup hG₀_bdd) hconv).2
  exact fun t ht x ↦ (le_abs_self _).trans (hbar t ht x)

/-- **Theorem 1.2 A Priori Bounds** (``, ``): nonnegativity and global
uniform bounds on `ρ` and `G` for any classical `1`-periodic effective-flux solution on `[0, T]`
with `0 < ⨅ x, G₀ x`. -/
theorem apriori_bounds_of_isClassicalPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      0 ≤ ρ (t, x) ∧
      ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
        (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
          (initialRatioInf G₀ ρ₀)) ∧
      0 ≤ G (t, x) ∧
      G (t, x) ≤ max (⨆ y : ℝ, G₀ y)
        (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
          (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
            (initialRatioInf G₀ ρ₀))) := by
  obtain ⟨_, _, _, _, hG₀_nn⟩ := initial_data_regularity_of_sol hsol hG₀_pos
  exact fun t ht x ↦
    ⟨density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn t ht x,
     density_le_max_densityBeta_of_isClassicalPeriodicEffectiveSolOn
       hsol hψ_int hψ_nn hρ₀_nn hG₀_pos t ht x,
     flux_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hG₀_nn t ht x,
     flux_le_max_fluxGamma_of_isClassicalPeriodicEffectiveSolOn
       hsol hψ_int hψ_nn hρ₀_nn hG₀_pos t ht x⟩

/-- Periodicity forces `initialRatioInf G₀ ρ₀ ≤ ‖ψ‖_{L¹(𝕋)}` for every classical `1`-periodic
effective-flux solution with `0 ≤ ρ₀` and `0 ≤ G₀`. -/
theorem initialRatioInf_le_lpNorm_one_of_isClassicalPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x) :
    initialRatioInf G₀ ρ₀ ≤ lpNorm ψ 1 (volume : Measure UnitAddCircle) := by
  by_cases hρ₀_ex : ∃ x₀ : ℝ, 0 < ρ₀ x₀
  · rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with
      ⟨hT, hρ_cd, hu_cd, _, hper, hinit, hpde⟩
    have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
    have hρ₀_eq : ρ₀ = fun x ↦ ρ (0, x) := funext fun x ↦ (hinit x).1.symm
    have hρ₀_cont : Continuous ρ₀ := hρ₀_eq ▸ continuous_slice_of_contDiffOn hρ_cd h0
    have hρ₀_per : Periodic ρ₀ 1 := hρ₀_eq ▸ (hper 0 h0).1
    let u₀ : ℝ → ℝ := fun x ↦ u (0, x)
    have hu₀_cd : ContDiff ℝ 1 u₀ := contDiffOn_univ.mp <|
      hu_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨h0, mem_univ x⟩
    have hu₀_per : Periodic u₀ 1 := (hper 0 h0).2.1
    have hG₀_eq : torusEffectiveFlux ψ ρ₀ u₀ = G₀ := by
      ext x; rw [torusEffectiveFlux_apply]
      have hpde0 := (hpde 0 h0 x).2.2
      rw [← hρ₀_eq, (hinit x).2] at hpde0
      dsimp only [u₀]; linarith
    simpa only [hG₀_eq] using initialRatioInf_le_lpNorm_one_torus hψ_int hψ_nn hρ₀_cont
      hρ₀_per hρ₀_nn hρ₀_ex hu₀_cd hu₀_per (hG₀_eq ▸ hG₀_nn)
  · push Not at hρ₀_ex
    have h_empty : {x : ℝ | 0 < ρ₀ x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hρ₀_ex x
    rw [initialRatioInf_def, h_empty, image_empty, Real.sInf_empty]
    exact lpNorm_nonneg

/-- Periodicity impossibility of `‖ψ‖_{L¹(𝕋)} < C₀`: no classical `1`-periodic effective-flux
solution exists with `0 ≤ ρ₀`, `0 ≤ G₀`, and `‖ψ‖_{L¹(𝕋)} < initialRatioInf G₀ ρ₀`. -/
theorem not_exists_classicalPeriodicEffectiveSolOn_of_lpNorm_one_lt
    {ψ : UnitAddCircle → ℝ} (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ) :
    ¬ ∃ (ρ₀ G₀ : ℝ → ℝ) (T : ℝ) (ρ u G : ℝ × ℝ → ℝ),
      IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G ∧
      (∀ x : ℝ, 0 ≤ ρ₀ x) ∧ (∀ x : ℝ, 0 ≤ G₀ x) ∧
      lpNorm ψ 1 (volume : Measure UnitAddCircle) < initialRatioInf G₀ ρ₀ := by
  rintro ⟨ρ₀, G₀, T, ρ, u, G, hsol, hρ₀_nn, hG₀_nn, hlt⟩
  exact not_lt_of_ge (initialRatioInf_le_lpNorm_one_of_isClassicalPeriodicEffectiveSolOn
    hsol hψ_int hψ_nn hρ₀_nn hG₀_nn) hlt

private lemma contDiffOn_slab_space_hasDerivAt_line {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ f (t, y))
      (fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, x) (0, 1)) x := by
  have hfd := (hf.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hsl : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact HasFDerivWithinAt.comp_hasDerivAt x hfd hsl
    (Filter.Eventually.of_forall fun y ↦ ⟨ht, mem_univ y⟩)

private lemma continuousOn_slab_space_deriv_line {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) (Icc 0 T ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hfd_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fderivWithin ℝ f (Icc 0 T ×ˢ univ) q (0, 1)) (Icc 0 T ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn
      (hf.continuousOn_fderivWithin hu le_rfl)
  refine hfd_cont.congr fun q hq ↦ ?_
  exact (contDiffOn_slab_space_hasDerivAt_line hf hq.1 q.2).deriv

private lemma abs_le_lpNorm_top_of_continuous_line {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_top : MemLp f ∞ (volume : Measure ℝ)) (x : ℝ) :
    |f x| ≤ lpNorm f ∞ (volume : Measure ℝ) := by
  let U : Set ℝ := {y : ℝ | lpNorm f ∞ (volume : Measure ℝ) < |f y|}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont.abs
  have hU_null : (volume : Measure ℝ) U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_le_lpNorm_exponent_top hf_top] with y hy hyU
    rw [Real.norm_eq_abs] at hy
    exact not_lt_of_ge hy hyU
  have hU_empty : U = ∅ := (hU_open.measure_eq_zero_iff (volume : Measure ℝ)).mp hU_null
  have hx_not : x ∉ U := by simp [hU_empty]
  simpa [U, not_lt] using hx_not

private lemma lpNorm_top_le_of_bound_real {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hbd : ∀ x : ℝ, |f x| ≤ A) :
    lpNorm f ∞ (volume : Measure ℝ) ≤ A := by
  have hvol : (volume : Measure ℝ) ≠ 0 := by
    intro h0
    have h1 := Real.volume_Ioo (a := (0 : ℝ)) (b := 1)
    simp [h0] at h1
  calc
    lpNorm f ∞ (volume : Measure ℝ) ≤
        lpNorm (fun _ : ℝ ↦ A) ∞ (volume : Measure ℝ) :=
      lpNorm_mono_real (memLp_top_const A) fun x ↦ by simpa [Real.norm_eq_abs] using hbd x
    _ = A := by
      rw [lpNorm_const ENNReal.top_ne_zero hvol A]
      simp [Real.norm_eq_abs, abs_of_nonneg hA]

/-- **Theorem 1.2 Whole-Line Maximum Principle (`C₀ > ‖ψ‖_{L¹(ℝ)}`, `Section 3, Step 3`)**: on
`X = ℝ`, if a classical effective-flux solution on `[0, T]` satisfies `0 ≤ ρ₀`, `0 ≤ G₀`, and
`‖ψ‖_{L¹(ℝ)} < initialRatioInf G₀ ρ₀`, then `0 ≤ ρ(t, x) ≤ ⨆ y, ρ₀ y` on `[0, T] × ℝ`. -/
theorem density_le_sup_of_isClassicalLineEffectiveSolOn_of_lpNorm_one_lt
    {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure ℝ))
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x)
    (hlt : lpNorm ψ 1 (volume : Measure ℝ) < initialRatioInf G₀ ρ₀) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x) ∧ ρ (t, x) ≤ ⨆ y : ℝ, ρ₀ y := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, _, hinit, _, hreg, ⟨L, hL_nn, hL⟩⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hρ₀_eq : ρ₀ = fun x ↦ ρ (0, x) := funext fun x ↦ (hinit x).1.symm
  have hρ₀_cont : Continuous ρ₀ := hρ₀_eq ▸ continuous_slice_of_contDiffOn hρ_cd h0
  have hρ₀_top : MemLp ρ₀ ∞ (volume : Measure ℝ) := hρ₀_eq ▸ (hreg 0 h0).2.1
  have hρ₀_bdd : BddAbove (range ρ₀) :=
    ⟨lpNorm ρ₀ ∞ (volume : Measure ℝ), fun _ ⟨x, hx⟩ ↦
      hx ▸ (le_abs_self _).trans (abs_le_lpNorm_top_of_continuous_line hρ₀_cont hρ₀_top x)⟩
  set R₀ : ℝ := ⨆ y : ℝ, ρ₀ y
  have hR₀_nn : 0 ≤ R₀ := le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0)
  set C₀ : ℝ := initialRatioInf G₀ ρ₀
  have hC₀_pos : 0 < C₀ := lt_of_le_of_lt lpNorm_nonneg hlt
  have hdu_le : ∀ s ∈ Icc 0 T, ∀ z : ℝ, |deriv (fun y ↦ u (s, y)) z| ≤ L := fun s hs z ↦ by
    have hderiv := (contDiffOn_slab_space_hasDerivAt_line hu_cd hs z).deriv ▸
      (contDiffOn_slab_space_hasDerivAt_line hu_cd hs z)
    have hslope : Tendsto (fun w ↦ |slope (fun y ↦ u (s, y)) z w|) (𝓝[≠] z)
        (𝓝 |deriv (fun y ↦ u (s, y)) z|) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).abs
    refine le_of_tendsto hslope (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun w hw ↦ ?_))
    have hw_ne : w ≠ z := hw
    rw [slope_def_field, abs_div]
    exact (div_le_div_of_nonneg_right (hL s hs w z) (abs_nonneg _)).trans_eq
      (mul_div_cancel_right₀ L (abs_ne_zero.mpr (sub_ne_zero.mpr hw_ne)))
  have hdu_cont := continuousOn_slab_space_deriv_line hT hu_cd
  set A₀ : ℝ := R₀ * Real.exp (L * T)
  have hA₀_nn : 0 ≤ A₀ := mul_nonneg hR₀_nn (Real.exp_pos _).le
  have hρ_A₀ : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤ A₀ := fun t ht x ↦ by
    obtain ⟨x₀, rfl⟩ := (bijective_alignCharFlow_of_line hsol ht).2 x
    rw [density_along_alignCharFlow_eq_mul_exp_line hsol x₀ ht]
    have hint_neg : IntervalIntegrable
        (fun s ↦ -deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s)) volume 0 t := by
      have hcont : ContinuousOn
          (fun s ↦ -deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s)) (Icc 0 T) :=
        (hdu_cont.comp (continuousOn_id.prodMk (continuousOn_alignCharFlow_of_line hsol x₀))
          fun s hs ↦ ⟨hs, mem_univ _⟩).neg
      exact (hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hneg_le : -∫ s in (0 : ℝ)..t, deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s) ≤
        L * T := by
      rw [← intervalIntegral.integral_neg]
      calc
        (∫ s in (0 : ℝ)..t, -deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s))
          ≤ ∫ _s in (0 : ℝ)..t, L :=
            intervalIntegral.integral_mono_on ht.1 hint_neg intervalIntegrable_const
              fun s hs ↦ (neg_le_abs _).trans (hdu_le s ⟨hs.1, hs.2.trans ht.2⟩ _)
        _ = t * L := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ T * L := mul_le_mul_of_nonneg_right ht.2 hL_nn
        _ = L * T := mul_comm T L
    exact mul_le_mul (le_ciSup hρ₀_bdd x₀) (Real.exp_le_exp.mpr hneg_le)
      (Real.exp_pos _).le hR₀_nn
  set r : ℝ := lpNorm ψ 1 (volume : Measure ℝ) / C₀
  have hr_nn : 0 ≤ r := div_nonneg lpNorm_nonneg hC₀_pos.le
  have hr_lt : r < 1 := (div_lt_one hC₀_pos).mpr hlt
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, ρ (t, x) ≤ max R₀ (r ^ n * A₀) := by
    intro n
    induction n with
    | zero =>
      intro t ht x; simp only [pow_zero, one_mul]
      exact (hρ_A₀ t ht x).trans (le_max_right _ _)
    | succ n ih =>
      intro t ht x
      set Aₙ : ℝ := max R₀ (r ^ n * A₀)
      have hAₙ_nn : 0 ≤ Aₙ := le_max_of_le_left hR₀_nn
      have hconv : ∀ s ∈ Icc 0 T, ∀ y : ℝ,
          MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun z ↦ ρ (s, z)) y ≤
            lpNorm ψ 1 (volume : Measure ℝ) * Aₙ := fun s hs y ↦ by
        have htop_le : lpNorm (fun z ↦ ρ (s, z)) ∞ (volume : Measure ℝ) ≤ Aₙ :=
          lpNorm_top_le_of_bound_real hAₙ_nn fun z ↦ by
            rw [abs_of_nonneg (density_nonneg_of_isClassicalLineEffectiveSolOn hsol hρ₀_nn s hs z)]
            exact ih s hs z
        exact (le_abs_self _).trans <|
          (MeasureTheory.abs_scalarConv_le_lpNorm_one_mul_lpNorm_top hψ_int (hreg s hs).2.1 y).trans
            (mul_le_mul_of_nonneg_left htop_le lpNorm_nonneg)
      have hbar := (density_le_max_div_of_conv_le_line hsol hC₀_pos
        (mul_nonneg lpNorm_nonneg hAₙ_nn) hρ₀_nn (le_ciSup hρ₀_bdd)
        (fun y hy ↦ initialRatioInf_le_div hy fun z _ ↦ hG₀_nn z) hconv).2 t ht x
      have hdiv_eq : lpNorm ψ 1 (volume : Measure ℝ) * Aₙ / C₀ = r * Aₙ := by
        dsimp only [r]; ring
      have hmul_le : r * Aₙ ≤ max R₀ (r ^ (n + 1) * A₀) := by
        dsimp only [Aₙ]
        rw [mul_max_of_nonneg _ _ hr_nn]
        refine max_le ?_ ?_
        · exact (mul_le_of_le_one_left hR₀_nn hr_lt.le).trans (le_max_left _ _)
        · rw [← mul_assoc, ← pow_succ']
          exact le_max_right _ _
      exact (le_abs_self _).trans (hbar.trans (max_le (le_max_left _ _) (hdiv_eq ▸ hmul_le)))
  intro t ht x
  refine ⟨density_nonneg_of_isClassicalLineEffectiveSolOn hsol hρ₀_nn t ht x, ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ max R₀ (r ^ n * A₀)) atTop (𝓝 R₀) := by
    have hpow : Tendsto (fun n : ℕ ↦ r ^ n * A₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const A₀
    simpa only [max_eq_left hR₀_nn] using (tendsto_const_nhds (x := R₀)).max hpow
  exact ge_of_tendsto' htend fun n ↦ hiter n t ht x

/-- Concrete non-vacuous whole-line realization of `C₀ > ‖ψ‖_{L¹(ℝ)}` satisfying
`density_le_sup_of_isClassicalLineEffectiveSolOn_of_lpNorm_one_lt`: for `ψ = 0`, the exact
self-similar Gaussian solution `ρ(t, x) = (1 + t)⁻¹ exp (-(x / (1 + t))²)`, `u(t, x) = x / (1 + t)`,
`G(t, x) = (1 + t)⁻¹` on `[0, T] × ℝ` satisfies `‖ψ‖₁ = 0 < 1 = C₀` and `0 ≤ ρ(t, x) ≤ 1`. -/
theorem lineRatioGtL1Witness_satisfies_maximum_principle {T : ℝ} (hT : 0 < T) :
    let ψ : ℝ → ℝ := fun _ ↦ 0
    let ρ₀ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
    let G₀ : ℝ → ℝ := fun _ ↦ 1
    let ρ : ℝ × ℝ → ℝ := fun q ↦ (1 + q.1)⁻¹ * Real.exp (-(q.2 / (1 + q.1)) ^ 2)
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 / (1 + q.1)
    let G : ℝ × ℝ → ℝ := fun q ↦ (1 + q.1)⁻¹
    IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G ∧
      lpNorm ψ 1 (volume : Measure ℝ) < initialRatioInf G₀ ρ₀ ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x) ∧ ρ (t, x) ≤ ⨆ y : ℝ, ρ₀ y) ∧
      (⨆ y : ℝ, ρ₀ y) = 1 := by
  intro ψ ρ₀ G₀ ρ u G
  have hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) := by
    have hinv : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (1 + q.1)⁻¹) (Icc 0 T ×ˢ univ) :=
      (contDiff_const.add contDiff_fst).contDiffOn.inv fun q hq ↦ by linarith [hq.1.1]
    have harg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ -(q.2 / (1 + q.1)) ^ 2) (Icc 0 T ×ˢ univ) :=
      ((contDiff_snd.contDiffOn.div (contDiff_const.add contDiff_fst).contDiffOn
        fun q hq ↦ by linarith [hq.1.1]).pow 2).neg
    exact hinv.mul harg.exp
  have hu_cd : ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) :=
    contDiff_snd.contDiffOn.div (contDiff_const.add contDiff_fst).contDiffOn
      fun q hq ↦ by linarith [hq.1.1]
  have hG_cd : ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ) :=
    (contDiff_const.add contDiff_fst).contDiffOn.inv fun q hq ↦ by linarith [hq.1.1]
  have hinit : ∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x := fun x ↦ by
    dsimp only [ρ, ρ₀, G, G₀]; simp
  have hpde : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x) (Icc 0 T) t ∧
      HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ u (t, y) * G (t, y)) x) (Icc 0 T) t ∧
      deriv (fun y ↦ u (t, y)) x =
        G (t, x) - MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y)) x := by
    intro t ht x
    have ha : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hd_inv : HasDerivAt (fun τ : ℝ ↦ (1 + τ)⁻¹) (-(1 : ℝ) / (1 + t) ^ 2) t :=
      (((hasDerivAt_id t).const_add (1 : ℝ)).fun_inv ha).congr_deriv (by simp)
    have hd_exp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(x / (1 + τ)) ^ 2))
        (Real.exp (-(x / (1 + t)) ^ 2) * (2 * x ^ 2 / (1 + t) ^ 3)) t := by
      have hdiv : HasDerivAt (fun τ : ℝ ↦ x / (1 + τ)) (-x / (1 + t) ^ 2) t :=
        ((hasDerivAt_const t x).fun_div ((hasDerivAt_id t).const_add (1 : ℝ)) ha).congr_deriv
          (by simp)
      have harg : HasDerivAt (fun τ : ℝ ↦ -(x / (1 + τ)) ^ 2) (2 * x ^ 2 / (1 + t) ^ 3) t := by
        refine ((hdiv.fun_pow 2).fun_neg).congr_deriv ?_
        simp only [div_eq_mul_inv, ← inv_pow]; push_cast; ring
      exact harg.exp
    have hρ_t : HasDerivAt (fun τ ↦ ρ (τ, x))
        ((-1 / (1 + t) ^ 2 + 2 * x ^ 2 / (1 + t) ^ 4) * Real.exp (-(x / (1 + t)) ^ 2)) t := by
      refine (hd_inv.fun_mul hd_exp).congr_deriv ?_
      simp only [div_eq_mul_inv, ← inv_pow]; ring
    have hρu_x : HasDerivAt (fun y ↦ ρ (t, y) * u (t, y))
        ((1 / (1 + t) ^ 2 - 2 * x ^ 2 / (1 + t) ^ 4) * Real.exp (-(x / (1 + t)) ^ 2)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y / (1 + t)) (1 / (1 + t)) x :=
        (hasDerivAt_id x).div_const (1 + t)
      have harg := ((hlin.fun_pow 2).fun_neg).exp
      have hprod1 : HasDerivAt (fun y : ℝ ↦ (1 + t)⁻¹ * Real.exp (-(y / (1 + t)) ^ 2))
          ((1 + t)⁻¹ * (Real.exp (-(x / (1 + t)) ^ 2) * (-2 * x / (1 + t) ^ 2))) x := by
        refine (harg.const_mul (1 + t)⁻¹).congr_deriv ?_
        simp only [div_eq_mul_inv, ← inv_pow]; push_cast; ring
      refine (hprod1.fun_mul hlin).congr_deriv ?_
      simp only [div_eq_mul_inv, ← inv_pow]; ring
    have huG_x : HasDerivAt (fun y ↦ u (t, y) * G (t, y)) ((1 + t) ^ 2)⁻¹ x := by
      refine (((hasDerivAt_id x).div_const (1 + t)).mul_const (1 + t)⁻¹).congr_deriv ?_
      rw [one_div, ← mul_inv, ← sq]
    have hu_x : HasDerivAt (fun y ↦ u (t, y)) (1 + t)⁻¹ x := by
      simpa [u, one_div] using (hasDerivAt_id x).div_const (1 + t)
    refine ⟨?_, ?_, ?_⟩
    · rw [hρu_x.deriv]
      exact (hρ_t.congr_deriv (by ring)).hasDerivWithinAt
    · rw [huG_x.deriv]
      exact (hd_inv.congr_deriv (by ring)).hasDerivWithinAt
    · rw [hu_x.deriv]
      change (1 + t)⁻¹ = (1 + t)⁻¹ - MeasureTheory.scalarConv (volume : Measure ℝ) 0 _ x
      rw [MeasureTheory.scalarConv_zero_left, Pi.zero_apply, sub_zero]
  have hreg : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ ρ (t, x)) volume ∧
      MemLp (fun x ↦ ρ (t, x)) ∞ volume ∧ MemLp (fun x ↦ G (t, x)) ∞ volume := by
    intro t ht
    have ha_pos : 0 < 1 + t := by linarith [ht.1]
    have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-(x / (1 + t)) ^ 2)) volume := by
      have hb : 0 < (1 + t)⁻¹ ^ 2 := by positivity
      have heq : (fun x : ℝ ↦ Real.exp (-(x / (1 + t)) ^ 2)) =
          fun x : ℝ ↦ Real.exp (-((1 + t)⁻¹ ^ 2) * x ^ 2) := by
        ext x; congr 1; ring
      rw [heq]; exact integrable_exp_neg_mul_sq hb
    have hρ_cont_t : Continuous (fun x : ℝ ↦ ρ (t, x)) := by
      dsimp only [ρ]; fun_prop
    refine ⟨hint_exp.const_mul (1 + t)⁻¹,
      memLp_top_of_bound hρ_cont_t.aestronglyMeasurable (1 + t)⁻¹
        (Eventually.of_forall fun x ↦ ?_),
      (memLp_top_const (1 + t)⁻¹ : MemLp _ ∞ volume)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ha_pos.le) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr ha_pos.le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hlip : ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y| := by
    refine ⟨1, zero_le_one, fun t ht x y ↦ ?_⟩
    have ha_ge : 1 ≤ 1 + t := by linarith [ht.1]
    dsimp only [u]; rw [one_mul, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < 1 + t)]
    exact div_le_self (abs_nonneg _) ha_ge
  have hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G :=
    isClassicalLineEffectiveSolOn_iff.mpr ⟨hT, hρ_cd, hu_cd, hG_cd, hinit, hpde, hreg, hlip⟩
  have hC₀_eq : initialRatioInf G₀ ρ₀ = 1 := by
    rw [initialRatioInf_eq_ciInf_of_pos fun x ↦ Real.exp_pos _]
    refine le_antisymm ?_ (le_ciInf fun x ↦ ?_)
    · exact ciInf_le ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ by
        dsimp only [G₀, ρ₀]; rw [one_div, ← Real.exp_neg, neg_neg, Real.one_le_exp_iff]
        exact sq_nonneg x⟩ 0 |>.trans_eq (by simp [G₀])
    · dsimp only [G₀, ρ₀]; rw [one_div, ← Real.exp_neg, neg_neg, Real.one_le_exp_iff]
      exact sq_nonneg x
  have hψ_lp : lpNorm ψ 1 (volume : Measure ℝ) = 0 := by simp [ψ]
  have hlt : lpNorm ψ 1 (volume : Measure ℝ) < initialRatioInf G₀ ρ₀ := by
    rw [hψ_lp, hC₀_eq]; exact zero_lt_one
  have hsup_eq : (⨆ y : ℝ, ρ₀ y) = 1 := by
    refine le_antisymm (ciSup_le fun y ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg y))) ?_
    exact le_ciSup_of_le ⟨1, fun _ ⟨y, hy⟩ ↦
      hy ▸ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg y))⟩ 0 (by simp [ρ₀])
  exact ⟨hsol, hlt, density_le_sup_of_isClassicalLineEffectiveSolOn_of_lpNorm_one_lt
    hsol (integrable_zero _ _ _) (fun x ↦ (Real.exp_pos _).le) (fun _ ↦ zero_le_one) hlt,
    hsup_eq⟩

/-- Bounded-kernel recovery (`Remark 1.3`, CCTT16 regime): when `ψ ∈ L^∞(𝕋)`,
`G(t, x) ≤ max (⨆ y, G₀ y) (M * ‖ψ‖_{L^∞(𝕋)})` on `[0, T] × ℝ`. -/
theorem flux_le_max_of_memLp_top
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hψ_top : MemLp ψ ∞ (volume : Measure UnitAddCircle))
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, G (t, x) ≤
      max (⨆ y : ℝ, G₀ y)
        ((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
          lpNorm ψ ∞ (volume : Measure UnitAddCircle)) := by
  intro t ht x
  have hle := flux_le_max_fluxGamma_of_isClassicalPeriodicEffectiveSolOn
    hsol hψ_int hψ_nn hρ₀_nn hG₀_pos t ht x
  rwa [fluxGamma_of_memLp_top hψ_top] at hle

/-- **Theorem 1.2 Global A Priori Bounds** (``, ``) for global smooth
`1`-periodic effective-flux solutions on `[0, +∞) × ℝ`. -/
theorem apriori_bounds_of_isGlobalSmoothPeriodicEffectiveSol
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x) :
    ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
      0 ≤ ρ (t, x) ∧
      ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
        (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
          (initialRatioInf G₀ ρ₀)) ∧
      0 ≤ G (t, x) ∧
      G (t, x) ≤ max (⨆ y : ℝ, G₀ y)
        (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
          (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
            (initialRatioInf G₀ ρ₀))) := fun t ht x ↦
  apriori_bounds_of_isClassicalPeriodicEffectiveSolOn
    (hsol.isClassicalPeriodicEffectiveSolOn (T := max t 1) (lt_max_of_lt_right zero_lt_one))
    hψ_int hψ_nn hρ₀_nn hG₀_pos t ⟨ht, le_max_left t 1⟩ x

/-- **Theorem 1.2 Global A Priori Bounds** (``, ``) for global smooth
`1`-periodic velocity solutions `(ρ, u)` on `[0, +∞) × ℝ` with `G = u_x + ψ * ρ`. -/
theorem apriori_bounds_of_isGlobalSmoothPeriodicAlignmentSol
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    (hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x) :
    ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
      0 ≤ ρ (t, x) ∧
      ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
        (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
          (initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀)) ∧
      0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
      torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
        max (⨆ y : ℝ, torusEffectiveFlux ψ ρ₀ u₀ y)
          (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
            (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
              (initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀))) :=
  apriori_bounds_of_isGlobalSmoothPeriodicEffectiveSol
    (hsol.isGlobalSmoothPeriodicEffectiveSol hψ_int) hψ_int hψ_nn hρ₀_nn hG₀_pos

private lemma continuous_slice_of_contDiffOn_aux {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun x : ℝ ↦ f (t, x)) :=
  hf_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

private lemma continuousOn_ciSup_abs_periodic {T : ℝ} {f : ℝ × ℝ → ℝ}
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
        (continuous_slice_of_contDiffOn_aux hf_cont hs₂).abs ((hf_per s₂ hs₂).comp abs)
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

/-- **Uniform Beale–Kato–Majda Continuation Bound** (`eq. (2.1)` ``): for any `T > 0`
and initial data `(ρ₀, u₀)` with `0 < ⨅ x, torusEffectiveFlux ψ ρ₀ u₀ x`, every smooth
`1`-periodic Euler-alignment solution on `[0, T₁]` (`0 < T₁ ≤ T`) satisfies
`∫_0^{T₁} (‖ρ(t)‖_∞ + ‖G(t)‖_∞) dt ≤ T * (max (⨆ y, ρ₀ y) β + max (⨆ y, G₀ y) γ)`. -/
theorem hasUniformSmoothAlignmentBKMBound_of_flux_pos
    {ψ : UnitAddCircle → ℝ} (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {ρ₀ u₀ : ℝ → ℝ} (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    (hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x) {T : ℝ} :
    HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T
      (T * (max (⨆ y : ℝ, ρ₀ y)
          (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
            (initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀)) +
        max (⨆ y : ℝ, torusEffectiveFlux ψ ρ₀ u₀ y)
          (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
            (densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
              (initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀))))) := by
  rw [hasUniformSmoothAlignmentBKMBound_iff]
  intro T₁ hT₁ ρ u hsol
  have heff_smooth := hsol.isSmoothPeriodicEffectiveSolOn hψ_int
  have heff := heff_smooth.isClassicalPeriodicEffectiveSolOn
  let G : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp heff with
    ⟨_, hρ_cd, _, hG_cd, hper, _, _⟩
  let β₀ : ℝ := densityBeta volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
    (initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀)
  let Bρ : ℝ := max (⨆ y : ℝ, ρ₀ y) β₀
  let BG : ℝ := max (⨆ y : ℝ, torusEffectiveFlux ψ ρ₀ u₀ y)
    (fluxGamma volume ψ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y) β₀)
  have hbnds_raw := apriori_bounds_of_isClassicalPeriodicEffectiveSolOn
    heff hψ_int hψ_nn hρ₀_nn hG₀_pos
  have hbnds : ∀ t ∈ Icc 0 T₁, ∀ x : ℝ,
      0 ≤ ρ (t, x) ∧ ρ (t, x) ≤ Bρ ∧ 0 ≤ G (t, x) ∧ G (t, x) ≤ BG := by
    dsimp only [Bρ, BG, β₀, G]; exact hbnds_raw
  have hBρ_nn : 0 ≤ Bρ := (hbnds 0 (left_mem_Icc.mpr hT₁.1.le) 0).1.trans
    (hbnds 0 (left_mem_Icc.mpr hT₁.1.le) 0).2.1
  have hBG_le0 : G (0, 0) ≤ BG := (hbnds 0 (left_mem_Icc.mpr hT₁.1.le) 0).2.2.2
  have hBG_nn : 0 ≤ BG := (hbnds 0 (left_mem_Icc.mpr hT₁.1.le) 0).2.2.1.trans hBG_le0
  have hcont_ρ : ContinuousOn (fun t : ℝ ↦ ⨆ x : ℝ, |ρ (t, x)|) (Icc 0 T₁) :=
    continuousOn_ciSup_abs_periodic hρ_cd.continuousOn fun t ht ↦ (hper t ht).1
  have hcont_G : ContinuousOn (fun t : ℝ ↦ ⨆ x : ℝ, |G (t, x)|) (Icc 0 T₁) :=
    continuousOn_ciSup_abs_periodic hG_cd.continuousOn fun t ht ↦ (hper t ht).2.2
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|)) volume 0 T₁ :=
    (hcont_ρ.add hcont_G).intervalIntegrable_of_Icc hT₁.1.le
  have hpt_le : ∀ t ∈ Icc 0 T₁,
      (⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|) ≤ Bρ + BG := fun t ht ↦ by
    have h1 : (⨆ x : ℝ, |ρ (t, x)|) ≤ Bρ := ciSup_le fun x ↦ by
      rw [abs_of_nonneg (hbnds t ht x).1]; exact (hbnds t ht x).2.1
    have h2 : (⨆ x : ℝ, |G (t, x)|) ≤ BG := ciSup_le fun x ↦ by
      rw [abs_of_nonneg (hbnds t ht x).2.2.1]
      exact (hbnds t ht x).2.2.2
    exact add_le_add h1 h2
  have hcalc : (∫ t in (0 : ℝ)..T₁, ((⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|))) ≤
      T * (Bρ + BG) := by
    calc
      (∫ t in (0 : ℝ)..T₁, ((⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|))) ≤
          ∫ _t in (0 : ℝ)..T₁, (Bρ + BG) :=
        intervalIntegral.integral_mono_on hT₁.1.le hint_lhs intervalIntegrable_const hpt_le
      _ = T₁ * (Bρ + BG) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ T * (Bρ + BG) := mul_le_mul_of_nonneg_right hT₁.2 (add_nonneg hBρ_nn hBG_nn)
  dsimp only [Bρ, BG, β₀] at hcalc
  exact hcalc

end TheoremOnePointTwoBounds

end Papers.arxiv_2110_10314
