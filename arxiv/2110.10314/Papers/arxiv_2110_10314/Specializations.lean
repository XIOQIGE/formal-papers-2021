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
public import Papers.arxiv_2110_10314.FractionalKernel
public import Papers.arxiv_2110_10314.GlobalExistence
public import Papers.arxiv_2110_10314.LevelSetOpt

import PaperLib.Analysis.PDE.EulerAlignment.Characteristics
import PaperLib.Analysis.PDE.EulerAlignment.Conservation
import PaperLib.Analysis.PDE.EulerAlignment.RiccatiBarriers
import PaperLib.Analysis.PDE.EulerAlignment.Uniqueness
import PaperLib.Analysis.PDE.EulerAlignment.WellPosednessPillar
import Papers.arxiv_2110_10314.AprioriBounds
import Papers.arxiv_2110_10314.TanReview

/-!
# CCTT16 Borderline Recovery, Fractional-Kernel Global Existence, and Non-Vacuity

Remark 1.3 borderline recovery for bounded kernels, Section 4 global-in-time existence
specializations for `fractionalTorusKernel α`, and concrete non-vacuity checks
(`arXiv:2110.10314v1`):

* Remark 1.3 (`CCTT16`): borderline `0 ≤ inf_x G₀(x)` global existence for `ψ ∈ L¹(𝕋) ∩ L^∞(𝕋)`.
* Section 4 (``): Case 1 periodic impossibility
  (`not_exists_fractionalTorusKernel_case1_sol`), Case 2 (`C₀ ≤ 2^α / (1 - α)`), and `α = 1 / 2`
  global existence specializations for `fractionalTorusKernel α`.
* Concrete non-vacuity checks verifying joint satisfiability of Theorem 1.1, Theorem 1.2, and
  Section 4 on non-constant smooth `1`-periodic initial data.

## Main declarations

* `Papers.arxiv_2110_10314.cctt16_hasUniformSmoothAlignmentBKMBound`,
  `Papers.arxiv_2110_10314.cctt16_global_smooth_periodic_sol_of_flux_nonneg`,
  `Papers.arxiv_2110_10314.cctt16_global_smooth_periodic_effective_sol_of_compatible`
* `Papers.arxiv_2110_10314.not_exists_fractionalTorusKernel_case1_sol`,
  `Papers.arxiv_2110_10314.theorem1_2_fractionalTorusKernel_case2`,
  `Papers.arxiv_2110_10314.theorem1_2_fractionalTorusKernel_half`
* `Papers.arxiv_2110_10314.plateauCounterexample_satisfies_theorem1_2_and_tan20`,
  `Papers.arxiv_2110_10314.fractionalHalfWitness_satisfies_case2`

## Source correspondence

* `main.tex` (`arXiv:2110.10314v1`):
  * Remark 1.3 (lines 212–219, `\cite{CCTT16}`): `cctt16_*`.
  * Section 4 (``, lines 573–650):
    `not_exists_fractionalTorusKernel_case1_sol`, `theorem1_2_fractionalTorusKernel_*`.

## Formalization notes

* Section 4 Case 1 (`arXiv:2110.10314v1`, lines 588–591) states `C₀ > 2^α / (1 - α)` on `X = 𝕋`,
  which cannot occur for periodic PDE data with `0 ≤ ρ₀` and `0 ≤ G₀`
  (`not_exists_fractionalTorusKernel_case1_sol`, see `README.md` `## Formalization Notes` §2).
-/

public section

namespace Papers.arxiv_2110_10314

open Filter Function MeasureTheory PDE.EulerAlignment Set
open scoped ContDiff ENNReal Topology

/-! ### Part 1. Remark 1.3: Borderline CCTT16 Recovery for `ψ ∈ L^∞` (`0 ≤ inf G₀`) -/

section RemarkOnePointThreeCCTT16

private lemma continuous_slice_of_contDiffOn_sp {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun x : ℝ ↦ f (t, x)) :=
  hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

private lemma continuousOn_ciSup_abs_periodic_sp {T : ℝ} {f : ℝ × ℝ → ℝ}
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

/-- **Remark 1.3 Uniform BKM Bound (`CCTT16`)**: for any bounded kernel `ψ ∈ L¹(𝕋) ∩ L^∞(𝕋)` and
smooth `1`-periodic `(ρ₀, u₀)` with `0 ≤ ρ₀` and borderline nonnegative flux `0 ≤ G₀`, every smooth
solution on `[0, T₁]` (`T₁ ∈ (0, T]`) satisfies the uniform BKM bound
`T * (exp (M ‖ψ‖_∞ T) ‖ρ₀‖_∞ + max ‖G₀‖_∞ (M ‖ψ‖_∞))`. -/
theorem cctt16_hasUniformSmoothAlignmentBKMBound {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_top : MemLp ψ ∞ (volume : Measure UnitAddCircle))
    {ρ₀ u₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_nn : ∀ x : ℝ, 0 ≤ torusEffectiveFlux ψ ρ₀ u₀ x)
    {T : ℝ} :
    let M : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y
    let γ : ℝ := M * lpNorm ψ ∞ (volume : Measure UnitAddCircle)
    let Bρ : ℝ := Real.exp (γ * T) * ⨆ y : ℝ, ρ₀ y
    let BG : ℝ := max (⨆ y : ℝ, torusEffectiveFlux ψ ρ₀ u₀ y) γ
    HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T (T * (Bρ + BG)) := by
  intro M γ Bρ BG
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hρ₀_nn y
  have hγ_nn : 0 ≤ γ := mul_nonneg hM_nn lpNorm_nonneg
  have hρ₀_bdd : BddAbove (range ρ₀) :=
    bddAbove_range_of_continuous_periodic hρ₀_smooth.continuous hρ₀_per
  have hR₀_nn : 0 ≤ ⨆ y : ℝ, ρ₀ y := le_ciSup_of_le hρ₀_bdd 0 (hρ₀_nn 0)
  have hG₀_cont : Continuous (torusEffectiveFlux ψ ρ₀ u₀) := by
    rw [torusEffectiveFlux_def]
    exact (hu₀_smooth.of_le (by simp)).continuous_deriv_one.add
      (continuous_torusConv hψ_int hρ₀_smooth.continuous hρ₀_per)
  have hG₀_bdd : BddAbove (range (torusEffectiveFlux ψ ρ₀ u₀)) :=
    bddAbove_range_of_continuous_periodic hG₀_cont (periodic_torusEffectiveFlux ψ hρ₀_per hu₀_per)
  have hBρ_nn : 0 ≤ Bρ := mul_nonneg (Real.exp_pos _).le hR₀_nn
  have hBG_nn : 0 ≤ BG := le_max_of_le_right hγ_nn
  rw [hasUniformSmoothAlignmentBKMBound_iff]
  intro T₁ hT₁ ρ u hsol
  have heff := (hsol.isSmoothPeriodicEffectiveSolOn hψ_int).isClassicalPeriodicEffectiveSolOn
  let G : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp heff with ⟨_, hρ_cd, _, hG_cd, hper, _, _⟩
  have hconv : ∀ t ∈ Icc 0 T₁, ∀ x : ℝ, torusConv ψ (fun y ↦ ρ (t, y)) x ≤ γ := fun t ht x ↦ by
    have hle := torusConv_le_lpNorm_top_mul_mass hψ_top
      (continuous_slice_of_contDiffOn_sp hρ_cd ht) (hper t ht).1
      (density_nonneg_of_isClassicalPeriodicEffectiveSolOn heff hρ₀_nn t ht)
      (periodicMass_const_of_isClassicalPeriodicEffectiveSolOn heff ht) x
    simpa only [γ, mul_comm] using hle
  have hρ_exp := density_le_mul_exp_of_conv_le_periodic heff hρ₀_nn (le_ciSup hρ₀_bdd) hG₀_nn hconv
  have hG_bd := flux_le_max_of_memLp_top_of_flux_nonneg hψ_top heff hρ₀_nn hG₀_nn
  have hcont_ρ : ContinuousOn (fun t : ℝ ↦ ⨆ x : ℝ, |ρ (t, x)|) (Icc 0 T₁) :=
    continuousOn_ciSup_abs_periodic_sp hρ_cd.continuousOn fun t ht ↦ (hper t ht).1
  have hcont_G : ContinuousOn (fun t : ℝ ↦ ⨆ x : ℝ, |G (t, x)|) (Icc 0 T₁) :=
    continuousOn_ciSup_abs_periodic_sp hG_cd.continuousOn fun t ht ↦ (hper t ht).2.2
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|)) volume 0 T₁ :=
    (hcont_ρ.add hcont_G).intervalIntegrable_of_Icc hT₁.1.le
  have hpt_le : ∀ t ∈ Icc 0 T₁,
      (⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|) ≤ Bρ + BG := fun t ht ↦ by
    have h1 : (⨆ x : ℝ, |ρ (t, x)|) ≤ Bρ := ciSup_le fun x ↦ by
      have hexp_le : Real.exp (γ * t) * (⨆ y : ℝ, ρ₀ y) ≤ Bρ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (ht.2.trans hT₁.2) hγ_nn)) hR₀_nn
      exact (hρ_exp t ht x).trans hexp_le
    have h2 : (⨆ x : ℝ, |G (t, x)|) ≤ BG := ciSup_le fun x ↦ by
      rw [abs_of_nonneg (hG_bd t ht x).1]
      exact (hG_bd t ht x).2
    exact add_le_add h1 h2
  calc
    (∫ t in (0 : ℝ)..T₁, ((⨆ x : ℝ, |ρ (t, x)|) + (⨆ x : ℝ, |G (t, x)|)))
      ≤ ∫ _t in (0 : ℝ)..T₁, (Bρ + BG) :=
          intervalIntegral.integral_mono_on hT₁.1.le hint_lhs intervalIntegrable_const hpt_le
    _ = T₁ * (Bρ + BG) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ T * (Bρ + BG) := mul_le_mul_of_nonneg_right hT₁.2 (add_nonneg hBρ_nn hBG_nn)

/-- **Remark 1.3** (`\cite{CCTT16}`, borderline `0 ≤ inf_x G₀(x)` velocity formulation): for any
nonnegative bounded kernel `ψ ∈ L¹(𝕋) ∩ L^∞(𝕋)` and smooth `1`-periodic `(ρ₀, u₀)` with
`0 ≤ ρ₀` and `0 ≤ torusEffectiveFlux ψ ρ₀ u₀` everywhere, there exists a unique global smooth
`1`-periodic solution `(ρ, u)` on `[0, +∞) × ℝ` with `0 ≤ G(t, x) ≤ max (⨆ y, G₀ y) (M ‖ψ‖_∞)`
and `ρ(t, x) ≤ exp (M ‖ψ‖_∞ t) ⨆ y, ρ₀ y`. -/
theorem cctt16_global_smooth_periodic_sol_of_flux_nonneg {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hψ_top : MemLp ψ ∞ (volume : Measure UnitAddCircle))
    {ρ₀ u₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_nn : ∀ x : ℝ, 0 ≤ torusEffectiveFlux ψ ρ₀ u₀ x) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u ∧
      (∀ ρ' u' : ℝ × ℝ → ℝ, IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ' u' →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, ρ' (t, x) = ρ (t, x) ∧ u' (t, x) = u (t, x)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧
        ρ (t, x) ≤ Real.exp (((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
          lpNorm ψ ∞ (volume : Measure UnitAddCircle)) * t) * (⨆ y : ℝ, ρ₀ y) ∧
        0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
        torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
          max (⨆ y : ℝ, torusEffectiveFlux ψ ρ₀ u₀ y)
            ((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
              lpNorm ψ ∞ (volume : Measure UnitAddCircle))) := by
  obtain ⟨ρ, u, hsol⟩ := exists_isGlobalSmoothPeriodicAlignmentSol_of_hasUniformBKMBound
    hψ_int hψ_nn hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn
    fun T _ ↦ ⟨_, cctt16_hasUniformSmoothAlignmentBKMBound hψ_int hψ_top hρ₀_smooth hu₀_smooth
      hρ₀_per hu₀_per hρ₀_nn hG₀_nn⟩
  have hρ₀_bdd : BddAbove (range ρ₀) :=
    bddAbove_range_of_continuous_periodic hρ₀_smooth.continuous hρ₀_per
  refine ⟨ρ, u, hsol, fun ρ' u' hsol' t ht x ↦ hsol'.eq_on_Ici hψ_int hsol ht x, fun t ht x ↦ ?_⟩
  have heff := (hsol.isGlobalSmoothPeriodicEffectiveSol hψ_int).isClassicalPeriodicEffectiveSolOn
    (T := max t 1) (lt_max_of_lt_right zero_lt_one)
  have ht_icc : t ∈ Icc 0 (max t 1) := ⟨ht, le_max_left t 1⟩
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp heff with ⟨_, hρ_cd, _, _, hper, _, _⟩
  set M : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y
  set γ : ℝ := M * lpNorm ψ ∞ (volume : Measure UnitAddCircle)
  have hconv : ∀ s ∈ Icc 0 (max t 1), ∀ y : ℝ, torusConv ψ (fun z ↦ ρ (s, z)) y ≤ γ :=
    fun s hs y ↦ by
      have hle := torusConv_le_lpNorm_top_mul_mass hψ_top
        (continuous_slice_of_contDiffOn_sp hρ_cd hs) (hper s hs).1
        (density_nonneg_of_isClassicalPeriodicEffectiveSolOn heff hρ₀_nn s hs)
        (periodicMass_const_of_isClassicalPeriodicEffectiveSolOn heff hs) y
      simpa only [γ, mul_comm] using hle
  have hρ_nn := density_nonneg_of_isClassicalPeriodicEffectiveSolOn heff hρ₀_nn t ht_icc x
  have hρ_exp := (le_abs_self _).trans
    (density_le_mul_exp_of_conv_le_periodic heff hρ₀_nn (le_ciSup hρ₀_bdd) hG₀_nn hconv t ht_icc x)
  have hG_bd := flux_le_max_of_memLp_top_of_flux_nonneg hψ_top heff hρ₀_nn hG₀_nn t ht_icc x
  exact ⟨hρ_nn, hρ_exp, hG_bd⟩

/-- **Remark 1.3** (`\cite{CCTT16}`, effective-flux `(ρ₀, G₀)` formulation): compatible smooth
`1`-periodic data `(ρ₀, G₀)` with `0 ≤ ρ₀` and borderline `0 ≤ G₀` launch a global smooth
`1`-periodic effective-flux solution for bounded kernels `ψ ∈ L¹(𝕋) ∩ L^∞(𝕋)`. -/
theorem cctt16_global_smooth_periodic_effective_sol_of_compatible {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hψ_top : MemLp ψ ∞ (volume : Measure UnitAddCircle))
    {ρ₀ G₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hG₀_smooth : ContDiff ℝ ∞ G₀)
    (hρ₀_per : Periodic ρ₀ 1) (hG₀_per : Periodic G₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x)
    (hcompat : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) =
      (∫ z : UnitAddCircle, ψ z) * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u
        (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧
        ρ (t, x) ≤ Real.exp (((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
          lpNorm ψ ∞ (volume : Measure UnitAddCircle)) * t) * (⨆ y : ℝ, ρ₀ y) ∧
        0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
        torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
          max (⨆ y : ℝ, G₀ y)
            ((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
              lpNorm ψ ∞ (volume : Measure UnitAddCircle))) := by
  let u₀ := recoveredInitialVelocity ψ ρ₀ G₀
  obtain ⟨hu₀_smooth, hu₀_per, hu₀_flux⟩ :=
    recoveredInitialVelocity_spec hψ_int hρ₀_smooth hG₀_smooth hρ₀_per hG₀_per hcompat
  have hG₀_nn' : ∀ x : ℝ, 0 ≤ torusEffectiveFlux ψ ρ₀ u₀ x := by
    dsimp only [u₀]; rwa [hu₀_flux]
  obtain ⟨ρ, u, hsol, _, hbnds⟩ := cctt16_global_smooth_periodic_sol_of_flux_nonneg hψ_int hψ_nn
    hψ_top hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hG₀_nn'
  have heff := hsol.isGlobalSmoothPeriodicEffectiveSol hψ_int
  have heff' : IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u
      (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) := by
    rwa [hu₀_flux] at heff
  have hbnds' : ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
      0 ≤ ρ (t, x) ∧
      ρ (t, x) ≤ Real.exp (((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
        lpNorm ψ ∞ (volume : Measure UnitAddCircle)) * t) * (⨆ y : ℝ, ρ₀ y) ∧
      0 ≤ torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
      torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
        max (⨆ y : ℝ, G₀ y)
          ((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
            lpNorm ψ ∞ (volume : Measure UnitAddCircle)) := by
    rwa [hu₀_flux] at hbnds
  exact ⟨ρ, u, heff', hbnds'⟩

end RemarkOnePointThreeCCTT16

/-! ### Part 2. Section 4 Fractional-Kernel Global Existence Specializations (``) -/

section FractionalGlobalExistence

/-- **Section 4, Case 1 Periodic Impossibility** (``, lines 588–591): on
`UnitAddCircle`, for `ψ(x) = |x|^{-α}` (`α < 1`), no global smooth `1`-periodic solution `(ρ, u)`
with `0 ≤ ρ₀` and `0 ≤ torusEffectiveFlux ψ ρ₀ u₀` can satisfy
`2 ^ α / (1 - α) < initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀` (since `‖ψ‖₁ = 2^α / (1-α)`;
under standard Lean axioms). -/
theorem not_exists_fractionalTorusKernel_case1_sol {α : ℝ} (hα₁ : α < 1) :
    ¬ ∃ (ρ₀ u₀ : ℝ → ℝ) (ρ u : ℝ × ℝ → ℝ),
      IsGlobalSmoothPeriodicAlignmentSol (fractionalTorusKernel α) ρ₀ u₀ ρ u ∧
      (∀ x : ℝ, 0 ≤ ρ₀ x) ∧
      (∀ x : ℝ, 0 ≤ torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀ x) ∧
      (2 : ℝ) ^ α / (1 - α) <
        initialRatioInf (torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀) ρ₀ := by
  have hψ_int := integrable_fractionalTorusKernel hα₁
  have hψ_nn : 0 ≤ᵐ[volume] fractionalTorusKernel α :=
    Filter.Eventually.of_forall (fractionalTorusKernel_nonneg α)
  simpa only [← lpNorm_one_fractionalTorusKernel hα₁] using
    not_exists_globalSmoothPeriodicAlignmentSol_with_lpNorm_one_lt hψ_int hψ_nn

/-- **Section 4, Case 2** (``, lines 592–622): for `ψ(x) = |x|^{-α}` (`0 < α < 1`)
on `UnitAddCircle`, when `C₀ ≤ 2 ^ α / (1 - α)`, global smooth `(ρ, u)` exists, is unique, and
obeys the closed-form optimal density bound
`ρ(t, x) ≤ max (⨆ y, ρ₀ y) (fractionalOptBeta α M C₀)`. -/
theorem theorem1_2_fractionalTorusKernel_case2 {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ρ₀ u₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    (hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀ x)
    (hC₀_le : initialRatioInf (torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀) ρ₀ ≤
      (2 : ℝ) ^ α / (1 - α)) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol (fractionalTorusKernel α) ρ₀ u₀ ρ u ∧
      (∀ ρ' u' : ℝ × ℝ → ℝ,
        IsGlobalSmoothPeriodicAlignmentSol (fractionalTorusKernel α) ρ₀ u₀ ρ' u' →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, ρ' (t, x) = ρ (t, x) ∧ u' (t, x) = u (t, x)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧
        ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
          (fractionalOptBeta α (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
            (initialRatioInf (torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀) ρ₀)) ∧
        0 ≤ torusEffectiveFlux (fractionalTorusKernel α) (fun y ↦ ρ (t, y))
          (fun y ↦ u (t, y)) x ∧
        torusEffectiveFlux (fractionalTorusKernel α) (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
          max (⨆ y : ℝ, torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀ y)
            ((2 : ℝ) ^ α / (1 - α) * max (⨆ y : ℝ, ρ₀ y)
              (fractionalOptBeta α (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
                (initialRatioInf (torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀) ρ₀)))) := by
  have hψ_int := integrable_fractionalTorusKernel hα₁
  have hψ_nn : 0 ≤ᵐ[volume] fractionalTorusKernel α :=
    Filter.Eventually.of_forall (fractionalTorusKernel_nonneg α)
  obtain ⟨ρ, u, hsol, huniq, hbnds⟩ := theorem1_2_global_smooth_periodic_sol hψ_int hψ_nn
    hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hG₀_pos
  have hM_nn : 0 ≤ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y :=
    intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hρ₀_nn y
  have hpos_data := exists_pos_density_and_initialRatioInf_pos_of_flux_pos hψ_int hψ_nn
    hρ₀_smooth.continuous hρ₀_per hρ₀_nn (hu₀_smooth.of_le (by simp)) hu₀_per hG₀_pos
  have hC₀_pos : 0 < initialRatioInf (torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀) ρ₀ :=
    hpos_data.2.2.1
  have hβ := densityBeta_fractionalTorusKernel_of_le hα₀ hα₁ hM_nn hC₀_pos hC₀_le
  have hγ : fluxGamma (volume : Measure UnitAddCircle) (fractionalTorusKernel α)
      (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) (⨆ y : ℝ, ρ₀ y)
      (fractionalOptBeta α (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
        (initialRatioInf (torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀) ρ₀)) =
      (2 : ℝ) ^ α / (1 - α) * max (⨆ y : ℝ, ρ₀ y)
        (fractionalOptBeta α (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y)
          (initialRatioInf (torusEffectiveFlux (fractionalTorusKernel α) ρ₀ u₀) ρ₀)) := by
    rw [fluxGamma_of_not_memLp_top (not_memLp_top_fractionalTorusKernel hα₀),
      lpNorm_one_fractionalTorusKernel hα₁]
  refine ⟨ρ, u, hsol, huniq, fun t ht x ↦ ?_⟩
  have htx := hbnds t ht x
  rw [hβ] at htx
  rw [hγ] at htx
  exact htx

/-- **Section 4, Half-Power Specialization** (`α = 1 / 2`, `main.tex` eq. (4.3), lines 646–649):
when `C₀ ≤ 2 ^ (1 / 2) / (1 - 1 / 2)`, global smooth `(ρ, u)` exists, is unique, and satisfies
`ρ(t, x) ≤ max (⨆ y, ρ₀ y) (16 * M / C₀ ^ 2)`. -/
theorem theorem1_2_fractionalTorusKernel_half {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    (hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux (fractionalTorusKernel (1 / 2)) ρ₀ u₀ x)
    (hC₀_le : initialRatioInf (torusEffectiveFlux (fractionalTorusKernel (1 / 2)) ρ₀ u₀) ρ₀ ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) / (1 - 1 / 2)) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol (fractionalTorusKernel (1 / 2)) ρ₀ u₀ ρ u ∧
      (∀ ρ' u' : ℝ × ℝ → ℝ,
        IsGlobalSmoothPeriodicAlignmentSol (fractionalTorusKernel (1 / 2)) ρ₀ u₀ ρ' u' →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, ρ' (t, x) = ρ (t, x) ∧ u' (t, x) = u (t, x)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧
        ρ (t, x) ≤ max (⨆ y : ℝ, ρ₀ y)
          (16 * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) /
            initialRatioInf
              (torusEffectiveFlux (fractionalTorusKernel (1 / 2)) ρ₀ u₀) ρ₀ ^ 2)) := by
  have hψ_int := integrable_fractionalTorusKernel (α := 1 / 2) (by norm_num)
  have hψ_nn : 0 ≤ᵐ[volume] fractionalTorusKernel (1 / 2) :=
    Filter.Eventually.of_forall (fractionalTorusKernel_nonneg (1 / 2))
  have hpos_data := exists_pos_density_and_initialRatioInf_pos_of_flux_pos hψ_int hψ_nn
    hρ₀_smooth.continuous hρ₀_per hρ₀_nn (hu₀_smooth.of_le (by simp)) hu₀_per hG₀_pos
  have hC₀_pos :
      0 < initialRatioInf (torusEffectiveFlux (fractionalTorusKernel (1 / 2)) ρ₀ u₀) ρ₀ :=
    hpos_data.2.2.1
  obtain ⟨ρ, u, hsol, huniq, hbnds⟩ := theorem1_2_fractionalTorusKernel_case2 (α := 1 / 2)
    (by norm_num) (by norm_num) hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hG₀_pos hC₀_le
  refine ⟨ρ, u, hsol, huniq, fun t ht x ↦ ⟨(hbnds t ht x).1, ?_⟩⟩
  have hle := (hbnds t ht x).2.1
  rwa [fractionalOptBeta_half hC₀_pos] at hle

end FractionalGlobalExistence

/-! ### Part 3. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity check: the non-constant smooth `1`-periodic datum
`(plateauSingularKernel, plateauCounterexampleDensity, plateauCounterexampleVelocity)` satisfies all
hypotheses of both `theorem1_2_global_smooth_periodic_sol` and `tan20_global_smooth_periodic_sol`,
producing the same unique global smooth `1`-periodic Euler-alignment solution `(ρ, u)`. -/
theorem plateauCounterexample_satisfies_theorem1_2_and_tan20 :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol plateauSingularKernel
        plateauCounterexampleDensity plateauCounterexampleVelocity ρ u ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
        0 ≤ ρ (t, x) ∧
        ρ (t, x) ≤ max (⨆ y : ℝ, plateauCounterexampleDensity y)
          (densityBeta volume plateauSingularKernel 1 2) ∧
        0 ≤ torusEffectiveFlux plateauSingularKernel (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ∧
        torusEffectiveFlux plateauSingularKernel (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x ≤
          max (⨆ y : ℝ, torusEffectiveFlux plateauSingularKernel
              plateauCounterexampleDensity plateauCounterexampleVelocity y)
            ((9 / 2 : ℝ) * max (⨆ y : ℝ, plateauCounterexampleDensity y)
              (densityBeta volume plateauSingularKernel 1 2))) := by
  obtain ⟨hu₀_smooth, hu₀_per, hG_ge, hC₀_eq⟩ := initialRatioInf_plateauCounterexample
  have hG₀_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux plateauSingularKernel
      plateauCounterexampleDensity plateauCounterexampleVelocity x :=
    lt_of_lt_of_le (by norm_num) (le_ciInf hG_ge)
  have hψ_nn : 0 ≤ᵐ[volume] plateauSingularKernel :=
    Filter.Eventually.of_forall plateauSingularKernel_nonneg
  have hρ₀_nn : ∀ x : ℝ, 0 ≤ plateauCounterexampleDensity x := fun x ↦ by
    linarith [half_le_plateauCounterexampleDensity x]
  have hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ (1 / 16 : ℝ) →
      plateauSingularKernel z ≤ (1 : ℝ) * ‖z‖ ^ (-(1 / 2 : ℝ)) := fun z hz h16 ↦ by
    rw [plateauSingularKernel_apply]
    simp only [hz, h16, ↓reduceIte, one_mul, show -(1 / 2 : ℝ) = -1 / 2 by ring, le_rfl]
  have hψ_far : ∀ z : UnitAddCircle, (1 / 16 : ℝ) < ‖z‖ → plateauSingularKernel z ≤ 4 :=
    fun z hgt ↦ by
      have hz : z ≠ 0 := fun h ↦ by simp [h] at hgt; linarith
      rw [plateauSingularKernel_apply]
      simp only [hz, not_le.mpr hgt, ↓reduceIte, le_rfl]
  obtain ⟨ρ₁, u₁, hsol₁, huniq₁, hbnds₁⟩ := theorem1_2_global_smooth_periodic_sol
    integrable_plateauSingularKernel hψ_nn contDiff_plateauCounterexampleDensity hu₀_smooth
    periodic_plateauCounterexampleDensity hu₀_per hρ₀_nn hG₀_pos
  obtain ⟨ρ₂, u₂, hsol₂, _⟩ := tan20_global_smooth_periodic_sol
    integrable_plateauSingularKernel hψ_nn (s := 1 / 2) (r₀ := 1 / 16) (Λ := 1) (K_out := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num)
    hψ_near hψ_far contDiff_plateauCounterexampleDensity hu₀_smooth
    periodic_plateauCounterexampleDensity hu₀_per hρ₀_nn hG₀_pos
  have h_same : ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, ρ₂ (t, x) = ρ₁ (t, x) ∧ u₂ (t, x) = u₁ (t, x) :=
    huniq₁ ρ₂ u₂ hsol₂
  refine ⟨ρ₂, u₂, hsol₂, fun t ht x ↦ ?_⟩
  have htx := hbnds₁ t ht x
  have hρ_eq : ρ₂ (t, x) = ρ₁ (t, x) := (h_same t ht x).1
  have hslice_ρ : (fun y ↦ ρ₂ (t, y)) = fun y ↦ ρ₁ (t, y) := funext fun y ↦ (h_same t ht y).1
  have hslice_u : (fun y ↦ u₂ (t, y)) = fun y ↦ u₁ (t, y) := funext fun y ↦ (h_same t ht y).2
  rw [integral_plateauCounterexampleDensity, hC₀_eq,
    fluxGamma_of_not_memLp_top not_memLp_top_plateauSingularKernel,
    lpNorm_one_plateauSingularKernel] at htx
  rwa [hρ_eq, hslice_ρ, hslice_u]

/-- Concrete non-vacuity check for Section 4 (`α = 1 / 2`): the non-constant smooth `1`-periodic
density `ρ₀(x) = 1 + (1 / 2) * cos (2 * π * x)` with compatible flux
`G₀(x) = (2 ^ (1 / 2) / (1 - 1 / 2)) * ρ₀(x)` satisfies all hypotheses of
`theorem1_2_fractionalTorusKernel_half`, giving `ρ(t, x) ≤ max (3 / 2) 2 = 2`. -/
theorem fractionalHalfWitness_satisfies_case2 :
    let G₀ : ℝ → ℝ := fun x ↦ ((2 : ℝ) ^ (1 / 2 : ℝ) / (1 - 1 / 2)) *
      plateauCounterexampleDensity x
    let u₀ : ℝ → ℝ := recoveredInitialVelocity (fractionalTorusKernel (1 / 2))
      plateauCounterexampleDensity G₀
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol (fractionalTorusKernel (1 / 2))
        plateauCounterexampleDensity u₀ ρ u ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, 0 ≤ ρ (t, x) ∧ ρ (t, x) ≤ 2 := by
  intro G₀ u₀
  have hψ_int := integrable_fractionalTorusKernel (α := 1 / 2) (by norm_num)
  have hG₀_smooth : ContDiff ℝ ∞ G₀ :=
    contDiff_const.mul contDiff_plateauCounterexampleDensity
  have hG₀_per : Periodic G₀ 1 := fun x ↦ by
    dsimp only [G₀]; rw [periodic_plateauCounterexampleDensity x]
  have hcompat : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) =
      (∫ z : UnitAddCircle, fractionalTorusKernel (1 / 2) z) *
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), plateauCounterexampleDensity x := by
    dsimp only [G₀]
    rw [intervalIntegral.integral_const_mul,
      integral_fractionalTorusKernel (α := 1 / 2) (by norm_num)]
  obtain ⟨hu₀_smooth, hu₀_per, hu₀_flux⟩ := recoveredInitialVelocity_spec hψ_int
    contDiff_plateauCounterexampleDensity hG₀_smooth periodic_plateauCounterexampleDensity hG₀_per
    hcompat
  have hρ₀_nn : ∀ x : ℝ, 0 ≤ plateauCounterexampleDensity x := fun x ↦ by
    linarith [half_le_plateauCounterexampleDensity x]
  have hG₀_pos : 0 < ⨅ x : ℝ,
      torusEffectiveFlux (fractionalTorusKernel (1 / 2)) plateauCounterexampleDensity u₀ x := by
    dsimp only [u₀]
    rw [hu₀_flux, ciInf_pos_iff_forall_pos_of_periodic hG₀_smooth.continuous hG₀_per]
    intro x
    exact mul_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (by norm_num))
      (lt_of_lt_of_le (by norm_num) (half_le_plateauCounterexampleDensity x))
  have hC₀_eq :
      initialRatioInf (torusEffectiveFlux (fractionalTorusKernel (1 / 2))
        plateauCounterexampleDensity u₀) plateauCounterexampleDensity =
        (2 : ℝ) ^ (1 / 2 : ℝ) / (1 - 1 / 2) := by
    dsimp only [u₀]
    rw [hu₀_flux, initialRatioInf_eq_ciInf_of_pos fun x ↦
      lt_of_lt_of_le (by norm_num) (half_le_plateauCounterexampleDensity x)]
    have hfun : (fun x : ℝ ↦ G₀ x / plateauCounterexampleDensity x) =
        fun _ ↦ (2 : ℝ) ^ (1 / 2 : ℝ) / (1 - 1 / 2) := by
      ext x
      have hne := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (half_le_plateauCounterexampleDensity x)).ne'
      dsimp only [G₀]; field_simp [hne]
    rw [hfun, ciInf_const]
  obtain ⟨ρ, u, hsol, _, hbnds⟩ := theorem1_2_fractionalTorusKernel_half (u₀ := u₀)
    contDiff_plateauCounterexampleDensity hu₀_smooth periodic_plateauCounterexampleDensity hu₀_per
    hρ₀_nn hG₀_pos hC₀_eq.le
  have hsup_eq : (⨆ y : ℝ, plateauCounterexampleDensity y) = 3 / 2 := by
    refine le_antisymm (ciSup_le fun y ↦ ?_) ?_
    · rw [plateauCounterexampleDensity_apply]; linarith [Real.cos_le_one (2 * Real.pi * y)]
    · refine le_ciSup_of_le (bddAbove_range_of_continuous_periodic
        contDiff_plateauCounterexampleDensity.continuous periodic_plateauCounterexampleDensity) 0 ?_
      rw [plateauCounterexampleDensity_apply, mul_zero, Real.cos_zero]; norm_num
  have hopt_eq : 16 * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), plateauCounterexampleDensity y) /
      ((2 : ℝ) ^ (1 / 2 : ℝ) / (1 - 1 / 2)) ^ 2 = 2 := by
    rw [integral_plateauCounterexampleDensity]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [div_pow, hsq]; norm_num
  refine ⟨ρ, u, hsol, fun t ht x ↦ ⟨(hbnds t ht x).1, ?_⟩⟩
  have hle := (hbnds t ht x).2
  rw [hC₀_eq, hsup_eq, hopt_eq] at hle
  norm_num at hle
  exact hle

end NonVacuityWitnesses

end Papers.arxiv_2110_10314
