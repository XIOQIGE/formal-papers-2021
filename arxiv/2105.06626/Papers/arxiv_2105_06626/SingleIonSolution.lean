module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia
   Lin, "Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck
   equations", arXiv:2105.06626, https://arxiv.org/abs/2105.06626, DOI:
   https://doi.org/10.1002/mma.7453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06626.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Closed-Form Single-Ion Solution, Nonlinear Eigenvalue Problem, and Limiting Outer Solution

This module establishes the unique parameterization, closed-form representation, uniqueness,
qualitative properties, and limiting behavior of solutions to the single-ion nonlocal
Liouville--Bratu--Gelfand (LBG) boundary-value problem `(1.05)–(1.06)`, the associated nonlinear
eigenvalue problem `(1.10)`, and its limiting outer problem `(1.12)–(1.13)` on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2105_06626.continuousOn_two_mul_tan`,
  `Papers.arxiv_2105_06626.strictMonoOn_two_mul_tan`,
  `Papers.arxiv_2105_06626.two_mul_tan_zero`,
  `Papers.arxiv_2105_06626.tendsto_two_mul_tan_pi_div_two`,
  `Papers.arxiv_2105_06626.existsUnique_two_mul_tan_eq`: monotonicity, boundary limits, and
  bijectivity of `θ ↦ 2 * θ * Real.tan θ` on `[0, π / 2)`.
* `Papers.arxiv_2105_06626.singleIonTheta`, `Papers.arxiv_2105_06626.singleIonTheta_mem_Ioo`,
  `Papers.arxiv_2105_06626.singleIonTheta_pos`,
  `Papers.arxiv_2105_06626.singleIonTheta_lt_pi_div_two`,
  `Papers.arxiv_2105_06626.two_mul_singleIonTheta_mul_tan`,
  `Papers.arxiv_2105_06626.singleIonTheta_eq_of_eq`,
  `Papers.arxiv_2105_06626.singleIonTheta_le_zero`,
  `Papers.arxiv_2105_06626.singleIonTheta_nonneg`,
  `Papers.arxiv_2105_06626.singleIonTheta_strictMonoOn`,
  `Papers.arxiv_2105_06626.tan_pi_div_two_sub_singleIonTheta`,
  `Papers.arxiv_2105_06626.tendsto_singleIonTheta_atTop`:
  the unique transcendental parameter `θ_λ ∈ (0, π / 2)` solving `2 θ tan θ = λ`.
* `Papers.arxiv_2105_06626.singleIonSol`, `Papers.arxiv_2105_06626.singleIonSol_isSingleIonSol`,
  `Papers.arxiv_2105_06626.singleIonSol_derivWithin`,
  `Papers.arxiv_2105_06626.singleIonIntegral_singleIonSol`,
  `Papers.arxiv_2105_06626.singleIonChargeRatio_singleIonSol`,
  `Papers.arxiv_2105_06626.singleIonDensity_singleIonSol`: canonical solution
  `2 log cos (θ_λ r)` and its exact observables.
* `Papers.arxiv_2105_06626.IsSingleIonSol.derivWithin_one`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.energy_identity`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.singleIonChargeRatio_pos`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.singleIonChargeRatio_lt`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.eqOn_singleIonSol`,
  `Papers.arxiv_2105_06626.existsUnique_eqOn_isSingleIonSol`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.eq_formula`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.derivWithin_eq_formula`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.deriv_eq_formula`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.singleIonDensity_eq_formula`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.singleIonIntegral_eq_formula`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.singleIonChargeRatio_eq`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.tan_pi_div_two_sub_theta_eq`: closed-form
  characterization and uniqueness on `[0, 1]` for every solution of `(1.05)–(1.06)`.
* `Papers.arxiv_2105_06626.IsSingleIonSol.neg_of_mem_Ioc`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.nonpos`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.derivWithin_neg_of_mem_Ioc`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.derivWithin_nonpos`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.iteratedDerivWithin_two_neg`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.strictAntiOn`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.strictConcaveOn`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.one_le_singleIonIntegral`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.val_one_eq_neg_log`,
  `Papers.arxiv_2105_06626.tendsto_singleIonSol_one`: sign, monotonicity, concavity, and boundary
  blow-up.
* `Papers.arxiv_2105_06626.lbgEigenSol`, `Papers.arxiv_2105_06626.lbgEigenSol_isLBGEigenSol`,
  `Papers.arxiv_2105_06626.IsLBGEigenSol.eqOn_lbgEigenSol`,
  `Papers.arxiv_2105_06626.not_isLBGEigenSol_of_pi_sq_div_two_le`,
  `Papers.arxiv_2105_06626.IsLimitingOuterSol.eqOn_limitOuterSol`,
  `Papers.arxiv_2105_06626.limitOuterSol_derivWithin`,
  `Papers.arxiv_2105_06626.limitOuterSol_derivWithin_Icc`,
  `Papers.arxiv_2105_06626.limitOuterSol_deriv`,
  `Papers.arxiv_2105_06626.tendsto_limitOuterSol_at_one`,
  `Papers.arxiv_2105_06626.tendsto_deriv_limitOuterSol_at_one`: solution theory for `(1.10)` and
  `(1.12)–(1.13)`.

## Source correspondence

* Equations `(1.05)`, `(1.06)`, `(1.07)`, `(1.08)`, `(1.09)`, `(1.10)`, `(1.11)`, `(1.12)`,
  `(1.13)`, `(3.01)`, `(3.02)`, `(3.10)`, `(4.10)`, and `(6.02)` in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped intervalIntegral

namespace Papers.arxiv_2105_06626

/-! ### Transcendental parameter `singleIonTheta` (`eq:6.02`) -/

/-- The map `θ ↦ 2 * θ * Real.tan θ` is continuous on `[0, π / 2)`. -/
theorem continuousOn_two_mul_tan :
    ContinuousOn (fun θ : ℝ ↦ 2 * θ * Real.tan θ) (Ico 0 (Real.pi / 2)) := by
  refine (continuous_const.mul continuous_id).continuousOn.mul ?_
  refine Real.continuousOn_tan.mono fun θ hθ ↦ ?_
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'

/-- The map `θ ↦ 2 * θ * Real.tan θ` is strictly increasing on `[0, π / 2)`. -/
theorem strictMonoOn_two_mul_tan :
    StrictMonoOn (fun θ : ℝ ↦ 2 * θ * Real.tan θ) (Ico 0 (Real.pi / 2)) := by
  rintro θ₁ hθ₁ θ₂ hθ₂ hlt
  rcases hθ₁.1.eq_or_lt with rfl | hpos₁
  · have htan₂ : 0 < Real.tan θ₂ := Real.tan_pos_of_pos_of_lt_pi_div_two hlt hθ₂.2
    simp only [mul_zero, zero_mul]
    positivity
  · have htan₁ : 0 < Real.tan θ₁ := Real.tan_pos_of_pos_of_lt_pi_div_two hpos₁ hθ₁.2
    have htan_lt : Real.tan θ₁ < Real.tan θ₂ :=
      Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ₁.1 hθ₂.2 hlt
    exact mul_lt_mul' (by linarith) htan_lt htan₁.le (by linarith)

/-- The map `θ ↦ 2 * θ * Real.tan θ` vanishes at `0`. -/
theorem two_mul_tan_zero : 2 * (0 : ℝ) * Real.tan 0 = 0 := by simp

/-- As `θ → (π / 2)⁻`, `2 * θ * Real.tan θ → +∞`. -/
theorem tendsto_two_mul_tan_pi_div_two :
    Tendsto (fun θ : ℝ ↦ 2 * θ * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop := by
  have h2 : Tendsto (fun θ : ℝ ↦ 2 * θ) (𝓝[<] (Real.pi / 2)) (𝓝 Real.pi) := by
    have hcont : Continuous (fun θ : ℝ ↦ 2 * θ) := continuous_const.mul continuous_id
    have hval : 2 * (Real.pi / 2) = Real.pi := by ring
    simpa [hval] using (hcont.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  exact h2.pos_mul_atTop Real.pi_pos Real.tendsto_tan_pi_div_two

/-- For every `lam > 0`, there exists a unique `θ ∈ (0, π / 2)` with `2 * θ * Real.tan θ = lam`. -/
theorem existsUnique_two_mul_tan_eq {lam : ℝ} (hlam : 0 < lam) :
    ∃! θ : ℝ, θ ∈ Ioo 0 (Real.pi / 2) ∧ 2 * θ * Real.tan θ = lam := by
  have hev : ∀ᶠ θ in 𝓝[<] (Real.pi / 2), lam < 2 * θ * Real.tan θ ∧ 0 < θ := by
    filter_upwards [tendsto_two_mul_tan_pi_div_two.eventually_gt_atTop lam,
      Ioo_mem_nhdsLT Real.pi_div_two_pos] with θ hgt hmem
    exact ⟨hgt, hmem.1⟩
  obtain ⟨b, ⟨hb_gt, hb_pos⟩, hb_lt⟩ := (hev.and self_mem_nhdsWithin).exists
  have hcont : ContinuousOn (fun θ : ℝ ↦ 2 * θ * Real.tan θ) (Icc 0 b) :=
    continuousOn_two_mul_tan.mono fun θ hθ ↦ ⟨hθ.1, hθ.2.trans_lt hb_lt⟩
  have hivt : lam ∈ Icc (2 * (0 : ℝ) * Real.tan 0) (2 * b * Real.tan b) :=
    ⟨by simpa using hlam.le, hb_gt.le⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc hb_pos.le hcont hivt
  have hθ_ne : θ ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_mul] at hθ_eq
    linarith
  have hθ_Ioo : θ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨lt_of_le_of_ne hθ_mem.1 hθ_ne.symm, hθ_mem.2.trans_lt hb_lt⟩
  refine ⟨θ, ⟨hθ_Ioo, hθ_eq⟩, ?_⟩
  rintro θ' ⟨hθ'_Ioo, hθ'_eq⟩
  exact strictMonoOn_two_mul_tan.injOn (Ioo_subset_Ico_self hθ'_Ioo)
    (Ioo_subset_Ico_self hθ_Ioo) (hθ'_eq.trans hθ_eq.symm)

/-- The unique parameter `θ_λ ∈ (0, π / 2)` solving `2 * θ * tan θ = λ` for `λ > 0`, and
totalized to `0` for `λ ≤ 0`. -/
noncomputable def singleIonTheta (lam : ℝ) : ℝ :=
  if h : 0 < lam then Classical.choose (existsUnique_two_mul_tan_eq h).exists else 0

private lemma singleIonTheta_spec {lam : ℝ} (hlam : 0 < lam) :
    singleIonTheta lam ∈ Ioo 0 (Real.pi / 2) ∧
      2 * singleIonTheta lam * Real.tan (singleIonTheta lam) = lam := by
  simp only [singleIonTheta, hlam, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_two_mul_tan_eq hlam).exists

/-- For `λ > 0`, `singleIonTheta lam` lies in `(0, π / 2)`. -/
theorem singleIonTheta_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    singleIonTheta lam ∈ Ioo 0 (Real.pi / 2) :=
  (singleIonTheta_spec hlam).1

/-- For `λ > 0`, `0 < singleIonTheta lam`. -/
theorem singleIonTheta_pos {lam : ℝ} (hlam : 0 < lam) : 0 < singleIonTheta lam :=
  (singleIonTheta_mem_Ioo hlam).1

/-- For `λ ≤ 0`, `singleIonTheta lam = 0`. -/
theorem singleIonTheta_le_zero {lam : ℝ} (hlam : lam ≤ 0) : singleIonTheta lam = 0 := by
  simp [singleIonTheta, not_lt.mpr hlam]

@[simp]
theorem singleIonTheta_zero : singleIonTheta 0 = 0 :=
  singleIonTheta_le_zero le_rfl

/-- For every `λ : ℝ`, `singleIonTheta lam < π / 2`. -/
theorem singleIonTheta_lt_pi_div_two (lam : ℝ) : singleIonTheta lam < Real.pi / 2 := by
  by_cases hlam : 0 < lam
  · exact (singleIonTheta_mem_Ioo hlam).2
  · rw [singleIonTheta_le_zero (not_lt.mp hlam)]
    exact Real.pi_div_two_pos

/-- For every `λ : ℝ`, `0 ≤ singleIonTheta lam`. -/
theorem singleIonTheta_nonneg (lam : ℝ) : 0 ≤ singleIonTheta lam := by
  by_cases hlam : 0 < lam
  · exact (singleIonTheta_pos hlam).le
  · rw [singleIonTheta_le_zero (not_lt.mp hlam)]

/-- For `λ > 0`, `singleIonTheta lam` satisfies `2 * θ * tan θ = λ`. -/
theorem two_mul_singleIonTheta_mul_tan {lam : ℝ} (hlam : 0 < lam) :
    2 * singleIonTheta lam * Real.tan (singleIonTheta lam) = lam :=
  (singleIonTheta_spec hlam).2

/-- Uniqueness characterization of `singleIonTheta`: any `θ ∈ (0, π / 2)` solving
`2 * θ * tan θ = λ` equals `singleIonTheta lam`. -/
theorem singleIonTheta_eq_of_eq {lam θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (heq : 2 * θ * Real.tan θ = lam) : singleIonTheta lam = θ := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hlam : 0 < lam := by
    rw [← heq]
    exact mul_pos (mul_pos two_pos hθ.1) htan
  exact ((existsUnique_two_mul_tan_eq hlam).unique ⟨singleIonTheta_mem_Ioo hlam,
    two_mul_singleIonTheta_mul_tan hlam⟩ ⟨hθ, heq⟩)

/-- For `λ > 0`, `Real.tan (π / 2 - singleIonTheta lam) = 2 * singleIonTheta lam / λ`. -/
theorem tan_pi_div_two_sub_singleIonTheta {lam : ℝ} (hlam : 0 < lam) :
    Real.tan (Real.pi / 2 - singleIonTheta lam) = 2 * singleIonTheta lam / lam := by
  have hθ := singleIonTheta_mem_Ioo hlam
  have htan : Real.tan (singleIonTheta lam) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2).ne'
  have h2 := two_mul_singleIonTheta_mul_tan hlam
  set θ := singleIonTheta lam
  rw [Real.tan_pi_div_two_sub, inv_eq_one_div, div_eq_div_iff htan hlam.ne', one_mul, ← h2]

/-- `singleIonTheta` is strictly increasing on `(0, ∞)`. -/
theorem singleIonTheta_strictMonoOn : StrictMonoOn singleIonTheta (Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  by_contra hle
  rw [not_lt] at hle
  have h1 := singleIonTheta_mem_Ioo hlam₁
  have h2 := singleIonTheta_mem_Ioo hlam₂
  rcases hle.eq_or_lt with heq | hgt
  · have h_eq : lam₁ = lam₂ := by
      rw [← two_mul_singleIonTheta_mul_tan hlam₁, ← two_mul_singleIonTheta_mul_tan hlam₂, heq]
    linarith
  · have hmono := strictMonoOn_two_mul_tan (Ioo_subset_Ico_self h2) (Ioo_subset_Ico_self h1) hgt
    dsimp only at hmono
    rw [two_mul_singleIonTheta_mul_tan hlam₂, two_mul_singleIonTheta_mul_tan hlam₁] at hmono
    linarith

/-- As `λ → ∞`, `singleIonTheta lam → π / 2`. -/
theorem tendsto_singleIonTheta_atTop :
    Tendsto singleIonTheta atTop (𝓝 (Real.pi / 2)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun lam ↦
    (singleIonTheta_lt_pi_div_two lam).trans hb⟩
  let θ₀ : ℝ := (max 0 a + Real.pi / 2) / 2
  have hθ₀_pos : 0 < θ₀ := by
    have h0 : 0 ≤ max 0 a := le_max_left 0 a
    dsimp only [θ₀]
    linarith [Real.pi_pos]
  have hθ₀_lt : θ₀ < Real.pi / 2 := by
    have hmax : max 0 a < Real.pi / 2 := max_lt Real.pi_div_two_pos ha
    dsimp only [θ₀]
    linarith
  have ha_lt : a < θ₀ := by
    have h1 : a ≤ max 0 a := le_max_right 0 a
    have h2 : max 0 a < Real.pi / 2 := max_lt Real.pi_div_two_pos ha
    dsimp only [θ₀]
    linarith
  let M : ℝ := 2 * θ₀ * Real.tan θ₀
  have hM_pos : 0 < M :=
    mul_pos (mul_pos two_pos hθ₀_pos) (Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀_pos hθ₀_lt)
  filter_upwards [eventually_gt_atTop M] with lam hlam
  have hlam_pos : 0 < lam := hM_pos.trans hlam
  have hθ₀_eq : singleIonTheta M = θ₀ :=
    singleIonTheta_eq_of_eq ⟨hθ₀_pos, hθ₀_lt⟩ rfl
  have hlt_theta := singleIonTheta_strictMonoOn hM_pos hlam_pos hlam
  rw [hθ₀_eq] at hlt_theta
  exact ha_lt.trans hlt_theta

/-! ### Shared cosine-log closed-form helpers -/

private lemma cos_mul_pos_of_mem_Icc {θ r : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < Real.pi / 2)
    (hr : r ∈ Icc (0 : ℝ) 1) : 0 < Real.cos (θ * r) := by
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨?_, ?_⟩
  · have : 0 ≤ θ * r := mul_nonneg hθ₀ hr.1
    linarith [Real.pi_pos]
  · calc
      θ * r ≤ θ * 1 := mul_le_mul_of_nonneg_left hr.2 hθ₀
      _ = θ := mul_one θ
      _ < Real.pi / 2 := hθ₁

private lemma hasDerivAt_two_mul_log_cos_mul {θ r : ℝ} (hc : Real.cos (θ * r) ≠ 0) :
    HasDerivAt (fun x ↦ 2 * Real.log (Real.cos (θ * x))) (-2 * θ * Real.tan (θ * r)) r := by
  have hinner : HasDerivAt (fun x ↦ θ * x) θ r := by
    simpa using (hasDerivAt_id r).const_mul θ
  have hlog := (hinner.cos).log hc
  convert hlog.const_mul (2 : ℝ) using 1
  rw [Real.tan_eq_sin_div_cos]
  ring

private lemma contDiffOn_two_mul_log_cos_mul {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < Real.pi / 2) :
    ContDiffOn ℝ 2 (fun r ↦ 2 * Real.log (Real.cos (θ * r))) (Icc 0 1) := by
  refine contDiffOn_const.mul (ContDiffOn.log ?_ fun r hr ↦
    (cos_mul_pos_of_mem_Icc hθ₀ hθ₁ hr).ne')
  exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn

private lemma isLBGEigenSol_two_mul_log_cos_mul {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < Real.pi / 2) :
    IsLBGEigenSol (2 * θ ^ 2) (fun r ↦ 2 * Real.log (Real.cos (θ * r))) := by
  have hc2 := contDiffOn_two_mul_log_cos_mul hθ₀ hθ₁
  have hd0 : derivWithin (fun r ↦ 2 * Real.log (Real.cos (θ * r))) (Icc 0 1) 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have hd := (hasDerivAt_two_mul_log_cos_mul
      (cos_mul_pos_of_mem_Icc hθ₀ hθ₁ h0).ne').hasDerivWithinAt (s := Icc 0 1)
    simpa using hd.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0)
  rw [isLBGEigenSol_iff]
  refine ⟨hc2, by simp, hd0, fun r hr ↦ ?_⟩
  rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hr]
  have h_ev : deriv (fun x ↦ 2 * Real.log (Real.cos (θ * x))) =ᶠ[𝓝 r]
      fun x ↦ -2 * θ * Real.tan (θ * x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact (hasDerivAt_two_mul_log_cos_mul
      (cos_mul_pos_of_mem_Icc hθ₀ hθ₁ (Ioo_subset_Icc_self hx)).ne').deriv
  have hc : Real.cos (θ * r) ≠ 0 :=
    (cos_mul_pos_of_mem_Icc hθ₀ hθ₁ (Ioo_subset_Icc_self hr)).ne'
  have hinner : HasDerivAt (fun x ↦ θ * x) θ r := by
    simpa using (hasDerivAt_id r).const_mul θ
  have htan : HasDerivAt (fun x ↦ -2 * θ * Real.tan (θ * x))
      (-2 * θ * (1 / Real.cos (θ * r) ^ 2 * θ)) r :=
    ((Real.hasDerivAt_tan hc).comp r hinner).const_mul (-2 * θ)
  rw [h_ev.deriv_eq, htan.deriv]
  have hexp : Real.exp (-(2 * Real.log (Real.cos (θ * r)))) = (Real.cos (θ * r))⁻¹ ^ 2 := by
    rw [show -(2 * Real.log (Real.cos (θ * r))) = Real.log ((Real.cos (θ * r))⁻¹ ^ 2) by
      rw [Real.log_pow, Real.log_inv]; ring]
    exact Real.exp_log (pow_pos (inv_pos.mpr
      (cos_mul_pos_of_mem_Icc hθ₀ hθ₁ (Ioo_subset_Icc_self hr))) 2)
  rw [hexp]
  ring

private lemma exp_neg_two_mul_log_cos_mul {θ r : ℝ} (hc : 0 < Real.cos (θ * r)) :
    Real.exp (-(2 * Real.log (Real.cos (θ * r)))) = (Real.cos (θ * r))⁻¹ ^ 2 := by
  rw [show -(2 * Real.log (Real.cos (θ * r))) = Real.log ((Real.cos (θ * r))⁻¹ ^ 2) by
    rw [Real.log_pow, Real.log_inv]; ring]
  exact Real.exp_log (pow_pos (inv_pos.mpr hc) 2)

private lemma singleIonIntegral_two_mul_log_cos_mul {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    singleIonIntegral (fun r ↦ 2 * Real.log (Real.cos (θ * r))) = Real.tan θ / θ := by
  rw [singleIonIntegral_def]
  have hcont : ContinuousOn (fun s ↦ Real.exp (-(2 * Real.log (Real.cos (θ * s))))) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn
      (contDiffOn_two_mul_log_cos_mul hθ₀.le hθ₁).continuousOn.neg
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x ↦ Real.tan (θ * x) / θ)
        (Real.exp (-(2 * Real.log (Real.cos (θ * s))))) s := by
    intro s hs
    have hcos := cos_mul_pos_of_mem_Icc hθ₀.le hθ₁ (Ioo_subset_Icc_self hs)
    have hinner : HasDerivAt (fun x ↦ θ * x) θ s := by
      simpa using (hasDerivAt_id s).const_mul θ
    have htan := ((Real.hasDerivAt_tan hcos.ne').comp s hinner).div_const θ
    convert htan using 1
    · ext x
      simp
    · rw [exp_neg_two_mul_log_cos_mul hcos]
      field_simp [hθ₀.ne']
  have hf_cont : ContinuousOn (fun x ↦ Real.tan (θ * x) / θ) (Icc 0 1) := by
    refine ContinuousOn.div_const ?_ θ
    refine Real.continuousOn_tan.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro s hs
    exact (cos_mul_pos_of_mem_Icc hθ₀.le hθ₁ hs).ne'
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(2 * Real.log (Real.cos (θ * s)))))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hcont.integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf_cont hderiv hint]
  simp

/-! ### Canonical solution `singleIonSol` -/

/-- The canonical closed-form single-ion solution `u_λ(r) = 2 log cos (θ_λ r)` of `(3.01)`. -/
noncomputable def singleIonSol (lam r : ℝ) : ℝ :=
  2 * Real.log (Real.cos (singleIonTheta lam * r))

/-- Explicit defining formula for `singleIonSol`. -/
theorem singleIonSol_def (lam r : ℝ) :
    singleIonSol lam r = 2 * Real.log (Real.cos (singleIonTheta lam * r)) :=
  rfl

@[simp]
theorem singleIonSol_zero (lam : ℝ) : singleIonSol lam 0 = 0 := by
  simp [singleIonSol]

/-- The within-`[0, 1]` derivative of `singleIonSol lam` is `-2 θ_λ tan (θ_λ r)`. -/
theorem singleIonSol_derivWithin (lam : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin (singleIonSol lam) (Icc 0 1) r =
      -2 * singleIonTheta lam * Real.tan (singleIonTheta lam * r) := by
  have hcos := cos_mul_pos_of_mem_Icc (singleIonTheta_nonneg lam)
    (singleIonTheta_lt_pi_div_two lam) hr
  have hd := (hasDerivAt_two_mul_log_cos_mul hcos.ne').hasDerivWithinAt (s := Icc 0 1)
  change derivWithin (fun x ↦ 2 * Real.log (Real.cos (singleIonTheta lam * x))) (Icc 0 1) r = _
  exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)

/-- For `λ > 0`, `singleIonIntegral (singleIonSol lam) = tan θ_λ / θ_λ`. -/
theorem singleIonIntegral_singleIonSol {lam : ℝ} (hlam : 0 < lam) :
    singleIonIntegral (singleIonSol lam) =
      Real.tan (singleIonTheta lam) / singleIonTheta lam := by
  have hfn : singleIonSol lam = fun r ↦ 2 * Real.log (Real.cos (singleIonTheta lam * r)) :=
    funext (singleIonSol_def lam)
  rw [hfn]
  exact singleIonIntegral_two_mul_log_cos_mul (singleIonTheta_pos hlam)
    (singleIonTheta_lt_pi_div_two lam)

/-- For `λ > 0`, `singleIonChargeRatio lam (singleIonSol lam) = 2 θ_λ ^ 2`. -/
theorem singleIonChargeRatio_singleIonSol {lam : ℝ} (hlam : 0 < lam) :
    singleIonChargeRatio lam (singleIonSol lam) = 2 * singleIonTheta lam ^ 2 := by
  have hθ := singleIonTheta_mem_Ioo hlam
  have htan : 0 < Real.tan (singleIonTheta lam) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have h2 := two_mul_singleIonTheta_mul_tan hlam
  rw [singleIonChargeRatio_def, singleIonIntegral_singleIonSol hlam,
    div_div_eq_mul_div, div_eq_iff htan.ne']
  set θ := singleIonTheta lam
  rw [← h2]
  ring

/-- For `λ > 0` and `r ∈ [0, 1]`, the net charge density of `singleIonSol lam` is
`2 θ_λ ^ 2 (cos (θ_λ r))⁻¹ ^ 2`. -/
theorem singleIonDensity_singleIonSol {lam : ℝ} (hlam : 0 < lam)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    singleIonDensity lam (singleIonSol lam) r =
      2 * singleIonTheta lam ^ 2 * (Real.cos (singleIonTheta lam * r))⁻¹ ^ 2 := by
  have hcos := cos_mul_pos_of_mem_Icc (singleIonTheta_pos hlam).le
    (singleIonTheta_lt_pi_div_two lam) hr
  rw [singleIonDensity_def, singleIonChargeRatio_singleIonSol hlam, singleIonSol_def,
    exp_neg_two_mul_log_cos_mul hcos]

/-- For `λ > 0`, `singleIonSol lam` solves the single-ion nonlocal LBG problem `(1.05)–(1.06)`. -/
theorem singleIonSol_isSingleIonSol {lam : ℝ} (hlam : 0 < lam) :
    IsSingleIonSol lam (singleIonSol lam) := by
  have hθ := singleIonTheta_mem_Ioo hlam
  have hlbg := isLBGEigenSol_two_mul_log_cos_mul hθ.1.le hθ.2
  have hfn : singleIonSol lam = fun r ↦ 2 * Real.log (Real.cos (singleIonTheta lam * r)) :=
    funext (singleIonSol_def lam)
  rw [isLBGEigenSol_iff] at hlbg
  rw [isSingleIonSol_iff, hfn]
  refine ⟨hlbg.1, hlbg.2.1, hlbg.2.2.1, fun r hr ↦ ?_⟩
  rw [hlbg.2.2.2 r hr]
  have heq := singleIonDensity_singleIonSol hlam (Ioo_subset_Icc_self hr)
  rw [hfn] at heq
  rw [heq]
  have hcos := cos_mul_pos_of_mem_Icc hθ.1.le hθ.2 (Ioo_subset_Icc_self hr)
  rw [exp_neg_two_mul_log_cos_mul hcos]

/-! ### Closed-form LBG ODE uniqueness on `[0, b]` -/

private lemma eq_at_zero_on_Icc_of_hasDerivWithinAt_zero {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ∀ r ∈ Icc 0 b, HasDerivWithinAt f 0 (Icc 0 b) r) :
    ∀ r ∈ Icc 0 b, f r = f 0 := by
  intro r hr
  have hle : ‖f r - f 0‖ ≤ (0 : ℝ) * ‖r - 0‖ :=
    (convex_Icc (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le hf
      (fun _ _ ↦ by simp) ⟨le_rfl, hb.le⟩ hr
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hle

private lemma lbg_hasDerivWithinAt_derivWithin_Icc {b kappa : ℝ} (hb : 0 < b) {U : ℝ → ℝ}
    (hC2 : ContDiffOn ℝ 2 U (Icc 0 b))
    (hode : ∀ r ∈ Ioo 0 b, -iteratedDerivWithin 2 U (Icc 0 b) r = kappa * Real.exp (-U r))
    {r : ℝ} (hr : r ∈ Icc 0 b) :
    HasDerivWithinAt (derivWithin U (Icc 0 b)) (-kappa * Real.exp (-U r)) (Icc 0 b) r := by
  have hd_cont : ContinuousOn (derivWithin U (Icc 0 b)) (Icc 0 b) :=
    (hC2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl
  have h2_cont : ContinuousOn (fun x ↦ -kappa * Real.exp (-U x)) (Icc 0 b) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hC2.continuousOn.neg)
  refine TauCeti.hasDerivWithinAt_Icc_of_continuousOn hd_cont h2_cont (fun x hx ↦ ?_) hr
  have hmem : Icc 0 b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd_it : HasDerivWithinAt (iteratedDerivWithin 1 U (Icc 0 b))
      (iteratedDerivWithin 2 U (Icc 0 b) x) (Icc 0 b) x := by
    rw [iteratedDerivWithin_succ (n := 1)]
    exact ((hC2.differentiableOn_iteratedDerivWithin (m := 1) (n := 2) (by norm_num)
      (uniqueDiffOn_Icc hb)) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  rw [iteratedDerivWithin_one] at hd_it
  have h_neg : iteratedDerivWithin 2 U (Icc 0 b) x = -kappa * Real.exp (-U x) := by
    linarith [hode x hx]
  rw [h_neg] at hd_it
  exact hd_it.hasDerivAt hmem

private lemma lbg_energy_identity_Icc {b kappa : ℝ} (hb : 0 < b) {U : ℝ → ℝ}
    (hC2 : ContDiffOn ℝ 2 U (Icc 0 b)) (h0 : U 0 = 0) (hd0 : derivWithin U (Icc 0 b) 0 = 0)
    (hode : ∀ r ∈ Ioo 0 b, -iteratedDerivWithin 2 U (Icc 0 b) r = kappa * Real.exp (-U r)) :
    ∀ r ∈ Icc 0 b, (derivWithin U (Icc 0 b) r) ^ 2 / 2 = kappa * (Real.exp (-U r) - 1) := by
  let g : ℝ → ℝ := fun r ↦
    (derivWithin U (Icc 0 b) r) ^ 2 / 2 - kappa * (Real.exp (-U r) - 1)
  have hg : ∀ r ∈ Icc 0 b, HasDerivWithinAt g 0 (Icc 0 b) r := by
    intro r hr
    have hu : HasDerivWithinAt U (derivWithin U (Icc 0 b) r) (Icc 0 b) r :=
      ((hC2.of_le one_le_two).differentiableOn one_ne_zero r hr).hasDerivWithinAt
    have hu' := lbg_hasDerivWithinAt_derivWithin_Icc hb hC2 hode hr
    have h1 : HasDerivWithinAt (fun x ↦ (derivWithin U (Icc 0 b) x) ^ 2 / 2)
        ((2 * (derivWithin U (Icc 0 b) r) ^ 1 * (-kappa * Real.exp (-U r))) / 2)
        (Icc 0 b) r :=
      (hu'.pow 2).div_const 2
    have h2 : HasDerivWithinAt (fun x ↦ kappa * (Real.exp (-U x) - 1))
        (kappa * (Real.exp (-U r) * (-derivWithin U (Icc 0 b) r))) (Icc 0 b) r :=
      ((hu.neg.exp).sub_const 1).const_mul kappa
    convert h1.sub h2 using 1
    ring
  have hg0 : g 0 = 0 := by simp [g, h0, hd0]
  intro r hr
  have hconst := eq_at_zero_on_Icc_of_hasDerivWithinAt_zero hb hg r hr
  rw [hg0] at hconst
  exact sub_eq_zero.mp hconst

private lemma lbg_exp_half_eq_cos_Icc {b kappa : ℝ} (hb : 0 < b) (hk : 0 < kappa) {U : ℝ → ℝ}
    (hC2 : ContDiffOn ℝ 2 U (Icc 0 b)) (h0 : U 0 = 0) (hd0 : derivWithin U (Icc 0 b) 0 = 0)
    (hode : ∀ r ∈ Ioo 0 b, -iteratedDerivWithin 2 U (Icc 0 b) r = kappa * Real.exp (-U r)) :
    ∀ r ∈ Icc 0 b, Real.exp (U r / 2) = Real.cos (Real.sqrt (kappa / 2) * r) := by
  let θ : ℝ := Real.sqrt (kappa / 2)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ_sq : 2 * θ ^ 2 = kappa := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  let y : ℝ → ℝ := fun r ↦ Real.exp (U r / 2)
  let y' : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.exp (U r / 2) * derivWithin U (Icc 0 b) r
  let E : ℝ → ℝ := fun r ↦
    (y' r + θ * Real.sin (θ * r)) ^ 2 + θ ^ 2 * (y r - Real.cos (θ * r)) ^ 2
  have hE : ∀ r ∈ Icc 0 b, HasDerivWithinAt E 0 (Icc 0 b) r := by
    intro r hr
    have hu : HasDerivWithinAt U (derivWithin U (Icc 0 b) r) (Icc 0 b) r :=
      ((hC2.of_le one_le_two).differentiableOn one_ne_zero r hr).hasDerivWithinAt
    have hu' := lbg_hasDerivWithinAt_derivWithin_Icc hb hC2 hode hr
    have hy : HasDerivWithinAt y (y' r) (Icc 0 b) r := by
      change HasDerivWithinAt (fun x ↦ Real.exp (U x / 2)) _ (Icc 0 b) r
      convert (hu.div_const 2).exp using 1
      simp only [y']
      ring
    have hy' : HasDerivWithinAt y' (-θ ^ 2 * y r) (Icc 0 b) r := by
      have hhalf : HasDerivWithinAt (fun x ↦ (1 / 2 : ℝ) * y x) ((1 / 2 : ℝ) * y' r) (Icc 0 b) r :=
        hy.const_mul (1 / 2 : ℝ)
      have hprod := hhalf.mul hu'
      convert hprod using 1
      have h_en := lbg_energy_identity_Icc hb hC2 h0 hd0 hode r hr
      have hsq : (derivWithin U (Icc 0 b) r) ^ 2 = 2 * kappa * (Real.exp (-U r) - 1) := by
        linarith
      simp only [y, y']
      calc
        -θ ^ 2 * Real.exp (U r / 2)
            = -(kappa / 2) * Real.exp (U r / 2) := by rw [← hθ_sq]; ring
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (U r / 2)) *
              (2 * kappa * (Real.exp (-U r) - 1)) +
              (1 / 2 : ℝ) * Real.exp (U r / 2) * (-kappa * Real.exp (-U r)) := by ring
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (U r / 2) * derivWithin U (Icc 0 b) r) *
              derivWithin U (Icc 0 b) r +
              (1 / 2 : ℝ) * Real.exp (U r / 2) * (-kappa * Real.exp (-U r)) := by
            rw [← hsq]; ring
    have hinner : HasDerivWithinAt (fun x ↦ θ * x) θ (Icc 0 b) r := by
      simpa using ((hasDerivAt_id r).const_mul θ).hasDerivWithinAt
    have hsin : HasDerivWithinAt (fun x ↦ θ * Real.sin (θ * x))
        (θ ^ 2 * Real.cos (θ * r)) (Icc 0 b) r := by
      convert ((hinner.sin).const_mul θ) using 1
      ring
    have hcos : HasDerivWithinAt (fun x ↦ Real.cos (θ * x)) (-θ * Real.sin (θ * r))
        (Icc 0 b) r := by
      convert hinner.cos using 1
      ring
    have hterm1 : HasDerivWithinAt (fun x ↦ (y' x + θ * Real.sin (θ * x)) ^ 2)
        (2 * (y' r + θ * Real.sin (θ * r)) ^ 1 * (-θ ^ 2 * (y r - Real.cos (θ * r))))
        (Icc 0 b) r := by
      convert (hy'.add hsin).pow 2 using 1
      simp only [Pi.add_apply]
      ring
    have hterm2 : HasDerivWithinAt (fun x ↦ θ ^ 2 * (y x - Real.cos (θ * x)) ^ 2)
        (θ ^ 2 * (2 * (y r - Real.cos (θ * r)) ^ 1 * (y' r + θ * Real.sin (θ * r))))
        (Icc 0 b) r := by
      convert ((hy.sub hcos).pow 2).const_mul (θ ^ 2) using 1
      simp only [Pi.sub_apply]
      ring
    convert hterm1.add hterm2 using 1
    ring
  have hE0 : E 0 = 0 := by simp [E, y, y', h0, hd0]
  intro r hr
  have hEr : E r = 0 := (eq_at_zero_on_Icc_of_hasDerivWithinAt_zero hb hE r hr).trans hE0
  have hsq : θ ^ 2 * (y r - Real.cos (θ * r)) ^ 2 = 0 := by
    have h1 : 0 ≤ (y' r + θ * Real.sin (θ * r)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ θ ^ 2 * (y r - Real.cos (θ * r)) ^ 2 := by positivity
    dsimp [E] at hEr
    linarith
  rcases mul_eq_zero.mp hsq with hθ0 | hy0
  · exact absurd (sq_eq_zero_iff.mp hθ0) hθ_pos.ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy0)

/-! ### Closed-form characterization and properties of `IsSingleIonSol` -/

/-- Endpoint derivative identity `(1.07)`: `derivWithin u (Icc 0 1) 1 = -lam`. -/
theorem IsSingleIonSol.derivWithin_one {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u) :
    derivWithin u (Icc 0 1) 1 = -lam := by
  have hcont : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    (h.contDiffOn.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (derivWithin u (Icc 0 1)) (-singleIonDensity lam u x) x := fun x hx ↦
    (h.hasDerivWithinAt_derivWithin (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have h2_cont : ContinuousOn (fun x ↦ -singleIonDensity lam u x) (Icc 0 1) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)).neg
  have hint : IntervalIntegrable (fun x ↦ -singleIonDensity lam u x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact h2_cont.integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  rw [h.derivWithin_zero, sub_zero] at hftc
  have hint_eq : ∫ x in (0 : ℝ)..1, -singleIonDensity lam u x = -lam := by
    simp_rw [singleIonDensity_eq_div]
    rw [intervalIntegral.integral_neg]
    have hmul : ∫ x in (0 : ℝ)..1, lam * Real.exp (-u x) / singleIonIntegral u =
        (lam / singleIonIntegral u) * ∫ x in (0 : ℝ)..1, Real.exp (-u x) := by
      simp_rw [div_eq_mul_inv, mul_comm (lam * Real.exp (-u _)), ← mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      ring
    rw [hmul, ← singleIonIntegral_def, div_mul_cancel₀ _ h.singleIonIntegral_pos.ne']
  linarith

/-- First-integral energy identity `(4.10)` for `IsSingleIonSol`:
`(derivWithin u (Icc 0 1) r) ^ 2 / 2 = singleIonChargeRatio lam u * (Real.exp (-u r) - 1)`. -/
theorem IsSingleIonSol.energy_identity {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (derivWithin u (Icc 0 1) r) ^ 2 / 2 = singleIonChargeRatio lam u * (Real.exp (-u r) - 1) := by
  have hlbg := h.isLBGEigenSol
  rw [isLBGEigenSol_iff] at hlbg
  exact lbg_energy_identity_Icc zero_lt_one hlbg.1 hlbg.2.1 hlbg.2.2.1 hlbg.2.2.2 r hr

/-- For `λ > 0`, the nonlocal charge ratio `J_λ = λ / ∫_0^1 exp (-u s) ds` is positive. -/
theorem IsSingleIonSol.singleIonChargeRatio_pos {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) : 0 < singleIonChargeRatio lam u := by
  rw [singleIonChargeRatio_def]
  exact div_pos hlam h.singleIonIntegral_pos

/-- First part of `(1.11)`: for `λ > 0`, `singleIonChargeRatio lam u < π ^ 2 / 2`. -/
theorem IsSingleIonSol.singleIonChargeRatio_lt {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    singleIonChargeRatio lam u < Real.pi ^ 2 / 2 := by
  have hJ_pos := h.singleIonChargeRatio_pos hlam
  have hlbg := h.isLBGEigenSol
  rw [isLBGEigenSol_iff] at hlbg
  have hexp := lbg_exp_half_eq_cos_Icc zero_lt_one hJ_pos hlbg.1 hlbg.2.1 hlbg.2.2.1 hlbg.2.2.2
  let θ : ℝ := Real.sqrt (singleIonChargeRatio lam u / 2)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ_lt : θ < Real.pi / 2 := by
    by_contra hge
    rw [not_lt] at hge
    let r₀ : ℝ := (Real.pi / 2) / θ
    have hr₀ : r₀ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hθ_pos]
      exact hge
    have hcos_zero : Real.exp (u r₀ / 2) = 0 := by
      rw [hexp r₀ hr₀]
      have hmul : θ * r₀ = Real.pi / 2 := by
        dsimp [r₀]
        field_simp [hθ_pos.ne']
      rw [hmul, Real.cos_pi_div_two]
    exact (Real.exp_pos (u r₀ / 2)).ne' hcos_zero
  have h_sq : singleIonChargeRatio lam u / 2 = θ ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have hsq_lt : θ ^ 2 < (Real.pi / 2) ^ 2 := by
    nlinarith [hθ_pos, Real.pi_div_two_pos]
  linarith

/-- Every `IsSingleIonSol lam u` (`λ > 0`) agrees with `singleIonSol lam` on `[0, 1]`. -/
theorem IsSingleIonSol.eqOn_singleIonSol {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    EqOn u (singleIonSol lam) (Icc 0 1) := by
  have hJ_pos := h.singleIonChargeRatio_pos hlam
  have hJ_lt := h.singleIonChargeRatio_lt hlam
  have hlbg := h.isLBGEigenSol
  rw [isLBGEigenSol_iff] at hlbg
  have hexp := lbg_exp_half_eq_cos_Icc zero_lt_one hJ_pos hlbg.1 hlbg.2.1 hlbg.2.2.1 hlbg.2.2.2
  let θ : ℝ := Real.sqrt (singleIonChargeRatio lam u / 2)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ_lt : θ < Real.pi / 2 := by
    have hsq : θ ^ 2 < (Real.pi / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [hθ_pos, Real.pi_div_two_pos]
  have hu_eq : EqOn u (fun r ↦ 2 * Real.log (Real.cos (θ * r))) (Icc 0 1) := by
    intro r hr
    have he := hexp r hr
    have hlog := congrArg Real.log he
    rw [Real.log_exp] at hlog
    linarith
  have hI : singleIonIntegral u = Real.tan θ / θ := by
    rw [singleIonIntegral_congr hu_eq]
    exact singleIonIntegral_two_mul_log_cos_mul hθ_pos hθ_lt
  have hJ_sq : singleIonChargeRatio lam u = 2 * θ ^ 2 := by
    dsimp [θ]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  have hlam_eq : 2 * θ * Real.tan θ = lam := by
    have hdef := singleIonChargeRatio_def lam u
    rw [hJ_sq, hI] at hdef
    have hmul := congrArg (fun z ↦ z * (Real.tan θ / θ)) hdef
    have hne : Real.tan θ / θ ≠ 0 := (div_pos htan_pos hθ_pos).ne'
    rw [div_mul_cancel₀ _ hne] at hmul
    rw [← hmul]
    field_simp [hθ_pos.ne']
  have hθ_eq : singleIonTheta lam = θ :=
    singleIonTheta_eq_of_eq ⟨hθ_pos, hθ_lt⟩ hlam_eq
  intro r hr
  rw [hu_eq hr, singleIonSol_def, hθ_eq]

/-- Existence and uniqueness on `[0, 1]` of solutions to `(1.05)–(1.06)` for `λ > 0`. -/
theorem existsUnique_eqOn_isSingleIonSol {lam : ℝ} (hlam : 0 < lam) :
    ∃ u : ℝ → ℝ, IsSingleIonSol lam u ∧ ∀ v : ℝ → ℝ, IsSingleIonSol lam v → EqOn v u (Icc 0 1) :=
  ⟨singleIonSol lam, singleIonSol_isSingleIonSol hlam, fun _ hv ↦ hv.eqOn_singleIonSol hlam⟩

/-- Closed-form value `(3.01)` on `[0, 1]` for any `IsSingleIonSol lam u` (`λ > 0`). -/
theorem IsSingleIonSol.eq_formula {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    u r = 2 * Real.log (Real.cos (singleIonTheta lam * r)) :=
  (h.eqOn_singleIonSol hlam hr).trans (singleIonSol_def lam r)

/-- Closed-form within-`[0, 1]` derivative `(3.10)` for any `IsSingleIonSol lam u` (`λ > 0`). -/
theorem IsSingleIonSol.derivWithin_eq_formula {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin u (Icc 0 1) r = -2 * singleIonTheta lam * Real.tan (singleIonTheta lam * r) := by
  have heq := h.eqOn_singleIonSol hlam
  rw [derivWithin_congr heq (heq hr)]
  exact singleIonSol_derivWithin lam hr

/-- Closed-form interior derivative `(3.10)` on `(0, 1)` for `IsSingleIonSol lam u` (`λ > 0`). -/
theorem IsSingleIonSol.deriv_eq_formula {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deriv u r = -2 * singleIonTheta lam * Real.tan (singleIonTheta lam * r) := by
  rw [← derivWithin_Icc_eq_deriv hr]
  exact h.derivWithin_eq_formula hlam (Ioo_subset_Icc_self hr)

/-- Closed-form normalizing integral `I_λ = tan θ_λ / θ_λ` for `λ > 0`. -/
theorem IsSingleIonSol.singleIonIntegral_eq_formula {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    singleIonIntegral u = Real.tan (singleIonTheta lam) / singleIonTheta lam := by
  rw [singleIonIntegral_congr (h.eqOn_singleIonSol hlam)]
  exact singleIonIntegral_singleIonSol hlam

/-- Closed-form charge ratio `(3.02)` `J_λ = 2 θ_λ ^ 2` for `λ > 0`. -/
theorem IsSingleIonSol.singleIonChargeRatio_eq {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    singleIonChargeRatio lam u = 2 * singleIonTheta lam ^ 2 := by
  rw [singleIonChargeRatio_congr (h.eqOn_singleIonSol hlam)]
  exact singleIonChargeRatio_singleIonSol hlam

/-- Closed-form net charge density `(3.01)` on `[0, 1]` for any `IsSingleIonSol lam u` (`λ > 0`). -/
theorem IsSingleIonSol.singleIonDensity_eq_formula {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    singleIonDensity lam u r =
      2 * singleIonTheta lam ^ 2 * (Real.cos (singleIonTheta lam * r))⁻¹ ^ 2 := by
  rw [singleIonDensity_congr (h.eqOn_singleIonSol hlam) hr]
  exact singleIonDensity_singleIonSol hlam hr

/-- Transcendental relation `(6.02)`: `tan (π / 2 - θ_λ) = √(2 J_λ) / λ`. -/
theorem IsSingleIonSol.tan_pi_div_two_sub_theta_eq {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    Real.tan (Real.pi / 2 - singleIonTheta lam) =
      Real.sqrt (2 * singleIonChargeRatio lam u) / lam := by
  rw [tan_pi_div_two_sub_singleIonTheta hlam, h.singleIonChargeRatio_eq hlam]
  have hθ_nonneg := singleIonTheta_nonneg lam
  have hsq : Real.sqrt (2 * (2 * singleIonTheta lam ^ 2)) = 2 * singleIonTheta lam := by
    rw [show 2 * (2 * singleIonTheta lam ^ 2) = (2 * singleIonTheta lam) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq]

/-! ### Sign, monotonicity, concavity, and boundary identity `(1.08)–(1.09)` -/

/-- Sign property `(1.08)`: for `λ > 0`, `u(r) < 0` on `(0, 1]`. -/
theorem IsSingleIonSol.neg_of_mem_Ioc {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    u r < 0 := by
  have hθ := singleIonTheta_mem_Ioo hlam
  have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  rw [h.eq_formula hlam hr_Icc]
  have hmul_pos : 0 < singleIonTheta lam * r := mul_pos hθ.1 hr.1
  have hmul_lt : singleIonTheta lam * r < Real.pi / 2 := by
    calc
      singleIonTheta lam * r ≤ singleIonTheta lam * 1 :=
        mul_le_mul_of_nonneg_left hr.2 hθ.1.le
      _ = singleIonTheta lam := mul_one _
      _ < Real.pi / 2 := hθ.2
  have hcos_pos : 0 < Real.cos (singleIonTheta lam * r) :=
    cos_mul_pos_of_mem_Icc hθ.1.le hθ.2 hr_Icc
  have hcos_lt : Real.cos (singleIonTheta lam * r) < 1 := by
    have hanti := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hmul_pos.le, hmul_lt.le.trans (by linarith [Real.pi_pos])⟩ hmul_pos
    simpa using hanti
  have hlog_neg : Real.log (Real.cos (singleIonTheta lam * r)) < 0 :=
    Real.log_neg hcos_pos hcos_lt
  linarith

/-- For `λ > 0`, `u(r) ≤ 0` on `[0, 1]`. -/
theorem IsSingleIonSol.nonpos {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    u r ≤ 0 := by
  rcases hr.1.eq_or_lt with rfl | hpos
  · simp [h.val_zero]
  · exact (h.neg_of_mem_Ioc hlam ⟨hpos, hr.2⟩).le

/-- Sign property `(1.08)`: for `λ > 0`, `derivWithin u (Icc 0 1) r < 0` on `(0, 1]`. -/
theorem IsSingleIonSol.derivWithin_neg_of_mem_Ioc {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    derivWithin u (Icc 0 1) r < 0 := by
  have hθ := singleIonTheta_mem_Ioo hlam
  rw [h.derivWithin_eq_formula hlam ⟨hr.1.le, hr.2⟩]
  have hmul_pos : 0 < singleIonTheta lam * r := mul_pos hθ.1 hr.1
  have hmul_lt : singleIonTheta lam * r < Real.pi / 2 := by
    calc
      singleIonTheta lam * r ≤ singleIonTheta lam * 1 :=
        mul_le_mul_of_nonneg_left hr.2 hθ.1.le
      _ = singleIonTheta lam := mul_one _
      _ < Real.pi / 2 := hθ.2
  have htan_pos : 0 < Real.tan (singleIonTheta lam * r) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hmul_pos hmul_lt
  nlinarith [hθ.1, htan_pos]

/-- For `λ > 0`, `derivWithin u (Icc 0 1) r ≤ 0` on `[0, 1]`. -/
theorem IsSingleIonSol.derivWithin_nonpos {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin u (Icc 0 1) r ≤ 0 := by
  rcases hr.1.eq_or_lt with rfl | hpos
  · simp [h.derivWithin_zero]
  · exact (h.derivWithin_neg_of_mem_Ioc hlam ⟨hpos, hr.2⟩).le

/-- Sign property `(1.08)`: for `λ > 0`, `u''(r) < 0` on `[0, 1]`. -/
theorem IsSingleIonSol.iteratedDerivWithin_two_neg {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 u (Icc 0 1) r < 0 := by
  have hode := h.ode_Icc hr
  have hpos : 0 < singleIonDensity lam u r := by
    rw [singleIonDensity_def]
    exact mul_pos (h.singleIonChargeRatio_pos hlam) (Real.exp_pos (-u r))
  linarith

/-- For `λ > 0`, `u` is strictly decreasing on `[0, 1]`. -/
theorem IsSingleIonSol.strictAntiOn {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) : StrictAntiOn u (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) h.continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [← derivWithin_Icc_eq_deriv hr]
  exact h.derivWithin_neg_of_mem_Ioc hlam (Ioo_subset_Ioc_self hr)

/-- For `λ > 0`, `u` is strictly concave on `[0, 1]`. -/
theorem IsSingleIonSol.strictConcaveOn {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) : StrictConcaveOn ℝ (Icc 0 1) u := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) h.continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  change deriv (deriv u) r < 0
  rw [← iteratedDerivWithin_two_Icc_eq_deriv_deriv hr]
  exact h.iteratedDerivWithin_two_neg hlam (Ioo_subset_Icc_self hr)

/-- Lower bound `(1.09)`: for `λ > 0`, `1 ≤ ∫_0^1 exp (-u s) ds`. -/
theorem IsSingleIonSol.one_le_singleIonIntegral {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) : 1 ≤ singleIonIntegral u := by
  rw [singleIonIntegral_def]
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ Real.exp (-u s) := fun s hs ↦ by
    simpa using Real.one_le_exp (neg_nonneg.mpr (h.nonpos hlam hs))
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-u s)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (Real.continuous_exp.comp_continuousOn h.continuousOn.neg).integrableOn_Icc
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hle
  simpa using hmono

/-- Boundary value formula `(1.09)`: for `λ > 0`,
`u 1 = -Real.log (1 + λ / 2 * singleIonIntegral u)`. -/
theorem IsSingleIonSol.val_one_eq_neg_log {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) (hlam : 0 < lam) :
    u 1 = -Real.log (1 + lam / 2 * singleIonIntegral u) := by
  have h_en := h.energy_identity (right_mem_Icc.mpr zero_le_one)
  rw [h.derivWithin_one, singleIonChargeRatio_def] at h_en
  have hI_pos := h.singleIonIntegral_pos
  have hexp : Real.exp (-u 1) = 1 + lam / 2 * singleIonIntegral u := by
    have hmul : (-lam) ^ 2 / 2 * singleIonIntegral u =
        (lam / singleIonIntegral u * (Real.exp (-u 1) - 1)) * singleIonIntegral u := by
      rw [← h_en]
    have hcancel : lam ^ 2 / 2 * singleIonIntegral u = lam * (Real.exp (-u 1) - 1) := by
      calc
        lam ^ 2 / 2 * singleIonIntegral u
            = (-lam) ^ 2 / 2 * singleIonIntegral u := by ring
        _ = (lam / singleIonIntegral u * (Real.exp (-u 1) - 1)) * singleIonIntegral u := hmul
        _ = lam * (Real.exp (-u 1) - 1) := by field_simp [hI_pos.ne']
    have hsub : Real.exp (-u 1) - 1 = lam / 2 * singleIonIntegral u := by
      have hdiv := congrArg (fun z ↦ z / lam) hcancel
      have hne : lam ≠ 0 := hlam.ne'
      field_simp [hne] at hdiv ⊢
      linarith
    linarith
  have hlog := congrArg Real.log hexp
  rw [Real.log_exp] at hlog
  linarith

/-- Boundary blow-up `(1.09)`: `singleIonSol lam 1 → -∞` as `λ → ∞`. -/
theorem tendsto_singleIonSol_one :
    Tendsto (fun lam : ℝ ↦ singleIonSol lam 1) atTop atBot := by
  have h_top : Tendsto (fun lam : ℝ ↦ 1 + lam / 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const two_pos)
  have h_neg_log : Tendsto (fun lam : ℝ ↦ -Real.log (1 + lam / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp h_top)
  refine tendsto_atBot_mono' atTop ?_ h_neg_log
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hsol := singleIonSol_isSingleIonSol hlam
  rw [hsol.val_one_eq_neg_log hlam, neg_le_neg_iff]
  have h1 : 0 < 1 + lam / 2 := by linarith
  have h2 : 1 + lam / 2 ≤ 1 + lam / 2 * singleIonIntegral (singleIonSol lam) := by
    nlinarith [hsol.one_le_singleIonIntegral hlam, hlam]
  exact Real.log_le_log h1 h2

/-! ### Nonlinear eigenvalue problem `(1.10)` and limiting outer problem `(1.12)–(1.13)` -/

/-- The explicit solution `U_κ(r) = 2 log cos (√(κ / 2) * r)` of the nonlinear LBG eigenvalue
problem `(1.10)`. -/
noncomputable def lbgEigenSol (kappa r : ℝ) : ℝ :=
  2 * Real.log (Real.cos (Real.sqrt (kappa / 2) * r))

/-- Explicit defining formula for `lbgEigenSol`. -/
theorem lbgEigenSol_def (kappa r : ℝ) :
    lbgEigenSol kappa r = 2 * Real.log (Real.cos (Real.sqrt (kappa / 2) * r)) :=
  rfl

@[simp]
theorem lbgEigenSol_zero (kappa : ℝ) : lbgEigenSol kappa 0 = 0 := by
  simp [lbgEigenSol]

/-- For `0 ≤ κ < π ^ 2 / 2`, `lbgEigenSol kappa` solves `(1.10)`. -/
theorem lbgEigenSol_isLBGEigenSol {kappa : ℝ} (h0 : 0 ≤ kappa) (hlt : kappa < Real.pi ^ 2 / 2) :
    IsLBGEigenSol kappa (lbgEigenSol kappa) := by
  let θ : ℝ := Real.sqrt (kappa / 2)
  have hθ₀ : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ₁ : θ < Real.pi / 2 := by
    have hsq : θ ^ 2 < (Real.pi / 2) ^ 2 := by
      dsimp [θ]
      rw [Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [hθ₀, Real.pi_div_two_pos]
  have h2θ : 2 * θ ^ 2 = kappa := by
    dsimp [θ]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hlbg := isLBGEigenSol_two_mul_log_cos_mul hθ₀ hθ₁
  rw [h2θ] at hlbg
  have hfn : lbgEigenSol kappa = fun r ↦ 2 * Real.log (Real.cos (θ * r)) :=
    funext (lbgEigenSol_def kappa)
  rw [hfn]
  exact hlbg

/-- Uniqueness for `(1.10)`: for `0 < κ < π ^ 2 / 2`, any `IsLBGEigenSol kappa U` agrees with
`lbgEigenSol kappa` on `[0, 1]`. -/
theorem IsLBGEigenSol.eqOn_lbgEigenSol {kappa : ℝ} {U : ℝ → ℝ} (h : IsLBGEigenSol kappa U)
    (hpos : 0 < kappa) (hlt : kappa < Real.pi ^ 2 / 2) :
    EqOn U (lbgEigenSol kappa) (Icc 0 1) := by
  rw [isLBGEigenSol_iff] at h
  have hexp := lbg_exp_half_eq_cos_Icc zero_lt_one hpos h.1 h.2.1 h.2.2.1 h.2.2.2
  have hθ₀ : 0 ≤ Real.sqrt (kappa / 2) := Real.sqrt_nonneg _
  have hθ₁ : Real.sqrt (kappa / 2) < Real.pi / 2 := by
    have hsq : Real.sqrt (kappa / 2) ^ 2 < (Real.pi / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [hθ₀, Real.pi_div_two_pos]
  intro r hr
  have he := hexp r hr
  have hcos := cos_mul_pos_of_mem_Icc hθ₀ hθ₁ hr
  have hlog := congrArg Real.log he
  rw [Real.log_exp] at hlog
  rw [lbgEigenSol_def]
  linarith

/-- Nonexistence for `(1.10)` when `π ^ 2 / 2 ≤ κ`: no function satisfies
`IsLBGEigenSol kappa U` on `[0, 1]`. -/
theorem not_isLBGEigenSol_of_pi_sq_div_two_le {kappa : ℝ} (hle : Real.pi ^ 2 / 2 ≤ kappa)
    (U : ℝ → ℝ) : ¬ IsLBGEigenSol kappa U := by
  intro h
  rw [isLBGEigenSol_iff] at h
  have hpos : 0 < kappa := lt_of_lt_of_le (by positivity) hle
  have hexp := lbg_exp_half_eq_cos_Icc zero_lt_one hpos h.1 h.2.1 h.2.2.1 h.2.2.2
  let θ : ℝ := Real.sqrt (kappa / 2)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ_ge : Real.pi / 2 ≤ θ := by
    have hsq : (Real.pi / 2) ^ 2 ≤ θ ^ 2 := by
      dsimp [θ]
      rw [Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [Real.pi_div_two_pos, hθ_pos]
  let r₀ : ℝ := (Real.pi / 2) / θ
  have hr₀ : r₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hθ_pos]
    exact hθ_ge
  have hcos_zero : Real.exp (U r₀ / 2) = 0 := by
    rw [hexp r₀ hr₀]
    have hmul : θ * r₀ = Real.pi / 2 := by
      dsimp [r₀]
      field_simp [hθ_pos.ne']
    rw [hmul, Real.cos_pi_div_two]
  exact (Real.exp_pos (U r₀ / 2)).ne' hcos_zero

/-- Uniqueness for the limiting outer problem `(1.12)–(1.13)`: any `IsLimitingOuterSol U` agrees
with `limitOuterSol` on `[0, 1)`. -/
theorem IsLimitingOuterSol.eqOn_limitOuterSol {U : ℝ → ℝ} (h : IsLimitingOuterSol U) :
    EqOn U limitOuterSol (Ico 0 1) := by
  rw [isLimitingOuterSol_iff, isLBGEigenSolOnIco_iff] at h
  intro r hr
  let b : ℝ := (r + 1) / 2
  have hb_pos : 0 < b := by dsimp only [b]; linarith [hr.1]
  have hb_lt : b < 1 := by dsimp only [b]; linarith [hr.2]
  have hr_le : r ≤ b := by dsimp only [b]; linarith [hr.2]
  have hsub : Icc 0 b ⊆ Ico 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb_lt⟩
  have hC2 : ContDiffOn ℝ 2 U (Icc 0 b) := h.1.mono hsub
  have hd0 : derivWithin U (Icc 0 b) 0 = 0 := by
    have h_inter1 : Icc 0 b ∩ Iio b = Ico 0 b := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩
    have h_inter2 : Ico (0 : ℝ) 1 ∩ Iio b = Ico 0 b := by
      ext x
      simp only [mem_inter_iff, mem_Ico, mem_Iio]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hb_lt⟩, h2⟩⟩
    calc
      derivWithin U (Icc 0 b) 0
          = derivWithin U (Icc 0 b ∩ Iio b) 0 :=
            (derivWithin_inter (Iio_mem_nhds hb_pos)).symm
      _ = derivWithin U (Ico 0 b) 0 := by rw [h_inter1]
      _ = derivWithin U (Ico (0 : ℝ) 1 ∩ Iio b) 0 := by rw [h_inter2]
      _ = derivWithin U (Ico (0 : ℝ) 1) 0 :=
            derivWithin_inter (Iio_mem_nhds hb_pos)
      _ = 0 := h.2.2.1
  have hode : ∀ x ∈ Ioo 0 b,
      -iteratedDerivWithin 2 U (Icc 0 b) x = (Real.pi ^ 2 / 2) * Real.exp (-U x) := by
    intro x hx
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hb_lt⟩
    have hmem1 : Icc 0 b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hmem2 : Ico (0 : ℝ) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_oo) Ioo_subset_Ico_self
    have hit1 : iteratedDerivWithin 2 U (Icc 0 b) x = deriv (deriv U) x := by
      rw [iteratedDerivWithin_succ (n := 1), derivWithin_of_mem_nhds hmem1]
      have hev : iteratedDerivWithin 1 U (Icc 0 b) =ᶠ[𝓝 x] deriv U := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        rw [iteratedDerivWithin_one]
        exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      exact hev.deriv_eq
    have hit2 : iteratedDerivWithin 2 U (Ico 0 1) x = deriv (deriv U) x := by
      rw [iteratedDerivWithin_succ (n := 1), derivWithin_of_mem_nhds hmem2]
      have hev : iteratedDerivWithin 1 U (Ico 0 1) =ᶠ[𝓝 x] deriv U := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx.1, hx.2.trans hb_lt⟩] with y hy
        rw [iteratedDerivWithin_one]
        exact derivWithin_of_mem_nhds
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) Ioo_subset_Ico_self)
      exact hev.deriv_eq
    rw [hit1, ← hit2]
    exact h.2.2.2 x hx_oo
  have hκ_pos : 0 < Real.pi ^ 2 / 2 := by positivity
  have hexp := lbg_exp_half_eq_cos_Icc hb_pos hκ_pos hC2 h.2.1 hd0 hode r ⟨hr.1, hr_le⟩
  have hsqrt : Real.sqrt ((Real.pi ^ 2 / 2) / 2) = Real.pi / 2 := by
    rw [show (Real.pi ^ 2 / 2) / 2 = (Real.pi / 2) ^ 2 by ring]
    exact Real.sqrt_sq Real.pi_div_two_pos.le
  rw [hsqrt] at hexp
  have hlog := congrArg Real.log hexp
  rw [Real.log_exp] at hlog
  rw [limitOuterSol_def]
  linarith

private lemma limitOuterSol_hasDerivAt {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt limitOuterSol (-Real.pi * Real.tan (Real.pi / 2 * r)) r := by
  have hcos : Real.cos (Real.pi / 2 * r) ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo ?_).ne'
    refine ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos, hr.1]
    · nlinarith [Real.pi_pos, hr.2]
  have hfn : limitOuterSol = fun x ↦ 2 * Real.log (Real.cos (Real.pi / 2 * x)) :=
    funext limitOuterSol_def
  rw [hfn]
  have hinner : HasDerivAt (fun x ↦ Real.pi / 2 * x) (Real.pi / 2) r := by
    simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
  have hlog := (hinner.cos).log hcos
  convert hlog.const_mul (2 : ℝ) using 1
  rw [Real.tan_eq_sin_div_cos]
  ring

/-- Derivative of `limitOuterSol` within `[0, 1)` on `[0, 1)`. -/
theorem limitOuterSol_derivWithin {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    derivWithin limitOuterSol (Ico 0 1) r = -Real.pi * Real.tan (Real.pi / 2 * r) := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  exact (limitOuterSol_hasDerivAt hr').hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ico (0 : ℝ) 1 r hr)

/-- Derivative of `limitOuterSol` within `[0, 1]` on `[0, 1)`. -/
theorem limitOuterSol_derivWithin_Icc {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    derivWithin limitOuterSol (Icc 0 1) r = -Real.pi * Real.tan (Real.pi / 2 * r) := by
  rw [derivWithin_Icc_eq_Ico hr.2]
  exact limitOuterSol_derivWithin hr

/-- Ordinary derivative of `limitOuterSol` on `[0, 1)`. -/
theorem limitOuterSol_deriv {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    deriv limitOuterSol r = -Real.pi * Real.tan (Real.pi / 2 * r) := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  exact (limitOuterSol_hasDerivAt hr').deriv

private lemma tendsto_pi_div_two_mul_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ Real.pi / 2 * r) (𝓝[<] 1) (𝓝[<] (Real.pi / 2)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun r : ℝ ↦ Real.pi / 2 * r) :=
      continuous_const.mul continuous_id
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change Real.pi / 2 * r < Real.pi / 2
    nlinarith [Real.pi_pos, mem_Iio.mp hr]

/-- Boundary blow-up of the limiting outer solution: `limitOuterSol r → -∞` as `r → 1⁻`. -/
theorem tendsto_limitOuterSol_at_one : Tendsto limitOuterSol (𝓝[<] 1) atBot := by
  have hcos : Tendsto (fun r : ℝ ↦ Real.cos (Real.pi / 2 * r)) (𝓝[<] 1) (𝓝[>] 0) :=
    Real.tendsto_cos_pi_div_two.comp tendsto_pi_div_two_mul_nhdsLT_one
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (Real.cos (Real.pi / 2 * r))) (𝓝[<] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hcos
  have hfn : limitOuterSol = fun x ↦ 2 * Real.log (Real.cos (Real.pi / 2 * x)) :=
    funext limitOuterSol_def
  rw [hfn]
  exact hlog.const_mul_atBot two_pos

/-- Boundary blow-up of the derivative of the limiting outer solution:
`deriv limitOuterSol r → -∞` as `r → 1⁻`. -/
theorem tendsto_deriv_limitOuterSol_at_one :
    Tendsto (deriv limitOuterSol) (𝓝[<] 1) atBot := by
  have htan : Tendsto (fun r : ℝ ↦ -Real.pi * Real.tan (Real.pi / 2 * r)) (𝓝[<] 1) atBot :=
    (Real.tendsto_tan_pi_div_two.comp tendsto_pi_div_two_mul_nhdsLT_one).const_mul_atTop_of_neg
      (neg_lt_zero.mpr Real.pi_pos)
  refine htan.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (limitOuterSol_deriv (Ioo_subset_Ico_self hr)).symm

end Papers.arxiv_2105_06626
