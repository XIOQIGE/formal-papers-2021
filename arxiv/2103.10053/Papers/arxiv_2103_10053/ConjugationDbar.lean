module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.ConjugationDefs
import Papers.arxiv_2103_10053.SobolevHolder
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutations of Proposition 4.1(4, 6)

This module formalizes the refutations of items 4 and 6 of `Proposition 4.1` (`HDE.tex:574–600`)
in Lin Deng and Zhenyun Qin, *"Soliton resolution for the Harry Dym equation with weighted Sobolev
initial data"* (`arXiv:2103.10053v1`):

- Item 4 (`HDE.tex:574–581`): under `IsAdmissibleReflection r lam0`, $\eta(0) = -\nu < 0$, so
  $\eta(s) / s^2$ is not `IntervalIntegrable` on $[-\lambda_0, \lambda_0]$
  (`refute_prop4_1_item4_integrability`).
- Item 6 (`HDE.tex:586–599`): because $\eta(\pm\lambda_0) = 0$, the ray model
  $T_0(\lambda_0)(\lambda - \lambda_0)^{i\eta(\lambda_0)}$ is constant along
  $\lambda = \lambda_0 + \rho$ ($\rho > 0$), while $\delta(\lambda_0 + \rho)$ carries the
  uncancelled oscillatory factor $(\rho / (2\lambda_0 + \rho))^{i\nu}$, refuting the
  $O(|\lambda - \lambda_0|^{1/2})$ bound (`refute_prop4_1_item6_ray_asymptotic`).

## Main declarations

- `Papers.«arxiv-2103.10053».refute_prop4_1_item4_integrability`: disproof of `Proposition 4.1(4)`.
- `Papers.«arxiv-2103.10053».refute_prop4_1_item6_ray_asymptotic`: disproof of `Proposition 4.1(6)`.
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Filter MeasureTheory Set

/-- **Disproof of `Proposition 4.1(4)` (`HDE.tex:574–581`)**:
under all standing Section 4 hypotheses (`IsAdmissibleReflection r lam0`), $\eta(0) = -\nu < 0$, so
the integrand $s \mapsto \eta(s) / s^2$ defining $T_1$ in (4.13) (`HDE.tex:580`) is **not**
interval-integrable on $[-\lambda_0, \lambda_0]$. -/
theorem refute_prop4_1_item4_integrability {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) :
    ¬ IntervalIntegrable (fun s : ℝ ↦ etaFunc r lam0 s / s ^ 2) volume (-lam0) lam0 := by
  rcases (isAdmissibleReflection_iff r lam0).mp hr with
    ⟨hlam0, _, hr_cont, _, hr0, hr_lt1, hnu_pos⟩
  intro hint
  have hint_on : IntegrableOn (fun s : ℝ ↦ etaFunc r lam0 s / s ^ 2)
      (Ioc (-lam0) lam0) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint
  have heta_cont : Continuous (etaFunc r lam0) := by
    rw [show etaFunc r lam0 = fun s : ℝ ↦
        -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2))
        from funext (etaFunc_apply r lam0)]
    have hden_pos : 0 < 1 - ‖r lam0‖ ^ 2 := by nlinarith [norm_nonneg (r lam0), hr_lt1 lam0]
    refine continuous_const.mul (Real.continuousOn_log.comp_continuous ?_ fun s ↦ ?_)
    · exact (continuous_const.sub ((continuous_norm.comp hr_cont).pow 2)).div_const _
    · exact (div_pos (by nlinarith [norm_nonneg (r s), hr_lt1 s]) hden_pos).ne'
  have heta0 : etaFunc r lam0 0 = -nuParam r lam0 := etaFunc_eval_zero hr0
  have hlt0 : etaFunc r lam0 0 < -(nuParam r lam0 / 2) := by linarith
  have hnhds : {s : ℝ | etaFunc r lam0 s < -(nuParam r lam0 / 2)} ∈ nhds (0 : ℝ) :=
    (isOpen_lt heta_cont continuous_const).mem_nhds hlt0
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ₀, hδ₀_pos, hball⟩
  let δ : ℝ := min (δ₀ / 2) lam0
  have hδ_pos : 0 < δ := lt_min (by positivity) hlam0
  have hδ_le_lam0 : δ ≤ lam0 := min_le_right _ _
  have hsub_Ioc : Ioc 0 δ ⊆ Ioc (-lam0) lam0 := fun s hs ↦
    ⟨by linarith [hs.1], le_trans hs.2 hδ_le_lam0⟩
  let c : ℝ := nuParam r lam0 / (2 * δ)
  have hc_pos : 0 < c := div_pos hnu_pos (by positivity)
  have hinv_int : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioc 0 δ) volume := by
    have hdiv_int : IntegrableOn (fun s : ℝ ↦ c⁻¹ * ‖etaFunc r lam0 s / s ^ 2‖)
        (Ioc 0 δ) volume :=
      (hint_on.mono_set hsub_Ioc).norm.const_mul c⁻¹
    refine hdiv_int.mono' measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    have hs_pos : 0 < s := hs.1
    have hs_le : s ≤ δ := hs.2
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      have hle : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
    have heta_lt : etaFunc r lam0 s < -(nuParam r lam0 / 2) := hball hs_ball
    have habs_eta : nuParam r lam0 / 2 ≤ |etaFunc r lam0 s| := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), Real.norm_eq_abs, abs_div,
      abs_of_pos (sq_pos_of_pos hs_pos)]
    have h1 : nuParam r lam0 / (2 * δ) * s⁻¹ ≤ nuParam r lam0 / 2 / s ^ 2 := by
      rw [← div_eq_mul_inv, div_div, div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h2 : nuParam r lam0 / 2 / s ^ 2 ≤ |etaFunc r lam0 s| / s ^ 2 :=
      div_le_div_of_nonneg_right habs_eta (sq_nonneg s)
    have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc_pos
    have hmul : c * s⁻¹ ≤ |etaFunc r lam0 s| / s ^ 2 := le_trans h1 h2
    calc
      s⁻¹ = c⁻¹ * (c * s⁻¹) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (|etaFunc r lam0 s| / s ^ 2) := mul_le_mul_of_nonneg_left hmul hc_inv.le
  let M : ℝ := ∫ s in Ioc 0 δ, s⁻¹
  let ε : ℝ := δ * Real.exp (-(max M 0 + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < δ := by
    have hexp : Real.exp (-(max M 0 + 1)) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith [le_max_left M 0, le_max_right M 0])
    rw [Real.exp_zero] at hexp
    nlinarith
  have hftc_log : ∫ s in ε..δ, s⁻¹ = Real.log δ - Real.log ε := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) ?_
    · rw [Set.uIcc_of_le hε_lt.le] at hs
      exact Real.hasDerivAt_log (by linarith [hs.1, hε_pos])
    · refine (ContinuousOn.inv₀ continuous_id'.continuousOn fun s hs ↦ ?_).intervalIntegrable
      rw [Set.uIcc_of_le hε_lt.le] at hs
      linarith [hs.1, hε_pos]
  have hval : Real.log δ - Real.log ε = max M 0 + 1 := by
    dsimp [ε]
    rw [Real.log_mul hδ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hle_M : ∫ s in ε..δ, s⁻¹ ≤ M := by
    rw [intervalIntegral.integral_of_le hε_lt.le]
    refine setIntegral_mono_set hinv_int ?_ ?_
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ inv_nonneg.mpr hs.1.le
    · exact Filter.Eventually.of_forall fun s hs ↦ ⟨lt_trans hε_pos hs.1, hs.2⟩
  linarith [hftc_log, hval, hle_M, le_max_left M 0]

private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hd : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (s : ℂ))) (I * Complex.exp (I * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
      (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ)) I t := by
      simpa using h1.const_mul I
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (s : ℂ)))
        (Complex.exp (I * (t : ℂ)) * I) t :=
      (Complex.hasDerivAt_exp (I * (t : ℂ))).comp t hlin
    exact hexp_d.congr_deriv (mul_comm _ _)
  have hcont : Continuous (fun t : ℝ ↦ I * Complex.exp (I * (t : ℂ))) := by fun_prop
  have hftc : ∫ t in (0 : ℝ)..x, I * Complex.exp (I * (t : ℂ)) =
      Complex.exp (I * (x : ℂ)) - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  rw [← hftc]
  have hnorm1 : ∀ t ∈ Set.uIoc 0 x, ‖I * Complex.exp (I * (t : ℂ))‖ ≤ (1 : ℝ) := by
    intro t _
    rw [norm_mul, norm_I, one_mul, mul_comm I (t : ℂ), Complex.norm_exp_ofReal_mul_I]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hnorm1

private lemma abs_log_sub_log_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ m⁻¹ * |a - b| := by
  have hle : ∀ {u v : ℝ}, m ≤ u → u ≤ v → Real.log v - Real.log u ≤ m⁻¹ * (v - u) := by
    intro u v hu huv
    have hu_pos : 0 < u := lt_of_lt_of_le hm hu
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hlog
    have hdiv : v / u - 1 = (v - u) * u⁻¹ := by field_simp [hu_pos.ne']
    have hinv : u⁻¹ ≤ m⁻¹ := inv_anti₀ hm hu
    rw [hdiv] at hlog
    calc
      Real.log v - Real.log u ≤ (v - u) * u⁻¹ := hlog
      _ ≤ (v - u) * m⁻¹ := mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr huv)
      _ = m⁻¹ * (v - u) := mul_comm _ _
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hm ha) hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hm hb) hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hb hba

private lemma exists_etaFunc_holder_and_cauchy_small {r : ℝ → ℂ} {lam0 : ℝ}
    (hlam0 : 0 < lam0) (hr_h11 : MemWeightedH11 r) (hr_cont : Continuous r)
    (hr_lt1 : ∀ s : ℝ, ‖r s‖ < 1) :
    ∃ rJ > 0, ∀ ρ₁ ∈ Ioo 0 rJ, ∀ ρ₂ ∈ Ioo 0 rJ,
      |(∫ s in (-lam0)..lam0, etaFunc r lam0 s / (s - (lam0 + ρ₁))) -
        (∫ s in (-lam0)..lam0, etaFunc r lam0 s / (s - (lam0 + ρ₂)))| ≤ 1 / 4 := by
  have heta_lam0 : etaFunc r lam0 lam0 = 0 := etaFunc_eval_lam0 (hr_lt1 lam0)
  have heta_cont : Continuous (etaFunc r lam0) := by
    rw [show etaFunc r lam0 = fun s : ℝ ↦
        -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2))
        from funext (etaFunc_apply r lam0)]
    have hden_pos : 0 < 1 - ‖r lam0‖ ^ 2 := by nlinarith [norm_nonneg (r lam0), hr_lt1 lam0]
    refine continuous_const.mul (Real.continuousOn_log.comp_continuous ?_ fun s ↦ ?_)
    · exact (continuous_const.sub ((continuous_norm.comp hr_cont).pow 2)).div_const _
    · exact (div_pos (by nlinarith [norm_nonneg (r s), hr_lt1 s]) hden_pos).ne'
  obtain ⟨Cr, hCr_nn, hCr⟩ :=
    reflection_halfHolder_of_memWeightedH11 hlam0.le hr_h11 hr_cont.continuousOn
  have hg_cont : ContinuousOn (fun s : ℝ ↦ 1 - ‖r s‖ ^ 2) (Icc (-lam0) lam0) :=
    (continuous_const.sub ((continuous_norm.comp hr_cont).pow 2)).continuousOn
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨lam0, ⟨by linarith, le_rfl⟩⟩ hg_cont
  let m : ℝ := 1 - ‖r s₀‖ ^ 2
  have hm_pos : 0 < m := by nlinarith [norm_nonneg (r s₀), hr_lt1 s₀]
  let Cη : ℝ := max (m⁻¹ * Cr / Real.pi) 1
  have hCη_pos : 0 < Cη := lt_of_lt_of_le one_pos (le_max_right _ 1)
  have heta_holder_pair : ∀ x ∈ Icc (-lam0) lam0, ∀ y ∈ Icc (-lam0) lam0,
      |etaFunc r lam0 x - etaFunc r lam0 y| ≤ Cη * Real.sqrt |x - y| := by
    intro x hx y hy
    have hgx_pos : 0 < 1 - ‖r x‖ ^ 2 := by nlinarith [norm_nonneg (r x), hr_lt1 x]
    have hgy_pos : 0 < 1 - ‖r y‖ ^ 2 := by nlinarith [norm_nonneg (r y), hr_lt1 y]
    have hden_pos : 0 < 1 - ‖r lam0‖ ^ 2 := by nlinarith [norm_nonneg (r lam0), hr_lt1 lam0]
    have heta_sub : etaFunc r lam0 x - etaFunc r lam0 y =
        -(1 / (2 * Real.pi)) *
          (Real.log (1 - ‖r x‖ ^ 2) - Real.log (1 - ‖r y‖ ^ 2)) := by
      simp only [etaFunc_apply]
      rw [Real.log_div hgx_pos.ne' hden_pos.ne', Real.log_div hgy_pos.ne' hden_pos.ne']
      ring
    rw [heta_sub, abs_mul, abs_neg, abs_of_pos (show 0 < 1 / (2 * Real.pi) by positivity)]
    have hlog_le : |Real.log (1 - ‖r x‖ ^ 2) - Real.log (1 - ‖r y‖ ^ 2)| ≤
        m⁻¹ * |(1 - ‖r x‖ ^ 2) - (1 - ‖r y‖ ^ 2)| :=
      abs_log_sub_log_le hm_pos (hs₀_min hx) (hs₀_min hy)
    have hdiff_g : |(1 - ‖r x‖ ^ 2) - (1 - ‖r y‖ ^ 2)| ≤ 2 * (Cr * Real.sqrt |x - y|) := by
      have heq : (1 - ‖r x‖ ^ 2) - (1 - ‖r y‖ ^ 2) =
          (‖r y‖ - ‖r x‖) * (‖r y‖ + ‖r x‖) := by ring
      rw [heq, abs_mul]
      have hsum_le : |‖r y‖ + ‖r x‖| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        linarith [hr_lt1 x, hr_lt1 y]
      have hsub_le : |‖r y‖ - ‖r x‖| ≤ Cr * Real.sqrt |x - y| := by
        calc
          |‖r y‖ - ‖r x‖| ≤ ‖r y - r x‖ := abs_norm_sub_norm_le _ _
          _ = ‖r x - r y‖ := norm_sub_rev _ _
          _ ≤ Cr * Real.sqrt |x - y| := hCr x hx y hy
      calc
        |‖r y‖ - ‖r x‖| * |‖r y‖ + ‖r x‖| ≤ (Cr * Real.sqrt |x - y|) * 2 :=
          mul_le_mul hsub_le hsum_le (abs_nonneg _) (mul_nonneg hCr_nn (Real.sqrt_nonneg _))
        _ = 2 * (Cr * Real.sqrt |x - y|) := by ring
    have hpi_le : (1 / (2 * Real.pi)) * (m⁻¹ * (2 * (Cr * Real.sqrt |x - y|))) =
        (m⁻¹ * Cr / Real.pi) * Real.sqrt |x - y| := by
      field_simp [Real.pi_pos.ne']
    calc
      (1 / (2 * Real.pi)) * |Real.log (1 - ‖r x‖ ^ 2) - Real.log (1 - ‖r y‖ ^ 2)|
        ≤ (1 / (2 * Real.pi)) * (m⁻¹ * |(1 - ‖r x‖ ^ 2) - (1 - ‖r y‖ ^ 2)|) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * (m⁻¹ * (2 * (Cr * Real.sqrt |x - y|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_g (by positivity))
            (by positivity)
      _ = (m⁻¹ * Cr / Real.pi) * Real.sqrt |x - y| := hpi_le
      _ ≤ Cη * Real.sqrt |x - y| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have heta_holder : ∀ s ∈ Icc (-lam0) lam0,
      |etaFunc r lam0 s| ≤ Cη * Real.sqrt (lam0 - s) := by
    intro s hs
    have h := heta_holder_pair s hs lam0 ⟨by linarith, le_rfl⟩
    rwa [heta_lam0, sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h
  let δ : ℝ := min (lam0 / 2) (1 / (1024 * Cη ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ lam0 / 2 := min_le_left _ _
  have hCηδ : 4 * Cη * Real.sqrt δ ≤ 1 / 8 := by
    have hle : δ ≤ 1 / (1024 * Cη ^ 2) := min_le_right _ _
    have hsq : Real.sqrt δ ≤ 1 / (32 * Cη) := by
      calc
        Real.sqrt δ ≤ Real.sqrt (1 / (1024 * Cη ^ 2)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt ((1 / (32 * Cη)) ^ 2) := by congr 1; ring
        _ = 1 / (32 * Cη) := Real.sqrt_sq (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * Cη by positivity)
    have hsimp : 4 * Cη * (1 / (32 * Cη)) = 1 / 8 := by field_simp [hCη_pos.ne']; ring
    linarith
  let Mη : ℝ := Cη * Real.sqrt (2 * lam0)
  have hMη_pos : 0 < Mη := mul_pos hCη_pos (Real.sqrt_pos.mpr (by linarith))
  let K : ℝ := (2 * lam0) * Mη / δ ^ 2
  have hK_pos : 0 < K := by positivity
  refine ⟨(1 / 8) / K, by positivity, fun ρ₁ hρ₁ ρ₂ hρ₂ ↦ ?_⟩
  have hcont_diff : ∀ ρ > 0, ContinuousOn
      (fun s : ℝ ↦ etaFunc r lam0 s / (s - (lam0 + ρ))) (Set.uIcc (-lam0) lam0) := by
    intro ρ hρ
    refine heta_cont.continuousOn.div
      (continuous_id'.sub continuous_const).continuousOn fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    dsimp
    linarith [hs.2]
  have hi1 : IntervalIntegrable
      (fun s : ℝ ↦ etaFunc r lam0 s / (s - (lam0 + ρ₁))) volume (-lam0) lam0 :=
    (hcont_diff ρ₁ hρ₁.1).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun s : ℝ ↦ etaFunc r lam0 s / (s - (lam0 + ρ₂))) volume (-lam0) lam0 :=
    (hcont_diff ρ₂ hρ₂.1).intervalIntegrable
  let mid : ℝ := lam0 - δ
  have hmid1 : -lam0 ≤ mid := by linarith
  have hmid2 : mid ≤ lam0 := by linarith
  have hint_diff : IntervalIntegrable
      (fun s : ℝ ↦ etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
        etaFunc r lam0 s / (s - (lam0 + ρ₂))) volume (-lam0) lam0 := hi1.sub hi2
  have hsub_left : Set.uIcc (-lam0) mid ⊆ Set.uIcc (-lam0) lam0 := by
    rw [Set.uIcc_of_le hmid1, Set.uIcc_of_le (by linarith)]
    exact fun s hs ↦ ⟨hs.1, le_trans hs.2 hmid2⟩
  have hsub_right : Set.uIcc mid lam0 ⊆ Set.uIcc (-lam0) lam0 := by
    rw [Set.uIcc_of_le hmid2, Set.uIcc_of_le (by linarith)]
    exact fun s hs ↦ ⟨le_trans hmid1 hs.1, hs.2⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint_diff.mono_set hsub_left) (hint_diff.mono_set hsub_right)).symm
  rw [(intervalIntegral.integral_sub hi1 hi2).symm, hsplit]
  have hb_left : |∫ s in (-lam0)..mid,
      (etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
        etaFunc r lam0 s / (s - (lam0 + ρ₂)))| ≤ 1 / 8 := by
    have hpt : ∀ s ∈ Set.uIoc (-lam0) mid,
        ‖etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
          etaFunc r lam0 s / (s - (lam0 + ρ₂))‖ ≤ (Mη / δ ^ 2) * |ρ₁ - ρ₂| := by
      intro s hs
      rw [Set.uIoc_of_le hmid1] at hs
      have hsIcc : s ∈ Icc (-lam0) lam0 := ⟨hs.1.le, le_trans hs.2 hmid2⟩
      have hden1 : δ ≤ lam0 + ρ₁ - s := by linarith [hs.2, hρ₁.1]
      have hden2 : δ ≤ lam0 + ρ₂ - s := by linarith [hs.2, hρ₂.1]
      have hd1_pos : 0 < lam0 + ρ₁ - s := lt_of_lt_of_le hδ_pos hden1
      have hd2_pos : 0 < lam0 + ρ₂ - s := lt_of_lt_of_le hδ_pos hden2
      have hd1_ne : s - (lam0 + ρ₁) ≠ 0 := by linarith
      have hd2_ne : s - (lam0 + ρ₂) ≠ 0 := by linarith
      have hfrac : etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
          etaFunc r lam0 s / (s - (lam0 + ρ₂)) =
          etaFunc r lam0 s * (ρ₁ - ρ₂) / ((s - (lam0 + ρ₁)) * (s - (lam0 + ρ₂))) := by
        field_simp [hd1_ne, hd2_ne]
        ring
      rw [Real.norm_eq_abs, hfrac, abs_div, abs_mul, abs_mul,
        abs_sub_comm s (lam0 + ρ₁), abs_of_pos hd1_pos,
        abs_sub_comm s (lam0 + ρ₂), abs_of_pos hd2_pos]
      have heta_bound : |etaFunc r lam0 s| ≤ Mη := by
        calc
          |etaFunc r lam0 s| ≤ Cη * Real.sqrt (lam0 - s) := heta_holder s hsIcc
          _ ≤ Cη * Real.sqrt (2 * lam0) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hsIcc.1])) hCη_pos.le
      have hprod_den : δ ^ 2 ≤ (lam0 + ρ₁ - s) * (lam0 + ρ₂ - s) := by nlinarith
      calc
        |etaFunc r lam0 s| * |ρ₁ - ρ₂| / ((lam0 + ρ₁ - s) * (lam0 + ρ₂ - s))
          ≤ (Mη * |ρ₁ - ρ₂|) / ((lam0 + ρ₁ - s) * (lam0 + ρ₂ - s)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right heta_bound (abs_nonneg _))
              (mul_pos hd1_pos hd2_pos).le
        _ ≤ (Mη * |ρ₁ - ρ₂|) / δ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_den
        _ = (Mη / δ ^ 2) * |ρ₁ - ρ₂| := by ring
    have hlen := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ mid - (-lam0) by linarith)] at hlen
    have hr_diff : |ρ₁ - ρ₂| ≤ (1 / 8) / K := by
      rw [abs_le]
      exact ⟨by linarith [hρ₁.1, hρ₂.2], by linarith [hρ₁.2, hρ₂.1]⟩
    calc
      |∫ s in (-lam0)..mid,
          (etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
            etaFunc r lam0 s / (s - (lam0 + ρ₂)))|
        ≤ (Mη / δ ^ 2) * |ρ₁ - ρ₂| * (mid - (-lam0)) := hlen
      _ ≤ (Mη / δ ^ 2) * ((1 / 8) / K) * (2 * lam0) := by
          have hfac1 : (Mη / δ ^ 2) * |ρ₁ - ρ₂| ≤ (Mη / δ ^ 2) * ((1 / 8) / K) :=
            mul_le_mul_of_nonneg_left hr_diff (by positivity)
          exact mul_le_mul hfac1 (by dsimp [mid]; linarith [hδ_pos])
            (by linarith [hmid1]) (by positivity)
      _ = 1 / 8 := by dsimp [K]; field_simp [hlam0.ne', hMη_pos.ne', hδ_pos.ne']
  have hb_right : |∫ s in mid..lam0,
      (etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
        etaFunc r lam0 s / (s - (lam0 + ρ₂)))| ≤ 1 / 8 := by
    obtain ⟨hint_sqrt, hval_sqrt⟩ := abs_rpow_neg_half_intervalIntegrable hδ_pos.le
    have hint_maj : IntervalIntegrable
        (fun s : ℝ ↦ (2 * Cη) * (Real.sqrt (lam0 - s))⁻¹) volume mid lam0 := by
      have hcomp := (hint_sqrt.comp_sub_left lam0).symm
      have hsub_0 : lam0 - 0 = lam0 := sub_zero lam0
      rw [hsub_0] at hcomp
      exact hcomp.const_mul (2 * Cη)
    have hint_right : IntervalIntegrable
        (fun s : ℝ ↦ etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
          etaFunc r lam0 s / (s - (lam0 + ρ₂))) volume mid lam0 :=
      hint_diff.mono_set hsub_right
    have hpt : ∀ s ∈ Icc mid lam0,
        ‖etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
          etaFunc r lam0 s / (s - (lam0 + ρ₂))‖ ≤
          (2 * Cη) * (Real.sqrt (lam0 - s))⁻¹ := by
      intro s hs
      have hsIcc : s ∈ Icc (-lam0) lam0 := ⟨le_trans hmid1 hs.1, hs.2⟩
      have hterm : ∀ ρ > 0, |etaFunc r lam0 s / (s - (lam0 + ρ))| ≤
          Cη * (Real.sqrt (lam0 - s))⁻¹ := by
        intro ρ hρ
        rcases eq_or_lt_of_le hs.2 with rfl | hslt
        · simp [heta_lam0]
        · have hsub_pos : 0 < lam0 - s := sub_pos.mpr hslt
          have hden_pos : 0 < lam0 + ρ - s := by linarith
          rw [abs_div, abs_sub_comm s (lam0 + ρ), abs_of_pos hden_pos]
          have h1 : |etaFunc r lam0 s| / (lam0 + ρ - s) ≤
              (Cη * Real.sqrt (lam0 - s)) / (lam0 - s) := by
            calc
              |etaFunc r lam0 s| / (lam0 + ρ - s) ≤ |etaFunc r lam0 s| / (lam0 - s) :=
                div_le_div_of_nonneg_left (abs_nonneg _) hsub_pos (by linarith)
              _ ≤ (Cη * Real.sqrt (lam0 - s)) / (lam0 - s) :=
                div_le_div_of_nonneg_right (heta_holder s hsIcc) hsub_pos.le
          have hsqrt_pos : 0 < Real.sqrt (lam0 - s) := Real.sqrt_pos.mpr hsub_pos
          have h2 : (Cη * Real.sqrt (lam0 - s)) / (lam0 - s) =
              Cη * (Real.sqrt (lam0 - s))⁻¹ := by
            have hsq : Real.sqrt (lam0 - s) * Real.sqrt (lam0 - s) = lam0 - s :=
              Real.mul_self_sqrt hsub_pos.le
            calc
              (Cη * Real.sqrt (lam0 - s)) / (lam0 - s)
                = (Cη * Real.sqrt (lam0 - s)) /
                    (Real.sqrt (lam0 - s) * Real.sqrt (lam0 - s)) := by rw [hsq]
              _ = Cη * (Real.sqrt (lam0 - s))⁻¹ := by field_simp [hsqrt_pos.ne']
          linarith
      rw [Real.norm_eq_abs]
      calc
        |etaFunc r lam0 s / (s - (lam0 + ρ₁)) - etaFunc r lam0 s / (s - (lam0 + ρ₂))|
          ≤ |etaFunc r lam0 s / (s - (lam0 + ρ₁))| + |etaFunc r lam0 s / (s - (lam0 + ρ₂))| :=
            abs_sub _ _
        _ ≤ Cη * (Real.sqrt (lam0 - s))⁻¹ + Cη * (Real.sqrt (lam0 - s))⁻¹ :=
            add_le_add (hterm ρ₁ hρ₁.1) (hterm ρ₂ hρ₂.1)
        _ = (2 * Cη) * (Real.sqrt (lam0 - s))⁻¹ := by ring
    have hnorm_le : ‖∫ s in mid..lam0,
        (etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
          etaFunc r lam0 s / (s - (lam0 + ρ₂)))‖ ≤
        ∫ s in mid..lam0, ‖etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
          etaFunc r lam0 s / (s - (lam0 + ρ₂))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hmid2
    have hmono : ∫ s in mid..lam0, ‖etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
          etaFunc r lam0 s / (s - (lam0 + ρ₂))‖ ≤
        ∫ s in mid..lam0, (2 * Cη) * (Real.sqrt (lam0 - s))⁻¹ := by
      refine intervalIntegral.integral_mono_on hmid2 hint_right.norm hint_maj hpt
    have hcomp_val : ∫ s in mid..lam0, (2 * Cη) * (Real.sqrt (lam0 - s))⁻¹ =
        4 * Cη * Real.sqrt δ := by
      rw [intervalIntegral.integral_const_mul]
      have hsub_val : ∫ s in mid..lam0, (Real.sqrt (lam0 - s))⁻¹ =
          ∫ t in (0 : ℝ)..δ, (Real.sqrt t)⁻¹ := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun t : ℝ ↦ (Real.sqrt t)⁻¹) lam0 (a := mid) (b := lam0)
        simpa [mid] using h
      rw [hsub_val, hval_sqrt]
      ring
    rw [Real.norm_eq_abs] at hnorm_le
    linarith [hnorm_le, hmono, hcomp_val, hCηδ]
  linarith [abs_add_le
    (∫ s in (-lam0)..mid, (etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
      etaFunc r lam0 s / (s - (lam0 + ρ₂))))
    (∫ s in mid..lam0, (etaFunc r lam0 s / (s - (lam0 + ρ₁)) -
      etaFunc r lam0 s / (s - (lam0 + ρ₂)))), hb_left, hb_right]

/-- **Disproof of `Proposition 4.1(6)` (`HDE.tex:586–599`)**:
under all standing Section 4 hypotheses (`IsAdmissibleReflection r lam0`) and for any finite set of
upper-half-plane poles `poles` ($\mathrm{Im} z > 0$), along the ray
$\lambda = \lambda_0 + \rho$ ($\rho > 0$, $\omega = 0$), there exist **no** constant
$T_0 \in \mathbb{C}$, $C \in \mathbb{R}$, and radius $\rho_0 > 0$ satisfying
$\|T(\lambda_0 + \rho, \lambda_0) - T_0 (\rho)^{i \eta(\lambda_0)}\| \le C \sqrt{\rho}$ for all
$\rho \in (0, \rho_0)$. -/
theorem refute_prop4_1_item6_ray_asymptotic {poles : Finset ℂ}
    (hpoles : ∀ z ∈ poles, 0 < z.im) {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) :
    ¬ ∃ (T₀ : ℂ) (C ρ₀ : ℝ), 0 < ρ₀ ∧
        ∀ ρ ∈ Ioo 0 ρ₀,
          ‖conjugationT poles r lam0 ((lam0 + ρ : ℝ) : ℂ) -
            T₀ * ((ρ : ℂ) ^ (I * (etaFunc r lam0 lam0 : ℂ)))‖ ≤ C * Real.sqrt ρ := by
  classical
  rcases (isAdmissibleReflection_iff r lam0).mp hr with
    ⟨hlam0, hr_h11, hr_cont, _, _, hr_lt1, hnu_pos⟩
  rintro ⟨T₀, C, ρ₀, hρ₀_pos, hbound⟩
  have heta_lam0 : etaFunc r lam0 lam0 = 0 := etaFunc_eval_lam0 (hr_lt1 lam0)
  have htend_T : Tendsto (fun ρ : ℝ ↦ conjugationT poles r lam0 ((lam0 + ρ : ℝ) : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds T₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r1 : ℝ := min ρ₀ ((ε / (max C 0 + 1)) ^ 2)
    have hr1_pos : 0 < r1 := lt_min hρ₀_pos (sq_pos_of_pos (div_pos hε (by positivity)))
    refine Filter.mem_of_superset
      (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hr1_pos)) self_mem_nhdsWithin)
      fun ρ ⟨hρ_lt, hρ_gt⟩ ↦ ?_
    have hρ_Ioo : ρ ∈ Ioo 0 ρ₀ := ⟨hρ_gt, lt_of_lt_of_le hρ_lt (min_le_left _ _)⟩
    have hb := hbound ρ hρ_Ioo
    rw [heta_lam0, Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one] at hb
    have hsq_lt : ρ < (ε / (max C 0 + 1)) ^ 2 := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hsqrt_lt : Real.sqrt ρ < ε / (max C 0 + 1) := by
      calc
        Real.sqrt ρ < Real.sqrt ((ε / (max C 0 + 1)) ^ 2) :=
          Real.sqrt_lt_sqrt hρ_gt.le hsq_lt
        _ = ε / (max C 0 + 1) := Real.sqrt_sq (by positivity)
    have hC_le : C * Real.sqrt ρ ≤ (max C 0) * Real.sqrt ρ :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg ρ)
    have hprod_lt : (max C 0 + 1) * Real.sqrt ρ < ε :=
      (lt_div_iff₀' (by positivity)).mp hsqrt_lt
    change dist (conjugationT poles r lam0 ((lam0 + ρ : ℝ) : ℂ)) T₀ < ε
    rw [dist_eq_norm]
    linarith [Real.sqrt_pos.mpr hρ_gt]
  let Bfn : ℝ → ℂ := fun ρ ↦
    ∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z ((lam0 + ρ : ℝ) : ℂ)
  have hB_cont : ContinuousAt Bfn 0 := by
    have hfactor : ∀ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0),
        ContinuousAt (fun ρ : ℝ ↦ blaschkeFactor z ((lam0 + ρ : ℝ) : ℂ)) 0 := by
      intro z hz
      simp_rw [blaschkeFactor_apply]
      have hz_pos : 0 < z.im := hpoles z (Finset.mem_filter.mp hz).1
      have hne0 : ((lam0 + (0 : ℝ) : ℝ) : ℂ) - z ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        linarith
      have hc1 : Continuous (fun ρ : ℝ ↦ ((lam0 + ρ : ℝ) : ℂ) - starRingEnd ℂ z) := by fun_prop
      have hc2 : Continuous (fun ρ : ℝ ↦ ((lam0 + ρ : ℝ) : ℂ) - z) := by fun_prop
      exact hc1.continuousAt.div hc2.continuousAt hne0
    suffices ∀ S : Finset ℂ,
        (∀ z ∈ S, ContinuousAt (fun ρ : ℝ ↦ blaschkeFactor z ((lam0 + ρ : ℝ) : ℂ)) 0) →
        ContinuousAt (fun ρ : ℝ ↦ ∏ z ∈ S, blaschkeFactor z ((lam0 + ρ : ℝ) : ℂ)) 0 from
      this _ hfactor
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℂ)) 0)
    | @insert a s ha ih =>
      have h1 := hS a (Finset.mem_insert_self a s)
      have h2 := ih fun z hz ↦ hS z (Finset.mem_insert_of_mem hz)
      have hmul := h1.mul h2
      refine hmul.congr (Filter.Eventually.of_forall fun ρ ↦ ?_)
      simp [Finset.prod_insert ha]
  have hB0_norm : ‖Bfn 0‖ = 1 := by
    have hunit : ∀ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0),
        ‖blaschkeFactor z ((lam0 + (0 : ℝ) : ℝ) : ℂ)‖ = 1 := by
      intro z hz
      rw [blaschkeFactor_apply]
      have hz_pos : 0 < z.im := hpoles z (Finset.mem_filter.mp hz).1
      have hne0 : (lam0 : ℂ) - z ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        linarith
      have hconj_eq : (lam0 : ℂ) - starRingEnd ℂ z = starRingEnd ℂ ((lam0 : ℂ) - z) := by simp
      simp only [add_zero]
      rw [norm_div, hconj_eq, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne0)]
    suffices ∀ S : Finset ℂ,
        (∀ z ∈ S, ‖blaschkeFactor z ((lam0 + (0 : ℝ) : ℝ) : ℂ)‖ = 1) →
        ‖∏ z ∈ S, blaschkeFactor z ((lam0 + (0 : ℝ) : ℝ) : ℂ)‖ = 1 from
      this _ hunit
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, norm_mul, hS a (Finset.mem_insert_self a s), one_mul]
      exact ih fun z hz ↦ hS z (Finset.mem_insert_of_mem hz)
  let Jfn : ℝ → ℝ := fun ρ ↦ ∫ s in (-lam0)..lam0, etaFunc r lam0 s / (s - (lam0 + ρ))
  have hJ_int_eq : ∀ ρ > 0,
      (∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - ((lam0 + ρ : ℝ) : ℂ))) =
        (Jfn ρ : ℂ) := by
    intro ρ _
    have hcast :
        (fun s : ℝ ↦ ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - ((lam0 + ρ : ℝ) : ℂ))) =
        fun s : ℝ ↦ ((etaFunc r lam0 s / (s - (lam0 + ρ)) : ℝ) : ℂ) := by
      ext s
      push_cast
      rfl
    rw [hcast]
    exact intervalIntegral.integral_ofReal
  obtain ⟨rJ, hrJ_pos, hJ_small⟩ :=
    exists_etaFunc_holder_and_cauchy_small hlam0 hr_h11 hr_cont hr_lt1
  rcases Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp htend_T (1 / 4) (by norm_num))
    with ⟨rT, hrT_pos, hT_ball⟩
  rcases Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hB_cont.tendsto (1 / 4) (by norm_num))
    with ⟨rB, hrB_pos, hB_ball⟩
  let Rmin : ℝ := min rJ (min rT rB)
  have hRmin_pos : 0 < Rmin := lt_min hrJ_pos (lt_min hrT_pos hrB_pos)
  let seqRho : ℕ → ℝ := fun n ↦
    2 * lam0 * Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0) /
      (1 - Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0))
  have hseq_tend : Tendsto seqRho atTop (nhds 0) := by
    have hexp_tend : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0))
        atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hcoef_pos : 0 < Real.pi / nuParam r lam0 := div_pos Real.pi_pos hnu_pos
      have heq : (fun n : ℕ ↦ -(n : ℝ) * Real.pi / nuParam r lam0) =
          fun n : ℕ ↦ -(Real.pi / nuParam r lam0) * (n : ℝ) := by
        ext n
        ring
      rw [heq]
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcoef_pos) tendsto_natCast_atTop_atTop
    have hnum := hexp_tend.const_mul (2 * lam0)
    have hden : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hexp_tend
    have hdiv := hnum.div hden (by norm_num)
    simpa [seqRho, Pi.div_def] using hdiv
  rcases Filter.mem_atTop_sets.mp (Metric.tendsto_nhds.mp hseq_tend Rmin hRmin_pos) with ⟨N₀, hN₀⟩
  let m : ℕ := max N₀ 1
  let ρe : ℝ := seqRho (2 * m)
  let ρo : ℝ := seqRho (2 * m + 1)
  have hseq_pos : ∀ n : ℕ, 1 ≤ n → 0 < seqRho n := by
    intro n hn
    dsimp [seqRho]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hneg : -(n : ℝ) * Real.pi / nuParam r lam0 < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hnu_pos
    have hexp_lt1 : Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0) < 1 := by
      simpa using Real.exp_lt_exp.mpr hneg
    have hexp_pos : 0 < Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0) := Real.exp_pos _
    exact div_pos (by positivity) (by linarith)
  have hρe_pos : 0 < ρe := hseq_pos (2 * m) (by have : 1 ≤ m := le_max_right N₀ 1; omega)
  have hρo_pos : 0 < ρo := hseq_pos (2 * m + 1) (by omega)
  have hρe_lt : ρe < Rmin := by
    have h : dist (seqRho (2 * m)) 0 < Rmin :=
      hN₀ (2 * m) (by have : N₀ ≤ m := le_max_left N₀ 1; omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hρe_pos] at h
  have hρo_lt : ρo < Rmin := by
    have h : dist (seqRho (2 * m + 1)) 0 < Rmin :=
      hN₀ (2 * m + 1) (by have : N₀ ≤ m := le_max_left N₀ 1; omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hρo_pos] at h
  have hw_eval : ∀ n : ℕ, 1 ≤ n →
      ((((lam0 + seqRho n : ℝ) : ℂ) - (lam0 : ℂ)) /
          (((lam0 + seqRho n : ℝ) : ℂ) + (lam0 : ℂ))) ^ (I * (nuParam r lam0 : ℂ)) =
        Complex.exp (-I * (n : ℂ) * (Real.pi : ℂ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hneg : -(n : ℝ) * Real.pi / nuParam r lam0 < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hnu_pos
    have hexp_lt1 : Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0) < 1 := by
      simpa using Real.exp_lt_exp.mpr hneg
    have h1m_ne : 1 - Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0) ≠ 0 := by linarith
    have hratio_real : seqRho n / (2 * lam0 + seqRho n) =
        Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0) := by
      dsimp [seqRho]
      set E : ℝ := Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0)
      have h1E : 1 - E ≠ 0 := h1m_ne
      field_simp [h1E, hlam0.ne']
      ring
    have hratio_C : ((((lam0 + seqRho n : ℝ) : ℂ) - (lam0 : ℂ)) /
        (((lam0 + seqRho n : ℝ) : ℂ) + (lam0 : ℂ))) =
        ((Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0) : ℝ) : ℂ) := by
      have h1 : (((lam0 + seqRho n : ℝ) : ℂ) - (lam0 : ℂ)) /
          (((lam0 + seqRho n : ℝ) : ℂ) + (lam0 : ℂ)) =
          ((seqRho n / (2 * lam0 + seqRho n) : ℝ) : ℂ) := by
        push_cast
        have hden_ne : (2 : ℂ) * (lam0 : ℂ) + (seqRho n : ℂ) ≠ 0 := by
          exact_mod_cast (show 2 * lam0 + seqRho n ≠ 0 by linarith [hseq_pos n hn])
        field_simp [hden_ne]
        ring
      rw [h1, hratio_real]
    rw [hratio_C]
    have hexp_ne : ((Real.exp (-(n : ℝ) * Real.pi / nuParam r lam0) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    rw [Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log (Real.exp_pos _).le,
      Real.log_exp]
    congr 1
    have hnuC : (nuParam r lam0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu_pos.ne'
    push_cast
    field_simp [hnuC]
  have h_even_exp : Complex.exp (-I * ((2 * m : ℕ) : ℂ) * (Real.pi : ℂ)) = 1 := by
    have heq : -I * ((2 * m : ℕ) : ℂ) * (Real.pi : ℂ) = (-m : ℤ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [heq]
    exact Complex.exp_eq_one_iff.mpr ⟨-m, rfl⟩
  have h_odd_exp : Complex.exp (-I * ((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) = -1 := by
    have heq : -I * ((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) =
        (-I * ((2 * m : ℕ) : ℂ) * (Real.pi : ℂ)) + (-(Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [heq, Complex.exp_add, h_even_exp, one_mul, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hTe_form : conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) =
       Bfn ρe * Complex.exp (I * (Jfn ρe : ℂ)) := by
    rw [conjugationT_apply, deltaConjugation_apply]
    rw [hw_eval (2 * m) (by have : 1 ≤ m := le_max_right N₀ 1; omega),
      h_even_exp, one_mul, hJ_int_eq ρe hρe_pos]
  have hTo_form : conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ) =
      -(Bfn ρo * Complex.exp (I * (Jfn ρo : ℂ))) := by
    rw [conjugationT_apply, deltaConjugation_apply]
    rw [hw_eval (2 * m + 1) (by omega), h_odd_exp, hJ_int_eq ρo hρo_pos]
    dsimp [Bfn]
    ring
  have hTe_T0 : ‖conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) - T₀‖ < 1 / 4 := by
    have hmem : ρe ∈ Metric.ball (0 : ℝ) rT ∩ Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρe_pos];
          exact lt_of_lt_of_le hρe_lt (le_trans (min_le_right _ _) (min_le_left _ _)),
        hρe_pos⟩
    simpa [dist_eq_norm] using hT_ball hmem
  have hTo_T0 : ‖conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ) - T₀‖ < 1 / 4 := by
    have hmem : ρo ∈ Metric.ball (0 : ℝ) rT ∩ Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρo_pos];
          exact lt_of_lt_of_le hρo_lt (le_trans (min_le_right _ _) (min_le_left _ _)),
        hρo_pos⟩
    simpa [dist_eq_norm] using hT_ball hmem
  have hdiff_upper : ‖conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) -
      conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ)‖ < 1 / 2 := by
    have htri := norm_sub_le
      (conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) - T₀)
      (conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ) - T₀)
    have hsub_eq : (conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) - T₀) -
        (conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ) - T₀) =
        conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) -
          conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ) := by ring
    rw [hsub_eq] at htri
    linarith
  have hBe_B0 : ‖Bfn ρe - Bfn 0‖ < 1 / 4 := by
    have hmem : ρe ∈ Metric.ball (0 : ℝ) rB := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρe_pos]
      exact lt_of_lt_of_le hρe_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    simpa [dist_eq_norm] using hB_ball hmem
  have hBo_B0 : ‖Bfn ρo - Bfn 0‖ < 1 / 4 := by
    have hmem : ρo ∈ Metric.ball (0 : ℝ) rB := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρo_pos]
      exact lt_of_lt_of_le hρo_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    simpa [dist_eq_norm] using hB_ball hmem
  have hJ_eo : |Jfn ρo - Jfn ρe| ≤ 1 / 4 :=
    hJ_small ρo ⟨hρo_pos, lt_of_lt_of_le hρo_lt (min_le_left _ _)⟩
      ρe ⟨hρe_pos, lt_of_lt_of_le hρe_lt (min_le_left _ _)⟩
  have hexp_diff :
      ‖Complex.exp (I * (Jfn ρo : ℂ)) - Complex.exp (I * (Jfn ρe : ℂ))‖ ≤ 1 / 4 := by
    have hfac : Complex.exp (I * (Jfn ρo : ℂ)) - Complex.exp (I * (Jfn ρe : ℂ)) =
        Complex.exp (I * (Jfn ρe : ℂ)) *
          (Complex.exp (I * ((Jfn ρo - Jfn ρe : ℝ) : ℂ)) - 1) := by
      have hexp_eq : I * (Jfn ρo : ℂ) =
          I * (Jfn ρe : ℂ) + I * ((Jfn ρo - Jfn ρe : ℝ) : ℂ) := by
        push_cast
        ring
      rw [mul_sub, mul_one, ← Complex.exp_add, ← hexp_eq]
    rw [hfac, norm_mul, mul_comm I (Jfn ρe : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_trans (norm_exp_I_mul_sub_one_le (Jfn ρo - Jfn ρe)) hJ_eo
  have hdecomp : conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) -
      conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ) =
      2 * (Bfn 0 * Complex.exp (I * (Jfn ρe : ℂ))) +
        ((Bfn ρe - Bfn 0) * Complex.exp (I * (Jfn ρe : ℂ)) +
          (Bfn ρo - Bfn 0) * Complex.exp (I * (Jfn ρo : ℂ)) +
          Bfn 0 * (Complex.exp (I * (Jfn ρo : ℂ)) - Complex.exp (I * (Jfn ρe : ℂ)))) := by
    rw [hTe_form, hTo_form]
    ring
  have hmain_norm : ‖2 * (Bfn 0 * Complex.exp (I * (Jfn ρe : ℂ)))‖ = 2 := by
    rw [norm_mul, norm_ofNat, norm_mul, hB0_norm, one_mul,
      mul_comm I (Jfn ρe : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have herr_norm : ‖(Bfn ρe - Bfn 0) * Complex.exp (I * (Jfn ρe : ℂ)) +
      (Bfn ρo - Bfn 0) * Complex.exp (I * (Jfn ρo : ℂ)) +
      Bfn 0 * (Complex.exp (I * (Jfn ρo : ℂ)) - Complex.exp (I * (Jfn ρe : ℂ)))‖ ≤ 3 / 4 := by
    have hn1 : ‖(Bfn ρe - Bfn 0) * Complex.exp (I * (Jfn ρe : ℂ))‖ ≤ 1 / 4 := by
      rw [norm_mul, mul_comm I (Jfn ρe : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hBe_B0.le
    have hn2 : ‖(Bfn ρo - Bfn 0) * Complex.exp (I * (Jfn ρo : ℂ))‖ ≤ 1 / 4 := by
      rw [norm_mul, mul_comm I (Jfn ρo : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hBo_B0.le
    have hn3 : ‖Bfn 0 * (Complex.exp (I * (Jfn ρo : ℂ)) -
        Complex.exp (I * (Jfn ρe : ℂ)))‖ ≤ 1 / 4 := by
      rw [norm_mul, hB0_norm, one_mul]
      exact hexp_diff
    linarith [norm_add_le
      ((Bfn ρe - Bfn 0) * Complex.exp (I * (Jfn ρe : ℂ)) +
        (Bfn ρo - Bfn 0) * Complex.exp (I * (Jfn ρo : ℂ)))
      (Bfn 0 * (Complex.exp (I * (Jfn ρo : ℂ)) - Complex.exp (I * (Jfn ρe : ℂ)))),
      norm_add_le ((Bfn ρe - Bfn 0) * Complex.exp (I * (Jfn ρe : ℂ)))
        ((Bfn ρo - Bfn 0) * Complex.exp (I * (Jfn ρo : ℂ))), hn1, hn2, hn3]
  have hrev := norm_sub_le
    (conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) -
      conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ))
    ((Bfn ρe - Bfn 0) * Complex.exp (I * (Jfn ρe : ℂ)) +
      (Bfn ρo - Bfn 0) * Complex.exp (I * (Jfn ρo : ℂ)) +
      Bfn 0 * (Complex.exp (I * (Jfn ρo : ℂ)) - Complex.exp (I * (Jfn ρe : ℂ))))
  have h2eq : (conjugationT poles r lam0 ((lam0 + ρe : ℝ) : ℂ) -
      conjugationT poles r lam0 ((lam0 + ρo : ℝ) : ℂ)) -
      ((Bfn ρe - Bfn 0) * Complex.exp (I * (Jfn ρe : ℂ)) +
        (Bfn ρo - Bfn 0) * Complex.exp (I * (Jfn ρo : ℂ)) +
        Bfn 0 * (Complex.exp (I * (Jfn ρo : ℂ)) - Complex.exp (I * (Jfn ρe : ℂ)))) =
      2 * (Bfn 0 * Complex.exp (I * (Jfn ρe : ℂ))) := by
    rw [hdecomp]
    ring
  rw [h2eq, hmain_norm] at hrev
  linarith [hrev, herr_norm, hdiff_upper]

end Papers.arxiv_2103_10053
