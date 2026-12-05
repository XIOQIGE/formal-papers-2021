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

public import Papers.arxiv_2103_10053.ConjugationDbar
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analyticity, Meromorphicity, and Outer-Axis Properties (`Proposition 4.1(1, 2, 3)`)

This module formalizes Items 1, the outer real-axis corollary of Item 2, and outer-axis continuity
in Item 3 of `Proposition 4.1` (`HDE.tex:562–573`) for the conjugation function
$T(\lambda, \lambda_0)$ from Lin Deng and Zhenyun Qin, *"Soliton resolution for the Harry Dym
equation with weighted Sobolev initial data"* (`arXiv:2103.10053v1`).
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Private helpers -/

private lemma isClosed_ofReal_Icc (lam0 : ℝ) :
    IsClosed ((Complex.ofReal '' Icc (-lam0) lam0) : Set ℂ) :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed

private lemma add_lam0_ne_zero {lam0 : ℝ} (hlam0 : 0 < lam0) {lam : ℂ}
    (hlam : lam ∉ (Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ)) :
    lam + (lam0 : ℂ) ≠ 0 := by
  intro h0
  exact hlam ⟨-lam0, ⟨le_rfl, by linarith⟩, by push_cast; linear_combination -h0⟩

private lemma ratio_mem_slitPlane {lam0 : ℝ} (hlam0 : 0 < lam0) {lam : ℂ}
    (hlam : lam ∉ (Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ)) :
    (lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  have hden : lam + (lam0 : ℂ) ≠ 0 := add_lam0_ne_zero hlam0 hlam
  let w : ℂ := (lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))
  have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hmul : lam - (lam0 : ℂ) = (w.re : ℂ) * (lam + (lam0 : ℂ)) :=
    (div_eq_iff hden).mp hw_real
  have h1mt_pos : 0 < 1 - w.re := by linarith
  have h1mt_C : (1 : ℂ) - (w.re : ℂ) ≠ 0 := by exact_mod_cast h1mt_pos.ne'
  have hlam_eq : lam = (((1 + w.re) / (1 - w.re) * lam0 : ℝ) : ℂ) := by
    have hlin : ((1 : ℂ) - (w.re : ℂ)) * lam = ((1 : ℂ) + (w.re : ℂ)) * (lam0 : ℂ) := by
      linear_combination hmul
    apply mul_left_cancel₀ h1mt_C
    rw [hlin]; push_cast; rw [← mul_assoc, mul_div_cancel₀ _ h1mt_C]
  have hle : (1 + w.re) / (1 - w.re) ≤ 1 := (div_le_one h1mt_pos).mpr (by linarith)
  have hge : -1 ≤ (1 + w.re) / (1 - w.re) := (le_div_iff₀ h1mt_pos).mpr (by linarith)
  exact hlam ⟨(1 + w.re) / (1 - w.re) * lam0, ⟨by nlinarith, by nlinarith⟩, hlam_eq.symm⟩

private lemma continuousOn_etaFunc {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    ContinuousOn (etaFunc r lam0) (Icc (-lam0) lam0) := by
  have hden_pos : 0 < 1 - ‖r lam0‖ ^ 2 := by
    nlinarith [norm_nonneg (r lam0), hr_lt1 lam0 ⟨by linarith, le_rfl⟩]
  have hnum_cont : ContinuousOn
      (fun s : ℝ ↦ (1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) (Icc (-lam0) lam0) :=
    (continuousOn_const.sub ((continuous_norm.comp_continuousOn hr_cont).pow 2)).div_const _
  have hlog : ContinuousOn
      (fun s : ℝ ↦ Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2))) (Icc (-lam0) lam0) :=
    Real.continuousOn_log.comp hnum_cont fun s hs ↦
      (div_pos (by nlinarith [norm_nonneg (r s), hr_lt1 s hs]) hden_pos).ne'
  have heq : etaFunc r lam0 = fun s : ℝ ↦
      -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) := by
    ext s; rw [etaFunc_apply]
  rw [heq]
  exact continuousOn_const.mul hlog

private lemma blaschke_prod_analyticAt {S : Finset ℂ} {x : ℂ} (hx : ∀ w ∈ S, x ≠ w) :
    AnalyticAt ℂ (fun lam ↦ ∏ w ∈ S, blaschkeFactor w lam) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) x)
  | @insert a s ha ih =>
    have ha_ne : x ≠ a := hx a (Finset.mem_insert_self a s)
    have hba_eq : blaschkeFactor a = fun lam ↦ (lam - starRingEnd ℂ a) / (lam - a) := by
      ext lam; rw [blaschkeFactor_apply]
    have hdiff : DifferentiableOn ℂ (blaschkeFactor a) {a}ᶜ := by
      rw [hba_eq]
      exact fun y hy ↦ ((differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const a)
        (sub_ne_zero.mpr hy)).differentiableWithinAt
    have h1 := hdiff.analyticAt (isOpen_compl_singleton.mem_nhds ha_ne)
    have h2 := ih fun w hw ↦ hx w (Finset.mem_insert_of_mem hw)
    exact (h1.mul h2).congr (Filter.Eventually.of_forall fun lam ↦
      (Finset.prod_insert (f := fun w ↦ blaschkeFactor w lam) ha).symm)

private lemma cauchyIntegral_eta_differentiableAt {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ (Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ)ᶜ) :
    DifferentiableAt ℂ
      (fun x ↦ ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - x)) z₀ := by
  have hle : -lam0 ≤ lam0 := neg_le_self hlam0.le
  have hopen : IsOpen ((Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ)ᶜ) :=
    (isClosed_ofReal_Icc lam0).isOpen_compl
  rcases Metric.isOpen_iff.mp hopen z₀ hz₀ with ⟨δ₀, hδ₀_pos, hball0⟩
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hdist : ∀ x ∈ Metric.ball z₀ δ, ∀ s ∈ Icc (-lam0) lam0, δ ≤ ‖(s : ℂ) - x‖ := by
    intro x hx s hs
    have hs_not : (s : ℂ) ∉ Metric.ball z₀ δ₀ := fun hm ↦ hball0 hm ⟨s, hs, rfl⟩
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hs_not
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have htri := norm_add_le ((s : ℂ) - x) (x - z₀)
    rw [show ((s : ℂ) - x) + (x - z₀) = (s : ℂ) - z₀ by ring] at htri
    linarith [show δ = δ₀ / 2 from rfl]
  have heta_cont := continuousOn_etaFunc hlam0 hr_cont hr_lt1
  let F : ℂ → ℝ → ℂ := fun x s ↦ ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - x)
  let F' : ℂ → ℝ → ℂ := fun x s ↦ ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - x) ^ 2
  have hcont_F : ∀ x ∈ Metric.ball z₀ δ, ContinuousOn (F x) (Icc (-lam0) lam0) := fun x hx ↦
    (Complex.continuous_ofReal.comp_continuousOn heta_cont).div
      (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
      fun s hs ↦ norm_ne_zero_iff.mp (hδ_pos.trans_le (hdist x hx s hs)).ne'
  have hF_meas : ∀ᶠ x in 𝓝 z₀,
      AEStronglyMeasurable (F x) (volume.restrict (Ι (-lam0) lam0)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with x hx
    rw [Set.uIoc_of_le hle]
    exact ((hcont_F x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F z₀) volume (-lam0) lam0 :=
    (hcont_F z₀ (Metric.mem_ball_self hδ_pos)).intervalIntegrable_of_Icc hle
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι (-lam0) lam0)) := by
    have hc : ContinuousOn (F' z₀) (Icc (-lam0) lam0) :=
      (Complex.continuous_ofReal.comp_continuousOn heta_cont).div
        ((Complex.continuous_ofReal.continuousOn.sub continuousOn_const).pow 2)
        fun s hs ↦ pow_ne_zero 2
          (norm_ne_zero_iff.mp (hδ_pos.trans_le (hdist z₀ (Metric.mem_ball_self hδ_pos) s hs)).ne')
    rw [Set.uIoc_of_le hle]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  let bound : ℝ → ℝ := fun s ↦ |etaFunc r lam0 s| / δ ^ 2
  have hbound_int : IntervalIntegrable bound volume (-lam0) lam0 :=
    ((continuous_abs.comp_continuousOn heta_cont).div_const _).intervalIntegrable_of_Icc hle
  have h_bound : ∀ᵐ s ∂volume, s ∈ Ι (-lam0) lam0 →
      ∀ x ∈ Metric.ball z₀ δ, ‖F' x s‖ ≤ bound s := by
    refine Filter.Eventually.of_forall fun s hs x hx ↦ ?_
    rw [Set.uIoc_of_le hle] at hs
    have hd : δ ≤ ‖(s : ℂ) - x‖ := hdist x hx s (Ioc_subset_Icc_self hs)
    dsimp [F', bound]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ_pos)
      (pow_le_pow_left₀ hδ_pos.le hd 2)
  have h_diff : ∀ᵐ s ∂volume, s ∈ Ι (-lam0) lam0 →
      ∀ x ∈ Metric.ball z₀ δ, HasDerivAt (fun y ↦ F y s) (F' x s) x := by
    refine Filter.Eventually.of_forall fun s hs x hx ↦ ?_
    rw [Set.uIoc_of_le hle] at hs
    have hne : (s : ℂ) - x ≠ 0 :=
      norm_ne_zero_iff.mp (hδ_pos.trans_le (hdist x hx s (Ioc_subset_Icc_self hs))).ne'
    have hsub : HasDerivAt (fun y : ℂ ↦ (s : ℂ) - y) (-1) x :=
      (hasDerivAt_id x).const_sub (s : ℂ)
    have hinv : HasDerivAt (fun y : ℂ ↦ ((etaFunc r lam0 s : ℝ) : ℂ) * ((s : ℂ) - y)⁻¹)
        (((etaFunc r lam0 s : ℝ) : ℂ) * (-(-1) / ((s : ℂ) - x) ^ 2)) x :=
      (hsub.inv hne).const_mul ((etaFunc r lam0 s : ℝ) : ℂ)
    exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      div_eq_mul_inv _ _)).congr_deriv (by rw [neg_neg, mul_one_div])
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδ_pos) hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2.differentiableAt

/-! ### Outer real-axis unit-modulus symmetry (`Proposition 4.1(2)`) -/

/-- Corollary of `prop4_1_item2_unit_conj_symm` on the outer real axis
$I_+ = (-\infty, -\lambda_0) \cup (\lambda_0, +\infty)$ (`HDE.tex:566`):
$T(\lambda, \lambda_0) \overline{T(\lambda, \lambda_0)} = 1$ and
$\|T(\lambda, \lambda_0)\| = 1$. -/
theorem prop4_1_item2_unit_conj_symm_Iplus {poles : Finset ℂ}
    (hpoles : ∀ z ∈ poles, 0 < z.im) {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    {lam : ℝ} (hlam : lam < -lam0 ∨ lam0 < lam) :
    conjugationT poles r lam0 (lam : ℂ) *
        starRingEnd ℂ (conjugationT poles r lam0 (lam : ℂ)) = 1 ∧
      ‖conjugationT poles r lam0 (lam : ℂ)‖ = 1 := by
  have hnot_mem : (lam : ℂ) ∉ (Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ) := by
    rintro ⟨s, hs, hsq⟩
    have hEq : s = lam := Complex.ofReal_inj.mp hsq
    rcases hlam with hlt | hgt <;> linarith [hs.1, hs.2]
  have hp1 : ∀ z ∈ poles, (lam : ℂ) ≠ z := fun z hz hEq ↦ by
    have him := congrArg Complex.im hEq
    simp only [Complex.ofReal_im] at him
    linarith [hpoles z hz]
  have hp2 : ∀ z ∈ poles, (lam : ℂ) ≠ starRingEnd ℂ z := fun z hz hEq ↦ by
    have him := congrArg Complex.im hEq
    simp only [Complex.ofReal_im, Complex.conj_im] at him
    linarith [hpoles z hz]
  have hsymm := prop4_1_item2_unit_conj_symm (r := r) hlam0 hnot_mem
    (fun z hz _ ↦ hp1 z hz) (fun z hz _ ↦ hp2 z hz)
  simp only [Complex.conj_ofReal] at hsymm
  refine ⟨hsymm, ?_⟩
  have hns : ((‖conjugationT poles r lam0 (lam : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← Complex.mul_conj']
    exact hsymm
  have hsq : ‖conjugationT poles r lam0 (lam : ℂ)‖ ^ 2 = 1 := by exact_mod_cast hns
  nlinarith [norm_nonneg (conjugationT poles r lam0 (lam : ℂ))]

/-! ### Analyticity, meromorphicity, simple poles, and simple zeros (`Proposition 4.1(1)`) -/

/-- Non-vanishing of $\delta(\lambda)$ on $\mathbb{C} \setminus [-\lambda_0, \lambda_0]$
(`HDE.tex:557, 565`). -/
theorem deltaConjugation_ne_zero {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    {lam : ℂ} (hlam : lam ∉ (Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ)) :
    deltaConjugation r lam0 lam ≠ 0 := by
  rw [deltaConjugation_apply]
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.slitPlane_ne_zero (ratio_mem_slitPlane hlam0 hlam)))) (Complex.exp_ne_zero _)

/-- Complex differentiability of $\delta(\lambda)$ on
$\mathbb{C} \setminus [-\lambda_0, \lambda_0]$ (`HDE.tex:557, 565`). -/
theorem deltaConjugation_differentiableOn {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    DifferentiableOn ℂ (deltaConjugation r lam0)
      ((Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ)ᶜ) := by
  have hdelta_eq : deltaConjugation r lam0 = fun lam : ℂ ↦
      ((lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))) ^ (I * (nuParam r lam0 : ℂ)) *
        Complex.exp (I * ∫ s in (-lam0)..lam0,
          ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam)) := by
    ext lam; rw [deltaConjugation_apply]
  rw [hdelta_eq]
  intro z₀ hz₀
  have hJ_diff := cauchyIntegral_eta_differentiableAt hlam0 hr_cont hr_lt1 hz₀
  have hcpow_diff : DifferentiableAt ℂ
      (fun lam : ℂ ↦ ((lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))) ^ (I * (nuParam r lam0 : ℂ))) z₀ :=
    (((differentiableAt_id (x := z₀)).sub_const (lam0 : ℂ)).div
      ((differentiableAt_id (x := z₀)).add_const (lam0 : ℂ))
      (add_lam0_ne_zero hlam0 hz₀)).cpow_const
      (c := I * (nuParam r lam0 : ℂ)) (ratio_mem_slitPlane hlam0 hz₀)
  exact (hcpow_diff.mul (hJ_diff.const_mul I).cexp).differentiableWithinAt

/-- Analyticity/differentiability of $T(\lambda, \lambda_0)$ away from
$I_- \cup \{z \in \text{poles} \mid \|z\| < \lambda_0\}$ (`Proposition 4.1(1)`, `HDE.tex:565`). -/
theorem prop4_1_item1_differentiableOn {poles : Finset ℂ} {r : ℝ → ℂ} {lam0 : ℝ}
    (hlam0 : 0 < lam0) (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    DifferentiableOn ℂ (conjugationT poles r lam0)
      ((Complex.ofReal '' Icc (-lam0) lam0 ∪ {z ∈ poles | ‖z‖ < lam0})ᶜ) := by
  have hT_eq : conjugationT poles r lam0 = fun lam ↦
      (∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z lam) *
        deltaConjugation r lam0 lam := by
    ext lam; rw [conjugationT_apply]
  rw [hT_eq]
  intro lam hlam
  have hdelta : DifferentiableWithinAt ℂ (deltaConjugation r lam0)
      ((Complex.ofReal '' Icc (-lam0) lam0 ∪ {z ∈ poles | ‖z‖ < lam0})ᶜ) lam :=
    (deltaConjugation_differentiableOn hlam0 hr_cont hr_lt1 lam
      (fun h ↦ hlam (Or.inl h))).mono (compl_subset_compl.mpr subset_union_left)
  have hprod : DifferentiableAt ℂ
      (fun x ↦ ∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z x) lam :=
    (blaschke_prod_analyticAt fun z hz hEq ↦ by
      subst hEq
      exact hlam (Or.inr (Finset.mem_coe.mpr hz))).differentiableAt
  exact hprod.differentiableWithinAt.mul hdelta

/-- Meromorphicity of $T(\lambda, \lambda_0)$ on $\mathbb{C} \setminus [-\lambda_0, \lambda_0]$
(`Proposition 4.1(1)`, `HDE.tex:565`). -/
theorem prop4_1_item1_meromorphicOn {poles : Finset ℂ} {r : ℝ → ℂ} {lam0 : ℝ}
    (hlam0 : 0 < lam0) (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    MeromorphicOn (conjugationT poles r lam0) (Complex.ofReal '' Icc (-lam0) lam0)ᶜ := by
  have hT_eq : conjugationT poles r lam0 = fun lam ↦
      (∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z lam) *
        deltaConjugation r lam0 lam := by
    ext lam; rw [conjugationT_apply]
  rw [hT_eq]
  intro z₀ hz₀
  have hdelta_an : AnalyticAt ℂ (deltaConjugation r lam0) z₀ :=
    (deltaConjugation_differentiableOn hlam0 hr_cont hr_lt1).analyticAt
      ((isClosed_ofReal_Icc lam0).isOpen_compl.mem_nhds hz₀)
  have hprod_mero : MeromorphicAt
      (fun x ↦ ∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z x) z₀ := by
    refine MeromorphicAt.fun_prod fun z _ ↦ ?_
    have hbz_eq : blaschkeFactor z = fun x ↦ (x - starRingEnd ℂ z) / (x - z) := by
      ext x; rw [blaschkeFactor_apply]
    rw [hbz_eq]
    exact ((analyticAt_id.sub analyticAt_const).meromorphicAt).div
      ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  exact hprod_mero.mul hdelta_an.meromorphicAt

/-- Simple pole of $T(\lambda, \lambda_0)$ at every $z \in \text{poles}$ with $\|z\| < \lambda_0$:
order $-1$ and removable-singularity extension of $(\lambda - z) T(\lambda, \lambda_0)$ at $z$
with nonzero residue $c \ne 0$ (`Proposition 4.1(1)`, `HDE.tex:565`). -/
theorem prop4_1_item1_simplePole {poles : Finset ℂ}
    (hpoles : ∀ w ∈ poles, 0 < w.im) {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1)
    {z : ℂ} (hz : z ∈ poles) (hz_norm : ‖z‖ < lam0) :
    meromorphicOrderAt (conjugationT poles r lam0) z = (-1 : ℤ) ∧
      ∃ c ≠ 0,
        Tendsto (fun lam ↦ (lam - z) * conjugationT poles r lam0 lam)
          (nhdsWithin z {z}ᶜ) (nhds c) ∧
        DifferentiableAt ℂ
          (Function.update (fun lam ↦ (lam - z) * conjugationT poles r lam0 lam) z c) z := by
  classical
  have hz_not : z ∉ (Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ) := by
    rintro ⟨s, _, hsq⟩
    have him := congrArg Complex.im hsq
    simp only [Complex.ofReal_im] at him
    linarith [hpoles z hz]
  have hdelta_an : AnalyticAt ℂ (deltaConjugation r lam0) z :=
    (deltaConjugation_differentiableOn hlam0 hr_cont hr_lt1).analyticAt
      ((isClosed_ofReal_Icc lam0).isOpen_compl.mem_nhds hz_not)
  let S : Finset ℂ := poles.filter (fun w ↦ ‖w‖ < lam0)
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz, hz_norm⟩
  let g : ℂ → ℂ := fun lam ↦
    (lam - starRingEnd ℂ z) * (∏ w ∈ S.erase z, blaschkeFactor w lam) *
      deltaConjugation r lam0 lam
  have hprod_an := blaschke_prod_analyticAt (S := S.erase z) (x := z)
    fun w hw hEq ↦ (Finset.mem_erase.mp hw).1 hEq.symm
  have hg_an : AnalyticAt ℂ g z :=
    ((analyticAt_id.sub analyticAt_const).mul hprod_an).mul hdelta_an
  have hg_ne : g z ≠ 0 := by
    have h1 : z - starRingEnd ℂ z ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
      linarith [hpoles z hz]
    have h2 : (∏ w ∈ S.erase z, blaschkeFactor w z) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ ?_
      have hw_ne : w ≠ z := (Finset.mem_erase.mp hw).1
      have hw_mem : w ∈ poles := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1
      have hconj_ne : z - starRingEnd ℂ w ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
        linarith [hpoles z hz, hpoles w hw_mem]
      rw [blaschkeFactor_apply]
      exact div_ne_zero hconj_ne (sub_ne_zero.mpr hw_ne.symm)
    exact mul_ne_zero (mul_ne_zero h1 h2) (deltaConjugation_ne_zero hlam0 hz_not)
  have heq_pun : ∀ lam : ℂ, lam ≠ z → (lam - z) * conjugationT poles r lam0 lam = g lam := by
    intro lam hlam_ne
    rw [conjugationT_apply]
    change (lam - z) * ((∏ w ∈ S, blaschkeFactor w lam) * deltaConjugation r lam0 lam) = g lam
    rw [← Finset.mul_prod_erase S (fun w ↦ blaschkeFactor w lam) hzS]
    have hsub_ne : lam - z ≠ 0 := sub_ne_zero.mpr hlam_ne
    simp only [blaschkeFactor_apply, g]
    rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hsub_ne]
  have hmero_eq : ∀ᶠ lam in nhdsWithin z {z}ᶜ,
      conjugationT poles r lam0 lam = (lam - z) ^ (-1 : ℤ) • g lam := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
    have hsub_ne : lam - z ≠ 0 := sub_ne_zero.mpr hlam_ne
    rw [zpow_neg_one, smul_eq_mul, ← heq_pun lam hlam_ne, inv_mul_cancel_left₀ hsub_ne]
  have hmero_at := prop4_1_item1_meromorphicOn (poles := poles) hlam0 hr_cont hr_lt1 z hz_not
  refine ⟨(meromorphicOrderAt_eq_int_iff hmero_at).2 ⟨g, hg_an, hg_ne, hmero_eq⟩,
    g z, hg_ne, ?_, ?_⟩
  · refine hg_an.continuousAt.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
    exact (heq_pun lam hlam_ne).symm
  · have hupd : Function.update (fun lam ↦ (lam - z) * conjugationT poles r lam0 lam) z (g z) =
        g := by
      ext lam
      by_cases h : lam = z
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h, heq_pun lam h]
    rw [hupd]
    exact hg_an.differentiableAt

/-- Simple zero of $T(\lambda, \lambda_0)$ at $\bar{z}$ for every $z \in \text{poles}$ with
$\|z\| < \lambda_0$ (`Proposition 4.1(1)`, `HDE.tex:565`). -/
theorem prop4_1_item1_simpleZero {poles : Finset ℂ}
    (hpoles : ∀ w ∈ poles, 0 < w.im) {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1)
    {z : ℂ} (hz : z ∈ poles) (hz_norm : ‖z‖ < lam0) :
    meromorphicOrderAt (conjugationT poles r lam0) (starRingEnd ℂ z) = (1 : ℤ) ∧
      conjugationT poles r lam0 (starRingEnd ℂ z) = 0 ∧
      deriv (conjugationT poles r lam0) (starRingEnd ℂ z) ≠ 0 := by
  classical
  let z₀ : ℂ := starRingEnd ℂ z
  have hz₀_not : z₀ ∉ (Complex.ofReal '' Icc (-lam0) lam0 : Set ℂ) := by
    rintro ⟨s, _, hsq⟩
    have him := congrArg Complex.im hsq
    simp only [z₀, Complex.conj_im, Complex.ofReal_im] at him
    linarith [hpoles z hz]
  have hdelta_an : AnalyticAt ℂ (deltaConjugation r lam0) z₀ :=
    (deltaConjugation_differentiableOn hlam0 hr_cont hr_lt1).analyticAt
      ((isClosed_ofReal_Icc lam0).isOpen_compl.mem_nhds hz₀_not)
  let S : Finset ℂ := poles.filter (fun w ↦ ‖w‖ < lam0)
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz, hz_norm⟩
  let h : ℂ → ℂ := fun lam ↦
    (lam - z)⁻¹ * (∏ w ∈ S.erase z, blaschkeFactor w lam) * deltaConjugation r lam0 lam
  have hz₀_ne_z : z₀ - z ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [z₀, Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    linarith [hpoles z hz]
  have hinv_an : AnalyticAt ℂ (fun lam : ℂ ↦ (lam - z)⁻¹) z₀ :=
    ((differentiableOn_id.sub_const z).inv (fun x hx ↦ sub_ne_zero.mpr hx)).analyticAt
      (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mp hz₀_ne_z))
  have hprod_an : AnalyticAt ℂ (fun lam ↦ ∏ w ∈ S.erase z, blaschkeFactor w lam) z₀ :=
    blaschke_prod_analyticAt fun w hw h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [z₀, Complex.conj_im] at him
      linarith [hpoles z hz, hpoles w (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1]
  have hh_an : AnalyticAt ℂ h z₀ := (hinv_an.mul hprod_an).mul hdelta_an
  have hh_ne : h z₀ ≠ 0 := by
    have h2 : (∏ w ∈ S.erase z, blaschkeFactor w z₀) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ ?_
      have hw_ne : w ≠ z := (Finset.mem_erase.mp hw).1
      have hw_mem : w ∈ poles := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1
      have hden : z₀ - w ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [z₀, Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
        linarith [hpoles z hz, hpoles w hw_mem]
      have hnum : z₀ - starRingEnd ℂ w ≠ 0 := fun h0 ↦
        hw_ne ((starRingEnd ℂ).injective (sub_eq_zero.mp h0).symm)
      rw [blaschkeFactor_apply]
      exact div_ne_zero hnum hden
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hz₀_ne_z) h2)
      (deltaConjugation_ne_zero hlam0 hz₀_not)
  have hT_eq : conjugationT poles r lam0 = fun lam ↦ (lam - z₀) * h lam := by
    ext lam
    rw [conjugationT_apply]
    change (∏ w ∈ S, blaschkeFactor w lam) * deltaConjugation r lam0 lam = (lam - z₀) * h lam
    rw [← Finset.mul_prod_erase S (fun w ↦ blaschkeFactor w lam) hzS]
    simp only [blaschkeFactor_apply, z₀, h, div_eq_mul_inv]; ring
  have hmero_at := prop4_1_item1_meromorphicOn (poles := poles) hlam0 hr_cont hr_lt1 z₀ hz₀_not
  have hord : meromorphicOrderAt (conjugationT poles r lam0) z₀ = (1 : ℤ) :=
    (meromorphicOrderAt_eq_int_iff hmero_at).2 ⟨h, hh_an, hh_ne,
      Filter.Eventually.of_forall fun lam ↦ by rw [hT_eq, zpow_one, smul_eq_mul]⟩
  have hderiv : deriv (conjugationT poles r lam0) z₀ ≠ 0 := by
    have hd : HasDerivAt (fun lam ↦ (lam - z₀) * h lam)
        (1 * h z₀ + (z₀ - z₀) * deriv h z₀) z₀ :=
      ((hasDerivAt_id z₀).sub_const z₀).mul hh_an.differentiableAt.hasDerivAt
    rw [hT_eq, hd.deriv]
    simpa using hh_ne
  exact ⟨hord, by rw [hT_eq]; simp [z₀], hderiv⟩

/-! ### Jump conditions (`Proposition 4.1(3)`) -/

/-- Continuity across the outer real axis $I_+ = (-\infty, -\lambda_0) \cup (\lambda_0, +\infty)$:
$T_+(\lambda) = T_-(\lambda) = T(\lambda)$ (`Proposition 4.1(3)`, `HDE.tex:570`). -/
theorem prop4_1_item3_jump_Iplus {poles : Finset ℂ}
    (hpoles : ∀ z ∈ poles, 0 < z.im) {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1)
    {lam : ℝ} (hlam : lam < -lam0 ∨ lam0 < lam) :
    Tendsto (conjugationT poles r lam0) (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im})
        (nhds (conjugationT poles r lam0 (lam : ℂ))) ∧
      Tendsto (conjugationT poles r lam0) (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0})
        (nhds (conjugationT poles r lam0 (lam : ℂ))) := by
  have hdiff := prop4_1_item1_differentiableOn (poles := poles) hlam0 hr_cont hr_lt1
  have hmem : (lam : ℂ) ∈
      (Complex.ofReal '' Icc (-lam0) lam0 ∪ {z ∈ poles | ‖z‖ < lam0})ᶜ := by
    rintro (⟨s, hs, hsq⟩ | hmem)
    · have hEq : s = lam := Complex.ofReal_inj.mp hsq
      rcases hlam with hlt | hgt <;> linarith [hs.1, hs.2]
    · have hz : (lam : ℂ) ∈ poles := (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).1
      have him := hpoles (lam : ℂ) hz
      simp only [Complex.ofReal_im] at him
      linarith
  have hopen : IsOpen ((Complex.ofReal '' Icc (-lam0) lam0 ∪ {z ∈ poles | ‖z‖ < lam0})ᶜ) :=
    (IsClosed.union (isClosed_ofReal_Icc lam0)
      ({z ∈ poles | ‖z‖ < lam0} : Finset ℂ).finite_toSet.isClosed).isOpen_compl
  have hcont : ContinuousAt (conjugationT poles r lam0) (lam : ℂ) :=
    (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt
  exact ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩


end Papers.arxiv_2103_10053
