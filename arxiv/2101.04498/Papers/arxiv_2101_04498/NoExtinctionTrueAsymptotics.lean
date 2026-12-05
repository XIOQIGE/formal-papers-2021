module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04498.NoExtinctionExistence
public import Papers.arxiv_2101_04498.NoExtinctionAsymptotics

import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import PaperLib.Analysis.Asymptotics.KaramataInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Branching Without Extinction: Unconditional Asymptotics, Moments, and Scaling

This module proves the unconditional time-domain asymptotics, moment growth laws, and scaling
limit for `noExtinctionProb` in Section 3 (`\label{sec:no}`, `main.tex:278-415`) of P. L. Krapivsky
and S. Redner, *Immortal Branching Processes* (`arXiv:2101.04498`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_04498.not_isNoExtinctionSol_criticalExpAnsatz`: impossibility of an
  exponential ansatz $P_m(t) = A(t)\,a(t)^{m - 1}$ solving `\eqref{single}`--`\eqref{master}`
  (`main.tex:278`).
- `Papers.arxiv_2101_04498.tendsto_integral_noExtinctionProb_one_div_atTop`,
  `Papers.arxiv_2101_04498.tendsto_noExtinctionProb_one_mul_log_atTop`,
  `Papers.arxiv_2101_04498.tendsto_mul_noExtinctionProb_mul_log_atTop`, and
  `Papers.arxiv_2101_04498.tendsto_deriv_noExtinctionProb_mul_log_zero`: unconditional proofs of
  `\eqref{P1:asymp}` (`main.tex:332`) and `\eqref{Pm:asymp}` (`main.tex:355`) via the
  Hardy--Littlewood--Karamata Tauberian theorem and Landau--Karamata monotone density.
- `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionMoment_noExtinctionProb_one`,
  `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionMoment_noExtinctionProb_two`, and
  `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionMoment_noExtinctionProb`: exact moment ODEs
  instantiated at `noExtinctionProb`.
- `Papers.arxiv_2101_04498.noExtinctionMoment_noExtinctionProb_zero`,
  `Papers.arxiv_2101_04498.tendsto_noExtinctionMoment_one_div_atTop`,
  `Papers.arxiv_2101_04498.tendsto_noExtinctionMoment_div_atTop`, and
  `Papers.arxiv_2101_04498.tendsto_noExtinctionMoment_two_div_atTop`: zeroth moment
  normalization and unconditional moment growth asymptotics `\eqref{m-av:growth}`,
  `\eqref{m2:growth}`, and `\eqref{mk:growth}` (`main.tex:366, 371, 391, 394`).
- `Papers.arxiv_2101_04498.tendsto_mul_log_mul_noExtinctionProb_of_tendsto_div_pos`: full
  exponential scaling limit `\eqref{Pm:scaling-final}` (`main.tex:414`).
-/

public section

namespace Papers.arxiv_2101_04498

open scoped Topology Asymptotics

/-! ### 1. Failure of the exponential ansatz (`main.tex:278`) -/

/-- Impossibility of an exponential ansatz $P_m(t) = A(t)\,a(t)^{m - 1}$ solving the immortal
branching master equations `\eqref{single}` and `\eqref{master}` (`main.tex:278`) under the
initial condition $A(0) = 1$, $a(0) = 0$ (`main.tex:230-231`). -/
theorem not_isNoExtinctionSol_criticalExpAnsatz {A a : ℝ → ℝ}
    (hA0 : A 0 = 1) (ha0 : a 0 = 0) :
    ¬ IsNoExtinctionSol (criticalExpAnsatz A a) := by
  intro hsol
  obtain ⟨h1, h2⟩ := (isNoExtinctionSol_def (criticalExpAnsatz A a)).mp hsol
  have hA_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt A (A t * (2 * a t - 1)) (Set.Ici 0) t := fun t ht ↦ by
    have ht1 := h1 t ht
    rw [show criticalExpAnsatz A a 1 = A from funext (criticalExpAnsatz_one A a)] at ht1
    refine ht1.congr_deriv ?_
    rw [criticalExpAnsatz_def]; simp only [Nat.reduceSub, pow_one]; ring
  have hA_ne_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), A t ≠ 0 :=
    (hA_deriv 0 le_rfl).continuousWithinAt.tendsto.eventually_ne
      (by rw [hA0]; exact one_ne_zero)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hA_ne_ev
  have hA_ne : ∀ t ∈ Set.Ico (0 : ℝ) δ, A t ≠ 0 := fun t ht ↦
    hδ_sub ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq, abs_of_nonneg ht.1] using ht.2), ht.1⟩
  have ha_deriv : ∀ t ∈ Set.Ico (0 : ℝ) δ,
      HasDerivWithinAt a (a t ^ 2 - 3 * a t + 1) (Set.Ici 0) t := fun t ht ↦ by
    have hdiv : HasDerivWithinAt (fun s ↦ criticalExpAnsatz A a 2 s / A s)
        (a t ^ 2 - 3 * a t + 1) (Set.Ici 0) t := by
      refine ((h2 2 (le_refl 2) t ht.1).fun_div (hA_deriv t ht.1)
        (hA_ne t ht)).congr_deriv ?_
      have hAt : A t ≠ 0 := hA_ne t ht
      simp only [criticalExpAnsatz_def]
      norm_num
      field_simp
      ring
    refine hdiv.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ico 0 δ, inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds ht.2), fun s hs ↦ ?_⟩) ?_
    · simp only [criticalExpAnsatz_def, Nat.reduceSub, pow_one]
      exact (mul_div_cancel_left₀ _ (hA_ne s hs)).symm
    · simp only [criticalExpAnsatz_def, Nat.reduceSub, pow_one]
      exact (mul_div_cancel_left₀ _ (hA_ne t ht)).symm
  have ha_zero : ∀ t ∈ Set.Ico (0 : ℝ) δ, a t = 0 := fun t ht ↦ by
    have hprod : HasDerivWithinAt (criticalExpAnsatz A a 3)
        (A t * (2 * a t - 1) * a t ^ 2 +
          A t * (2 * a t * (a t ^ 2 - 3 * a t + 1))) (Set.Ici 0) t := by
      rw [show criticalExpAnsatz A a 3 = fun s ↦ A s * a s ^ 2 by
        ext s; rw [criticalExpAnsatz_def]]
      have hsq : HasDerivWithinAt (fun s ↦ a s ^ 2)
          (2 * a t * (a t ^ 2 - 3 * a t + 1)) (Set.Ici 0) t := by
        simpa [mul_comm, mul_assoc] using (ha_deriv t ht).fun_pow 2
      exact ((hA_deriv t ht.1).fun_mul hsq).congr_deriv (by ring)
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Ici 0 t ht.1).eq hprod (h2 3 (by omega) t ht.1))
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, criticalExpAnsatz_def] at heq
    have hsq0 : A t * a t ^ 2 = 0 := by norm_num at heq; linear_combination -heq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left (hA_ne t ht))
  have hconst : HasDerivWithinAt a 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ico 0 δ, inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hδ_pos),
          fun t ht ↦ ha_zero t ht⟩)
      ha0
  have h01 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffOn_Ici 0 0 le_rfl).eq hconst (ha_deriv 0 ⟨le_rfl, hδ_pos⟩))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, ha0] at h01
  norm_num at h01

/-! ### 2. Long-time logarithmic decay `\eqref{P1:asymp}` and `\eqref{Pm:asymp}` -/

private lemma log_div_rpow_tendsto_zero {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun t : ℝ ↦ Real.log t / t ^ r) Filter.atTop (nhds 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero

private lemma log_div_id_tendsto_zero :
    Filter.Tendsto (fun t : ℝ ↦ Real.log t / t) Filter.atTop (nhds 0) :=
  (log_div_rpow_tendsto_zero zero_lt_one).congr fun _ ↦ by rw [Real.rpow_one]

private lemma log_div_one_add_tendsto_zero :
    Filter.Tendsto (fun t : ℝ ↦ Real.log t / (1 + t)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ log_div_id_tendsto_zero
  · exact (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      div_nonneg (Real.log_nonneg ht) (by linarith)
  · exact (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      div_le_div_of_nonneg_left (Real.log_nonneg ht) (by linarith) (by linarith)

/-- Integrated single-cell decay `\int_0^T P_1(t)\,dt \sim T / \ln T` as $T \to \infty$,
derived from `\eqref{P1:asymp-Lap}` via the Hardy--Littlewood--Karamata Tauberian theorem. -/
theorem tendsto_integral_noExtinctionProb_one_div_atTop :
    Filter.Tendsto
      (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, noExtinctionProb 1 t) / (T / Real.log T))
      Filter.atTop (nhds 1) := by
  let L : ℝ → ℝ := fun x ↦ (Real.log x)⁻¹
  have hL : Asymptotics.IsSlowlyVarying L := Asymptotics.isSlowlyVarying_log.inv
  have hneg : Filter.Tendsto (fun s : ℝ ↦ -Real.log s) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have heq : (fun s : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * noExtinctionProb 1 t)
      ~[nhdsWithin 0 (Set.Ioi 0)] (fun s ↦ (1 : ℝ) * s ^ (-1 : ℝ) * L s⁻¹) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hratio : Filter.Tendsto
        (fun s : ℝ ↦ (-Real.log s - Real.eulerMascheroniConstant) / (-Real.log s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hsub : Filter.Tendsto (fun s : ℝ ↦ 1 - Real.eulerMascheroniConstant / (-Real.log s))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hneg)
      rw [sub_zero] at hsub
      refine hsub.congr' ((hneg.eventually_gt_atTop 0).mono fun s hs ↦ ?_)
      dsimp only; symm; rw [sub_div, div_self hs.ne']
    have hprod := tendsto_noExtinctionLaplaceProb_one_div_asymp_nhdsGT_zero.div hratio one_ne_zero
    rw [div_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hneg.eventually_gt_atTop (|Real.eulerMascheroniConstant| + 1)] with s (hs : 0 < s) hs_log
    have hneg_log_ne : -Real.log s ≠ 0 := by linarith [abs_nonneg Real.eulerMascheroniConstant]
    have hden2 : -Real.log s - Real.eulerMascheroniConstant ≠ 0 := by
      linarith [le_abs_self Real.eulerMascheroniConstant]
    have hlap : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * noExtinctionProb 1 t) =
        noExtinctionLaplaceProb 1 s := by
      rw [← noExtinctionLaplace_def, noExtinctionLaplace_noExtinctionProb_eq le_rfl hs]
    dsimp only [Pi.div_apply, L]
    rw [hlap, noExtinctionLaplaceOneAsymp_def, Real.rpow_neg hs.le, Real.rpow_one, Real.log_inv]
    field_simp [hs.ne', hneg_log_ne, hden2]
  have hkar := hL.isEquivalent_integral_of_isEquivalent_laplace zero_le_one zero_lt_one
    ((continuousOn_noExtinctionProb 1).locallyIntegrableOn measurableSet_Ici)
    (fun s hs ↦ integrableOn_exp_neg_mul_of_bounded hs (continuousOn_noExtinctionProb 1)
      fun t ht ↦ abs_noExtinctionProb_le_one 1 ht)
    (fun _ ht ↦ noExtinctionProb_nonneg 1 ht.le) heq
  have hG : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
    norm_num
  have hg_ne : ∀ᶠ T : ℝ in Filter.atTop,
      (1 / Real.Gamma ((1 : ℝ) + 1)) * T ^ (1 : ℝ) * L T ≠ 0 :=
    (Filter.eventually_gt_atTop (1 : ℝ)).mono fun T hT ↦
      mul_ne_zero (mul_ne_zero (by rw [hG]; norm_num) (by positivity))
        (inv_ne_zero (Real.log_pos hT).ne')
  refine ((Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp hkar).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
  dsimp only [Pi.div_apply, L]
  rw [hG, div_one, one_mul, Real.rpow_one]
  field_simp [(by linarith : T ≠ 0), (Real.log_pos hT).ne']

/-- Single-cell long-time decay `\eqref{P1:asymp}` (`main.tex:332`):
$$P_1(t)\,\ln t \longrightarrow 1 \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_noExtinctionProb_one_mul_log_atTop :
    Filter.Tendsto (fun t : ℝ ↦ noExtinctionProb 1 t * Real.log t) Filter.atTop (nhds 1) := by
  let L : ℝ → ℝ := fun x ↦ (Real.log x)⁻¹
  have hL : Asymptotics.IsSlowlyVarying L := Asymptotics.isSlowlyVarying_log.inv
  have heq : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, noExtinctionProb 1 t) ~[Filter.atTop]
      (fun T ↦ (1 : ℝ) * T ^ (1 : ℝ) * L T) :=
    Asymptotics.isEquivalent_of_tendsto_one <|
      tendsto_integral_noExtinctionProb_one_div_atTop.congr' <|
        (Filter.eventually_gt_atTop (1 : ℝ)).mono fun T _ ↦ by
          dsimp only [Pi.div_apply, L]; rw [one_mul, Real.rpow_one, ← div_eq_mul_inv]
  have hden := hL.isEquivalent_of_integral_isEquivalent_of_monotone zero_lt_one zero_lt_one
    (Or.inr antitoneOn_noExtinctionProb_one)
    ((continuousOn_noExtinctionProb 1).locallyIntegrableOn measurableSet_Ici) heq
  have hg_ne : ∀ᶠ t : ℝ in Filter.atTop, (1 : ℝ) * 1 * t ^ ((1 : ℝ) - 1) * L t ≠ 0 :=
    (Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by simp [L, (Real.log_pos ht).ne']
  refine ((Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp hden).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t _
  dsimp only [Pi.div_apply, L]
  rw [sub_self, Real.rpow_zero, mul_one, mul_one, one_mul, div_inv_eq_mul]

private lemma mul_noExtinctionProb_eq_conv {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (m : ℝ) * noExtinctionProb m t = (m : ℝ) * criticalBranchingProb m t +
      ∫ τ in (0 : ℝ)..t, noExtinctionProb 1 (t - τ) * ((m : ℝ) * criticalBranchingProb m τ) := by
  rw [noExtinctionProb_of_pos hm, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  have hcongr : (∫ τ in (0 : ℝ)..t,
        (m : ℝ) * (noExtinctionProbOne τ * criticalBranchingProb m (t - τ))) =
      ∫ τ in (0 : ℝ)..t, noExtinctionProb 1 τ * ((m : ℝ) * criticalBranchingProb m (t - τ)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    rw [noExtinctionProb_one_eq hτ.1]; ring
  rw [hcongr]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun u : ℝ ↦ noExtinctionProb 1 (t - u) * ((m : ℝ) * criticalBranchingProb m u)) t
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  exact h

private lemma intervalIntegrable_noExtinction_conv {m : ℕ} {t a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    IntervalIntegrable
      (fun τ : ℝ ↦ noExtinctionProb 1 (t - τ) * ((m : ℝ) * criticalBranchingProb m τ))
      MeasureTheory.volume a b := by
  have hc : ContinuousOn
      (fun τ : ℝ ↦ noExtinctionProb 1 (t - τ) * ((m : ℝ) * criticalBranchingProb m τ))
      (Set.Icc a b) :=
    ((continuousOn_noExtinctionProb 1).comp
      (continuousOn_const.sub continuousOn_id : ContinuousOn (fun τ : ℝ ↦ t - τ) (Set.Icc a b))
      fun (_ : ℝ) hτ ↦ sub_nonneg.mpr (hτ.2.trans hb)).mul
      (continuousOn_const.mul ((continuousOn_criticalBranchingProb_Ici m).mono
        fun (_ : ℝ) hτ ↦ ha.trans hτ.1))
  exact (Set.uIcc_of_le hab ▸ hc).intervalIntegrable

private lemma intervalIntegral_noExtinction_conv_bounds {m : ℕ} (hm : 1 ≤ m) {t a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    noExtinctionProb 1 (t - a) * ((b / (1 + b)) ^ m - (a / (1 + a)) ^ m) ≤
      (∫ τ in a..b, noExtinctionProb 1 (t - τ) * ((m : ℝ) * criticalBranchingProb m τ)) ∧
    (∫ τ in a..b, noExtinctionProb 1 (t - τ) * ((m : ℝ) * criticalBranchingProb m τ)) ≤
      noExtinctionProb 1 (t - b) * ((b / (1 + b)) ^ m - (a / (1 + a)) ^ m) := by
  have hi_cb : IntervalIntegrable (fun τ : ℝ ↦ (m : ℝ) * criticalBranchingProb m τ)
      MeasureTheory.volume a b := by
    have hc : ContinuousOn (fun τ : ℝ ↦ (m : ℝ) * criticalBranchingProb m τ) (Set.Icc a b) :=
      continuousOn_const.mul ((continuousOn_criticalBranchingProb_Ici m).mono
        fun _ hτ ↦ ha.trans hτ.1)
    exact (Set.uIcc_of_le hab ▸ hc).intervalIntegrable
  have hi_F := intervalIntegrable_noExtinction_conv (m := m) ha hab hb
  have heval := intervalIntegral_mul_criticalBranchingProb hm ha (ha.trans hab)
  constructor
  · rw [← heval, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hi_cb.const_mul _) hi_F fun τ hτ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (antitoneOn_noExtinctionProb_one (sub_nonneg.mpr (hτ.2.trans hb))
        (sub_nonneg.mpr (hab.trans hb))
        (by linarith [hτ.1]))
      (mul_nonneg (Nat.cast_nonneg m) (criticalBranchingProb_nonneg m (ha.trans hτ.1)))
  · rw [← heval, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hi_F (hi_cb.const_mul _) fun τ hτ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (antitoneOn_noExtinctionProb_one (sub_nonneg.mpr hb) (sub_nonneg.mpr (hτ.2.trans hb))
        (by linarith [hτ.2]))
      (mul_nonneg (Nat.cast_nonneg m) (criticalBranchingProb_nonneg m (ha.trans hτ.1)))

private lemma one_sub_pow_le_mul {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (m : ℕ) :
    1 - b ^ m ≤ (m : ℝ) * (1 - b) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have hmul := mul_le_mul hb1 ih (sub_nonneg.mpr (pow_le_one₀ hb0 hb1)) zero_le_one
    push_cast; linarith

private lemma tendsto_prob_one_scaled_mul_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ noExtinctionProb 1 (c * t) * Real.log t)
      Filter.atTop (nhds 1) := by
  have h1 := tendsto_noExtinctionProb_one_mul_log_atTop.comp (Filter.tendsto_id.const_mul_atTop hc)
  have hratio : Filter.Tendsto (fun t : ℝ ↦ Real.log t / Real.log (c * t))
      Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := Real.log c)).div_atTop Real.tendsto_log_atTop |>.add
        (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    simp only [zero_add, div_one] at h
    refine h.congr' ((Filter.eventually_gt_atTop (max 1 (1 / c))).mono fun t ht ↦ ?_)
    have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
    have hct : 1 < c * t :=
      ((div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ht)).trans_eq (mul_comm _ _)
    dsimp only [Pi.div_apply, Pi.add_apply]
    rw [Real.log_mul hc.ne' (by linarith)]
    field_simp [(Real.log_pos ht1).ne', (Real.log_pos hct).ne']
  have hprod := h1.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ((Filter.eventually_gt_atTop (max 1 (1 / c))).mono fun t ht ↦ ?_)
  have hct : 1 < c * t :=
    ((div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ht)).trans_eq (mul_comm _ _)
  dsimp only [Function.comp_apply, id_eq]
  field_simp [(Real.log_pos hct).ne']

/-- Long-time decay `\eqref{Pm:asymp}` (`main.tex:355`) for every $m \ge 1$:
$$m\,P_m(t)\,\ln t \longrightarrow 1 \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_mul_noExtinctionProb_mul_log_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun t : ℝ ↦ (m : ℝ) * noExtinctionProb m t * Real.log t)
      Filter.atTop (nhds 1) := by
  have hP1_half : Filter.Tendsto (fun t : ℝ ↦ noExtinctionProb 1 (t / 2) * Real.log t)
      Filter.atTop (nhds 1) := by
    simpa [div_eq_inv_mul] using tendsto_prob_one_scaled_mul_log (by norm_num : (0 : ℝ) < 1 / 2)
  have h_crit_int : Filter.Tendsto
      (fun t : ℝ ↦ ((t / 2) / (1 + t / 2)) ^ m) Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun t : ℝ ↦ (t / 2) / (1 + t / 2)) Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Filter.tendsto_id |>.add
          (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
      simp only [zero_add, div_one] at h
      refine h.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      dsimp only [Pi.div_apply, Pi.add_apply, id_eq]
      field_simp [ht.ne', (by linarith : 1 + t / 2 ≠ 0)]
    simpa using hdiv.pow m
  have hcrit_head : Filter.Tendsto
      (fun t : ℝ ↦ (m : ℝ) * criticalBranchingProb m t * Real.log t) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ log_div_one_add_tendsto_zero
    · exact (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
          (criticalBranchingProb_nonneg m (by linarith))) (Real.log_nonneg ht)
    · exact (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        (mul_le_mul_of_nonneg_right (mul_criticalBranchingProb_le hm (by linarith))
          (Real.log_nonneg ht)).trans_eq (by ring)
  have htail_zero : Filter.Tendsto
      (fun t : ℝ ↦ (m : ℝ) * Real.log t / (1 + t / 2)) Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := (2 * (m : ℝ)))).mul log_div_id_tendsto_zero)
    rw [mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · exact (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg ht)) (by linarith)
    · exact (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
        calc (m : ℝ) * Real.log t / (1 + t / 2)
          _ ≤ (m : ℝ) * Real.log t / (t / 2) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg ht)) (by linarith) (by linarith)
          _ = 2 * (m : ℝ) * (Real.log t / t) := by ring
  have hcomb_low := hcrit_head.add (tendsto_noExtinctionProb_one_mul_log_atTop.mul h_crit_int)
  rw [mul_one, zero_add] at hcomb_low
  have hcomb_up := hcrit_head.add ((hP1_half.mul h_crit_int).add htail_zero)
  rw [mul_one, add_zero, zero_add] at hcomb_up
  have h_bounds : ∀ᶠ t : ℝ in Filter.atTop,
      ((m : ℝ) * criticalBranchingProb m t * Real.log t +
        noExtinctionProb 1 t * Real.log t * ((t / 2) / (1 + t / 2)) ^ m ≤
        (m : ℝ) * noExtinctionProb m t * Real.log t) ∧
      ((m : ℝ) * noExtinctionProb m t * Real.log t ≤
        (m : ℝ) * criticalBranchingProb m t * Real.log t +
          (noExtinctionProb 1 (t / 2) * Real.log t * ((t / 2) / (1 + t / 2)) ^ m +
            (m : ℝ) * Real.log t / (1 + t / 2))) := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with t ht
    have ht0 : 0 ≤ t := by linarith
    have ht2 : 0 ≤ t / 2 := by linarith
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    let F : ℝ → ℝ := fun τ ↦ noExtinctionProb 1 (t - τ) * ((m : ℝ) * criticalBranchingProb m τ)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_noExtinction_conv (m := m) (t := t) le_rfl ht2 (by linarith))
      (intervalIntegrable_noExtinction_conv (m := m) (t := t) ht2 (by linarith) le_rfl)).symm
    obtain ⟨hI1_lb, hI1_ub⟩ :=
      intervalIntegral_noExtinction_conv_bounds (t := t) hm le_rfl ht2 (by linarith)
    simp only [sub_zero, zero_div, zero_pow (by omega : m ≠ 0),
      show t - t / 2 = t / 2 by ring] at hI1_lb hI1_ub
    have hI2_nn : 0 ≤ ∫ τ in (t / 2)..t, F τ :=
      intervalIntegral.integral_nonneg (by linarith) fun τ hτ ↦
        mul_nonneg (noExtinctionProb_nonneg 1 (sub_nonneg.mpr hτ.2))
          (mul_nonneg (Nat.cast_nonneg m) (criticalBranchingProb_nonneg m (ht2.trans hτ.1)))
    have hI2_ub : (∫ τ in (t / 2)..t, F τ) ≤ (m : ℝ) / (1 + t / 2) := by
      have hc_cb : ContinuousOn (fun τ : ℝ ↦ (m : ℝ) * criticalBranchingProb m τ)
          (Set.Icc (t / 2) t) :=
        continuousOn_const.mul ((continuousOn_criticalBranchingProb_Ici m).mono
          fun _ hτ ↦ ht2.trans hτ.1)
      have h1 : (∫ τ in (t / 2)..t, F τ) ≤
          ∫ τ in (t / 2)..t, (m : ℝ) * criticalBranchingProb m τ :=
        intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_noExtinction_conv (m := m) (t := t) ht2 (by linarith) le_rfl)
          (Set.uIcc_of_le (by linarith : t / 2 ≤ t) ▸ hc_cb).intervalIntegrable fun τ hτ ↦
            mul_le_of_le_one_left
              (mul_nonneg (Nat.cast_nonneg m) (criticalBranchingProb_nonneg m (ht2.trans hτ.1)))
              (noExtinctionProb_le_one 1 (sub_nonneg.mpr hτ.2))
      rw [intervalIntegral_mul_criticalBranchingProb hm ht2 ht0] at h1
      have ha_le : (t / (1 + t)) ^ m ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
      have hpow_le := one_sub_pow_le_mul (by positivity : 0 ≤ (t / 2) / (1 + t / 2))
        ((div_le_one (by linarith)).mpr (by linarith)) m
      rw [show 1 - (t / 2) / (1 + t / 2) = 1 / (1 + t / 2) by
        field_simp [(by linarith : 1 + t / 2 ≠ 0)]; ring, mul_one_div] at hpow_le
      linarith
    rw [mul_noExtinctionProb_eq_conv hm ht0, hsplit, add_mul]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (by linarith :
        noExtinctionProb 1 t * ((t / 2) / (1 + t / 2)) ^ m ≤
          (∫ τ in (0 : ℝ)..(t / 2), F τ) + ∫ τ in (t / 2)..t, F τ) hlog_nn]
    · have hmul := mul_le_mul_of_nonneg_right (add_le_add hI1_ub hI2_ub) hlog_nn
      have h_eq :
          (noExtinctionProb 1 (t / 2) * ((t / 2) / (1 + t / 2)) ^ m +
            (m : ℝ) / (1 + t / 2)) * Real.log t =
          noExtinctionProb 1 (t / 2) * Real.log t * ((t / 2) / (1 + t / 2)) ^ m +
            (m : ℝ) * Real.log t / (1 + t / 2) := by ring
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomb_low hcomb_up
    (h_bounds.mono fun _ h ↦ h.1) (h_bounds.mono fun _ h ↦ h.2)

/-- Slow logarithmic variation of the time derivative:
$P_m'(t)\,\ln t \to 0$ as $t \to \infty$ for every $m \ge 1$. -/
theorem tendsto_deriv_noExtinctionProb_mul_log_zero {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun t : ℝ ↦ deriv (noExtinctionProb m) t * Real.log t)
      Filter.atTop (nhds 0) := by
  obtain ⟨h1, h2⟩ := (isNoExtinctionSol_def noExtinctionProb).mp isNoExtinctionSol_noExtinctionProb
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hlim := (tendsto_mul_noExtinctionProb_mul_log_atTop (m := 1) (le_refl 1)).neg.add
      (tendsto_mul_noExtinctionProb_mul_log_atTop (m := 2) (by omega))
    rw [neg_add_cancel] at hlim
    refine hlim.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    rw [((h1 t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]; push_cast; ring
  · have hlim := ((tendsto_mul_noExtinctionProb_mul_log_atTop (m := m + 1) (by omega)).sub
      ((tendsto_mul_noExtinctionProb_mul_log_atTop (m := m) hm).const_mul 2)).add
      (tendsto_mul_noExtinctionProb_mul_log_atTop (m := m - 1) (by omega))
    norm_num at hlim
    refine hlim.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    rw [((h2 m hm2 t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring

/-! ### 3. Moment ODE instantiations and growth asymptotics -/

/-- First-moment ODE for `noExtinctionProb` (`main.tex:361`):
$\frac{d}{dt}\langle m \rangle(t) = P_1(t)$ for $t > 0$. -/
theorem hasDerivAt_noExtinctionMoment_noExtinctionProb_one {t : ℝ} (ht : 0 < t) :
    HasDerivAt (noExtinctionMoment noExtinctionProb 1) (noExtinctionProb 1 t) t :=
  hasDerivAt_noExtinctionMoment_one isNoExtinctionSol_noExtinctionProb ht
    (exists_dom_deriv_noExtinctionProb 1 ht) (summable_pow_mul_noExtinctionProb_succ 2 ht.le)

/-- Second-moment ODE for `noExtinctionProb` (`main.tex:368`):
$\frac{d}{dt}\langle m^2 \rangle(t) = 2\langle m \rangle(t) + P_1(t)$ for $t > 0$. -/
theorem hasDerivAt_noExtinctionMoment_noExtinctionProb_two {t : ℝ} (ht : 0 < t) :
    HasDerivAt (noExtinctionMoment noExtinctionProb 2)
      (2 * noExtinctionMoment noExtinctionProb 1 t + noExtinctionProb 1 t) t :=
  hasDerivAt_noExtinctionMoment_two isNoExtinctionSol_noExtinctionProb ht
    (exists_dom_deriv_noExtinctionProb 2 ht) (summable_pow_mul_noExtinctionProb_succ 3 ht.le)

/-- General $k$-th moment evolution equation `\eqref{mk:growth-eq}` (`main.tex:377`) instantiated
at `noExtinctionProb` for all $k \ge 1$ and $t > 0$. -/
theorem hasDerivAt_noExtinctionMoment_noExtinctionProb {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (noExtinctionMoment noExtinctionProb k)
      (2 * ∑ a ∈ Finset.Icc 1 (k / 2),
          (Nat.choose k (2 * a) : ℝ) *
            noExtinctionMoment noExtinctionProb (k - 2 * a + 1) t +
        noExtinctionProb 1 t) t :=
  hasDerivAt_noExtinctionMoment isNoExtinctionSol_noExtinctionProb hk ht
    (exists_dom_deriv_noExtinctionProb k ht)
    (summable_pow_mul_noExtinctionProb_succ k ht.le)
    (summable_pow_mul_noExtinctionProb_succ (k + 1) ht.le)

/-- Zeroth moment $\langle m^0 \rangle(t) = 1$ for `noExtinctionProb` (`main.tex:394`). -/
theorem noExtinctionMoment_noExtinctionProb_zero {t : ℝ} (ht : 0 ≤ t) :
    noExtinctionMoment noExtinctionProb 0 t = 1 :=
  noExtinctionMoment_zero (hasSum_noExtinctionProb_succ ht).tsum_eq

/-- First-moment growth asymptotic `\eqref{m-av:growth}` (`main.tex:366`):
$\langle m \rangle(t) \sim t / \ln t$ as $t \to \infty$. -/
theorem tendsto_noExtinctionMoment_one_div_atTop :
    Filter.Tendsto
      (fun t : ℝ ↦ noExtinctionMoment noExtinctionProb 1 t / (t / Real.log t))
      Filter.atTop (nhds 1) := by
  have hsum := (log_div_id_tendsto_zero.congr fun _ ↦ (one_div_div _ _).symm).add
    tendsto_integral_noExtinctionProb_one_div_atTop
  rw [zero_add] at hsum
  refine hsum.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [noExtinctionMoment_def, tsum_pow_mul_noExtinctionProb_eq 1 (by linarith),
    criticalBranchingMoment_one (by linarith)]
  have hcongr : (∫ τ in (0 : ℝ)..t, noExtinctionProb 1 τ * criticalBranchingMoment 1 (t - τ)) =
      ∫ τ in (0 : ℝ)..t, noExtinctionProb 1 τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hτ
      rw [criticalBranchingMoment_one (sub_nonneg.mpr hτ.2), mul_one]
  rw [hcongr, ← add_div]

private lemma tendsto_rpow_div_log_atTop {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ (k : ℝ) / Real.log t) Filter.atTop Filter.atTop :=
  ((Asymptotics.isSlowlyVarying_log.inv.tendsto_rpow_mul_atTop
    (Real.measurable_log.inv) (Nat.cast_pos.mpr hk))).congr fun _ ↦ (div_eq_mul_inv _ _).symm

private lemma tendsto_integral_div_of_asymptotic {f g G : ℝ → ℝ}
    (hf_loc : MeasureTheory.LocallyIntegrableOn f (Set.Ici 2))
    (hg_loc : MeasureTheory.LocallyIntegrableOn g (Set.Ici 2))
    (hg_pos : ∀ᶠ t in Filter.atTop, 0 < g t)
    (hfg : Filter.Tendsto (fun t : ℝ ↦ f t / g t) Filter.atTop (nhds 1))
    (hG_top : Filter.Tendsto G Filter.atTop Filter.atTop)
    (hG_eq : Filter.Tendsto (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, g t) / G x) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, f t) / G x) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hfg.eventually (Metric.ball_mem_nhds 1 hη))
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hg_pos
  let X : ℝ := max 2 (max X₁ X₂)
  have hX2 : 2 ≤ X := le_max_left _ _
  have h_err1 : Filter.Tendsto
      (fun x : ℝ ↦ ((∫ t in (2 : ℝ)..X, f t) - (1 - η) * ∫ t in (2 : ℝ)..X, g t) / G x)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hG_top
  have h_err2 : Filter.Tendsto
      (fun x : ℝ ↦ ((∫ t in (2 : ℝ)..X, f t) - (1 + η) * ∫ t in (2 : ℝ)..X, g t) / G x)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hG_top
  have hev := (h_err1.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hη) hη)).and
    ((h_err2.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hη) hη)).and
      ((hG_eq.eventually (Metric.ball_mem_nhds 1 hη)).and (hG_top.eventually_gt_atTop 0)))
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop X).and hev)
  refine ⟨Y, fun x hx ↦ ?_⟩
  obtain ⟨hxX, he1, he2, hG_b, hGx⟩ := hY x hx
  have hi : ∀ {h : ℝ → ℝ}, MeasureTheory.LocallyIntegrableOn h (Set.Ici 2) →
      ∀ {a b : ℝ}, 2 ≤ a → a ≤ b → IntervalIntegrable h MeasureTheory.volume a b :=
    fun {_} hh {_ _} ha hab ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hh.integrableOn_compact_subset (fun _ ht ↦ ha.trans ht.1) isCompact_Icc)
  have hf_bounds : ∀ t ∈ Set.Icc X x, (1 - η) * g t ≤ f t ∧ f t ≤ (1 + η) * g t := fun t ht ↦ by
    have hgt : 0 < g t := hX₂ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht.1)
    have hd := hX₁ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht.1)
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by nlinarith [(lt_div_iff₀ hgt).mp (show 1 - η < f t / g t by linarith [hd.1])],
      by nlinarith [(div_lt_iff₀ hgt).mp (show f t / g t < 1 + η by linarith [hd.2])]⟩
  have hm_low := intervalIntegral.integral_mono_on hxX ((hi hg_loc hX2 hxX).const_mul (1 - η))
    (hi hf_loc hX2 hxX) fun t ht ↦ (hf_bounds t ht).1
  have hm_up := intervalIntegral.integral_mono_on hxX (hi hf_loc hX2 hxX)
    ((hi hg_loc hX2 hxX).const_mul (1 + η)) fun t ht ↦ (hf_bounds t ht).2
  rw [intervalIntegral.integral_const_mul] at hm_low hm_up
  have sf := intervalIntegral.integral_add_adjacent_intervals
    (hi hf_loc le_rfl hX2) (hi hf_loc hX2 hxX)
  have sg := intervalIntegral.integral_add_adjacent_intervals
    (hi hg_loc le_rfl hX2) (hi hg_loc hX2 hxX)
  have h_low : (1 - η) * (∫ t in (2 : ℝ)..x, g t) +
      ((∫ t in (2 : ℝ)..X, f t) - (1 - η) * ∫ t in (2 : ℝ)..X, g t) ≤
      ∫ t in (2 : ℝ)..x, f t := by rw [← sg, mul_add] at *; linarith
  have h_up : (∫ t in (2 : ℝ)..x, f t) ≤ (1 + η) * (∫ t in (2 : ℝ)..x, g t) +
      ((∫ t in (2 : ℝ)..X, f t) - (1 + η) * ∫ t in (2 : ℝ)..X, g t) := by
    rw [← sg, mul_add] at *; linarith
  have hdiv_low : (1 - η) * ((∫ t in (2 : ℝ)..x, g t) / G x) +
      ((∫ t in (2 : ℝ)..X, f t) - (1 - η) * ∫ t in (2 : ℝ)..X, g t) / G x ≤
      (∫ t in (2 : ℝ)..x, f t) / G x := by
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h_low hGx.le
  have hdiv_up : (∫ t in (2 : ℝ)..x, f t) / G x ≤ (1 + η) * ((∫ t in (2 : ℝ)..x, g t) / G x) +
      ((∫ t in (2 : ℝ)..X, f t) - (1 + η) * ∫ t in (2 : ℝ)..X, g t) / G x := by
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h_up hGx.le
  rw [Real.dist_eq, abs_lt] at hG_b ⊢
  have h1m : 0 ≤ 1 - η := by linarith [min_le_right (ε / 4) (1 / 2)]
  have h1p : 1 + η ≤ 3 / 2 := by linarith [min_le_right (ε / 4) (1 / 2)]
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  constructor <;> nlinarith [he1.1, he2.2]

/-- General $k$-th moment growth asymptotic `\eqref{mk:growth}` (`main.tex:391`) for every
$k \ge 1$:
$$\langle m^k \rangle(t) \sim (k - 1)!\,\frac{t^k}{\ln t} \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_noExtinctionMoment_div_atTop {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun t : ℝ ↦ noExtinctionMoment noExtinctionProb k t / noExtinctionMomentAsymp k t)
      Filter.atTop (nhds 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · refine tendsto_noExtinctionMoment_one_div_atTop.congr fun t ↦ ?_
      rw [noExtinctionMomentAsymp_def]; simp
    · let f : ℝ → ℝ := fun t ↦
        2 * ∑ a ∈ Finset.Icc 1 (k / 2),
          (Nat.choose k (2 * a) : ℝ) * noExtinctionMoment noExtinctionProb (k - 2 * a + 1) t +
        noExtinctionProb 1 t
      let g : ℝ → ℝ := fun t ↦
        (k : ℝ) * (Nat.factorial (k - 1) : ℝ) * (t ^ ((k - 1 : ℕ) : ℝ) / Real.log t)
      let G : ℝ → ℝ := fun t ↦ noExtinctionMomentAsymp k t
      have hf_cont : ContinuousOn f (Set.Ici 2) := by
        have hsum_cont : ∀ s : Finset ℕ, (∀ a ∈ s, 1 ≤ k - 2 * a + 1) →
            ContinuousOn (fun t ↦ ∑ a ∈ s, (Nat.choose k (2 * a) : ℝ) *
              noExtinctionMoment noExtinctionProb (k - 2 * a + 1) t) (Set.Ici 2) := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp [continuousOn_const]
          | @insert a s has ih_s =>
            intro ha
            simp_rw [Finset.sum_insert has]
            refine (continuousOn_const.mul fun t ht ↦ ?_).add
              (ih_s fun b hb ↦ ha b (Finset.mem_insert_of_mem hb))
            exact (hasDerivAt_noExtinctionMoment_noExtinctionProb
              (ha a (Finset.mem_insert_self a s))
              (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp ht))).continuousAt.continuousWithinAt
        exact (continuousOn_const.mul (hsum_cont _ fun _ _ ↦ by omega)).add
          ((continuousOn_noExtinctionProb 1).mono (Set.Ici_subset_Ici.mpr (by norm_num)))
      have hg_cont : ContinuousOn g (Set.Ici 2) :=
        continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦
          Or.inl (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp ht)).ne').div
          (Real.continuousOn_log.mono fun t ht ↦
            (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp ht)).ne')
          fun t ht ↦ (Real.log_pos (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp ht))).ne')
      have hfg : Filter.Tendsto (fun t : ℝ ↦ f t / g t) Filter.atTop (nhds 1) := by
        have h_main : Filter.Tendsto (fun t : ℝ ↦
            (2 * (Nat.choose k 2 : ℝ) * noExtinctionMoment noExtinctionProb (k - 1) t) / g t)
            Filter.atTop (nhds 1) := by
          refine (ih (k - 1) (by omega) (by omega)).congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
          have hchoose : 2 * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
            have hnat : 2 * Nat.choose k 2 = k * (k - 1) := by
              rw [Nat.choose_two_right]
              exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
            have hcast : (2 : ℝ) * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
          have hfac : (Nat.factorial (k - 1) : ℝ) =
              ((k : ℝ) - 1) * (Nat.factorial (k - 2) : ℝ) := by
            rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
              Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ k)]
            ring
          have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith
          dsimp only [g]
          rw [noExtinctionMomentAsymp_def, Real.rpow_natCast, hchoose, hfac,
            show k - 1 - 1 = k - 2 by omega]
          field_simp [(by positivity : (k : ℝ) ≠ 0), hkm1_ne,
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (Nat.factorial (k - 2) : ℝ) ≠ 0),
            (pow_ne_zero (k - 1) (by linarith) : t ^ (k - 1) ≠ 0), (Real.log_pos ht).ne']
        have h_rem : ∀ a ∈ Finset.Icc 2 (k / 2), Filter.Tendsto (fun t : ℝ ↦
            (2 * (Nat.choose k (2 * a) : ℝ) *
              noExtinctionMoment noExtinctionProb (k - 2 * a + 1) t) / g t)
            Filter.atTop (nhds 0) := fun a ha ↦ by
          rw [Finset.mem_Icc] at ha
          have hdeg : Filter.Tendsto (fun t : ℝ ↦
              ((2 * (Nat.choose k (2 * a) : ℝ) * (Nat.factorial (k - 2 * a) : ℝ)) /
                ((k : ℝ) * (Nat.factorial (k - 1) : ℝ))) *
                (t ^ (k - 2 * a + 1) / t ^ (k - 1))) Filter.atTop (nhds 0) := by
            have hp : Filter.Tendsto (fun t : ℝ ↦ (t ^ ((k - 1) - (k - 2 * a + 1)))⁻¹)
                Filter.atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by omega))
            simpa [mul_zero] using (hp.const_mul _).congr'
              ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
                rw [show t ^ (k - 1) =
                  t ^ (k - 2 * a + 1) * t ^ ((k - 1) - (k - 2 * a + 1)) by
                    rw [← pow_add]; congr 1; omega,
                  div_mul_cancel_left₀ (pow_ne_zero _ ht.ne')])
          simpa [mul_one] using ((ih (k - 2 * a + 1) (by omega) (by omega)).mul hdeg).congr'
            ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
              dsimp only [g]
              rw [noExtinctionMomentAsymp_def, Nat.add_sub_cancel, Real.rpow_natCast]
              field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
                  (Nat.factorial (k - 2 * a) : ℝ) ≠ 0),
                (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
                  (Nat.factorial (k - 1) : ℝ) ≠ 0),
                (by positivity : (k : ℝ) ≠ 0),
                (pow_ne_zero _ (by linarith) : t ^ (k - 2 * a + 1) ≠ 0), (Real.log_pos ht).ne'])
        have h_p1 : Filter.Tendsto (fun t : ℝ ↦ noExtinctionProb 1 t / g t)
            Filter.atTop (nhds 0) := by
          have htop : Filter.Tendsto g Filter.atTop Filter.atTop :=
            (tendsto_rpow_div_log_atTop (by omega : 1 ≤ k - 1)).const_mul_atTop (by positivity)
          refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp htop)
          filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), htop.eventually_gt_atTop 0]
            with t ht hg_pos
          rw [Real.norm_eq_abs, abs_div,
            abs_of_nonneg (noExtinctionProb_nonneg 1 (zero_le_one.trans ht.le)),
            abs_of_pos hg_pos]
          exact (div_le_div_of_nonneg_right
            (noExtinctionProb_le_one 1 (zero_le_one.trans ht.le)) hg_pos.le).trans_eq
            (one_div (g t))
        have h_tot := (h_main.add (tendsto_finsetSum (Finset.Icc 2 (k / 2)) h_rem)).add h_p1
        simp only [Finset.sum_const_zero, add_zero] at h_tot
        refine h_tot.congr fun t ↦ ?_
        have hIcc : Finset.Icc 1 (k / 2) = insert 1 (Finset.Icc 2 (k / 2)) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        dsimp only [f]
        rw [hIcc, Finset.sum_insert (by simp), mul_add, Finset.mul_sum, Nat.mul_one,
          show k - 2 + 1 = k - 1 by omega, add_div, add_div, Finset.sum_div]
        simp only [mul_assoc]
      have hG_top : Filter.Tendsto G Filter.atTop Filter.atTop := by
        have hG_eq_fun : G = fun t ↦ (Nat.factorial (k - 1) : ℝ) * (t ^ (k : ℝ) / Real.log t) :=
          funext fun t ↦ by dsimp only [G]; rw [noExtinctionMomentAsymp_def, Real.rpow_natCast]
        rw [hG_eq_fun]
        exact (tendsto_rpow_div_log_atTop hk).const_mul_atTop (by positivity)
      have hG_eq : Filter.Tendsto (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, g t) / G x)
          Filter.atTop (nhds 1) := by
        have hloc_log : MeasureTheory.LocallyIntegrableOn
            (fun t : ℝ ↦ t ^ ((k - 1 : ℕ) : ℝ) * (Real.log t)⁻¹) (Set.Ici 2) :=
          ContinuousOn.locallyIntegrableOn
            ((ContinuousOn.rpow_const continuousOn_id fun s hs ↦
              Or.inl (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hs)).ne').mul
              ((Real.continuousOn_log.mono fun s hs ↦
                (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hs)).ne').inv₀
                fun s hs ↦ (Real.log_pos (lt_of_lt_of_le (by norm_num)
                  (Set.mem_Ici.mp hs))).ne'))
            measurableSet_Ici
        have hkar := Asymptotics.isSlowlyVarying_log.inv.isEquivalent_integral_rpow_mul
          (Real.measurable_log.inv)
          (by linarith [(Nat.cast_nonneg (k - 1) : (0 : ℝ) ≤ (k - 1 : ℕ))] :
            (-1 : ℝ) < ((k - 1 : ℕ) : ℝ))
          (by norm_num) hloc_log
        have hg_ne : ∀ᶠ x : ℝ in Filter.atTop,
            x ^ (((k - 1 : ℕ) : ℝ) + 1) * (Real.log x)⁻¹ / (((k - 1 : ℕ) : ℝ) + 1) ≠ 0 :=
          (Filter.eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦
            div_ne_zero (mul_ne_zero (by positivity) (inv_ne_zero (Real.log_pos hx).ne'))
              (by positivity : (((k - 1 : ℕ) : ℝ) + 1) ≠ 0)
        refine ((Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp hkar).congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
        have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
        have hint_eq : (∫ t in (2 : ℝ)..x, g t) = ((k : ℝ) * (Nat.factorial (k - 1) : ℝ)) *
            ∫ t in (2 : ℝ)..x, t ^ ((k - 1 : ℕ) : ℝ) * (Real.log t)⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [g]; ring
        dsimp only [Pi.div_apply, G]
        rw [hint_eq, noExtinctionMomentAsymp_def, hk_eq, Real.rpow_natCast]
        field_simp [(by positivity : (k : ℝ) * (Nat.factorial (k - 1) : ℝ) ≠ 0),
          (Real.log_pos hx).ne', (pow_ne_zero k (by linarith) : x ^ k ≠ 0)]
      have h_int_lim := tendsto_integral_div_of_asymptotic
        (hf_cont.locallyIntegrableOn measurableSet_Ici)
        (hg_cont.locallyIntegrableOn measurableSet_Ici)
        ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
          dsimp only [g]; exact mul_pos (by positivity) (div_pos (by positivity) (Real.log_pos ht)))
        hfg hG_top hG_eq
      have htot := (tendsto_const_nhds (x := noExtinctionMoment noExtinctionProb k 2)).div_atTop
        hG_top |>.add h_int_lim
      rw [zero_add] at htot
      refine htot.congr' ((Filter.eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ ?_)
      have hftc : (∫ t in (2 : ℝ)..x, f t) =
          noExtinctionMoment noExtinctionProb k x - noExtinctionMoment noExtinctionProb k 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hasDerivAt_noExtinctionMoment_noExtinctionProb hk
            (by rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]))
          ((hf_cont.mono (Set.uIcc_of_le hx ▸ Set.Icc_subset_Ici_self)).intervalIntegrable)
      rw [hftc, ← add_div, add_sub_cancel]

/-- Second-moment growth asymptotic `\eqref{m2:growth}` (`main.tex:371`):
$\langle m^2 \rangle(t) \sim t^2 / \ln t$ as $t \to \infty$. -/
theorem tendsto_noExtinctionMoment_two_div_atTop :
    Filter.Tendsto
      (fun t : ℝ ↦ noExtinctionMoment noExtinctionProb 2 t / (t ^ 2 / Real.log t))
      Filter.atTop (nhds 1) := by
  refine (tendsto_noExtinctionMoment_div_atTop (by omega : 1 ≤ 2)).congr fun t ↦ ?_
  rw [noExtinctionMomentAsymp_def]; norm_num

/-! ### 4. Full exponential scaling limit `\eqref{Pm:scaling-final}` -/

private lemma tendsto_pow_div_one_add {m : ℝ → ℕ} {u : ℝ → ℝ} {c : ℝ}
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop)
    (hmu : Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) / u t) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun t : ℝ ↦ (u t / (1 + u t)) ^ m t) Filter.atTop
      (nhds (Real.exp (-c))) := by
  have hu_ratio : Filter.Tendsto (fun t : ℝ ↦ u t / (1 + u t)) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_inv_atTop_zero.comp hu).add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    simp only [zero_add, div_one] at h
    refine h.congr' ((hu.eventually_gt_atTop 0).mono fun t ht ↦ ?_)
    dsimp only [Pi.div_apply, Pi.add_apply, Function.comp_apply]
    field_simp [ht.ne', (by linarith : 1 + u t ≠ 0)]
  have hlow : Filter.Tendsto (fun t : ℝ ↦ ((m t : ℝ) / u t) * (u t / (1 + u t)))
      Filter.atTop (nhds c) := by simpa using hmu.mul hu_ratio
  have hlog : Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) * Real.log (1 + 1 / u t))
      Filter.atTop (nhds c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hmu ?_ ?_
    · filter_upwards [hu.eventually_gt_atTop 0] with t ht
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + 1 / u t))
      rw [Real.log_inv] at hinv
      have hle : 1 / (1 + u t) ≤ Real.log (1 + 1 / u t) := by
        have heq : (1 + 1 / u t)⁻¹ - 1 = -(1 / (1 + u t)) := by field_simp; ring
        linarith
      rw [show ((m t : ℝ) / u t) * (u t / (1 + u t)) = (m t : ℝ) * (1 / (1 + u t)) by
        field_simp [ht.ne', (by linarith : 1 + u t ≠ 0)]]
      exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (m t))
    · exact (hu.eventually_gt_atTop 0).mono fun t ht ↦
        (mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / u t)).trans_eq (by ring))
          (Nat.cast_nonneg (m t))).trans_eq (mul_one_div _ _)
  refine ((Real.continuous_exp.tendsto (-c)).comp hlog.neg).congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with t ht
  dsimp only [Function.comp_apply]
  have hlog_eq : Real.log (u t / (1 + u t)) = -Real.log (1 + 1 / u t) := by
    rw [show u t / (1 + u t) = (1 + 1 / u t)⁻¹ by field_simp; ring, Real.log_inv]
  rw [show -((m t : ℝ) * Real.log (1 + 1 / u t)) = (m t : ℝ) * Real.log (u t / (1 + u t)) by
    rw [hlog_eq]; ring, Real.exp_nat_mul, Real.exp_log (div_pos ht (by linarith))]

private lemma tendsto_prob_one_sqrt_mul_log :
    Filter.Tendsto (fun t : ℝ ↦ noExtinctionProb 1 (Real.sqrt t) * Real.log t)
      Filter.atTop (nhds 2) := by
  have hsqrt : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun _ hx ↦
      (le_max_left b 0).trans
        (by simpa [Real.sqrt_sq (le_max_right b 0)] using Real.sqrt_le_sqrt hx)⟩
  have h1 := (tendsto_noExtinctionProb_one_mul_log_atTop.comp hsqrt).const_mul 2
  rw [mul_one] at h1
  refine h1.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Real.log_sqrt ht.le]; ring

/-- Full exponential scaling limit `\eqref{Pm:scaling-final}` (`main.tex:414`): if
$m(t) / t \to \mu > 0$ as $t \to \infty$, then
$$m(t)\,\ln t\,P_{m(t)}(t) \longrightarrow e^{-\mu} \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_mul_log_mul_noExtinctionProb_of_tendsto_div_pos {m : ℝ → ℕ} {μ : ℝ} (hμ : 0 < μ)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) Filter.atTop (nhds μ)) :
    Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) * Real.log t * noExtinctionProb (m t) t)
      Filter.atTop (nhds (Real.exp (-μ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdelta : Filter.Tendsto (fun δ : ℝ ↦ Real.exp (-μ / (1 - δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-μ))) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ Real.exp (-μ / (1 - δ))) 0 :=
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)).rexp
    simpa using hcont.continuousWithinAt.tendsto
  obtain ⟨δ, hδ_ball, hδ_Ioo⟩ :=
    ((hdelta.eventually (Metric.ball_mem_nhds (Real.exp (-μ)) (half_pos hε))).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have hδ0 : 0 < δ := hδ_Ioo.1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_Ioo.2
  rw [Real.dist_eq] at hδ_ball
  let u₁ : ℝ → ℝ := fun t ↦ (1 - δ) * t
  let u₂ : ℝ → ℝ := fun t ↦ t - Real.sqrt t
  have hsqrt_div_id : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt t / t) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_atTop.mpr
      fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
        calc b ≤ max b 0 := le_max_left b 0
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx⟩))
    · exact (Filter.eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by positivity
    · exact (Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        rw [Function.comp_apply]
        refine le_of_eq ?_
        calc Real.sqrt t / t = Real.sqrt t / (Real.sqrt t * Real.sqrt t) := by
              rw [Real.mul_self_sqrt ht.le]
          _ = (Real.sqrt t)⁻¹ := div_mul_cancel_left₀ (Real.sqrt_pos.mpr ht).ne' _
  have hu₂_ratio : Filter.Tendsto (fun t : ℝ ↦ u₂ t / t) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt_div_id
    rw [sub_zero] at h
    exact h.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [u₂]; field_simp [ht.ne'])
  have hu₂_top : Filter.Tendsto u₂ Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.atTop_mul_pos zero_lt_one hu₂_ratio).congr'
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [id_eq]; field_simp [ht.ne'])
  have hu₁_top : Filter.Tendsto u₁ Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop h1δ
  have hpow₁ := tendsto_pow_div_one_add (m := m) (u := u₁) hu₁_top
    ((hlim.div_const (1 - δ)).congr fun t ↦ by
      dsimp only [u₁]; rw [div_div, mul_comm t (1 - δ)])
  have hpow₂ := tendsto_pow_div_one_add (m := m) (u := u₂) hu₂_top <| by
    have h := hlim.div hu₂_ratio one_ne_zero
    rw [div_one] at h
    exact h.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).and
      (hu₂_top.eventually_gt_atTop 0) |>.mono fun t ⟨ht, hu₂t⟩ ↦ by
        dsimp only [Pi.div_apply, u₂] at hu₂t ⊢; field_simp [ht.ne', hu₂t.ne'])
  have hlog_sqrt_zero : Filter.Tendsto (fun t : ℝ ↦ 2 * (Real.log t / Real.sqrt t))
      Filter.atTop (nhds 0) := by
    have h := (log_div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
    rw [mul_zero] at h
    exact h.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by
      dsimp only; rw [Real.sqrt_eq_rpow])
  have hm_ev : ∀ᶠ t : ℝ in Filter.atTop, 1 ≤ m t :=
    ((tendsto_order.mp hlim).1 0 hμ).and (Filter.eventually_gt_atTop (0 : ℝ)) |>.mono
      fun _ ⟨hdiv, ht⟩ ↦ Nat.succ_le_of_lt (Nat.cast_pos.mp ((div_pos_iff_of_pos_right ht).mp hdiv))
  have hcrit_zero : Filter.Tendsto
      (fun t : ℝ ↦ (m t : ℝ) * Real.log t * criticalBranchingProb (m t) t)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ log_div_one_add_tendsto_zero
    · exact (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg (m t)) (Real.log_nonneg ht))
          (criticalBranchingProb_nonneg (m t) (by linarith))
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hm_ev] with t ht hm_t
      calc (m t : ℝ) * Real.log t * criticalBranchingProb (m t) t
        _ = ((m t : ℝ) * criticalBranchingProb (m t) t) * Real.log t := by ring
        _ ≤ (1 / (1 + t)) * Real.log t :=
            mul_le_mul_of_nonneg_right (mul_criticalBranchingProb_le hm_t (by linarith))
              (Real.log_nonneg ht)
        _ = Real.log t / (1 + t) := by ring
  let low : ℝ → ℝ := fun t ↦ (noExtinctionProb 1 t * Real.log t) * (u₁ t / (1 + u₁ t)) ^ m t
  let up : ℝ → ℝ := fun t ↦
    (m t : ℝ) * Real.log t * criticalBranchingProb (m t) t +
    (noExtinctionProb 1 (δ * t) * Real.log t) * (u₁ t / (1 + u₁ t)) ^ m t +
    (noExtinctionProb 1 (Real.sqrt t) * Real.log t) *
      ((u₂ t / (1 + u₂ t)) ^ m t - (u₁ t / (1 + u₁ t)) ^ m t) +
    2 * (Real.log t / Real.sqrt t)
  have hlow_lim : Filter.Tendsto low Filter.atTop (nhds (Real.exp (-μ / (1 - δ)))) := by
    simpa [low, neg_div] using tendsto_noExtinctionProb_one_mul_log_atTop.mul hpow₁
  have hup_lim : Filter.Tendsto up Filter.atTop
      (nhds (2 * Real.exp (-μ) - Real.exp (-μ / (1 - δ)))) := by
    have h := ((hcrit_zero.add ((tendsto_prob_one_scaled_mul_log hδ0).mul hpow₁)).add
      (tendsto_prob_one_sqrt_mul_log.mul (hpow₂.sub hpow₁))).add hlog_sqrt_zero
    rwa [show 0 + 1 * Real.exp (-(μ / (1 - δ))) +
        2 * (Real.exp (-μ) - Real.exp (-(μ / (1 - δ)))) + 0 =
        2 * Real.exp (-μ) - Real.exp (-μ / (1 - δ)) by rw [neg_div]; ring] at h
  have hev := ((Filter.eventually_ge_atTop (4 : ℝ)).and
    ((hsqrt_div_id.eventually (Iio_mem_nhds hδ0)).and hm_ev)).and
    ((hlow_lim.eventually (Ioi_mem_nhds (by linarith [(abs_lt.mp hδ_ball).1, hε] :
      Real.exp (-μ) - ε < Real.exp (-μ / (1 - δ))))).and
    (hup_lim.eventually (Iio_mem_nhds (by linarith [(abs_lt.mp hδ_ball).1, hε] :
      2 * Real.exp (-μ) - Real.exp (-μ / (1 - δ)) < Real.exp (-μ) + ε))))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨⟨ht4, hsq_lt, hm_t⟩, hlow_gt, hup_lt⟩ := hT t ht
  have ht0 : 0 ≤ t := by linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hu₁₂ : u₁ t ≤ u₂ t := by
    dsimp only [u₁, u₂]; linarith [(div_lt_iff₀ (by linarith)).mp hsq_lt]
  have hu₁0 : 0 ≤ u₁ t := mul_nonneg h1δ.le ht0
  have hsq : Real.sqrt t ≤ t / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hu₂0 : 0 ≤ u₂ t := by dsimp only [u₂]; linarith
  have hu₂t : u₂ t ≤ t := by dsimp only [u₂]; linarith [Real.sqrt_nonneg t]
  let F : ℝ → ℝ := fun τ ↦
    noExtinctionProb 1 (t - τ) * ((m t : ℝ) * criticalBranchingProb (m t) τ)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_noExtinction_conv (m := m t) le_rfl hu₁0 (hu₁₂.trans hu₂t))
    (intervalIntegrable_noExtinction_conv (m := m t) hu₁0 (hu₁₂.trans hu₂t) le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_noExtinction_conv (m := m t) hu₁0 hu₁₂ hu₂t)
    (intervalIntegrable_noExtinction_conv (m := m t) hu₂0 hu₂t le_rfl)
  obtain ⟨hI1_lb, hI1_ub⟩ := intervalIntegral_noExtinction_conv_bounds hm_t le_rfl hu₁0
    (hu₁₂.trans hu₂t)
  simp only [sub_zero, zero_div, zero_pow (by omega : m t ≠ 0),
    show t - u₁ t = δ * t by dsimp only [u₁]; ring] at hI1_lb hI1_ub
  obtain ⟨_, hI2_ub⟩ := intervalIntegral_noExtinction_conv_bounds hm_t hu₁0 hu₁₂ hu₂t
  rw [show t - u₂ t = Real.sqrt t by dsimp only [u₂]; ring] at hI2_ub
  have hI2_nn : 0 ≤ ∫ τ in (u₁ t)..(u₂ t), F τ :=
    intervalIntegral.integral_nonneg hu₁₂ fun τ hτ ↦
      mul_nonneg (noExtinctionProb_nonneg 1 (by linarith [hτ.2, hu₂t]))
        (mul_nonneg (Nat.cast_nonneg (m t)) (criticalBranchingProb_nonneg (m t) (hu₁0.trans hτ.1)))
  have hI3_nn : 0 ≤ ∫ τ in (u₂ t)..t, F τ :=
    intervalIntegral.integral_nonneg hu₂t fun τ hτ ↦
      mul_nonneg (noExtinctionProb_nonneg 1 (sub_nonneg.mpr hτ.2))
        (mul_nonneg (Nat.cast_nonneg (m t)) (criticalBranchingProb_nonneg (m t) (hu₂0.trans hτ.1)))
  have hI3_ub : (∫ τ in (u₂ t)..t, F τ) ≤ 2 / Real.sqrt t := by
    have hle := intervalIntegral.integral_mono_on hu₂t
      (intervalIntegrable_noExtinction_conv (m := m t) hu₂0 hu₂t le_rfl)
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ ↦ (2 : ℝ) / t) MeasureTheory.volume (u₂ t) t) fun τ hτ ↦ by
      have hτ0 : 0 ≤ τ := hu₂0.trans hτ.1
      have hcb := mul_criticalBranchingProb_le hm_t hτ0
      have h1τ : t / 2 ≤ 1 + τ := by dsimp only [u₂] at hτ; linarith [hτ.1]
      have hinv : 1 / (1 + τ) ≤ 2 / t := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      calc F τ ≤ 1 * (1 / (1 + τ)) := mul_le_mul
            (noExtinctionProb_le_one 1 (sub_nonneg.mpr hτ.2)) hcb
            (mul_nonneg (Nat.cast_nonneg (m t)) (criticalBranchingProb_nonneg (m t) hτ0))
            zero_le_one
        _ ≤ 2 / t := by linarith
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show t - u₂ t = Real.sqrt t by dsimp only [u₂]; ring] at hle
    have hsq_eq : Real.sqrt t * (2 / t) = 2 / Real.sqrt t := by
      rw [eq_div_iff (Real.sqrt_pos.mpr (by linarith)).ne']
      calc Real.sqrt t * (2 / t) * Real.sqrt t
        _ = 2 * (Real.sqrt t * Real.sqrt t / t) := by ring
        _ = 2 * (t / t) := by rw [Real.mul_self_sqrt ht0]
        _ = 2 := by rw [div_self (by linarith), mul_one]
    linarith
  have hident : (m t : ℝ) * Real.log t * noExtinctionProb (m t) t =
      (m t : ℝ) * Real.log t * criticalBranchingProb (m t) t +
        Real.log t * ∫ τ in (0 : ℝ)..t, F τ := by
    rw [mul_assoc (m t : ℝ) (Real.log t) (noExtinctionProb (m t) t),
      mul_comm (Real.log t) (noExtinctionProb (m t) t), ← mul_assoc,
      mul_noExtinctionProb_eq_conv hm_t ht0]
    ring
  have hcrit_nn : 0 ≤ (m t : ℝ) * Real.log t * criticalBranchingProb (m t) t :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (m t)) hlog_nn) (criticalBranchingProb_nonneg (m t) ht0)
  have hlow_le : low t ≤ (m t : ℝ) * Real.log t * noExtinctionProb (m t) t := by
    rw [hident, ← hsplit, ← hsplit2]
    dsimp only [low]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith :
      noExtinctionProb 1 t * (u₁ t / (1 + u₁ t)) ^ m t ≤
        (∫ τ in (0 : ℝ)..(u₁ t), F τ) +
        ((∫ τ in (u₁ t)..(u₂ t), F τ) + ∫ τ in (u₂ t)..t, F τ)) hlog_nn]
  have hup_ge : (m t : ℝ) * Real.log t * noExtinctionProb (m t) t ≤ up t := by
    rw [hident, ← hsplit, ← hsplit2]
    dsimp only [up]
    have h1 : Real.log t * ∫ τ in (0 : ℝ)..(u₁ t), F τ ≤
        (noExtinctionProb 1 (δ * t) * Real.log t) * (u₁ t / (1 + u₁ t)) ^ m t := by
      have h := mul_le_mul_of_nonneg_left hI1_ub hlog_nn
      dsimp only [F]
      linarith [show Real.log t * (noExtinctionProb 1 (δ * t) * (u₁ t / (1 + u₁ t)) ^ m t) =
        (noExtinctionProb 1 (δ * t) * Real.log t) * (u₁ t / (1 + u₁ t)) ^ m t by ring]
    have h2 : Real.log t * ∫ τ in (u₁ t)..(u₂ t), F τ ≤
        (noExtinctionProb 1 (Real.sqrt t) * Real.log t) *
          ((u₂ t / (1 + u₂ t)) ^ m t - (u₁ t / (1 + u₁ t)) ^ m t) := by
      have h := mul_le_mul_of_nonneg_left hI2_ub hlog_nn
      dsimp only [F]
      linarith [show Real.log t * (noExtinctionProb 1 (Real.sqrt t) *
          ((u₂ t / (1 + u₂ t)) ^ m t - (u₁ t / (1 + u₁ t)) ^ m t)) =
        (noExtinctionProb 1 (Real.sqrt t) * Real.log t) *
          ((u₂ t / (1 + u₂ t)) ^ m t - (u₁ t / (1 + u₁ t)) ^ m t) by ring]
    have h3 : Real.log t * ∫ τ in (u₂ t)..t, F τ ≤ 2 * (Real.log t / Real.sqrt t) := by
      have h := mul_le_mul_of_nonneg_left hI3_ub hlog_nn
      dsimp only [F]
      linarith [show Real.log t * (2 / Real.sqrt t) = 2 * (Real.log t / Real.sqrt t) by ring]
    rw [mul_add, mul_add]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2101_04498

end
