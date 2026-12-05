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

public import Papers.arxiv_2101_04498.NoExtinctionLaplaceSol
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Branching Without Extinction: Asymptotics, Moments, and Scaling

This module formalizes the asymptotic, moment, and scaling analysis in Section 3
(`\label{sec:no}`, `main.tex:314-424`) of P. L. Krapivsky and S. Redner, *Immortal Branching
Processes* (`arXiv:2101.04498`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_04498.noExtinctionLaplaceOneAsymp` and
  `Papers.arxiv_2101_04498.tendsto_noExtinctionLaplaceProb_one_div_asymp_nhdsGT_zero`:
  small-$s$ Laplace asymptotic `\eqref{P1:asymp-Lap}`
  $\widetilde{P}_1(s) \simeq [s(-\ln s - \gamma)]^{-1}$ as $s \to 0^+$.
- `Papers.arxiv_2101_04498.noExtinctionProbAsymp` and
  `Papers.arxiv_2101_04498.tendsto_mul_log_of_tendsto_one`: iterative derivation of the
  logarithmic long-time decay `\eqref{P1:asymp}` and `\eqref{Pm:asymp}`,
  $P_m(t) \simeq (m \ln t)^{-1}$.
- `Papers.arxiv_2101_04498.noExtinctionMoment`,
  `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionMoment_one`,
  `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionMoment_two`, and
  `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionMoment`: exact moment evolution equations
  for $k = 1$, $k = 2$, and general $k \ge 1$ (`\eqref{mk:growth-eq}`)
  $$\frac{d\langle m^k\rangle}{dt} = 2\sum_{a=1}^{\lfloor k/2\rfloor}\binom{k}{2a}
    \langle m^{k - 2a + 1}\rangle + P_1.$$
- `Papers.arxiv_2101_04498.noExtinctionMomentAsymp`,
  `Papers.arxiv_2101_04498.tendsto_noExtinctionMomentAsymp_deriv_ratio`,
  `Papers.arxiv_2101_04498.noExtinctionScalingProb`, and
  `Papers.arxiv_2101_04498.integral_rpow_mul_exp_neg_eq_factorial`: leading moment growth
  `\eqref{m-av:growth}`–`\eqref{mk:growth}` $\langle m^k\rangle \simeq (k-1)!\,t^k/\ln t$ and
  exponential scaling profile `\eqref{Pm:scaling-final}` $P_m(t) \simeq \frac{1}{m\ln t}e^{-m/t}$.
-/

public section

namespace Papers.arxiv_2101_04498

open scoped Topology

local notation "nhdsGT" => fun x : ℝ ↦ nhdsWithin x (Set.Ioi x)

/-! ### 1. Small-$s$ Laplace asymptotic `\eqref{P1:asymp-Lap}` -/

/-- Leading small-$s$ Laplace asymptotic `\eqref{P1:asymp-Lap}` (`main.tex:327`):
$$\widetilde{P}_1^{\mathrm{asymp}}(s) = \frac{1}{s(-\ln s - \gamma)}.$$ -/
noncomputable def noExtinctionLaplaceOneAsymp (s : ℝ) : ℝ :=
  1 / (s * (-Real.log s - Real.eulerMascheroniConstant))

/-- Explicit formula for `noExtinctionLaplaceOneAsymp`. -/
theorem noExtinctionLaplaceOneAsymp_def (s : ℝ) :
    noExtinctionLaplaceOneAsymp s =
      1 / (s * (-Real.log s - Real.eulerMascheroniConstant)) := by
  rfl

private lemma integrableOn_log_mul_exp_neg_Ioi_zero :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Set.Ioi 0) := by
  have haes :
      MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ Real.log t * Real.exp (-t))
        MeasureTheory.volume :=
    (Real.measurable_log.mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  have hint_left : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t))
      (Set.Ioc 0 1) := by
    have hlog : MeasureTheory.IntegrableOn Real.log (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log'
    refine hlog.norm.mono' haes.restrict ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t))]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact mul_le_of_le_one_right (abs_nonneg _) hexp
  have hint_right : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t))
      (Set.Ioi 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ ((2 : ℝ) - 1) * Real.exp (-t))
        (Set.Ioi 1) :=
      Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 2) zero_lt_one
    refine hdom.mono' haes.restrict ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlog_le : Real.log t ≤ t := by
      have := Real.log_le_sub_one_of_pos ht0
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nonneg, abs_of_pos (Real.exp_pos (-t)),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_nonneg (-t))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  exact hint_left.union hint_right

private lemma upperIncompleteGamma_zero_sub_integral_log {s : ℝ} (hs : 0 < s) :
    Real.upperIncompleteGamma 0 s - ∫ t in Set.Ioi s, Real.log t * Real.exp (-t) =
      -(Real.log s * Real.exp (-s)) := by
  have hderiv : ∀ t ∈ Set.Ici s,
      HasDerivAt (fun u : ℝ ↦ Real.log u * Real.exp (-u))
        (t ^ ((0 : ℝ) - 1) * Real.exp (-t) - Real.log t * Real.exp (-t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hs ht
    have hlog := Real.hasDerivAt_log ht_pos.ne'
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    convert hlog.mul hexp using 1
    rw [show (0 : ℝ) - 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    ring
  have hint_rpow : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t)) (Set.Ioi s) :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 0) hs
  have hint_log : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Set.Ioi s) :=
    integrableOn_log_mul_exp_neg_Ioi_zero.mono_set (Set.Ioi_subset_Ioi hs.le)
  have htend :
      Filter.Tendsto (fun R : ℝ ↦ Real.log R * Real.exp (-R)) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hlog_nonneg : 0 ≤ Real.log R := Real.log_nonneg hR
    have hlog_le : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR0]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nonneg, abs_of_pos (Real.exp_pos (-R)),
      pow_one]
    exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_nonneg (-R))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_rpow.sub hint_log)
    htend
  rw [MeasureTheory.integral_sub hint_rpow hint_log,
    ← Real.upperIncompleteGamma_eq_integral hs.le, zero_sub] at hftc
  exact hftc

private lemma tendsto_upperIncompleteGamma_zero_add_log_add_gamma :
    Filter.Tendsto
      (fun s : ℝ ↦ Real.upperIncompleteGamma 0 s + Real.log s + Real.eulerMascheroniConstant)
      (nhdsGT 0) (nhds 0) := by
  have heq : ∀ s : ℝ, 0 < s →
      Real.upperIncompleteGamma 0 s + Real.log s + Real.eulerMascheroniConstant =
        Real.log s * (1 - Real.exp (-s)) - ∫ t in Set.Ioc 0 s, Real.log t * Real.exp (-t) := by
    intro s hs
    have htail := upperIncompleteGamma_zero_sub_integral_log hs
    have hint_all := integrableOn_log_mul_exp_neg_Ioi_zero
    have hunion := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hs.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hs.le] at hunion
    have hgamma := Real.eulerMascheroniConstant_eq_neg_integral_log
    rw [hgamma, hunion]
    linarith
  have hterm1 : Filter.Tendsto (fun s : ℝ ↦ Real.log s * (1 - Real.exp (-s)))
      (nhdsGT 0) (nhds 0) := by
    have hml : Filter.Tendsto Real.negMulLog (nhdsGT 0) (nhds 0) := by
      have hc : Filter.Tendsto Real.negMulLog (nhdsGT 0) (nhds (Real.negMulLog 0)) :=
        (Real.continuous_negMulLog.tendsto 0).mono_left nhdsWithin_le_nhds
      rwa [Real.negMulLog_zero] at hc
    refine squeeze_zero_norm' ?_ hml
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
    have hlog_nonpos : Real.log s ≤ 0 := Real.log_nonpos hs.1.le hs.2.le
    have hexp_le_one : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hone_sub_le : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hlog_nonpos,
      abs_of_nonneg (sub_nonneg.mpr hexp_le_one), Real.negMulLog_eq_neg]
    calc (-Real.log s) * (1 - Real.exp (-s))
      _ ≤ (-Real.log s) * s := mul_le_mul_of_nonneg_left hone_sub_le (neg_nonneg.mpr hlog_nonpos)
      _ = -(s * Real.log s) := by ring
  have hterm2 : Filter.Tendsto (fun s : ℝ ↦ ∫ t in Set.Ioc 0 s, Real.log t * Real.exp (-t))
      (nhdsGT 0) (nhds 0) := by
    have hint01 : IntervalIntegrable (fun t : ℝ ↦ Real.log t * Real.exp (-t))
        MeasureTheory.volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (integrableOn_log_mul_exp_neg_Ioi_zero.mono_set Set.Ioc_subset_Ioi_self)
    have hcont : ContinuousOn
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.log t * Real.exp (-t)) (Set.uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval' hint01 Set.left_mem_uIcc
    have htend_uIcc : Filter.Tendsto
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.log t * Real.exp (-t))
        (nhdsWithin 0 (Set.uIcc 0 1)) (nhds 0) := by
      have h0 := hcont 0 Set.left_mem_uIcc
      simpa only [intervalIntegral.integral_same] using h0.tendsto
    have hle : nhdsGT (0 : ℝ) ≤ nhdsWithin 0 (Set.uIcc 0 1) := by
      refine nhdsWithin_le_iff.mpr ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with x hx
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨hx.1.le, hx.2.le⟩
    refine (htend_uIcc.mono_left hle).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
    rw [intervalIntegral.integral_of_le hs.1.le]
  have hdiff := hterm1.sub hterm2
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (heq s hs).symm

/-- Small-$s$ Laplace asymptotic `\eqref{P1:asymp-Lap}` (`main.tex:327`):
$$\frac{\widetilde{P}_1(s)}{1 / (s(-\ln s - \gamma))} \longrightarrow 1
  \qquad \text{as } s \to 0^+.$$ -/
theorem tendsto_noExtinctionLaplaceProb_one_div_asymp_nhdsGT_zero :
    Filter.Tendsto
      (fun s : ℝ ↦ noExtinctionLaplaceProb 1 s / noExtinctionLaplaceOneAsymp s)
      (nhdsGT 0) (nhds 1) := by
  have hneg_log : Filter.Tendsto (fun s : ℝ ↦ -Real.log s - Real.eulerMascheroniConstant)
      (nhdsGT 0) Filter.atTop :=
    Filter.tendsto_atTop_add_const_right (nhdsGT 0) (-Real.eulerMascheroniConstant)
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hinv_denom : Filter.Tendsto
      (fun s : ℝ ↦ 1 / (-Real.log s - Real.eulerMascheroniConstant))
      (nhdsGT 0) (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hneg_log).congr fun s ↦ (one_div _).symm
  have hΓ_ratio : Filter.Tendsto
      (fun s : ℝ ↦
        Real.upperIncompleteGamma 0 s / (-Real.log s - Real.eulerMascheroniConstant))
      (nhdsGT 0) (nhds 1) := by
    have hrem : Filter.Tendsto
        (fun s : ℝ ↦
          (Real.upperIncompleteGamma 0 s + Real.log s + Real.eulerMascheroniConstant) /
            (-Real.log s - Real.eulerMascheroniConstant))
        (nhdsGT 0) (nhds 0) := by
      have hmul := tendsto_upperIncompleteGamma_zero_add_log_add_gamma.mul hinv_denom
      rw [mul_zero] at hmul
      exact hmul.congr fun s ↦ by rw [mul_one_div]
    have h1 : Filter.Tendsto
        (fun s : ℝ ↦ 1 +
          (Real.upperIncompleteGamma 0 s + Real.log s + Real.eulerMascheroniConstant) /
            (-Real.log s - Real.eulerMascheroniConstant))
        (nhdsGT 0) (nhds (1 + 0)) :=
      tendsto_const_nhds.add hrem
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hneg_log.eventually_gt_atTop 1] with s hd
    have hne : -Real.log s - Real.eulerMascheroniConstant ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hexp : Filter.Tendsto Real.exp (nhdsGT 0) (nhds 1) := by
    simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs_log : Filter.Tendsto
      (fun s : ℝ ↦ s * (-Real.log s - Real.eulerMascheroniConstant))
      (nhdsGT 0) (nhds 0) := by
    have hml : Filter.Tendsto (fun s : ℝ ↦ -(s * Real.log s)) (nhdsGT 0) (nhds 0) := by
      have hc : Filter.Tendsto Real.negMulLog (nhdsGT 0) (nhds (Real.negMulLog 0)) :=
        (Real.continuous_negMulLog.tendsto 0).mono_left nhdsWithin_le_nhds
      rwa [Real.negMulLog_zero, Real.negMulLog_eq_neg] at hc
    have hlin : Filter.Tendsto (fun s : ℝ ↦ s * Real.eulerMascheroniConstant)
        (nhdsGT 0) (nhds (0 * Real.eulerMascheroniConstant)) :=
      ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at hlin
    have hsub :
        Filter.Tendsto (fun s : ℝ ↦ -(s * Real.log s) - s * Real.eulerMascheroniConstant)
          (nhdsGT 0) (nhds (0 - 0)) :=
      hml.sub hlin
    rw [sub_zero] at hsub
    refine hsub.congr fun s ↦ by ring
  have hquot : Filter.Tendsto
      (fun s : ℝ ↦ 1 / (Real.exp s *
        (Real.upperIncompleteGamma 0 s / (-Real.log s - Real.eulerMascheroniConstant))) -
        s * (-Real.log s - Real.eulerMascheroniConstant))
      (nhdsGT 0) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.div (hexp.mul hΓ_ratio) (by norm_num)).sub
      hs_log
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hneg_log.eventually_gt_atTop 1] with s (hs : 0 < s)
    (hd : 1 < -Real.log s - Real.eulerMascheroniConstant)
  rw [noExtinctionLaplaceProb_def, ite_eq_right (by norm_num : (1 : ℕ) ≠ 0),
    noExtinctionLaplaceOneAsymp_def]
  simp only [Nat.sub_self, pow_zero, Nat.reduceAdd, one_div]
  have hint1 : (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * ((1 + η) ^ 2)⁻¹) =
      1 - s * Real.exp s * Real.upperIncompleteGamma 0 s := by
    have hfun : (fun η : ℝ ↦ Real.exp (-s * η) * ((1 + η) ^ 2)⁻¹) =
        fun η : ℝ ↦ Real.exp (-s * η) / (1 + η) ^ 2 := by ext η; rw [div_eq_mul_inv]
    rw [hfun, integral_exp_neg_div_one_add_sq_eq hs]
  rw [hint1]
  have hΓ_ne : Real.upperIncompleteGamma 0 s ≠ 0 :=
    (Real.upperIncompleteGamma_pos_of_pos_right hs).ne'
  have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have hd_ne : -Real.log s - Real.eulerMascheroniConstant ≠ 0 := by linarith
  field_simp [hs.ne', hexp_ne, hΓ_ne, hd_ne]

/-! ### 2. Long-time logarithmic decay `\eqref{P1:asymp}` and `\eqref{Pm:asymp}` -/

/-- Leading long-time asymptotic `\eqref{Pm:asymp}` (`main.tex:355`):
$$P_m^{\mathrm{asymp}}(t) = \frac{1}{m \ln t}.$$ -/
noncomputable def noExtinctionProbAsymp (m : ℕ) (t : ℝ) : ℝ :=
  1 / ((m : ℝ) * Real.log t)

/-- Explicit formula for `noExtinctionProbAsymp`. -/
theorem noExtinctionProbAsymp_def (m : ℕ) (t : ℝ) :
    noExtinctionProbAsymp m t = 1 / ((m : ℝ) * Real.log t) := by
  rfl

/-- Iterative rate-equation derivation of `\eqref{Pm:asymp}` (`main.tex:339-356`): given the
single-cell asymptotic `\eqref{P1:asymp}` $P_1(t) \ln t \to 1$ and slow logarithmic variation
$P_m'(t) \ln t \to 0$ as $t \to \infty$, the master equations `\eqref{single}` and `\eqref{master}`
imply inductively for every $m \ge 1$ that
$$m\,P_m(t)\,\ln t \longrightarrow 1 \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_mul_log_of_tendsto_one {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hP1_asymp : Filter.Tendsto (fun t : ℝ ↦ P 1 t * Real.log t) Filter.atTop (nhds 1))
    (hderiv_slow : ∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto (fun t : ℝ ↦ deriv (P m) t * Real.log t) Filter.atTop (nhds 0))
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun t : ℝ ↦ (m : ℝ) * P m t * Real.log t) Filter.atTop (nhds 1) := by
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hm with rfl | hk2
    · simpa using hP1_asymp
    · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
      · have hP1 := (isNoExtinctionSol_def P).mp hsol |>.1
        have hstep1 := ih 1 (by omega) (le_refl 1)
        have hd1 := hderiv_slow 1 (le_refl 1)
        have hcomb : Filter.Tendsto
            (fun t : ℝ ↦ (deriv (P 1) t * Real.log t + ((1 : ℕ) : ℝ) * P 1 t * Real.log t) / 2)
            Filter.atTop (nhds ((0 + 1) / 2)) :=
          (hd1.add hstep1).div_const 2
        have hcomb' : Filter.Tendsto
            (fun t : ℝ ↦ (deriv (P 1) t * Real.log t + ((1 : ℕ) : ℝ) * P 1 t * Real.log t) / 2)
            Filter.atTop (nhds (1 / 2)) := by
          simpa using hcomb
        have hm2 : Filter.Tendsto
            (fun t : ℝ ↦
              2 * ((deriv (P 1) t * Real.log t + ((1 : ℕ) : ℝ) * P 1 t * Real.log t) / 2))
            Filter.atTop (nhds 1) := by
          simpa using hcomb'.const_mul 2
        refine hm2.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        have hdt : deriv (P 1) t = -P 1 t + 2 * P 2 t :=
          ((hP1 t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv
        rw [hdt]
        push_cast
        ring
      · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
        have hn2 : 2 ≤ n := by omega
        have hPn := (isNoExtinctionSol_def P).mp hsol |>.2 n hn2
        have hstep_n := ih n (by omega) (by omega)
        have hstep_nm1 := ih (n - 1) (by omega) (by omega)
        have hdn := hderiv_slow n (by omega)
        have hcomb : Filter.Tendsto
            (fun t : ℝ ↦ deriv (P n) t * Real.log t +
              2 * ((n : ℝ) * P n t * Real.log t) -
              ((n - 1 : ℕ) : ℝ) * P (n - 1) t * Real.log t)
            Filter.atTop (nhds (0 + 2 * 1 - 1)) :=
          (hdn.add (hstep_n.const_mul 2)).sub hstep_nm1
        have hcomb' : Filter.Tendsto
            (fun t : ℝ ↦ deriv (P n) t * Real.log t +
              2 * ((n : ℝ) * P n t * Real.log t) -
              ((n - 1 : ℕ) : ℝ) * P (n - 1) t * Real.log t)
            Filter.atTop (nhds 1) := by
          norm_num at hcomb
          exact hcomb
        refine hcomb'.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        have hdt : deriv (P n) t =
            ((n : ℝ) + 1) * P (n + 1) t - 2 * (n : ℝ) * P n t + ((n : ℝ) - 1) * P (n - 1) t :=
          ((hPn t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv
        rw [hdt, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        push_cast
        ring

/-! ### 3. Exact moment ODEs `\eqref{mk:growth-eq}` (`main.tex:361-378`) -/

/-- The $k$-th population moment $\langle m^k\rangle(t) = \sum_{m \ge 1} m^k P_m(t)$ for
branching without extinction (`main.tex:360`). -/
noncomputable def noExtinctionMoment (P : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * P (n + 1) t

/-- Explicit series definition of `noExtinctionMoment`. -/
theorem noExtinctionMoment_def (P : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    noExtinctionMoment P k t = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * P (n + 1) t := by
  rfl

/-- Zeroth moment $\langle m^0\rangle(t) = 1$ (`main.tex:394`). -/
theorem noExtinctionMoment_zero {P : ℕ → ℝ → ℝ} {t : ℝ}
    (hnorm : (∑' n : ℕ, P (n + 1) t) = 1) :
    noExtinctionMoment P 0 t = 1 := by
  simpa [noExtinctionMoment] using hnorm

private lemma even_binomial_identity (m k : ℕ) :
    (((m + 1 : ℝ) ^ k) - 2 * (m : ℝ) ^ k + (m - 1 : ℝ) ^ k) =
      2 * ∑ a ∈ Finset.Icc 1 (k / 2), (Nat.choose k (2 * a) : ℝ) * (m : ℝ) ^ (k - 2 * a) := by
  have h1 : ((m : ℝ) + 1) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (m : ℝ) ^ (k - j) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, one_mul, mul_comm]
  have h2 : ((m : ℝ) - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (m : ℝ) ^ (k - j) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_all : (((m + 1 : ℝ) ^ k) - 2 * (m : ℝ) ^ k + (m - 1 : ℝ) ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        (if j = 0 then (0 : ℝ)
         else (1 + (-1 : ℝ) ^ j) * (Nat.choose k j : ℝ) * (m : ℝ) ^ (k - j)) := by
    calc (((m + 1 : ℝ) ^ k) - 2 * (m : ℝ) ^ k + (m - 1 : ℝ) ^ k)
      _ = (((m + 1 : ℝ) ^ k) + ((m - 1 : ℝ) ^ k)) - 2 * (m : ℝ) ^ k := by ring
      _ = (∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ) * (m : ℝ) ^ (k - j) +
             (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (m : ℝ) ^ (k - j))) -
          2 * (m : ℝ) ^ k := by rw [h1, h2, ← Finset.sum_add_distrib]
      _ = ∑ j ∈ Finset.range (k + 1),
            (if j = 0 then (0 : ℝ)
             else (1 + (-1 : ℝ) ^ j) * (Nat.choose k j : ℝ) * (m : ℝ) ^ (k - j)) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul,
            ↓reduceIte, add_zero, Nat.succ_ne_zero]
          have hcancel : (∑ x ∈ Finset.range k,
                ((Nat.choose k (x + 1) : ℝ) * (m : ℝ) ^ (k - (x + 1)) +
                 (-1 : ℝ) ^ (x + 1) * (Nat.choose k (x + 1) : ℝ) * (m : ℝ) ^ (k - (x + 1)))) +
              ((m : ℝ) ^ k + (m : ℝ) ^ k) - 2 * (m : ℝ) ^ k =
              ∑ x ∈ Finset.range k,
                ((Nat.choose k (x + 1) : ℝ) * (m : ℝ) ^ (k - (x + 1)) +
                 (-1 : ℝ) ^ (x + 1) * (Nat.choose k (x + 1) : ℝ) * (m : ℝ) ^ (k - (x + 1))) := by
            ring
          rw [hcancel]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_all]
  let f : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else (1 + (-1 : ℝ) ^ j) * (Nat.choose k j : ℝ) * (m : ℝ) ^ (k - j)
  have hodd : ∀ j ∈ Finset.range (k + 1), ¬ (Even j ∧ j ≠ 0) → f j = 0 := by
    intro j _ hj
    dsimp [f]
    by_cases h0 : j = 0
    · simp [h0]
    · have hne : ¬ Even j := fun he ↦ hj ⟨he, h0⟩
      simp only [h0, ↓reduceIte]
      obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hne
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      ring
  rw [← Finset.sum_filter_of_ne (p := fun j ↦ Even j ∧ j ≠ 0) fun j hj hne ↦ by
    by_contra hnot; exact hne (hodd j hj hnot)]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ j / 2) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    obtain ⟨⟨r, rfl⟩, hne0⟩ := hj.2
    refine ⟨by omega, by omega⟩
  · intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_filter] at hj1 hj2
    obtain ⟨⟨r1, rfl⟩, _⟩ := hj1.2
    obtain ⟨⟨r2, rfl⟩, _⟩ := hj2.2
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    refine ⟨2 * a, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨even_two_mul a, by omega⟩⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨⟨a, rfl⟩, hne0⟩ := hj.2
    have h2a : (a + a) / 2 = a := by omega
    rw [h2a]
    simp only [hne0, ↓reduceIte]
    rw [show a + a = 2 * a by omega, pow_mul, neg_one_sq, one_pow]
    ring

/-- General moment evolution equation `\eqref{mk:growth-eq}` (`main.tex:377`): for every
$k \ge 1$ and $t > 0$,
$$\frac{d\langle m^k\rangle}{dt}(t) =
  2 \sum_{a = 1}^{\lfloor k / 2 \rfloor} \binom{k}{2a} \langle m^{k - 2a + 1}\rangle(t) +
  P_1(t).$$ -/
theorem hasDerivAt_noExtinctionMoment {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (hdom_deriv : ∃ u : ℕ → ℝ, Summable u ∧ ∃ r > 0,
      ∀ n : ℕ, ∀ w ∈ Metric.ball t r,
        ‖((n + 1 : ℕ) : ℝ) ^ k * deriv (P (n + 1)) w‖ ≤ u n)
    (hsumm_k : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * P (n + 1) t))
    (hsumm_kp1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k + 1) * P (n + 1) t)) :
    HasDerivAt (noExtinctionMoment P k)
      (2 * ∑ a ∈ Finset.Icc 1 (k / 2),
          (Nat.choose k (2 * a) : ℝ) * noExtinctionMoment P (k - 2 * a + 1) t +
        P 1 t) t := by
  obtain ⟨u, hu_sum, r, hr_pos, hbound⟩ := hdom_deriv
  let r' := min r (t / 2)
  have hr'_pos : 0 < r' := lt_min hr_pos (half_pos ht)
  have hderiv_term : ∀ n : ℕ, ∀ w ∈ Metric.ball t r',
      HasDerivAt (fun x : ℝ ↦ ((n + 1 : ℕ) : ℝ) ^ k * P (n + 1) x)
        (((n + 1 : ℕ) : ℝ) ^ k * deriv (P (n + 1)) w) w := by
    intro n w hw
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have hw_sub : |w - t| < t / 2 := lt_of_lt_of_le hw (min_le_right _ _)
    have hw_pos : 0 < w := by linarith [(abs_lt.mp hw_sub).1]
    have hd_P : HasDerivAt (P (n + 1)) (deriv (P (n + 1)) w) w := by
      rcases eq_or_lt_of_le (Nat.succ_le_succ (Nat.zero_le n)) with h1 | hn2
      · have heq1 : n + 1 = 1 := h1.symm
        rw [heq1]
        have hfd := (((isNoExtinctionSol_def P).mp hsol).1 w hw_pos.le).hasDerivAt
          (Ici_mem_nhds hw_pos)
        rwa [hfd.deriv]
      · have hfd := (((isNoExtinctionSol_def P).mp hsol).2 (n + 1) hn2 w hw_pos.le).hasDerivAt
          (Ici_mem_nhds hw_pos)
        rwa [hfd.deriv]
    exact hd_P.const_mul (((n + 1 : ℕ) : ℝ) ^ k)
  have hbound' : ∀ n : ℕ, ∀ w ∈ Metric.ball t r',
      ‖((n + 1 : ℕ) : ℝ) ^ k * deriv (P (n + 1)) w‖ ≤ u n := by
    intro n w hw
    exact hbound n w (Metric.ball_subset_ball (min_le_left _ _) hw)
  have ht_ball : t ∈ Metric.ball t r' := Metric.mem_ball_self hr'_pos
  have hd_sum := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball t r').isPreconnected hderiv_term hbound' ht_ball hsumm_k ht_ball
  refine hd_sum.congr_deriv ?_
  have hterm_eq : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ k * deriv (P (n + 1)) t =
        ((n + 1 : ℕ) : ℝ) ^ k *
          (((n + 2 : ℕ) : ℝ) * P (n + 2) t - 2 * ((n + 1 : ℕ) : ℝ) * P (n + 1) t +
            (n : ℝ) * P n t) +
        (if n = 0 then P 1 t else 0) := by
    intro n
    rcases eq_or_lt_of_le (Nat.succ_le_succ (Nat.zero_le n)) with h1 | hn2
    · obtain rfl : n = 0 := by omega
      have hfd := (((isNoExtinctionSol_def P).mp hsol).1 t ht.le).hasDerivAt
        (Ici_mem_nhds ht)
      rw [hfd.deriv]
      simp only [↓reduceIte]
      push_cast
      ring
    · have hfd := (((isNoExtinctionSol_def P).mp hsol).2 (n + 1) hn2 t ht.le).hasDerivAt
        (Ici_mem_nhds ht)
      rw [hfd.deriv]
      have hn0 : n ≠ 0 := by omega
      simp only [Nat.add_sub_cancel, hn0, ↓reduceIte, add_zero]
      push_cast
      ring
  have hsumm_n_kp1 :
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * P (n + 1) t) :=
    hsumm_kp1.congr fun n ↦ by ring
  have hsumm_next :
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * ((n + 2 : ℕ) : ℝ) * P (n + 2) t) := by
    have hshift := (summable_nat_add_iff 1).mpr hsumm_kp1
    refine Summable.of_norm_bounded (hshift.norm.mul_left 1) fun n ↦ ?_
    rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast,
      Nat.abs_cast, abs_mul, abs_pow, Nat.abs_cast]
    have hle : ((n + 1 : ℕ) : ℝ) ^ k * ((n + 2 : ℕ) : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) ^ (k + 1) := by
      push_cast
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k) (by linarith)
        (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hsumm_prev : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) * P n t) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded (hsumm_kp1.norm.mul_left (2 ^ k)) fun n ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast,
      abs_mul, abs_pow, Nat.abs_cast]
    have hle : ((n + 1 + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ≤
        2 ^ k * ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
      have h2n : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc ((n + 1 + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ)
        _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ k * ((n + 1 : ℕ) : ℝ) := by gcongr
        _ = 2 ^ k * ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by rw [mul_pow, pow_succ]; ring
    calc ((n + 1 + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * |P (n + 1) t|
      _ ≤ (2 ^ k * ((n + 1 : ℕ) : ℝ) ^ (k + 1)) * |P (n + 1) t| := by gcongr
      _ = 2 ^ k * (((n + 1 : ℕ) : ℝ) ^ (k + 1) * |P (n + 1) t|) := by ring
  have hsumm_p1 : Summable (fun n : ℕ ↦ if n = 0 then P 1 t else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd (Finset.mem_singleton.mpr h0) hn
  have hsplit_sum :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * deriv (P (n + 1)) t) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * ((n + 2 : ℕ) : ℝ) * P (n + 2) t) -
        2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * P (n + 1) t) +
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) * P n t) + P 1 t := by
    have hfun : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * deriv (P (n + 1)) t) =
        fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ) ^ k * ((n + 2 : ℕ) : ℝ) * P (n + 2) t -
            2 * (((n + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * P (n + 1) t) +
            ((n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) * P n t) +
          (if n = 0 then P 1 t else 0) := by
      ext n
      rw [hterm_eq n]
      ring
    rw [hfun, ((hsumm_next.sub (hsumm_n_kp1.mul_left 2)).add hsumm_prev).tsum_add hsumm_p1,
      (hsumm_next.sub (hsumm_n_kp1.mul_left 2)).tsum_add hsumm_prev,
      hsumm_next.tsum_sub (hsumm_n_kp1.mul_left 2), tsum_mul_left, tsum_ite_eq 0 (fun _ ↦ P 1 t)]
  rw [hsplit_sum]
  have hnext_shift :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * ((n + 2 : ℕ) : ℝ) * P (n + 2) t) =
      (∑' m : ℕ, (m : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t) := by
    have h1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t) :=
      (summable_nat_add_iff 1).mp (hsumm_next.congr fun n ↦ by push_cast; ring)
    rw [← h1.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega),
      zero_mul, zero_mul, zero_add]
  have hprev_shift :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) * P n t) =
      (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t) := by
    rw [← hsumm_prev.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.cast_zero, mul_zero,
      zero_mul, zero_add]
  rw [hnext_shift, hprev_shift]
  have hcomb_integrand :
      (∑' m : ℕ, (m : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t) -
        2 * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t) +
        (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t) =
      ∑' m : ℕ,
        (((m + 2 : ℕ) : ℝ) ^ k - 2 * ((m + 1 : ℕ) : ℝ) ^ k + (m : ℝ) ^ k) *
          ((m + 1 : ℕ) : ℝ) * P (m + 1) t := by
    have hs_a : Summable (fun m : ℕ ↦ (m : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t) :=
      (summable_nat_add_iff 1).mp (hsumm_next.congr fun n ↦ by push_cast; ring)
    have hs_b :
        Summable (fun m : ℕ ↦ 2 * (((m + 1 : ℕ) : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t)) :=
      hsumm_n_kp1.mul_left 2
    have hs_c : Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * P (m + 1) t) :=
      ((summable_nat_add_iff 1).mpr hsumm_prev).congr fun m ↦ by push_cast; ring
    rw [← tsum_mul_left, ← hs_a.tsum_sub hs_b, ← (hs_a.sub hs_b).tsum_add hs_c]
    refine tsum_congr fun m ↦ by ring
  rw [hcomb_integrand]
  have hbin_all : ∀ m : ℕ,
      (((m + 2 : ℕ) : ℝ) ^ k - 2 * ((m + 1 : ℕ) : ℝ) ^ k + (m : ℝ) ^ k) *
        ((m + 1 : ℕ) : ℝ) * P (m + 1) t =
      2 * ∑ a ∈ Finset.Icc 1 (k / 2),
        (Nat.choose k (2 * a) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (k - 2 * a + 1) * P (m + 1) t := by
    intro m
    have hid := even_binomial_identity (m + 1) k
    have hsub1 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hsub1] at hid
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, hid]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    have hexp : k - 2 * a + 1 = (k - 2 * a) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hsumm_term : ∀ a ∈ Finset.Icc 1 (k / 2), Summable (fun m : ℕ ↦
      (Nat.choose k (2 * a) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (k - 2 * a + 1) * P (m + 1) t) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    refine Summable.of_norm_bounded (hsumm_kp1.norm.mul_left (Nat.choose k (2 * a) : ℝ))
      fun m ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast,
      abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_pow, Nat.abs_cast]
    have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (k - 2 * a + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by push_cast; linarith) (by omega)
    calc (Nat.choose k (2 * a) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (k - 2 * a + 1) * |P (m + 1) t|
      _ ≤ (Nat.choose k (2 * a) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (k + 1) * |P (m + 1) t| := by gcongr
      _ = (Nat.choose k (2 * a) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (k + 1) * |P (m + 1) t|) := by ring
  rw [tsum_congr hbin_all, tsum_mul_left, Summable.tsum_finsetSum hsumm_term]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hassoc : (fun m : ℕ ↦
      (Nat.choose k (2 * a) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (k - 2 * a + 1) * P (m + 1) t) =
      fun m : ℕ ↦
        (Nat.choose k (2 * a) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (k - 2 * a + 1) * P (m + 1) t) := by
    ext m; ring
  rw [hassoc, tsum_mul_left]
  rfl

/-- First-moment evolution equation (`main.tex:361`): for every $t > 0$,
$$\frac{d\langle m\rangle}{dt}(t) = P_1(t).$$ -/
theorem hasDerivAt_noExtinctionMoment_one {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    {t : ℝ} (ht : 0 < t)
    (hdom_deriv : ∃ u : ℕ → ℝ, Summable u ∧ ∃ r > 0,
      ∀ n : ℕ, ∀ w ∈ Metric.ball t r,
        ‖((n + 1 : ℕ) : ℝ) ^ 1 * deriv (P (n + 1)) w‖ ≤ u n)
    (hsumm_2 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * P (n + 1) t)) :
    HasDerivAt (noExtinctionMoment P 1) (P 1 t) t := by
  have hsumm_1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 1 * P (n + 1) t) := by
    refine Summable.of_norm_bounded hsumm_2.norm fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast,
      Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    have hpow : ((n + 1 : ℕ) : ℝ) ^ 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_right₀ (by push_cast; linarith) (by omega)
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  have h := hasDerivAt_noExtinctionMoment hsol (le_refl 1) ht hdom_deriv hsumm_1 hsumm_2
  have hIcc : Finset.Icc 1 (1 / 2) = ∅ := by decide
  rw [hIcc, Finset.sum_empty, mul_zero, zero_add] at h
  exact h

/-- Second-moment evolution equation (`main.tex:368`): for every $t > 0$,
$$\frac{d\langle m^2\rangle}{dt}(t) = 2\langle m\rangle(t) + P_1(t).$$ -/
theorem hasDerivAt_noExtinctionMoment_two {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    {t : ℝ} (ht : 0 < t)
    (hdom_deriv : ∃ u : ℕ → ℝ, Summable u ∧ ∃ r > 0,
      ∀ n : ℕ, ∀ w ∈ Metric.ball t r,
        ‖((n + 1 : ℕ) : ℝ) ^ 2 * deriv (P (n + 1)) w‖ ≤ u n)
    (hsumm_3 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 3 * P (n + 1) t)) :
    HasDerivAt (noExtinctionMoment P 2) (2 * noExtinctionMoment P 1 t + P 1 t) t := by
  have hsumm_2 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * P (n + 1) t) := by
    refine Summable.of_norm_bounded hsumm_3.norm fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast,
      Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    have hpow : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_right₀ (by push_cast; linarith) (by omega)
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  have h := hasDerivAt_noExtinctionMoment hsol (by omega : 1 ≤ 2) ht hdom_deriv hsumm_2 hsumm_3
  have hIcc : Finset.Icc 1 (2 / 2) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, show Nat.choose 2 (2 * 1) = 1 by decide,
    show 2 - 2 * 1 + 1 = 1 by decide, Nat.cast_one, one_mul] at h
  exact h

/-! ### 4. Leading moment growth `\eqref{mk:growth}` and scaling `\eqref{Pm:scaling-final}` -/

/-- Leading asymptotic growth of the $k$-th moment `\eqref{mk:growth}` (`main.tex:391`):
$$\langle m^k\rangle_{\mathrm{asymp}}(t) = (k - 1)!\,\frac{t^k}{\ln t} \qquad (k \ge 1).$$ -/
noncomputable def noExtinctionMomentAsymp (k : ℕ) (t : ℝ) : ℝ :=
  (Nat.factorial (k - 1) : ℝ) * (t ^ k / Real.log t)

/-- Explicit formula for `noExtinctionMomentAsymp`. -/
theorem noExtinctionMomentAsymp_def (k : ℕ) (t : ℝ) :
    noExtinctionMomentAsymp k t = (Nat.factorial (k - 1) : ℝ) * (t ^ k / Real.log t) := by
  rfl

/-- Consistency of `\eqref{mk:growth}` with the leading moment ODE `\eqref{mk:growth-asymp}`
(`main.tex:382-391`): for every $k \ge 2$,
$$\frac{\frac{d}{dt}\langle m^k\rangle_{\mathrm{asymp}}(t)}
  {2\binom{k}{2}\langle m^{k - 1}\rangle_{\mathrm{asymp}}(t)} \longrightarrow 1
  \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_noExtinctionMomentAsymp_deriv_ratio {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun t : ℝ ↦ deriv (noExtinctionMomentAsymp k) t /
        (2 * (Nat.choose k 2 : ℝ) * noExtinctionMomentAsymp (k - 1) t))
      Filter.atTop (nhds 1) := by
  have hinv_log : Filter.Tendsto (fun t : ℝ ↦ 1 - 1 / ((k : ℝ) * Real.log t))
      Filter.atTop (nhds 1) := by
    have hlog : Filter.Tendsto (fun t : ℝ ↦ (k : ℝ) * Real.log t) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (by positivity : (0 : ℝ) < (k : ℝ))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hlog)
  refine hinv_log.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t (ht : 1 < t)
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hd_num : HasDerivAt (fun x : ℝ ↦ x ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
    simpa using (hasDerivAt_id' t).fun_pow k
  have hd_log : HasDerivAt Real.log (1 / t) t :=
    (Real.hasDerivAt_log ht_pos.ne').congr_deriv (one_div t).symm
  have hd_quot := (hd_num.fun_div hd_log hlog_pos.ne').const_mul (Nat.factorial (k - 1) : ℝ)
  have hderiv_eq : deriv (noExtinctionMomentAsymp k) t =
      (Nat.factorial (k - 1) : ℝ) *
        (((k : ℝ) * t ^ (k - 1) * Real.log t - t ^ k * (1 / t)) / Real.log t ^ 2) :=
    hd_quot.deriv
  rw [hderiv_eq, noExtinctionMomentAsymp_def]
  have hchoose : 2 * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hnat : 2 * Nat.choose k 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hcast : (2 : ℝ) * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
  have hfac : (Nat.factorial (k - 1) : ℝ) =
      ((k : ℝ) - 1) * (Nat.factorial (k - 1 - 1) : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k - 1)
    have hm_cast : ((m + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [← hm, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hm, Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul, hm_cast]
  have htk : t ^ k = t ^ (k - 1) * t := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hchoose, hfac, htk]
  have hfac_ne : (Nat.factorial (k - 1 - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have htp_ne : t ^ (k - 1) ≠ 0 := pow_ne_zero _ ht_pos.ne'
  field_simp [ht_pos.ne', hlog_pos.ne', hfac_ne, hk_ne, hkm1_ne, htp_ne]

/-- Scaling distribution `\eqref{Pm:scaling-final}` (`main.tex:414`) with scaling profile
$F(\mu) = e^{-\mu}$ (`main.tex:410`):
$$P_m^{\mathrm{scal}}(t) = \frac{1}{m \ln t}\,e^{-m / t}.$$ -/
noncomputable def noExtinctionScalingProb (m : ℕ) (t : ℝ) : ℝ :=
  (1 / ((m : ℝ) * Real.log t)) * Real.exp (-(m : ℝ) / t)

/-- Explicit formula for `noExtinctionScalingProb`. -/
theorem noExtinctionScalingProb_def (m : ℕ) (t : ℝ) :
    noExtinctionScalingProb m t =
      (1 / ((m : ℝ) * Real.log t)) * Real.exp (-(m : ℝ) / t) := by
  rfl

/-- Moment-matching integral `\eqref{mk:scaling}` (`main.tex:409`): for every $k \ge 1$,
$$\int_0^\infty \mu^{k - 1} e^{-\mu}\,d\mu = (k - 1)!.$$ -/
theorem integral_rpow_mul_exp_neg_eq_factorial {k : ℕ} (hk : 1 ≤ k) :
    (∫ μ in Set.Ioi (0 : ℝ), μ ^ (k - 1) * Real.exp (-μ)) =
      (Nat.factorial (k - 1) : ℝ) := by
  have hgamma := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (k : ℝ))
  have hnat := Real.Gamma_nat_eq_factorial (k - 1)
  have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [hk_eq] at hnat
  rw [← hnat, hgamma]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ (hμ : 0 < μ) ↦ ?_
  rw [← Real.rpow_natCast μ (k - 1), Nat.cast_sub hk, Nat.cast_one, mul_comm]

end Papers.arxiv_2101_04498

end
