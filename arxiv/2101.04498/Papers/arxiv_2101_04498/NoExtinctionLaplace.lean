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

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Branching Without Extinction: Laplace Transform and Generating Function

This module formalizes the Laplace-domain derivation in Section 3 (`\label{sec:no}`,
`main.tex:264-313`) and Appendix A (`\label{app:a}`, `main.tex:612-657`) of P. L. Krapivsky and
S. Redner, *Immortal Branching Processes* (`arXiv:2101.04498`), under standard Lean axioms.

When extinction of a single particle is forbidden, the population probabilities $P_m(t)$ ($m \ge 1$)
satisfy
$$\frac{dP_1}{dt} = -P_1 + 2 P_2, \qquad
  \frac{dP_m}{dt} = (m + 1) P_{m + 1} - 2 m P_m + (m - 1) P_{m - 1} \quad (m \ge 2)$$
with $P_m(0) = \delta_{m, 1}$. Taking the Laplace transform
$\widetilde{P}_m(s) = \int_0^\infty e^{-s t} P_m(t)\,dt$ ($s > 0$) and solving the generating
function ODE in $\zeta = 1 / (1 - z)$ yields
$$\widetilde{P}_m(s) = \frac{1}{s e^s \Gamma(0, s)}
  \int_0^\infty e^{-s\eta}\,\frac{\eta^{m - 1}}{(1 + \eta)^{m + 1}}\,d\eta,$$
where $\Gamma(0, s) = \int_s^\infty e^{-u} u^{-1}\,du$ (`Real.upperIncompleteGamma 0 s`).

## Main declarations

- `Papers.arxiv_2101_04498.IsNoExtinctionSol`: master equation system `\eqref{single}` and
  `\eqref{master}` ($m \ge 2$) for branching without extinction.
- `Papers.arxiv_2101_04498.noExtinctionLaplace`: Laplace transform
  $\widetilde{P}_m(s) = \int_0^\infty e^{-s t} P_m(t)\,dt$ and algebraic recurrence `\eqref{Lap:2}`
  (`noExtinctionLaplace_recurrence_one`, `noExtinctionLaplace_recurrence_of_two_le`).
- `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun`,
  `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionLaplaceGenFun`,
  `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun_ode`, and
  `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun_ode_printed_false`: Laplace generating
  function $\mathcal{P}(s, z) = \sum_{m \ge 1} \widetilde{P}_m(s) z^m$, repaired ODE
  `\eqref{gen:eq}`, and counterexample to the printed `- z` sign.
- `Papers.arxiv_2101_04498.noExtinctionLaplaceProb`: closed-form Laplace distribution
  `\eqref{Pm:final}`.
- `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionLaplaceGenFun_zeta`: Appendix A variable
  change $\zeta = 1 / (1 - z)$ yielding `\eqref{gen:zeta}`.

## Source correspondence

- `\label{sec:no}` (`main.tex:264-313`):
  - `\eqref{single}` (`main.tex:274`): `IsNoExtinctionSol`.
  - `\eqref{Lap:2}` (`main.tex:289-291`): `noExtinctionLaplace`,
    `noExtinctionLaplace_recurrence_one`, `noExtinctionLaplace_recurrence_of_two_le`.
  - `\eqref{gen:eq}` (`main.tex:304`): `noExtinctionLaplaceGenFun`,
    `noExtinctionLaplaceGenFun_ode`, `noExtinctionLaplaceGenFun_ode_printed_false`.
  - `\eqref{Pm:final}` (`main.tex:311`): `noExtinctionLaplaceProb`.
- `\label{app:a}` (`main.tex:612-621`):
  - `\eqref{gen:zeta}` (`main.tex:620`): `hasDerivAt_noExtinctionLaplaceGenFun_zeta`.

## Formalization notes

See `Papers/arxiv_2101_04498/README.md` (`## Formalization Notes`, item 1: `\eqref{gen:eq}`,
`main.tex:304`, printed `- z` repaired to `+ z` and disproved in
`noExtinctionLaplaceGenFun_ode_printed_false`).
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### 1. Master equation without extinction (`\eqref{single}` and `\eqref{master}`) -/

/-- A family $P : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ solves the critical branching master
equation without extinction on $[0, \infty)$ if `\eqref{single}` holds at $m = 1$ and
`\eqref{master}` holds for all $m \ge 2$. -/
def IsNoExtinctionSol (P : ℕ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (P 1) (-P 1 t + 2 * P 2 t) (Set.Ici 0) t) ∧
  (∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (P m)
      (((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t + ((m : ℝ) - 1) * P (m - 1) t)
      (Set.Ici 0) t)

/-- Explicit unfolding formula for `IsNoExtinctionSol`. -/
theorem isNoExtinctionSol_def (P : ℕ → ℝ → ℝ) :
    IsNoExtinctionSol P ↔
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (P 1) (-P 1 t + 2 * P 2 t) (Set.Ici 0) t) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (P m)
          (((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t + ((m : ℝ) - 1) * P (m - 1) t)
          (Set.Ici 0) t) := by
  rfl

/-! ### 2. Laplace transform and algebraic recurrence `\eqref{Lap:2}` -/

/-- Laplace transform $\widetilde{P}_m(s) = \int_0^\infty e^{-s t} P_m(t)\,dt$ (`main.tex:282`). -/
noncomputable def noExtinctionLaplace (P : ℕ → ℝ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * P m t

/-- Explicit integral definition of `noExtinctionLaplace`. -/
theorem noExtinctionLaplace_def (P : ℕ → ℝ → ℝ) (m : ℕ) (s : ℝ) :
    noExtinctionLaplace P m s = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * P m t := by
  rfl

theorem integrableOn_exp_neg_mul_of_bounded {f : ℝ → ℝ} {s M : ℝ} (hs : 0 < s)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_bdd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Set.Ioi 0) := by
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * M) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const M
  have haes : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' ((Measurable.aestronglyMeasurable (by fun_prop)).mul haes) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hf_bdd t ht.le) (Real.exp_nonneg _)

theorem norm_integral_exp_neg_mul_le {f : ℝ → ℝ} {s M : ℝ} (hs : 0 < s)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_bdd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) :
    |∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t| ≤ M / s := by
  have hint := integrableOn_exp_neg_mul_of_bounded hs hf_cont hf_bdd
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * M) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const M
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t‖
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-s * t) * f t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * M := by
        refine MeasureTheory.setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hf_bdd t ht.le) (Real.exp_nonneg _)
    _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t)) * M :=
        MeasureTheory.integral_mul_const M _
    _ = (Real.exp (-s * 0) / s) * M := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]; ring
    _ = M / s := by simp; ring

theorem integral_exp_neg_mul_deriv_eq {f f' : ℝ → ℝ} {s M M' : ℝ} (hs : 0 < s)
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf'_bdd : ∀ t : ℝ, 0 ≤ t → |f' t| ≤ M') :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f' t) =
      s * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t) - f 0 := by
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hint_f := integrableOn_exp_neg_mul_of_bounded hs hf_cont hf_bdd
  have hint_f' := integrableOn_exp_neg_mul_of_bounded hs hf'_cont hf'_bdd
  have hlim_lhs :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_f' Filter.tendsto_id
  have hlim_rhs_int :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_f Filter.tendsto_id
  have hlim_bdry : Filter.Tendsto (fun R : ℝ ↦ Real.exp (-s * R) * f R) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_
      ((Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hs))).mul_const M |>.trans (by simp))
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hf_bdd R hR) (Real.exp_nonneg _)
  have hlim_rhs : Filter.Tendsto
      (fun R : ℝ ↦ (Real.exp (-s * R) * f R - f 0) +
        s * ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * f t)
      Filter.atTop
      (nhds ((0 - f 0) + s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t)) :=
    (hlim_bdry.sub tendsto_const_nhds).add (hlim_rhs_int.const_mul s)
  have heq_atTop : Filter.Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * f' t)
      Filter.atTop
      (nhds ((0 - f 0) + s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t)) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have huIcc : Set.uIcc 0 R ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hR.le]; exact Set.Icc_subset_Ici_self
    have hc1 : ContinuousOn (fun t : ℝ ↦ Real.exp (-s * t) * f' t) (Set.uIcc 0 R) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hf'_cont.mono huIcc)
    have hc2 : ContinuousOn (fun t : ℝ ↦ -s * Real.exp (-s * t) * f t) (Set.uIcc 0 R) :=
      (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hf_cont.mono huIcc)
    have hftc : (∫ t in (0 : ℝ)..R,
          (Real.exp (-s * t) * f' t + (-s * Real.exp (-s * t)) * f t)) =
        Real.exp (-s * R) * f R - Real.exp (-s * 0) * f 0 := by
      let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f' t + (-s * Real.exp (-s * t)) * f t
      have hg_cont : ContinuousOn g (Set.Icc 0 R) := by
        rw [← Set.uIcc_of_le hR.le]
        exact hc1.add hc2
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
      have hlim_zero : Filter.Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, g t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun ε : ℝ ↦ M * ε) ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
          simp only [Real.norm_eq_abs, abs_abs]
          have hsub : Set.uIcc 0 ε ⊆ Set.Icc 0 R := by
            rw [Set.uIcc_of_le hε.1.le]
            exact Set.Icc_subset_Icc_right hε.2.le
          have hbound : ∀ t ∈ Set.uIcc 0 ε, ‖g t‖ ≤ M := fun t ht ↦ hM t (hsub ht)
          calc |∫ t in (0 : ℝ)..ε, g t|
            _ ≤ M * |ε - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
                (fun t ht ↦ hbound t (Set.uIoc_subset_uIcc ht))
            _ = M * ε := by rw [sub_zero, abs_of_pos hε.1]
        · simpa using (tendsto_const_nhds (x := M)).mul
            (tendsto_nhdsWithin_of_tendsto_nhds (Filter.tendsto_id (x := nhds (0 : ℝ))))
      have hlim_rhs_eps : Filter.Tendsto
          (fun ε : ℝ ↦ Real.exp (-s * R) * f R - Real.exp (-s * ε) * f ε)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.exp (-s * R) * f R - Real.exp (-s * 0) * f 0)) := by
        have hf0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
          (hf_cont 0 (le_refl 0)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
        have hexp0 : Filter.Tendsto (fun ε : ℝ ↦ Real.exp (-s * ε))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-s * 0))) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        exact tendsto_const_nhds.sub (hexp0.mul hf0)
      have hlim_sum : Filter.Tendsto
          (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..ε, g t) +
            (Real.exp (-s * R) * f R - Real.exp (-s * ε) * f ε))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (0 + (Real.exp (-s * R) * f R - Real.exp (-s * 0) * f 0))) :=
        hlim_zero.add hlim_rhs_eps
      rw [zero_add] at hlim_sum
      have hev : (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..ε, g t) +
            (Real.exp (-s * R) * f R - Real.exp (-s * ε) * f ε)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun _ ↦ ∫ t in (0 : ℝ)..R, g t := by
        filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        have hu1 : Set.uIcc 0 ε ⊆ Set.Icc 0 R := by
          rw [Set.uIcc_of_le hε.1.le]; exact Set.Icc_subset_Icc_right hε.2.le
        have hu2 : Set.uIcc ε R ⊆ Set.Icc 0 R := by
          rw [Set.uIcc_of_le hε.2.le]; exact Set.Icc_subset_Icc_left hε.1.le
        have hint_eps : IntervalIntegrable g MeasureTheory.volume 0 ε :=
          (hg_cont.mono hu1).intervalIntegrable
        have hint_epsR : IntervalIntegrable g MeasureTheory.volume ε R :=
          (hg_cont.mono hu2).intervalIntegrable
        have hftc_eps : (∫ t in ε..R, g t) =
            Real.exp (-s * R) * f R - Real.exp (-s * ε) * f ε := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ ↦ Real.exp (-s * u) * f u) (fun t ht ↦ ?_) hint_epsR
          rw [Set.uIcc_of_le hε.2.le] at ht
          have ht_pos : 0 < t := hε.1.trans_le ht.1
          have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
            have hd : HasDerivAt (fun u : ℝ ↦ -s * u) (-s) t := by
              simpa using (hasDerivAt_id' t).const_mul (-s)
            exact hd.exp.congr_deriv (by ring)
          have hfd := (hf t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
          convert (hexp.fun_mul hfd) using 1
          change Real.exp (-s * t) * f' t + (-s * Real.exp (-s * t)) * f t =
            -s * Real.exp (-s * t) * f t + Real.exp (-s * t) * f' t
          ring
        rw [← hftc_eps, intervalIntegral.integral_add_adjacent_intervals hint_eps hint_epsR]
      exact tendsto_nhds_unique (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..R, g t))
        (hlim_sum.congr' hev)
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t) * f' t)
        MeasureTheory.volume 0 R :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hf'_cont.mono huIcc)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t) * f t)
        MeasureTheory.volume 0 R :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hf_cont.mono huIcc)).intervalIntegrable
    have hlin : (∫ t in (0 : ℝ)..R,
          (Real.exp (-s * t) * f' t + (-s * Real.exp (-s * t)) * f t)) =
        (∫ t in (0 : ℝ)..R, Real.exp (-s * t) * f' t) -
          s * ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * f t := by
      have hrewrite : (fun t : ℝ ↦ Real.exp (-s * t) * f' t + (-s * Real.exp (-s * t)) * f t) =
          fun t : ℝ ↦ Real.exp (-s * t) * f' t + (-s) * (Real.exp (-s * t) * f t) := by
        ext t; ring
      rw [hrewrite, intervalIntegral.integral_add hint1 (hint2.const_mul (-s)),
        intervalIntegral.integral_const_mul]
      ring
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc
    linarith
  have huniq := tendsto_nhds_unique hlim_lhs heq_atTop
  linarith

/-- First Laplace algebraic equation `\eqref{Lap:2}` (`main.tex:291`):
$(s + 1)\widetilde{P}_1(s) = 2\widetilde{P}_2(s) + 1$ for $s > 0$. -/
theorem noExtinctionLaplace_recurrence_one {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : P 1 0 = 1) (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    (s + 1) * noExtinctionLaplace P 1 s = 2 * noExtinctionLaplace P 2 s + 1 := by
  have hP1 := (isNoExtinctionSol_def P).mp hsol |>.1
  have hP2_cont : ContinuousOn (P 2) (Set.Ici 0) :=
    fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.2 2 (le_refl 2) t ht).continuousWithinAt
  have hP1_cont : ContinuousOn (P 1) (Set.Ici 0) := fun t ht ↦ (hP1 t ht).continuousWithinAt
  have hrhs_cont : ContinuousOn (fun t : ℝ ↦ -P 1 t + 2 * P 2 t) (Set.Ici 0) :=
    hP1_cont.neg.add (continuousOn_const.mul hP2_cont)
  have hrhs_bdd : ∀ t : ℝ, 0 ≤ t → |-P 1 t + 2 * P 2 t| ≤ 3 := fun t ht ↦ by
    have h1 := hbdd 1 (le_refl 1) t ht
    have h2 := hbdd 2 (by omega) t ht
    have htri : |-P 1 t + 2 * P 2 t| ≤ |P 1 t| + 2 * |P 2 t| := by
      have h := norm_add_le (-P 1 t) (2 * P 2 t)
      simpa only [Real.norm_eq_abs, abs_neg, abs_mul, Nat.abs_ofNat] using h
    linarith
  have hibp := integral_exp_neg_mul_deriv_eq hs hP1 (hbdd 1 (le_refl 1)) hrhs_cont hrhs_bdd
  have hlin : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (-P 1 t + 2 * P 2 t)) =
      -noExtinctionLaplace P 1 s + 2 * noExtinctionLaplace P 2 s := by
    have hi1 := integrableOn_exp_neg_mul_of_bounded hs hP1_cont (hbdd 1 (le_refl 1))
    have hi2 := integrableOn_exp_neg_mul_of_bounded hs hP2_cont (hbdd 2 (by omega))
    have hfun : (fun t : ℝ ↦ Real.exp (-s * t) * (-P 1 t + 2 * P 2 t)) =
        fun t : ℝ ↦ -(Real.exp (-s * t) * P 1 t) + 2 * (Real.exp (-s * t) * P 2 t) := by
      ext t; ring
    have hadd := MeasureTheory.integral_add
      (f := fun t : ℝ ↦ -(Real.exp (-s * t) * P 1 t))
      (g := fun t : ℝ ↦ 2 * (Real.exp (-s * t) * P 2 t)) hi1.neg (hi2.const_mul 2)
    rw [hfun, hadd, MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
    rfl
  rw [hinit, hlin] at hibp
  dsimp [noExtinctionLaplace] at *
  linarith

/-- General Laplace algebraic recurrence `\eqref{Lap:2}` (`main.tex:290`): for all $m \ge 2$ and
$s > 0$,
$$(s + 2 m)\widetilde{P}_m(s) =
  (m - 1)\widetilde{P}_{m - 1}(s) + (m + 1)\widetilde{P}_{m + 1}(s).$$ -/
theorem noExtinctionLaplace_recurrence_of_two_le {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 2 ≤ m → P m 0 = 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) :
    (s + 2 * (m : ℝ)) * noExtinctionLaplace P m s =
      ((m : ℝ) - 1) * noExtinctionLaplace P (m - 1) s +
        ((m : ℝ) + 1) * noExtinctionLaplace P (m + 1) s := by
  have hPm := (isNoExtinctionSol_def P).mp hsol |>.2 m hm
  have hcont_k : ∀ k : ℕ, 1 ≤ k → ContinuousOn (P k) (Set.Ici 0) := by
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.1 t ht).continuousWithinAt
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.2 k hk2 t ht).continuousWithinAt
  have hrhs_cont : ContinuousOn
      (fun t : ℝ ↦ (((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t +
        ((m : ℝ) - 1) * P (m - 1) t)) (Set.Ici 0) :=
    ((continuousOn_const.mul (hcont_k (m + 1) (by omega))).sub
      (continuousOn_const.mul (hcont_k m (by omega)))).add
      (continuousOn_const.mul (hcont_k (m - 1) (by omega)))
  have hrhs_bdd : ∀ t : ℝ, 0 ≤ t →
      |((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t + ((m : ℝ) - 1) * P (m - 1) t| ≤
        4 * (m : ℝ) := fun t ht ↦ by
    have h1 := hbdd (m + 1) (by omega) t ht
    have h2 := hbdd m (by omega) t ht
    have h3 := hbdd (m - 1) (by omega) t ht
    have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
      linarith
    have htri : |((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t +
        ((m : ℝ) - 1) * P (m - 1) t| ≤
        ((m : ℝ) + 1) * |P (m + 1) t| + 2 * (m : ℝ) * |P m t| + ((m : ℝ) - 1) * |P (m - 1) t| := by
      have ha := norm_add_le (((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t)
        (((m : ℝ) - 1) * P (m - 1) t)
      have hb := norm_sub_le (((m : ℝ) + 1) * P (m + 1) t) (2 * (m : ℝ) * P m t)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1),
        abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ)), abs_of_nonneg hm1_nonneg] at ha hb
      linarith
    nlinarith
  have hibp := integral_exp_neg_mul_deriv_eq hs hPm (hbdd m (by omega)) hrhs_cont hrhs_bdd
  have hlin : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) *
        (((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t + ((m : ℝ) - 1) * P (m - 1) t)) =
      ((m : ℝ) + 1) * noExtinctionLaplace P (m + 1) s - 2 * (m : ℝ) * noExtinctionLaplace P m s +
        ((m : ℝ) - 1) * noExtinctionLaplace P (m - 1) s := by
    have hi1 := integrableOn_exp_neg_mul_of_bounded hs (hcont_k (m + 1) (by omega))
      (hbdd (m + 1) (by omega))
    have hi2 := integrableOn_exp_neg_mul_of_bounded hs (hcont_k m (by omega)) (hbdd m (by omega))
    have hi3 := integrableOn_exp_neg_mul_of_bounded hs (hcont_k (m - 1) (by omega))
      (hbdd (m - 1) (by omega))
    have hfun : (fun t : ℝ ↦ Real.exp (-s * t) *
          (((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t + ((m : ℝ) - 1) * P (m - 1) t)) =
        fun t : ℝ ↦ (((m : ℝ) + 1) * (Real.exp (-s * t) * P (m + 1) t) -
          2 * (m : ℝ) * (Real.exp (-s * t) * P m t)) +
          ((m : ℝ) - 1) * (Real.exp (-s * t) * P (m - 1) t) := by
      ext t; ring
    have hadd1 := MeasureTheory.integral_add
      (f := fun t : ℝ ↦ ((m : ℝ) + 1) * (Real.exp (-s * t) * P (m + 1) t) -
        2 * (m : ℝ) * (Real.exp (-s * t) * P m t))
      (g := fun t : ℝ ↦ ((m : ℝ) - 1) * (Real.exp (-s * t) * P (m - 1) t))
      ((hi1.const_mul _).sub (hi2.const_mul _)) (hi3.const_mul _)
    have hsub1 := MeasureTheory.integral_sub
      (f := fun t : ℝ ↦ ((m : ℝ) + 1) * (Real.exp (-s * t) * P (m + 1) t))
      (g := fun t : ℝ ↦ 2 * (m : ℝ) * (Real.exp (-s * t) * P m t))
      (hi1.const_mul _) (hi2.const_mul _)
    rw [hfun, hadd1, hsub1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    rfl
  rw [hinit m hm, hlin] at hibp
  dsimp [noExtinctionLaplace] at *
  linarith

/-! ### 3. Generating function ODE `\eqref{gen:eq}` -/

/-- Laplace generating function $\mathcal{P}(s, z) = \sum_{m \ge 1} \widetilde{P}_m(s)\,z^m$
(`main.tex:299`). -/
noncomputable def noExtinctionLaplaceGenFun (P : ℕ → ℝ → ℝ) (s z : ℝ) : ℝ :=
  ∑' n : ℕ, noExtinctionLaplace P (n + 1) s * z ^ (n + 1)

/-- Explicit series definition of `noExtinctionLaplaceGenFun`. -/
theorem noExtinctionLaplaceGenFun_def (P : ℕ → ℝ → ℝ) (s z : ℝ) :
    noExtinctionLaplaceGenFun P s z =
      ∑' n : ℕ, noExtinctionLaplace P (n + 1) s * z ^ (n + 1) := by
  rfl

private lemma summable_noExtinctionLaplace_mul_pow {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ noExtinctionLaplace P (n + 1) s * z ^ (n + 1)) := by
  have hcont : ∀ m : ℕ, 1 ≤ m → ContinuousOn (P m) (Set.Ici 0) := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.1 t ht).continuousWithinAt
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.2 m hm2 t ht).continuousWithinAt
  have hgeom : Summable (fun n : ℕ ↦ (1 / s) * |z| ^ (n + 1)) :=
    (((summable_geometric_of_norm_lt_one
      (by simpa [Real.norm_eq_abs] using hz : ‖|z|‖ < 1)).mul_left (|z|)).mul_left
      (1 / s)).congr fun n ↦ by rw [pow_succ']
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hlap := norm_integral_exp_neg_mul_le hs (hcont (n + 1) (by omega))
    (hbdd (n + 1) (by omega))
  exact mul_le_mul_of_nonneg_right hlap (pow_nonneg (abs_nonneg z) _)

private lemma summable_succ_mul_noExtinctionLaplace_mul_pow {P : ℕ → ℝ → ℝ}
    (hsol : IsNoExtinctionSol P) (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n) := by
  have hcont : ∀ m : ℕ, 1 ≤ m → ContinuousOn (P m) (Set.Ici 0) := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.1 t ht).continuousWithinAt
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.2 m hm2 t ht).continuousWithinAt
  have hr : ‖|z|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
  have hdom : Summable (fun n : ℕ ↦ (1 / s) * (((n + 1 : ℕ) : ℝ) * |z| ^ n)) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
    have h0 := summable_geometric_of_norm_lt_one hr
    exact ((h1.add h0).mul_left (1 / s)).congr fun n ↦ by push_cast; simp only [pow_one]; ring
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
  have hlap := norm_integral_exp_neg_mul_le hs (hcont (n + 1) (by omega))
    (hbdd (n + 1) (by omega))
  dsimp [noExtinctionLaplace]
  calc ((n + 1 : ℕ) : ℝ) * |∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * P (n + 1) t| * |z| ^ n
    _ ≤ ((n + 1 : ℕ) : ℝ) * (1 / s) * |z| ^ n := by gcongr
    _ = (1 / s) * (((n + 1 : ℕ) : ℝ) * |z| ^ n) := by ring

/-- Termwise derivative of the Laplace generating function $\mathcal{P}(s, z)$ on $(-1, 1)$. -/
theorem hasDerivAt_noExtinctionLaplaceGenFun {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) :
    HasDerivAt (noExtinctionLaplaceGenFun P s)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr_pos : 0 < r := (abs_nonneg z).trans_lt hzr
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr_pos]
  let u : ℕ → ℝ := fun n ↦ (1 / s) * (((n + 1 : ℕ) : ℝ) * r ^ n)
  have hu_sum : Summable u := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
    have h0 := summable_geometric_of_norm_lt_one hr_norm
    exact ((h1.add h0).mul_left (1 / s)).congr fun n ↦ by
      dsimp [u]; push_cast; simp only [pow_one]; ring
  have hcont : ∀ m : ℕ, 1 ≤ m → ContinuousOn (P m) (Set.Ici 0) := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.1 t ht).continuousWithinAt
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.2 m hm2 t ht).continuousWithinAt
  have hderiv_term : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ noExtinctionLaplace P (n + 1) s * x ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * w ^ n) w := fun n w _ ↦ by
    simpa [mul_assoc, mul_left_comm] using
      ((hasDerivAt_id' w).fun_pow (n + 1)).const_mul (noExtinctionLaplace P (n + 1) s)
  have hbound : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℝ) r,
      ‖((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * w ^ n‖ ≤ u n := by
    intro n w hw
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
    have hlap := norm_integral_exp_neg_mul_le hs (hcont (n + 1) (by omega))
      (hbdd (n + 1) (by omega))
    have hw_pow : |w| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg w) hw.le n
    dsimp [noExtinctionLaplace]
    calc ((n + 1 : ℕ) : ℝ) * |∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * P (n + 1) t| * |w| ^ n
      _ ≤ ((n + 1 : ℕ) : ℝ) * (1 / s) * r ^ n := by gcongr
      _ = u n := by dsimp [u]; ring
  have hz_ball : z ∈ Metric.ball (0 : ℝ) r := by simpa [Real.dist_eq] using hzr
  exact hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hderiv_term hbound hz_ball
    (summable_noExtinctionLaplace_mul_pow hsol hbdd hs (hzr.trans hr1)) hz_ball

/-- Repaired Laplace generating function ODE `\eqref{gen:eq}` (`main.tex:304`): for $s > 0$ and
$|z| < 1$,
$$s\,\mathcal{P}(s, z) = (z - 1)^2 \frac{\partial \mathcal{P}}{\partial z}(s, z) +
  (z - 1)\,\widetilde{P}_1(s) + z.$$
(Note: Eq. (8) of `arXiv:2101.04498` prints `- z` instead of `+ z`; summing `\eqref{Lap:2}`
gives `+ z`, which also yields `\eqref{gen:zeta}` under $\zeta = 1 / (1 - z)$.) -/
theorem noExtinctionLaplaceGenFun_ode {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) :
    s * noExtinctionLaplaceGenFun P s z =
      (z - 1) ^ 2 * deriv (noExtinctionLaplaceGenFun P s) z +
        (z - 1) * noExtinctionLaplace P 1 s + z := by
  have hd := hasDerivAt_noExtinctionLaplaceGenFun hsol hbdd hs hz
  rw [hd.deriv]
  have hs0 := summable_noExtinctionLaplace_mul_pow hsol hbdd hs hz
  have hs1 := summable_succ_mul_noExtinctionLaplace_mul_pow hsol hbdd hs hz
  have h_z2 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ (n + 2)) =
      z ^ 2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  have h_z1 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ (n + 1)) =
      z * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  have hshift1 : (∑' n : ℕ, noExtinctionLaplace P (n + 1) s * z ^ (n + 1)) =
      noExtinctionLaplace P 1 s * z +
        ∑' k : ℕ, noExtinctionLaplace P (k + 2) s * z ^ (k + 2) := by
    rw [← hs0.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp
  have hshift2 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n) =
      noExtinctionLaplace P 1 s +
        2 * noExtinctionLaplace P 2 s * z +
        ∑' k : ℕ, ((k + 3 : ℕ) : ℝ) * noExtinctionLaplace P (k + 3) s * z ^ (k + 2) := by
    rw [← hs1.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_assoc]
  have hrec_sum :
      (∑' k : ℕ, (s * noExtinctionLaplace P (k + 2) s) * z ^ (k + 2)) =
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * noExtinctionLaplace P (k + 1) s * z ^ (k + 2)) -
        2 * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * noExtinctionLaplace P (k + 2) s * z ^ (k + 2)) +
        ∑' k : ℕ, ((k + 3 : ℕ) : ℝ) * noExtinctionLaplace P (k + 3) s * z ^ (k + 2) := by
    have ha : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * noExtinctionLaplace P (k + 1) s * z ^ (k + 2)) :=
      (hs1.mul_left (z ^ 2)).congr fun k ↦ by ring
    have hb : Summable (fun k : ℕ ↦
        2 * (((k + 2 : ℕ) : ℝ) * noExtinctionLaplace P (k + 2) s * z ^ (k + 2))) :=
      (((summable_nat_add_iff 1).mpr hs1).mul_left (2 * z)).congr fun k ↦ by ring
    have hc : Summable (fun k : ℕ ↦
        ((k + 3 : ℕ) : ℝ) * noExtinctionLaplace P (k + 3) s * z ^ (k + 2)) :=
      ((summable_nat_add_iff 2).mpr hs1).congr fun k ↦ by ring
    have hsum_eq := (ha.sub hb).tsum_add hc
    rw [ha.tsum_sub hb] at hsum_eq
    rw [← tsum_mul_left, ← hsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hrec := noExtinctionLaplace_recurrence_of_two_le hsol
      (fun m hm ↦ by rw [hinit m (by omega), ite_eq_right_iff.mpr fun h ↦ by omega])
      hbdd (m := k + 2) (by omega) hs
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub] at hrec
    push_cast at hrec ⊢
    linear_combination z ^ (k + 2) * hrec
  have h1 := noExtinctionLaplace_recurrence_one hsol
    (by simpa using hinit 1 (le_refl 1)) hbdd hs
  have hs_tail : (∑' k : ℕ, noExtinctionLaplace P (k + 2) s * z ^ (k + 2)) =
      (∑' n : ℕ, noExtinctionLaplace P (n + 1) s * z ^ (n + 1)) -
        noExtinctionLaplace P 1 s * z := by
    linarith [hshift1]
  have hd_tail : (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) * noExtinctionLaplace P (k + 3) s * z ^ (k + 2)) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n) -
        noExtinctionLaplace P 1 s - 2 * noExtinctionLaplace P 2 s * z := by
    linarith [hshift2]
  have hd_mid : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * noExtinctionLaplace P (k + 2) s * z ^ (k + 2)) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ (n + 1)) -
        noExtinctionLaplace P 1 s * z := by
    have h := (hs1.mul_left z).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at h
    have h1' : (∑' n : ℕ, z * (((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n)) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ (n + 1) :=
      tsum_congr fun n ↦ by ring
    have h2' : (∑' k : ℕ, z * (((k + 1 + 1 : ℕ) : ℝ) * noExtinctionLaplace P (k + 1 + 1) s *
          z ^ (k + 1))) =
        ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * noExtinctionLaplace P (k + 2) s * z ^ (k + 2) :=
      tsum_congr fun k ↦ by ring
    rw [h1', h2'] at h
    simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one] at h
    linarith [h]
  rw [show (∑' k : ℕ, (s * noExtinctionLaplace P (k + 2) s) * z ^ (k + 2)) =
      s * ∑' k : ℕ, noExtinctionLaplace P (k + 2) s * z ^ (k + 2) by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring, hs_tail] at hrec_sum
  rw [hd_mid, hd_tail, h_z2] at hrec_sum
  dsimp only [noExtinctionLaplaceGenFun]
  rw [show (z - 1) ^ 2 *
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n) =
      z ^ 2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n) -
        2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ (n + 1)) +
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * noExtinctionLaplace P (n + 1) s * z ^ n by
    rw [h_z1]; ring]
  linear_combination hrec_sum + z * h1

/-- Counterexample showing that Eq. (8) (`\eqref{gen:eq}`, `main.tex:304`) as printed with `- z`
fails for every valid solution `P` of the immortal branching master equation at every
$z \in (-1, 1) \setminus \{0\}$. -/
theorem noExtinctionLaplaceGenFun_ode_printed_false {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) (hz_ne : z ≠ 0) :
    s * noExtinctionLaplaceGenFun P s z ≠
      (z - 1) ^ 2 * deriv (noExtinctionLaplaceGenFun P s) z +
        (z - 1) * noExtinctionLaplace P 1 s - z := by
  have htrue := noExtinctionLaplaceGenFun_ode hsol hinit hbdd hs hz
  intro hfalse
  have : 2 * z = 0 := by linarith
  exact hz_ne (by linarith)

/-- Exact Laplace-domain population distribution `\eqref{Pm:final}` (`main.tex:311`):
$$\widetilde{P}_m(s) = \frac{1}{s e^s \Gamma(0, s)}
  \int_0^\infty e^{-s\eta}\,\frac{\eta^{m - 1}}{(1 + \eta)^{m + 1}}\,d\eta
  \qquad (m \ge 1,\; s > 0).$$ -/
noncomputable def noExtinctionLaplaceProb (m : ℕ) (s : ℝ) : ℝ :=
  if m = 0 then 0
  else (1 / (s * Real.exp s * Real.upperIncompleteGamma 0 s)) *
    ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ (m - 1) / (1 + η) ^ (m + 1))

/-- Explicit piecewise formula for `noExtinctionLaplaceProb`. -/
theorem noExtinctionLaplaceProb_def (m : ℕ) (s : ℝ) :
    noExtinctionLaplaceProb m s =
      if m = 0 then 0
      else (1 / (s * Real.exp s * Real.upperIncompleteGamma 0 s)) *
        ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ (m - 1) / (1 + η) ^ (m + 1)) := by
  rfl

@[simp]
theorem noExtinctionLaplaceProb_zero_left (s : ℝ) :
    noExtinctionLaplaceProb 0 s = 0 := by
  rfl

@[simp]
theorem noExtinctionLaplaceProb_succ (n : ℕ) (s : ℝ) :
    noExtinctionLaplaceProb (n + 1) s =
      (1 / (s * Real.exp s * Real.upperIncompleteGamma 0 s)) *
        ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ n / (1 + η) ^ (n + 2)) := by
  simp [noExtinctionLaplaceProb]

/-- Appendix A variable change $\zeta = 1 / (1 - z)$ (`z = 1 - 1 / ζ` for $\zeta > 1 / 2$):
$\mathcal{Q}(s, \zeta) = \mathcal{P}(s, 1 - 1 / \zeta)$ satisfies `\eqref{gen:zeta}`
(`main.tex:620`):
$$s\,\mathcal{Q}(s, \zeta) = \frac{\partial \mathcal{Q}}{\partial \zeta}(s, \zeta) + 1 -
  \frac{\widetilde{P}_1(s) + 1}{\zeta}.$$ -/
theorem hasDerivAt_noExtinctionLaplaceGenFun_zeta {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s ζ : ℝ} (hs : 0 < s) (hζ : 1 / 2 < ζ) :
    HasDerivAt (fun u : ℝ ↦ noExtinctionLaplaceGenFun P s (1 - 1 / u))
      (s * noExtinctionLaplaceGenFun P s (1 - 1 / ζ) - 1 +
        (noExtinctionLaplace P 1 s + 1) / ζ) ζ := by
  have hζ_pos : 0 < ζ := by linarith
  have hζ_ne : ζ ≠ 0 := hζ_pos.ne'
  have hz_abs : |1 - 1 / ζ| < 1 := by
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · have : 1 / ζ < 2 := by rw [div_lt_iff₀ hζ_pos]; linarith
      linarith
    · have : 0 < 1 / ζ := div_pos zero_lt_one hζ_pos
      linarith
  have hd_P := hasDerivAt_noExtinctionLaplaceGenFun hsol hbdd hs hz_abs
  have hd_z : HasDerivAt (fun u : ℝ ↦ 1 - 1 / u) (1 / ζ ^ 2) ζ := by
    have hinv := (hasDerivAt_const ζ (1 : ℝ)).fun_div (hasDerivAt_id' ζ) hζ_ne
    simpa [one_div] using ((hasDerivAt_const ζ (1 : ℝ)).fun_sub hinv).congr_deriv (by ring)
  have hcomp := hd_P.comp ζ hd_z
  refine hcomp.congr_deriv ?_
  have hode := noExtinctionLaplaceGenFun_ode hsol hinit hbdd hs hz_abs
  rw [hd_P.deriv] at hode
  have hsub1 : (1 - 1 / ζ) - 1 = -1 / ζ := by ring
  rw [hsub1] at hode
  field_simp [hζ_ne] at hode ⊢
  linear_combination -hode

end Papers.arxiv_2101_04498

end
