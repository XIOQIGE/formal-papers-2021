module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07323.UltraslowKernels

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2101_07323.PCKernelLaplace
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Laplace

/-!
# Distributed-Order and Iterated Distributed-Order $(\mathcal{PC})$ Kernels

Distributed-order and iterated distributed-order $(\mathcal{PC})$ Sonine kernel pairs, Laplace
transforms, regular variation, and asymptotic regimes from Examples 3.6 and 3.8 of
`arXiv:2101.07323v1`, proved under standard Lean axioms:

- Example 3.6 distributed-order kernel `distOrderKernel a b` ($0 \le a < b \le 1$), complete
  monotonicity, Laplace transform, conjugate kernel `distOrderConj a b`, and asymptotic regimes
  (including $b = 1$).
- Example 3.8 iterated distributed-order kernels `iterDistKernel n` and `thetaKernel n` ($n \ge 1$),
  exact Laplace transform, complete monotonicity, conjugate `thetaConj n`, and asymptotic regimes.

## Main declarations

- `Papers.arxiv_2101_07323.distOrderKernel`, `Papers.arxiv_2101_07323.distOrderConj`,
  `Papers.arxiv_2101_07323.ex_dist_order_pair`
- `Papers.arxiv_2101_07323.isCompletelyMonotoneOnIoi_iterDistKernel`,
  `Papers.arxiv_2101_07323.locallyIntegrableOn_iterDistKernel`,
  `Papers.arxiv_2101_07323.realLaplaceTransform_iterDistKernel`,
  `Papers.arxiv_2101_07323.realLaplaceTransform_thetaKernel`,
  `Papers.arxiv_2101_07323.thetaConj`, `Papers.arxiv_2101_07323.ex_theta_pair`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 3, Example 3.6 and Remark 3.7 (``, lines 324–335):
  `distOrderKernel`, `distOrderConj`, `ex_dist_order_pair`.
- Section 3, Example 3.8 (``, lines 340–398):
  `realLaplaceTransform_iterDistKernel`, `realLaplaceTransform_thetaKernel`, `thetaConj`,
  `ex_theta_pair`.

## Formalization Notes

None in this module; see `Papers/arxiv_2101_07323/ClassicalExamples.lean` and
`Papers/arxiv_2101_07323/README.md` (`## Formalization Notes`) for short-time variance
asymptotics in Examples 3.5 and 3.6.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Filter LaplaceTransform MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Common Continuity, Integrability, and Complete-Monotonicity Helpers -/

private lemma locallyIntegrableOn_of_continuousOn_integrableOn_exp {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_nn : ∀ t > 0, 0 ≤ g t)
    (hint : IntegrableOn (fun t ↦ Real.exp (-1 * t) * g t) (Ioi 0) volume) :
    LocallyIntegrableOn g (Ici 0) volume := fun x _ ↦ by
  refine ⟨Icc 0 (x + 1), (Ici_inter_Iic (a := (0 : ℝ)) (b := x + 1)).symm ▸
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))), ?_⟩
  refine IntegrableOn.congr_set_ae ?_ Ioc_ae_eq_Icc.symm
  refine ((hint.mono_set Ioc_subset_Ioi_self).const_mul (Real.exp (x + 1))).mono'
    ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn t ht.1), ← mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_left (hg_nn t ht.1) (Real.one_le_exp (by linarith [ht.2]))


private noncomputable def thetaIntegrand (t α : ℝ) : ℝ :=
  t ^ (α - 1) * (α / Real.Gamma (α + 1))

private lemma rlKernel_eq_thetaIntegrand {t α : ℝ} (hα : 0 ≤ α) :
    rlKernel α t = thetaIntegrand t α := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp [rlKernel_apply, thetaIntegrand]
  · rw [rlKernel_apply, thetaIntegrand, Real.Gamma_add_one hpos.ne']
    field_simp [hpos.ne', (Real.Gamma_pos_of_pos hpos).ne']

private lemma continuousOn_thetaIntegrand_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ thetaIntegrand p.1 p.2) (Ioi 0 ×ˢ Ici 0) := by
  have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (p.2 - 1)) (Ioi 0 ×ˢ Ici 0) :=
    ContinuousOn.rpow continuousOn_fst (continuousOn_snd.sub continuousOn_const)
      fun _ hp ↦ Or.inl hp.1.ne'
  have hgam : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma (p.2 + 1)) (Ioi 0 ×ˢ Ici 0) :=
    fun p hp ↦ ((Real.differentiableAt_Gamma fun m h ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hp2 : 0 ≤ p.2 := hp.2
      change p.2 + 1 = -↑m at h; linarith).continuousAt.comp
        (continuousAt_snd.add continuousAt_const)).continuousWithinAt
  exact hpow.mul (continuousOn_snd.div hgam fun p hp ↦
    (Real.Gamma_pos_of_pos (by have hp2 : 0 ≤ p.2 := hp.2; linarith)).ne')

private lemma continuousOn_intervalIntegral_fixed {F : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ ∫ α in a..b, F t α) (Ioi 0) := by
  intro t₀ (ht₀ : 0 < t₀)
  refine ContinuousAt.continuousWithinAt ?_
  have hsub : Icc (t₀ / 2) (2 * t₀) ×ˢ Icc a b ⊆ Ioi 0 ×ˢ Icc a b :=
    fun p hp ↦ ⟨lt_of_lt_of_le (half_pos ht₀) hp.1.1, hp.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hF.mono hsub)
  have hnhds : Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 t₀ := Ioo_mem_nhds (half_lt_self ht₀) (by linarith)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hnhds] with t ht
    have ht1 : t₀ / 2 < t := ht.1
    have hcont_t : ContinuousOn (F t) (Icc a b) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx ↦ ⟨mem_Ioi.mpr (by linarith), hx⟩
    exact (hcont_t.mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [hnhds] with t ht
    filter_upwards with α hα
    rw [uIoc_of_le hab] at hα
    exact hC (t, α) ⟨⟨ht.1.le, ht.2.le⟩, Ioc_subset_Icc_self hα⟩
  · filter_upwards with α hα
    rw [uIoc_of_le hab] at hα
    exact ((hF.comp (continuousOn_id.prodMk continuousOn_const)
      fun t (ht : t ∈ Ioi 0) ↦ ⟨ht, Ioc_subset_Icc_self hα⟩).continuousAt
        (isOpen_Ioi.mem_nhds ht₀))

private lemma continuousOn_intervalIntegral_prod {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, F p.1 y) (Ioi 0 ×ˢ Ici 0) := by
  intro ⟨t₀, x₀⟩ ⟨(ht₀ : 0 < t₀), (hx₀ : 0 ≤ x₀)⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K : Set (ℝ × ℝ) := Icc (t₀ / 2) (2 * t₀) ×ˢ Icc 0 (x₀ + 1)
  have hK_sub : K ⊆ Ioi 0 ×ˢ Ici 0 := fun p hp ↦ ⟨lt_of_lt_of_le (half_pos ht₀) hp.1.1, hp.2.1⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hF.mono hK_sub)
  have hM0 : 0 ≤ M := (norm_nonneg (F t₀ x₀)).trans (hM (t₀, x₀)
    ⟨⟨by linarith, by linarith⟩, ⟨hx₀, by linarith⟩⟩)
  have ht_cont : ContinuousAt (fun t ↦ ∫ y in (0 : ℝ)..x₀, F t y) t₀ :=
    (continuousOn_intervalIntegral_fixed hx₀
      (hF.mono fun p hp ↦ ⟨hp.1, hp.2.1⟩)).continuousAt (isOpen_Ioi.mem_nhds ht₀)
  rcases Metric.continuousAt_iff.mp ht_cont (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hball₁⟩
  refine ⟨min (min δ₁ (t₀ / 2)) (min (1 : ℝ) (ε / (2 * (M + 1)))),
    lt_min (lt_min hδ₁ (half_pos ht₀)) (lt_min one_pos (by positivity)), ?_⟩
  rintro ⟨t, x⟩ ⟨(ht_pos : 0 < t), (hx_nn : 0 ≤ x)⟩ hdist
  have ht_dist : dist t t₀ < min δ₁ (t₀ / 2) :=
    (le_max_left (dist t t₀) (dist x x₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hx_dist : dist x x₀ < min (1 : ℝ) (ε / (2 * (M + 1))) :=
    (le_max_right (dist t t₀) (dist x x₀)).trans_lt (hdist.trans_le (min_le_right _ _))
  have ht_mem : t ∈ Icc (t₀ / 2) (2 * t₀) := by
    rw [Real.dist_eq] at ht_dist
    rcases abs_lt.mp (ht_dist.trans_le (min_le_right _ _)) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ Icc (0 : ℝ) (x₀ + 1) := by
    rw [Real.dist_eq] at hx_dist
    exact ⟨hx_nn, by linarith [(abs_lt.mp (hx_dist.trans_le (min_le_left _ _))).2]⟩
  have hcont_t : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → ContinuousOn (F t) (uIcc u v) :=
    fun {u v} hu hv ↦ hF.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
      ⟨mem_Ioi.mpr ht_pos,
        mem_Ici.mpr (show 0 ≤ y by rcases Set.mem_uIcc.mp hy with h | h <;> linarith [h.1])⟩
  have hsplit : ∫ y in (0 : ℝ)..x, F t y =
      (∫ y in (0 : ℝ)..x₀, F t y) + ∫ y in x₀..x, F t y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_t le_rfl hx₀).intervalIntegrable
      (hcont_t hx₀ hx_nn).intervalIntegrable).symm
  have h1 : ‖(∫ y in (0 : ℝ)..x₀, F t y) - ∫ y in (0 : ℝ)..x₀, F t₀ y‖ < ε / 2 := by
    rw [Real.norm_eq_abs]
    exact (Real.dist_eq _ _ ▸
      hball₁ (lt_of_lt_of_le (Real.dist_eq _ _ ▸ ht_dist) (min_le_left _ _)))
  have htail_bd : ∀ y ∈ uIoc x₀ x, ‖F t y‖ ≤ M := fun y hy ↦ by
    have hy_mem : y ∈ Icc (0 : ℝ) (x₀ + 1) := by
      rcases Set.mem_uIcc.mp (uIoc_subset_uIcc hy) with h | h
      · exact ⟨hx₀.trans h.1, h.2.trans hx_mem.2⟩
      · exact ⟨hx_nn.trans h.1, h.2.trans (by linarith)⟩
    exact hM (t, y) ⟨ht_mem, hy_mem⟩
  have h2 : ‖∫ y in x₀..x, F t y‖ ≤ M * |x - x₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const htail_bd
  have hx_lt : |x - x₀| < ε / (2 * (M + 1)) := by
    simpa only [Real.dist_eq] using hx_dist.trans_le (min_le_right _ _)
  have h2' : ‖∫ y in x₀..x, F t y‖ < ε / 2 := by
    have hM_lt : M * |x - x₀| < ε / 2 := by
      rcases eq_or_lt_of_le hM0 with rfl | hM_pos
      · simpa using half_pos hε
      · calc M * |x - x₀|
          _ < M * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hx_lt hM_pos
          _ = (M / (M + 1)) * (ε / 2) := by field_simp
          _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith))
              (half_pos hε)
          _ = ε / 2 := one_mul _
    exact h2.trans_lt hM_lt
  rw [Real.dist_eq]
  change ‖(∫ y in (0 : ℝ)..x, F t y) - ∫ y in (0 : ℝ)..x₀, F t₀ y‖ < ε
  rw [hsplit, add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma intervalIntegrable_fwdDiffList {F : ℝ → ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hF_cont : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Icc a b)) :
    ∀ (l : List ℝ), (∀ h ∈ l, 0 ≤ h) → ∀ s ≥ 0,
      IntervalIntegrable (fun α ↦ TauCeti.fwdDiffList l (fun u ↦ F (u + ε) α) s) volume a b
  | [], _, s, hs => by
    simp only [TauCeti.fwdDiffList_nil]
    have hs_ge : 0 ≤ s := hs
    exact ContinuousOn.intervalIntegrable <|
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx ↦ ⟨mem_Ioi.mpr (by linarith), uIcc_of_le hab ▸ hx⟩
  | h :: l, hl, s, hs => by
    have hh : 0 ≤ h := hl h (by simp)
    have hrest : ∀ k ∈ l, 0 ≤ k := fun k hk ↦ hl k (List.mem_cons_of_mem h hk)
    simp only [TauCeti.fwdDiffList_cons, fwdDiff]
    exact (intervalIntegrable_fwdDiffList hab hε hF_cont l hrest (s + h) (by linarith)).sub
      (intervalIntegrable_fwdDiffList hab hε hF_cont l hrest s hs)

private lemma fwdDiffList_intervalIntegral {F : ℝ → ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hF_cont : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Icc a b)) :
    ∀ (l : List ℝ), (∀ h ∈ l, 0 ≤ h) → ∀ s ≥ 0,
      TauCeti.fwdDiffList l (fun t ↦ ∫ α in a..b, F (t + ε) α) s =
        ∫ α in a..b, TauCeti.fwdDiffList l (fun u ↦ F (u + ε) α) s
  | [], _, _, _ => by simp [TauCeti.fwdDiffList_nil]
  | h :: l, hl, s, hs => by
    have hh : 0 ≤ h := hl h (by simp)
    have hrest : ∀ k ∈ l, 0 ≤ k := fun k hk ↦ hl k (List.mem_cons_of_mem h hk)
    simp only [TauCeti.fwdDiffList_cons, fwdDiff]
    rw [fwdDiffList_intervalIntegral hab hε hF_cont l hrest (s + h) (by linarith),
      fwdDiffList_intervalIntegral hab hε hF_cont l hrest s hs,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_fwdDiffList hab hε hF_cont l hrest (s + h) (by linarith))
        (intervalIntegrable_fwdDiffList hab hε hF_cont l hrest s hs)]

private lemma isCompletelyMonotoneOnIoi_intervalIntegral {F : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF_cont : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Icc a b))
    (hF_cm : ∀ α ∈ Icc a b, TauCeti.IsCompletelyMonotoneOnIoi (fun t ↦ F t α)) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun t ↦ ∫ α in a..b, F t α) := by
  refine TauCeti.isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun ε hε ↦ ?_
  let g : ℝ → ℝ := fun t ↦ ∫ α in a..b, F (t + ε) α
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    have hsub : Icc (ε / 2) (2 * ε) ×ˢ Icc a b ⊆ Ioi 0 ×ˢ Icc a b :=
      fun p hp ↦ ⟨lt_of_lt_of_le (half_pos hε) hp.1.1, hp.2⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hF_cont.mono hsub)
    have hnhds : Ioo (-ε / 2) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
    refine (intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
      intervalIntegrable_const ?_).continuousWithinAt
    · filter_upwards [hnhds] with t ht
      have ht1 : -ε / 2 < t := ht.1
      have hct : ContinuousOn (fun α ↦ F (t + ε) α) (Icc a b) :=
        hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx ↦ ⟨mem_Ioi.mpr (by linarith), hx⟩
      exact (hct.mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [hnhds] with t ht
      have ht1 : -ε / 2 < t := ht.1
      have ht2 : t < ε := ht.2
      filter_upwards with α hα
      rw [uIoc_of_le hab] at hα
      exact hC (t + ε, α) ⟨⟨by linarith, by linarith⟩, Ioc_subset_Icc_self hα⟩
    · filter_upwards with α hα
      rw [uIoc_of_le hab] at hα
      have hc : ContinuousAt (fun u ↦ F u α) ((0 : ℝ) + ε) :=
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun u (hu : u ∈ Ioi 0) ↦ ⟨hu, Ioc_subset_Icc_self hα⟩).continuousAt
          (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith)))
      exact (hc.comp_of_eq (continuousAt_id.add continuousAt_const) rfl :
        ContinuousAt (fun t : ℝ ↦ F (t + ε) α) 0)
  have hg_diff : TauCeti.IsDifferenceCompletelyMonotone g := by
    rw [TauCeti.isDifferenceCompletelyMonotone_iff]
    intro l hl t ht
    rw [fwdDiffList_intervalIntegral hab hε hF_cont l hl t ht,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_nonneg hab fun α hα ↦ ?_
    exact (TauCeti.isDifferenceCompletelyMonotone_iff.mp
      ((hF_cm α hα).isCompletelyMonotone_comp_add_const hε).isDifferenceCompletelyMonotone)
      l hl t ht
  exact (hg_diff.isContinuousCompletelyMonotoneOnIoi hg_cont).isCompletelyMonotoneOnIoi

private lemma not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop {f : ℝ → ℝ}
    (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hlim : Tendsto (fun t ↦ realLaplaceTransform f t⁻¹) atTop atTop) :
    ¬ IntegrableOn f (Ioi 0) volume := fun hf_int ↦ by
  have hle : ∀ t > 0, realLaplaceTransform f t⁻¹ ≤ ∫ u in Ioi 0, f u := fun t ht ↦ by
    have h1 (u : ℝ) (hu : 0 < u) : Real.exp (-t⁻¹ * u) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr ht).le) hu.le)
    have hbdd : IntegrableOn (fun u ↦ Real.exp (-t⁻¹ * u) * f u) (Ioi 0) volume :=
      hf_int.bdd_mul (c := 1)
        ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h1 u hu)
    rw [realLaplaceTransform_def]
    exact setIntegral_mono_on hbdd hf_int measurableSet_Ioi fun u hu ↦
      mul_le_of_le_one_left (hf_nn u hu) (h1 u hu)
  obtain ⟨t, ht1, htC⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually_gt_atTop (∫ u in Ioi 0, f u))).exists
  linarith [hle t ht1]


private lemma s_mul_rpow_sub_one {s r : ℝ} (hs : 0 < s) : s * s ^ (r - 1) = s ^ r := by
  conv_lhs => lhs; rw [← Real.rpow_one s]
  rw [← Real.rpow_add hs, add_sub_cancel]

private lemma s_mul_rpow_neg {s x : ℝ} (hs : 0 < s) : s * s ^ (-x) = s ^ (1 - x) := by
  rw [show -x = (1 - x) - 1 by ring, s_mul_rpow_sub_one hs]

private lemma abs_neg_lt_rpow_of_ge {α c s : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (hs : max 1 ((c + 1) ^ α⁻¹) ≤ s) : |-c| < s ^ α := by
  have hpow : c + 1 ≤ s ^ α := calc
    c + 1 = ((c + 1) ^ α⁻¹) ^ α := by
          rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    _ ≤ s ^ α :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) ((le_max_right _ _).trans hs) hα.le
  rw [abs_neg, abs_of_nonneg hc]; linarith

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))


/-! ### 2. Example 3.6 & Remark 3.7: Distributed Order (``) -/

private lemma integrableOn_prod_thetaIntegrand_Ioc {a b s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * thetaIntegrand p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc a b))) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-s * p.1) * thetaIntegrand p.1 p.2
  have haesm :
      AEStronglyMeasurable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_thetaIntegrand_prod.mono fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioc a b) ↦
        ⟨hp.1, ha.trans hp.2.1.le⟩)).aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_Ioc)
  refine (integrable_prod_iff' haesm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    have hα0 : 0 < α := lt_of_le_of_lt ha hα.1
    exact (integrableOn_exp_neg_mul_rlKernel hα0 hs).congr_fun
      (fun _ _ ↦ by simp only [F, rlKernel_eq_thetaIntegrand hα0.le]) measurableSet_Ioi
  · have h_int : IntegrableOn (fun α : ℝ ↦ s ^ (-α)) (Ioc a b) volume :=
      ((Continuous.rpow continuous_const continuous_neg fun _ ↦
        Or.inl hs.ne').continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    refine h_int.congr_fun (fun α hα ↦ ?_) measurableSet_Ioc
    have hα0 : 0 < α := lt_of_le_of_lt ha hα.1
    have heq : ∫ t in Ioi 0, ‖F (t, α)‖ = realLaplaceTransform (rlKernel α) s := by
      rw [realLaplaceTransform_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [F]
      have hnn : 0 ≤ thetaIntegrand t α := mul_nonneg (Real.rpow_pos_of_pos ht _).le
        (div_nonneg hα0.le (Real.Gamma_pos_of_pos (by linarith)).le)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn),
        ← rlKernel_eq_thetaIntegrand hα0.le]
    rw [heq, realLaplaceTransform_rlKernel hα0 hs]

private lemma integrableOn_exp_neg_mul_intervalIntegral_rlKernel {a b s : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * ∫ α in a..b, rlKernel α t) (Ioi 0) volume := by
  refine (integrableOn_prod_thetaIntegrand_Ioc (b := b) ha hs).integral_prod_left.congr
    (ae_restrict_of_ae (Eventually.of_forall fun t ↦ ?_))
  dsimp only
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ by
    rw [rlKernel_eq_thetaIntegrand (ha.trans hα.1.le)]

private lemma realLaplaceTransform_intervalIntegral_rlKernel {a b s : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hs : 0 < s) :
    realLaplaceTransform (fun t ↦ ∫ α in a..b, rlKernel α t) s =
      if s = 1 then b - a else (s ^ (-a) - s ^ (-b)) / Real.log s := by
  have hprod := integrableOn_prod_thetaIntegrand_Ioc (b := b) ha hs
  have hLHS : realLaplaceTransform (fun t ↦ ∫ α in a..b, rlKernel α t) s =
      ∫ t in Ioi 0, ∫ α in Ioc a b, Real.exp (-s * t) * thetaIntegrand t α := by
    rw [realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ by
      rw [rlKernel_eq_thetaIntegrand (ha.trans hα.1.le)]
  have hfub : ∫ t in Ioi 0, ∫ α in Ioc a b, Real.exp (-s * t) * thetaIntegrand t α =
      ∫ α in Ioc a b, ∫ t in Ioi 0, Real.exp (-s * t) * thetaIntegrand t α := by
    rw [← MeasureTheory.integral_prod _ hprod, MeasureTheory.integral_prod_symm _ hprod]
  have hRHS : ∫ α in Ioc a b, ∫ t in Ioi 0, Real.exp (-s * t) * thetaIntegrand t α =
      ∫ α in a..b, s ^ (-α) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_
    have hα0 : 0 < α := lt_of_le_of_lt ha hα.1
    rw [show ∫ t in Ioi 0, Real.exp (-s * t) * thetaIntegrand t α =
        realLaplaceTransform (rlKernel α) s by
      rw [realLaplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [rlKernel_eq_thetaIntegrand hα0.le], realLaplaceTransform_rlKernel hα0 hs]
  rw [hLHS, hfub, hRHS]
  by_cases hs1 : s = 1
  · subst hs1; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
    have hlog : Real.log s ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hs hs1
    have hint : ∀ α ∈ uIcc a b,
        HasDerivAt (fun x : ℝ ↦ (-Real.log s)⁻¹ * Real.exp (-Real.log s * x)) (s ^ (-α)) α :=
      fun α _ ↦ by
        refine ((((hasDerivAt_id α).const_mul (-Real.log s)).exp).const_mul
          (-Real.log s)⁻¹).congr_deriv ?_
        dsimp only [id_eq]; field_simp [hlog]
        rw [Real.rpow_def_of_pos hs]; congr 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hint
        ((Continuous.rpow continuous_const continuous_neg fun _ ↦
          Or.inl hs.ne').intervalIntegrable a b),
      show Real.exp (-Real.log s * b) = s ^ (-b) by rw [Real.rpow_def_of_pos hs]; congr 1; ring,
      show Real.exp (-Real.log s * a) = s ^ (-a) by rw [Real.rpow_def_of_pos hs]; congr 1; ring]
    field_simp [hlog]; ring

/-- Distributed-order Riemann–Liouville kernel $k(t) = \int_a^b g_\alpha(t)\,\mathrm{d}\alpha$
from Example 3.6 (``). -/
def distOrderKernel (a b t : ℝ) : ℝ := ∫ α in a..b, rlKernel α t

theorem distOrderKernel_def (a b : ℝ) :
    distOrderKernel a b = fun t ↦ ∫ α in a..b, rlKernel α t := by rfl

@[simp, grind =]
theorem distOrderKernel_apply (a b t : ℝ) :
    distOrderKernel a b t = ∫ α in a..b, rlKernel α t := by rfl

private lemma distOrderKernel_eq_thetaIntegrand {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    distOrderKernel a b t = ∫ α in a..b, thetaIntegrand t α := by
  rw [distOrderKernel_apply]
  exact intervalIntegral.integral_congr fun α hα ↦ by
    rw [uIcc_of_le hab] at hα; exact rlKernel_eq_thetaIntegrand (ha.trans hα.1)

private lemma distOrderKernel_cm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (distOrderKernel a b) := by
  rw [show distOrderKernel a b = fun t ↦ ∫ α in a..b, thetaIntegrand t α from
    funext fun t ↦ distOrderKernel_eq_thetaIntegrand ha hab]
  refine isCompletelyMonotoneOnIoi_intervalIntegral hab
    (continuousOn_thetaIntegrand_prod.mono fun _ hp ↦ ⟨hp.1, ha.trans hp.2.1⟩) fun α hα ↦ ?_
  rcases (ha.trans hα.1).eq_or_lt with rfl | hpos
  · exact (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi.congr
      fun _ _ ↦ by simp [thetaIntegrand]
  · exact (isCompletelyMonotoneOnIoi_rlKernel hpos (hα.2.trans hb)).congr fun _ _ ↦
      (rlKernel_eq_thetaIntegrand hpos.le).symm

private lemma exists_distOrderConj {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ ℓ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi ℓ ∧
      LocallyIntegrableOn ℓ (Ici 0) volume ∧
      IsPCKernelPair (distOrderKernel a b) ℓ ∧
      ∀ s > 0, realLaplaceTransform ℓ s =
        if s = 1 then (b - a)⁻¹ else s ^ (b - 1) * Real.log s / (s ^ (b - a) - 1) := by
  have hk_cm := distOrderKernel_cm ha hab.le hb
  have hk_loc : LocallyIntegrableOn (distOrderKernel a b) (Ici 0) volume := by
    refine locallyIntegrableOn_of_continuousOn_integrableOn_exp ?_ ?_ (by
        simpa [distOrderKernel_def] using
          integrableOn_exp_neg_mul_intervalIntegral_rlKernel ha hab.le zero_lt_one)
    · rw [show distOrderKernel a b = fun t ↦ ∫ α in a..b, thetaIntegrand t α from
        funext fun t ↦ distOrderKernel_eq_thetaIntegrand ha hab.le]
      exact continuousOn_intervalIntegral_fixed hab.le
        (continuousOn_thetaIntegrand_prod.mono fun _ hp ↦ ⟨hp.1, ha.trans hp.2.1⟩)
    · intro t ht
      rw [distOrderKernel_eq_thetaIntegrand ha hab.le]
      exact intervalIntegral.integral_nonneg hab.le fun α hα ↦
        mul_nonneg (Real.rpow_pos_of_pos ht _).le
          (div_nonneg (ha.trans hα.1) (Real.Gamma_pos_of_pos (by linarith [ha.trans hα.1])).le)
  have hk_tend : Tendsto (fun s ↦ s * realLaplaceTransform (distOrderKernel a b) s)
      atTop atTop := by
    have hlim_rpow : Tendsto (fun s : ℝ ↦ s ^ (1 - a) / Real.log s) atTop atTop := by
      exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
        ⟨(isLittleO_log_rpow_atTop (by linarith : 0 < 1 - a)).tendsto_div_nhds_zero,
          (eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦
            div_pos (Real.log_pos hs) (Real.rpow_pos_of_pos (zero_lt_one.trans hs) _)⟩)).congr
        fun _ ↦ inv_div _ _
    have hfac : Tendsto (fun s : ℝ ↦ 1 - s ^ (-(b - a))) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_rpow_neg_atTop (sub_pos.mpr hab))
    refine (hlim_rpow.atTop_mul_pos zero_lt_one hfac).congr'
      ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
    have hs0 : 0 < s := zero_lt_one.trans hs
    dsimp only
    rw [distOrderKernel_def, realLaplaceTransform_intervalIntegral_rlKernel ha hab.le hs0,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hs.ne'), mul_div_assoc', div_mul_eq_mul_div]
    congr 1
    rw [mul_sub, mul_one, ← Real.rpow_add hs0, show 1 - a + -(b - a) = 1 - b by ring, mul_sub,
      s_mul_rpow_neg hs0, s_mul_rpow_neg hs0]
  obtain ⟨ℓ, hcm, hloc, hpc, hlap⟩ :=
    exists_cm_pcKernelPair_of_tendsto_mul_laplace_atTop hk_cm hk_loc hk_tend
  refine ⟨ℓ, hcm, hloc, hpc, fun s hs ↦ ?_⟩
  rw [hlap s hs, distOrderKernel_def, realLaplaceTransform_intervalIntegral_rlKernel ha hab.le hs]
  by_cases hs1 : s = 1
  · subst hs1; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
    have hpow_ne : s ^ (b - a) - 1 ≠ 0 := by
      rcases lt_or_gt_of_ne hs1 with hlt | hgt
      · exact (sub_neg.mpr (Real.rpow_lt_one hs.le hlt (sub_pos.mpr hab))).ne
      · exact (sub_pos.mpr (Real.one_lt_rpow hgt (sub_pos.mpr hab))).ne'
    have hmul_b : s ^ (b - 1) * (s * (s ^ (-a) - s ^ (-b))) = s ^ (b - a) - 1 := by
      rw [mul_sub, s_mul_rpow_neg hs, s_mul_rpow_neg hs, mul_sub, ← Real.rpow_add hs,
        ← Real.rpow_add hs, show b - 1 + (1 - a) = b - a by ring,
        show b - 1 + (1 - b) = 0 by ring, Real.rpow_zero]
    have hden_ne : s * (s ^ (-a) - s ^ (-b)) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hmul_b; exact hpow_ne hmul_b.symm
    rw [one_div, mul_div_assoc', inv_div, div_eq_div_iff hden_ne hpow_ne]
    linear_combination -Real.log s * hmul_b

/-- Canonical completely monotone conjugate kernel $\ell$ paired with `distOrderKernel a b`
from Example 3.6 (``) for $0 \le a < b \le 1$. -/
def distOrderConj (a b : ℝ) : ℝ → ℝ :=
  if h : 0 ≤ a ∧ a < b ∧ b ≤ 1 then Classical.choose (exists_distOrderConj h.1 h.2.1 h.2.2) else 0

private lemma distOrderConj_spec {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (distOrderConj a b) ∧
      LocallyIntegrableOn (distOrderConj a b) (Ici 0) volume ∧
      IsPCKernelPair (distOrderKernel a b) (distOrderConj a b) ∧
      ∀ s > 0, realLaplaceTransform (distOrderConj a b) s =
        if s = 1 then (b - a)⁻¹ else s ^ (b - 1) * Real.log s / (s ^ (b - a) - 1) := by
  rw [distOrderConj, dite_eq_left ⟨ha, hab, hb⟩]
  exact Classical.choose_spec (exists_distOrderConj ha hab hb)

/-- Example 3.6 & Remark 3.7 (``): for $0 \le a < b \le 1$,
`distOrderKernel a b` and `distOrderConj a b` form a completely monotone $(\mathcal{PC})$ pair
with exact Laplace transforms, asymptotic regimes, regular variation indices $a - 1$ and $1 - b$,
and $\ell \notin L^1(0, \infty)$ (including at $b = 1$). -/
theorem ex_dist_order_pair {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (distOrderKernel a b) ∧
      TauCeti.IsCompletelyMonotoneOnIoi (distOrderConj a b) ∧
      LocallyIntegrableOn (distOrderKernel a b) (Ici 0) volume ∧
      LocallyIntegrableOn (distOrderConj a b) (Ici 0) volume ∧
      IsPCKernelPair (distOrderKernel a b) (distOrderConj a b) ∧
      (∀ s > 0, realLaplaceTransform (distOrderKernel a b) s =
        if s = 1 then b - a else (s ^ (-a) - s ^ (-b)) / Real.log s) ∧
      (∀ s > 0, realLaplaceTransform (distOrderConj a b) s =
        if s = 1 then (b - a)⁻¹ else s ^ (b - 1) * Real.log s / (s ^ (b - a) - 1)) ∧
      (realLaplaceTransform (distOrderConj a b) ~[atTop] fun s ↦ s ^ (a - 1) * Real.log s) ∧
      ((fun t ↦ realLaplaceTransform (distOrderConj a b) t⁻¹) ~[𝓝[>] 0]
        fun t ↦ t ^ (1 - a) * Real.log t⁻¹) ∧
      ((fun t ↦ realLaplaceTransform (distOrderConj a b) t⁻¹) ~[atTop]
        fun t ↦ t ^ (1 - b) * Real.log t) ∧
      IsRegularlyVarying (realLaplaceTransform (distOrderConj a b)) (a - 1) ∧
      IsRegularlyVarying (fun t ↦ realLaplaceTransform (distOrderConj a b) t⁻¹) (1 - b) ∧
      ¬ IntegrableOn (distOrderConj a b) (Ioi 0) volume := by
  obtain ⟨hℓ_cm, hℓ_loc, hpc, hℓ_lap⟩ := distOrderConj_spec ha hab hb
  have hasymp_s :
      realLaplaceTransform (distOrderConj a b) ~[atTop] fun s ↦ s ^ (a - 1) * Real.log s := by
    refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦
      (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hs) _)
        (Real.log_pos hs)).ne')).mpr ?_
    have hlim : Tendsto (fun s : ℝ ↦ (1 - s ^ (-(b - a)))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (tendsto_rpow_neg_atTop (sub_pos.mpr hab))).inv₀
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
    refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
    have hs0 : 0 < s := zero_lt_one.trans hs
    have h1 : s ^ (b - a) * (1 - s ^ (-(b - a))) = s ^ (b - a) - 1 := by
      rw [mul_sub, mul_one, ← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
    rw [Pi.div_apply, hℓ_lap s hs0, ite_eq_right_iff.mpr (fun h ↦ absurd h hs.ne'), div_div,
      div_mul_eq_div_div_swap, mul_div_mul_right _ _ (Real.log_pos hs).ne',
      show s ^ (b - 1) / s ^ (a - 1) = s ^ (b - a) by rw [← Real.rpow_sub hs0]; congr 1; ring,
      ← h1, div_mul_cancel_left₀ (Real.rpow_pos_of_pos hs0 _).ne']
  have hasymp_zero :
      (fun t ↦ realLaplaceTransform (distOrderConj a b) t⁻¹) ~[𝓝[>] 0]
        fun t ↦ t ^ (1 - a) * Real.log t⁻¹ :=
    (hasymp_s.comp_tendsto tendsto_inv_nhdsGT_zero).congr_right
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        simp only [Function.comp_apply, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub])
  have hasymp_top :
      (fun t ↦ realLaplaceTransform (distOrderConj a b) t⁻¹) ~[atTop]
        fun t ↦ t ^ (1 - b) * Real.log t := by
    refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦
      (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _)
        (Real.log_pos ht)).ne')).mpr ?_
    have hlim : Tendsto (fun t : ℝ ↦ (1 - t ^ (a - b))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr
        fun _ ↦ by simp only [neg_sub])).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
    have hpow_lt : t ^ (a - b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht (by linarith)
    rw [Pi.div_apply, hℓ_lap t⁻¹ (inv_pos.mpr ht0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hinv_lt.ne), Real.inv_rpow ht0.le,
      Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_neg ht0.le, neg_sub, Real.log_inv,
      show -(b - a) = a - b by ring]
    field_simp [(Real.log_pos ht).ne', (sub_neg.mpr hpow_lt).ne, (sub_pos.mpr hpow_lt).ne',
      (Real.rpow_pos_of_pos ht0 (1 - b)).ne']
    ring
  have hnot_int : ¬ IntegrableOn (distOrderConj a b) (Ioi 0) volume := by
    have hlim_log : Tendsto (fun t : ℝ ↦ t ^ (1 - b) * Real.log t) atTop atTop :=
      tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        le_mul_of_one_le_left (Real.log_nonneg ht) (Real.one_le_rpow ht (by linarith)))
        Real.tendsto_log_atTop
    exact not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop (fun _ ht ↦ hℓ_cm.nonneg ht)
      (hasymp_top.symm.tendsto_atTop hlim_log)
  have hk_lap : ∀ s > 0, realLaplaceTransform (distOrderKernel a b) s =
      if s = 1 then b - a else (s ^ (-a) - s ^ (-b)) / Real.log s := fun s hs ↦ by
    rw [distOrderKernel_def]; exact realLaplaceTransform_intervalIntegral_rlKernel ha hab.le hs
  exact ⟨distOrderKernel_cm ha hab.le hb, hℓ_cm, hpc.locIntegrable_left, hℓ_loc, hpc,
    hk_lap, hℓ_lap, hasymp_s, hasymp_zero, hasymp_top,
    (isSlowlyVarying_log.rpow_mul (a - 1)).of_isEquivalent hasymp_s,
    (isSlowlyVarying_log.rpow_mul (1 - b)).of_isEquivalent hasymp_top, hnot_int⟩


/-! ### 3. Example 3.8: Iterated Distributed-Order Kernels (``) -/

private lemma integrableOn_prod_iterDistKernel {m : ℕ} {s x : ℝ} (hx : 0 ≤ x)
    (hnn : ∀ {t y : ℝ}, 0 < t → 0 ≤ y → 0 ≤ iterDistKernel (m + 1) t y)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ iterDistKernel (m + 1) p.1 p.2) (Ioi 0 ×ˢ Ici 0))
    (hmono : ∀ {t y z : ℝ}, 0 < t → 0 ≤ y → y ≤ z →
      iterDistKernel (m + 1) t y ≤ iterDistKernel (m + 1) t z)
    (hint : ∀ {y : ℝ}, 0 ≤ y →
      IntegrableOn (fun t ↦ Real.exp (-s * t) * iterDistKernel (m + 1) t y) (Ioi 0) volume) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * iterDistKernel (m + 1) p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 x))) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-s * p.1) * iterDistKernel (m + 1) p.1 p.2
  have haesm :
      AEStronglyMeasurable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 x))) := by
    rw [Measure.prod_restrict]
    exact ((Continuous.continuousOn (by fun_prop)).mul (hcont.mono fun _
      (hp : _ ∈ Ioi 0 ×ˢ Ioc 0 x) ↦ ⟨hp.1, hp.2.1.le⟩)).aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_Ioc)
  refine (integrable_prod_iff' haesm).mpr
    ⟨ae_restrict_of_forall_mem measurableSet_Ioc fun _ hy ↦ hint hy.1.le, ?_⟩
  refine (integrableOn_const (by simp [Real.volume_Ioc]) : IntegrableOn
      (fun _ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * iterDistKernel (m + 1) t x)
      (Ioc 0 x) volume).mono' ((haesm.prod_swap).norm.integral_prod_right')
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _),
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnn ht hy.1.le))]
  exact setIntegral_mono_on (hint hy.1.le) (hint hx) measurableSet_Ioi fun t ht ↦
    mul_le_mul_of_nonneg_left (hmono ht hy.1.le hy.2) (Real.exp_pos _).le

private lemma iterDistKernel_props (m : ℕ) :
    (∀ {t x : ℝ}, 0 < t → 0 ≤ x → 0 ≤ iterDistKernel (m + 1) t x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iterDistKernel (m + 1) p.1 p.2) (Ioi 0 ×ˢ Ici 0) ∧
      (∀ {t y x : ℝ}, 0 < t → 0 ≤ y → y ≤ x →
        iterDistKernel (m + 1) t y ≤ iterDistKernel (m + 1) t x) ∧
      (∀ {s x : ℝ}, 0 < s → 0 ≤ x →
        IntegrableOn (fun t ↦ Real.exp (-s * t) * iterDistKernel (m + 1) t x) (Ioi 0) volume) := by
  induction m with
  | zero =>
    have h1 (t x : ℝ) (hx : 0 ≤ x) :
        iterDistKernel 1 t x = ∫ α in (0 : ℝ)..x, thetaIntegrand t α := by
      rw [iterDistKernel_one]
      exact intervalIntegral.integral_congr fun α hα ↦ by
        rw [uIcc_of_le hx] at hα; exact rlKernel_eq_thetaIntegrand hα.1
    refine ⟨fun {t x} ht hx ↦ ?_, ?_, fun {t y x} ht hy hyx ↦ ?_, fun {s x} hs hx ↦ ?_⟩
    · rw [h1 t x hx]
      exact intervalIntegral.integral_nonneg hx fun α hα ↦ mul_nonneg (Real.rpow_pos_of_pos ht _).le
        (div_nonneg hα.1 (Real.Gamma_pos_of_pos (by linarith [hα.1])).le)
    · exact (continuousOn_intervalIntegral_prod
        (F := thetaIntegrand) continuousOn_thetaIntegrand_prod).congr fun p hp ↦ h1 p.1 p.2 hp.2
    · have hc : ContinuousOn (thetaIntegrand t) (Ici 0) :=
        continuousOn_thetaIntegrand_prod.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hα ↦ ⟨ht, hα⟩
      have hi1 : IntervalIntegrable (thetaIntegrand t) volume 0 y :=
        (hc.mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hi2 : IntervalIntegrable (thetaIntegrand t) volume y x :=
        (hc.mono (by rw [uIcc_of_le hyx]; exact fun u hu ↦ hy.trans hu.1)).intervalIntegrable
      rw [h1 t y hy, h1 t x (hy.trans hyx),
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hyx fun α hα ↦
        mul_nonneg (Real.rpow_pos_of_pos ht _).le
          (div_nonneg (hy.trans hα.1) (Real.Gamma_pos_of_pos (by linarith [hy.trans hα.1])).le))
    · simpa [iterDistKernel_one] using
        integrableOn_exp_neg_mul_intervalIntegral_rlKernel le_rfl hx hs
  | succ m ih =>
    obtain ⟨ih_nn, ih_cont, ih_mono, ih_int⟩ := ih
    refine ⟨fun {t x} ht hx ↦ ?_, ?_, fun {t y x} ht hy hyx ↦ ?_, fun {s x} hs hx ↦ ?_⟩
    · rw [iterDistKernel_succ_succ]
      exact intervalIntegral.integral_nonneg hx fun y hy ↦ ih_nn ht hy.1
    · exact (continuousOn_intervalIntegral_prod
        (F := fun t y ↦ iterDistKernel (m + 1) t y) ih_cont).congr
          fun p _ ↦ iterDistKernel_succ_succ m p.1 p.2
    · have hc : ContinuousOn (fun y ↦ iterDistKernel (m + 1) t y) (Ici 0) :=
        ih_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨ht, hy⟩
      have hi1 : IntervalIntegrable (fun y ↦ iterDistKernel (m + 1) t y) volume 0 y :=
        (hc.mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun y ↦ iterDistKernel (m + 1) t y) volume y x :=
        (hc.mono (by rw [uIcc_of_le hyx]; exact fun u hu ↦ hy.trans hu.1)).intervalIntegrable
      rw [iterDistKernel_succ_succ, iterDistKernel_succ_succ,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg hyx fun u hu ↦ ih_nn ht (hy.trans hu.1))
    · refine (integrableOn_prod_iterDistKernel hx ih_nn ih_cont ih_mono
        (fun {_} hy ↦ ih_int hs hy)).integral_prod_left.congr
        (ae_restrict_of_ae (Eventually.of_forall fun t ↦ ?_))
      dsimp only
      rw [iterDistKernel_succ_succ, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hx]

/-- Complete monotonicity of $t \mapsto \Theta_n(t, x)$ on $(0, \infty)$ for $n \ge 1$ and
$0 \le x \le 1$. -/
theorem isCompletelyMonotoneOnIoi_iterDistKernel (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ 1) : TauCeti.IsCompletelyMonotoneOnIoi (fun t ↦ iterDistKernel n t x) := by
  induction n generalizing x with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · cases h1
      rw [show (fun t ↦ iterDistKernel 1 t x) = fun t ↦ ∫ α in (0 : ℝ)..x, thetaIntegrand t α from
        funext fun t ↦ by
          rw [iterDistKernel_one]
          exact intervalIntegral.integral_congr fun α hα ↦ by
            rw [uIcc_of_le hx₀] at hα; exact rlKernel_eq_thetaIntegrand hα.1]
      refine isCompletelyMonotoneOnIoi_intervalIntegral hx₀
        (continuousOn_thetaIntegrand_prod.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩) fun α hα ↦ ?_
      rcases hα.1.eq_or_lt with rfl | hpos
      · exact (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi.congr
          fun _ _ ↦ by simp [thetaIntegrand]
      · exact (isCompletelyMonotoneOnIoi_rlKernel hpos (hα.2.trans hx₁)).congr
          fun _ _ ↦ (rlKernel_eq_thetaIntegrand hpos.le).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.le_of_lt_succ hgt))
      rw [show (fun t ↦ iterDistKernel (k + 2) t x) =
          fun t ↦ ∫ y in (0 : ℝ)..x, iterDistKernel (k + 1) t y from
        funext fun t ↦ iterDistKernel_succ_succ k t x]
      exact isCompletelyMonotoneOnIoi_intervalIntegral hx₀
        ((iterDistKernel_props k).2.1.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
        fun y hy ↦ ih (Nat.le_of_lt_succ hgt) hy.1 (hy.2.trans hx₁)

/-- Local integrability of $t \mapsto \Theta_n(t, x)$ on $[0, \infty)$ for $n \ge 1$ and
$x \ge 0$. -/
theorem locallyIntegrableOn_iterDistKernel (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    LocallyIntegrableOn (fun t ↦ iterDistKernel n t x) (Ici 0) volume := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hnn, hcont, -, hint⟩ := iterDistKernel_props m
  exact locallyIntegrableOn_of_continuousOn_integrableOn_exp
    (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hx⟩)
    (fun _ ht ↦ hnn ht hx) (hint zero_lt_one hx)

private noncomputable def iterDistLaplaceAlt (n : ℕ) (s x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n / Real.log s ^ n * Real.exp (-Real.log s * x) +
    ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * x ^ (n - 1 - k) / (((n - 1 - k).factorial : ℝ) * Real.log s ^ (k + 1))

private lemma hasDerivAt_iterDistLaplaceAlt (m : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) (y : ℝ) :
    HasDerivAt (fun u ↦ iterDistLaplaceAlt (m + 2) s u) (iterDistLaplaceAlt (m + 1) s y) y := by
  have hlog : Real.log s ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hs hs1
  have h_exp : HasDerivAt (fun u ↦ (-1 : ℝ) ^ (m + 2) / Real.log s ^ (m + 2) *
      Real.exp (-Real.log s * u))
      ((-1 : ℝ) ^ (m + 1) / Real.log s ^ (m + 1) * Real.exp (-Real.log s * y)) y := by
    refine ((((hasDerivAt_id y).const_mul (-Real.log s)).exp).const_mul
      ((-1 : ℝ) ^ (m + 2) / Real.log s ^ (m + 2))).congr_deriv ?_
    rw [pow_succ (-1 : ℝ) (m + 1), pow_succ (Real.log s) (m + 1)]
    dsimp only [id_eq]; field_simp [hlog]
  have hterm : ∀ k ∈ Finset.range (m + 2),
      HasDerivAt (fun u ↦ (-1 : ℝ) ^ k * u ^ (m + 2 - 1 - k) /
          (((m + 2 - 1 - k).factorial : ℝ) * Real.log s ^ (k + 1)))
        (if k < m + 1 then (-1 : ℝ) ^ k * y ^ (m - k) /
          (((m - k).factorial : ℝ) * Real.log s ^ (k + 1)) else 0) y := fun k hk ↦ by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with hlt | rfl
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), show m + 2 - 1 - k = m - k + 1 by omega]
      refine (((hasDerivAt_pow (m - k + 1) y).const_mul ((-1 : ℝ) ^ k)).div_const
        (((m - k + 1).factorial : ℝ) * Real.log s ^ (k + 1))).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp [(by positivity : ((m - k : ℕ) : ℝ) + 1 ≠ 0),
        (by positivity : ((m - k).factorial : ℝ) ≠ 0), pow_ne_zero (k + 1) hlog]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
        show m + 2 - 1 - (m + 1) = 0 by omega]
      have hconst : (fun u : ℝ ↦ (-1 : ℝ) ^ (m + 1) * u ^ 0 /
          (((0 : ℕ).factorial : ℝ) * Real.log s ^ (m + 1 + 1))) =
          fun _ ↦ (-1 : ℝ) ^ (m + 1) / Real.log s ^ (m + 2) := funext fun _ ↦ by simp
      rw [hconst]; exact hasDerivAt_const y _
  refine h_exp.add ((HasDerivAt.fun_sum hterm).congr_deriv ?_)
  rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk) h),
    show m + 1 - 1 - k = m - k by omega]

private lemma realLaplaceTransform_iterDistKernel_alt (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    realLaplaceTransform (fun t ↦ iterDistKernel n t x) s = iterDistLaplaceAlt n s x := by
  induction n generalizing x with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · cases h1
      have hL := realLaplaceTransform_intervalIntegral_rlKernel le_rfl hx hs
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1), neg_zero, Real.rpow_zero] at hL
      rw [show (fun t ↦ iterDistKernel 1 t x) = fun t ↦ ∫ α in (0 : ℝ)..x, rlKernel α t from
          funext fun t ↦ iterDistKernel_one t x, hL, iterDistLaplaceAlt]
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul, mul_one,
        pow_one, Nat.factorial_zero, Nat.cast_one]
      rw [show Real.exp (-Real.log s * x) = s ^ (-x) by
        rw [Real.rpow_def_of_pos hs]; congr 1; ring]
      field_simp [Real.log_ne_zero_of_pos_of_ne_one hs hs1]; ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.le_of_lt_succ hgt))
      obtain ⟨hnn, hcont, hmono, hint⟩ := iterDistKernel_props k
      have hprod := integrableOn_prod_iterDistKernel hx hnn hcont hmono (fun {_} hy ↦ hint hs hy)
      have hfub : realLaplaceTransform (fun t ↦ iterDistKernel (k + 2) t x) s =
          ∫ y in (0 : ℝ)..x, realLaplaceTransform (fun t ↦ iterDistKernel (k + 1) t y) s := by
        rw [realLaplaceTransform_def, intervalIntegral.integral_of_le hx]
        have h1 : (∫ t in Ioi 0, Real.exp (-s * t) * iterDistKernel (k + 2) t x) =
            ∫ t in Ioi 0, ∫ y in Ioc 0 x, Real.exp (-s * t) * iterDistKernel (k + 1) t y :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [iterDistKernel_succ_succ, ← intervalIntegral.integral_const_mul,
              intervalIntegral.integral_of_le hx]
        rw [h1, ← MeasureTheory.integral_prod _ hprod, MeasureTheory.integral_prod_symm _ hprod]
        exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ (realLaplaceTransform_def _ s).symm
      have hcongr : ∫ y in (0 : ℝ)..x, realLaplaceTransform (fun t ↦ iterDistKernel (k + 1) t y) s =
          ∫ y in (0 : ℝ)..x, iterDistLaplaceAlt (k + 1) s y :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le hx] at hy; exact ih (Nat.le_of_lt_succ hgt) hy.1
      have hcont_alt : Continuous (fun y ↦ iterDistLaplaceAlt (k + 1) s y) := by
        refine (continuous_const.mul (by fun_prop)).add ?_
        induction Finset.range (k + 1) using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a t ha ih_t =>
          simp_rw [Finset.sum_insert ha]
          exact ((continuous_const.mul (continuous_pow _)).div_const _).add ih_t
      have hzero : iterDistLaplaceAlt (k + 2) s 0 = 0 := by
        have hk0 : k + 2 - 1 - (k + 1) = 0 := by omega
        dsimp only [iterDistLaplaceAlt]
        rw [mul_zero, Real.exp_zero, mul_one, Finset.sum_range_succ,
          Finset.sum_eq_zero fun j hj ↦ by
            rw [zero_pow (by simp only [Finset.mem_range] at hj; omega)]; simp,
          zero_add, hk0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul,
          pow_succ (-1 : ℝ) (k + 1)]
        ring
      rw [hfub, hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_iterDistLaplaceAlt k hs hs1 y) (hcont_alt.intervalIntegrable 0 x),
        hzero, sub_zero]

/-- Exact Laplace transform of the iterated distributed-order kernel $\Theta_n(t, x)$ for
$n \ge 2$, $x \ge 0$, $s > 0$, $s \ne 1$. -/
theorem realLaplaceTransform_iterDistKernel (n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    realLaplaceTransform (fun t ↦ iterDistKernel n t x) s =
      (s ^ (-x) / Real.log s ^ n) * ((-1 : ℝ) ^ n + s ^ x * ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * x ^ (n - 1 - k) * Real.log s ^ (n - 1 - k) /
          ((n - 1 - k).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [realLaplaceTransform_iterDistKernel_alt (m + 1) (by omega) hx hs hs1]
  have hlog : Real.log s ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hs hs1
  have hexp : Real.exp (-Real.log s * x) = s ^ (-x) := by
    rw [Real.rpow_def_of_pos hs]; congr 1; ring
  have hmul : s ^ (-x) / Real.log s ^ (m + 1) * s ^ x = (Real.log s ^ (m + 1))⁻¹ := by
    rw [div_mul_eq_mul_div, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_div]
  dsimp only [iterDistLaplaceAlt]
  rw [mul_add, ← mul_assoc (s ^ (-x) / Real.log s ^ (m + 1)), hmul, Finset.mul_sum, hexp]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : Real.log s ^ (m + 1) = Real.log s ^ (m - k) * Real.log s ^ (k + 1) := by
      rw [← pow_add, show m - k + (k + 1) = m + 1 by omega]
    rw [show m + 1 - 1 - k = m - k by omega, hpow]
    field_simp [(by positivity : ((m - k).factorial : ℝ) ≠ 0), pow_ne_zero (m - k) hlog,
      pow_ne_zero (k + 1) hlog]

/-- Exact Laplace transform of $\theta_n(t) = \Theta_n(t, 1)$ for $n \ge 2$, $s > 0$, $s \ne 1$. -/
theorem realLaplaceTransform_thetaKernel (n : ℕ) (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    realLaplaceTransform (thetaKernel n) s =
      (s⁻¹ / Real.log s ^ n) * ((-1 : ℝ) ^ n + s * ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * Real.log s ^ (n - 1 - k) / ((n - 1 - k).factorial : ℝ)) := by
  simpa [thetaKernel_def, Real.rpow_neg_one] using
    realLaplaceTransform_iterDistKernel n hn zero_le_one hs hs1

private noncomputable def thetaQ (r : ℕ) (s : ℝ) : ℝ :=
  (-1 : ℝ) ^ (r + 2) / (s * Real.log s ^ (r + 1)) + ((r + 1).factorial : ℝ)⁻¹ +
    ∑ k ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ (k + 1) / (((r - k).factorial : ℝ) * Real.log s ^ (k + 1))

private lemma mul_laplace_thetaKernel_eq (r : ℕ) {s : ℝ} (hs1 : 1 < s) :
    s * realLaplaceTransform (thetaKernel (r + 2)) s = (s / Real.log s) * thetaQ r s := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hlog : Real.log s ≠ 0 := (Real.log_pos hs1).ne'
  rw [realLaplaceTransform_thetaKernel (r + 2) (by omega) hs0 hs1.ne']
  have hrew : ∑ k ∈ Finset.range (r + 2), (-1 : ℝ) ^ k * Real.log s ^ (r + 2 - 1 - k) /
      ((r + 2 - 1 - k).factorial : ℝ) = ∑ k ∈ Finset.range (r + 2),
      (-1 : ℝ) ^ k * Real.log s ^ (r + 1 - k) / ((r + 1 - k).factorial : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [show r + 2 - 1 - k = r + 1 - k by omega]
  have hsum : (∑ k ∈ Finset.range (r + 2),
      (-1 : ℝ) ^ k * Real.log s ^ (r + 1 - k) / ((r + 1 - k).factorial : ℝ)) /
      Real.log s ^ (r + 1) =
      ((r + 1).factorial : ℝ)⁻¹ + ∑ k ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (k + 1) / (((r - k).factorial : ℝ) * Real.log s ^ (k + 1)) := by
    rw [Finset.sum_range_succ', add_div, Finset.sum_div, add_comm]
    congr 1
    · simp only [pow_zero, one_mul, Nat.sub_zero, div_div_cancel_left₀ (pow_ne_zero _ hlog)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : Real.log s ^ (r + 1) = Real.log s ^ (r - k) * Real.log s ^ (k + 1) := by
        rw [← pow_add, show r - k + (k + 1) = r + 1 by omega]
      rw [show r + 1 - (k + 1) = r - k by omega, div_div, hpow]
      field_simp [(by positivity : ((r - k).factorial : ℝ) ≠ 0), pow_ne_zero (r - k) hlog,
        pow_ne_zero (k + 1) hlog]
  rw [hrew, thetaQ, add_assoc, ← hsum, pow_succ' (Real.log s) (r + 1)]
  field_simp [hs0.ne', hlog, pow_ne_zero (r + 1) hlog]

private lemma tendsto_thetaQ_atTop (r : ℕ) :
    Tendsto (thetaQ r) atTop (𝓝 (((r + 1).factorial : ℝ)⁻¹)) := by
  have hlog_pow (k : ℕ) : Tendsto (fun s : ℝ ↦ Real.log s ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero k)).comp Real.tendsto_log_atTop
  have h1 : Tendsto (fun s : ℝ ↦ (-1 : ℝ) ^ (r + 2) / (s * Real.log s ^ (r + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ (hlog_pow r))
  have h2 := tendsto_sum_zero (Finset.range (r + 1))
    (fun k s ↦ (-1 : ℝ) ^ (k + 1) / (((r - k).factorial : ℝ) * Real.log s ^ (k + 1))) fun k _ ↦
      tendsto_const_nhds.div_atTop ((hlog_pow k).const_mul_atTop (by positivity))
  change Tendsto (fun s ↦ thetaQ r s) atTop _
  dsimp only [thetaQ]
  simpa only [zero_add, add_zero] using (h1.add tendsto_const_nhds).add h2

private lemma exists_thetaConj_succ_succ (r : ℕ) :
    ∃ ζ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi ζ ∧
      LocallyIntegrableOn ζ (Ici 0) volume ∧
      IsPCKernelPair (thetaKernel (r + 2)) ζ ∧
      ∀ s > 0, realLaplaceTransform ζ s = (s * realLaplaceTransform (thetaKernel (r + 2)) s)⁻¹ := by
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (thetaKernel (r + 2)) :=
    (thetaKernel_def (r + 2)).symm ▸
      isCompletelyMonotoneOnIoi_iterDistKernel (r + 2) (by omega) zero_le_one le_rfl
  have hloc : LocallyIntegrableOn (thetaKernel (r + 2)) (Ici 0) volume :=
    (thetaKernel_def (r + 2)).symm ▸
      locallyIntegrableOn_iterDistKernel (r + 2) (by omega) zero_le_one
  have hdiv : Tendsto (fun s : ℝ ↦ s / Real.log s) atTop atTop :=
    (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero,
        (eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦
          div_pos (Real.log_pos hs) (zero_lt_one.trans hs)⟩)).congr fun _ ↦ inv_div _ _
  have htend : Tendsto (fun s ↦ s * realLaplaceTransform (thetaKernel (r + 2)) s) atTop atTop :=
    (hdiv.atTop_mul_pos (by positivity) (tendsto_thetaQ_atTop r)).congr'
      ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ (mul_laplace_thetaKernel_eq r hs).symm)
  obtain ⟨ζ, hζ_cm, hζ_loc, hpc, hlap⟩ :=
    exists_cm_pcKernelPair_of_tendsto_mul_laplace_atTop hcm hloc htend
  exact ⟨ζ, hζ_cm, hζ_loc, hpc, fun s hs ↦ (hlap s hs).trans (one_div _)⟩

/-- Canonical completely monotone conjugate kernel $\zeta_n$ paired with `thetaKernel n`
for $n \ge 1$ in Example 3.8 (``), coinciding with `kochubeiConj` at
$n = 1$. -/
def thetaConj : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => kochubeiConj
  | r + 2 => Classical.choose (exists_thetaConj_succ_succ r)

/-- Example 3.8 (``): for every $n \ge 1$, `thetaKernel n` and `thetaConj n`
form a completely monotone $(\mathcal{PC})$ pair with $\widehat{\zeta_n}(\lambda) \sim
(n - 1)! \log \lambda / \lambda$ as $\lambda \to \infty$, $\widehat{\zeta_n}(t^{-1}) \sim
(n - 1)! t \log(t^{-1})$ as $t \to 0^+$, $\widehat{\zeta_n}(t^{-1}) \sim (\log t)^n$ as
$t \to \infty$, regular variation index $-1$, slow variation of $\widehat{\zeta_n}(t^{-1})$,
and $\zeta_n \notin L^1(0, \infty)$. -/
theorem ex_theta_pair {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.IsCompletelyMonotoneOnIoi (thetaKernel n) ∧
      TauCeti.IsCompletelyMonotoneOnIoi (thetaConj n) ∧
      LocallyIntegrableOn (thetaKernel n) (Ici 0) volume ∧
      LocallyIntegrableOn (thetaConj n) (Ici 0) volume ∧
      IsPCKernelPair (thetaKernel n) (thetaConj n) ∧
      (realLaplaceTransform (thetaConj n) ~[atTop]
        fun s ↦ ((n - 1).factorial : ℝ) * Real.log s / s) ∧
      ((fun t ↦ realLaplaceTransform (thetaConj n) t⁻¹) ~[𝓝[>] 0]
        fun t ↦ ((n - 1).factorial : ℝ) * (t * Real.log t⁻¹)) ∧
      ((fun t ↦ realLaplaceTransform (thetaConj n) t⁻¹) ~[atTop] fun t ↦ Real.log t ^ n) ∧
      IsRegularlyVarying (realLaplaceTransform (thetaConj n)) (-1) ∧
      IsSlowlyVarying (fun t ↦ realLaplaceTransform (thetaConj n) t⁻¹) ∧
      ¬ IntegrableOn (thetaConj n) (Ioi 0) volume := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have h_ultra : kochubeiConj = ultraslowConj 1 := by
      rw [ultraslowConj_def, ultraslowPair_one, kochubeiPair_snd]
    have hasymp_s1 : realLaplaceTransform kochubeiConj ~[atTop]
        fun s ↦ ((1 - 1).factorial : ℝ) * Real.log s / s := by
      refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ by
        have := Real.log_pos hs; have := zero_lt_one.trans hs; positivity)).mpr ?_
      have hlim : Tendsto (fun s : ℝ ↦ (1 - s⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub tendsto_inv_atTop_zero).inv₀
          (by norm_num : (1 : ℝ) - 0 ≠ 0)
      refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
      have hs0 : 0 < s := zero_lt_one.trans hs
      rw [Pi.div_apply, realLaplaceTransform_kochubeiConj hs0,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hs.ne'), Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, one_mul]
      field_simp [(Real.log_pos hs).ne', hs0.ne', (sub_pos.mpr hs).ne']
    have hasymp_zero1 : (fun t ↦ realLaplaceTransform kochubeiConj t⁻¹) ~[𝓝[>] 0]
        fun t ↦ ((1 - 1).factorial : ℝ) * (t * Real.log t⁻¹) :=
      (hasymp_s1.comp_tendsto tendsto_inv_nhdsGT_zero).congr_right
        (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, div_inv_eq_mul]; ring)
    have hasymp_top1 :
        (fun t ↦ realLaplaceTransform kochubeiConj t⁻¹) ~[atTop] fun t ↦ Real.log t ^ 1 :=
      (h_ultra ▸ isEquivalent_laplace_ultraslowConj_atTop le_rfl).congr_right
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [iterLog_one, pow_one])
    rw [show thetaConj 1 = kochubeiConj from rfl]
    exact ⟨isCompletelyMonotoneOnIoi_thetaKernel_one, isCompletelyMonotoneOnIoi_kochubeiConj,
      locallyIntegrableOn_thetaKernel_one, locallyIntegrableOn_kochubeiConj,
      isPCKernelPair_kochubeiPair, hasymp_s1, hasymp_zero1, hasymp_top1,
      h_ultra ▸ isRegularlyVarying_laplace_ultraslowConj le_rfl,
      h_ultra ▸ isSlowlyVarying_laplace_inv_ultraslowConj le_rfl,
      h_ultra ▸ not_integrableOn_ultraslowConj le_rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    obtain ⟨hζ_cm, hζ_loc, hpc, hlap⟩ :
        TauCeti.IsCompletelyMonotoneOnIoi (thetaConj (r + 2)) ∧
          LocallyIntegrableOn (thetaConj (r + 2)) (Ici 0) volume ∧
          IsPCKernelPair (thetaKernel (r + 2)) (thetaConj (r + 2)) ∧
          ∀ s > 0, realLaplaceTransform (thetaConj (r + 2)) s =
            (s * realLaplaceTransform (thetaKernel (r + 2)) s)⁻¹ :=
      Classical.choose_spec (exists_thetaConj_succ_succ r)
    have hθ_cm : TauCeti.IsCompletelyMonotoneOnIoi (thetaKernel (r + 2)) :=
      (thetaKernel_def (r + 2)).symm ▸
        isCompletelyMonotoneOnIoi_iterDistKernel (r + 2) (by omega) zero_le_one le_rfl
    have hθ_loc : LocallyIntegrableOn (thetaKernel (r + 2)) (Ici 0) volume :=
      (thetaKernel_def (r + 2)).symm ▸
        locallyIntegrableOn_iterDistKernel (r + 2) (by omega) zero_le_one
    have hasymp_s : realLaplaceTransform (thetaConj (r + 2)) ~[atTop]
        fun s ↦ ((r + 1).factorial : ℝ) * Real.log s / s := by
      refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ by
        have := Real.log_pos hs; have := zero_lt_one.trans hs; positivity)).mpr ?_
      have hlim : Tendsto (fun s : ℝ ↦ (((r + 1).factorial : ℝ) * thetaQ r s)⁻¹) atTop
          (𝓝 (((r + 1).factorial : ℝ) * ((r + 1).factorial : ℝ)⁻¹)⁻¹) :=
        ((tendsto_thetaQ_atTop r).const_mul _).inv₀ (by positivity)
      rw [mul_inv_cancel₀ (by positivity), inv_one] at hlim
      refine hlim.congr' (((eventually_gt_atTop (1 : ℝ)).and
        ((tendsto_thetaQ_atTop r).eventually
          (Ioi_mem_nhds (by positivity : (0 : ℝ) < (((r + 1).factorial : ℝ)⁻¹))))).mono
          fun s ⟨hs, hQ⟩ ↦ ?_)
      have hs0 : 0 < s := zero_lt_one.trans hs
      rw [Pi.div_apply, hlap s hs0, mul_laplace_thetaKernel_eq r hs]
      field_simp [(by positivity : ((r + 1).factorial : ℝ) ≠ 0), (Real.log_pos hs).ne', hs0.ne',
        hQ.ne']
    have hasymp_zero : (fun t ↦ realLaplaceTransform (thetaConj (r + 2)) t⁻¹) ~[𝓝[>] 0]
        fun t ↦ ((r + 2 - 1).factorial : ℝ) * (t * Real.log t⁻¹) :=
      (hasymp_s.comp_tendsto tendsto_inv_nhdsGT_zero).congr_right
        (Eventually.of_forall fun _ ↦ by
          simp only [Function.comp_apply, div_inv_eq_mul, show r + 2 - 1 = r + 1 from rfl]; ring)
    have hasymp_top :
        (fun t ↦ realLaplaceTransform (thetaConj (r + 2)) t⁻¹) ~[atTop]
          fun t ↦ Real.log t ^ (r + 2) := by
      let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (r + 2),
        ((r + 1 - k).factorial : ℝ)⁻¹ * (Real.log t ^ (r + 1 - k) / t)
      have hS_lim : Tendsto S atTop (𝓝 0) :=
        tendsto_sum_zero (Finset.range (r + 2)) _ fun k _ ↦ by
          have hlim := (Real.isLittleO_pow_log_id_atTop
            (n := r + 1 - k).tendsto_div_nhds_zero).const_mul (((r + 1 - k).factorial : ℝ)⁻¹)
          simpa only [id_eq, mul_zero] using hlim
      have hlim : Tendsto (fun t : ℝ ↦ (1 - S t)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub hS_lim).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
      refine (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦
        (pow_pos (Real.log_pos ht) (r + 2)).ne')).mpr (hlim.congr' ?_)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hsum_eq : t⁻¹ * ∑ k ∈ Finset.range (r + 2), (-1 : ℝ) ^ k *
            Real.log t⁻¹ ^ (r + 1 - k) / ((r + 1 - k).factorial : ℝ) =
          (-1 : ℝ) ^ (r + 1) * S t := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Real.log_inv,
          show (-Real.log t) ^ (r + 1 - k) = (-1 : ℝ) ^ (r + 1 - k) * Real.log t ^ (r + 1 - k)
            by rw [← neg_one_mul, mul_pow],
          ← mul_assoc ((-1 : ℝ) ^ k), ← pow_add (-1 : ℝ) k (r + 1 - k),
          show k + (r + 1 - k) = r + 1 by omega]
        ring
      have hprod_eq : t⁻¹ * realLaplaceTransform (thetaKernel (r + 2)) t⁻¹ =
          (Real.log t ^ (r + 2))⁻¹ * (1 - S t) := by
        rw [realLaplaceTransform_thetaKernel (r + 2) (by omega) (inv_pos.mpr ht0)
            (inv_lt_one_of_one_lt₀ ht).ne, inv_inv, ← mul_assoc,
          mul_div_assoc', inv_mul_cancel₀ ht0.ne', one_div,
          Finset.sum_congr rfl (fun k _ ↦ by rw [show r + 2 - 1 - k = r + 1 - k by omega]),
          hsum_eq, show Real.log t⁻¹ ^ (r + 2) = (-1 : ℝ) ^ (r + 2) * Real.log t ^ (r + 2) by
            rw [Real.log_inv, ← neg_one_mul, mul_pow], pow_succ' (-1 : ℝ) (r + 1)]
        field_simp [(Real.log_pos ht).ne', (pow_ne_zero (r + 1) (by norm_num : (-1 : ℝ) ≠ 0))]
        ring
      rw [Pi.div_apply, hlap t⁻¹ (inv_pos.mpr ht0), hprod_eq]
      field_simp [(pow_pos (Real.log_pos ht) (r + 2)).ne']
    have hrv : IsRegularlyVarying (realLaplaceTransform (thetaConj (r + 2))) (-1) :=
      ((isSlowlyVarying_log.const_mul (Nat.cast_pos.mpr (Nat.factorial_pos (r + 1)))).rpow_mul
        (-1)).congr ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
          dsimp only; rw [Real.rpow_neg_one, mul_comm, ← div_eq_mul_inv]) |>.of_isEquivalent
          hasymp_s
    have hsv : IsSlowlyVarying (fun t ↦ realLaplaceTransform (thetaConj (r + 2)) t⁻¹) :=
      (isSlowlyVarying_log.rpow_const (r + 2 : ℕ)).congr
        ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ Real.rpow_natCast _ _) |>.of_isEquivalent
        hasymp_top
    exact ⟨hθ_cm, hζ_cm, hθ_loc, hζ_loc, hpc, hasymp_s, hasymp_zero, hasymp_top, hrv, hsv,
      not_integrableOn_Ioi_of_tendsto_laplace_inv_atTop (fun _ ht ↦ hζ_cm.nonneg ht)
        (hasymp_top.symm.tendsto_atTop
          ((tendsto_pow_atTop (Nat.succ_ne_zero (r + 1))).comp Real.tendsto_log_atTop))⟩

end Papers.arxiv_2101_07323
