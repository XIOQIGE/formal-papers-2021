module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.CylinderWinding

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Barrier Lemmas and Parameter Monotonicity on Finite Cylinders

This module establishes differential-inequality barrier comparison lemmas and parameter
monotonicity (Lemma 3.3) for finite-cylinder flows from Section 3.2 of Kiessling, Ling, and
Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Differential-inequality barrier lemmas**: `barrier_lt_of_deriv_gt`,
   `barrier_gt_of_deriv_lt`, `barrier_lt_const_of_pos`, and `barrier_gt_const_of_neg`.
2. **Parameter monotonicity (Lemma 3.3)**: `antitoneOn_unstableSaddleOrbit`,
   `monotoneOn_stableSaddleOrbit`, and `windingNumber_monotoneOn`.

## Main declarations

* `barrier_lt_of_deriv_gt`, `barrier_gt_of_deriv_lt`, `barrier_lt_const_of_pos`,
  `barrier_gt_const_of_neg`.
* `antitoneOn_unstableSaddleOrbit`, `monotoneOn_stableSaddleOrbit`, `windingNumber_monotoneOn`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.2:
  Lemma `\label{lem 7.3 in JMP paper}` (Lemma 3.3).
-/

@[expose] public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

private lemma g_cont_of_reg {V : CylinderVectorField} (hreg : IsCylinderReg V) {μ : ℝ}
    (hμ : μ ∈ V.I) : Continuous (fun p : ℝ × ℝ ↦ V.g μ p.1 p.2) :=
  (hreg.g_smooth μ hμ).continuous

private lemma g_diff_of_reg {V : CylinderVectorField} (hreg : IsCylinderReg V) {μ : ℝ}
    (hμ : μ ∈ V.I) (x y : ℝ) : DifferentiableAt ℝ (V.g μ x) y :=
  ((hreg.g_smooth μ hμ).differentiable (by decide) (x, y)).comp y
    ((differentiableAt_const x).prodMk differentiableAt_id)

private lemma g_dy_contAt_of_reg {V : CylinderVectorField} (hreg : IsCylinderReg V) {μ : ℝ}
    (hμ : μ ∈ V.I) (x₀ s₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (V.g μ p.1) p.2) (x₀, s₀) := by
  have hcomp : Continuous (fun p : ℝ × ℝ ↦ deriv (V.g μ p.1) p.2) := by
    have hc := hreg.g_deriv_y_contOn.comp_continuous
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      (fun (_ : ℝ × ℝ) ↦ ⟨hμ, mem_univ _⟩)
    simpa only [Function.comp_def] using hc
  exact hcomp.continuousAt

/-! ### 1. Differential-Inequality Barrier Lemmas -/

/-- Forward strict lower barrier: if `φ a < y a` and `φ' t < y' t` at any crossing `y t = φ t`
on `(a, b]`, then `φ b < y b`. -/
theorem barrier_lt_of_deriv_gt {y y' φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Set.Icc a b))
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hy_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt y (y' t) t)
    (hφ_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt φ (φ' t) t)
    (hcross : ∀ t ∈ Set.Ioc a b, y t = φ t → φ' t < y' t)
    (ha : φ a < y a) :
    φ b < y b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ha
  by_contra hnot
  have hb : y b ≤ φ b := not_lt.mp hnot
  let S : Set ℝ := { t : ℝ | t ∈ Set.Icc a b ∧ y t ≤ φ t }
  have hS_ne : S.Nonempty := ⟨b, ⟨hlt.le, le_rfl⟩, hb⟩
  have hS_closed : IsClosed S := by
    have hdiff_cont : ContinuousOn (fun t ↦ y t - φ t) (Set.Icc a b) := hy_cont.sub hφ_cont
    have hsub : S = Set.Icc a b ∩ ((fun t ↦ y t - φ t) ⁻¹' Set.Iic 0) := by
      ext t; simp [S]
    rw [hsub]
    exact hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  set t₀ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hat₀ : a < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun heq ↦ by
    have h2 := ht₀_mem.2; rw [← heq] at h2; linarith
  have ht₀_ioc : t₀ ∈ Set.Ioc a b := ⟨hat₀, ht₀_mem.1.2⟩
  have hlt_ico : ∀ t ∈ Set.Ico a t₀, φ t < y t := by
    intro t ht
    by_contra hle_t
    have hmem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, not_lt.mp hle_t⟩
    exact absurd (csInf_le hS_bdd hmem) (not_le_of_gt ht.2)
  have heq_t₀ : y t₀ = φ t₀ := by
    have hge : φ t₀ ≤ y t₀ := by
      have htend' : Tendsto (fun t ↦ y t - φ t) (𝓝[Set.Ioo a t₀] t₀) (𝓝 (y t₀ - φ t₀)) := by
        have hc := (hy_cont.sub hφ_cont) t₀ ht₀_mem.1
        exact hc.tendsto.mono_left (nhdsWithin_mono t₀ fun t ht ↦
          ⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩)
      have hpos : ∀ᶠ t in 𝓝[Set.Ioo a t₀] t₀, 0 ≤ y t - φ t :=
        eventually_nhdsWithin_of_forall fun t ht ↦ (sub_pos.mpr (hlt_ico t ⟨ht.1.le, ht.2⟩)).le
      have hne_nhds : (𝓝[Set.Ioo a t₀] t₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hat₀.ne]
        exact ⟨hat₀.le, le_rfl⟩
      linarith [ge_of_tendsto htend' hpos]
    exact le_antisymm ht₀_mem.2 hge
  have hd_pos : 0 < y' t₀ - φ' t₀ := sub_pos.mpr (hcross t₀ ht₀_ioc heq_t₀)
  have hslope := hasDerivAt_iff_tendsto_slope.mp ((hy_deriv t₀ ht₀_ioc).sub (hφ_deriv t₀ ht₀_ioc))
  have hslope_pos : ∀ᶠ t in 𝓝[≠] t₀, 0 < slope (y - φ) t₀ t :=
    hslope.eventually (Ioi_mem_nhds hd_pos)
  have hmem_ioo : ∀ᶠ t in 𝓝[Set.Ioo a t₀] t₀, t ∈ Set.Ioo a t₀ ∧
      0 < slope (y - φ) t₀ t := by
    have hsub : 𝓝[Set.Ioo a t₀] t₀ ≤ 𝓝[≠] t₀ :=
      nhdsWithin_mono t₀ fun t ht ↦ ht.2.ne
    exact eventually_mem_nhdsWithin.and (hslope_pos.filter_mono hsub)
  have hne_nhds : (𝓝[Set.Ioo a t₀] t₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hat₀.ne]
    exact ⟨hat₀.le, le_rfl⟩
  obtain ⟨t, ht_ioo, hst⟩ := hmem_ioo.exists
  rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, sub_eq_zero.mpr heq_t₀, sub_zero] at hst
  have hneg_denom : t - t₀ < 0 := sub_neg.mpr ht_ioo.2
  have hnum_neg : y t - φ t < 0 := by
    have := mul_neg_of_pos_of_neg hst hneg_denom
    rwa [div_mul_cancel₀ _ hneg_denom.ne] at this
  linarith [hlt_ico t ⟨ht_ioo.1.le, ht_ioo.2⟩]

/-- Forward strict upper barrier: if `y a < φ a` and `y' t < φ' t` at any crossing `y t = φ t`
on `(a, b]`, then `y b < φ b`. -/
theorem barrier_gt_of_deriv_lt {y y' φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Set.Icc a b))
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hy_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt y (y' t) t)
    (hφ_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt φ (φ' t) t)
    (hcross : ∀ t ∈ Set.Ioc a b, y t = φ t → y' t < φ' t)
    (ha : y a < φ a) :
    y b < φ b := by
  have h := barrier_lt_of_deriv_gt (y := fun t ↦ -y t) (y' := fun t ↦ -y' t)
    (φ := fun t ↦ -φ t) (φ' := fun t ↦ -φ' t) hab hy_cont.neg hφ_cont.neg
    (fun t ht ↦ (hy_deriv t ht).neg) (fun t ht ↦ (hφ_deriv t ht).neg)
    (fun t ht heq ↦ by
      have heq' : y t = φ t := by linarith
      linarith [hcross t ht heq'])
    (by linarith)
  linarith

/-- Forward constant lower barrier: if `c < y a` and `0 < y' t` at any crossing `y t = c` on
`(a, b]`, then `c < y b`. -/
lemma barrier_lt_const_of_pos {y y' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Set.Icc a b))
    (hy_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt y (y' t) t)
    (hcross : ∀ t ∈ Set.Ioc a b, y t = c → 0 < y' t)
    (ha : c < y a) :
    c < y b :=
  barrier_lt_of_deriv_gt hab hy_cont continuousOn_const hy_deriv
    (fun t _ ↦ hasDerivAt_const t c) (fun t ht heq ↦ hcross t ht heq) ha

/-- Forward constant upper barrier: if `y a < c` and `y' t < 0` at any crossing `y t = c` on
`(a, b]`, then `y b < c`. -/
lemma barrier_gt_const_of_neg {y y' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Set.Icc a b))
    (hy_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt y (y' t) t)
    (hcross : ∀ t ∈ Set.Ioc a b, y t = c → y' t < 0)
    (ha : y a < c) :
    y b < c :=
  barrier_gt_of_deriv_lt hab hy_cont continuousOn_const hy_deriv
    (fun t _ ↦ hasDerivAt_const t c) (fun t ht heq ↦ hcross t ht heq) ha

/-! ### 2. Parameter Monotonicity (Lemma 3.3) -/

/-- Lemma 3.3 (`lem 7.3 in JMP paper`, unstable branch): `y^-_μ` is antitone in `μ`. -/
theorem antitoneOn_unstableSaddleOrbit {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) (τ : ℝ) :
    AntitoneOn (fun μ ↦ unstableSaddleOrbit V xFlow sMinus μ τ) V.I := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  rcases eq_or_lt_of_le hle with rfl | _
  · exact le_rfl
  by_contra hnot
  set y₁ := unstableSaddleOrbit V xFlow sMinus μ₁
  set y₂ := unstableSaddleOrbit V xFlow sMinus μ₂
  have hlt₀ : y₁ τ < y₂ τ := not_le.mp hnot
  let S : Set ℝ := { t : ℝ | t ≤ τ ∧ y₂ t ≤ y₁ t }
  have hy₁_d : ∀ t : ℝ, HasDerivAt y₁ (V.g μ₁ (xFlow t) (y₁ t)) t :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₁
  have hy₂_d : ∀ t : ℝ, HasDerivAt y₂ (V.g μ₂ (xFlow t) (y₂ t)) t :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₂
  have hy₁_bot : Tendsto y₁ atBot (𝓝 (sMinus μ₁)) :=
    unstableSaddleOrbit_tendsto hreg hxFlow heq hμ₁
  have hy₂_bot : Tendsto y₂ atBot (𝓝 (sMinus μ₂)) :=
    unstableSaddleOrbit_tendsto hreg hxFlow heq hμ₂
  have hy₁_cont : Continuous y₁ := continuous_iff_continuousAt.mpr fun t ↦ (hy₁_d t).continuousAt
  have hy₂_cont : Continuous y₂ := continuous_iff_continuousAt.mpr fun t ↦ (hy₂_d t).continuousAt
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hall : ∀ t ≤ τ, y₁ t < y₂ t := by
      intro t ht
      by_contra hle_t
      have hmem : t ∈ S := ⟨ht, not_lt.mp hle_t⟩
      rw [h_empty] at hmem
      exact hmem
    have hs_le : sMinus μ₁ ≤ sMinus μ₂ :=
      le_of_tendsto_of_tendsto hy₁_bot hy₂_bot
        ((eventually_le_atBot τ).mono fun t ht ↦ (hall t ht).le)
    have hs_ge : sMinus μ₂ ≤ sMinus μ₁ := antitoneOn_sMinus hreg heq hmono hμ₁ hμ₂ hle
    have hs_eq : sMinus μ₂ = sMinus μ₁ := le_antisymm hs_ge hs_le
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (g_dy_contAt_of_reg hreg hμ₁ V.xMinus (sMinus μ₁))
      (-deriv (V.g μ₁ V.xMinus) (sMinus μ₁) / 2)
      (by linarith [heq.deriv_sMinus_neg μ₁ hμ₁])
    obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
      (hxFlow.tendsto_bot.eventually (Metric.ball_mem_nhds V.xMinus hδ))
    obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp
      (hy₁_bot.eventually (Metric.ball_mem_nhds (sMinus μ₁) hδ))
    obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp
      ((hs_eq ▸ hy₂_bot).eventually (Metric.ball_mem_nhds (sMinus μ₁) hδ))
    let T : ℝ := min τ (min T₁ (min T₂ T₃))
    have hdiff_anti : AntitoneOn (fun t ↦ y₂ t - y₁ t) (Set.Iic T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic T)
        (hy₂_cont.sub hy₁_cont).continuousOn
        (fun t _ ↦ ((hy₂_d t).sub (hy₁_d t)).hasDerivWithinAt) (fun t ht ↦ ?_)
      have htT : t ≤ T := interior_subset ht
      have h1 : V.g μ₂ (xFlow t) (y₂ t) ≤ V.g μ₁ (xFlow t) (y₂ t) :=
        hmono (xFlow t) (Ioo_subset_Icc_self (hxFlow.mem_Ioo t)) (y₂ t) hμ₁ hμ₂ hle
      have hlt_t : y₁ t < y₂ t := hall t (htT.trans (min_le_left _ _))
      have hdist_x : dist (xFlow t) V.xMinus < δ :=
        hT₁ t (htT.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hdist_1 : dist (y₁ t) (sMinus μ₁) < δ :=
        hT₂ t (htT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hdist_2 : dist (y₂ t) (sMinus μ₁) < δ :=
        hT₃ t (htT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope (V.g μ₁ (xFlow t)) hlt_t
        (g_cont_of_reg hreg hμ₁ |>.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y _ ↦ (g_diff_of_reg hreg hμ₁ (xFlow t) y).differentiableWithinAt)
      have hdist_ξ : dist ξ (sMinus μ₁) < δ := by
        rw [Real.dist_eq] at hdist_1 hdist_2 ⊢
        exact abs_lt.mpr ⟨(abs_lt.mp hdist_1).1.trans_le (by linarith [hξ_mem.1]),
          (by linarith [hξ_mem.2] : ξ - sMinus μ₁ ≤ y₂ t - sMinus μ₁).trans_lt
            (abs_lt.mp hdist_2).2⟩
      have hball_lt := hball (show dist (xFlow t, ξ) (V.xMinus, sMinus μ₁) < δ by
        rw [Prod.dist_eq]; exact max_lt hdist_x hdist_ξ)
      rw [Real.dist_eq, abs_lt] at hball_lt
      have hderiv_neg : deriv (V.g μ₁ (xFlow t)) ξ < 0 := by
        linarith [heq.deriv_sMinus_neg μ₁ hμ₁]
      have hslope_eq : V.g μ₁ (xFlow t) (y₂ t) - V.g μ₁ (xFlow t) (y₁ t) =
          deriv (V.g μ₁ (xFlow t)) ξ * (y₂ t - y₁ t) := by
        rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_t.ne')]
      have hneg_diff : V.g μ₁ (xFlow t) (y₂ t) - V.g μ₁ (xFlow t) (y₁ t) ≤ 0 := by
        rw [hslope_eq]
        exact mul_nonpos_of_nonpos_of_nonneg hderiv_neg.le (sub_pos.mpr hlt_t).le
      linarith
    have hpos_T : 0 < y₂ T - y₁ T := sub_pos.mpr (hall T (min_le_left _ _))
    have hbot_zero : Tendsto (fun t ↦ y₂ t - y₁ t) atBot (𝓝 0) := by
      simpa [hs_eq] using hy₂_bot.sub hy₁_bot
    have hle_zero : y₂ T - y₁ T ≤ 0 := by
      refine ge_of_tendsto hbot_zero ?_
      filter_upwards [eventually_le_atBot T] with t ht
      exact hdiff_anti ht (mem_Iic.mpr le_rfl) ht
    linarith
  have hS_closed : IsClosed S := isClosed_Iic.inter (isClosed_le hy₂_cont hy₁_cont)
  have hS_bdd : BddAbove S := ⟨τ, fun _ ht ↦ ht.1⟩
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < τ := lt_of_le_of_ne ht₀_mem.1 fun heq_t ↦ by
    have h2 := ht₀_mem.2; rw [heq_t] at h2; linarith
  have hgt_Ioc : ∀ t ∈ Set.Ioc t₀ τ, y₁ t < y₂ t := by
    intro t ht
    by_contra hle_t
    have hmem : t ∈ S := ⟨ht.2, not_lt.mp hle_t⟩
    have hsup := le_csSup hS_bdd hmem
    linarith [ht.1]
  have hy_eq_t₀ : y₂ t₀ = y₁ t₀ := by
    have hge : y₁ t₀ ≤ y₂ t₀ := by
      have htend : Tendsto (fun t ↦ y₂ t - y₁ t) (𝓝[>] t₀) (𝓝 (y₂ t₀ - y₁ t₀)) :=
        (hy₂_cont.sub hy₁_cont).continuousAt.continuousWithinAt
      have hpos : ∀ᶠ t in 𝓝[>] t₀, 0 ≤ y₂ t - y₁ t := by
        filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht
        exact (sub_pos.mpr (hgt_Ioc t ⟨ht.1, ht.2.le⟩)).le
      have h0 : 0 ≤ y₂ t₀ - y₁ t₀ := ge_of_tendsto htend hpos
      linarith
    exact le_antisymm ht₀_mem.2 hge
  obtain ⟨K, _, hLip⟩ := exists_lipschitz_in_y hreg hμ₁
  have hle_gron : y₂ τ - y₁ τ ≤ (y₂ t₀ - y₁ t₀) * Real.exp (∫ _ in t₀..τ, K) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul ht₀_lt.le
      (hy₂_cont.sub hy₁_cont).continuousOn continuousOn_const intervalIntegrable_const
      (fun t _ ↦ (hy₂_d t).sub (hy₁_d t)) (fun t ht ↦ by
        have hmono_t : V.g μ₂ (xFlow t) (y₂ t) ≤ V.g μ₁ (xFlow t) (y₂ t) :=
          hmono (xFlow t) (Ioo_subset_Icc_self (hxFlow.mem_Ioo t)) (y₂ t) hμ₁ hμ₂ hle
        have hlt_t : y₁ t < y₂ t := hgt_Ioc t ⟨ht.1, ht.2.le⟩
        have hlip_t := hLip (xFlow t) (Ioo_subset_Icc_self (hxFlow.mem_Ioo t)) (y₂ t) (y₁ t)
        rw [abs_of_pos (sub_pos.mpr hlt_t)] at hlip_t
        have h2 := (le_abs_self (V.g μ₁ (xFlow t) (y₂ t) - V.g μ₁ (xFlow t) (y₁ t))).trans hlip_t
        dsimp only [Pi.sub_apply]
        linarith)
  rw [hy_eq_t₀, sub_self, zero_mul] at hle_gron
  linarith

/-- Lemma 3.3 (`lem 7.3 in JMP paper`, stable branch): `y^+_μ` is monotone in `μ`. -/
theorem monotoneOn_stableSaddleOrbit {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) (τ : ℝ) :
    MonotoneOn (fun μ ↦ stableSaddleOrbit V xFlow sPlus μ τ) V.I := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  rcases eq_or_lt_of_le hle with rfl | _
  · exact le_rfl
  by_contra hnot
  set y₁ := stableSaddleOrbit V xFlow sPlus μ₁
  set y₂ := stableSaddleOrbit V xFlow sPlus μ₂
  have hlt₀ : y₂ τ < y₁ τ := not_le.mp hnot
  let z₁ : ℝ → ℝ := fun s ↦ y₁ (-s)
  let z₂ : ℝ → ℝ := fun s ↦ y₂ (-s)
  let s₀ : ℝ := -τ
  have hy₁_d : ∀ t : ℝ, HasDerivAt y₁ (V.g μ₁ (xFlow t) (y₁ t)) t :=
    stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₁
  have hy₂_d : ∀ t : ℝ, HasDerivAt y₂ (V.g μ₂ (xFlow t) (y₂ t)) t :=
    stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₂
  have hz₁_d : ∀ s : ℝ, HasDerivAt z₁ (-V.g μ₁ (xFlow (-s)) (z₁ s)) s := fun s ↦
    ((hy₁_d (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  have hz₂_d : ∀ s : ℝ, HasDerivAt z₂ (-V.g μ₂ (xFlow (-s)) (z₂ s)) s := fun s ↦
    ((hy₂_d (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  have hz₁_bot : Tendsto z₁ atBot (𝓝 (sPlus μ₁)) :=
    (stableSaddleOrbit_tendsto hreg hxFlow heq hμ₁).comp tendsto_neg_atBot_atTop
  have hz₂_bot : Tendsto z₂ atBot (𝓝 (sPlus μ₂)) :=
    (stableSaddleOrbit_tendsto hreg hxFlow heq hμ₂).comp tendsto_neg_atBot_atTop
  have hz₁_cont : Continuous z₁ := continuous_iff_continuousAt.mpr fun s ↦ (hz₁_d s).continuousAt
  have hz₂_cont : Continuous z₂ := continuous_iff_continuousAt.mpr fun s ↦ (hz₂_d s).continuousAt
  let S : Set ℝ := { s : ℝ | s ≤ s₀ ∧ z₁ s ≤ z₂ s }
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hall : ∀ s ≤ s₀, z₂ s < z₁ s := by
      intro s hs
      by_contra hle_s
      have hmem : s ∈ S := ⟨hs, not_lt.mp hle_s⟩
      rw [h_empty] at hmem
      exact hmem
    have hs_le : sPlus μ₂ ≤ sPlus μ₁ :=
      le_of_tendsto_of_tendsto hz₂_bot hz₁_bot
        ((eventually_le_atBot s₀).mono fun s hs ↦ (hall s hs).le)
    have hs_ge : sPlus μ₁ ≤ sPlus μ₂ := monotoneOn_sPlus hreg heq hmono hμ₁ hμ₂ hle
    have hs_eq : sPlus μ₂ = sPlus μ₁ := le_antisymm hs_le hs_ge
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (g_dy_contAt_of_reg hreg hμ₁ V.xPlus (sPlus μ₁))
      (deriv (V.g μ₁ V.xPlus) (sPlus μ₁) / 2)
      (by linarith [heq.deriv_sPlus_pos μ₁ hμ₁])
    obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
      ((hxFlow.tendsto_top.comp tendsto_neg_atBot_atTop).eventually
        (Metric.ball_mem_nhds V.xPlus hδ))
    obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp
      (hz₁_bot.eventually (Metric.ball_mem_nhds (sPlus μ₁) hδ))
    obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp
      ((hs_eq ▸ hz₂_bot).eventually (Metric.ball_mem_nhds (sPlus μ₁) hδ))
    let T : ℝ := min s₀ (min T₁ (min T₂ T₃))
    have hdiff_anti : AntitoneOn (fun s ↦ z₁ s - z₂ s) (Set.Iic T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic T)
        (hz₁_cont.sub hz₂_cont).continuousOn
        (fun s _ ↦ ((hz₁_d s).sub (hz₂_d s)).hasDerivWithinAt) (fun s hs ↦ ?_)
      have hsT : s ≤ T := interior_subset hs
      have h1 : V.g μ₂ (xFlow (-s)) (z₂ s) ≤ V.g μ₁ (xFlow (-s)) (z₂ s) :=
        hmono (xFlow (-s)) (Ioo_subset_Icc_self (hxFlow.mem_Ioo (-s))) (z₂ s) hμ₁ hμ₂ hle
      have hlt_s : z₂ s < z₁ s := hall s (hsT.trans (min_le_left _ _))
      have hdist_x : dist (xFlow (-s)) V.xPlus < δ :=
        hT₁ s (hsT.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hdist_1 : dist (z₁ s) (sPlus μ₁) < δ :=
        hT₂ s (hsT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hdist_2 : dist (z₂ s) (sPlus μ₁) < δ :=
        hT₃ s (hsT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope (V.g μ₁ (xFlow (-s))) hlt_s
        (g_cont_of_reg hreg hμ₁ |>.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y _ ↦ (g_diff_of_reg hreg hμ₁ (xFlow (-s)) y).differentiableWithinAt)
      have hdist_ξ : dist ξ (sPlus μ₁) < δ := by
        rw [Real.dist_eq] at hdist_1 hdist_2 ⊢
        exact abs_lt.mpr ⟨(abs_lt.mp hdist_2).1.trans_le (by linarith [hξ_mem.1]),
          (by linarith [hξ_mem.2] : ξ - sPlus μ₁ ≤ z₁ s - sPlus μ₁).trans_lt
            (abs_lt.mp hdist_1).2⟩
      have hball_lt := hball (show dist (xFlow (-s), ξ) (V.xPlus, sPlus μ₁) < δ by
        rw [Prod.dist_eq]; exact max_lt hdist_x hdist_ξ)
      rw [Real.dist_eq, abs_lt] at hball_lt
      have hderiv_pos : 0 < deriv (V.g μ₁ (xFlow (-s))) ξ := by
        linarith [heq.deriv_sPlus_pos μ₁ hμ₁]
      have hslope_eq : V.g μ₁ (xFlow (-s)) (z₁ s) - V.g μ₁ (xFlow (-s)) (z₂ s) =
          deriv (V.g μ₁ (xFlow (-s))) ξ * (z₁ s - z₂ s) := by
        rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_s.ne')]
      have hpos_diff : 0 ≤ V.g μ₁ (xFlow (-s)) (z₁ s) - V.g μ₁ (xFlow (-s)) (z₂ s) := by
        rw [hslope_eq]
        exact mul_nonneg hderiv_pos.le (sub_pos.mpr hlt_s).le
      linarith
    have hpos_T : 0 < z₁ T - z₂ T := sub_pos.mpr (hall T (min_le_left _ _))
    have hbot_zero : Tendsto (fun s ↦ z₁ s - z₂ s) atBot (𝓝 0) := by
      simpa [hs_eq] using hz₁_bot.sub hz₂_bot
    have hle_zero : z₁ T - z₂ T ≤ 0 := by
      refine ge_of_tendsto hbot_zero ?_
      filter_upwards [eventually_le_atBot T] with s hs
      exact hdiff_anti hs (mem_Iic.mpr le_rfl) hs
    linarith
  have hS_closed : IsClosed S := isClosed_Iic.inter (isClosed_le hz₁_cont hz₂_cont)
  have hS_bdd : BddAbove S := ⟨s₀, fun _ hs ↦ hs.1⟩
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < s₀ := lt_of_le_of_ne ht₀_mem.1 fun heq_t ↦ by
    have h2 := ht₀_mem.2
    have hlt_s0 : z₂ s₀ < z₁ s₀ := by
      dsimp only [z₁, z₂, s₀]; rw [neg_neg]; exact hlt₀
    rw [heq_t] at h2
    linarith
  have hgt_Ioc : ∀ s ∈ Set.Ioc t₀ s₀, z₂ s < z₁ s := by
    intro s hs
    by_contra hle_s
    have hmem : s ∈ S := ⟨hs.2, not_lt.mp hle_s⟩
    have hsup := le_csSup hS_bdd hmem
    linarith [hs.1]
  have hz_eq_t₀ : z₁ t₀ = z₂ t₀ := by
    have hge : z₂ t₀ ≤ z₁ t₀ := by
      have htend : Tendsto (fun s ↦ z₁ s - z₂ s) (𝓝[>] t₀) (𝓝 (z₁ t₀ - z₂ t₀)) :=
        (hz₁_cont.sub hz₂_cont).continuousAt.continuousWithinAt
      have hpos : ∀ᶠ s in 𝓝[>] t₀, 0 ≤ z₁ s - z₂ s := by
        filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
        exact (sub_pos.mpr (hgt_Ioc s ⟨hs.1, hs.2.le⟩)).le
      have h0 : 0 ≤ z₁ t₀ - z₂ t₀ := ge_of_tendsto htend hpos
      linarith
    exact le_antisymm ht₀_mem.2 hge
  obtain ⟨K, _, hLip⟩ := exists_lipschitz_in_y hreg hμ₁
  have hle_gron : z₁ s₀ - z₂ s₀ ≤ (z₁ t₀ - z₂ t₀) * Real.exp (∫ _ in t₀..s₀, K) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul ht₀_lt.le
      (hz₁_cont.sub hz₂_cont).continuousOn continuousOn_const intervalIntegrable_const
      (fun s _ ↦ (hz₁_d s).sub (hz₂_d s)) (fun s hs ↦ by
        have hmono_s : V.g μ₂ (xFlow (-s)) (z₂ s) ≤ V.g μ₁ (xFlow (-s)) (z₂ s) :=
          hmono (xFlow (-s)) (Ioo_subset_Icc_self (hxFlow.mem_Ioo (-s))) (z₂ s) hμ₁ hμ₂ hle
        have hlt_s : z₂ s < z₁ s := hgt_Ioc s ⟨hs.1, hs.2.le⟩
        have hlip_s := hLip (xFlow (-s)) (Ioo_subset_Icc_self (hxFlow.mem_Ioo (-s))) (z₁ s) (z₂ s)
        rw [abs_of_pos (sub_pos.mpr hlt_s)] at hlip_s
        have h2 :=
          (neg_le_abs (V.g μ₁ (xFlow (-s)) (z₁ s) - V.g μ₁ (xFlow (-s)) (z₂ s))).trans hlip_s
        dsimp only [Pi.sub_apply]
        linarith)
  rw [hz_eq_t₀, sub_self, zero_mul] at hle_gron
  have hpos_s₀ : 0 < z₁ s₀ - z₂ s₀ := by
    dsimp only [z₁, z₂, s₀]; rw [neg_neg]; exact sub_pos.mpr hlt₀
  linarith

/-- Monotonicity of the winding number `w_μ` in the parameter `μ` under assumption `(d)`. -/
theorem windingNumber_monotoneOn {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) (hhet : IsHeteroclinicCylinderFlow V xFlow) :
    MonotoneOn (windingNumber V xFlow sMinus y₀) V.I := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  obtain ⟨hlim₁, hcases₁⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ₁
  obtain ⟨hlim₂, hcases₂⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ₂
  have horb : ∀ τ : ℝ, unstableSaddleOrbit V xFlow sMinus μ₂ τ ≤
      unstableSaddleOrbit V xFlow sMinus μ₁ τ :=
    fun τ ↦ antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ hμ₁ hμ₂ hle
  have hlim_le : Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ₂) ≤
      Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ₁) :=
    le_of_tendsto_of_tendsto hlim₂ hlim₁ (Eventually.of_forall horb)
  obtain ⟨hs1_2, _, _⟩ := heq.fund_right μ₂ hμ₂
  obtain ⟨_, _, hn3_1⟩ := heq.fund_right μ₁ hμ₁
  have hw₁_ub : Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ₁) <
      y₀ + 2 * Real.pi - 2 * Real.pi * (windingNumber V xFlow sMinus y₀ μ₁ : ℝ) := by
    change _ < y₀ + 2 * Real.pi - 2 * Real.pi * (kPlus V xFlow sMinus y₀ μ₁ : ℝ)
    rcases hcases₁ with hN | hS
    · rw [hN]; linarith
    · rw [hS]; linarith [(heq.fund_right μ₁ hμ₁).2.1]
  have hw₂_lb : y₀ - 2 * Real.pi * (windingNumber V xFlow sMinus y₀ μ₂ : ℝ) ≤
      Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ₂) := by
    change y₀ - 2 * Real.pi * (kPlus V xFlow sMinus y₀ μ₂ : ℝ) ≤ _
    rcases hcases₂ with hN | hS
    · rw [hN]; linarith [(heq.fund_right μ₂ hμ₂).2.1]
    · rw [hS]; linarith
  have hpi : 2 * Real.pi * ((windingNumber V xFlow sMinus y₀ μ₁ - 1 : ℤ) : ℝ) <
      2 * Real.pi * (windingNumber V xFlow sMinus y₀ μ₂ : ℝ) := by
    push_cast; linarith
  have hltR : ((windingNumber V xFlow sMinus y₀ μ₁ - 1 : ℤ) : ℝ) <
      (windingNumber V xFlow sMinus y₀ μ₂ : ℝ) :=
    (mul_lt_mul_iff_right₀ Real.two_pi_pos).mp hpi
  have hltZ : windingNumber V xFlow sMinus y₀ μ₁ - 1 < windingNumber V xFlow sMinus y₀ μ₂ := by
    exact_mod_cast hltR
  omega

end

end Papers.arxiv_2112_00073
