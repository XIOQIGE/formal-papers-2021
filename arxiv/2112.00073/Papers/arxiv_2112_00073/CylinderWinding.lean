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

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.CylinderFlows

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2112_00073.AsymptoticManifolds

/-!
# Saddle Orbits, Winding Numbers, and Barrier Equivalences on Finite Cylinders

This module formalizes Sections 3.1–3.2 (uniqueness of saddle orbits, winding numbers, and
Proposition 3.1) of Kiessling, Ling, and Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Canonical saddle orbits and uniqueness**: `unstableSaddleOrbit`, `stableSaddleOrbit`,
   existence via `AsymptoticManifolds`, and transverse-hyperbolicity uniqueness
   `isUniqueUnstableSaddle_of_hasCylinderEquilibria` /
   `isUniqueStableSaddle_of_hasCylinderEquilibria`.
2. **Winding number and Proposition 3.1 (`prop_eq_k`)**: `kPlus`, `kMinus`, `windingNumber`,
   `IsSaddlesConnector`, equality `kPlus = kMinus`, and winding-number barrier equivalences.

## Main declarations

* `unstableSaddleOrbit`, `stableSaddleOrbit`,
  `isUniqueUnstableSaddle_of_hasCylinderEquilibria`,
  `isUniqueStableSaddle_of_hasCylinderEquilibria`.
* `kPlus`, `kMinus`, `windingNumber`, `IsSaddlesConnector`, `prop_eq_k`.
* `isSaddlesConnector_iff_tendsto_top`, `isSaddlesConnector_windingNumber_of_tendsto`,
  `windingNumber_eq_of_tendsto_nPlus`, `windingNumber_le_iff`, `le_windingNumber_iff`,
  `lt_windingNumber_iff`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Sections 3.1–3.2:
  Proposition `\label{eq k prop}` (Prop. 3.1) and Definition `\label{winding number def}`
  (Def. 3.2).
-/

@[expose] public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Canonical Unstable and Stable Saddle Orbits -/

/-- Canonical unstable saddle orbit `y^-_μ` solving `y' = g_μ(x(τ), y)` with `y(-∞) = s^-_μ`. -/
def unstableSaddleOrbit (V : CylinderVectorField) (xFlow sMinus : ℝ → ℝ) (μ : ℝ) : ℝ → ℝ :=
  Classical.epsilon (fun y ↦ IsUnstableSaddleOrbit V xFlow sMinus μ y)

lemma unstableSaddleOrbit_def (V : CylinderVectorField) (xFlow sMinus : ℝ → ℝ) (μ : ℝ) :
    unstableSaddleOrbit V xFlow sMinus μ =
      Classical.epsilon (fun y ↦ IsUnstableSaddleOrbit V xFlow sMinus μ y) := rfl

/-- Canonical stable saddle orbit `y^+_μ` solving `y' = g_μ(x(τ), y)` with `y(+∞) = s^+_μ`. -/
def stableSaddleOrbit (V : CylinderVectorField) (xFlow sPlus : ℝ → ℝ) (μ : ℝ) : ℝ → ℝ :=
  Classical.epsilon (fun y ↦ IsStableSaddleOrbit V xFlow sPlus μ y)

lemma stableSaddleOrbit_def (V : CylinderVectorField) (xFlow sPlus : ℝ → ℝ) (μ : ℝ) :
    stableSaddleOrbit V xFlow sPlus μ =
      Classical.epsilon (fun y ↦ IsStableSaddleOrbit V xFlow sPlus μ y) := rfl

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

theorem exists_unstableSaddleOrbit_of_hasCylinderEquilibria {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) :
    ∃ y : ℝ → ℝ, IsUnstableSaddleOrbit V xFlow sMinus μ y := by
  obtain ⟨K, _, hLip⟩ := exists_lipschitz_in_y hreg hμ
  exact exists_unstable_orbit_of_deriv_neg
    (continuous_iff_continuousAt.mpr fun τ ↦ (hxFlow.hasDeriv τ).continuousAt)
    hxFlow.tendsto_bot (g_cont_of_reg hreg hμ) (g_diff_of_reg hreg hμ)
    (g_dy_contAt_of_reg hreg hμ V.xMinus (sMinus μ))
    ⟨K, fun τ y₁ y₂ ↦ hLip (xFlow τ) (Ioo_subset_Icc_self (hxFlow.mem_Ioo τ)) y₁ y₂⟩
    ((heq.eq_left_iff μ hμ (sMinus μ)).mpr (Or.inr rfl)) (heq.deriv_sMinus_neg μ hμ)

theorem exists_stableSaddleOrbit_of_hasCylinderEquilibria {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) :
    ∃ y : ℝ → ℝ, IsStableSaddleOrbit V xFlow sPlus μ y := by
  obtain ⟨K, _, hLip⟩ := exists_lipschitz_in_y hreg hμ
  exact exists_stable_orbit_of_deriv_pos
    (continuous_iff_continuousAt.mpr fun τ ↦ (hxFlow.hasDeriv τ).continuousAt)
    hxFlow.tendsto_top (g_cont_of_reg hreg hμ) (g_diff_of_reg hreg hμ)
    (g_dy_contAt_of_reg hreg hμ V.xPlus (sPlus μ))
    ⟨K, fun τ y₁ y₂ ↦ hLip (xFlow τ) (Ioo_subset_Icc_self (hxFlow.mem_Ioo τ)) y₁ y₂⟩
    ((heq.eq_right_iff μ hμ (sPlus μ)).mpr (Or.inl rfl)) (heq.deriv_sPlus_pos μ hμ)

theorem unstableSaddleOrbit_spec {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I) :
    IsUnstableSaddleOrbit V xFlow sMinus μ (unstableSaddleOrbit V xFlow sMinus μ) :=
  Classical.epsilon_spec (exists_unstableSaddleOrbit_of_hasCylinderEquilibria hreg hxFlow heq hμ)

theorem stableSaddleOrbit_spec {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I) :
    IsStableSaddleOrbit V xFlow sPlus μ (stableSaddleOrbit V xFlow sPlus μ) :=
  Classical.epsilon_spec (exists_stableSaddleOrbit_of_hasCylinderEquilibria hreg hxFlow heq hμ)

lemma unstableSaddleOrbit_hasDerivAt {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I) (τ : ℝ) :
    HasDerivAt (unstableSaddleOrbit V xFlow sMinus μ)
      (V.g μ (xFlow τ) (unstableSaddleOrbit V xFlow sMinus μ τ)) τ :=
  (unstableSaddleOrbit_spec hreg hxFlow heq hμ).1 τ

lemma unstableSaddleOrbit_tendsto {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I) :
    Tendsto (unstableSaddleOrbit V xFlow sMinus μ) atBot (𝓝 (sMinus μ)) :=
  (unstableSaddleOrbit_spec hreg hxFlow heq hμ).2

lemma stableSaddleOrbit_hasDerivAt {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I) (τ : ℝ) :
    HasDerivAt (stableSaddleOrbit V xFlow sPlus μ)
      (V.g μ (xFlow τ) (stableSaddleOrbit V xFlow sPlus μ τ)) τ :=
  (stableSaddleOrbit_spec hreg hxFlow heq hμ).1 τ

lemma stableSaddleOrbit_tendsto {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I) :
    Tendsto (stableSaddleOrbit V xFlow sPlus μ) atTop (𝓝 (sPlus μ)) :=
  (stableSaddleOrbit_spec hreg hxFlow heq hμ).2

private lemma mvt_diff_nonpos_of_deriv_nonpos {g : ℝ → ℝ} (hg : ∀ y, DifferentiableAt ℝ g y)
    {y₁ y₂ : ℝ} (hderiv : ∀ ξ ∈ Set.uIcc y₁ y₂, deriv g ξ ≤ 0) :
    (y₁ - y₂) * (g y₁ - g y₂) ≤ 0 := by
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope g hlt
      (continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt).continuousOn
      (fun y _ ↦ (hg y).differentiableWithinAt)
    have hξ' : ξ ∈ Set.uIcc y₁ y₂ := by
      rw [Set.uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hξ_mem
    have hslope : g y₂ - g y₁ = deriv g ξ * (y₂ - y₁) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hprod : (y₁ - y₂) * (g y₁ - g y₂) = deriv g ξ * (y₁ - y₂) ^ 2 := by
      rw [show g y₁ - g y₂ = -(g y₂ - g y₁) by ring, hslope]; ring
    rw [hprod]
    exact mul_nonpos_of_nonpos_of_nonneg (hderiv ξ hξ') (sq_nonneg _)
  · simp
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope g hgt
      (continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt).continuousOn
      (fun y _ ↦ (hg y).differentiableWithinAt)
    have hξ' : ξ ∈ Set.uIcc y₁ y₂ := by
      rw [Set.uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hξ_mem
    have hslope : g y₁ - g y₂ = deriv g ξ * (y₁ - y₂) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    have hprod : (y₁ - y₂) * (g y₁ - g y₂) = deriv g ξ * (y₁ - y₂) ^ 2 := by
      rw [hslope]; ring
    rw [hprod]
    exact mul_nonpos_of_nonpos_of_nonneg (hderiv ξ hξ') (sq_nonneg _)

private lemma mvt_diff_nonneg_of_deriv_nonneg {g : ℝ → ℝ} (hg : ∀ y, DifferentiableAt ℝ g y)
    {y₁ y₂ : ℝ} (hderiv : ∀ ξ ∈ Set.uIcc y₁ y₂, 0 ≤ deriv g ξ) :
    0 ≤ (y₁ - y₂) * (g y₁ - g y₂) := by
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope g hlt
      (continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt).continuousOn
      (fun y _ ↦ (hg y).differentiableWithinAt)
    have hξ' : ξ ∈ Set.uIcc y₁ y₂ := by
      rw [Set.uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hξ_mem
    have hslope : g y₂ - g y₁ = deriv g ξ * (y₂ - y₁) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hprod : (y₁ - y₂) * (g y₁ - g y₂) = deriv g ξ * (y₁ - y₂) ^ 2 := by
      rw [show g y₁ - g y₂ = -(g y₂ - g y₁) by ring, hslope]; ring
    rw [hprod]
    exact mul_nonneg (hderiv ξ hξ') (sq_nonneg _)
  · simp
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope g hgt
      (continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt).continuousOn
      (fun y _ ↦ (hg y).differentiableWithinAt)
    have hξ' : ξ ∈ Set.uIcc y₁ y₂ := by
      rw [Set.uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hξ_mem
    have hslope : g y₁ - g y₂ = deriv g ξ * (y₁ - y₂) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    have hprod : (y₁ - y₂) * (g y₁ - g y₂) = deriv g ξ * (y₁ - y₂) ^ 2 := by
      rw [hslope]; ring
    rw [hprod]
    exact mul_nonneg (hderiv ξ hξ') (sq_nonneg _)

theorem isUniqueUnstableSaddle_of_hasCylinderEquilibria {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I) :
    IsUniqueUnstableSaddle V xFlow sMinus μ (unstableSaddleOrbit V xFlow sMinus μ) := by
  intro k y hy_deriv hy_bot
  set c : ℝ := sMinus μ + 2 * Real.pi * k
  have hd_neg : deriv (V.g μ V.xMinus) c < 0 := by
    rw [show c = sMinus μ + 2 * Real.pi * k from rfl, deriv_shift_periodic hreg hμ]
    exact heq.deriv_sMinus_neg μ hμ
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (g_dy_contAt_of_reg hreg hμ V.xMinus c) (-deriv (V.g μ V.xMinus) c / 2) (by linarith)
  have hy₀_shift_d : ∀ τ : ℝ, HasDerivAt (fun t ↦ unstableSaddleOrbit V xFlow sMinus μ t +
      2 * Real.pi * k) (V.g μ (xFlow τ) (unstableSaddleOrbit V xFlow sMinus μ τ +
      2 * Real.pi * k)) τ :=
    hasDerivAt_shift_two_pi hreg hμ k (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ)
  have hy₀_shift_bot : Tendsto (fun t ↦ unstableSaddleOrbit V xFlow sMinus μ t + 2 * Real.pi * k)
      atBot (𝓝 c) :=
    (unstableSaddleOrbit_tendsto hreg hxFlow heq hμ).add_const (2 * Real.pi * k)
  let y₂ : ℝ → ℝ := fun t ↦ unstableSaddleOrbit V xFlow sMinus μ t + 2 * Real.pi * k
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
    (hxFlow.tendsto_bot.eventually (Metric.ball_mem_nhds V.xMinus hδ))
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp (hy_bot.eventually (Metric.ball_mem_nhds c hδ))
  obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp (hy₀_shift_bot.eventually (Metric.ball_mem_nhds c hδ))
  let T : ℝ := min T₁ (min T₂ T₃)
  have hE_diff : ∀ τ : ℝ, HasDerivAt (fun t ↦ (y t - y₂ t) ^ 2)
      (2 * ((y τ - y₂ τ) * (V.g μ (xFlow τ) (y τ) - V.g μ (xFlow τ) (y₂ τ)))) τ := fun τ ↦ by
    have hdiff := (hy_deriv τ).sub (hy₀_shift_d τ)
    refine ((hdiff.mul hdiff).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp [y₂]; ring)
    dsimp [y₂]
    ring
  have hE_anti : AntitoneOn (fun t ↦ (y t - y₂ t) ^ 2) (Set.Iic T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic T)
      (continuous_iff_continuousAt.mpr fun t ↦ (hE_diff t).continuousAt).continuousOn
      (fun t _ ↦ (hE_diff t).hasDerivWithinAt) (fun t ht ↦ ?_)
    have htT : t ≤ T := interior_subset ht
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
    refine mvt_diff_nonpos_of_deriv_nonpos (g_diff_of_reg hreg hμ (xFlow t)) fun ξ hξ ↦ ?_
    have hdist_x : dist (xFlow t) V.xMinus < δ := hT₁ t (htT.trans (min_le_left _ _))
    have hdist_1 : dist (y t) c < δ :=
      hT₂ t (htT.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hdist_2 : dist (y₂ t) c < δ :=
      hT₃ t (htT.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hdist_ξ : dist ξ c < δ := by
      rw [Real.dist_eq] at hdist_1 hdist_2 ⊢
      rcases Set.mem_uIcc.mp hξ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact abs_lt.mpr ⟨(abs_lt.mp hdist_1).1.trans_le (by linarith),
          (by linarith : ξ - c ≤ y₂ t - c).trans_lt (abs_lt.mp hdist_2).2⟩
      · exact abs_lt.mpr ⟨(abs_lt.mp hdist_2).1.trans_le (by linarith),
          (by linarith : ξ - c ≤ y t - c).trans_lt (abs_lt.mp hdist_1).2⟩
    have hdist_p : dist (xFlow t, ξ) (V.xMinus, c) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hdist_x hdist_ξ
    have hlt := hball hdist_p
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hE_bot : Tendsto (fun t ↦ (y t - y₂ t) ^ 2) atBot (𝓝 0) := by
    simpa using ((hy_bot.sub hy₀_shift_bot).pow 2)
  have heq_T : y T = y₂ T := by
    have hle : (y T - y₂ T) ^ 2 ≤ 0 := by
      refine ge_of_tendsto hE_bot ?_
      filter_upwards [eventually_le_atBot T] with t ht
      exact hE_anti ht (mem_Iic.mpr le_rfl) ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  exact eqOn_of_eq_at hreg hxFlow hμ hy_deriv hy₀_shift_d heq_T

theorem isUniqueStableSaddle_of_hasCylinderEquilibria {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I) :
    IsUniqueStableSaddle V xFlow sPlus μ (stableSaddleOrbit V xFlow sPlus μ) := by
  intro k y hy_deriv hy_top
  set c : ℝ := sPlus μ + 2 * Real.pi * k
  have hd_pos : 0 < deriv (V.g μ V.xPlus) c := by
    rw [show c = sPlus μ + 2 * Real.pi * k from rfl, deriv_shift_periodic hreg hμ]
    exact heq.deriv_sPlus_pos μ hμ
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (g_dy_contAt_of_reg hreg hμ V.xPlus c) (deriv (V.g μ V.xPlus) c / 2) (by linarith)
  have hy₀_shift_d : ∀ τ : ℝ, HasDerivAt (fun t ↦ stableSaddleOrbit V xFlow sPlus μ t +
      2 * Real.pi * k) (V.g μ (xFlow τ) (stableSaddleOrbit V xFlow sPlus μ τ +
      2 * Real.pi * k)) τ :=
    hasDerivAt_shift_two_pi hreg hμ k (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ)
  have hy₀_shift_top : Tendsto (fun t ↦ stableSaddleOrbit V xFlow sPlus μ t + 2 * Real.pi * k)
      atTop (𝓝 c) :=
    (stableSaddleOrbit_tendsto hreg hxFlow heq hμ).add_const (2 * Real.pi * k)
  let y₂ : ℝ → ℝ := fun t ↦ stableSaddleOrbit V xFlow sPlus μ t + 2 * Real.pi * k
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hxFlow.tendsto_top.eventually (Metric.ball_mem_nhds V.xPlus hδ))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hy_top.eventually (Metric.ball_mem_nhds c hδ))
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hy₀_shift_top.eventually (Metric.ball_mem_nhds c hδ))
  let T : ℝ := max T₁ (max T₂ T₃)
  have hE_diff : ∀ τ : ℝ, HasDerivAt (fun t ↦ (y t - y₂ t) ^ 2)
      (2 * ((y τ - y₂ τ) * (V.g μ (xFlow τ) (y τ) - V.g μ (xFlow τ) (y₂ τ)))) τ := fun τ ↦ by
    have hdiff := (hy_deriv τ).sub (hy₀_shift_d τ)
    refine ((hdiff.mul hdiff).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp [y₂]; ring)
    dsimp [y₂]
    ring
  have hE_mono : MonotoneOn (fun t ↦ (y t - y₂ t) ^ 2) (Set.Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (continuous_iff_continuousAt.mpr fun t ↦ (hE_diff t).continuousAt).continuousOn
      (fun t _ ↦ (hE_diff t).hasDerivWithinAt) (fun t ht ↦ ?_)
    have hTt : T ≤ t := interior_subset ht
    refine mul_nonneg (by norm_num) ?_
    refine mvt_diff_nonneg_of_deriv_nonneg (g_diff_of_reg hreg hμ (xFlow t)) fun ξ hξ ↦ ?_
    have hdist_x : dist (xFlow t) V.xPlus < δ := hT₁ t ((le_max_left _ _).trans hTt)
    have hdist_1 : dist (y t) c < δ :=
      hT₂ t (((le_max_left _ _).trans (le_max_right _ _)).trans hTt)
    have hdist_2 : dist (y₂ t) c < δ :=
      hT₃ t (((le_max_right _ _).trans (le_max_right _ _)).trans hTt)
    have hdist_ξ : dist ξ c < δ := by
      rw [Real.dist_eq] at hdist_1 hdist_2 ⊢
      rcases Set.mem_uIcc.mp hξ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact abs_lt.mpr ⟨(abs_lt.mp hdist_1).1.trans_le (by linarith),
          (by linarith : ξ - c ≤ y₂ t - c).trans_lt (abs_lt.mp hdist_2).2⟩
      · exact abs_lt.mpr ⟨(abs_lt.mp hdist_2).1.trans_le (by linarith),
          (by linarith : ξ - c ≤ y t - c).trans_lt (abs_lt.mp hdist_1).2⟩
    have hdist_p : dist (xFlow t, ξ) (V.xPlus, c) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hdist_x hdist_ξ
    have hlt := hball hdist_p
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hE_top : Tendsto (fun t ↦ (y t - y₂ t) ^ 2) atTop (𝓝 0) := by
    simpa using ((hy_top.sub hy₀_shift_top).pow 2)
  have heq_T : y T = y₂ T := by
    have hle : (y T - y₂ T) ^ 2 ≤ 0 := by
      refine ge_of_tendsto hE_top ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hE_mono (mem_Ici.mpr le_rfl) ht ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  exact eqOn_of_eq_at hreg hxFlow hμ hy_deriv hy₀_shift_d heq_T

/-! ### 2. Winding Numbers, Proposition 3.1, and Barrier Equivalences -/

/-- Winding index `k^+_μ` of `W^-_μ` defined by `y^-_μ(+∞) ∈ {s^+_μ, n^+_μ} - 2π k^+_μ`. -/
def kPlus (V : CylinderVectorField) (xFlow sMinus : ℝ → ℝ) (y₀ μ : ℝ) : ℤ :=
  -toIcoDiv Real.two_pi_pos y₀ (Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ))

lemma kPlus_def (V : CylinderVectorField) (xFlow sMinus : ℝ → ℝ) (y₀ μ : ℝ) :
    kPlus V xFlow sMinus y₀ μ =
      -toIcoDiv Real.two_pi_pos y₀
        (Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ)) := rfl

/-- Winding index `k^-_μ` of `W^+_μ` defined by `y^+_μ(-∞) ∈ {n^-_μ, s^-_μ} + 2π k^-_μ`. -/
def kMinus (V : CylinderVectorField) (xFlow sPlus : ℝ → ℝ) (y₀ μ : ℝ) : ℤ :=
  toIcoDiv Real.two_pi_pos y₀ (Filter.limUnder atBot (stableSaddleOrbit V xFlow sPlus μ))

lemma kMinus_def (V : CylinderVectorField) (xFlow sPlus : ℝ → ℝ) (y₀ μ : ℝ) :
    kMinus V xFlow sPlus y₀ μ =
      toIcoDiv Real.two_pi_pos y₀
        (Filter.limUnder atBot (stableSaddleOrbit V xFlow sPlus μ)) := rfl

/-- Winding number `w_μ := k^+_μ` of the unstable/stable saddle manifold at parameter `μ`. -/
def windingNumber (V : CylinderVectorField) (xFlow sMinus : ℝ → ℝ) (y₀ μ : ℝ) : ℤ :=
  kPlus V xFlow sMinus y₀ μ

lemma windingNumber_def (V : CylinderVectorField) (xFlow sMinus : ℝ → ℝ) (y₀ μ : ℝ) :
    windingNumber V xFlow sMinus y₀ μ = kPlus V xFlow sMinus y₀ μ := rfl

/-- Predicate expressing that `W^-_μ` and `W^+_μ` coincide as a saddles connector with winding
number `N` (`y^-_μ + 2π N = y^+_μ`). -/
def IsSaddlesConnector (V : CylinderVectorField) (xFlow sMinus sPlus : ℝ → ℝ) (μ : ℝ)
    (N : ℤ) : Prop :=
  ∀ τ : ℝ, unstableSaddleOrbit V xFlow sMinus μ τ + 2 * Real.pi * N =
    stableSaddleOrbit V xFlow sPlus μ τ

lemma isSaddlesConnector_def (V : CylinderVectorField) (xFlow sMinus sPlus : ℝ → ℝ) (μ : ℝ)
    (N : ℤ) :
    IsSaddlesConnector V xFlow sMinus sPlus μ N ↔
      ∀ τ : ℝ, unstableSaddleOrbit V xFlow sMinus μ τ + 2 * Real.pi * N =
        stableSaddleOrbit V xFlow sPlus μ τ := Iff.rfl

private lemma toIcoDiv_eq_of_mem_Ico {a y₀ L : ℝ} (ha : a ∈ Set.Ico y₀ (y₀ + 2 * Real.pi))
    (k : ℤ) (hL : L = a + 2 * Real.pi * k) :
    toIcoDiv Real.two_pi_pos y₀ L = k := by
  refine toIcoDiv_eq_of_sub_zsmul_mem_Ico Real.two_pi_pos ?_
  have hsub : L - k • (2 * Real.pi) = a := by
    rw [hL, zsmul_eq_mul]
    ring
  rwa [hsub]

private lemma eq_of_angle_eq_eq {x y₀ L : ℝ} (hx : x ∈ Set.Ico y₀ (y₀ + 2 * Real.pi))
    (hang : (L : Real.Angle) = (x : Real.Angle)) :
    ∃ k : ℤ, L = x + 2 * Real.pi * k ∧ toIcoDiv Real.two_pi_pos y₀ L = k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hL : L = x + 2 * Real.pi * k := by linarith
  exact ⟨k, hL, toIcoDiv_eq_of_mem_Ico hx k hL⟩

theorem unstableSaddleOrbit_tendsto_top {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hhet : IsHeteroclinicCylinderFlow V xFlow) {μ : ℝ} (hμ : μ ∈ V.I) :
    Tendsto (unstableSaddleOrbit V xFlow sMinus μ) atTop
        (𝓝 (Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ))) ∧
      (Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ) =
          nPlus μ - 2 * Real.pi * kPlus V xFlow sMinus y₀ μ ∨
        Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ) =
          sPlus μ - 2 * Real.pi * kPlus V xFlow sMinus y₀ μ) := by
  obtain ⟨Lp, hzero, hlim⟩ := (hhet μ hμ _ (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ)).2
  have hlim_eq : Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ) = Lp :=
    hlim.limUnder_eq
  rw [hlim_eq]
  refine ⟨hlim, ?_⟩
  obtain ⟨hs1, hs2, hn3⟩ := heq.fund_right μ hμ
  rcases (heq.eq_right_iff μ hμ Lp).mp hzero with hS | hN
  · right
    obtain ⟨m, hm, hdiv⟩ := eq_of_angle_eq_eq ⟨hs1, hs2.trans hn3⟩ hS
    have hk : kPlus V xFlow sMinus y₀ μ = -m := by
      rw [kPlus_def, hlim_eq, hdiv]
    rw [hk, Int.cast_neg, mul_neg, sub_neg_eq_add]
    exact hm
  · left
    obtain ⟨m, hm, hdiv⟩ := eq_of_angle_eq_eq ⟨(hs1.trans_lt hs2).le, hn3⟩ hN
    have hk : kPlus V xFlow sMinus y₀ μ = -m := by
      rw [kPlus_def, hlim_eq, hdiv]
    rw [hk, Int.cast_neg, mul_neg, sub_neg_eq_add]
    exact hm

theorem stableSaddleOrbit_tendsto_bot {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hhet : IsHeteroclinicCylinderFlow V xFlow) {μ : ℝ} (hμ : μ ∈ V.I) :
    Tendsto (stableSaddleOrbit V xFlow sPlus μ) atBot
        (𝓝 (Filter.limUnder atBot (stableSaddleOrbit V xFlow sPlus μ))) ∧
      (Filter.limUnder atBot (stableSaddleOrbit V xFlow sPlus μ) =
          nMinus μ + 2 * Real.pi * kMinus V xFlow sPlus y₀ μ ∨
        Filter.limUnder atBot (stableSaddleOrbit V xFlow sPlus μ) =
          sMinus μ + 2 * Real.pi * kMinus V xFlow sPlus y₀ μ) := by
  obtain ⟨Lm, hzero, hlim⟩ := (hhet μ hμ _ (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ)).1
  have hlim_eq : Filter.limUnder atBot (stableSaddleOrbit V xFlow sPlus μ) = Lm :=
    hlim.limUnder_eq
  rw [hlim_eq]
  refine ⟨hlim, ?_⟩
  obtain ⟨hn1, hn2, hs3⟩ := heq.fund_left μ hμ
  rcases (heq.eq_left_iff μ hμ Lm).mp hzero with hN | hS
  · left
    obtain ⟨m, hm, hdiv⟩ := eq_of_angle_eq_eq ⟨hn1, hn2.trans hs3⟩ hN
    have hk : kMinus V xFlow sPlus y₀ μ = m := by
      rw [kMinus_def, hlim_eq, hdiv]
    rw [hk]
    exact hm
  · right
    obtain ⟨m, hm, hdiv⟩ := eq_of_angle_eq_eq ⟨(hn1.trans_lt hn2).le, hs3⟩ hS
    have hk : kMinus V xFlow sPlus y₀ μ = m := by
      rw [kMinus_def, hlim_eq, hdiv]
    rw [hk]
    exact hm

/-- Proposition 3.1 (`eq k prop`): `k^+_μ = k^-_μ`. -/
theorem prop_eq_k {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hhet : IsHeteroclinicCylinderFlow V xFlow) {μ : ℝ} (hμ : μ ∈ V.I) :
    kPlus V xFlow sMinus y₀ μ = kMinus V xFlow sPlus y₀ μ := by
  set k := kPlus V xFlow sMinus y₀ μ
  set yM := unstableSaddleOrbit V xFlow sMinus μ
  set yP := stableSaddleOrbit V xFlow sPlus μ
  obtain ⟨hlim_top, hL_cases⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ
  obtain ⟨hlim_bot, hM_cases⟩ := stableSaddleOrbit_tendsto_bot hreg hxFlow heq hhet hμ
  rcases hL_cases with hN | hS
  · have hshift1_d := hasDerivAt_shift_two_pi hreg hμ k
      (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ)
    have hshift0_d := hasDerivAt_shift_two_pi hreg hμ (k - 1)
      (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ)
    have hshift1_top : Tendsto (fun τ ↦ yM τ + 2 * Real.pi * k) atTop (𝓝 (nPlus μ)) := by
      simpa [yM, k, hN] using hlim_top.add_const (2 * Real.pi * k)
    have hshift0_top :
        Tendsto (fun τ ↦ yM τ + 2 * Real.pi * ((k - 1 : ℤ) : ℝ)) atTop
          (𝓝 (nPlus μ - 2 * Real.pi)) := by
      have heq' : Filter.limUnder atTop yM + 2 * Real.pi * ((k - 1 : ℤ) : ℝ) =
          nPlus μ - 2 * Real.pi := by
        rw [show yM = _ from rfl, hN, show kPlus V xFlow sMinus y₀ μ = k from rfl]
        push_cast; ring
      rw [← heq']
      exact hlim_top.add_const (2 * Real.pi * ((k - 1 : ℤ) : ℝ))
    obtain ⟨hs1, hs2, hn3⟩ := heq.fund_right μ hμ
    have hyP_top := stableSaddleOrbit_tendsto hreg hxFlow heq hμ
    have hlt_large : ∃ τ₀ : ℝ, yM τ₀ + 2 * Real.pi * ((k - 1 : ℤ) : ℝ) < yP τ₀ ∧
        yP τ₀ < yM τ₀ + 2 * Real.pi * k := by
      have h_lo := (tendsto_order.1 (hyP_top.sub hshift0_top)).1 0 (by linarith)
      have h_hi := (tendsto_order.1 (hshift1_top.sub hyP_top)).1 0 (by linarith)
      obtain ⟨τ₀, h1, h2⟩ := (h_lo.and h_hi).exists
      exact ⟨τ₀, by linarith, by linarith⟩
    obtain ⟨τ₀, hlo0, hhi0⟩ := hlt_large
    have hlo_all : ∀ τ : ℝ, yM τ + 2 * Real.pi * ((k - 1 : ℤ) : ℝ) < yP τ :=
      lt_of_lt_at hreg hxFlow hμ hshift0_d (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ) hlo0
    have hhi_all : ∀ τ : ℝ, yP τ < yM τ + 2 * Real.pi * k :=
      lt_of_lt_at hreg hxFlow hμ (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ) hshift1_d hhi0
    have hyM_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq hμ
    have hbot_lo : sMinus μ + 2 * Real.pi * ((k - 1 : ℤ) : ℝ) ≤
        Filter.limUnder atBot yP :=
      le_of_tendsto_of_tendsto (hyM_bot.add_const _) hlim_bot
        (Eventually.of_forall fun τ ↦ (hlo_all τ).le)
    have hbot_hi : Filter.limUnder atBot yP ≤ sMinus μ + 2 * Real.pi * k :=
      le_of_tendsto_of_tendsto hlim_bot (hyM_bot.add_const _)
        (Eventually.of_forall fun τ ↦ (hhi_all τ).le)
    rcases hM_cases with hN_bot | hS_bot
    · obtain ⟨hn1, hn2, hs3⟩ := heq.fund_left μ hμ
      rw [show yP = _ from rfl, hN_bot] at hbot_lo hbot_hi
      have hlt_left : ((k - 1 : ℤ) : ℝ) < (kMinus V xFlow sPlus y₀ μ : ℝ) := by
        have : 2 * Real.pi * ((k - 1 : ℤ) : ℝ) <
            2 * Real.pi * (kMinus V xFlow sPlus y₀ μ : ℝ) := by linarith
        exact (mul_lt_mul_iff_right₀ Real.two_pi_pos).mp this
      have hlt_right : (kMinus V xFlow sPlus y₀ μ : ℝ) < ((k + 1 : ℤ) : ℝ) := by
        have : 2 * Real.pi * (kMinus V xFlow sPlus y₀ μ : ℝ) <
            2 * Real.pi * ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact (mul_lt_mul_iff_right₀ Real.two_pi_pos).mp this
      have h1 : k - 1 < kMinus V xFlow sPlus y₀ μ := by exact_mod_cast hlt_left
      have h2 : kMinus V xFlow sPlus y₀ μ < k + 1 := by exact_mod_cast hlt_right
      omega
    · exfalso
      have huniq := isUniqueUnstableSaddle_of_hasCylinderEquilibria hreg hxFlow heq hμ
      have hbot' : Tendsto yP atBot (𝓝 (sMinus μ + 2 * Real.pi * kMinus V xFlow sPlus y₀ μ)) := by
        simpa [yP, ← hS_bot] using hlim_bot
      have heq_orbits := huniq (kMinus V xFlow sPlus y₀ μ) yP
        (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ) hbot'
      have hyP_lim' : Tendsto yP atTop
          (𝓝 (nPlus μ - 2 * Real.pi * k + 2 * Real.pi * kMinus V xFlow sPlus y₀ μ)) := by
        have ht := hlim_top.add_const (2 * Real.pi * (kMinus V xFlow sPlus y₀ μ : ℝ))
        rw [hN, show kPlus V xFlow sMinus y₀ μ = k from rfl] at ht
        exact ht.congr fun τ ↦ (heq_orbits τ).symm
      have heq_lims := tendsto_nhds_unique hyP_top hyP_lim'
      have hgap : |nPlus μ - sPlus μ| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2pi : nPlus μ - sPlus μ =
          2 * Real.pi * ((k - kMinus V xFlow sPlus y₀ μ : ℤ) : ℝ) := by
        push_cast; linarith
      have hmul : 2 * Real.pi * |((k - kMinus V xFlow sPlus y₀ μ : ℤ) : ℝ)| < 2 * Real.pi := by
        calc
          2 * Real.pi * |((k - kMinus V xFlow sPlus y₀ μ : ℤ) : ℝ)|
              = |2 * Real.pi * ((k - kMinus V xFlow sPlus y₀ μ : ℤ) : ℝ)| := by
                rw [abs_mul, abs_of_pos Real.two_pi_pos]
          _ = |nPlus μ - sPlus μ| := by rw [← h2pi]
          _ < 2 * Real.pi := hgap
      have hlt1 : |((k - kMinus V xFlow sPlus y₀ μ : ℤ) : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
      have habs := abs_lt.mp hlt1
      have h3 : (-1 : ℤ) < k - kMinus V xFlow sPlus y₀ μ ∧ k - kMinus V xFlow sPlus y₀ μ < 1 :=
        ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      have hkd : k = kMinus V xFlow sPlus y₀ μ := by omega
      rw [hkd, sub_self, Int.cast_zero, mul_zero] at h2pi
      linarith
  · have huniq := isUniqueStableSaddle_of_hasCylinderEquilibria hreg hxFlow heq hμ
    have hshift_d := hasDerivAt_shift_two_pi hreg hμ k
      (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ)
    have hshift_top : Tendsto (fun τ ↦ yM τ + 2 * Real.pi * k) atTop (𝓝 (sPlus μ)) := by
      simpa [yM, k, hS] using hlim_top.add_const (2 * Real.pi * k)
    have heq_orbits := huniq 0 (fun τ ↦ yM τ + 2 * Real.pi * k) hshift_d (by simpa using hshift_top)
    have hyP_bot' : Tendsto yP atBot (𝓝 (sMinus μ + 2 * Real.pi * k)) := by
      have h1 := (unstableSaddleOrbit_tendsto hreg hxFlow heq hμ).add_const (2 * Real.pi * k)
      exact h1.congr fun τ ↦ by simpa using heq_orbits τ
    have hL_bot : Filter.limUnder atBot yP = sMinus μ + 2 * Real.pi * k := hyP_bot'.limUnder_eq
    obtain ⟨hn1, hn2, hs3⟩ := heq.fund_left μ hμ
    rw [kMinus_def, hL_bot]
    exact (toIcoDiv_eq_of_mem_Ico ⟨(hn1.trans_lt hn2).le, hs3⟩ k rfl).symm

theorem isSaddlesConnector_iff_tendsto_top {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I)
    (N : ℤ) :
    IsSaddlesConnector V xFlow sMinus sPlus μ N ↔
      Tendsto (unstableSaddleOrbit V xFlow sMinus μ) atTop (𝓝 (sPlus μ - 2 * Real.pi * N)) := by
  constructor
  · intro hconn
    have heq_f : unstableSaddleOrbit V xFlow sMinus μ =
        fun τ ↦ stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N := by
      ext τ; linarith [hconn τ]
    rw [heq_f]
    exact (stableSaddleOrbit_tendsto hreg hxFlow heq hμ).sub_const (2 * Real.pi * N)
  · intro htop τ
    have huniq := isUniqueStableSaddle_of_hasCylinderEquilibria hreg hxFlow heq hμ
    have hshift_d := hasDerivAt_shift_two_pi hreg hμ N
      (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ)
    have hshift_top : Tendsto (fun t ↦ unstableSaddleOrbit V xFlow sMinus μ t + 2 * Real.pi * N)
        atTop (𝓝 (sPlus μ + 2 * Real.pi * (0 : ℤ))) := by
      simpa using htop.add_const (2 * Real.pi * N)
    simpa using huniq 0 _ hshift_d hshift_top τ

theorem isSaddlesConnector_windingNumber_of_tendsto {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I)
    {N : ℤ} (hconn : IsSaddlesConnector V xFlow sMinus sPlus μ N) :
    windingNumber V xFlow sMinus y₀ μ = N := by
  have htop := (isSaddlesConnector_iff_tendsto_top hreg hxFlow heq hμ N).mp hconn
  obtain ⟨hs1, hs2, hn3⟩ := heq.fund_right μ hμ
  rw [windingNumber_def, kPlus_def, htop.limUnder_eq]
  have hdiv := toIcoDiv_eq_of_mem_Ico ⟨hs1, hs2.trans hn3⟩ (-N)
    (show sPlus μ - 2 * Real.pi * N = sPlus μ + 2 * Real.pi * ((-N : ℤ) : ℝ) by
      push_cast; ring)
  rw [hdiv, neg_neg]

theorem windingNumber_eq_of_tendsto_nPlus {V : CylinderVectorField}
    {xFlow : ℝ → ℝ} {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) {μ : ℝ} (hμ : μ ∈ V.I)
    {N : ℤ} (htop : Tendsto (unstableSaddleOrbit V xFlow sMinus μ) atTop
      (𝓝 (nPlus μ - 2 * Real.pi * N))) :
    windingNumber V xFlow sMinus y₀ μ = N := by
  obtain ⟨hs1, hs2, hn3⟩ := heq.fund_right μ hμ
  rw [windingNumber_def, kPlus_def, htop.limUnder_eq]
  have hdiv := toIcoDiv_eq_of_mem_Ico ⟨(hs1.trans_lt hs2).le, hn3⟩ (-N)
    (show nPlus μ - 2 * Real.pi * N = nPlus μ + 2 * Real.pi * ((-N : ℤ) : ℝ) by
      push_cast; ring)
  rw [hdiv, neg_neg]

theorem windingNumber_le_iff {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hhet : IsHeteroclinicCylinderFlow V xFlow) {μ : ℝ} (hμ : μ ∈ V.I) (N : ℤ) :
    windingNumber V xFlow sMinus y₀ μ ≤ N ↔
      sPlus μ - 2 * Real.pi * N ≤
        Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ) := by
  obtain ⟨_, hL_cases⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ
  obtain ⟨hs1, hs2, hn3⟩ := heq.fund_right μ hμ
  change kPlus V xFlow sMinus y₀ μ ≤ N ↔ _
  set w := kPlus V xFlow sMinus y₀ μ
  set L := Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ)
  constructor
  · intro hw
    have hwR : (w : ℝ) ≤ (N : ℝ) := by exact_mod_cast hw
    rcases hL_cases with hN | hS
    · rw [hN]; nlinarith [Real.two_pi_pos]
    · rw [hS]; nlinarith [Real.two_pi_pos]
  · intro hle
    have hL_ub : L ≤ nPlus μ - 2 * Real.pi * w := by
      rcases hL_cases with hN | hS <;> linarith
    have hlt_pi : 2 * Real.pi * (w : ℝ) < 2 * Real.pi * ((N + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hltR : (w : ℝ) < ((N + 1 : ℤ) : ℝ) := (mul_lt_mul_iff_right₀ Real.two_pi_pos).mp hlt_pi
    have hltZ : w < N + 1 := by exact_mod_cast hltR
    omega

theorem le_windingNumber_iff {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hhet : IsHeteroclinicCylinderFlow V xFlow) {μ : ℝ} (hμ : μ ∈ V.I) (N : ℤ) :
    N ≤ windingNumber V xFlow sMinus y₀ μ ↔
      Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ) ≤
        nPlus μ - 2 * Real.pi * N := by
  obtain ⟨_, hL_cases⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ
  obtain ⟨hs1, hs2, hn3⟩ := heq.fund_right μ hμ
  change N ≤ kPlus V xFlow sMinus y₀ μ ↔ _
  set w := kPlus V xFlow sMinus y₀ μ
  set L := Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ)
  constructor
  · intro hw
    have hwR : (N : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    rcases hL_cases with hN | hS <;> nlinarith [Real.two_pi_pos]
  · intro hle
    have hL_lb : sPlus μ - 2 * Real.pi * w ≤ L := by
      rcases hL_cases with hN | hS <;> linarith
    have hlt_pi : 2 * Real.pi * ((N - 1 : ℤ) : ℝ) < 2 * Real.pi * (w : ℝ) := by
      push_cast; linarith
    have hltR : ((N - 1 : ℤ) : ℝ) < (w : ℝ) := (mul_lt_mul_iff_right₀ Real.two_pi_pos).mp hlt_pi
    have hltZ : N - 1 < w := by exact_mod_cast hltR
    omega

theorem lt_windingNumber_iff {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hhet : IsHeteroclinicCylinderFlow V xFlow) {μ : ℝ} (hμ : μ ∈ V.I) (N : ℤ) :
    N + 1 ≤ windingNumber V xFlow sMinus y₀ μ ↔
      Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ) <
        sPlus μ - 2 * Real.pi * N := by
  have hiff := not_congr (windingNumber_le_iff hreg hxFlow heq hhet hμ N)
  rw [not_le, not_le] at hiff
  exact Int.add_one_le_iff.trans hiff

end

end Papers.arxiv_2112_00073
