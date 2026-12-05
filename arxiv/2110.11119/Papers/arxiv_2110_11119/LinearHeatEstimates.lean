module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.LinearHeatFlow
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2110_11119.SturmLiouvilleEstimates
import Papers.arxiv_2110_11119.SturmLiouvilleGroundState

/-!
# Linear Heat Flow Minoration, Spatial Mean Bounds, and Asymptotic Estimates

This module establishes the parabolic positivity and minoration bounds, spatial-mean evolution
and exponential lower bound, and spectral-gap asymptotic estimates for the linear Neumann heat
flow `∂_t v = ∂_{xx}^2 v - V v` on `[0, 1]`, proved under standard Lean axioms:

1. **Parabolic minoration and positivity invariance**: weak maximum principle proof of
   `e^{-t sup V} inf_{[0, 1]} v₀ ≤ v(t, x)` for `0 ≤ inf_{[0, 1]} v₀` and invariance of
   `posH1Set` under `linearHeatFlow`.
2. **Spatial mean evolution and lower bound**: modal series and time derivative
   `g'(t) = -∫₀¹ V(x) v(t, x) dx` for `linearHeatMean`, yielding
   `e^{-t sup V} ∫₀¹ v₀ ≤ linearHeatMean V hV v₀ t`.
3. **First asymptotic estimate**: spectral-gap convergence of `e^{μ₀ t} g(t)` toward
   `c₀(v₀) ∫₀¹ e₀` at exponential rate `e^{-(μ₁ - μ₀) t}`.
4. **Decay function `h₁(t)`, inverse `h₁⁻¹`, and second asymptotic estimate**: uniform convergence
   on `[0, 1]` of `e^{μ₀ t} v(t, x)` toward `c₀(v₀) e₀(x)` controlled by `h₁(t)`, together with
   strict anti-monotonicity, continuity, boundary limits, and inverse properties of `h₁⁻¹`.

## Main declarations

* `Papers.arxiv_2110_11119.exp_neg_supPot_mul_infH1_le_linearHeatEval`,
  `Papers.arxiv_2110_11119.linearHeatEval_pos_of_mem_posH1Set`,
  `Papers.arxiv_2110_11119.linearHeatFlow_mem_posH1Set`
* `Papers.arxiv_2110_11119.linearHeatMean`, `Papers.arxiv_2110_11119.hasSum_linearHeatMean`,
  `Papers.arxiv_2110_11119.hasDerivAt_linearHeatMean`,
  `Papers.arxiv_2110_11119.exp_neg_supPot_mul_spatialMean_le_linearHeatMean`,
  `Papers.arxiv_2110_11119.linearHeatMean_pos_of_mem_posH1Set`
* `Papers.arxiv_2110_11119.oneL2`, `Papers.arxiv_2110_11119.fourierCoeffL2_oneL2`,
  `Papers.arxiv_2110_11119.hasSum_sq_fourierCoeff_tail`,
  `Papers.arxiv_2110_11119.abs_exp_mul_linearHeatMean_sub_le`
* `Papers.arxiv_2110_11119.h1Fun`, `Papers.arxiv_2110_11119.h1Inv`,
  `Papers.arxiv_2110_11119.strictAntiOn_h1Fun`, `Papers.arxiv_2110_11119.continuousOn_h1Fun`,
  `Papers.arxiv_2110_11119.tendsto_h1Fun_nhdsGT_zero`,
  `Papers.arxiv_2110_11119.tendsto_h1Fun_atTop`,
  `Papers.arxiv_2110_11119.h1Fun_h1Inv`, `Papers.arxiv_2110_11119.h1Inv_h1Fun`,
  `Papers.arxiv_2110_11119.strictAntiOn_h1Inv`, `Papers.arxiv_2110_11119.continuousOn_h1Inv`,
  `Papers.arxiv_2110_11119.tendsto_h1Inv_atTop`,
  `Papers.arxiv_2110_11119.h1Fun_lt_iff_h1Inv_lt`,
  `Papers.arxiv_2110_11119.abs_exp_mul_linearHeatEval_sub_le`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.1.2 `\label{sssHpos}`, Eq. `\label{fH}`, Eq. `\label{minoration}`: parabolic
  minoration and positivity invariance of `\mathcal{P}_+`.
* Section 4.1.4 `\label{sssHmean}`, Eq. `\label{intva}`, Eq. `\label{intv}`: spatial mean
  evolution and exponential lower bound.
* Section 4.1.5 `\label{sssHasymp}` & Section 6.1 `\label{proof1}`, Eq. `\label{estimation1}`:
  first asymptotic estimate for `e^{\mu_0 t} g(t)`.
* Section 4.1.5 `\label{sssHasymp}` & Section 6.2 `\label{proof2}`, Eq. `\label{estimation2}`:
  decay function `h_1(t)`, its inverse `h_1^{-1}`, and uniform spatial asymptotic estimate.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Parabolic Minoration and Positivity Invariance -/

section ParabolicMinoration

private lemma evalH1_linearHeatFlow_projIcc {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    evalH1 (linearHeatFlow V hV t v₀) (Set.projIcc 0 1 zero_le_one x) =
      linearHeatEval V hV v₀ t x := by
  let δ : H1UnitInterval →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (Set.projIcc 0 1 zero_le_one x)).comp evalH1
  have h1 : HasSum (fun n ↦ δ ((Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) •
      eigenfuncH1 V n)) (δ (linearHeatFlow V hV t v₀)) :=
    (hasSum_linearHeatFlow hV ht v₀).map δ.toAddMonoidHom δ.continuous
  refine (h1.congr_fun fun n ↦ ?_).unique (hasSum_linearHeatEval hV v₀ ht x)
  simp only [δ, ContinuousLinearMap.comp_apply, map_smul, ContinuousMap.evalCLM_apply,
    smul_eq_mul, eigenfunc_apply]

private lemma linearHeatEval_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) (x : ℝ) :
    linearHeatEval V hV v₀ 0 x = evalH1 v₀ (Set.projIcc 0 1 zero_le_one x) := by
  rw [← evalH1_linearHeatFlow_projIcc hV v₀ le_rfl x, linearHeatFlow_zero,
    ContinuousLinearMap.id_apply]

private lemma continuousOn_linearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) :
    ContinuousOn (fun p : ℝ × ℝ ↦ linearHeatEval V hV v₀ p.1 p.2) (Ici (0 : ℝ) ×ˢ univ) := by
  have hflow : ContinuousOn (fun p : ℝ × ℝ ↦ evalH1 (linearHeatFlow V hV p.1 v₀))
      (Ici (0 : ℝ) ×ˢ univ) :=
    evalH1.continuous.comp_continuousOn
      ((continuousOn_linearHeatFlow hV v₀).comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
  have hproj : Continuous (fun p : ℝ × ℝ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one p.2) :=
    continuous_projIcc.comp continuous_snd
  exact (continuous_eval.comp_continuousOn (hflow.prodMk hproj.continuousOn)).congr fun p hp ↦
    (evalH1_linearHeatFlow_projIcc hV v₀ hp.1 p.2).symm

private lemma secondDerivWithin_nonneg_of_localMin_Icc {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ y ∈ Icc (0 : ℝ) 1, f y₀ ≤ f y)
    (hd1 : derivWithin f (Icc (0 : ℝ) 1) y₀ = 0) :
    0 ≤ derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) y₀ := by
  by_contra hneg
  push Not at hneg
  set f' : ℝ → ℝ := derivWithin f (Icc (0 : ℝ) 1)
  set f'' : ℝ → ℝ := derivWithin f' (Icc (0 : ℝ) 1)
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hf1 : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1) := hf.of_le (by norm_num)
  have hcd2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) f (Icc (0 : ℝ) 1) := hf
  have hf'_cd : ContDiffOn ℝ 1 f' (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp hcd2).2.2
  have hd2 : HasDerivWithinAt f' (f'' y₀) (Icc (0 : ℝ) 1) y₀ :=
    (hf'_cd.differentiableOn one_ne_zero y₀ hy₀).hasDerivWithinAt
  have hslope : Tendsto (fun y ↦ (y - y₀)⁻¹ • (f' y - f' y₀)) (𝓝[Icc (0 : ℝ) 1 \ {y₀}] y₀)
      (𝓝 (f'' y₀)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hd2
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (|f'' y₀| / 2)
    (half_pos (abs_pos.mpr hneg.ne))
  have hsign : ∀ y ∈ Icc (0 : ℝ) 1, y ≠ y₀ → dist y y₀ < δ → f' y / (y - y₀) < 0 := by
    intro y hy hne hdist
    have h1 := hball ⟨hy, hne⟩ hdist
    rw [Real.dist_eq, smul_eq_mul, hd1, sub_zero, inv_mul_eq_div, abs_of_neg hneg] at h1
    linarith [(abs_lt.mp h1).2]
  have hd_interior : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z := fun z hz ↦
    ((hf1.differentiableOn one_ne_zero z (Ioo_subset_Icc_self hz)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hz.1 hz.2)
  rcases lt_or_eq_of_le hy₀.2 with hy₀_lt | rfl
  · set y₁ : ℝ := min 1 (y₀ + δ / 2)
    have hy₀_y₁ : y₀ < y₁ := lt_min hy₀_lt (by linarith)
    have hy₁_le : y₁ ≤ 1 := min_le_left 1 _
    obtain ⟨z, hz, hz_eq⟩ := exists_hasDerivAt_eq_slope f f' hy₀_y₁
      ((hf.continuousOn).mono (Icc_subset_Icc hy₀.1 hy₁_le))
      (fun z hz ↦ hd_interior z ⟨hy₀.1.trans_lt hz.1, hz.2.trans_le hy₁_le⟩)
    have hz_mem : z ∈ Icc (0 : ℝ) 1 := ⟨hy₀.1.trans hz.1.le, hz.2.le.trans hy₁_le⟩
    have hz_dist : dist z y₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      linarith [hz.2, show y₁ ≤ y₀ + δ / 2 from min_le_right 1 _]
    have hf'z_neg : f' z < 0 := by
      have hmul := mul_lt_mul_of_pos_right (hsign z hz_mem hz.1.ne' hz_dist) (sub_pos.mpr hz.1)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hz.1.ne'), zero_mul] at hmul
    rw [hz_eq, div_lt_iff₀ (sub_pos.mpr hy₀_y₁), zero_mul] at hf'z_neg
    linarith [hmin y₁ ⟨hy₀.1.trans hy₀_y₁.le, hy₁_le⟩]
  · set y₁ : ℝ := max 0 (1 - δ / 2)
    have hy₁_y₀ : y₁ < 1 := max_lt zero_lt_one (by linarith)
    have hy₁_ge : 0 ≤ y₁ := le_max_left 0 _
    obtain ⟨z, hz, hz_eq⟩ := exists_hasDerivAt_eq_slope f f' hy₁_y₀
      ((hf.continuousOn).mono (Icc_subset_Icc hy₁_ge le_rfl))
      (fun z hz ↦ hd_interior z ⟨hy₁_ge.trans_lt hz.1, hz.2⟩)
    have hz_mem : z ∈ Icc (0 : ℝ) 1 := ⟨hy₁_ge.trans hz.1.le, hz.2.le⟩
    have hz_dist : dist z 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.2)]
      linarith [hz.1, show 1 - δ / 2 ≤ y₁ from le_max_right 0 _]
    have hf'z_pos : 0 < f' z := by
      have hmul := mul_lt_mul_of_neg_right (hsign z hz_mem hz.2.ne hz_dist) (sub_neg.mpr hz.2)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hz.2.ne), zero_mul] at hmul
    rw [hz_eq, lt_div_iff₀ (sub_pos.mpr hy₁_y₀), zero_mul] at hf'z_pos
    linarith [hmin y₁ ⟨hy₁_ge, hy₁_y₀.le⟩]

/-- Parabolic minoration (`\label{minoration}`): for any initial state `v₀ ∈ H¹(0, 1)` with
`0 ≤ infH1 v₀`, the linear heat solution satisfies
`e^{-t sup V} inf_{[0, 1]} v₀ ≤ v(t, x)` for all `t ≥ 0` and `x ∈ [0, 1]`. -/
theorem exp_neg_supPot_mul_infH1_le_linearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : 0 ≤ infH1 v₀) {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.exp (-supPot V * t) * infH1 v₀ ≤ linearHeatEval V hV v₀ t x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [linearHeatEval_zero hV v₀ x, Set.projIcc_of_mem zero_le_one hx]
    simp only [mul_zero, Real.exp_zero, one_mul]
    exact infH1_le_evalH1 v₀ ⟨x, hx⟩
  · suffices h : infH1 v₀ ≤ Real.exp (supPot V * t) * linearHeatEval V hV v₀ t x by
      have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-supPot V * t)).le
      rwa [← mul_assoc, ← Real.exp_add, show -supPot V * t + supPot V * t = 0 by ring,
        Real.exp_zero, one_mul] at hmul
    suffices hfor_eps : ∀ ε : ℝ, 0 < ε →
        infH1 v₀ ≤ Real.exp (supPot V * t) * linearHeatEval V hV v₀ t x +
          ε * Real.exp ((supPot V + 1) * t) by
      have hlim : Tendsto
          (fun ε : ℝ ↦ Real.exp (supPot V * t) * linearHeatEval V hV v₀ t x +
            ε * Real.exp ((supPot V + 1) * t))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (supPot V * t) * linearHeatEval V hV v₀ t x)) := by
        simpa using (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
          nhdsWithin_le_nhds).mul_const (Real.exp ((supPot V + 1) * t))).const_add
          (Real.exp (supPot V * t) * linearHeatEval V hV v₀ t x)
      exact ge_of_tendsto hlim
        (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε ↦ hfor_eps ε hε)
    intro ε hε
    let w : ℝ → ℝ → ℝ := fun s y ↦
      Real.exp (supPot V * s) * linearHeatEval V hV v₀ s y - infH1 v₀ +
        ε * Real.exp ((supPot V + 1) * s)
    suffices hw_pos : 0 < w t x by
      dsimp only [w] at hw_pos; linarith
    by_contra hw_le
    push Not at hw_le
    let K : Set (ℝ × ℝ) := Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) 1
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) K := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ linearHeatEval V hV v₀ p.1 p.2) K :=
        (continuousOn_linearHeatEval hV v₀).mono fun p hp ↦ ⟨hp.1.1, trivial⟩
      exact (((Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.exp (supPot V * p.1))).mul h1).sub continuousOn_const).add
          (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            ε * Real.exp ((supPot V + 1) * p.1)))
    let Z : Set (ℝ × ℝ) := { p ∈ K | w p.1 p.2 ≤ 0 }
    have hZ_comp : IsCompact Z := hK_comp.of_isClosed_subset
      (hw_cont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_Iic) fun _ hp ↦ hp.1
    have hZ_ne : Z.Nonempty := ⟨(t, x), ⟨⟨ht_pos.le, le_rfl⟩, hx⟩, hw_le⟩
    let S : Set ℝ := Prod.fst '' Z
    have hS_comp : IsCompact S := hZ_comp.image continuous_fst
    set s₀ : ℝ := sInf S
    obtain ⟨⟨s₀', y₀⟩, ⟨⟨hs₀_K, hy₀⟩, hw₀_le⟩, hs₀_eq⟩ :=
      hS_comp.isClosed.csInf_mem (hZ_ne.image Prod.fst) hS_comp.bddBelow
    dsimp only at hs₀_K hy₀ hw₀_le hs₀_eq
    subst hs₀_eq
    have hw_zero_pos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < w 0 y := fun y hy ↦ by
      dsimp only [w]
      rw [linearHeatEval_zero hV v₀ y, Set.projIcc_of_mem zero_le_one hy]
      simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
      linarith [infH1_le_evalH1 v₀ ⟨y, hy⟩]
    have hs₀_pos : 0 < s₀ := by
      refine lt_of_le_of_ne hs₀_K.1 fun h0 ↦ ?_
      dsimp only [s₀] at h0; rw [← h0] at hw₀_le
      linarith [hw_zero_pos y₀ hy₀]
    have hw_strict_before : ∀ s ∈ Ico (0 : ℝ) s₀, ∀ y ∈ Icc (0 : ℝ) 1, 0 < w s y := by
      intro s hs y hy; by_contra hle; push Not at hle
      exact not_lt_of_ge (csInf_le hS_comp.bddBelow
        ⟨(s, y), ⟨⟨⟨hs.1, hs.2.le.trans hs₀_K.2⟩, hy⟩, hle⟩, rfl⟩) hs.2
    have hnhds_sub : 𝓝[<] s₀ ≤ 𝓝[Icc (0 : ℝ) t] s₀ :=
      nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT hs₀_pos) fun s hs ↦
        ⟨hs.1.le, hs.2.le.trans hs₀_K.2⟩)
    have hw_s_min : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ w s₀ y := fun y hy ↦ by
      have hcont_s : ContinuousOn (fun s ↦ w s y) (Icc (0 : ℝ) t) :=
        hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hy⟩
      exact ge_of_tendsto ((hcont_s s₀ hs₀_K).tendsto.mono_left hnhds_sub)
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hs₀_pos) fun s hs ↦
          (hw_strict_before s ⟨hs.1.le, hs.2⟩ y hy).le)
    have hw₀_eq : w s₀ y₀ = 0 := le_antisymm hw₀_le (hw_s_min y₀ hy₀)
    let d2x : ℝ := derivWithin
      (derivWithin (fun y ↦ linearHeatEval V hV v₀ s₀ y) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) y₀
    let dw_dt : ℝ :=
      supPot V * Real.exp (supPot V * s₀) * linearHeatEval V hV v₀ s₀ y₀ +
        Real.exp (supPot V * s₀) * (d2x - V y₀ * linearHeatEval V hV v₀ s₀ y₀) +
        ε * ((supPot V + 1) * Real.exp ((supPot V + 1) * s₀))
    have hdt : HasDerivAt (fun s ↦ w s y₀) dw_dt s₀ := by
      have he1 : HasDerivAt (fun s ↦ Real.exp (supPot V * s))
          (supPot V * Real.exp (supPot V * s₀)) s₀ :=
        (((hasDerivAt_id' s₀).const_mul (supPot V)).congr_deriv (mul_one _)).exp.congr_deriv
          (by ring)
      have he2 : HasDerivAt (fun s ↦ ε * Real.exp ((supPot V + 1) * s))
          (ε * ((supPot V + 1) * Real.exp ((supPot V + 1) * s₀))) s₀ :=
        ((((hasDerivAt_id' s₀).const_mul (supPot V + 1)).congr_deriv (mul_one _)).exp.congr_deriv
          (by ring)).const_mul ε
      exact ((he1.mul (hasDerivAt_time_linearHeatEval hV v₀ hs₀_pos hy₀)).sub_const
        (infH1 v₀)).add he2
    have hdt_nonpos : dw_dt ≤ 0 := by
      have hslope : Tendsto (fun s ↦ (s - s₀)⁻¹ • (w s y₀ - w s₀ y₀)) (𝓝[<] s₀) (𝓝 dw_dt) :=
        (hasDerivAt_iff_tendsto_slope.mp hdt).mono_left
          (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)
      refine le_of_tendsto hslope (Filter.mem_of_superset (Ioo_mem_nhdsLT hs₀_pos) fun s hs ↦ ?_)
      dsimp only [Set.mem_ofPred_eq]
      have hpos_num : 0 < w s y₀ - w s₀ y₀ := by
        rw [hw₀_eq, sub_zero]; exact hw_strict_before s ⟨hs.1.le, hs.2⟩ y₀ hy₀
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr (sub_neg.mpr hs.2)).le hpos_num.le
    let f : ℝ → ℝ := fun y ↦ w s₀ y
    have hf_cd : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1) :=
      ((contDiffOn_const.mul (contDiffOn_space_linearHeatEval hV v₀ hs₀_pos)).sub
        contDiffOn_const).add contDiffOn_const
    have hud := uniqueDiffOn_Icc zero_lt_one
    have hf_d1_eq : EqOn (derivWithin f (Icc (0 : ℝ) 1))
        (fun y ↦ Real.exp (supPot V * s₀) *
          derivWithin (fun z ↦ linearHeatEval V hV v₀ s₀ z) (Icc (0 : ℝ) 1) y) (Icc (0 : ℝ) 1) := by
      intro y hy
      have hdv : HasDerivWithinAt (fun z ↦ linearHeatEval V hV v₀ s₀ z)
          (derivWithin (fun z ↦ linearHeatEval V hV v₀ s₀ z) (Icc (0 : ℝ) 1) y)
          (Icc (0 : ℝ) 1) y :=
        ((contDiffOn_space_linearHeatEval hV v₀ hs₀_pos).of_le (by norm_num) |>.differentiableOn
          one_ne_zero y hy).hasDerivWithinAt
      exact (((hdv.const_mul (Real.exp (supPot V * s₀))).sub_const (infH1 v₀)).add_const
        (ε * Real.exp ((supPot V + 1) * s₀))).derivWithin (hud y hy)
    have hf_d1_zero : derivWithin f (Icc (0 : ℝ) 1) y₀ = 0 := by
      rcases eq_or_lt_of_le hy₀.1 with hy₀_0 | hy₀_gt
      · rw [← hy₀_0, hf_d1_eq (left_mem_Icc.2 zero_le_one)]
        dsimp only; rw [derivWithin_linearHeatEval_zero hV v₀ hs₀_pos, mul_zero]
      · rcases eq_or_lt_of_le hy₀.2 with hy₀_1 | hy₀_lt
        · rw [hy₀_1, hf_d1_eq (right_mem_Icc.2 zero_le_one)]
          dsimp only; rw [derivWithin_linearHeatEval_one hV v₀ hs₀_pos, mul_zero]
        · have hloc : IsLocalMin f y₀ :=
            Filter.mem_of_superset (Ioo_mem_nhds hy₀_gt hy₀_lt) fun y hy ↦ by
              dsimp only [f]; rw [hw₀_eq]; exact hw_s_min y (Ioo_subset_Icc_self hy)
          have hdiff : DifferentiableAt ℝ f y₀ :=
            ((hf_cd.of_le (by norm_num)).differentiableOn one_ne_zero y₀ hy₀).differentiableAt
              (Icc_mem_nhds hy₀_gt hy₀_lt)
          rw [hdiff.derivWithin (hud y₀ hy₀), hloc.hasDerivAt_eq_zero hdiff.hasDerivAt]
    have hf_d2_nonneg : 0 ≤ derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) y₀ :=
      secondDerivWithin_nonneg_of_localMin_Icc hf_cd hy₀
        (fun y hy ↦ by dsimp only [f]; rw [hw₀_eq]; exact hw_s_min y hy) hf_d1_zero
    have hf_d2_eq : derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) y₀ =
        Real.exp (supPot V * s₀) * d2x := by
      rw [derivWithin_congr hf_d1_eq (hf_d1_eq hy₀)]
      have hcd2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1)
          (fun z ↦ linearHeatEval V hV v₀ s₀ z) (Icc (0 : ℝ) 1) :=
        contDiffOn_space_linearHeatEval hV v₀ hs₀_pos
      have hdv2 : HasDerivWithinAt
          (derivWithin (fun z ↦ linearHeatEval V hV v₀ s₀ z) (Icc (0 : ℝ) 1)) d2x
          (Icc (0 : ℝ) 1) y₀ :=
        (((contDiffOn_succ_iff_derivWithin hud).mp hcd2).2.2.differentiableOn
          one_ne_zero y₀ hy₀).hasDerivWithinAt
      exact (hdv2.const_mul (Real.exp (supPot V * s₀))).derivWithin (hud y₀ hy₀)
    have hprod_eq : Real.exp (supPot V * s₀) * linearHeatEval V hV v₀ s₀ y₀ =
        infH1 v₀ - ε * Real.exp ((supPot V + 1) * s₀) := by dsimp only [w] at hw₀_eq; linarith
    have hdw_decomp : dw_dt =
        (supPot V - V y₀) * infH1 v₀ +
          derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) y₀ +
          ε * Real.exp ((supPot V + 1) * s₀) * (1 + V y₀) := by
      rw [hf_d2_eq]; dsimp only [dw_dt]; linear_combination (supPot V - V y₀) * hprod_eq
    have hterm1 : 0 ≤ (supPot V - V y₀) * infH1 v₀ :=
      mul_nonneg (sub_nonneg.mpr (hV.le_supPot hy₀)) hv₀
    have hterm3 : 0 < ε * Real.exp ((supPot V + 1) * s₀) * (1 + V y₀) := by
      have hVpos : 0 < 1 + V y₀ := by linarith [hV.pos hy₀]
      positivity
    linarith

/-- Pointwise strict positivity `0 < linearHeatEval V hV v₀ t x` on `[0, 1]` for `t ≥ 0`
whenever `v₀ ∈ posH1Set` (`\label{fH}`). -/
theorem linearHeatEval_pos_of_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {t x : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < linearHeatEval V hV v₀ t x := by
  have hm := infH1_pos_of_mem_posH1Set hv₀
  exact (mul_pos (Real.exp_pos _) hm).trans_le
    (exp_neg_supPot_mul_infH1_le_linearHeatEval hV hm.le ht hx)

/-- Positivity invariance (`\label{fH}`): `linearHeatFlow V hV t` maps `posH1Set` into `posH1Set`
for every `t ≥ 0`. -/
theorem linearHeatFlow_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) :
    linearHeatFlow V hV t v₀ ∈ posH1Set := fun x ↦ by
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one x.val = x :=
    Set.projIcc_of_mem zero_le_one x.property
  rw [← hproj, evalH1_linearHeatFlow_projIcc hV v₀ ht x.val]
  exact linearHeatEval_pos_of_mem_posH1Set hV hv₀ ht x.property

end ParabolicMinoration

/-! ### 2. Spatial Mean Evolution and Lower Bound -/

section SpatialMeanEvolution

/-- Spatial mean $g(t) = \int_0^1 v(t, \xi)\,d\xi$ of the linear heat solution
(`main.tex` Eq. `\label{intva}`). -/
def linearHeatMean (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t : ℝ) : ℝ :=
  spatialMean (linearHeatFlow V hV t v₀)

/-- Unfolding identity for `linearHeatMean`. -/
theorem linearHeatMean_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t : ℝ) :
    linearHeatMean V hV v₀ t = spatialMean (linearHeatFlow V hV t v₀) := by
  rw [linearHeatMean]

/-- Initial value `linearHeatMean V hV v₀ 0 = spatialMean v₀`. -/
@[simp, grind =]
theorem linearHeatMean_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval) :
    linearHeatMean V hV v₀ 0 = spatialMean v₀ := by
  rw [linearHeatMean_def, linearHeatFlow_zero, ContinuousLinearMap.id_apply]

/-- Continuity of `t ↦ linearHeatMean V hV v₀ t` on `[0, ∞)`. -/
theorem continuousOn_linearHeatMean {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) :
    ContinuousOn (linearHeatMean V hV v₀) (Ici (0 : ℝ)) :=
  spatialMean.continuous.comp_continuousOn (continuousOn_linearHeatFlow hV v₀)

/-- Interval-integral representation
`linearHeatMean V hV v₀ t = ∫₀¹ linearHeatEval V hV v₀ t x dx` for `t ≥ 0`. -/
theorem linearHeatMean_eq_intervalIntegral {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) :
    linearHeatMean V hV v₀ t = ∫ x in (0 : ℝ)..1, linearHeatEval V hV v₀ t x := by
  rw [linearHeatMean_def, spatialMean_eq_intervalIntegral_evalH1]
  exact intervalIntegral.integral_congr fun x _ ↦ evalH1_linearHeatFlow_projIcc hV v₀ ht x

/-- Modal series expansion of `linearHeatMean V hV v₀ t` for `t ≥ 0`. -/
theorem hasSum_linearHeatMean {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n ↦ Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ *
      spatialMean (eigenfuncH1 V n)) (linearHeatMean V hV v₀ t) := by
  have h1 : HasSum (fun n ↦ spatialMean ((Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) •
      eigenfuncH1 V n)) (spatialMean (linearHeatFlow V hV t v₀)) :=
    (hasSum_linearHeatFlow hV ht v₀).map spatialMean.toAddMonoidHom spatialMean.continuous
  rw [linearHeatMean_def]
  exact h1.congr_fun fun n ↦ by rw [map_smul, smul_eq_mul]

private lemma summable_eigenval_mul_exp_neg {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ eigenval V n * Real.exp (-eigenval V n * a)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (eigenval_pos hV n).le (Real.exp_pos _).le)
    (fun n ↦ ?_) ((summable_one_div_eigenval hV).mul_left (2 / a ^ 2))
  have hμ := eigenval_pos hV n
  have hexp : (eigenval V n * a) ^ 2 * Real.exp (-eigenval V n * a) ≤ 2 := by
    have hA := (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℕ).factorial)).mp
      (Real.pow_div_factorial_le_exp (eigenval V n * a) (by positivity) 2)
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hA
    exact (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one])
  rw [mul_pow] at hexp
  have h1 : eigenval V n ^ 2 * Real.exp (-eigenval V n * a) ≤ 2 / a ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ha)]
    linarith [show eigenval V n ^ 2 * Real.exp (-eigenval V n * a) * a ^ 2 =
      eigenval V n ^ 2 * a ^ 2 * Real.exp (-eigenval V n * a) by ring]
  calc eigenval V n * Real.exp (-eigenval V n * a)
      = (eigenval V n ^ 2 * Real.exp (-eigenval V n * a)) * (1 / eigenval V n) := by
        rw [sq]; field_simp [hμ.ne']
    _ ≤ (2 / a ^ 2) * (1 / eigenval V n) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Time derivative `g'(t) = -∫₀¹ V(x) v(t, x) dx` of the spatial mean for `t > 0`
(`main.tex` §4.1.4). -/
theorem hasDerivAt_linearHeatMean {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (linearHeatMean V hV v₀)
      (-∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ t x) t := by
  let g : ℕ → ℝ → ℝ := fun n s ↦
    Real.exp (-eigenval V n * s) * (fourierCoeff V n v₀ * spatialMean (eigenfuncH1 V n))
  let g' : ℕ → ℝ → ℝ := fun n s ↦
    -eigenval V n * Real.exp (-eigenval V n * s) *
      (fourierCoeff V n v₀ * spatialMean (eigenfuncH1 V n))
  let u : ℕ → ℝ := fun n ↦
    ‖TauCeti.W1p.value v₀‖ * (eigenval V n * Real.exp (-eigenval V n * (t / 2)))
  have hg_deriv : ∀ n s, HasDerivAt (g n) (g' n s) s := fun n s ↦
    ((((hasDerivAt_id' s).const_mul (-eigenval V n)).congr_deriv (mul_one _)).exp.congr_deriv
      (by ring)).mul_const _
  have hg_bd : ∀ n s, s ∈ Ioi (t / 2) → ‖g' n s‖ ≤ u n := fun n s hs ↦ by
    have hμ := eigenval_pos hV n
    have hc_le : |fourierCoeff V n v₀| ≤ ‖TauCeti.W1p.value v₀‖ := by
      rw [fourierCoeff_apply]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eigenfuncL2 hV n, one_mul])
    have hm_le : |spatialMean (eigenfuncH1 V n)| ≤ 1 :=
      (abs_spatialMean_le_norm_value (eigenfuncH1 V n)).trans_eq
        (by rw [← eigenfuncL2_def, norm_eigenfuncL2 hV n])
    have hexp_le : Real.exp (-eigenval V n * s) ≤ Real.exp (-eigenval V n * (t / 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_Ioi.mp hs).le (neg_nonpos.mpr hμ.le))
    rw [Real.norm_eq_abs]; dsimp only [g', u]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hμ, abs_of_pos (Real.exp_pos _), abs_mul]
    calc eigenval V n * Real.exp (-eigenval V n * s) *
          (|fourierCoeff V n v₀| * |spatialMean (eigenfuncH1 V n)|)
        ≤ (eigenval V n * Real.exp (-eigenval V n * (t / 2))) *
            (‖TauCeti.W1p.value v₀‖ * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hμ.le)
            (mul_le_mul hc_le hm_le (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
      _ = _ := by ring
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected
    ((summable_eigenval_mul_exp_neg hV (half_pos ht)).mul_left _) isOpen_Ioi isPreconnected_Ioi
    (fun n s _ ↦ hg_deriv n s) hg_bd (show t / 2 < t by linarith)
    ((hasSum_linearHeatMean hV v₀ ht.le).summable.congr fun n ↦ by dsimp only [g]; ring)
    (show t / 2 < t by linarith)
  have hev : (fun s ↦ ∑' n, g n s) =ᶠ[𝓝 t] linearHeatMean V hV v₀ :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
      (tsum_congr fun n ↦ by dsimp only [g]; ring).trans
        (hasSum_linearHeatMean hV v₀ hs.le).tsum_eq
  have hderiv_eq := htsum_deriv.congr_of_eventuallyEq hev.symm
  let L : H1UnitInterval →L[ℝ] ℝ :=
    (innerSL ℝ (potentialL2 V hV.continuousOn)).comp TauCeti.W1p.valueL
  have hL_apply : ∀ w : H1UnitInterval,
      L w = ∫ x in (0 : ℝ)..1, V x * evalH1 w (Set.projIcc 0 1 zero_le_one x) := fun w ↦ by
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, potentialL2_def,
      inner_l2OfContinuousOn]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_evalH1 w] with x hx
    rw [TauCeti.W1p.valueL_apply, hx]
  have hL_sum : HasSum (fun n ↦ L ((Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) •
      eigenfuncH1 V n)) (L (linearHeatFlow V hV t v₀)) :=
    (hasSum_linearHeatFlow hV ht.le v₀).map L.toAddMonoidHom L.continuous
  have hL_flow : L (linearHeatFlow V hV t v₀) =
      ∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ t x := by
    rw [hL_apply]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [evalH1_linearHeatFlow_projIcc hV v₀ ht.le x]
  have hV_int_sum : HasSum
      (fun n ↦ Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ *
        (eigenval V n * spatialMean (eigenfuncH1 V n)))
      (∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ t x) := by
    rw [← hL_flow]
    refine hL_sum.congr_fun fun n ↦ ?_
    rw [map_smul, smul_eq_mul, hL_apply, eigenval_mul_spatialMean_eigenfuncH1 hV n]
    simp only [eigenfunc_apply]
  have hrhs_eq : ∑' n, g' n t = -∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ t x := by
    rw [← hV_int_sum.tsum_eq, ← tsum_neg]
    exact tsum_congr fun n ↦ by dsimp only [g']; ring
  rwa [hrhs_eq] at hderiv_eq

/-- Exponential lower bound on the spatial mean (`\label{intv}`): for every `v₀ ∈ posH1Set`
and `t ≥ 0`, `e^{-t sup V} ∫₀¹ v₀(x) dx ≤ linearHeatMean V hV v₀ t`. -/
theorem exp_neg_supPot_mul_spatialMean_le_linearHeatMean {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t) {v₀ : H1UnitInterval}
    (hv₀ : v₀ ∈ posH1Set) :
    Real.exp (-supPot V * t) * spatialMean v₀ ≤ linearHeatMean V hV v₀ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · suffices h : spatialMean v₀ ≤ Real.exp (supPot V * t) * linearHeatMean V hV v₀ t by
      have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-supPot V * t)).le
      rwa [← mul_assoc, ← Real.exp_add, show -supPot V * t + supPot V * t = 0 by ring,
        Real.exp_zero, one_mul] at hmul
    let φ : ℝ → ℝ := fun s ↦ Real.exp (supPot V * s) * linearHeatMean V hV v₀ s
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) t) :=
      (Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (supPot V * s))).mul
        ((continuousOn_linearHeatMean hV v₀).mono Icc_subset_Ici_self)
    have hφ_deriv : ∀ s ∈ interior (Icc (0 : ℝ) t), DifferentiableAt ℝ φ s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have he : HasDerivAt (fun r ↦ Real.exp (supPot V * r))
          (supPot V * Real.exp (supPot V * s)) s :=
        (((hasDerivAt_id' s).const_mul (supPot V)).congr_deriv (mul_one _)).exp.congr_deriv
          (by ring)
      exact (he.mul (hasDerivAt_linearHeatMean hV v₀ hs.1)).differentiableAt
    have hφ_nonneg : ∀ s ∈ interior (Icc (0 : ℝ) t), 0 ≤ deriv φ s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have he : HasDerivAt (fun r ↦ Real.exp (supPot V * r))
          (supPot V * Real.exp (supPot V * s)) s :=
        (((hasDerivAt_id' s).const_mul (supPot V)).congr_deriv (mul_one _)).exp.congr_deriv
          (by ring)
      have hφs : HasDerivAt φ
          (supPot V * Real.exp (supPot V * s) * linearHeatMean V hV v₀ s +
            Real.exp (supPot V * s) *
              (-∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ s x)) s :=
        he.mul (hasDerivAt_linearHeatMean hV v₀ hs.1)
      rw [hφs.deriv]
      have h1 : IntervalIntegrable (fun x ↦ V x * linearHeatEval V hV v₀ s x) volume 0 1 :=
        (hV.continuousOn.mul
          (contDiffOn_space_linearHeatEval hV v₀ hs.1).continuousOn).intervalIntegrable_of_Icc
          zero_le_one
      have h2 : IntervalIntegrable (fun x ↦ supPot V * linearHeatEval V hV v₀ s x) volume 0 1 :=
        ((contDiffOn_space_linearHeatEval hV v₀ hs.1).continuousOn.const_mul
          (supPot V)).intervalIntegrable_of_Icc zero_le_one
      have hmono := intervalIntegral.integral_mono_on zero_le_one h1 h2 fun x hx ↦
        mul_le_mul_of_nonneg_right (hV.le_supPot hx)
          (linearHeatEval_pos_of_mem_posH1Set hV hv₀ hs.1.le hx).le
      rw [intervalIntegral.integral_const_mul,
        ← linearHeatMean_eq_intervalIntegral hV v₀ hs.1.le] at hmono
      have hsub : 0 ≤ supPot V * linearHeatMean V hV v₀ s -
          ∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ s x := sub_nonneg.mpr hmono
      calc 0 ≤ Real.exp (supPot V * s) * (supPot V * linearHeatMean V hV v₀ s -
              ∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ s x) :=
            mul_nonneg (Real.exp_pos _).le hsub
        _ = _ := by ring
    have hmono_φ := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hφ_cont
      (fun s hs ↦ (hφ_deriv s hs).differentiableWithinAt) hφ_nonneg
    have h0t := hmono_φ (left_mem_Icc.2 ht_pos.le) (right_mem_Icc.2 ht_pos.le) ht_pos.le
    dsimp only [φ] at h0t
    simpa [linearHeatMean_zero] using h0t

/-- Strict positivity `0 < linearHeatMean V hV v₀ t` for every `v₀ ∈ posH1Set` and `t ≥ 0`
(`label{intv}`). -/
theorem linearHeatMean_pos_of_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) :
    0 < linearHeatMean V hV v₀ t :=
  (mul_pos (Real.exp_pos _) (spatialMean_pos_of_mem_posH1Set hv₀)).trans_le
    (exp_neg_supPot_mul_spatialMean_le_linearHeatMean hV ht hv₀)

end SpatialMeanEvolution

/-! ### 3. First Asymptotic Estimate (`\label{estimation1}`, `\label{proof1}`) -/

section FirstAsymptoticEstimate

/-- The constant function `1` as an element of `L²(0, 1)`. -/
def oneL2 : L2UnitInterval :=
  l2OfContinuousOn (fun _ ↦ (1 : ℝ)) continuousOn_const

/-- Unfolding identity for `oneL2`. -/
theorem oneL2_def : oneL2 = l2OfContinuousOn (fun _ ↦ (1 : ℝ)) continuousOn_const := by
  rw [oneL2]

/-- The `n`-th Fourier coefficient of `oneL2` equals `spatialMean (eigenfuncH1 V n)`. -/
theorem fourierCoeffL2_oneL2 (V : ℝ → ℝ) (n : ℕ) :
    fourierCoeffL2 V n oneL2 = spatialMean (eigenfuncH1 V n) := by
  rw [fourierCoeffL2_apply, real_inner_comm, spatialMean_apply_eq_spatialMeanL2,
    spatialMeanL2_def, innerSL_apply_apply, oneL2_def, eigenfuncL2_def]

/-- Zeroth Fourier coefficient `fourierCoeffL2 V 0 oneL2 = spatialMean (eigenfuncH1 V 0)`. -/
theorem fourierCoeffL2_zero_oneL2 (V : ℝ → ℝ) :
    fourierCoeffL2 V 0 oneL2 = spatialMean (eigenfuncH1 V 0) :=
  fourierCoeffL2_oneL2 V 0

/-- Parseval tail identity in `L²(0, 1)`:
`∑_{n=0}^∞ c_{n+1}(u)² = ‖u - c₀(u) e₀‖_{L²}²`. -/
theorem hasSum_sq_fourierCoeffL2_tail {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u : L2UnitInterval) :
    HasSum (fun n : ℕ ↦ (fourierCoeffL2 V (n + 1) u) ^ 2)
      (‖u - fourierCoeffL2 V 0 u • eigenfuncL2 V 0‖ ^ 2) := by
  set u_perp : L2UnitInterval := u - fourierCoeffL2 V 0 u • eigenfuncL2 V 0
  have h0 : fourierCoeffL2 V 0 u_perp = 0 := by
    simp [u_perp, fourierCoeffL2_apply, inner_sub_right, inner_smul_right, norm_eigenfuncL2 hV 0]
  have hsucc : ∀ n : ℕ, fourierCoeffL2 V (n + 1) u_perp = fourierCoeffL2 V (n + 1) u := fun n ↦ by
    simp [u_perp, fourierCoeffL2_apply, inner_sub_right, inner_smul_right,
      inner_eigenfuncL2_eq_zero hV (Nat.succ_ne_zero n)]
  have hshift := (hasSum_nat_add_iff (f := fun n ↦ (fourierCoeffL2 V n u_perp) ^ 2) 1).mpr
    (by simpa only [Finset.sum_range_one, h0, zero_pow two_ne_zero, add_zero] using
      hasSum_fourierCoeffL2_sq hV u_perp)
  exact hshift.congr_fun fun n ↦ by rw [hsucc n]

/-- Parseval tail identity in `H¹(0, 1)`:
`∑_{n=0}^∞ c_{n+1}(v₀)² = ‖v₀ - c₀(v₀) e₀‖_{L²}²`. -/
theorem hasSum_sq_fourierCoeff_tail {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) :
    HasSum (fun n : ℕ ↦ (fourierCoeff V (n + 1) v₀) ^ 2)
      (‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ ^ 2) := by
  have h := hasSum_sq_fourierCoeffL2_tail hV (TauCeti.W1p.value v₀)
  refine (h.congr_fun fun n ↦ ?_).trans_eq ?_ <;>
    simp only [fourierCoeff_apply, fourierCoeffL2_apply]

/-- Parseval tail identity for eigenfunction spatial means:
`∑_{n=0}^∞ (∫₀¹ e_{n+1})² = ‖1 - c₀(1) e₀‖_{L²}²`. -/
theorem hasSum_sq_spatialMean_eigenfunc_tail {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    HasSum (fun n : ℕ ↦ (spatialMean (eigenfuncH1 V (n + 1))) ^ 2)
      (‖oneL2 - fourierCoeffL2 V 0 oneL2 • eigenfuncL2 V 0‖ ^ 2) :=
  (hasSum_sq_fourierCoeffL2_tail hV oneL2).congr_fun fun n ↦ by
    rw [fourierCoeffL2_oneL2 V (n + 1)]

/-- Pythagoras identity `‖u‖² = c₀(u)² + ‖u - c₀(u) e₀‖²` in `L²(0, 1)`. -/
theorem norm_sq_eq_fourierCoeffL2_zero_sq_add_norm_sub_sq {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) (u : L2UnitInterval) :
    ‖u‖ ^ 2 = (fourierCoeffL2 V 0 u) ^ 2 + ‖u - fourierCoeffL2 V 0 u • eigenfuncL2 V 0‖ ^ 2 := by
  have hsum_eq : HasSum (fun n ↦ (fourierCoeffL2 V n u) ^ 2)
      ((‖u‖ ^ 2 - (fourierCoeffL2 V 0 u) ^ 2) +
        ∑ i ∈ Finset.range 1, (fourierCoeffL2 V i u) ^ 2) := by
    simpa only [Finset.sum_range_one, sub_add_cancel] using hasSum_fourierCoeffL2_sq hV u
  have hshift := (hasSum_nat_add_iff (f := fun n ↦ (fourierCoeffL2 V n u) ^ 2) 1).mpr hsum_eq
  have h1 := hshift.unique (hasSum_sq_fourierCoeffL2_tail hV u)
  linarith

private lemma summable_abs_mul_of_summable_sq {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ a n ^ 2)) (hb : Summable (fun n ↦ b n ^ 2)) :
    Summable (fun n ↦ |a n| * |b n|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((ha.add hb).mul_left (1 / 2 : ℝ))
  nlinarith [sq_nonneg (|a n| - |b n|), sq_abs (a n), sq_abs (b n)]

private lemma tsum_abs_mul_le_sqrt_mul_sqrt {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ a n ^ 2)) (hb : Summable (fun n ↦ b n ^ 2)) :
    ∑' n, |a n| * |b n| ≤ Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun n ↦ |a n|) (fun n ↦ |b n|)
  simp_rw [sq_abs] at hcs
  exact hcs.trans (mul_le_mul
    (Real.sqrt_le_sqrt (ha.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _))
    (Real.sqrt_le_sqrt (hb.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- First asymptotic estimate (`\label{estimation1}`, `\label{proof1}`): for all `t ≥ 0` and
`v₀ ∈ H¹(0, 1)`,
`|e^{μ₀ t} g(t) - c₀(v₀) ∫₀¹ e₀| ≤ e^{-(μ₁ - μ₀) t} ‖v₀ - c₀(v₀) e₀‖_{L²} ‖1 - c₀(1) e₀‖_{L²}`. -/
theorem abs_exp_mul_linearHeatMean_sub_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) (v₀ : H1UnitInterval) :
    |Real.exp (eigenval V 0 * t) * linearHeatMean V hV v₀ t -
        fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0)| ≤
      Real.exp (-(eigenval V 1 - eigenval V 0) * t) *
        ‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ *
        ‖oneL2 - fourierCoeffL2 V 0 oneL2 • eigenfuncL2 V 0‖ := by
  have hsum_eq : HasSum (fun n ↦ Real.exp (-eigenval V n * t) *
      fourierCoeff V n v₀ * spatialMean (eigenfuncH1 V n))
      ((linearHeatMean V hV v₀ t -
        Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0)) +
        ∑ i ∈ Finset.range 1, Real.exp (-eigenval V i * t) *
          fourierCoeff V i v₀ * spatialMean (eigenfuncH1 V i)) := by
    simpa only [Finset.sum_range_one, sub_add_cancel] using hasSum_linearHeatMean hV v₀ ht
  have htail := (hasSum_nat_add_iff (f := fun n ↦ Real.exp (-eigenval V n * t) *
    fourierCoeff V n v₀ * spatialMean (eigenfuncH1 V n)) 1).mpr hsum_eq
  have hscaled : HasSum
      (fun n : ℕ ↦ Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
        fourierCoeff V (n + 1) v₀ * spatialMean (eigenfuncH1 V (n + 1)))
      (Real.exp (eigenval V 0 * t) * linearHeatMean V hV v₀ t -
        fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0)) := by
    have hmul := htail.mul_left (Real.exp (eigenval V 0 * t))
    have hrhs : Real.exp (eigenval V 0 * t) *
        (linearHeatMean V hV v₀ t -
          Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0)) =
        Real.exp (eigenval V 0 * t) * linearHeatMean V hV v₀ t -
          fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0) := by
      calc _ = Real.exp (eigenval V 0 * t) * linearHeatMean V hV v₀ t -
              (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 0 * t)) *
                (fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0)) := by ring
        _ = _ := by
              rw [← Real.exp_add, show eigenval V 0 * t + -eigenval V 0 * t = 0 by ring,
                Real.exp_zero, one_mul]
    rw [hrhs] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    calc Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
          fourierCoeff V (n + 1) v₀ * spatialMean (eigenfuncH1 V (n + 1))
        = (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V (n + 1) * t)) *
            fourierCoeff V (n + 1) v₀ * spatialMean (eigenfuncH1 V (n + 1)) := by
            rw [← Real.exp_add]; congr 3; ring
      _ = _ := by ring
  have ha := (hasSum_sq_fourierCoeff_tail hV v₀).summable
  have hb := (hasSum_sq_spatialMean_eigenfunc_tail hV).summable
  have hab := summable_abs_mul_of_summable_sq ha hb
  have hterm_bd : ∀ n : ℕ,
      |Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
          fourierCoeff V (n + 1) v₀ * spatialMean (eigenfuncH1 V (n + 1))| ≤
        Real.exp (-(eigenval V 1 - eigenval V 0) * t) *
          (|fourierCoeff V (n + 1) v₀| * |spatialMean (eigenfuncH1 V (n + 1))|) := fun n ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    have hμ_mono : eigenval V 1 ≤ eigenval V (n + 1) := monotone_eigenval hV (Nat.le_add_left 1 n)
    have hexp_le : Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) ≤
        Real.exp (-(eigenval V 1 - eigenval V 0) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)) (abs_nonneg _)
  rw [← hscaled.tsum_eq]
  have habs_le : |∑' n : ℕ, Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
        fourierCoeff V (n + 1) v₀ * spatialMean (eigenfuncH1 V (n + 1))| ≤
      Real.exp (-(eigenval V 1 - eigenval V 0) * t) *
        ∑' n : ℕ, |fourierCoeff V (n + 1) v₀| * |spatialMean (eigenfuncH1 V (n + 1))| := by
    have hsum_abs : Summable (fun n : ℕ ↦
        ‖Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
          fourierCoeff V (n + 1) v₀ * spatialMean (eigenfuncH1 V (n + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [Real.norm_eq_abs]; exact hterm_bd n) (hab.mul_left _)
    calc _ ≤ ∑' n : ℕ, |Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
              fourierCoeff V (n + 1) v₀ * spatialMean (eigenfuncH1 V (n + 1))| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
      _ ≤ ∑' n : ℕ, Real.exp (-(eigenval V 1 - eigenval V 0) * t) *
            (|fourierCoeff V (n + 1) v₀| * |spatialMean (eigenfuncH1 V (n + 1))|) :=
          (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_bd (hab.mul_left _)).tsum_le_tsum
            hterm_bd (hab.mul_left _)
      _ = _ := tsum_mul_left
  have hcs := tsum_abs_mul_le_sqrt_mul_sqrt ha hb
  rw [(hasSum_sq_fourierCoeff_tail hV v₀).tsum_eq,
    (hasSum_sq_spatialMean_eigenfunc_tail hV).tsum_eq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
  calc _ ≤ Real.exp (-(eigenval V 1 - eigenval V 0) * t) *
          (‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ *
            ‖oneL2 - fourierCoeffL2 V 0 oneL2 • eigenfuncL2 V 0‖) :=
        habs_le.trans (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le)
    _ = _ := by ring

end FirstAsymptoticEstimate

/-! ### 4. Decay Function `h₁(t)`, Inverse `h₁⁻¹`, and Second Asymptotic Estimate -/

section SecondAsymptoticEstimate

private def h1Series (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (1 + eigenval V (n + 1)) * Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t)

/-- Spectral decay function $h_1(t) = \sqrt{2} \sqrt{\sum_{n=1}^\infty (1 + \mu_n)
e^{-2(\mu_n - \mu_0) t}}$ controlling uniform spatial convergence in `\label{estimation2}`
(`0` for `t ≤ 0`). -/
def h1Fun (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then
    Real.sqrt 2 * Real.sqrt (∑' n : ℕ,
      (1 + eigenval V (n + 1)) * Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t))
  else 0

/-- Unfolding identity for `h1Fun`. -/
theorem h1Fun_def (V : ℝ → ℝ) (t : ℝ) :
    h1Fun V t = if 0 < t then
      Real.sqrt 2 * Real.sqrt (∑' n : ℕ,
        (1 + eigenval V (n + 1)) * Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t))
    else 0 := by
  rw [h1Fun]

/-- For `t ≤ 0`, `h1Fun V t = 0`. -/
theorem h1Fun_of_nonpos (V : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : h1Fun V t = 0 := by
  rw [h1Fun_def, ite_eq_right (not_lt.mpr ht)]

private lemma h1Fun_eq_sqrt_mul_sqrt_h1Series (V : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    h1Fun V t = Real.sqrt 2 * Real.sqrt (h1Series V t) := by
  rw [h1Fun_def, ite_eq_left ht]; rfl

private lemma summable_h1Series {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦
      (1 + eigenval V (n + 1)) * Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t)) := by
  let K : ℝ := (infPot V)⁻¹ + 1
  have hK_nn : 0 ≤ K := by dsimp [K]; have := hV.infPot_pos; positivity
  have hsum_base := (summable_eigenval_mul_exp_neg hV (mul_pos zero_lt_two ht)).comp_injective
    (add_left_injective 1)
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by linarith [eigenval_pos hV (n + 1)]) (Real.exp_pos _).le)
    (fun n ↦ ?_) (hsum_base.mul_left (Real.exp (2 * eigenval V 0 * t) * K))
  have h1 : 1 ≤ (infPot V)⁻¹ * eigenval V (n + 1) := by
    rw [inv_mul_eq_div, one_le_div hV.infPot_pos]; exact infPot_le_eigenval hV (n + 1)
  have hlin : 1 + eigenval V (n + 1) ≤ K * eigenval V (n + 1) := by dsimp [K]; linarith
  have hexp : Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) =
      Real.exp (2 * eigenval V 0 * t) * Real.exp (-eigenval V (n + 1) * (2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  calc _ ≤ (K * eigenval V (n + 1)) *
          (Real.exp (2 * eigenval V 0 * t) * Real.exp (-eigenval V (n + 1) * (2 * t))) :=
        mul_le_mul_of_nonneg_right hlin (by positivity)
    _ = Real.exp (2 * eigenval V 0 * t) * K *
          (eigenval V (n + 1) * Real.exp (-eigenval V (n + 1) * (2 * t))) := by ring

private lemma h1Series_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t) :
    0 < h1Series V t :=
  (summable_h1Series hV ht).tsum_pos
    (fun n ↦ mul_nonneg (by linarith [eigenval_pos hV (n + 1)]) (Real.exp_pos _).le) 0
    (mul_pos (by linarith [eigenval_pos hV 1]) (Real.exp_pos _))

/-- Strict positivity `0 < h1Fun V t` for every `t > 0`. -/
theorem h1Fun_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t) :
    0 < h1Fun V t := by
  rw [h1Fun_eq_sqrt_mul_sqrt_h1Series V ht]
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr (h1Series_pos hV ht))

/-- Strict anti-monotonicity of `h1Fun V` on `(0, ∞)`. -/
theorem strictAntiOn_h1Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    StrictAntiOn (h1Fun V) (Ioi (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [h1Fun_eq_sqrt_mul_sqrt_h1Series V ht₁, h1Fun_eq_sqrt_mul_sqrt_h1Series V ht₂]
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (h1Series_pos hV ht₂).le ?_)
    (Real.sqrt_pos.mpr zero_lt_two)
  refine (summable_h1Series hV ht₂).tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_
    (summable_h1Series hV ht₁)
  · have hgap : 0 < eigenval V (n + 1) - eigenval V 0 :=
      sub_pos.mpr ((eigenval_zero_lt_one hV).trans_le (monotone_eigenval hV (Nat.le_add_left 1 n)))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by linarith [eigenval_pos hV (n + 1)])
    nlinarith
  · have hgap0 : 0 < eigenval V 1 - eigenval V 0 := sub_pos.mpr (eigenval_zero_lt_one hV)
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by linarith [eigenval_pos hV 1])
    nlinarith

/-- Continuity of `h1Fun V` on `(0, ∞)`. -/
theorem continuousOn_h1Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ContinuousOn (h1Fun V) (Ioi (0 : ℝ)) := by
  have hser : ContinuousOn (h1Series V) (Ioi (0 : ℝ)) := fun t ht ↦ by
    have ha : 0 < t / 2 := half_pos ht
    have hcont_a : ContinuousOn (h1Series V) (Ioi (t / 2)) :=
      continuousOn_tsum (fun n ↦ Continuous.continuousOn (by fun_prop))
        (summable_h1Series hV ha) (fun n s hs ↦ by
          have hgap : 0 < eigenval V (n + 1) - eigenval V 0 :=
            sub_pos.mpr ((eigenval_zero_lt_one hV).trans_le
              (monotone_eigenval hV (Nat.le_add_left 1 n)))
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith [eigenval_pos hV (n + 1)])
            (Real.exp_pos _).le)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (by linarith [eigenval_pos hV (n + 1)])
          have hs_gt : t / 2 < s := mem_Ioi.mp hs
          nlinarith)
    exact ((hcont_a t (half_lt_self ht)).continuousAt
      (Ioi_mem_nhds (half_lt_self ht))).continuousWithinAt
  exact (continuousOn_const.mul (hser.sqrt)).congr fun t ht ↦
    h1Fun_eq_sqrt_mul_sqrt_h1Series V ht

/-- Right-hand divergence `Tendsto (h1Fun V) (𝓝[>] 0) atTop` as `t → 0⁺`. -/
theorem tendsto_h1Fun_nhdsGT_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Tendsto (h1Fun V) (𝓝[>] (0 : ℝ)) atTop := by
  have hser_top : Tendsto (h1Series V) (𝓝[>] (0 : ℝ)) atTop := by
    rw [tendsto_atTop]; intro B
    set N : ℕ := ⌈max 0 B⌉₊ + 1
    let P : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.range N,
      (1 + eigenval V (n + 1)) * Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t)
    have hP_lim : Tendsto P (𝓝[>] (0 : ℝ))
        (𝓝 (∑ n ∈ Finset.range N, (1 + eigenval V (n + 1)))) :=
      ((Continuous.tendsto (by dsimp only [P]; fun_prop : Continuous P) 0).mono_left
        nhdsWithin_le_nhds).trans_eq (by simp [P])
    have hsum_gt : B < ∑ n ∈ Finset.range N, (1 + eigenval V (n + 1)) := by
      have hterm_ge : ∀ n ∈ Finset.range N, (1 : ℝ) ≤ 1 + eigenval V (n + 1) := fun n _ ↦ by
        linarith [eigenval_pos hV (n + 1)]
      have hN_gt : B < (N : ℝ) := by
        have h1 : max 0 B ≤ (⌈max 0 B⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : B ≤ max 0 B := le_max_right 0 B
        have hN_cast : (N : ℝ) = (⌈max 0 B⌉₊ : ℝ) + 1 := by simp [N]
        linarith
      calc B < (N : ℝ) := hN_gt
        _ = ∑ _n ∈ Finset.range N, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Finset.range N, (1 + eigenval V (n + 1)) := Finset.sum_le_sum hterm_ge
    filter_upwards [hP_lim.eventually (eventually_gt_nhds hsum_gt),
      self_mem_nhdsWithin] with t htP ht0
    have hle_tsum : P t ≤ h1Series V t :=
      (summable_h1Series hV ht0).sum_le_tsum (Finset.range N) fun n _ ↦
        mul_nonneg (by linarith [eigenval_pos hV (n + 1)]) (Real.exp_pos _).le
    linarith
  have hsqrt_top : Tendsto (fun t ↦ Real.sqrt 2 * Real.sqrt (h1Series V t))
      (𝓝[>] (0 : ℝ)) atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp hser_top).const_mul_atTop
      (Real.sqrt_pos.mpr zero_lt_two)).congr fun t ↦ by
        dsimp only [Function.comp_apply]; rw [← Real.sqrt_eq_rpow]
  exact hsqrt_top.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦
    (h1Fun_eq_sqrt_mul_sqrt_h1Series V ht).symm)

/-- Exponential decay `Tendsto (h1Fun V) atTop (𝓝 0)` as `t → ∞`. -/
theorem tendsto_h1Fun_atTop {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Tendsto (h1Fun V) atTop (𝓝 0) := by
  have hgap : 0 < eigenval V 1 - eigenval V 0 := sub_pos.mpr (eigenval_zero_lt_one hV)
  have hser_zero : Tendsto (h1Series V) atTop (𝓝 0) := by
    have hexp_lim : Tendsto
        (fun t : ℝ ↦ Real.exp (-2 * (eigenval V 1 - eigenval V 0) * (t - 1)) * h1Series V 1)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * (eigenval V 1 - eigenval V 0) * (t - 1)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (by linarith))
      simpa using h1.mul_const (h1Series V 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Filter.mem_of_superset (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ (h1Series_pos hV ht).le)
      (Filter.mem_of_superset (eventually_ge_atTop (1 : ℝ)) fun t ht ↦ ?_)
    dsimp only [Set.mem_ofPred_eq, h1Series]
    rw [← tsum_mul_left]
    refine (summable_h1Series hV (zero_lt_one.trans_le ht)).tsum_le_tsum (fun n ↦ ?_)
      ((summable_h1Series hV zero_lt_one).mul_left _)
    have hμ_mono : eigenval V 1 ≤ eigenval V (n + 1) := monotone_eigenval hV (Nat.le_add_left 1 n)
    have hexp_le : Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) ≤
        Real.exp (-2 * (eigenval V 1 - eigenval V 0) * (t - 1)) *
          Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * 1) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsub : 0 ≤ t - 1 := sub_nonneg.mpr ht; nlinarith
    calc _ ≤ (1 + eigenval V (n + 1)) *
            (Real.exp (-2 * (eigenval V 1 - eigenval V 0) * (t - 1)) *
              Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * 1)) :=
          mul_le_mul_of_nonneg_left hexp_le (by linarith [eigenval_pos hV (n + 1)])
      _ = _ := by ring
  have hsqrt_zero : Tendsto (fun t ↦ Real.sqrt 2 * Real.sqrt (h1Series V t)) atTop (𝓝 0) := by
    simpa using (hser_zero.sqrt).const_mul (Real.sqrt 2)
  exact hsqrt_zero.congr' (Filter.mem_of_superset (eventually_gt_atTop 0) fun t ht ↦
    (h1Fun_eq_sqrt_mul_sqrt_h1Series V ht).symm)

/-- Existence and uniqueness of `t > 0` solving `h1Fun V t = y` for every `y > 0`. -/
theorem existsUnique_h1Fun_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {y : ℝ}
    (hy : 0 < y) : ∃! t : ℝ, 0 < t ∧ h1Fun V t = y := by
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    (((tendsto_h1Fun_nhdsGT_zero hV).eventually (eventually_gt_atTop y)).and
      self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hb_gt⟩ :=
    (((tendsto_h1Fun_atTop hV).eventually (eventually_lt_nhds hy)).and
      (eventually_gt_atTop a)).exists
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hb_gt.le
    ((continuousOn_h1Fun hV).mono (fun s hs ↦ ha_pos.trans_le hs.1)) ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨t, ⟨ha_pos.trans_le ht_mem.1, ht_eq⟩, fun s hs ↦ ?_⟩
  exact (strictAntiOn_h1Fun hV).injOn hs.1 (ha_pos.trans_le ht_mem.1) (hs.2.trans ht_eq.symm)

/-- Inverse function $h_1^{-1} : (0, \infty) \to (0, \infty)$ of `h1Fun V` (`0` for `y ≤ 0` or
outside `IsRegularPosPotential V`). -/
def h1Inv (V : ℝ → ℝ) (y : ℝ) : ℝ :=
  if hy : 0 < y then
    @dite _ (IsRegularPosPotential V) (Classical.propDecidable _)
      (fun hV ↦ (existsUnique_h1Fun_eq hV hy).choose) (fun _ ↦ 0)
  else 0

/-- Unfolding identity for `h1Inv`. -/
theorem h1Inv_def (V : ℝ → ℝ) (y : ℝ) :
    h1Inv V y = if hy : 0 < y then
      @dite _ (IsRegularPosPotential V) (Classical.propDecidable _)
        (fun hV ↦ (existsUnique_h1Fun_eq hV hy).choose) (fun _ ↦ 0)
    else 0 := by
  rw [h1Inv]

/-- For `y ≤ 0`, `h1Inv V y = 0`. -/
theorem h1Inv_of_nonpos (V : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) : h1Inv V y = 0 := by
  rw [h1Inv_def, dite_eq_right (not_lt.mpr hy)]

/-- Strict positivity `0 < h1Inv V y` for `y > 0`. -/
theorem h1Inv_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {y : ℝ} (hy : 0 < y) :
    0 < h1Inv V y := by
  rw [h1Inv_def, dite_eq_left hy, dite_eq_left hV]
  exact (existsUnique_h1Fun_eq hV hy).choose_spec.1.1

/-- Right inverse identity `h1Fun V (h1Inv V y) = y` for `y > 0`. -/
theorem h1Fun_h1Inv {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {y : ℝ} (hy : 0 < y) :
    h1Fun V (h1Inv V y) = y := by
  rw [h1Inv_def, dite_eq_left hy, dite_eq_left hV]
  exact (existsUnique_h1Fun_eq hV hy).choose_spec.1.2

/-- Left inverse identity `h1Inv V (h1Fun V t) = t` for `t > 0`. -/
theorem h1Inv_h1Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t) :
    h1Inv V (h1Fun V t) = t :=
  (strictAntiOn_h1Fun hV).injOn (h1Inv_pos hV (h1Fun_pos hV ht)) ht
    (h1Fun_h1Inv hV (h1Fun_pos hV ht))

/-- Strict anti-monotonicity of `h1Inv V` on `(0, ∞)`. -/
theorem strictAntiOn_h1Inv {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    StrictAntiOn (h1Inv V) (Ioi (0 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have := congrArg (h1Fun V) heq
    rw [h1Fun_h1Inv hV hy₂, h1Fun_h1Inv hV hy₁] at this; linarith
  · have h1 := strictAntiOn_h1Fun hV (h1Inv_pos hV hy₁) (h1Inv_pos hV hy₂) hgt
    rw [h1Fun_h1Inv hV hy₁, h1Fun_h1Inv hV hy₂] at h1; linarith

/-- Equivalence `h1Fun V t < y ↔ h1Inv V y < t` for `t > 0` and `y > 0`. -/
theorem h1Fun_lt_iff_h1Inv_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) :
    h1Fun V t < y ↔ h1Inv V y < t :=
  ⟨fun hlt ↦ by simpa [h1Inv_h1Fun hV ht] using strictAntiOn_h1Inv hV (h1Fun_pos hV ht) hy hlt,
   fun hlt ↦ by simpa [h1Fun_h1Inv hV hy] using strictAntiOn_h1Fun hV (h1Inv_pos hV hy) ht hlt⟩

/-- Equivalence `y < h1Fun V t ↔ t < h1Inv V y` for `t > 0` and `y > 0`. -/
theorem lt_h1Fun_iff_lt_h1Inv {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) :
    y < h1Fun V t ↔ t < h1Inv V y :=
  ⟨fun hlt ↦ by simpa [h1Inv_h1Fun hV ht] using strictAntiOn_h1Inv hV hy (h1Fun_pos hV ht) hlt,
   fun hlt ↦ by simpa [h1Fun_h1Inv hV hy] using strictAntiOn_h1Fun hV ht (h1Inv_pos hV hy) hlt⟩

/-- Continuity of `h1Inv V` on `(0, ∞)`. -/
theorem continuousOn_h1Inv {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ContinuousOn (h1Inv V) (Ioi (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  set t₀ : ℝ := h1Inv V y₀
  have ht₀ : 0 < t₀ := h1Inv_pos hV hy₀
  set t₁ : ℝ := max (t₀ / 2) (t₀ - ε)
  set t₂ : ℝ := t₀ + ε
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀) (le_max_left _ _)
  have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀) (by linarith)
  have ht₀_lt : t₀ < t₂ := by linarith
  have hy_lo : h1Fun V t₂ < y₀ := by
    have h := strictAntiOn_h1Fun hV ht₀ (ht₀.trans ht₀_lt) ht₀_lt
    rwa [h1Fun_h1Inv hV hy₀] at h
  have hy_hi : y₀ < h1Fun V t₁ := by
    have h := strictAntiOn_h1Fun hV ht₁_pos ht₀ ht₁_lt
    rwa [h1Fun_h1Inv hV hy₀] at h
  refine ⟨min (y₀ - h1Fun V t₂) (h1Fun V t₁ - y₀), lt_min (by linarith) (by linarith), ?_⟩
  intro y hy hdist
  rw [Real.dist_eq] at hdist ⊢
  have h1 : h1Fun V t₂ < y := by
    linarith [(abs_lt.mp hdist).1,
      show min (y₀ - h1Fun V t₂) (h1Fun V t₁ - y₀) ≤ y₀ - h1Fun V t₂ from min_le_left _ _]
  have h2 : y < h1Fun V t₁ := by
    linarith [(abs_lt.mp hdist).2,
      show min (y₀ - h1Fun V t₂) (h1Fun V t₁ - y₀) ≤ h1Fun V t₁ - y₀ from min_le_right _ _]
  have ht_hi : h1Inv V y < t₂ := (h1Fun_lt_iff_h1Inv_lt hV (ht₀.trans ht₀_lt) hy).mp h1
  have ht_lo : t₁ < h1Inv V y := (lt_h1Fun_iff_lt_h1Inv hV ht₁_pos hy).mp h2
  have ht₁_ge : t₀ - ε ≤ t₁ := le_max_right _ _
  rw [abs_lt]; constructor <;> linarith

/-- Limit `Tendsto (h1Inv V) atTop (𝓝 0)` as `y → ∞`. -/
theorem tendsto_h1Inv_atTop {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Tendsto (h1Inv V) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max 0 (h1Fun V ε) + 1, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := by linarith [le_max_left (0 : ℝ) (h1Fun V ε)]
  have hy_gt : h1Fun V ε < y := by linarith [le_max_right (0 : ℝ) (h1Fun V ε)]
  rw [Real.dist_eq, sub_zero, abs_of_pos (h1Inv_pos hV hy_pos)]
  exact (h1Fun_lt_iff_h1Inv_lt hV hε hy_pos).mp hy_gt

/-- Second asymptotic estimate (`\label{estimation2}`, `\label{proof2}`): for all `t > 0`,
`v₀ ∈ H¹(0, 1)`, and `x ∈ [0, 1]`,
`|e^{μ₀ t} v(t, x) - c₀(v₀) e₀(x)| ≤ ‖v₀ - c₀(v₀) e₀‖_{L²} h₁(t)`. -/
theorem abs_exp_mul_linearHeatEval_sub_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 < t) (v₀ : H1UnitInterval) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |Real.exp (eigenval V 0 * t) * linearHeatEval V hV v₀ t x -
        fourierCoeff V 0 v₀ * eigenfunc V 0 x| ≤
      ‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ * h1Fun V t := by
  let rem : H1UnitInterval :=
    linearHeatFlow V hV t v₀ -
      (Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 v₀) • eigenfuncH1 V 0
  have hrem_sum : HasSum
      (fun n : ℕ ↦ (Real.exp (-eigenval V (n + 1) * t) * fourierCoeff V (n + 1) v₀) •
        eigenfuncH1 V (n + 1)) rem :=
    (hasSum_nat_add_iff
      (f := fun n ↦ (Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) • eigenfuncH1 V n)
      1).mpr (by simpa only [Finset.sum_range_one, rem, sub_add_cancel] using
        hasSum_linearHeatFlow hV ht.le v₀)
  have heval_rem : evalH1 rem ⟨x, hx⟩ =
      linearHeatEval V hV v₀ t x -
        Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 v₀ * eigenfunc V 0 x := by
    dsimp only [rem]
    rw [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ← Set.projIcc_of_mem zero_le_one hx, evalH1_linearHeatFlow_projIcc hV v₀ ht.le x,
      ← eigenfunc_apply]
  have hdiff_eq : Real.exp (eigenval V 0 * t) * linearHeatEval V hV v₀ t x -
      fourierCoeff V 0 v₀ * eigenfunc V 0 x =
      Real.exp (eigenval V 0 * t) * evalH1 rem ⟨x, hx⟩ := by
    rw [heval_rem]
    calc Real.exp (eigenval V 0 * t) * linearHeatEval V hV v₀ t x -
          fourierCoeff V 0 v₀ * eigenfunc V 0 x
        = Real.exp (eigenval V 0 * t) * linearHeatEval V hV v₀ t x -
            (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 0 * t)) *
              (fourierCoeff V 0 v₀ * eigenfunc V 0 x) := by
            rw [← Real.exp_add, show eigenval V 0 * t + -eigenval V 0 * t = 0 by ring,
              Real.exp_zero, one_mul]
      _ = _ := by ring
  let a : ℕ → ℝ := fun n ↦ fourierCoeff V (n + 1) v₀
  let b : ℕ → ℝ := fun n ↦
    Real.sqrt (1 + eigenval V (n + 1)) * Real.exp (-eigenval V (n + 1) * t)
  have ha_sq : Summable (fun n ↦ a n ^ 2) := (hasSum_sq_fourierCoeff_tail hV v₀).summable
  have hb_sq_eq : ∀ n : ℕ, b n ^ 2 =
      Real.exp (-2 * eigenval V 0 * t) *
        ((1 + eigenval V (n + 1)) * Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t)) := by
    intro n; dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (by linarith [eigenval_pos hV (n + 1)]), ← Real.exp_nat_mul]
    calc _ = (1 + eigenval V (n + 1)) *
            (Real.exp (-2 * eigenval V 0 * t) *
              Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t)) := by
            rw [← Real.exp_add]; congr 2; push_cast; ring
      _ = _ := by ring
  have hb_sq : Summable (fun n ↦ b n ^ 2) :=
    ((summable_h1Series hV ht).mul_left (Real.exp (-2 * eigenval V 0 * t))).congr
      fun n ↦ (hb_sq_eq n).symm
  have hab := summable_abs_mul_of_summable_sq ha_sq hb_sq
  have hterm_norm : ∀ n : ℕ,
      ‖(Real.exp (-eigenval V (n + 1) * t) * fourierCoeff V (n + 1) v₀) •
        eigenfuncH1 V (n + 1)‖ ≤ |a n| * |b n| := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb_nn : 0 ≤ b n := by dsimp only [b]; positivity
    rw [abs_of_nonneg hb_nn]
    calc _ ≤ Real.exp (-eigenval V (n + 1) * t) * |fourierCoeff V (n + 1) v₀| *
            Real.sqrt (1 + eigenval V (n + 1)) :=
          mul_le_mul_of_nonneg_left (norm_eigenfuncH1_le hV (n + 1)) (by positivity)
      _ = |a n| * b n := by dsimp only [a, b]; ring
  have hrem_norm : ‖rem‖ ≤ ∑' n : ℕ, |a n| * |b n| := by
    rw [← hrem_sum.tsum_eq]
    have hsum_norm : Summable (fun n : ℕ ↦
        ‖(Real.exp (-eigenval V (n + 1) * t) * fourierCoeff V (n + 1) v₀) •
          eigenfuncH1 V (n + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hab
    exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_norm hab)
  have hcs := tsum_abs_mul_le_sqrt_mul_sqrt ha_sq hb_sq
  have ha_norm : Real.sqrt (∑' n, a n ^ 2) =
      ‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ := by
    rw [(hasSum_sq_fourierCoeff_tail hV v₀).tsum_eq, Real.sqrt_sq (norm_nonneg _)]
  have hb_norm : Real.sqrt (∑' n, b n ^ 2) =
      Real.exp (-eigenval V 0 * t) * Real.sqrt (h1Series V t) := by
    have htsum_b : ∑' n, b n ^ 2 = (Real.exp (-eigenval V 0 * t)) ^ 2 * h1Series V t := by
      rw [tsum_congr hb_sq_eq, tsum_mul_left, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [htsum_b, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  rw [ha_norm, hb_norm] at hcs
  rw [hdiff_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (eigenval V 0 * t) * (Real.sqrt 2 * ‖rem‖) :=
        mul_le_mul_of_nonneg_left (abs_evalH1_le rem ⟨x, hx⟩) (Real.exp_pos _).le
    _ ≤ Real.exp (eigenval V 0 * t) * (Real.sqrt 2 *
          (‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ *
            (Real.exp (-eigenval V 0 * t) * Real.sqrt (h1Series V t)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hrem_norm.trans hcs) (Real.sqrt_nonneg 2))
          (Real.exp_pos _).le
    _ = (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 0 * t)) *
          ‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ *
          (Real.sqrt 2 * Real.sqrt (h1Series V t)) := by ring
    _ = _ := by
        rw [← Real.exp_add, show eigenval V 0 * t + -eigenval V 0 * t = 0 by ring,
          Real.exp_zero, one_mul, h1Fun_eq_sqrt_mul_sqrt_h1Series V ht]

end SecondAsymptoticEstimate

end Papers.arxiv_2110_11119
