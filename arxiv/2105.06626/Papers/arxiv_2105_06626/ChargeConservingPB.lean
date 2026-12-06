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

public import Papers.arxiv_2105_06626.ChargeConservingQuadrature
public import Papers.arxiv_2105_06626.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Bi-Nonlocal Charge-Conserving Poisson--Boltzmann System

This module establishes the fundamental monotonicity, concavity, energy, and inverse Hölder
properties of solutions to the bi-nonlocal charge-conserving Poisson--Boltzmann boundary-value
problem `(1.20)–(1.21)`, together with global existence and uniqueness on `[0, 1]` for
`0 < μ < λ` via smooth quadrature inversion.

## Main declarations

* `Papers.arxiv_2105_06626.IsChargeConservingSol.derivWithin_one`: endpoint slope
  `v'(1) = μ - λ`.
* `Papers.arxiv_2105_06626.IsChargeConservingSol.posCoeff_lt_negCoeff`: strict coefficient
  ordering `μ / ∫₀¹ exp v < λ / ∫₀¹ exp (-v)` for `0 < μ < λ`.
* `Papers.arxiv_2105_06626.IsChargeConservingSol.iteratedDerivWithin_two_neg`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.derivWithin_neg`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.strictAntiOn`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.strictConcaveOn`: strict monotonicity and
  concavity.
* `Papers.arxiv_2105_06626.IsChargeConservingSol.energy_identity`: first-integral identity
  `(4.11)`.
* `Papers.arxiv_2105_06626.IsChargeConservingSol.one_le_posIntegral_mul_negIntegral`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.posIntegral_mul_negIntegral_le`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.coeff_prod_bounds`: inverse Hölder bounds
  `(1.25)`.
* `Papers.arxiv_2105_06626.exists_isChargeConservingSol`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.eqOn`,
  `Papers.arxiv_2105_06626.chargeConservingSol`,
  `Papers.arxiv_2105_06626.chargeConservingSol_isChargeConservingSol`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.eqOn_chargeConservingSol`,
  `Papers.arxiv_2105_06626.zero_isChargeConservingSol_self`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.eqOn_zero_of_eq`: existence and uniqueness for
  `0 < μ < λ` and neutrality `v ≡ 0` at `μ = λ`.

## Source correspondence

* Equations `(1.20)`, `(1.21)`, `(1.25)`, and `(4.11)`, `` (with existence and
  uniqueness cited in ``), and the neutrality remark in the caption of
  `` in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped intervalIntegral

namespace Papers.arxiv_2105_06626

/-! ### Basic properties, concavity, energy identity, and inverse Hölder bounds -/

/-- Integrating `(1.20)` over `[0, 1]` with `v'(0) = 0` gives `v'(1) = μ - λ`. -/
theorem IsChargeConservingSol.derivWithin_one {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) : derivWithin v (Icc 0 1) 1 = mu - lam := by
  let g : ℝ → ℝ := fun s ↦
    mu * Real.exp (v s) / biNonlocalPosIntegral v - lam * Real.exp (-v s) / singleIonIntegral v
  have hi_pos : IntervalIntegrable (fun s ↦ mu * Real.exp (v s) / biNonlocalPosIntegral v)
      volume 0 1 := ((continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn h.continuousOn)).div_const _)
        |>.intervalIntegrable_of_Icc zero_le_one
  have hi_neg : IntervalIntegrable (fun s ↦ lam * Real.exp (-v s) / singleIonIntegral v)
      volume 0 1 := ((continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)).div_const _)
        |>.intervalIntegrable_of_Icc zero_le_one
  have hd_cont : ContinuousOn (derivWithin v (Icc 0 1)) (Icc 0 1) :=
    (h.contDiffOn.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := derivWithin v (Icc 0 1)) (f' := g) zero_lt_one
    (fun x hx ↦ (h.hasDerivWithinAt_derivWithin (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)) (hi_pos.sub hi_neg)
    ((hd_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one)))
    ((hd_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one)))
  rw [h.derivWithin_zero, sub_zero] at hftc
  rw [← hftc]; dsimp only [g]; rw [intervalIntegral.integral_sub hi_pos hi_neg]
  simp_rw [div_eq_mul_inv, mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    ← biNonlocalPosIntegral_def, ← singleIonIntegral_def,
    mul_inv_cancel₀ h.posIntegral_pos.ne', mul_inv_cancel₀ h.negIntegral_pos.ne', mul_one, mul_one]

private lemma pos_of_second_deriv_pos {b : ℝ} (hb : 0 < b) {y y' y'' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 b)) (hy'_cont : ContinuousOn y' (Icc 0 b))
    (hy0 : y 0 = 0) (hy'0 : y' 0 = 0)
    (hy : ∀ s ∈ Ioo 0 b, HasDerivAt y (y' s) s)
    (hy' : ∀ s ∈ Ioo 0 b, HasDerivAt y' (y'' s) s)
    (hy'' : ∀ s ∈ Ioo 0 b, 0 < y'' s) :
    ∀ s ∈ Ioc 0 b, 0 < y s := by
  have hy'_mono : StrictMonoOn y' (Icc 0 b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 b) (f' := y'') hy'_cont
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (hy' x hx).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact hy'' x hx)
  have hy_mono : StrictMonoOn y (Icc 0 b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 b) (f' := y') hy_cont
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (hy x hx).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [← hy'0]
        exact hy'_mono (left_mem_Icc.mpr hb.le) (Ioo_subset_Icc_self hx) hx.1)
  intro s hs; rw [← hy0]
  exact hy_mono (left_mem_Icc.mpr hb.le) (Ioc_subset_Icc_self hs) hs.1

private lemma pos_Ioc_of_exp_ode {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) (hc : c₂ < c₁) {y : ℝ → ℝ}
    (hy_c2 : ContDiffOn ℝ 2 y (Icc 0 1)) (hy0 : y 0 = 0)
    (hy'0 : derivWithin y (Icc 0 1) 0 = 0)
    (hy_ode : ∀ r ∈ Icc 0 1,
      iteratedDerivWithin 2 y (Icc 0 1) r = c₁ * Real.exp (y r) - c₂ * Real.exp (-y r)) :
    ∀ r ∈ Ioc 0 1, 0 < y r := by
  let y' : ℝ → ℝ := derivWithin y (Icc 0 1)
  let y'' : ℝ → ℝ := iteratedDerivWithin 2 y (Icc 0 1)
  have hy_cont : ContinuousOn y (Icc 0 1) := hy_c2.continuousOn
  have hy'_cont : ContinuousOn y' (Icc 0 1) :=
    (hy_c2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hy''_cont : ContinuousOn y'' (Icc 0 1) :=
    hy_c2.continuousOn_iteratedDerivWithin (n := 2) (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  have hy_d : ∀ s ∈ Ioo 0 1, HasDerivAt y (y' s) s := fun s hs ↦
    ((hy_c2.of_le one_le_two).differentiableOn one_ne_zero s
      (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hy'_d : ∀ s ∈ Ioo 0 1, HasDerivAt y' (y'' s) s := fun s hs ↦ by
    have h_it : HasDerivWithinAt (iteratedDerivWithin 1 y (Icc 0 1)) (y'' s) (Icc 0 1) s := by
      dsimp only [y'']; rw [iteratedDerivWithin_succ (n := 1)]
      exact ((hy_c2.differentiableOn_iteratedDerivWithin (m := 1) (n := 2) (by norm_num)
        (uniqueDiffOn_Icc zero_lt_one)) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
    rw [iteratedDerivWithin_one] at h_it
    exact h_it.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hy''0 : 0 < y'' 0 := by
    have h0 := hy_ode 0 (left_mem_Icc.mpr zero_le_one)
    rw [hy0, neg_zero, Real.exp_zero, mul_one, mul_one] at h0
    dsimp [y'']; linarith
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hy''_cont 0 (left_mem_Icc.mpr zero_le_one)) (y'' 0 / 2) (half_pos hy''0)
  let δ := min (1 / 2) (δ' / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ'_pos)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hy_δ : ∀ s ∈ Ioc 0 δ, 0 < y s :=
    pos_of_second_deriv_pos hδ_pos (hy_cont.mono (Icc_subset_Icc_right hδ_lt1.le))
      (hy'_cont.mono (Icc_subset_Icc_right hδ_lt1.le)) hy0 hy'0
      (fun s hs ↦ hy_d s ⟨hs.1, hs.2.trans hδ_lt1⟩)
      (fun s hs ↦ hy'_d s ⟨hs.1, hs.2.trans hδ_lt1⟩) fun s hs ↦ by
        have hlt := hδ'_ball ⟨hs.1.le, hs.2.le.trans hδ_lt1.le⟩ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
          exact hs.2.trans_le ((min_le_right _ _).trans (half_lt_self hδ'_pos).le))
        rw [Real.dist_eq, abs_lt] at hlt; linarith
  by_contra hnot; push Not at hnot
  obtain ⟨r₁, hr₁, hyr₁⟩ := hnot
  let S : Set ℝ := {r ∈ Ioc (0 : ℝ) 1 | y r ≤ 0}
  have hS_eq : S = Icc δ 1 ∩ {r ∈ Icc (0 : ℝ) 1 | y r ≤ 0} := by
    ext r; simp only [S, mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨⟨hr0, hr1⟩, hyr⟩
      have hδr : δ ≤ r := by
        by_contra hlt; push Not at hlt; exact (hy_δ r ⟨hr0, hlt.le⟩).not_ge hyr
      exact ⟨⟨hδr, hr1⟩, ⟨hr0.le, hr1⟩, hyr⟩
    · rintro ⟨⟨hδr, hr1⟩, _, hyr⟩; exact ⟨⟨hδ_pos.trans_le hδr, hr1⟩, hyr⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Icc.inter (hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hr₀_mem := hS_closed.csInf_mem ⟨r₁, hr₁, hyr₁⟩ ⟨0, fun _ hx ↦ hx.1.1.le⟩
  let r₀ := sInf S
  have hy_lt : ∀ s ∈ Ioo 0 r₀, 0 < y s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ hx ↦ hx.1.1.le⟩
      ⟨⟨hs.1, hs.2.le.trans hr₀_mem.1.2⟩, hle⟩)
  have hpos_r₀ : 0 < y r₀ :=
    pos_of_second_deriv_pos hr₀_mem.1.1 (hy_cont.mono (Icc_subset_Icc_right hr₀_mem.1.2))
      (hy'_cont.mono (Icc_subset_Icc_right hr₀_mem.1.2)) hy0 hy'0
      (fun s hs ↦ hy_d s ⟨hs.1, hs.2.trans_le hr₀_mem.1.2⟩)
      (fun s hs ↦ hy'_d s ⟨hs.1, hs.2.trans_le hr₀_mem.1.2⟩)
      (fun s hs ↦ by
        have hys := hy_lt s hs
        have h1 : 1 ≤ Real.exp (y s) := Real.one_le_exp hys.le
        have h2 : Real.exp (-y s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hys.le)
        rw [show y'' s = c₁ * Real.exp (y s) - c₂ * Real.exp (-y s) from
          hy_ode s ⟨hs.1.le, hs.2.le.trans hr₀_mem.1.2⟩]
        nlinarith)
      r₀ ⟨hr₀_mem.1.1, le_rfl⟩
  exact hpos_r₀.not_ge hr₀_mem.2

/-- For `0 < μ < λ`, the positive nonlocal coefficient is strictly smaller than the negative
nonlocal coefficient: `μ / ∫₀¹ exp v < λ / ∫₀¹ exp (-v)`. -/
theorem IsChargeConservingSol.posCoeff_lt_negCoeff {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v) :
    mu / biNonlocalPosIntegral v < lam / singleIonIntegral v := by
  let A := mu / biNonlocalPosIntegral v
  let B := lam / singleIonIntegral v
  have hA_pos : 0 < A := div_pos hmu h.posIntegral_pos
  have hlam : 0 < lam := hmu.trans hmul
  have hB_pos : 0 < B := div_pos hlam h.negIntegral_pos
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with hAB | hBA
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
    have hlip : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin 2 v (Icc 0 1) s‖ ≤ (2 * A * Real.exp M) * ‖v s‖ := fun s hs ↦ by
      have hvs : |v s| ≤ M := by simpa only [Real.norm_eq_abs] using hM s hs
      have hdiff : ‖(Real.exp (v s) - Real.exp (-v s)) - (Real.exp 0 - Real.exp (-0))‖ ≤
          (2 * Real.exp M) * ‖v s - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Icc (-M) M) (f := fun x ↦ Real.exp x - Real.exp (-x))
          (f' := fun x ↦ Real.exp x + Real.exp (-x)) (fun x _ ↦ by
            simpa only [mul_neg, mul_one, sub_neg_eq_add] using
              ((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_neg x).exp).hasDerivWithinAt)
          (fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
            linarith [Real.exp_le_exp.mpr hx.2,
              Real.exp_le_exp.mpr (by linarith [hx.1] : -x ≤ M)])
          (convex_Icc _ _) (by constructor <;> linarith) (abs_le.mp hvs)
      simp only [neg_zero, Real.exp_zero, sub_self, sub_zero] at hdiff
      have hAB' : lam * (singleIonIntegral v)⁻¹ = mu * (biNonlocalPosIntegral v)⁻¹ := by
        simpa only [div_eq_mul_inv] using hAB
      have hode : iteratedDerivWithin 2 v (Icc 0 1) s = A * (Real.exp (v s) - Real.exp (-v s)) := by
        rw [h.ode_Icc hs, div_eq_mul_inv, div_eq_mul_inv]
        calc mu * Real.exp (v s) * (biNonlocalPosIntegral v)⁻¹ -
              lam * Real.exp (-v s) * (singleIonIntegral v)⁻¹
            = (mu * (biNonlocalPosIntegral v)⁻¹) * Real.exp (v s) -
                (lam * (singleIonIntegral v)⁻¹) * Real.exp (-v s) := by ring
          _ = A * (Real.exp (v s) - Real.exp (-v s)) := by rw [hAB']; dsimp [A]; ring
      rw [hode, norm_mul, Real.norm_of_nonneg hA_pos.le]; nlinarith
    have hv_zero : ∀ t ∈ Icc (0 : ℝ) 1, v t = 0 := fun t ht ↦ by
      have hgr := TauCeti.max_norm_le_exp_of_second_order
        (fun s hs ↦ h.hasDerivWithinAt hs)
        (fun s hs ↦ by have hd := h.hasDerivWithinAt_derivWithin hs; rwa [← h.ode_Icc hs] at hd)
        hlip ht
      rw [h.val_zero, h.derivWithin_zero, norm_zero, max_self, zero_mul] at hgr
      exact norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hgr) (norm_nonneg _))
    have hpos1 : biNonlocalPosIntegral v = 1 := by
      rw [biNonlocalPosIntegral_def]
      calc ∫ s in (0 : ℝ)..1, Real.exp (v s) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le zero_le_one] at hs; rw [hv_zero s hs, Real.exp_zero]
        _ = 1 := by simp
    have hneg1 : singleIonIntegral v = 1 := by
      rw [singleIonIntegral_def]
      calc ∫ s in (0 : ℝ)..1, Real.exp (-v s) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le zero_le_one] at hs; rw [hv_zero s hs, neg_zero, Real.exp_zero]
        _ = 1 := by simp
    have hA_eq : A = mu := by dsimp [A]; rw [hpos1, div_one]
    have hB_eq : B = lam := by dsimp [B]; rw [hneg1, div_one]
    exact hmul.ne (by linarith [hAB, hA_eq, hB_eq])
  · have hv_pos : ∀ r ∈ Ioc 0 1, 0 < v r :=
      pos_Ioc_of_exp_ode hB_pos.le hBA h.contDiffOn h.val_zero h.derivWithin_zero
        fun r hr ↦ by rw [h.ode_Icc hr]; dsimp [A, B]; ring
    have hIpos : 1 < biNonlocalPosIntegral v := by
      rw [biNonlocalPosIntegral_def]
      have hd : 0 < ∫ s in (0 : ℝ)..1, (Real.exp (v s) - 1) := intervalIntegral.integral_pos
        zero_lt_one ((Real.continuous_exp.comp_continuousOn h.continuousOn).sub continuousOn_const)
        (fun s hs ↦ sub_nonneg.mpr (Real.one_le_exp (hv_pos s hs).le))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          sub_pos.mpr (Real.one_lt_exp_iff.mpr (hv_pos (1 / 2) ⟨by norm_num, by norm_num⟩))⟩
      rw [intervalIntegral.integral_sub (f := fun s ↦ Real.exp (v s)) (g := fun _ ↦ (1 : ℝ))
        ((Real.continuous_exp.comp_continuousOn h.continuousOn).intervalIntegrable_of_Icc
          zero_le_one) intervalIntegrable_const] at hd; simpa using hd
    have hIneg : singleIonIntegral v < 1 := by
      rw [singleIonIntegral_def]
      have hd : 0 < ∫ s in (0 : ℝ)..1, (1 - Real.exp (-v s)) := intervalIntegral.integral_pos
        zero_lt_one
        (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn h.continuousOn.neg))
        (fun s hs ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv_pos s hs).le)))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, sub_pos.mpr (Real.exp_lt_one_iff.mpr
          (neg_lt_zero.mpr (hv_pos (1 / 2) ⟨by norm_num, by norm_num⟩)))⟩
      rw [intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ Real.exp (-v s))
        intervalIntegrable_const ((Real.continuous_exp.comp_continuousOn
          h.continuousOn.neg).intervalIntegrable_of_Icc zero_le_one)] at hd; simpa using hd
    linarith [(div_lt_iff₀ h.posIntegral_pos).mpr (lt_mul_of_one_lt_right hmu hIpos),
      (lt_div_iff₀ h.negIntegral_pos).mpr (mul_lt_of_lt_one_right hlam hIneg)]

/-- Any solution with `0 < μ < λ` is strictly negative on `(0, 1]`. -/
theorem IsChargeConservingSol.neg_of_mem_Ioc {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v)
    {r : ℝ} (hr : r ∈ Ioc 0 1) : v r < 0 := by
  let A := mu / biNonlocalPosIntegral v
  let B := lam / singleIonIntegral v
  have hAB : A < B := h.posCoeff_lt_negCoeff hmu hmul
  have hA_pos : 0 ≤ A := (div_pos hmu h.posIntegral_pos).le
  have hc1 : ContinuousOn (iteratedDerivWithin 2 (-v) (Icc 0 1)) (Icc 0 1) :=
    h.contDiffOn.neg.continuousOn_iteratedDerivWithin (n := 2) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)
  have hc2 : ContinuousOn
      (fun x ↦ B * Real.exp ((-v) x) - A * Real.exp (-((-v) x))) (Icc 0 1) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)).sub
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h.continuousOn.neg.neg))
  have h_it : ∀ x ∈ Icc 0 1,
      iteratedDerivWithin 2 (-v) (Icc 0 1) x =
        B * Real.exp ((-v) x) - A * Real.exp (-((-v) x)) := fun x hx ↦ by
    have hclo : x ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    have hne : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclo
    refine tendsto_nhds_unique_of_eventuallyEq ((hc1 x hx).mono Ioo_subset_Icc_self)
      ((hc2 x hx).mono Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hz]
    have hd1 : deriv (-v) =ᶠ[𝓝 z] -(deriv v) := Eventually.of_forall fun _ ↦ deriv.neg
    rw [hd1.deriv_eq, deriv.neg, ← iteratedDerivWithin_two_Icc_eq_deriv_deriv hz, h.ode hz]
    simp only [Pi.neg_apply, neg_neg]; dsimp [A, B]; ring
  have hneg_zero : derivWithin (-v) (Icc 0 1) 0 = 0 := by
    rw [derivWithin.neg, h.derivWithin_zero, neg_zero]
  simpa using pos_Ioc_of_exp_ode hA_pos hAB h.contDiffOn.neg
    (by simp [h.val_zero]) hneg_zero h_it r hr

/-- Any solution with `0 < μ < λ` is nonpositive on `[0, 1]`. -/
theorem IsChargeConservingSol.nonpos {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v)
    {r : ℝ} (hr : r ∈ Icc 0 1) : v r ≤ 0 := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · exact h.val_zero.le
  · exact (h.neg_of_mem_Ioc hmu hmul ⟨hr0, hr.2⟩).le

/-- For `0 < μ < λ`, the second derivative `v''` is strictly negative on `[0, 1]`. -/
theorem IsChargeConservingSol.iteratedDerivWithin_two_neg {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    iteratedDerivWithin 2 v (Icc 0 1) r < 0 := by
  have hAB := h.posCoeff_lt_negCoeff hmu hmul
  have hA_pos : 0 < mu / biNonlocalPosIntegral v := div_pos hmu h.posIntegral_pos
  have hB_pos : 0 < lam / singleIonIntegral v := div_pos (hmu.trans hmul) h.negIntegral_pos
  have hvr := h.nonpos hmu hmul hr
  have hA1 : mu * Real.exp (v r) / biNonlocalPosIntegral v ≤ mu / biNonlocalPosIntegral v := by
    rw [mul_div_right_comm]; exact mul_le_of_le_one_right hA_pos.le (Real.exp_le_one_iff.mpr hvr)
  have hB1 : lam / singleIonIntegral v ≤ lam * Real.exp (-v r) / singleIonIntegral v := by
    rw [mul_div_right_comm]
    exact le_mul_of_one_le_right hB_pos.le (Real.one_le_exp (neg_nonneg.mpr hvr))
  rw [h.ode_Icc hr]; linarith

/-- For `0 < μ < λ`, the first derivative `v'` is strictly negative on `(0, 1]`. -/
theorem IsChargeConservingSol.derivWithin_neg {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v)
    {r : ℝ} (hr : r ∈ Ioc 0 1) :
    derivWithin v (Icc 0 1) r < 0 := by
  have hd_cont : ContinuousOn (derivWithin v (Icc 0 1)) (Icc 0 1) :=
    (h.contDiffOn.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hanti : StrictAntiOn (derivWithin v (Icc 0 1)) (Icc 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1)
      (f' := iteratedDerivWithin 2 v (Icc 0 1)) hd_cont (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [interior_Icc] at hx
      have h_it : HasDerivWithinAt (iteratedDerivWithin 1 v (Icc 0 1))
          (iteratedDerivWithin 2 v (Icc 0 1) x) (Icc 0 1) x := by
        rw [iteratedDerivWithin_succ (n := 1)]
        exact ((h.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (n := 2) (by norm_num)
          (uniqueDiffOn_Icc zero_lt_one)) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      rw [iteratedDerivWithin_one] at h_it; exact h_it.mono interior_subset
    · rw [interior_Icc] at hx
      exact h.iteratedDerivWithin_two_neg hmu hmul (Ioo_subset_Icc_self hx)
  have hlt := hanti (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self hr) hr.1
  rwa [h.derivWithin_zero] at hlt

/-- For `0 < μ < λ`, the first derivative `v'` is nonpositive on `[0, 1]`. -/
theorem IsChargeConservingSol.derivWithin_nonpos {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    derivWithin v (Icc 0 1) r ≤ 0 := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · exact h.derivWithin_zero.le
  · exact (h.derivWithin_neg hmu hmul ⟨hr0, hr.2⟩).le

/-- For `0 < μ < λ`, `v` is strictly decreasing on `[0, 1]`. -/
theorem IsChargeConservingSol.strictAntiOn {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v) :
    StrictAntiOn v (Icc 0 1) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1)
    (f' := derivWithin v (Icc 0 1)) h.continuousOn
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (h.hasDerivWithinAt (Ioo_subset_Icc_self hx)).mono interior_subset)
    (fun x hx ↦ by rw [interior_Icc] at hx; exact h.derivWithin_neg hmu hmul ⟨hx.1, hx.2.le⟩)

/-- For `0 < μ < λ`, `v` is strictly concave on `[0, 1]`. -/
theorem IsChargeConservingSol.strictConcaveOn {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v) :
    StrictConcaveOn ℝ (Icc 0 1) v := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) h.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  change deriv (deriv v) x < 0
  rw [← iteratedDerivWithin_two_Icc_eq_deriv_deriv hx]
  exact h.iteratedDerivWithin_two_neg hmu hmul (Ioo_subset_Icc_self hx)

/-- The energy identity `(4.11)` on `[0, 1]` for any `IsChargeConservingSol`. -/
theorem IsChargeConservingSol.energy_identity {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) {r : ℝ} (hr : r ∈ Icc 0 1) :
    (derivWithin v (Icc 0 1) r) ^ 2 / 2 =
      mu * (Real.exp (v r) - 1) / biNonlocalPosIntegral v +
        lam * (Real.exp (-v r) - 1) / singleIonIntegral v := by
  let E : ℝ → ℝ := fun s ↦
    (derivWithin v (Icc 0 1) s) ^ 2 / 2 -
      (mu * (Real.exp (v s) - 1) / biNonlocalPosIntegral v +
        lam * (Real.exp (-v s) - 1) / singleIonIntegral v)
  have hE_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt E 0 (Icc 0 1) s := fun s hs ↦ by
    have hd1 := h.hasDerivWithinAt hs
    have h1 : HasDerivWithinAt (fun t ↦ (derivWithin v (Icc 0 1) t) ^ 2 / 2)
        (derivWithin v (Icc 0 1) s *
          (mu * Real.exp (v s) / biNonlocalPosIntegral v -
            lam * Real.exp (-v s) / singleIonIntegral v)) (Icc 0 1) s := by
      convert ((h.hasDerivWithinAt_derivWithin hs).pow 2).div_const 2 using 1; ring
    have h2 := ((hd1.exp.sub_const 1).const_mul mu).div_const (biNonlocalPosIntegral v)
    have h3 := ((hd1.neg.exp.sub_const 1).const_mul lam).div_const (singleIonIntegral v)
    convert h1.sub (h2.add h3) using 1
    simp only [Pi.neg_apply]; ring
  have hconst : E r = E 0 :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hE_deriv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hE_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      hr (left_mem_Icc.mpr zero_le_one)
  have hE0 : E 0 = 0 := by simp [E, h.val_zero, h.derivWithin_zero]
  rw [hE0] at hconst; exact sub_eq_zero.mp hconst

private lemma one_le_biNonlocalPosIntegral_mul_singleIonIntegral {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 1)) :
    1 ≤ biNonlocalPosIntegral v * singleIonIntegral v := by
  have hIpos := biNonlocalPosIntegral_pos_of_continuousOn hv
  let t := (biNonlocalPosIntegral v)⁻¹
  have h1 : IntervalIntegrable (fun s ↦ t ^ 2 * Real.exp (v s)) volume 0 1 :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hv)).intervalIntegrable_of_Icc
      zero_le_one
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ 2 * t) volume 0 1 := intervalIntegrable_const
  have h3 : IntervalIntegrable (fun s ↦ Real.exp (-v s)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn hv.neg).intervalIntegrable_of_Icc zero_le_one
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1,
      (t * Real.exp (v s / 2) - Real.exp (-v s / 2)) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexpand : (fun s ↦ (t * Real.exp (v s / 2) - Real.exp (-v s / 2)) ^ 2) =
      fun s ↦ t ^ 2 * Real.exp (v s) - 2 * t + Real.exp (-v s) := by
    ext s
    have hsq1 : Real.exp (v s / 2) * Real.exp (v s / 2) = Real.exp (v s) := by
      rw [← Real.exp_add]; ring_nf
    have hsq2 : Real.exp (-v s / 2) * Real.exp (-v s / 2) = Real.exp (-v s) := by
      rw [← Real.exp_add]; ring_nf
    have hcross : Real.exp (v s / 2) * Real.exp (-v s / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (t * Real.exp (v s / 2) - Real.exp (-v s / 2)) ^ 2
        = t ^ 2 * (Real.exp (v s / 2) * Real.exp (v s / 2)) -
            2 * t * (Real.exp (v s / 2) * Real.exp (-v s / 2)) +
            Real.exp (-v s / 2) * Real.exp (-v s / 2) := by ring
      _ = t ^ 2 * Real.exp (v s) - 2 * t + Real.exp (-v s) := by rw [hsq1, hsq2, hcross]; ring
  rw [hexpand, intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    ← biNonlocalPosIntegral_def, ← singleIonIntegral_def] at hnonneg
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hnonneg
  have hcalc : t ^ 2 * biNonlocalPosIntegral v - 2 * t + singleIonIntegral v =
      singleIonIntegral v - (biNonlocalPosIntegral v)⁻¹ := by
    dsimp [t]; field_simp [hIpos.ne']; ring
  rw [hcalc] at hnonneg
  calc (1 : ℝ) = biNonlocalPosIntegral v * (biNonlocalPosIntegral v)⁻¹ :=
        (mul_inv_cancel₀ hIpos.ne').symm
    _ ≤ biNonlocalPosIntegral v * singleIonIntegral v :=
        mul_le_mul_of_nonneg_left (by linarith) hIpos.le

/-- Lower Cauchy--Schwarz bound `1 ≤ ∫₀¹ exp v * ∫₀¹ exp (-v)` of `(1.25)`. -/
theorem IsChargeConservingSol.one_le_posIntegral_mul_negIntegral {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) :
    1 ≤ biNonlocalPosIntegral v * singleIonIntegral v :=
  one_le_biNonlocalPosIntegral_mul_singleIonIntegral h.continuousOn

/-- Upper inverse Hölder bound `∫₀¹ exp v * ∫₀¹ exp (-v) ≤ λ / μ` of `(1.25)` for `0 < μ < λ`. -/
theorem IsChargeConservingSol.posIntegral_mul_negIntegral_le {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v) :
    biNonlocalPosIntegral v * singleIonIntegral v ≤ lam / mu := by
  have hIpos := h.posIntegral_pos
  have hIneg := h.negIntegral_pos
  have hle1 : biNonlocalPosIntegral v ≤ 1 := by
    rw [biNonlocalPosIntegral_def]
    calc ∫ s in (0 : ℝ)..1, Real.exp (v s) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((Real.continuous_exp.comp_continuousOn h.continuousOn).intervalIntegrable_of_Icc
              zero_le_one) intervalIntegrable_const fun s hs ↦
            Real.exp_le_one_iff.mpr (h.nonpos hmu hmul hs)
      _ = 1 := by simp
  have h1 : mu * singleIonIntegral v < lam * biNonlocalPosIntegral v := by
    linarith [(div_lt_div_iff₀ hIpos hIneg).mp (h.posCoeff_lt_negCoeff hmu hmul)]
  have hlam : 0 ≤ lam := (hmu.trans hmul).le
  have h2 : mu * (biNonlocalPosIntegral v * singleIonIntegral v) ≤ lam :=
    calc mu * (biNonlocalPosIntegral v * singleIonIntegral v)
        = biNonlocalPosIntegral v * (mu * singleIonIntegral v) := by ring
      _ ≤ biNonlocalPosIntegral v * (lam * biNonlocalPosIntegral v) :=
          mul_le_mul_of_nonneg_left h1.le hIpos.le
      _ ≤ 1 * (lam * 1) :=
          mul_le_mul hle1 (mul_le_mul_of_nonneg_left hle1 hlam)
            (mul_nonneg hlam hIpos.le) zero_le_one
      _ = lam := by ring
  exact (le_div_iff₀ hmu).mpr (by linarith)

/-- Bilateral nonlocal coefficient product bounds `(1.25)` for `0 < μ < λ`. -/
theorem IsChargeConservingSol.coeff_prod_bounds {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v) :
    mu ^ 2 ≤ (mu / biNonlocalPosIntegral v) * (lam / singleIonIntegral v) ∧
      (mu / biNonlocalPosIntegral v) * (lam / singleIonIntegral v) ≤ mu * lam := by
  have hprod_pos := mul_pos h.posIntegral_pos h.negIntegral_pos
  have hml_pos := mul_pos hmu (hmu.trans hmul)
  have heq : (mu / biNonlocalPosIntegral v) * (lam / singleIonIntegral v) =
      (mu * lam) / (biNonlocalPosIntegral v * singleIonIntegral v) := by ring
  rw [heq]
  refine ⟨(le_div_iff₀ hprod_pos).mpr ?_,
    div_le_self hml_pos.le h.one_le_posIntegral_mul_negIntegral⟩
  calc mu ^ 2 * (biNonlocalPosIntegral v * singleIonIntegral v)
      ≤ mu ^ 2 * (lam / mu) :=
        mul_le_mul_of_nonneg_left (h.posIntegral_mul_negIntegral_le hmu hmul) (sq_nonneg mu)
    _ = mu * lam := by field_simp [hmu.ne']

/-! ### Global existence and uniqueness of `IsChargeConservingSol` for `0 < μ < λ` -/

private lemma pb_one_sub_sq_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  nlinarith [hu.1, hu.2]

private lemma pb_poly_pos {k u : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 - k + k * u ^ 2 := by
  have := pb_one_sub_sq_pos hu
  nlinarith [hk.1, hk.2, sq_nonneg u]

private lemma Icc_subset_Ioo_neg_one_one {U : ℝ} (_hU0 : 0 ≤ U) (hU1 : U < 1) :
    Icc (0 : ℝ) U ⊆ Ioo (-1) 1 := fun _ hu ↦ ⟨by linarith [hu.1], hu.2.trans_lt hU1⟩

/-- Existence of a `C²([0, 1])` solution to `(1.20)–(1.21)` for `0 < μ < λ`. -/
theorem exists_isChargeConservingSol {mu lam : ℝ} (hmu : 0 < mu) (hmul : mu < lam) :
    ∃ v : ℝ → ℝ, IsChargeConservingSol mu lam v := by
  obtain ⟨k, hk, U, hU, hlam_eq, hmu_eq⟩ := exists_pbParams hmu hmul
  let L := pbI0 k U
  have hL_pos : 0 < L := pbI0_pos hk hU
  obtain ⟨ψ, _, hψ_c1, hψ_left, hψ_right⟩ := TauCeti.exists_contDiff_inverse_intervalIntegral
    hU.1.le (continuousOn_pbWeight_Icc hk hU.1.le hU.2)
    (fun u hu ↦ pbWeight_pos hk (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 hu))
  let u : ℝ → ℝ := fun r ↦ ψ (L * r)
  let v : ℝ → ℝ := fun r ↦ Real.log (1 - u r ^ 2)
  have hu_mem : ∀ r ∈ Icc (0 : ℝ) 1, u r ∈ Icc 0 U := fun r hr ↦
    (hψ_right (L * r) ⟨mul_nonneg hL_pos.le hr.1, mul_le_of_le_one_right hL_pos.le hr.2⟩).1
  have hu0 : u 0 = 0 := by
    dsimp [u]; rw [mul_zero]
    simpa [pbI0_def] using hψ_left 0 (left_mem_Icc.mpr hU.1.le)
  have hu1 : u 1 = U := by
    dsimp [u]; rw [mul_one]; exact hψ_left U (right_mem_Icc.mpr hU.1.le)
  have hv0 : v 0 = 0 := by simp [v, hu0]
  have hu_deriv : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt u (L * (pbWeight k (u r))⁻¹) r := fun r hr ↦ by
    have hLr : L * r ∈ Icc 0 L := ⟨mul_nonneg hL_pos.le hr.1, mul_le_of_le_one_right hL_pos.le hr.2⟩
    have hlin : HasDerivAt (fun x : ℝ ↦ L * x) L r := by simpa using (hasDerivAt_id' r).const_mul L
    have hc := (hψ_right (L * r) hLr).2.2.comp r hlin
    simpa [u, Function.comp_def, mul_comm L] using hc
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    (hψ_c1.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  have hu_deriv_cont : ContinuousOn (fun r ↦ L * (pbWeight k (u r))⁻¹) (Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_pbWeight hk).comp hu_cont
      (fun r hr ↦ Icc_subset_Ioo_neg_one_one hU.1.le hU.2 (hu_mem r hr)) |>.inv₀
      fun r hr ↦ (pbWeight_pos hk (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 (hu_mem r hr))).ne')
  have hQ_pos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < 1 - u r ^ 2 := fun r hr ↦
    pb_one_sub_sq_pos (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 (hu_mem r hr))
  have hP_pos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < 1 - k + k * u r ^ 2 := fun r hr ↦
    pb_poly_pos hk (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 (hu_mem r hr))
  have hpos_int : biNonlocalPosIntegral v = L⁻¹ * pbIMinus k U := by
    rw [biNonlocalPosIntegral_def, pbIMinus_def]
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 1)
      (f := u) (f' := fun r ↦ L * (pbWeight k (u r))⁻¹)
      (g := fun y ↦ (1 - y ^ 2) * pbWeight k y)
      (fun r hr ↦ hu_deriv r (by rwa [uIcc_of_le zero_le_one] at hr))
      (by rwa [uIcc_of_le zero_le_one])
      ((continuousOn_pbMinus_integrand hk hU.1.le hU.2).mono
        (by rintro y ⟨r, hr, rfl⟩; rw [uIcc_of_le zero_le_one] at hr; exact hu_mem r hr))
    rw [hu0, hu1] at hsub
    have heq : ∫ r in (0 : ℝ)..1, Real.exp (v r) = L⁻¹ *
        ∫ r in (0 : ℝ)..1, ((1 - u r ^ 2) * pbWeight k (u r)) * (L * (pbWeight k (u r))⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le zero_le_one] at hr
      have hw_ne := (pbWeight_pos hk (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 (hu_mem r hr))).ne'
      dsimp [v]; rw [Real.exp_log (hQ_pos r hr)]; field_simp [hL_pos.ne', hw_ne]
    rw [heq]; exact congrArg (L⁻¹ * ·) hsub
  have hneg_int : singleIonIntegral v = L⁻¹ * pbIPlus k U := by
    rw [singleIonIntegral_def, pbIPlus_def]
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 1)
      (f := u) (f' := fun r ↦ L * (pbWeight k (u r))⁻¹)
      (g := fun y ↦ (1 - y ^ 2)⁻¹ * pbWeight k y)
      (fun r hr ↦ hu_deriv r (by rwa [uIcc_of_le zero_le_one] at hr))
      (by rwa [uIcc_of_le zero_le_one])
      ((continuousOn_pbPlus_integrand hk hU.1.le hU.2).mono
        (by rintro y ⟨r, hr, rfl⟩; rw [uIcc_of_le zero_le_one] at hr; exact hu_mem r hr))
    rw [hu0, hu1] at hsub
    have heq : ∫ r in (0 : ℝ)..1, Real.exp (-v r) = L⁻¹ *
        ∫ r in (0 : ℝ)..1, ((1 - u r ^ 2)⁻¹ * pbWeight k (u r)) * (L * (pbWeight k (u r))⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le zero_le_one] at hr
      have hw_ne := (pbWeight_pos hk (Icc_subset_Ioo_neg_one_one hU.1.le hU.2 (hu_mem r hr))).ne'
      dsimp [v]; rw [Real.exp_neg, Real.exp_log (hQ_pos r hr)]; field_simp [hL_pos.ne', hw_ne]
    rw [heq]; exact congrArg (L⁻¹ * ·) hsub
  let J₁ : ℝ → ℝ := fun r ↦
    -L * (Real.sqrt 2 * u r * Real.sqrt (1 - k + k * u r ^ 2) / Real.sqrt (1 - u r ^ 2))
  let J₂ : ℝ → ℝ := fun r ↦ k * L ^ 2 * (1 - u r ^ 2) - L ^ 2 * (1 - u r ^ 2)⁻¹
  let J : ℕ → ℝ → ℝ
    | 0 => v
    | 1 => J₁
    | _ => J₂
  have hJc : ∀ j ≤ 2, ContinuousOn (J j) (Icc 0 1) := fun j _ ↦ by
    rcases j with _ | _ | _
    · exact ((continuousOn_const.sub (hu_cont.pow 2)).log fun r hr ↦ (hQ_pos r hr).ne')
    · exact continuousOn_const.mul
        ((((continuousOn_const.mul hu_cont).mul
          ((continuousOn_const.add (continuousOn_const.mul (hu_cont.pow 2))).sqrt)).div
          ((continuousOn_const.sub (hu_cont.pow 2)).sqrt))
          fun r hr ↦ (Real.sqrt_pos.mpr (hQ_pos r hr)).ne')
    · exact (continuousOn_const.mul (continuousOn_const.sub (hu_cont.pow 2))).sub
        (continuousOn_const.mul ((continuousOn_const.sub (hu_cont.pow 2)).inv₀
          fun r hr ↦ (hQ_pos r hr).ne'))
  have hJd : ∀ j < 2, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (J j) (J (j + 1) r) r := by
    intro j hj r hr
    have hr_icc := Ioo_subset_Icc_self hr
    have hr_ioo := Icc_subset_Ioo_neg_one_one hU.1.le hU.2 (hu_mem r hr_icc)
    have hQ := hQ_pos r hr_icc
    have hP := hP_pos r hr_icc
    rcases j with _ | _ | _
    · have hQ_d : HasDerivAt (fun x ↦ 1 - u x ^ 2) (-2 * u r * (L * (pbWeight k (u r))⁻¹)) r := by
        convert (hasDerivAt_const r (1 : ℝ)).fun_sub ((hu_deriv r hr_icc).pow 2) using 1; ring
      change HasDerivAt v (J₁ r) r
      convert hQ_d.log hQ.ne' using 1
      dsimp only [J₁]
      rw [pbWeight_def, inv_div, Real.sqrt_mul hQ.le]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hsqQ : Real.sqrt (1 - u r ^ 2) ^ 2 = 1 - u r ^ 2 := Real.sq_sqrt hQ.le
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hQ).ne', hQ.ne']
      simp only [hsq2, hsqQ]; ring
    · have hc := ((hasDerivAt_pbAux hk hr_ioo).comp r (hu_deriv r hr_icc)).const_mul (-L)
      change HasDerivAt J₁ (J₂ r) r
      have hJ_eq : J₂ r = -L * (((1 - u r ^ 2)⁻¹ - k * (1 - u r ^ 2)) * pbWeight k (u r) *
          (L * (pbWeight k (u r))⁻¹)) := by
        dsimp only [J₂]
        have hw_ne := (pbWeight_pos hk hr_ioo).ne'
        field_simp [hw_ne, hQ.ne']; ring
      rw [hJ_eq]
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    · omega
  have hv_c2 : ContDiffOn ℝ 2 v (Icc 0 1) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet (eqOn_refl _ _) hJc hJd
  have hjet1 := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet zero_lt_one
    (eqOn_refl _ _) hJc hJd (j := 1) (by omega)
  have hjet2 := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet zero_lt_one
    (eqOn_refl _ _) hJc hJd (j := 2) le_rfl
  refine ⟨v, hv_c2, hv0, ?_, fun r hr ↦ ?_⟩
  · have h0 := hjet1 (left_mem_Icc.mpr zero_le_one)
    rw [iteratedDerivWithin_one] at h0
    change derivWithin v (Icc 0 1) 0 = J₁ 0 at h0
    simpa [J₁, hu0] using h0
  · have hr_icc := Ioo_subset_Icc_self hr
    have h2 := hjet2 hr_icc
    change iteratedDerivWithin 2 v (Icc 0 1) r = J₂ r at h2
    dsimp only [J₂] at h2
    rw [h2, hpos_int, hneg_int]
    have hQ := hQ_pos r hr_icc
    dsimp [v]
    rw [Real.exp_log hQ, Real.exp_neg, Real.exp_log hQ]
    have hIm_ne := (pbIMinus_pos hk hU).ne'
    have hIp_ne := (pbIPlus_pos hk hU).ne'
    have hA_eq : mu * (1 - u r ^ 2) / (L⁻¹ * pbIMinus k U) = k * L ^ 2 * (1 - u r ^ 2) := by
      rw [← hmu_eq]; dsimp [L]; field_simp [hL_pos.ne', hIm_ne]
    have hB_eq : lam * (1 - u r ^ 2)⁻¹ / (L⁻¹ * pbIPlus k U) = L ^ 2 * (1 - u r ^ 2)⁻¹ := by
      rw [← hlam_eq]; dsimp [L]; field_simp [hL_pos.ne', hIp_ne]
    rw [hA_eq, hB_eq]

private lemma isChargeConservingSol_quadrature {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (h : IsChargeConservingSol mu lam v) :
    let k := (mu / biNonlocalPosIntegral v) / (lam / singleIonIntegral v)
    let U := Real.sqrt (1 - Real.exp (v 1))
    k ∈ Ioo (0 : ℝ) 1 ∧ U ∈ Ioo (0 : ℝ) 1 ∧
      pbI0 k U * pbIPlus k U = lam ∧ k * pbI0 k U * pbIMinus k U = mu ∧
      ∀ r ∈ Icc (0 : ℝ) 1,
        Real.sqrt (1 - Real.exp (v r)) ∈ Icc 0 U ∧
          pbI0 k (Real.sqrt (1 - Real.exp (v r))) = r * pbI0 k U := by
  let A := mu / biNonlocalPosIntegral v
  let B := lam / singleIonIntegral v
  let k := A / B
  let U := Real.sqrt (1 - Real.exp (v 1))
  let u : ℝ → ℝ := fun r ↦ Real.sqrt (1 - Real.exp (v r))
  have hA_pos : 0 < A := div_pos hmu h.posIntegral_pos
  have hB_pos : 0 < B := div_pos (hmu.trans hmul) h.negIntegral_pos
  have hk : k ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hA_pos hB_pos, (div_lt_one hB_pos).mpr (h.posCoeff_lt_negCoeff hmu hmul)⟩
  have h1m1_pos : 0 < 1 - Real.exp (v 1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (h.neg_of_mem_Ioc hmu hmul ⟨zero_lt_one, le_rfl⟩))
  have hU_pos : 0 < U := Real.sqrt_pos.mpr h1m1_pos
  have hU_lt1 : U < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt h1m1_pos.le (by linarith [Real.exp_pos (v 1)])
  have hU : U ∈ Ioo (0 : ℝ) 1 := ⟨hU_pos, hU_lt1⟩
  have hu_mem : ∀ r ∈ Icc (0 : ℝ) 1, u r ∈ Icc 0 U := fun r hr ↦ by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
    rcases hr.2.eq_or_lt with rfl | hr1
    · exact le_rfl
    · linarith [Real.exp_le_exp.mpr
        ((h.strictAntiOn hmu hmul hr (right_mem_Icc.mpr zero_le_one) hr1).le)]
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn h.continuousOn)).sqrt
  have hu0 : u 0 = 0 := by simp [u, h.val_zero]
  have hu1 : u 1 = U := rfl
  let u' : ℝ → ℝ := fun s ↦ -Real.exp (v s) * derivWithin v (Icc 0 1) s / (2 * u s)
  have hu_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' s) s := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    have h1ms_pos : 0 < 1 - Real.exp (v s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (h.neg_of_mem_Ioc hmu hmul ⟨hs.1, hs.2.le⟩))
    have hvd : HasDerivAt v (derivWithin v (Icc 0 1) s) s :=
      (h.hasDerivWithinAt hs_icc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h1md : HasDerivAt (fun x ↦ 1 - Real.exp (v x))
        (-Real.exp (v s) * derivWithin v (Icc 0 1) s) s := by
      convert (hasDerivAt_const s (1 : ℝ)).fun_sub hvd.exp using 1; ring
    simpa [u, u', div_eq_mul_inv] using HasDerivAt.sqrt h1md h1ms_pos.ne'
  have hu'_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < u' s := fun s hs ↦ by
    have hus_pos : 0 < u s := Real.sqrt_pos.mpr
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (h.neg_of_mem_Ioc hmu hmul ⟨hs.1, hs.2.le⟩)))
    have hdv_neg := h.derivWithin_neg hmu hmul ⟨hs.1, hs.2.le⟩
    have hnum : 0 < -Real.exp (v s) * derivWithin v (Icc 0 1) s :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.exp_pos _)) hdv_neg
    exact div_pos hnum (by positivity)
  have hw_prod : ∀ s ∈ Ioo (0 : ℝ) 1, pbWeight k (u s) * u' s = Real.sqrt B := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    have h1ms_pos : 0 < 1 - Real.exp (v s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (h.neg_of_mem_Ioc hmu hmul ⟨hs.1, hs.2.le⟩))
    have hus_pos : 0 < u s := Real.sqrt_pos.mpr h1ms_pos
    have hus_sq : u s ^ 2 = 1 - Real.exp (v s) := Real.sq_sqrt h1ms_pos.le
    have h1mu2 : 1 - u s ^ 2 = Real.exp (v s) := by linarith
    have hdv_neg := h.derivWithin_neg hmu hmul ⟨hs.1, hs.2.le⟩
    have hP_pos : 0 < 1 - k + k * u s ^ 2 :=
      pb_poly_pos hk ⟨by linarith [(hu_mem s hs_icc).1], (hu_mem s hs_icc).2.trans_lt hU_lt1⟩
    have hQ_pos : 0 < 1 - u s ^ 2 := by rw [h1mu2]; exact Real.exp_pos _
    have hdv_sq : (derivWithin v (Icc 0 1) s) ^ 2 =
        2 * B * u s ^ 2 * (1 - k + k * u s ^ 2) / (1 - u s ^ 2) := by
      have hen := h.energy_identity hs_icc
      rw [mul_div_right_comm mu, mul_div_right_comm lam] at hen
      have hA_eq : mu / biNonlocalPosIntegral v = k * (lam / singleIonIntegral v) := by
        dsimp only [k, A, B]; exact (div_mul_cancel₀ A hB_pos.ne').symm
      rw [hA_eq, Real.exp_neg, ← h1mu2] at hen
      dsimp only [B]
      field_simp [hQ_pos.ne', h.negIntegral_pos.ne'] at hen ⊢
      linarith
    have hneg_dv : -derivWithin v (Icc 0 1) s =
        Real.sqrt (2 * B) * u s * Real.sqrt (1 - k + k * u s ^ 2) / Real.sqrt (1 - u s ^ 2) := by
      have hrhs_nn : 0 ≤ Real.sqrt (2 * B) * u s * Real.sqrt (1 - k + k * u s ^ 2) /
          Real.sqrt (1 - u s ^ 2) := by positivity
      have hsq_rhs : (Real.sqrt (2 * B) * u s * Real.sqrt (1 - k + k * u s ^ 2) /
          Real.sqrt (1 - u s ^ 2)) ^ 2 =
          2 * B * u s ^ 2 * (1 - k + k * u s ^ 2) / (1 - u s ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hP_pos.le, Real.sq_sqrt hQ_pos.le]
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -derivWithin v (Icc 0 1) s),
        ← Real.sqrt_sq hrhs_nn, neg_sq, hdv_sq, hsq_rhs]
    have hu'_eq : u' s = (1 - u s ^ 2) * (-derivWithin v (Icc 0 1) s) / (2 * u s) := by
      dsimp only [u']; rw [← h1mu2]; ring
    have hw_eq : pbWeight k (u s) =
        Real.sqrt 2 / (Real.sqrt (1 - u s ^ 2) * Real.sqrt (1 - k + k * u s ^ 2)) := by
      rw [pbWeight_def, Real.sqrt_mul hQ_pos.le]
    have h2B_eq : Real.sqrt (2 * B) = Real.sqrt 2 * Real.sqrt B := Real.sqrt_mul zero_le_two B
    have hs2_ne := (Real.sqrt_pos.mpr two_pos).ne'
    have hsQ_ne := (Real.sqrt_pos.mpr hQ_pos).ne'
    have hsP_ne := (Real.sqrt_pos.mpr hP_pos).ne'
    have hu_ne := hus_pos.ne'
    have hsqQ : Real.sqrt (1 - u s ^ 2) * Real.sqrt (1 - u s ^ 2) = 1 - u s ^ 2 :=
      Real.mul_self_sqrt hQ_pos.le
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc pbWeight k (u s) * u' s
        = (Real.sqrt 2 / (Real.sqrt (1 - u s ^ 2) * Real.sqrt (1 - k + k * u s ^ 2))) *
            ((1 - u s ^ 2) * (Real.sqrt 2 * Real.sqrt B * u s *
              Real.sqrt (1 - k + k * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) / (2 * u s)) := by
          rw [hw_eq, hu'_eq, hneg_dv, h2B_eq, mul_assoc (Real.sqrt 2)]
      _ = (Real.sqrt 2 * Real.sqrt 2) * (1 - u s ^ 2) * Real.sqrt B /
            (2 * (Real.sqrt (1 - u s ^ 2) * Real.sqrt (1 - u s ^ 2))) := by
          field_simp [hsQ_ne, hsP_ne, hu_ne]
          have hsP' : Real.sqrt (1 - k + u s ^ 2 * k) ≠ 0 := by rwa [mul_comm (u s ^ 2) k]
          exact div_self hsP'
      _ = Real.sqrt B := by rw [hsq2, hsqQ]; field_simp [hQ_pos.ne']
  have hlim_eps : ∀ (ϕ : ℝ → ℝ), ContinuousOn ϕ (Ico 0 1) →
      ∀ r ∈ Ioo (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..(u r), ϕ y * pbWeight k y) = Real.sqrt B * ∫ s in (0 : ℝ)..r, ϕ (u s) := by
    intro ϕ hϕ r hr
    let G : ℝ → ℝ := fun y ↦ ∫ w in (0 : ℝ)..y, ϕ w * pbWeight k w
    have hG_cont : ContinuousOn G (Ico 0 1) :=
      (continuousOn_integral_mul_pbWeight hϕ).comp
        (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hk, hy⟩
    have hint_ϕ : ContinuousOn (fun s ↦ ϕ (u s)) (Icc 0 r) :=
      hϕ.comp (hu_cont.mono (Icc_subset_Icc_right hr.2.le))
        fun s hs ↦ Icc_subset_Ico_right hU_lt1 (hu_mem s ⟨hs.1, hs.2.trans hr.2.le⟩)
    have hRHS : Tendsto (fun ε ↦ Real.sqrt B * ∫ s in ε..r, ϕ (u s)) (𝓝[>] 0)
        (𝓝 (Real.sqrt B * ∫ s in (0 : ℝ)..r, ϕ (u s))) := by
      have hc_left : ContinuousOn (fun ε ↦ ∫ s in ε..r, ϕ (u s)) (Icc 0 r) := by
        simpa [uIcc_of_le hr.1.le] using
          intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := 0) (b := r)
            (hint_ϕ.integrableOn_Icc.mono_set (by rw [uIcc_of_le hr.1.le]))
      exact tendsto_const_nhds.mul
        ((hc_left 0 (left_mem_Icc.mpr hr.1.le)).tendsto.mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hr.1)))
    have hLHS : Tendsto (fun ε ↦ G (u r) - G (u ε)) (𝓝[>] 0) (𝓝 (G (u r) - G 0)) := by
      have hu0' : ContinuousWithinAt u (Ioo 0 r) 0 :=
        (hu_cont 0 (left_mem_Icc.mpr zero_le_one)).mono fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hr.2.le⟩
      have hG0 : ContinuousWithinAt G (Ico 0 1) (u 0) := by
        rw [hu0]; exact hG_cont 0 (left_mem_Ico.mpr zero_lt_one)
      have hGu : ContinuousWithinAt (fun ε ↦ G (u ε)) (Ioo 0 r) 0 :=
        ContinuousWithinAt.comp hG0 hu0'
          fun ε hε ↦ Icc_subset_Ico_right hU_lt1 (hu_mem ε ⟨hε.1.le, hε.2.le.trans hr.2.le⟩)
      have hGu' := hGu.tendsto.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hr.1))
      rw [hu0] at hGu'
      exact tendsto_const_nhds.sub hGu'
    have h_ev : (fun ε ↦ G (u r) - G (u ε)) =ᶠ[𝓝[>] 0]
        fun ε ↦ Real.sqrt B * ∫ s in ε..r, ϕ (u s) := by
      filter_upwards [Ioo_mem_nhdsGT hr.1] with ε hε
      have hεr := hε.2.le
      have hc_sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := ε) (b := r)
        (f := u) (f' := u') (g := fun y ↦ ϕ y * pbWeight k y)
        (hu_cont.mono (by
          rw [uIcc_of_le hεr]; exact fun s hs ↦ ⟨hε.1.le.trans hs.1, hs.2.trans hr.2.le⟩))
        (fun s hs ↦ by
          rw [min_eq_left hεr, max_eq_right hεr] at hs
          exact hu_deriv s ⟨hε.1.trans hs.1, hs.2.trans hr.2⟩)
        (fun s hs ↦ by
          rw [min_eq_left hεr, max_eq_right hεr] at hs
          exact (hu'_pos s ⟨hε.1.trans hs.1, hs.2.trans hr.2⟩).le)
      have hsub_eq : (∫ y in (u ε)..(u r), ϕ y * pbWeight k y) =
          Real.sqrt B * ∫ s in ε..r, ϕ (u s) := by
        rw [← hc_sub, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hεr] at hs
        dsimp [Function.comp]
        rw [mul_assoc, hw_prod s ⟨hε.1.trans_le hs.1, hs.2.trans_lt hr.2⟩, mul_comm (ϕ (u s))]
      have hc_w : ContinuousOn (fun w ↦ ϕ w * pbWeight k w) (Icc 0 U) :=
        (hϕ.mono (Icc_subset_Ico_right hU_lt1)).mul (continuousOn_pbWeight_Icc hk hU_pos.le hU_lt1)
      have huε_icc := hu_mem ε ⟨hε.1.le, hεr.trans hr.2.le⟩
      have hur_icc := hu_mem r (Ioo_subset_Icc_self hr)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hc_w.mono (Icc_subset_Icc_right huε_icc.2)).intervalIntegrable_of_Icc
          (μ := volume) huε_icc.1)
        ((hc_w.mono (uIcc_subset_Icc huε_icc hur_icc)).intervalIntegrable (μ := volume))
      dsimp only [G]; linarith
    have heq := tendsto_nhds_unique (hLHS.congr' h_ev) hRHS
    have hG0 : G 0 = 0 := by simp [G]
    rwa [hG0, sub_zero] at heq
  have hlim_one : ∀ (ϕ : ℝ → ℝ), ContinuousOn ϕ (Ico 0 1) →
      (∫ y in (0 : ℝ)..U, ϕ y * pbWeight k y) = Real.sqrt B * ∫ s in (0 : ℝ)..1, ϕ (u s) := by
    intro ϕ hϕ
    let G : ℝ → ℝ := fun y ↦ ∫ w in (0 : ℝ)..y, ϕ w * pbWeight k w
    have hG_cont : ContinuousOn G (Ico 0 1) :=
      (continuousOn_integral_mul_pbWeight hϕ).comp
        (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hk, hy⟩
    have hGu_cont : ContinuousOn (fun r ↦ G (u r)) (Icc 0 1) :=
      hG_cont.comp hu_cont fun r hr ↦ Icc_subset_Ico_right hU_lt1 (hu_mem r hr)
    have hint_ϕ : ContinuousOn (fun s ↦ ϕ (u s)) (Icc 0 1) :=
      hϕ.comp hu_cont fun s hs ↦ Icc_subset_Ico_right hU_lt1 (hu_mem s hs)
    have hprim_cont : ContinuousOn (fun r ↦ Real.sqrt B * ∫ s in (0 : ℝ)..r, ϕ (u s)) (Icc 0 1) :=
      continuousOn_const.mul (by
        simpa [uIcc_of_le zero_le_one] using
          intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
            (hint_ϕ.integrableOn_Icc.mono_set (by rw [uIcc_of_le zero_le_one])))
    have hclo : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
    have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclo
    have heq := tendsto_nhds_unique_of_eventuallyEq
      ((hGu_cont 1 (right_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
      ((hprim_cont 1 (right_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun r hr ↦ hlim_eps ϕ hϕ r hr)
    simpa [G, hu1] using heq
  have hI0_val : pbI0 k U = Real.sqrt B := by
    rw [pbI0_def]; simpa using hlim_one (fun _ ↦ (1 : ℝ)) continuousOn_const
  have hIm_val : pbIMinus k U = Real.sqrt B * biNonlocalPosIntegral v := by
    rw [pbIMinus_def, biNonlocalPosIntegral_def, hlim_one (fun y ↦ 1 - y ^ 2)
      (continuousOn_const.sub (continuousOn_pow 2))]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    dsimp [u]
    rw [Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (h.nonpos hmu hmul hs)))]; ring
  have hIp_val : pbIPlus k U = Real.sqrt B * singleIonIntegral v := by
    rw [pbIPlus_def, singleIonIntegral_def, hlim_one (fun y ↦ (1 - y ^ 2)⁻¹)
      ((continuousOn_const.sub (continuousOn_pow 2)).inv₀ fun y hy ↦
        (pb_one_sub_sq_pos ⟨by linarith [hy.1], hy.2⟩).ne')]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    dsimp [u]
    rw [Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (h.nonpos hmu hmul hs))),
      Real.exp_neg]; ring
  refine ⟨hk, hU, ?_, ?_, fun r hr ↦ ⟨hu_mem r hr, ?_⟩⟩
  · rw [hI0_val, hIp_val, ← mul_assoc, Real.mul_self_sqrt hB_pos.le]
    dsimp [B]; field_simp [h.negIntegral_pos.ne']
  · rw [hI0_val, hIm_val, mul_assoc, ← mul_assoc (Real.sqrt B), Real.mul_self_sqrt hB_pos.le]
    have hkB : k * B = A := by dsimp [k]; field_simp [hB_pos.ne']
    rw [← mul_assoc, hkB]; dsimp [A]; field_simp [h.posIntegral_pos.ne']
  · rcases hr.1.eq_or_lt with rfl | hr0
    · simp [h.val_zero]
    · rcases hr.2.eq_or_lt with rfl | hr1
      · change pbI0 k U = 1 * pbI0 k U; rw [one_mul]
      · rw [pbI0_def, hI0_val, mul_comm r]
        simpa using hlim_eps (fun _ ↦ (1 : ℝ)) continuousOn_const r ⟨hr0, hr1⟩

/-- Any two `IsChargeConservingSol` solutions for `0 < μ < λ` agree on `[0, 1]`. -/
theorem IsChargeConservingSol.eqOn {mu lam : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (h₁ : IsChargeConservingSol mu lam v₁) (h₂ : IsChargeConservingSol mu lam v₂) :
    EqOn v₁ v₂ (Icc 0 1) := by
  obtain ⟨hk₁, hU₁, hlam₁, hmu₁, hu₁⟩ := isChargeConservingSol_quadrature hmu hmul h₁
  obtain ⟨hk₂, hU₂, hlam₂, hmu₂, hu₂⟩ := isChargeConservingSol_quadrature hmu hmul h₂
  obtain ⟨hk_eq, hU_eq⟩ := pbParams_unique hk₁ hU₁ hk₂ hU₂ hlam₁ hmu₁ hlam₂ hmu₂
  intro r hr
  obtain ⟨hmem1, heq1⟩ := hu₁ r hr
  obtain ⟨hmem2, heq2⟩ := hu₂ r hr
  rw [hk_eq, hU_eq] at heq1
  rw [hU_eq] at hmem1
  have hI0_eq : pbI0 ((mu / biNonlocalPosIntegral v₂) / (lam / singleIonIntegral v₂))
      (Real.sqrt (1 - Real.exp (v₁ r))) =
      pbI0 ((mu / biNonlocalPosIntegral v₂) / (lam / singleIonIntegral v₂))
        (Real.sqrt (1 - Real.exp (v₂ r))) := heq1.trans heq2.symm
  have hmono : StrictMonoOn
      (fun u ↦ pbI0 ((mu / biNonlocalPosIntegral v₂) / (lam / singleIonIntegral v₂)) u)
      (Ico 0 1) := by
    simpa [pbI0_def] using
      strictMonoOn_integral_mul_pbWeight_right hk₂ continuousOn_const fun _ _ ↦ zero_lt_one
  have hu_eq : Real.sqrt (1 - Real.exp (v₁ r)) = Real.sqrt (1 - Real.exp (v₂ r)) :=
    hmono.injOn (Icc_subset_Ico_right hU₂.2 hmem1) (Icc_subset_Ico_right hU₂.2 hmem2) hI0_eq
  have hs1 : 0 ≤ 1 - Real.exp (v₁ r) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (h₁.nonpos hmu hmul hr))
  have hs2 : 0 ≤ 1 - Real.exp (v₂ r) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (h₂.nonpos hmu hmul hr))
  have hsq : Real.sqrt (1 - Real.exp (v₁ r)) ^ 2 = Real.sqrt (1 - Real.exp (v₂ r)) ^ 2 := by
    rw [hu_eq]
  rw [Real.sq_sqrt hs1, Real.sq_sqrt hs2] at hsq
  exact Real.exp_injective (by linarith)

/-- Canonical solution `v_{μ, λ}` to the charge-conserving Poisson--Boltzmann system `(1.20)–(1.21)`
for `0 < μ < λ` (extended by `0` outside `0 < μ < λ`). -/
noncomputable def chargeConservingSol (mu lam : ℝ) : ℝ → ℝ := by
  classical
  exact if h : 0 < mu ∧ mu < lam then (exists_isChargeConservingSol h.1 h.2).choose else 0

theorem chargeConservingSol_def (mu lam : ℝ) :
    chargeConservingSol mu lam = by
      classical
      exact if h : 0 < mu ∧ mu < lam then (exists_isChargeConservingSol h.1 h.2).choose else 0 :=
  rfl

/-- For `0 < μ < λ`, `chargeConservingSol mu lam` solves `IsChargeConservingSol mu lam`. -/
theorem chargeConservingSol_isChargeConservingSol {mu lam : ℝ} (hmu : 0 < mu) (hmul : mu < lam) :
    IsChargeConservingSol mu lam (chargeConservingSol mu lam) := by
  unfold chargeConservingSol
  classical
  rw [dite_eq_left_of_eq_true (eq_true ⟨hmu, hmul⟩)]
  exact (exists_isChargeConservingSol hmu hmul).choose_spec

/-- Any `IsChargeConservingSol mu lam v` with `0 < μ < λ` agrees with
`chargeConservingSol mu lam` on `[0, 1]`. -/
theorem IsChargeConservingSol.eqOn_chargeConservingSol {mu lam : ℝ} {v : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam) (hv : IsChargeConservingSol mu lam v) :
    EqOn v (chargeConservingSol mu lam) (Icc 0 1) :=
  hv.eqOn hmu hmul (chargeConservingSol_isChargeConservingSol hmu hmul)

/-! ### Neutrality `v ≡ 0` at `μ = λ` (Figure 1 caption) -/

private lemma neg_Ioc_of_exp_ode_coeff_lt {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) {y : ℝ → ℝ}
    (hy_c2 : ContDiffOn ℝ 2 y (Icc 0 1)) (hy0 : y 0 = 0)
    (hy'0 : derivWithin y (Icc 0 1) 0 = 0)
    (hy_ode : ∀ r ∈ Icc 0 1,
      iteratedDerivWithin 2 y (Icc 0 1) r = A * Real.exp (y r) - B * Real.exp (-y r)) :
    ∀ r ∈ Ioc 0 1, y r < 0 := by
  let y' : ℝ → ℝ := derivWithin y (Icc 0 1)
  let y'' : ℝ → ℝ := iteratedDerivWithin 2 y (Icc 0 1)
  have hy_cont : ContinuousOn y (Icc 0 1) := hy_c2.continuousOn
  have hy'_cont : ContinuousOn y' (Icc 0 1) :=
    (hy_c2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hy''_cont : ContinuousOn y'' (Icc 0 1) :=
    hy_c2.continuousOn_iteratedDerivWithin (n := 2) (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  have hy_d : ∀ s ∈ Ioo 0 1, HasDerivAt y (y' s) s := fun s hs ↦
    ((hy_c2.of_le one_le_two).differentiableOn one_ne_zero s
      (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hy'_d : ∀ s ∈ Ioo 0 1, HasDerivAt y' (y'' s) s := fun s hs ↦ by
    have h_it : HasDerivWithinAt (iteratedDerivWithin 1 y (Icc 0 1)) (y'' s) (Icc 0 1) s := by
      dsimp only [y'']; rw [iteratedDerivWithin_succ (n := 1)]
      exact ((hy_c2.differentiableOn_iteratedDerivWithin (m := 1) (n := 2) (by norm_num)
        (uniqueDiffOn_Icc zero_lt_one)) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
    rw [iteratedDerivWithin_one] at h_it
    exact h_it.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have neg_on : ∀ b ∈ Ioc (0 : ℝ) 1, (∀ s ∈ Ioo 0 b, y'' s < 0) → ∀ s ∈ Ioc 0 b, y s < 0 := by
    intro b hb hy''_neg
    have hy'_anti : StrictAntiOn y' (Icc 0 b) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 b)
        (hy'_cont.mono (Icc_subset_Icc_right hb.2))
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hy'_d x ⟨hx.1, hx.2.trans_le hb.2⟩).hasDerivWithinAt)
        (fun x hx ↦ by rw [interior_Icc] at hx; exact hy''_neg x hx)
    have hy_anti : StrictAntiOn y (Icc 0 b) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 b)
        (hy_cont.mono (Icc_subset_Icc_right hb.2))
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hy_d x ⟨hx.1, hx.2.trans_le hb.2⟩).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx; rw [← hy'0]
          exact hy'_anti (left_mem_Icc.mpr hb.1.le) (Ioo_subset_Icc_self hx) hx.1)
    intro s hs; rw [← hy0]
    exact hy_anti (left_mem_Icc.mpr hb.1.le) (Ioc_subset_Icc_self hs) hs.1
  have hy''0 : y'' 0 < 0 := by
    have h0 := hy_ode 0 (left_mem_Icc.mpr zero_le_one)
    rw [hy0, neg_zero, Real.exp_zero, mul_one, mul_one] at h0
    dsimp [y'']; linarith
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hy''_cont 0 (left_mem_Icc.mpr zero_le_one)) ((-y'' 0) / 2) (half_pos (neg_pos.mpr hy''0))
  let δ := min (1 / 2) (δ' / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ'_pos)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hy_δ : ∀ s ∈ Ioc 0 δ, y s < 0 := neg_on δ ⟨hδ_pos, hδ_lt1.le⟩ fun s hs ↦ by
    have hlt := hδ'_ball ⟨hs.1.le, hs.2.le.trans hδ_lt1.le⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ'_pos)))
    rw [Real.dist_eq, abs_lt] at hlt; linarith
  by_contra hnot; push Not at hnot
  obtain ⟨r₁, hr₁, hyr₁⟩ := hnot
  let S : Set ℝ := Icc δ 1 ∩ {r ∈ Icc (0 : ℝ) 1 | 0 ≤ y r}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hδr₁ : δ ≤ r₁ := by
    by_contra hlt; push Not at hlt
    exact (hy_δ r₁ ⟨hr₁.1, hlt.le⟩).not_ge hyr₁
  have hr₀_mem := hS_closed.csInf_mem ⟨r₁, ⟨hδr₁, hr₁.2⟩, ⟨hr₁.1.le, hr₁.2⟩, hyr₁⟩
    ⟨0, fun _ hx ↦ hx.2.1.1⟩
  let r₀ := sInf S
  have hr₀_pos : 0 < r₀ := hδ_pos.trans_le hr₀_mem.1.1
  have hy_lt : ∀ s ∈ Ioo 0 r₀, y s < 0 := fun s hs ↦ by
    by_cases hsδ : s ≤ δ
    · exact hy_δ s ⟨hs.1, hsδ⟩
    · push Not at hsδ
      by_contra hle; push Not at hle
      exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ hx ↦ hx.2.1.1⟩
        ⟨⟨hsδ.le, hs.2.le.trans hr₀_mem.1.2⟩, ⟨hs.1.le, hs.2.le.trans hr₀_mem.1.2⟩, hle⟩)
  have hneg_r₀ : y r₀ < 0 := neg_on r₀ ⟨hr₀_pos, hr₀_mem.1.2⟩ (fun s hs ↦ by
    have hys := hy_lt s hs
    have h1 : Real.exp (y s) ≤ 1 := Real.exp_le_one_iff.mpr hys.le
    have h2 : 1 ≤ Real.exp (-y s) := Real.one_le_exp (neg_nonneg.mpr hys.le)
    rw [show y'' s = A * Real.exp (y s) - B * Real.exp (-y s) from
      hy_ode s ⟨hs.1.le, hs.2.le.trans hr₀_mem.1.2⟩]
    have hB : 0 < B := hA.trans_lt hAB
    nlinarith) r₀ ⟨hr₀_pos, le_rfl⟩
  exact hneg_r₀.not_ge hr₀_mem.2.2

private lemma isChargeConservingSol_neg_self {lam : ℝ} {v : ℝ → ℝ}
    (hv : IsChargeConservingSol lam lam v) : IsChargeConservingSol lam lam (-v) := by
  refine ⟨hv.contDiffOn.neg, by simp [hv.val_zero], ?_, fun r hr ↦ ?_⟩
  · rw [derivWithin.neg, hv.derivWithin_zero, neg_zero]
  · rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hr]
    have hd1 : deriv (-v) =ᶠ[𝓝 r] -(deriv v) := Eventually.of_forall fun _ ↦ deriv.neg
    rw [hd1.deriv_eq, deriv.neg, ← iteratedDerivWithin_two_Icc_eq_deriv_deriv hr, hv.ode hr]
    have hpos_eq : biNonlocalPosIntegral (-v) = singleIonIntegral v := by
      simp [biNonlocalPosIntegral_def, singleIonIntegral_def]
    have hneg_eq : singleIonIntegral (-v) = biNonlocalPosIntegral v := by
      simp [biNonlocalPosIntegral_def, singleIonIntegral_def]
    rw [hpos_eq, hneg_eq]
    simp only [Pi.neg_apply, neg_neg]
    ring

private lemma not_posCoeff_lt_negCoeff_self {lam : ℝ} (hlam : 0 < lam) {v : ℝ → ℝ}
    (hv : IsChargeConservingSol lam lam v) :
    ¬ (lam / biNonlocalPosIntegral v < lam / singleIonIntegral v) := by
  intro hAB_lt
  have hIpos := hv.posIntegral_pos
  have hIneg := hv.negIntegral_pos
  have hA_nn : 0 ≤ lam / biNonlocalPosIntegral v := (div_pos hlam hIpos).le
  have hv_neg : ∀ r ∈ Ioc 0 1, v r < 0 :=
    neg_Ioc_of_exp_ode_coeff_lt hA_nn hAB_lt hv.contDiffOn hv.val_zero hv.derivWithin_zero
      fun r hr ↦ by rw [hv.ode_Icc hr]; ring
  have hIpos_lt : biNonlocalPosIntegral v < 1 := by
    rw [biNonlocalPosIntegral_def]
    have hd : 0 < ∫ s in (0 : ℝ)..1, (1 - Real.exp (v s)) := intervalIntegral.integral_pos
      zero_lt_one (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hv.continuousOn))
      (fun s hs ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (hv_neg s hs).le))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (hv_neg (1 / 2) ⟨by norm_num, by norm_num⟩))⟩
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s ↦ Real.exp (v s))
      intervalIntegrable_const
      ((Real.continuous_exp.comp_continuousOn hv.continuousOn).intervalIntegrable_of_Icc
        zero_le_one)] at hd
    simpa using hd
  have hIneg_gt : 1 < singleIonIntegral v := by
    rw [singleIonIntegral_def]
    have hd : 0 < ∫ s in (0 : ℝ)..1, (Real.exp (-v s) - 1) := intervalIntegral.integral_pos
      zero_lt_one
      ((Real.continuous_exp.comp_continuousOn hv.continuousOn.neg).sub continuousOn_const)
      (fun s hs ↦ sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr (hv_neg s hs).le)))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, sub_pos.mpr (Real.one_lt_exp_iff.mpr
        (neg_pos.mpr (hv_neg (1 / 2) ⟨by norm_num, by norm_num⟩)))⟩
    rw [intervalIntegral.integral_sub (f := fun s ↦ Real.exp (-v s)) (g := fun _ : ℝ ↦ (1 : ℝ))
      ((Real.continuous_exp.comp_continuousOn hv.continuousOn.neg).intervalIntegrable_of_Icc
        zero_le_one) intervalIntegrable_const] at hd
    simpa using hd
  have hA_gt : lam < lam / biNonlocalPosIntegral v :=
    (lt_div_iff₀ hIpos).mpr ((mul_lt_iff_lt_one_right hlam).mpr hIpos_lt)
  have hB_lt : lam / singleIonIntegral v < lam :=
    (div_lt_iff₀ hIneg).mpr (lt_mul_of_one_lt_right hlam hIneg_gt)
  linarith

/-- Neutrality (`μ = λ`): `0` is a solution to the charge-conserving Poisson--Boltzmann system
`(1.20)–(1.21)` when `μ = λ`. -/
theorem zero_isChargeConservingSol_self (lam : ℝ) :
    IsChargeConservingSol lam lam 0 := by
  refine ⟨contDiffOn_const, rfl, ?_, fun r hr ↦ ?_⟩
  · simp
  · have h_it : iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 1) r = 0 := by
      rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hr]
      have hd : deriv (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := by ext x; simp
      rw [hd]; simp
    have hpos : biNonlocalPosIntegral (0 : ℝ → ℝ) = 1 := by simp [biNonlocalPosIntegral_def]
    have hneg : singleIonIntegral (0 : ℝ → ℝ) = 1 := by simp [singleIonIntegral_def]
    rw [h_it, hpos, hneg]; simp

/-- Uniqueness under neutrality (`μ = λ ≥ 0`): any solution to `IsChargeConservingSol lam lam v`
agrees with `0` on `[0, 1]`. -/
theorem IsChargeConservingSol.eqOn_zero_of_eq {lam : ℝ} (hlam : 0 ≤ lam) {v : ℝ → ℝ}
    (hv : IsChargeConservingSol lam lam v) : EqOn v 0 (Icc 0 1) := by
  let A : ℝ := lam / biNonlocalPosIntegral v
  let B : ℝ := lam / singleIonIntegral v
  have hA_nn : 0 ≤ A := div_nonneg hlam hv.posIntegral_pos.le
  have hAB : A = B := by
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · simp [A, B]
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hAB_lt | hBA_lt
      · exact not_posCoeff_lt_negCoeff_self hlam_pos hv hAB_lt
      · have hv_neg := isChargeConservingSol_neg_self hv
        have hpos_eq : biNonlocalPosIntegral (-v) = singleIonIntegral v := by
          simp [biNonlocalPosIntegral_def, singleIonIntegral_def]
        have hneg_eq : singleIonIntegral (-v) = biNonlocalPosIntegral v := by
          simp [biNonlocalPosIntegral_def, singleIonIntegral_def]
        apply not_posCoeff_lt_negCoeff_self hlam_pos hv_neg
        simpa [A, B, hpos_eq, hneg_eq] using hBA_lt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 2 v (Icc 0 1) s‖ ≤ (2 * A * Real.exp M) * ‖v s‖ := fun s hs ↦ by
    have hvs : |v s| ≤ M := by simpa only [Real.norm_eq_abs] using hM s hs
    have hdiff : ‖(Real.exp (v s) - Real.exp (-v s)) - (Real.exp 0 - Real.exp (-0))‖ ≤
        (2 * Real.exp M) * ‖v s - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (-M) M) (f := fun x ↦ Real.exp x - Real.exp (-x))
        (f' := fun x ↦ Real.exp x + Real.exp (-x)) (fun x _ ↦ by
          simpa only [mul_neg, mul_one, sub_neg_eq_add] using
            ((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_neg x).exp).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
          linarith [Real.exp_le_exp.mpr hx.2,
            Real.exp_le_exp.mpr (by linarith [hx.1] : -x ≤ M)])
        (convex_Icc _ _) (by constructor <;> linarith) (abs_le.mp hvs)
    simp only [neg_zero, Real.exp_zero, sub_self, sub_zero] at hdiff
    have hode : iteratedDerivWithin 2 v (Icc 0 1) s = A * (Real.exp (v s) - Real.exp (-v s)) := by
      rw [hv.ode_Icc hs]
      have hAB' : lam / singleIonIntegral v = A := hAB.symm
      rw [mul_div_right_comm, mul_div_right_comm lam, hAB']
      dsimp only [A]
      ring
    rw [hode, norm_mul, Real.norm_of_nonneg hA_nn]; nlinarith
  intro t ht
  have hgr := TauCeti.max_norm_le_exp_of_second_order
    (fun s hs ↦ hv.hasDerivWithinAt hs)
    (fun s hs ↦ by have hd := hv.hasDerivWithinAt_derivWithin hs; rwa [← hv.ode_Icc hs] at hd)
    hlip ht
  rw [hv.val_zero, hv.derivWithin_zero, norm_zero, max_self, zero_mul] at hgr
  exact norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hgr) (norm_nonneg _))

end Papers.arxiv_2105_06626
