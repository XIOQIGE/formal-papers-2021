module

/- Source paper attribution (adapted work):
   Title: "Nonlinear Inequalities with Double Riesz Potentials"
   Authors: Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source: arXiv:2106.03581 (v1), https://arxiv.org/abs/2106.03581
     (Potential Analysis, 2021, DOI: 10.1007/s11118-021-09962-9)
   Copyright (c) 2021 Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (CC BY 4.0, Section 5).
   Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
     paper above. No endorsement by the original authors or licensor is implied. -/

public import Papers.arxiv_2106_03581.Preliminaries

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Positivity Principle and Annulus Decay Estimates

This module formalizes Section 3 ("Nonlocal positivity principle") of Ghergu, Liu, Miyamoto, and
Moroz (`arXiv:2106.03581v1`) for the double-nonlocal Riesz potential inequality
$$u \ge I_\alpha * ((I_\beta * u^p) u^q) \quad \text{a.e. in } \mathbb{R}^N.$$

Working on `EuclideanSpace ℝ (Fin N)` with Lebesgue `volume`, we prove:
1. a general set-integral nonlocal positivity principle on balls `ball 0 R` for nonnegative
   measurable potentials $V$ and almost-everywhere positive supersolutions of
   $u \ge I_\alpha * (Vu)$ tested against nonnegative $L^2(B_R)$ functions, with the explicit
   constant `TauCeti.rieszPotentialConst N α * 2 ^ (α - N)`;
2. the smooth compactly supported test-function formulation of the nonlocal positivity principle for
   measurable $V \ge 0$, $u \in L^1_{\mathrm{loc}}(\mathbb{R}^N)$ with $u > 0$ a.e., and
   $Vu \in L^1((1 + \lVert x \rVert)^{-(N - \alpha)} \, dx, \mathbb{R}^N)$;
3. the coupled variational ball inequality for almost-everywhere positive solutions of the double
   Riesz potential inequality tested against arbitrary $\varphi \in C^\infty_c(B_R)$;
4. the quantitative ball-annulus product upper bound
   $$\left(\int_{B_{2R}} u^p\right)
     \left(\int_{B_{2R} \setminus B_R} u^{(q - 1)/2}\right)^2 \le C R^{3N - \alpha - \beta}$$
   for all $R > 0$, both for almost-everywhere positive solutions and directly for nontrivial
   nonnegative solutions via `IsDoubleRieszSolution.ae_pos`.

## Main declarations

* `Papers.arxiv_2106_03581.nonlocal_positivity_principle_ball_ofReal`
* `Papers.arxiv_2106_03581.exists_nonlocal_positivity_principle`
* `Papers.arxiv_2106_03581.exists_integral_sq_ge_mul_rpow_ball`
* `Papers.arxiv_2106_03581.exists_mul_annulus_rpow_sq_le`
* `Papers.arxiv_2106_03581.IsDoubleRieszSolution.exists_mul_annulus_rpow_sq_le`

## Source correspondence

* `\label{lV}`, `\label{eqV}`, `\label{nonlocal-V}`, `\label{eqRieszlow}`:
  `Papers.arxiv_2106_03581.nonlocal_positivity_principle_ball_ofReal`,
  `Papers.arxiv_2106_03581.exists_nonlocal_positivity_principle`.
* `\label{ppq}`, `\label{nonlocal}`:
  `Papers.arxiv_2106_03581.exists_integral_sq_ge_mul_rpow_ball`.
* `\label{c1}`, `\label{nonlocal4}`:
  `Papers.arxiv_2106_03581.exists_mul_annulus_rpow_sq_le`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.exists_mul_annulus_rpow_sq_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_03581

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

private lemma nontrivial_euclideanSpace_of_lt {N : ℕ} {γ : ℝ} (hγ₀ : 0 < γ)
    (hγN : γ < (N : ℝ)) : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hfr : 0 < finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.cast_pos.mp (hγ₀.trans hγN)
  exact Module.finrank_pos_iff.mp hfr

private lemma two_mul_sqrt_mul_le {vx vy ux uy φx φy : ℝ}
    (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hux : 0 < ux) (huy : 0 < uy) :
    2 * (Real.sqrt vx * φx) * (Real.sqrt vy * φy) ≤
      (φx ^ 2 / ux) * (vy * uy) + (φy ^ 2 / uy) * (vx * ux) := by
  have hsqx : 0 < Real.sqrt ux := Real.sqrt_pos.mpr hux
  have hsqy : 0 < Real.sqrt uy := Real.sqrt_pos.mpr huy
  have hdiff : 0 ≤ (Real.sqrt vy * Real.sqrt uy * (φx / Real.sqrt ux) -
      Real.sqrt vx * Real.sqrt ux * (φy / Real.sqrt uy)) ^ 2 := sq_nonneg _
  have hexpand : (Real.sqrt vy * Real.sqrt uy * (φx / Real.sqrt ux) -
      Real.sqrt vx * Real.sqrt ux * (φy / Real.sqrt uy)) ^ 2 =
      (φx ^ 2 / ux) * (vy * uy) + (φy ^ 2 / uy) * (vx * ux) -
        2 * (Real.sqrt vx * φx) * (Real.sqrt vy * φy) := by
    field_simp [hux.ne', huy.ne', hsqx.ne', hsqy.ne']
    rw [Real.sq_sqrt hux.le, Real.sq_sqrt huy.le]
    have hring : (Real.sqrt vy * uy * φx - ux * Real.sqrt vx * φy) ^ 2 * ux * uy =
        ((Real.sqrt vy ^ 2 * uy ^ 2 * φx ^ 2 + Real.sqrt vx ^ 2 * ux ^ 2 * φy ^ 2 -
          2 * (Real.sqrt vx * φx) * (Real.sqrt vy * φy) * ux * uy)) * ux * uy := by ring
    rw [hring, Real.sq_sqrt hvx, Real.sq_sqrt hvy]
    ring
  linarith

private lemma ofReal_two_rpow_le_enorm_sub_rpow_on_ball {N : ℕ} {α R : ℝ}
    (hαN : α < (N : ℝ))
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R) :
    ENNReal.ofReal ((2 * R) ^ (α - (N : ℝ))) ≤ ‖x - y‖ₑ ^ (α - (N : ℝ)) := by
  have hsub : α - (N : ℝ) < 0 := sub_neg.mpr hαN
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg hsub]
    exact le_top
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hx_lt : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx
    have hy_lt : ‖y‖ < R := by simpa [mem_ball, dist_zero_right] using hy
    have hle : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hle hsub.le)

private lemma exists_rescaled_bump_ball {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      tsupport φ ⊆ ball 0 (4 * R) ∧
      (∀ x, 0 ≤ φ x) ∧
      (∀ x, φ x ≤ 1) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R), φ x = 1) := by
  let E := EuclideanSpace ℝ (Fin N)
  let b : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  set φ : E → ℝ := fun x ↦ b (R⁻¹ • x)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    b.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hφ_supp : tsupport φ ⊆ ball 0 (4 * R) := by
    have hpre : tsupport φ ⊆ (fun x : E ↦ R⁻¹ • x) ⁻¹' tsupport b :=
      tsupport_comp_subset_preimage b (continuous_id.const_smul R⁻¹)
    rw [b.tsupport_eq] at hpre
    refine hpre.trans fun x hx ↦ ?_
    have hnorm : ‖R⁻¹ • x‖ ≤ 3 := by simpa [b, mem_closedBall, dist_zero_right] using hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_le_iff₀ hR] at hnorm
    rw [mem_ball, dist_zero_right]
    linarith
  refine ⟨φ, hφ_smooth, hφ_supp, fun x ↦ b.nonneg, fun x ↦ b.le_one, fun x hx ↦ ?_⟩
  apply b.one_of_mem_closedBall
  have hnorm : ‖x‖ ≤ 2 * R := by simpa [mem_closedBall, dist_zero_right] using hx
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  change R⁻¹ * ‖x‖ ≤ 2
  rw [inv_mul_le_iff₀ hR]
  linarith

/-! ### 1. Nonlocal positivity principle -/

section NonlocalPositivityPrinciple

/-- Nonlocal positivity principle on `ball 0 R` with explicit constant
`TauCeti.rieszPotentialConst N α * 2 ^ (α - N)`: if `0 < α < N`, `V` is a.e. strongly measurable
and a.e.
nonnegative, `u` is a.e. strongly measurable and strictly positive a.e. with
`I_α * (V u) ≤ u` a.e. in `ℝ≥0∞`, `0 < R`, and `φ` is a.e. nonnegative and square-integrable on
`ball 0 R`, then `√V * φ` is integrable on `ball 0 R` and
`A_{N,α} * 2 ^ (α - N) * R ^ (α - N) * (∫_{B_R} √V φ) ^ 2 ≤ ∫_{B_R} φ ^ 2`. -/
theorem nonlocal_positivity_principle_ball_ofReal {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {V u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV_meas : AEStronglyMeasurable V volume) (hV_nn : 0 ≤ᵐ[volume] V)
    (hu_meas : AEStronglyMeasurable u volume) (hu_pos : ∀ᵐ x ∂volume, 0 < u x)
    (hu_le : ∀ᵐ x ∂volume,
      rieszPotentialOfReal N α (fun y ↦ V y * u y) x ≤ ENNReal.ofReal (u x))
    {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (ball 0 R)))
    (hφ_nn : 0 ≤ᵐ[volume.restrict (ball 0 R)] φ)
    (hφ_sq : IntegrableOn (fun x ↦ φ x ^ 2) (ball 0 R) volume) :
    IntegrableOn (fun x ↦ Real.sqrt (V x) * φ x) (ball 0 R) volume ∧
      TauCeti.rieszPotentialConst N α * 2 ^ (α - (N : ℝ)) * R ^ (α - (N : ℝ)) *
        (∫ x in ball 0 R, Real.sqrt (V x) * φ x) ^ 2 ≤
        ∫ x in ball 0 R, φ x ^ 2 := by
  let E := EuclideanSpace ℝ (Fin N)
  set B : Set E := ball 0 R
  let μB : Measure E := volume.restrict B
  have hA : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  set c₀ : ℝ := TauCeti.rieszPotentialConst N α * 2 ^ (α - (N : ℝ)) * R ^ (α - (N : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  set K : E → E → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal (TauCeti.rieszPotentialConst N α) * ‖x - y‖ₑ ^ (α - (N : ℝ))
  have hK_meas : Measurable (Function.uncurry K) := by
    change Measurable fun z : E × E ↦
      ENNReal.ofReal (TauCeti.rieszPotentialConst N α) * ‖z.1 - z.2‖ₑ ^ (α - (N : ℝ))
    fun_prop
  set I₁ : ℝ≥0∞ := ∫⁻ x in B, ENNReal.ofReal (Real.sqrt (V x) * φ x)
  have hI₁_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.sqrt (V x) * φ x)) μB :=
    (hV_meas.aemeasurable.sqrt.restrict.mul hφ_meas.aemeasurable).ennreal_ofReal
  have hlow_prod : 2 * ENNReal.ofReal c₀ * I₁ ^ 2 ≤
      ∫⁻ x in B, ∫⁻ y in B, K x y *
        (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y) +
          ENNReal.ofReal (φ y ^ 2 / u y) * ENNReal.ofReal (V x * u x)) := by
    have hconst_ker : ∀ x ∈ B, ∀ y ∈ B, ENNReal.ofReal c₀ ≤ K x y := fun x hx y hy ↦ by
      have hc₀_eq : c₀ = TauCeti.rieszPotentialConst N α * (2 * R) ^ (α - (N : ℝ)) := by
        dsimp only [c₀]
        rw [Real.mul_rpow (by norm_num) hR.le, mul_assoc]
      rw [hc₀_eq, ENNReal.ofReal_mul hA.le]
      exact mul_le_mul_right (ofReal_two_rpow_le_enorm_sub_rpow_on_ball hαN hx hy) _
    have hprod_eq : 2 * ENNReal.ofReal c₀ * I₁ ^ 2 =
        ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal c₀ *
          (2 * ENNReal.ofReal (Real.sqrt (V x) * φ x) *
            ENNReal.ofReal (Real.sqrt (V y) * φ y)) := by
      have hsq : I₁ * I₁ = ∫⁻ x in B, ∫⁻ y in B,
          ENNReal.ofReal (Real.sqrt (V x) * φ x) * ENNReal.ofReal (Real.sqrt (V y) * φ y) := by
        calc I₁ * I₁
            = ∫⁻ x in B, ENNReal.ofReal (Real.sqrt (V x) * φ x) * I₁ :=
              (lintegral_mul_const'' I₁ hI₁_meas).symm
          _ = ∫⁻ x in B, ∫⁻ y in B,
                ENNReal.ofReal (Real.sqrt (V x) * φ x) *
                  ENNReal.ofReal (Real.sqrt (V y) * φ y) := by
              refine lintegral_congr fun x ↦ ?_
              rw [← lintegral_const_mul'' _ hI₁_meas]
      rw [sq, mul_assoc (2 : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞), hsq,
        ← lintegral_const_mul' (2 * ENNReal.ofReal c₀) _ (by finiteness)]
      refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_const_mul' (2 * ENNReal.ofReal c₀) _ (by finiteness)]
      exact lintegral_congr fun y ↦ by ring
    rw [hprod_eq]
    have hx_ae : ∀ᵐ x ∂μB, x ∈ B ∧ 0 ≤ V x ∧ 0 < u x ∧ 0 ≤ φ x :=
      (ae_restrict_mem measurableSet_ball).and
        ((ae_restrict_of_ae hV_nn).and ((ae_restrict_of_ae hu_pos).and hφ_nn))
    refine lintegral_mono_ae (hx_ae.mono fun x ⟨hxB, hVx, hux, hφx⟩ ↦ ?_)
    refine lintegral_mono_ae (hx_ae.mono fun y ⟨hyB, hVy, huy, hφy⟩ ↦ ?_)
    have hamgm := two_mul_sqrt_mul_le hVx hVy hux huy (φx := φ x) (φy := φ y)
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (V x) * φ x) *
          ENNReal.ofReal (Real.sqrt (V y) * φ y) =
        ENNReal.ofReal (2 * (Real.sqrt (V x) * φ x) * (Real.sqrt (V y) * φ y)) := by
      have h1 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h1, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hφx))]
    have hrhs : ENNReal.ofReal ((φ x ^ 2 / u x) * (V y * u y) + (φ y ^ 2 / u y) * (V x * u x)) =
        ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y) +
          ENNReal.ofReal (φ y ^ 2 / u y) * ENNReal.ofReal (V x * u x) := by
      have hdivx : 0 ≤ φ x ^ 2 / u x := div_nonneg (sq_nonneg _) hux.le
      have hdivy : 0 ≤ φ y ^ 2 / u y := div_nonneg (sq_nonneg _) huy.le
      have hvux : 0 ≤ V x * u x := mul_nonneg hVx hux.le
      have hvuy : 0 ≤ V y * u y := mul_nonneg hVy huy.le
      rw [ENNReal.ofReal_add (mul_nonneg hdivx hvuy) (mul_nonneg hdivy hvux),
        ENNReal.ofReal_mul hdivx, ENNReal.ofReal_mul hdivy]
    calc ENNReal.ofReal c₀ *
          (2 * ENNReal.ofReal (Real.sqrt (V x) * φ x) * ENNReal.ofReal (Real.sqrt (V y) * φ y))
        ≤ K x y * ENNReal.ofReal (2 * (Real.sqrt (V x) * φ x) * (Real.sqrt (V y) * φ y)) := by
          rw [h2]; exact mul_le_mul' (hconst_ker x hxB y hyB) le_rfl
      _ ≤ K x y * (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y) +
            ENNReal.ofReal (φ y ^ 2 / u y) * ENNReal.ofReal (V x * u x)) := by
          rw [← hrhs]; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hamgm) _
  have hsingle_bound : ∫⁻ x in B, ∫⁻ y in B,
        K x y * (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y)) ≤
      ∫⁻ x in B, ENNReal.ofReal (φ x ^ 2) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hu_pos, ae_restrict_of_ae hu_le] with x hux hux_le
    have hpull : ∫⁻ y in B, K x y *
          (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y)) =
        ENNReal.ofReal (φ x ^ 2 / u x) * ∫⁻ y in B, K x y * ENNReal.ofReal (V y * u y) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y ↦ by ring
    have hpot : ∫⁻ y in B, K x y * ENNReal.ofReal (V y * u y) ≤
        rieszPotentialOfReal N α (fun y ↦ V y * u y) x := by
      rw [rieszPotentialOfReal_def, rieszPotentialENN_def,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
        (lintegral_congr fun y ↦ by dsimp only [K]; ring)
    rw [hpull]
    calc ENNReal.ofReal (φ x ^ 2 / u x) * ∫⁻ y in B, K x y * ENNReal.ofReal (V y * u y)
        ≤ ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (u x) :=
          mul_le_mul_right (hpot.trans hux_le) _
      _ = ENNReal.ofReal (φ x ^ 2) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hux.le),
            div_mul_cancel₀ _ hux.ne']
  have hf_vu : AEMeasurable (fun y ↦ ENNReal.ofReal (V y * u y)) μB :=
    (hV_meas.aemeasurable.mul hu_meas.aemeasurable).ennreal_ofReal.restrict
  have hf_phiu : AEMeasurable (fun y ↦ ENNReal.ofReal (φ y ^ 2 / u y)) μB :=
    ((hφ_meas.aemeasurable.pow_const 2).div hu_meas.aemeasurable.restrict).ennreal_ofReal
  have hmA : AEMeasurable
      (Function.uncurry fun x y ↦
        K x y * (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y)))
      (μB.prod μB) :=
    hK_meas.aemeasurable.mul (hf_phiu.comp_fst.mul hf_vu.comp_snd)
  have hmB : AEMeasurable
      (Function.uncurry fun x y ↦
        K x y * (ENNReal.ofReal (φ y ^ 2 / u y) * ENNReal.ofReal (V x * u x)))
      (μB.prod μB) :=
    hK_meas.aemeasurable.mul (hf_phiu.comp_snd.mul hf_vu.comp_fst)
  have hsymm : ∫⁻ x in B, ∫⁻ y in B,
        K x y * (ENNReal.ofReal (φ y ^ 2 / u y) * ENNReal.ofReal (V x * u x)) =
      ∫⁻ x in B, ∫⁻ y in B,
        K x y * (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y)) := by
    rw [lintegral_lintegral_swap hmB]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    dsimp only [K]
    rw [eNorm_sub_rev]
  have hsum_bound : ∫⁻ x in B, ∫⁻ y in B, K x y *
        (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y) +
          ENNReal.ofReal (φ y ^ 2 / u y) * ENNReal.ofReal (V x * u x)) ≤
      2 * ∫⁻ x in B, ENNReal.ofReal (φ x ^ 2) := by
    have hsplit : ∫⁻ x in B, ∫⁻ y in B, K x y *
          (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y) +
            ENNReal.ofReal (φ y ^ 2 / u y) * ENNReal.ofReal (V x * u x)) =
        (∫⁻ x in B, ∫⁻ y in B,
          K x y * (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y))) +
        ∫⁻ x in B, ∫⁻ y in B,
          K x y * (ENNReal.ofReal (φ y ^ 2 / u y) * ENNReal.ofReal (V x * u x)) := by
      have hmA_int : AEMeasurable
          (fun x ↦
            ∫⁻ y in B, K x y * (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y)))
          μB := hmA.lintegral_prod_right'
      rw [← lintegral_add_left' hmA_int]
      refine lintegral_congr fun x ↦ ?_
      have hkx : AEMeasurable
          (fun y ↦ K x y * (ENNReal.ofReal (φ x ^ 2 / u x) * ENNReal.ofReal (V y * u y))) μB :=
        (by dsimp only [K]; fun_prop : Measurable fun y ↦ K x y).aemeasurable.mul
          (hf_vu.const_mul _)
      rw [← lintegral_add_left' hkx]
      exact lintegral_congr fun y ↦ by ring
    rw [hsplit, hsymm, two_mul]
    exact add_le_add hsingle_bound hsingle_bound
  have hmain_enn : ENNReal.ofReal c₀ * I₁ ^ 2 ≤ ∫⁻ x in B, ENNReal.ofReal (φ x ^ 2) := by
    have h2_ineq : 2 * (ENNReal.ofReal c₀ * I₁ ^ 2) ≤ 2 * ∫⁻ x in B, ENNReal.ofReal (φ x ^ 2) := by
      rw [← mul_assoc]
      exact hlow_prod.trans hsum_bound
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2_ineq
  have hφ_sq_lt : ∫⁻ x in B, ENNReal.ofReal (φ x ^ 2) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ sq_nonneg (φ x))).mp hφ_sq.2
  have hI₁_lt : I₁ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hc₀_ne : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
    have htop_lhs : ENNReal.ofReal c₀ * I₁ ^ 2 = ⊤ := by
      rw [htop, sq, ENNReal.top_mul ENNReal.top_ne_zero, ENNReal.mul_top hc₀_ne]
    exact (htop_lhs ▸ hmain_enn |>.trans_lt hφ_sq_lt).false
  have hsqrt_nn : 0 ≤ᵐ[μB] fun x ↦ Real.sqrt (V x) * φ x :=
    hφ_nn.mono fun x hφx ↦ mul_nonneg (Real.sqrt_nonneg _) hφx
  have hsqrt_meas : AEStronglyMeasurable (fun x ↦ Real.sqrt (V x) * φ x) μB :=
    (hV_meas.aemeasurable.sqrt.aestronglyMeasurable.restrict).mul hφ_meas
  have hint_sqrt : IntegrableOn (fun x ↦ Real.sqrt (V x) * φ x) B volume :=
    ⟨hsqrt_meas, (hasFiniteIntegral_iff_ofReal hsqrt_nn).mpr hI₁_lt⟩
  refine ⟨hint_sqrt, ?_⟩
  have hofReal_lhs : ENNReal.ofReal (c₀ * (∫ x in B, Real.sqrt (V x) * φ x) ^ 2) =
      ENNReal.ofReal c₀ * I₁ ^ 2 := by
    rw [ENNReal.ofReal_mul hc₀_pos.le, sq,
      ENNReal.ofReal_mul (setIntegral_nonneg_of_ae_restrict hsqrt_nn),
      ofReal_integral_eq_lintegral_ofReal hint_sqrt hsqrt_nn, sq]
  have hofReal_rhs : ENNReal.ofReal (∫ x in B, φ x ^ 2) =
      ∫⁻ x in B, ENNReal.ofReal (φ x ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hφ_sq (.of_forall fun x ↦ sq_nonneg (φ x))
  rw [← hofReal_lhs, ← hofReal_rhs] at hmain_enn
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg (φ x))).mp hmain_enn

/-- Nonlocal positivity principle for smooth compactly supported test functions: for `0 < α < N`,
there exists `C > 0` depending only on `N` and `α` such that for any nonnegative measurable
potential `V : ℝ^N → ℝ`, any locally integrable `u : ℝ^N → ℝ` with `u > 0` a.e.,
`V u ∈ L^1((1 + ‖x‖) ^ (-(N - α)) dx, ℝ^N)`, and `I_α * (V u) ≤ u` a.e., any `R > 0`, and any
nonnegative smooth `φ` with `tsupport φ ⊆ ball 0 R`, `√V * φ` is integrable on `ℝ^N` and
`C * R ^ (α - N) * (∫_{B_R} √V φ) ^ 2 ≤ ∫_{B_R} φ ^ 2`. -/
theorem exists_nonlocal_positivity_principle {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) :
    ∃ C > 0, ∀ {V u : EuclideanSpace ℝ (Fin N) → ℝ},
      Measurable V → (∀ x, 0 ≤ V x) →
      LocallyIntegrable u volume → (∀ᵐ x ∂volume, 0 < u x) →
      MemRieszWeightedL1 N α (fun x ↦ V x * u x) →
      (∀ᵐ x ∂volume, normalizedRieszBochner N α (fun y ↦ V y * u y) x ≤ u x) →
      ∀ {R : ℝ}, 0 < R →
      ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ ball 0 R → (∀ x, 0 ≤ φ x) →
        Integrable (fun x ↦ Real.sqrt (V x) * φ x) volume ∧
          C * R ^ (α - (N : ℝ)) * (∫ x in ball 0 R, Real.sqrt (V x) * φ x) ^ 2 ≤
            ∫ x in ball 0 R, φ x ^ 2 := by
  have hA : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  refine ⟨TauCeti.rieszPotentialConst N α * 2 ^ (α - (N : ℝ)), by positivity,
    fun {V u} hV_meas hV_nn hu_loc hu_pos hVu_mem hu_le {R} hR {φ} hφ_smooth hφ_supp hφ_nn ↦ ?_⟩
  have hVu_meas : AEStronglyMeasurable (fun y ↦ V y * u y) volume :=
    hV_meas.aestronglyMeasurable.mul hu_loc.aestronglyMeasurable
  have hVu_nn : 0 ≤ᵐ[volume] fun y ↦ V y * u y :=
    hu_pos.mono fun y hy ↦ mul_nonneg (hV_nn y) hy.le
  have hVu_fin : ∀ᵐ x ∂volume, rieszPotentialOfReal N α (fun y ↦ V y * u y) x < ⊤ :=
    (ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1_of_aestronglyMeasurable hα₀ hαN
      hVu_meas hVu_nn).mpr hVu_mem
  have hu_le_enn : ∀ᵐ x ∂volume,
      rieszPotentialOfReal N α (fun y ↦ V y * u y) x ≤ ENNReal.ofReal (u x) := by
    filter_upwards [hVu_fin, hu_le] with x hx_fin hx_le
    rw [← ofReal_normalizedRieszBochner_eq_rieszPotentialOfReal hα₀ hαN hVu_meas hVu_nn hx_fin]
    exact ENNReal.ofReal_le_ofReal hx_le
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_sq : IntegrableOn (fun x ↦ φ x ^ 2) (ball 0 R) volume :=
    ((hφ_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  obtain ⟨hint_ball, hineq⟩ := nonlocal_positivity_principle_ball_ofReal hα₀ hαN
    hV_meas.aestronglyMeasurable (.of_forall hV_nn) hu_loc.aestronglyMeasurable hu_pos hu_le_enn
    hR hφ_cont.aestronglyMeasurable.restrict (.of_forall hφ_nn) hφ_sq
  have hsupp : Function.support (fun x ↦ Real.sqrt (V x) * φ x) ⊆ ball 0 R :=
    (Function.support_mul_subset_right _ _).trans ((subset_tsupport φ).trans hφ_supp)
  exact ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hint_ball, hineq⟩

end NonlocalPositivityPrinciple

/-! ### 2. Coupled variational and annulus bounds for double Riesz solutions -/

section DoubleRieszPositivityBounds

/-- Coupled variational test-function inequality for positive solutions of the double Riesz
potential inequality: for `0 < α < N` and `0 < β < N`, there exists `C > 0` depending only on
`N`, `α`, and `β` such that for all `p, q > 0`, any solution `u` with `u > 0` a.e., any `R > 0`,
and any smooth `φ` with `tsupport φ ⊆ ball 0 R`, `u ^ ((q - 1) / 2) * φ` is integrable on `ℝ^N`
and `C * R ^ (α + β - 2N) * (∫_{B_R} u^p) * (∫_{B_R} u^((q - 1) / 2) φ) ^ 2 ≤ ∫_{B_R} φ ^ 2`. -/
theorem exists_integral_sq_ge_mul_rpow_ball {N : ℕ} {α β : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) :
    ∃ C > 0, ∀ {p q : ℝ}, 0 < p → 0 < q →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        IsDoubleRieszSolution N α β p q u → (∀ᵐ x ∂volume, 0 < u x) →
        ∀ {R : ℝ}, 0 < R →
        ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ ball 0 R →
          Integrable (fun x ↦ u x ^ ((q - 1) / 2) * φ x) volume ∧
            C * R ^ (α + β - 2 * (N : ℝ)) * (∫ x in ball 0 R, u x ^ p) *
              (∫ x in ball 0 R, u x ^ ((q - 1) / 2) * φ x) ^ 2 ≤
              ∫ x in ball 0 R, φ x ^ 2 := by
  let E := EuclideanSpace ℝ (Fin N)
  have hAα : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  have hAβ : 0 < TauCeti.rieszPotentialConst N β := TauCeti.rieszPotentialConst_pos hβ₀ hβN
  set cα : ℝ := TauCeti.rieszPotentialConst N α * 2 ^ (α - (N : ℝ))
  set cβ : ℝ := TauCeti.rieszPotentialConst N β * 2 ^ (β - (N : ℝ))
  have hcα : 0 < cα := by positivity
  have hcβ : 0 < cβ := by positivity
  refine ⟨cα * cβ, mul_pos hcα hcβ,
    fun {p q} hp hq {u} hu hu_pos {R} hR {φ} hφ_smooth hφ_supp ↦ ?_⟩
  set B : Set E := ball 0 R
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have huq_closed : IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2)) (closedBall 0 R) volume :=
    (hu.integrableOn_rpow_sub_one_div_two_ball_of_ae_pos hα₀ hαN hβ₀ hβN hq hu_pos
      (R + 1)).mono_set (closedBall_subset_ball (by linarith))
  have hint_uq_ball : IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2) * φ x) B volume :=
    (huq_closed.mul_continuousOn hφ_cont.continuousOn (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hsupp_uq : Function.support (fun x ↦ u x ^ ((q - 1) / 2) * φ x) ⊆ B :=
    (Function.support_mul_subset_right _ _).trans ((subset_tsupport φ).trans hφ_supp)
  have hint_uq : Integrable (fun x ↦ u x ^ ((q - 1) / 2) * φ x) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp_uq).mp hint_uq_ball
  have hint_uq_abs_ball : IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2) * |φ x|) B volume :=
    (huq_closed.mul_continuousOn hφ_cont.abs.continuousOn (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  set V : E → ℝ := fun y ↦ normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ (q - 1)
  have hp_meas : AEStronglyMeasurable (fun z ↦ u z ^ p) volume :=
    (hu.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
  have hp_nn : 0 ≤ᵐ[volume] fun z ↦ u z ^ p := hu.nonneg_ae.mono fun _ hz ↦ Real.rpow_nonneg hz p
  have hV_meas : AEStronglyMeasurable V volume :=
    (aestronglyMeasurable_normalizedRieszBochner hp_meas).mul
      (hu.aestronglyMeasurable.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
  have hV_nn : 0 ≤ᵐ[volume] V :=
    hu_pos.mono fun y hy ↦ mul_nonneg (normalizedRieszBochner_nonneg hβ₀ hβN hp_nn y)
      (Real.rpow_nonneg hy.le _)
  have hVu_ae : (fun y ↦ V y * u y) =ᵐ[volume]
      fun y ↦ normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ q := by
    filter_upwards [hu_pos] with y hy
    dsimp only [V]
    rw [mul_assoc, ← Real.rpow_add_one hy.ne', sub_add_cancel]
  have hu_le_V : ∀ᵐ x ∂volume,
      rieszPotentialOfReal N α (fun y ↦ V y * u y) x ≤ ENNReal.ofReal (u x) := by
    filter_upwards [hu.le_ae] with x hx
    rwa [rieszPotentialOfReal_congr_ae hVu_ae x,
      ← hu.doubleRieszPotential_eq_rieszPotentialOfReal hα₀ hαN hβ₀ hβN hp x]
  have hφ_abs_sq : IntegrableOn (fun x ↦ |φ x| ^ 2) B volume := by
    simp only [sq_abs]
    exact ((hφ_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  obtain ⟨hint_V_abs, hpos_V⟩ := nonlocal_positivity_principle_ball_ofReal hα₀ hαN
    hV_meas hV_nn hu.aestronglyMeasurable hu_pos hu_le_V hR
    hφ_cont.abs.aestronglyMeasurable.restrict (.of_forall fun x ↦ abs_nonneg (φ x)) hφ_abs_sq
  simp only [sq_abs] at hpos_V
  have hup_int : IntegrableOn (fun z ↦ u z ^ p) B volume :=
    hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp R
  have hup_nn : 0 ≤ ∫ z in B, u z ^ p := setIntegral_nonneg_of_ae hp_nn
  have hinner_low : ∀ᵐ x ∂volume.restrict B,
      cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p ≤
        normalizedRieszBochner N β (fun z ↦ u z ^ p) x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (hu.ae_inner_lt_top hα₀ hαN hβ₀ hβN hp)] with x hxB hx_fin
    have hker : ENNReal.ofReal (cβ * R ^ (β - (N : ℝ))) *
          ∫⁻ z in B, ENNReal.ofReal (u z ^ p) ≤
        rieszPotentialOfReal N β (fun z ↦ u z ^ p) x := by
      have hcβ_eq : cβ * R ^ (β - (N : ℝ)) =
          TauCeti.rieszPotentialConst N β * (2 * R) ^ (β - (N : ℝ)) := by
        dsimp only [cβ]
        rw [Real.mul_rpow (by norm_num) hR.le, mul_assoc]
      rw [hcβ_eq, ENNReal.ofReal_mul hAβ.le, mul_assoc, rieszPotentialOfReal_def,
        rieszPotentialENN_def]
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_ball fun z hzB ↦ ?_).trans
        (lintegral_mono' Measure.restrict_le_self le_rfl)
      exact mul_le_mul_left (ofReal_two_rpow_le_enorm_sub_rpow_on_ball hβN hxB hzB) _
    rw [← ofReal_integral_eq_lintegral_ofReal hup_int (ae_restrict_of_ae hp_nn),
      ← ENNReal.ofReal_mul (by positivity),
      ← ofReal_normalizedRieszBochner_eq_rieszPotentialOfReal hβ₀ hβN hp_meas hp_nn hx_fin] at hker
    exact (ENNReal.ofReal_le_ofReal_iff (normalizedRieszBochner_nonneg hβ₀ hβN hp_nn x)).mp hker
  have hpt_sqrt : ∀ᵐ x ∂volume.restrict B,
      Real.sqrt (cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p) *
          (u x ^ ((q - 1) / 2) * |φ x|) ≤
        Real.sqrt (V x) * |φ x| := by
    filter_upwards [hinner_low, ae_restrict_of_ae hu_pos] with x hx_low hx_pos
    dsimp only [V]
    rw [Real.sqrt_mul (normalizedRieszBochner_nonneg hβ₀ hβN hp_nn x),
      show Real.sqrt (u x ^ (q - 1)) = u x ^ ((q - 1) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; ring_nf,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx_low) (Real.rpow_nonneg hx_pos.le _))
      (abs_nonneg (φ x))
  have hint_mono : Real.sqrt (cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p) *
        ∫ x in B, u x ^ ((q - 1) / 2) * |φ x| ≤
      ∫ x in B, Real.sqrt (V x) * |φ x| := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hint_uq_abs_ball.const_mul _) hint_V_abs hpt_sqrt
  have habs_int : |∫ x in B, u x ^ ((q - 1) / 2) * φ x| ≤
      ∫ x in B, u x ^ ((q - 1) / 2) * |φ x| := by
    calc |∫ x in B, u x ^ ((q - 1) / 2) * φ x|
        = ‖∫ x in B, u x ^ ((q - 1) / 2) * φ x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in B, ‖u x ^ ((q - 1) / 2) * φ x‖ := norm_integral_le_integral_norm _
      _ = ∫ x in B, u x ^ ((q - 1) / 2) * |φ x| := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hu_pos] with x hx_pos
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), Real.norm_eq_abs]
  have hsq_step : (cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p) *
        (∫ x in B, u x ^ ((q - 1) / 2) * φ x) ^ 2 ≤
      (∫ x in B, Real.sqrt (V x) * |φ x|) ^ 2 := by
    have h1 : (∫ x in B, u x ^ ((q - 1) / 2) * φ x) ^ 2 ≤
        (∫ x in B, u x ^ ((q - 1) / 2) * |φ x|) ^ 2 := by
      rw [← sq_abs (∫ x in B, u x ^ ((q - 1) / 2) * φ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_int 2
    have h2 : (Real.sqrt (cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p) *
          ∫ x in B, u x ^ ((q - 1) / 2) * |φ x|) ^ 2 ≤
        (∫ x in B, Real.sqrt (V x) * |φ x|) ^ 2 := by
      have hnn_lhs : 0 ≤ Real.sqrt (cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p) *
          ∫ x in B, u x ^ ((q - 1) / 2) * |φ x| :=
        mul_nonneg (Real.sqrt_nonneg _)
          (setIntegral_nonneg_of_ae (hu_pos.mono fun x hx ↦
            mul_nonneg (Real.rpow_nonneg hx.le _) (abs_nonneg _)))
      exact pow_le_pow_left₀ hnn_lhs hint_mono 2
    calc (cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p) *
          (∫ x in B, u x ^ ((q - 1) / 2) * φ x) ^ 2
        ≤ (cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p) *
            (∫ x in B, u x ^ ((q - 1) / 2) * |φ x|) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.sqrt (cβ * R ^ (β - (N : ℝ)) * ∫ z in B, u z ^ p) *
            ∫ x in B, u x ^ ((q - 1) / 2) * |φ x|) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (∫ x in B, Real.sqrt (V x) * |φ x|) ^ 2 := h2
  refine ⟨hint_uq, ?_⟩
  have hrpow_combine : R ^ (α + β - 2 * (N : ℝ)) = R ^ (α - (N : ℝ)) * R ^ (β - (N : ℝ)) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  calc cα * cβ * R ^ (α + β - 2 * (N : ℝ)) * (∫ x in B, u x ^ p) *
        (∫ x in B, u x ^ ((q - 1) / 2) * φ x) ^ 2
      = cα * R ^ (α - (N : ℝ)) * ((cβ * R ^ (β - (N : ℝ)) * ∫ x in B, u x ^ p) *
          (∫ x in B, u x ^ ((q - 1) / 2) * φ x) ^ 2) := by
        rw [hrpow_combine]; ring
    _ ≤ cα * R ^ (α - (N : ℝ)) * (∫ x in B, Real.sqrt (V x) * |φ x|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_step (by positivity)
    _ ≤ ∫ x in B, φ x ^ 2 := hpos_V

/-- Quantitative ball-annulus product decay estimate for almost-everywhere positive solutions of
the double Riesz potential inequality: for `0 < α < N` and `0 < β < N`, there exists `C > 0`
depending only on `N`, `α`, and `β` such that for all `p, q > 0`, any solution `u` with `u > 0`
a.e., and any `R > 0`,
`(∫_{B_{2R}} u^p) * (∫_{B_{2R} \ B_R} u^((q - 1) / 2)) ^ 2 ≤ C * R ^ (3N - α - β)`. -/
theorem exists_mul_annulus_rpow_sq_le {N : ℕ} {α β : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) :
    ∃ C > 0, ∀ {p q : ℝ}, 0 < p → 0 < q →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        IsDoubleRieszSolution N α β p q u → (∀ᵐ x ∂volume, 0 < u x) →
        ∀ {R : ℝ}, 0 < R →
        (∫ x in ball 0 (2 * R), u x ^ p) *
          (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 ≤
          C * R ^ (3 * (N : ℝ) - α - β) := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_lt hα₀ hαN
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_sq_ge_mul_rpow_ball hα₀ hαN hβ₀ hβN
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C : ℝ := 4 ^ ((3 : ℝ) * (N : ℝ) - α - β) * volume.real (ball (0 : E) 1) / C₀
  refine ⟨C, by positivity, fun {p q} hp hq {u} hu hu_pos {R} hR ↦ ?_⟩
  have h4R : 0 < 4 * R := by positivity
  obtain ⟨φ, hφ_smooth, hφ_supp, hφ_nn, hφ_le1, hφ_one⟩ := exists_rescaled_bump_ball (N := N) hR
  obtain ⟨hint_uqφ, hvar⟩ := hC₀ hp hq hu hu_pos h4R hφ_smooth hφ_supp
  have hup_mono : ∫ x in ball 0 (2 * R), u x ^ p ≤ ∫ x in ball 0 (4 * R), u x ^ p :=
    setIntegral_mono_set (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp (4 * R))
      (ae_restrict_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p))
      (Filter.Eventually.of_forall (ball_subset_ball (by linarith)))
  have hann_sub_4R : ball (0 : E) (2 * R) \ ball 0 R ⊆ ball 0 (4 * R) :=
    sdiff_subset.trans (ball_subset_ball (by linarith))
  have hann_sub_closed : ball (0 : E) (2 * R) \ ball 0 R ⊆ closedBall 0 (2 * R) :=
    sdiff_subset.trans ball_subset_closedBall
  have huq_ann_eq : ∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2) =
      ∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2) * φ x := by
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
    rw [hφ_one x (hann_sub_closed hx), mul_one]
  have huq_mono : ∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2) ≤
      ∫ x in ball 0 (4 * R), u x ^ ((q - 1) / 2) * φ x := by
    rw [huq_ann_eq]
    exact setIntegral_mono_set hint_uqφ.integrableOn
      (ae_restrict_of_ae (hu_pos.mono fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.le _) (hφ_nn x)))
      (Filter.Eventually.of_forall hann_sub_4R)
  have huq_ann_nn : 0 ≤ ∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2) :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have huq_sq_mono : (∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 ≤
      (∫ x in ball 0 (4 * R), u x ^ ((q - 1) / 2) * φ x) ^ 2 :=
    pow_le_pow_left₀ huq_ann_nn huq_mono 2
  have hup_2R_nn : 0 ≤ ∫ x in ball 0 (2 * R), u x ^ p :=
    setIntegral_nonneg_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p)
  have hprod_mono : (∫ x in ball 0 (2 * R), u x ^ p) *
        (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 ≤
      (∫ x in ball 0 (4 * R), u x ^ p) *
        (∫ x in ball 0 (4 * R), u x ^ ((q - 1) / 2) * φ x) ^ 2 :=
    mul_le_mul hup_mono huq_sq_mono (sq_nonneg _)
      (hup_2R_nn.trans hup_mono)
  have hφ_sq_int : IntegrableOn (fun x ↦ φ x ^ 2) (ball 0 (4 * R)) volume :=
    ((hφ_smooth.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (4 * R))).mono_set ball_subset_closedBall
  have hφ_sq_le_vol : ∫ x in ball 0 (4 * R), φ x ^ 2 ≤
      (4 * R) ^ (N : ℝ) * volume.real (ball (0 : E) 1) := by
    have hle1 : ∫ x in ball 0 (4 * R), φ x ^ 2 ≤ ∫ _ in ball (0 : E) (4 * R), (1 : ℝ) := by
      refine setIntegral_mono_on hφ_sq_int
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun x _ ↦ ?_
      have h1 : φ x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (hφ_nn x) (hφ_le1 x) 2
      simpa using h1
    refine hle1.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.real_def,
      Measure.addHaar_ball volume (0 : E) h4R.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.rpow_natCast]
  have hcomb : C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ)) *
        ((∫ x in ball 0 (2 * R), u x ^ p) *
          (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2) ≤
      (4 * R) ^ (N : ℝ) * volume.real (ball (0 : E) 1) := by
    calc C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ)) *
          ((∫ x in ball 0 (2 * R), u x ^ p) *
            (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2)
        ≤ C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ)) *
            ((∫ x in ball 0 (4 * R), u x ^ p) *
              (∫ x in ball 0 (4 * R), u x ^ ((q - 1) / 2) * φ x) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_mono (by positivity)
      _ = C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ)) * (∫ x in ball 0 (4 * R), u x ^ p) *
            (∫ x in ball 0 (4 * R), u x ^ ((q - 1) / 2) * φ x) ^ 2 := by ring
      _ ≤ ∫ x in ball 0 (4 * R), φ x ^ 2 := hvar
      _ ≤ (4 * R) ^ (N : ℝ) * volume.real (ball (0 : E) 1) := hφ_sq_le_vol
  have hcoef_pos : 0 < C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ)) := by positivity
  rw [← le_div_iff₀' hcoef_pos] at hcomb
  refine hcomb.trans_eq ?_
  have hrpow_id : (4 * R) ^ (N : ℝ) / (C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ))) =
      4 ^ ((3 : ℝ) * (N : ℝ) - α - β) * R ^ (3 * (N : ℝ) - α - β) / C₀ := by
    have hdiv_rpow : (4 * R) ^ (N : ℝ) / (4 * R) ^ (α + β - 2 * (N : ℝ)) =
        (4 * R) ^ (3 * (N : ℝ) - α - β) := by
      rw [← Real.rpow_sub h4R]
      congr 1
      ring
    calc (4 * R) ^ (N : ℝ) / (C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ)))
        = ((4 * R) ^ (N : ℝ) / (4 * R) ^ (α + β - 2 * (N : ℝ))) / C₀ := by
          rw [div_div, mul_comm C₀]
      _ = (4 * R) ^ (3 * (N : ℝ) - α - β) / C₀ := by rw [hdiv_rpow]
      _ = 4 ^ ((3 : ℝ) * (N : ℝ) - α - β) * R ^ (3 * (N : ℝ) - α - β) / C₀ := by
          rw [Real.mul_rpow (by norm_num) hR.le]
  dsimp only [C]
  calc (4 * R) ^ (N : ℝ) * volume.real (ball (0 : E) 1) /
        (C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ)))
      = ((4 * R) ^ (N : ℝ) / (C₀ * (4 * R) ^ (α + β - 2 * (N : ℝ)))) *
          volume.real (ball (0 : E) 1) := by ring
    _ = (4 ^ ((3 : ℝ) * (N : ℝ) - α - β) * R ^ (3 * (N : ℝ) - α - β) / C₀) *
          volume.real (ball (0 : E) 1) := by rw [hrpow_id]
    _ = 4 ^ ((3 : ℝ) * (N : ℝ) - α - β) * volume.real (ball (0 : E) 1) / C₀ *
          R ^ (3 * (N : ℝ) - α - β) := by ring

/-- Quantitative ball-annulus product decay estimate for any nontrivial nonnegative solution `u`
of the double Riesz potential inequality when `0 < α < N`, `0 < β < N`, and `p, q > 0`. -/
theorem IsDoubleRieszSolution.exists_mul_annulus_rpow_sq_le {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R →
      (∫ x in ball 0 (2 * R), u x ^ p) *
        (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 ≤
        C * R ^ (3 * (N : ℝ) - α - β) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    Papers.arxiv_2106_03581.exists_mul_annulus_rpow_sq_le hα₀ hαN hβ₀ hβN
  exact ⟨C, hC_pos, fun {R} hR ↦ hC hp hq hu (hu.ae_pos hα₀ hαN hβ₀ hβN hne) hR⟩

end DoubleRieszPositivityBounds

end Papers.arxiv_2106_03581

end
