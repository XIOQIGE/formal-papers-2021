module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani,
"Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder
conditions", arXiv:2112.04080v1, https://arxiv.org/abs/2112.04080v1. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_04080.Common
public import Papers.arxiv_2112_04080.HolderScalars

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Local Convergence under Hölder Conditions (Section 3, Theorem 3.1)

This module proves the main local convergence, error-bound, well-definedness, and uniqueness
theorem under the Hölder continuity hypotheses `\label{eqn:413}`--`\label{eqn:414}`
(Theorem `\label{thm:41}` in Section 3 of `main.tex`).

## Main declarations

- `holder_step_estimates`: single-step invertibility, ball invariance, and quantitative error bounds
  `(3.15)`--`(3.18)` (`\label{eqn:415}`--`\label{eqn:418}`) at any point `x ∈ B(x*, ρ)`.
- `holder_local_convergence`: Theorem `\label{thm:41}` (`arXiv:2112.04080v1`): well-definedness
  of the Xiao--Yin seventh-order sequence `{x_n}` in `B(x*, ρ)`, substep and iterate error
  estimates, geometric convergence `lim_{n → ∞} x_n = x*`, and uniqueness in
  `D ∩ closedBall x* ϱ` for `ϱ ∈ [ρ, ((q + 1) / κ₀) ^ (1 / q))`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2112.04080v1`):
- Theorem 3.1: `holder_step_estimates`, `holder_local_convergence`.

## Formalization notes

In Theorem 3.1 (`main.tex` line 451), the uniqueness interval is printed as the closed interval
`[ρ, ((1 + q) / κ₀)^{1/q}]`, whereas the proof (`main.tex` line 572) uses the strict inequality
`(κ₀ / (q + 1)) ϱ^q < 1`, i.e., `ϱ < ((1 + q) / κ₀)^{1/q}`. Accordingly,
`holder_local_convergence` takes `ϱ < ((q + 1) / κ₀) ^ (1 / q)`, and `Counterexamples.lean`
exhibits non-uniqueness at the closed right endpoint.
-/

@[expose] public section

open Set Metric Filter Topology Real

namespace Papers.arxiv_2112_04080.SeventhOrderConvergence

section HolderConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Auxiliary bound: for `0 < q ≤ 1` and `u, v ≥ 0`, `(u + v)^q ≤ u^q + v^q`. -/
private lemma rpow_add_le_add_rpow_of_le_one {u v q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (u + v) ^ q ≤ u ^ q + v ^ q :=
  Real.rpow_add_le_add_rpow hu hv hq0.le hq1

/-- Helper bounding Terms 2 and 3 of the step-3/4 error decomposition. -/
private lemma holder_two_step_terms_bound {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    (hCont : ContinuousOn (fderiv ℝ T) D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ κ q : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    (hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ κ * ‖x - y‖ ^ q)
    {x y w : X} (hx : x ∈ D) (hy : y ∈ D) (hw : w ∈ D)
    (hx_rho : ‖x - x_star‖ < holderRho κ₀ κ q)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hy_bound : ‖y - x_star‖ ≤ holderMu1 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖)
    (hw_bound : ‖w - x_star‖ ≤ m * ‖x - x_star‖)
    {Ex : X ≃L[ℝ] Y}
    (hEx_norm : ‖(Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
      (1 - κ₀ * ‖x - x_star‖ ^ q)⁻¹)
    {Ey : X ≃L[ℝ] Y}
    (hEy_norm : ‖(Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
      (1 - holderP κ₀ κ q ‖x - x_star‖)⁻¹)
    {Ew : X ≃L[ℝ] Y}
    (hEw_norm : ‖(Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
      (1 - κ₀ * m ^ q * ‖x - x_star‖ ^ q)⁻¹) :
    ‖((Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
        (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T w))
          (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w))))‖ ≤
      (1 / (1 - κ₀ * m ^ q * ‖x - x_star‖ ^ q)) * κ *
        ((holderMu1 κ₀ κ q ‖x - x_star‖) ^ q + m ^ q) * ‖x - x_star‖ ^ q *
        ((1 / (1 - holderP κ₀ κ q ‖x - x_star‖)) *
          (1 + κ₀ / (q + 1) * m ^ q * ‖x - x_star‖ ^ q)) * (m * ‖x - x_star‖) ∧
    ‖((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
        (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x))
          (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w))))‖ ≤
      (1 / (1 - κ₀ * ‖x - x_star‖ ^ q)) *
        (κ * (1 + (holderMu1 κ₀ κ q ‖x - x_star‖) ^ q) * ‖x - x_star‖ ^ q /
          (1 - holderP κ₀ κ q ‖x - x_star‖)) *
        (1 + κ₀ / (q + 1) * m ^ q * ‖x - x_star‖ ^ q) * (m * ‖x - x_star‖) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  set a := ‖x - x_star‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hc := holderRho_chain hκ₀ hκ₀κ hq
  have ha_rho1 : a < holderRho1 κ₀ κ q :=
    hx_rho.trans (hc.2.1.trans (hc.2.2.1.trans hc.2.2.2.1))
  have hmu1_nn : 0 ≤ holderMu1 κ₀ κ q a := holderMu1_nonneg hκ₀ hκ hq ha0 ha_rho1.le
  have hda : 0 < 1 - κ₀ * a ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha0 ha_rho1.le
  have hdp : 0 < 1 - holderP κ₀ κ q a := sub_pos.mpr (holderP_lt_one hκ₀ hκ hq ha0 ha_rho1.le)
  have hmq_le : m ^ q ≤ 1 := (Real.rpow_le_rpow hm0 hm1 hq.le).trans_eq (Real.one_rpow q)
  have haq_nn : 0 ≤ a ^ q := Real.rpow_nonneg ha0 q
  have hdm : 0 < 1 - κ₀ * m ^ q * a ^ q := by
    have : κ₀ * m ^ q * a ^ q ≤ κ₀ * 1 * a ^ q := by gcongr
    linarith
  have hwq_le : ‖w - x_star‖ ^ q ≤ m ^ q * a ^ q := by
    calc ‖w - x_star‖ ^ q ≤ (m * a) ^ q := Real.rpow_le_rpow (norm_nonneg _) hw_bound hq.le
      _ = m ^ q * a ^ q := Real.mul_rpow hm0 ha0
  have hyq_le : ‖y - x_star‖ ^ q ≤ (holderMu1 κ₀ κ q a) ^ q * a ^ q := by
    calc ‖y - x_star‖ ^ q ≤ (holderMu1 κ₀ κ q a * a) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hy_bound hq.le
      _ = (holderMu1 κ₀ κ q a) ^ q * a ^ q := Real.mul_rpow hmu1_nn ha0
  have hTw : ‖A.symm (T w)‖ ≤ (1 + κ₀ / (q + 1) * m ^ q * a ^ q) * (m * a) := by
    have h1 := holder_integral_bound hD_conv hDiff hCont hx_star hTx_star hA hq hHolder0 hw
    have h2 : 1 + κ₀ / (q + 1) * ‖w - x_star‖ ^ q ≤ 1 + κ₀ / (q + 1) * m ^ q * a ^ q := by
      have : κ₀ / (q + 1) * ‖w - x_star‖ ^ q ≤ κ₀ / (q + 1) * (m ^ q * a ^ q) :=
        mul_le_mul_of_nonneg_left hwq_le (by positivity)
      linarith
    exact h1.trans (mul_le_mul h2 hw_bound (norm_nonneg _) (by positivity))
  have hdyw : ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T w)‖ ≤
      κ * ((holderMu1 κ₀ κ q a) ^ q + m ^ q) * a ^ q := by
    have htri : ‖y - w‖ ≤ ‖y - x_star‖ + ‖w - x_star‖ := by
      have : y - w = (y - x_star) - (w - x_star) := by abel
      rw [this]; exact norm_sub_le _ _
    have hrpow_tri : ‖y - w‖ ^ q ≤ ‖y - x_star‖ ^ q + ‖w - x_star‖ ^ q :=
      (Real.rpow_le_rpow (norm_nonneg _) htri hq.le).trans
        (rpow_add_le_add_rpow_of_le_one (norm_nonneg _) (norm_nonneg _) hq hq1)
    calc ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T w)‖
        ≤ κ * ‖y - w‖ ^ q := hHolder y hy w hw
      _ ≤ κ * (‖y - x_star‖ ^ q + ‖w - x_star‖ ^ q) := mul_le_mul_of_nonneg_left hrpow_tri hκ.le
      _ ≤ κ * ((holderMu1 κ₀ κ q a) ^ q * a ^ q + m ^ q * a ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add hyq_le hwq_le) hκ.le
      _ = κ * ((holderMu1 κ₀ κ q a) ^ q + m ^ q) * a ^ q := by ring
  have hdyx : ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)‖ ≤
      κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q := by
    have htri : ‖y - x‖ ≤ ‖y - x_star‖ + a := by
      have : y - x = (y - x_star) - (x - x_star) := by abel
      rw [this]; exact norm_sub_le _ _
    have hrpow_tri : ‖y - x‖ ^ q ≤ ‖y - x_star‖ ^ q + a ^ q :=
      (Real.rpow_le_rpow (norm_nonneg _) htri hq.le).trans
        (rpow_add_le_add_rpow_of_le_one (norm_nonneg _) ha0 hq hq1)
    calc ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x)‖
        ≤ κ * ‖y - x‖ ^ q := hHolder y hy x hx
      _ ≤ κ * (‖y - x_star‖ ^ q + a ^ q) := mul_le_mul_of_nonneg_left hrpow_tri hκ.le
      _ ≤ κ * ((holderMu1 κ₀ κ q a) ^ q * a ^ q + a ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hyq_le _) hκ.le
      _ = κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q := by ring
  have hEyTw :
      ‖((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w))‖ ≤
        (1 - holderP κ₀ κ q a)⁻¹ * ((1 + κ₀ / (q + 1) * m ^ q * a ^ q) * (m * a)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hEy_norm hTw (norm_nonneg _) (by positivity))
  constructor
  · have hmid := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hdyw hEyTw (norm_nonneg _) (by positivity))
    have hfull := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hEw_norm hmid (norm_nonneg _) (by positivity))
    refine hfull.trans_eq ?_
    simp only [one_div]; ring
  · have hmid := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hdyx hEyTw (norm_nonneg _) (by positivity))
    have hfull := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hEx_norm hmid (norm_nonneg _) (by positivity))
    refine hfull.trans_eq ?_
    simp only [div_eq_mul_inv]; ring

/-- Helper algebraic bound for Steps 3 and 4: if `‖w - x*‖ ≤ m * ‖x - x*‖` with `0 ≤ m ≤ 1` and
`0 ≤ ‖x - x*‖ < ρ`, and `z = w - (2 T'(y)⁻¹ - T'(x)⁻¹) T(w)` where `T'(x), T'(y), T'(w)` are
boundedly invertible with the standard Hölder estimates, then
`‖z - x*‖ ≤ holderStepAmp κ₀ κ q ‖x - x*‖ m * ‖x - x*‖`. -/
private lemma holder_two_step_residual_bound {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    (hCont : ContinuousOn (fderiv ℝ T) D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ κ q : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    (hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ κ * ‖x - y‖ ^ q)
    {x y w : X} (hx : x ∈ D) (hy : y ∈ D) (hw : w ∈ D)
    (hx_rho : ‖x - x_star‖ < holderRho κ₀ κ q)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hy_bound : ‖y - x_star‖ ≤ holderMu1 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖)
    (hw_bound : ‖w - x_star‖ ≤ m * ‖x - x_star‖)
    {Ex : X ≃L[ℝ] Y} (hEx : fderiv ℝ T x = (Ex : X →L[ℝ] Y))
    (hEx_norm : ‖(Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
      (1 - κ₀ * ‖x - x_star‖ ^ q)⁻¹)
    {Ey : X ≃L[ℝ] Y} (hEy : fderiv ℝ T y = (Ey : X →L[ℝ] Y))
    (hEy_norm : ‖(Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
      (1 - holderP κ₀ κ q ‖x - x_star‖)⁻¹) :
    ‖(w - ((2 : ℝ) • clmInv (fderiv ℝ T y) - clmInv (fderiv ℝ T x)) (T w)) - x_star‖ ≤
      holderStepAmp κ₀ κ q ‖x - x_star‖ m * ‖x - x_star‖ := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  set a := ‖x - x_star‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hc := holderRho_chain hκ₀ hκ₀κ hq
  have ha_rho1 : a < holderRho1 κ₀ κ q :=
    hx_rho.trans (hc.2.1.trans (hc.2.2.1.trans hc.2.2.2.1))
  have hda : 0 < 1 - κ₀ * a ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha0 ha_rho1.le
  have hmq_le : m ^ q ≤ 1 := (Real.rpow_le_rpow hm0 hm1 hq.le).trans_eq (Real.one_rpow q)
  have haq_nn : 0 ≤ a ^ q := Real.rpow_nonneg ha0 q
  have hwq_le : ‖w - x_star‖ ^ q ≤ m ^ q * a ^ q := by
    calc ‖w - x_star‖ ^ q ≤ (m * a) ^ q := Real.rpow_le_rpow (norm_nonneg _) hw_bound hq.le
      _ = m ^ q * a ^ q := Real.mul_rpow hm0 ha0
  have hkmq_lt : κ₀ * m ^ q * a ^ q < 1 := by
    have : κ₀ * m ^ q * a ^ q ≤ κ₀ * 1 * a ^ q := by gcongr
    linarith
  have hw_pert : ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T w - (A : X →L[ℝ] Y))‖ ≤
      κ₀ * m ^ q * a ^ q := by
    calc ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T w - (A : X →L[ℝ] Y))‖
        = ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T w - fderiv ℝ T x_star)‖ := by rw [hA]
      _ ≤ κ₀ * ‖w - x_star‖ ^ q := hHolder0 w hw
      _ ≤ κ₀ * (m ^ q * a ^ q) := mul_le_mul_of_nonneg_left hwq_le hκ₀.le
      _ = κ₀ * m ^ q * a ^ q := by ring
  let Ew : X ≃L[ℝ] Y := banachPerturbationEquiv A (fderiv ℝ T w) (hw_pert.trans_lt hkmq_lt)
  have hEw : fderiv ℝ T w = (Ew : X →L[ℝ] Y) :=
    (banachPerturbationEquiv_toContinuousLinearMap A (fderiv ℝ T w)
      (hw_pert.trans_lt hkmq_lt)).symm
  have hEw_norm : ‖(Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
      (1 - κ₀ * m ^ q * a ^ q)⁻¹ :=
    norm_banachPerturbation_symm_comp_le_of_le A (fderiv ℝ T w) hw_pert hkmq_lt
  have hdm : 0 < 1 - κ₀ * m ^ q * a ^ q := sub_pos.mpr hkmq_lt
  have hid_split :
      (w - ((2 : ℝ) • clmInv (fderiv ℝ T y) - clmInv (fderiv ℝ T x)) (T w)) - x_star =
        (w - x_star - Ew.symm (T w)) +
          ((Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
            (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T w))
              (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w)))) +
          ((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
            (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x))
              (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w)))) := by
    have hA_cancel : ∀ y' : Y, (A : X →L[ℝ] Y) (A.symm y') = y' :=
      fun y' ↦ A.apply_symm_apply y'
    have hEw_sub : Ew.symm ((fderiv ℝ T y - fderiv ℝ T w) (Ey.symm (T w))) =
        Ew.symm (T w) - Ey.symm (T w) := by
      rw [FunLike.coe_sub, Pi.sub_apply, map_sub, hEy, hEw]; simp
    have hEx_sub : Ex.symm ((fderiv ℝ T y - fderiv ℝ T x) (Ey.symm (T w))) =
        Ex.symm (T w) - Ey.symm (T w) := by
      rw [FunLike.coe_sub, Pi.sub_apply, map_sub, hEy, hEx]; simp
    rw [hEx, hEy, clmInv_coe_equiv, clmInv_coe_equiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hA_cancel]
    rw [← hEy, ← hEx, hEw_sub, hEx_sub]
    simp only [FunLike.coe_sub, Pi.sub_apply, smul_apply, ContinuousLinearEquiv.coe_coe]
    module
  rw [hid_split]
  have hnewton_w : w - x_star - Ew.symm (T w) =
      ((Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
        (A.symm (fderiv ℝ T w (w - x_star) - T w)) := by
    have hA_cancel : (A : X →L[ℝ] Y) (A.symm (fderiv ℝ T w (w - x_star) - T w)) =
        fderiv ℝ T w (w - x_star) - T w := A.apply_symm_apply _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hA_cancel, map_sub, hEw]
    simp
  have hT1 : ‖w - x_star - Ew.symm (T w)‖ ≤
      κ * m ^ q * a ^ q / ((q + 1) * (1 - κ₀ * m ^ q * a ^ q)) * (m * a) := by
    rw [hnewton_w]
    have hrem := holder_newton_remainder_bound hD_conv hDiff hCont hx_star hTx_star hq hHolder hw
    have hrem_m : ‖A.symm (fderiv ℝ T w (w - x_star) - T w)‖ ≤
        κ / (q + 1) * (m ^ q * a ^ q) * (m * a) := by
      have h2 : κ / (q + 1) * ‖w - x_star‖ ^ q ≤ κ / (q + 1) * (m ^ q * a ^ q) :=
        mul_le_mul_of_nonneg_left hwq_le (by positivity)
      exact hrem.trans (mul_le_mul h2 hw_bound (norm_nonneg _) (by positivity))
    calc ‖((Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
            (A.symm (fderiv ℝ T w (w - x_star) - T w))‖
        ≤ ‖(Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ *
            ‖A.symm (fderiv ℝ T w (w - x_star) - T w)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 - κ₀ * m ^ q * a ^ q)⁻¹ * (κ / (q + 1) * (m ^ q * a ^ q) * (m * a)) :=
          mul_le_mul hEw_norm hrem_m (norm_nonneg _) (by positivity)
      _ = κ * m ^ q * a ^ q / ((q + 1) * (1 - κ₀ * m ^ q * a ^ q)) * (m * a) := by
          have hq1_ne : q + 1 ≠ 0 := by linarith
          have hdm_ne : 1 - κ₀ * m ^ q * a ^ q ≠ 0 := hdm.ne'
          field_simp
  obtain ⟨hT2, hT3⟩ := holder_two_step_terms_bound hD_conv hDiff hCont hx_star hTx_star hA
    hκ₀ hκ₀κ hq hq1 hHolder0 hHolder hx hy hw hx_rho hm0 hm1 hy_bound hw_bound
    hEx_norm hEy_norm hEw_norm
  calc ‖(w - x_star - Ew.symm (T w)) +
          ((Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
            (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T w))
              (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w)))) +
          ((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
            (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x))
              (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w))))‖
      ≤ ‖w - x_star - Ew.symm (T w)‖ +
          ‖((Ew.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
            (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T w))
              (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w))))‖ +
          ‖((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
            (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T y - fderiv ℝ T x))
              (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T w))))‖ :=
        add_le_add (norm_add_le _ _) le_rfl |>.trans' (norm_add_le _ _)
    _ ≤ _ := add_le_add (add_le_add hT1 hT2) hT3
    _ = holderStepAmp κ₀ κ q a m * a := by rw [holderStepAmp_def]; ring

/-- Step 1 helper for `holder_step_estimates`: invertibility of `T'(x)` and bound on `y`. -/
private lemma holder_step1_estimate {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    (hCont : ContinuousOn (fderiv ℝ T) D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ κ q : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    (hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ κ * ‖x - y‖ ^ q)
    (hBall : ball x_star (holderRho κ₀ κ q) ⊆ D)
    {x : X} (hx_ball : x ∈ ball x_star (holderRho κ₀ κ q)) :
    ∃ Ex : X ≃L[ℝ] Y,
      fderiv ℝ T x = (Ex : X →L[ℝ] Y) ∧
      ‖(Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤ (1 - κ₀ * ‖x - x_star‖ ^ q)⁻¹ ∧
      ‖seventhOrderY T x - x_star‖ ≤ holderMu1 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖ ∧
      seventhOrderY T x ∈ ball x_star (holderRho κ₀ κ q) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  set ρ := holderRho κ₀ κ q
  set a := ‖x - x_star‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha_rho : a < ρ := by simpa [mem_ball, dist_eq_norm] using hx_ball
  have hc := holderRho_chain hκ₀ hκ₀κ hq
  have ha_rho1 : a < holderRho1 κ₀ κ q :=
    ha_rho.trans (hc.2.1.trans (hc.2.2.1.trans hc.2.2.2.1))
  have hmu1_lt : holderMu1 κ₀ κ q a < 1 :=
    (holderMu_all_lt_one hκ₀ hκ₀κ hq ha0 ha_rho).1.2
  have hxD : x ∈ D := hBall hx_ball
  have hκa_lt : κ₀ * a ^ q < 1 := by
    have := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha0 ha_rho1.le
    linarith
  have hx_pert : ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - (A : X →L[ℝ] Y))‖ ≤ κ₀ * a ^ q := by
    simpa [hA] using hHolder0 x hxD
  let Ex : X ≃L[ℝ] Y := banachPerturbationEquiv A (fderiv ℝ T x) (hx_pert.trans_lt hκa_lt)
  have hEx : fderiv ℝ T x = (Ex : X →L[ℝ] Y) :=
    (banachPerturbationEquiv_toContinuousLinearMap A (fderiv ℝ T x)
      (hx_pert.trans_lt hκa_lt)).symm
  have hEx_norm : ‖(Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤ (1 - κ₀ * a ^ q)⁻¹ :=
    norm_banachPerturbation_symm_comp_le_of_le A (fderiv ℝ T x) hx_pert hκa_lt
  have hy_split : seventhOrderY T x - x_star =
      ((1 / 2 : ℝ) • ((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T x))) +
        ((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
          (A.symm (fderiv ℝ T x (x - x_star) - T x)) := by
    have hA_cancel : ∀ y' : Y, (A : X →L[ℝ] Y) (A.symm y') = y' :=
      fun y' ↦ A.apply_symm_apply y'
    rw [seventhOrderY_def, hEx, clmInv_coe_equiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hA_cancel, hA_cancel, map_sub]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    module
  have hTx := holder_integral_bound hD_conv hDiff hCont hx_star hTx_star hA hq hHolder0 hxD
  have hremx := holder_newton_remainder_bound hD_conv hDiff hCont hx_star hTx_star hq hHolder hxD
  have hy_bound : ‖seventhOrderY T x - x_star‖ ≤ holderMu1 κ₀ κ q a * a := by
    rw [hy_split]
    have ht1 : ‖(1 / 2 : ℝ) • ((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T x))‖ ≤
        (1 / 2 : ℝ) * ((1 - κ₀ * a ^ q)⁻¹ * ((1 + κ₀ / (q + 1) * a ^ q) * a)) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hEx_norm hTx (norm_nonneg _) (by positivity))) (by positivity)
    have ht2 :
        ‖((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
            (A.symm (fderiv ℝ T x (x - x_star) - T x))‖ ≤
          (1 - κ₀ * a ^ q)⁻¹ * (κ / (q + 1) * a ^ q * a) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hEx_norm hremx (norm_nonneg _) (by positivity))
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ((1 - κ₀ * a ^ q)⁻¹ * ((1 + κ₀ / (q + 1) * a ^ q) * a)) +
            (1 - κ₀ * a ^ q)⁻¹ * (κ / (q + 1) * a ^ q * a) := add_le_add ht1 ht2
      _ = holderMu1 κ₀ κ q a * a := by rw [holderMu1_def]; simp only [one_div]; ring
  have hy_ball : seventhOrderY T x ∈ ball x_star ρ := by
    rw [mem_ball, dist_eq_norm]
    calc ‖seventhOrderY T x - x_star‖ ≤ holderMu1 κ₀ κ q a * a := hy_bound
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hmu1_lt.le ha0
      _ = a := one_mul a
      _ < ρ := ha_rho
  exact ⟨Ex, hEx, hEx_norm, hy_bound, hy_ball⟩

/-- Step 2 helper for `holder_step_estimates`: invertibility of `T'(y)` and bound on `z⁽¹⁾`. -/
private lemma holder_step2_estimate {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    (hCont : ContinuousOn (fderiv ℝ T) D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ κ q : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    (hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ κ * ‖x - y‖ ^ q)
    (hBall : ball x_star (holderRho κ₀ κ q) ⊆ D)
    {x : X} (hx_ball : x ∈ ball x_star (holderRho κ₀ κ q))
    {Ex : X ≃L[ℝ] Y} (hEx : fderiv ℝ T x = (Ex : X →L[ℝ] Y))
    (hEx_norm : ‖(Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤ (1 - κ₀ * ‖x - x_star‖ ^ q)⁻¹)
    (hy_bound : ‖seventhOrderY T x - x_star‖ ≤ holderMu1 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖)
    (hy_ball : seventhOrderY T x ∈ ball x_star (holderRho κ₀ κ q)) :
    ∃ Ey : X ≃L[ℝ] Y,
      fderiv ℝ T (seventhOrderY T x) = (Ey : X →L[ℝ] Y) ∧
      ‖(Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤
        (1 - holderP κ₀ κ q ‖x - x_star‖)⁻¹ ∧
      ‖seventhOrderZ1 T x - x_star‖ ≤ holderMu2 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖ ∧
      seventhOrderZ1 T x ∈ ball x_star (holderRho κ₀ κ q) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  set ρ := holderRho κ₀ κ q
  set a := ‖x - x_star‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha_rho : a < ρ := by simpa [mem_ball, dist_eq_norm] using hx_ball
  have hc := holderRho_chain hκ₀ hκ₀κ hq
  have ha_rho1 : a < holderRho1 κ₀ κ q :=
    ha_rho.trans (hc.2.1.trans (hc.2.2.1.trans hc.2.2.2.1))
  have hall := holderMu_all_lt_one hκ₀ hκ₀κ hq ha0 ha_rho
  have hmu1_nn : 0 ≤ holderMu1 κ₀ κ q a := hall.1.1
  have hmu2_lt : holderMu2 κ₀ κ q a < 1 := hall.2.1.2
  have hda : 0 < 1 - κ₀ * a ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha0 ha_rho1.le
  have hp_lt : holderP κ₀ κ q a < 1 := holderP_lt_one hκ₀ hκ hq ha0 ha_rho1.le
  have hxD : x ∈ D := hBall hx_ball
  have hyD : seventhOrderY T x ∈ D := hBall hy_ball
  have hy_pert :
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (seventhOrderY T x) - (A : X →L[ℝ] Y))‖ ≤
        holderP κ₀ κ q a := by
    have hyq : ‖seventhOrderY T x - x_star‖ ^ q ≤ (holderMu1 κ₀ κ q a * a) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hy_bound hq.le
    calc ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (seventhOrderY T x) - (A : X →L[ℝ] Y))‖
        = ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (seventhOrderY T x) - fderiv ℝ T x_star)‖ := by
          rw [hA]
      _ ≤ κ₀ * ‖seventhOrderY T x - x_star‖ ^ q := hHolder0 _ hyD
      _ ≤ κ₀ * (holderMu1 κ₀ κ q a * a) ^ q := mul_le_mul_of_nonneg_left hyq hκ₀.le
      _ = holderP κ₀ κ q a := by rw [Real.mul_rpow hmu1_nn ha0, holderP_def]; ring
  let Ey : X ≃L[ℝ] Y :=
    banachPerturbationEquiv A (fderiv ℝ T (seventhOrderY T x)) (hy_pert.trans_lt hp_lt)
  have hEy : fderiv ℝ T (seventhOrderY T x) = (Ey : X →L[ℝ] Y) :=
    (banachPerturbationEquiv_toContinuousLinearMap A (fderiv ℝ T (seventhOrderY T x))
      (hy_pert.trans_lt hp_lt)).symm
  have hEy_norm : ‖(Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)‖ ≤ (1 - holderP κ₀ κ q a)⁻¹ :=
    norm_banachPerturbation_symm_comp_le_of_le A (fderiv ℝ T (seventhOrderY T x)) hy_pert hp_lt
  have hdp : 0 < 1 - holderP κ₀ κ q a := sub_pos.mpr hp_lt
  have hz1_split : seventhOrderZ1 T x - x_star =
      ((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
        (A.symm (fderiv ℝ T x (x - x_star) - T x)) +
      ((Ex.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y))
        (((A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (seventhOrderY T x) - fderiv ℝ T x))
          (((Ey.symm : Y →L[ℝ] X).comp (A : X →L[ℝ] Y)) (A.symm (T x)))) := by
    have hA_cancel : ∀ y' : Y, (A : X →L[ℝ] Y) (A.symm y') = y' :=
      fun y' ↦ A.apply_symm_apply y'
    have hEx_rem : Ex.symm (fderiv ℝ T x (x - x_star) - T x) = x - x_star - Ex.symm (T x) := by
      rw [map_sub, hEx]; simp
    have hEx_diff : Ex.symm ((fderiv ℝ T (seventhOrderY T x) - fderiv ℝ T x) (Ey.symm (T x))) =
        Ex.symm (T x) - Ey.symm (T x) := by
      rw [FunLike.coe_sub, Pi.sub_apply, map_sub, hEy, hEx]; simp
    rw [seventhOrderZ1_def, hEy, clmInv_coe_equiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hA_cancel]
    rw [← hEy, hEx_rem, hEx_diff]; abel
  have hdyx : ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (seventhOrderY T x) - fderiv ℝ T x)‖ ≤
      κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q := by
    have htri : ‖seventhOrderY T x - x‖ ≤ ‖seventhOrderY T x - x_star‖ + a := by
      have : seventhOrderY T x - x = (seventhOrderY T x - x_star) - (x - x_star) := by abel
      rw [this]; exact norm_sub_le _ _
    have hyq_le : ‖seventhOrderY T x - x_star‖ ^ q ≤ (holderMu1 κ₀ κ q a) ^ q * a ^ q := by
      calc ‖seventhOrderY T x - x_star‖ ^ q ≤ (holderMu1 κ₀ κ q a * a) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) hy_bound hq.le
        _ = (holderMu1 κ₀ κ q a) ^ q * a ^ q := Real.mul_rpow hmu1_nn ha0
    have hrpow_tri : ‖seventhOrderY T x - x‖ ^ q ≤ ‖seventhOrderY T x - x_star‖ ^ q + a ^ q :=
      (Real.rpow_le_rpow (norm_nonneg _) htri hq.le).trans
        (rpow_add_le_add_rpow_of_le_one (norm_nonneg _) ha0 hq hq1)
    calc ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T (seventhOrderY T x) - fderiv ℝ T x)‖
        ≤ κ * ‖seventhOrderY T x - x‖ ^ q := hHolder _ hyD x hxD
      _ ≤ κ * (‖seventhOrderY T x - x_star‖ ^ q + a ^ q) :=
          mul_le_mul_of_nonneg_left hrpow_tri hκ.le
      _ ≤ κ * ((holderMu1 κ₀ κ q a) ^ q * a ^ q + a ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hyq_le _) hκ.le
      _ = κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q := by ring
  have hTx := holder_integral_bound hD_conv hDiff hCont hx_star hTx_star hA hq hHolder0 hxD
  have hremx := holder_newton_remainder_bound hD_conv hDiff hCont hx_star hTx_star hq hHolder hxD
  have hz1_bound : ‖seventhOrderZ1 T x - x_star‖ ≤ holderMu2 κ₀ κ q a * a := by
    rw [hz1_split]
    have ht1 := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hEx_norm hremx (norm_nonneg _) (by positivity))
    have hEyTx := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hEy_norm hTx (norm_nonneg _) (by positivity))
    have hmid := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hdyx hEyTx (norm_nonneg _) (by positivity))
    have ht2 := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hEx_norm hmid (norm_nonneg _) (by positivity))
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (1 - κ₀ * a ^ q)⁻¹ * (κ / (q + 1) * a ^ q * a) +
            (1 - κ₀ * a ^ q)⁻¹ * ((κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q) *
              ((1 - holderP κ₀ κ q a)⁻¹ * ((1 + κ₀ / (q + 1) * a ^ q) * a))) :=
          add_le_add ht1 ht2
      _ = holderMu2 κ₀ κ q a * a := by rw [holderMu2_def]; simp only [one_div]; ring
  have hz1_ball : seventhOrderZ1 T x ∈ ball x_star ρ := by
    rw [mem_ball, dist_eq_norm]
    calc ‖seventhOrderZ1 T x - x_star‖ ≤ holderMu2 κ₀ κ q a * a := hz1_bound
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hmu2_lt.le ha0
      _ = a := one_mul a
      _ < ρ := ha_rho
  exact ⟨Ey, hEy, hEy_norm, hz1_bound, hz1_ball⟩

/-- Single-step well-definedness, ball-invariance, and substep error estimates for any
`x ∈ B(x*, ρ)` under the Hölder continuity hypotheses. -/
theorem holder_step_estimates {T : X → Y} {D : Set X}
    (hD_conv : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ T z)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ κ q : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    (hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ κ * ‖x - y‖ ^ q)
    (hBall : ball x_star (holderRho κ₀ κ q) ⊆ D)
    {x : X} (hx_ball : x ∈ ball x_star (holderRho κ₀ κ q)) :
    IsSeventhOrderStepWellDefined T x ∧
      seventhOrderY T x ∈ ball x_star (holderRho κ₀ κ q) ∧
      seventhOrderZ1 T x ∈ ball x_star (holderRho κ₀ κ q) ∧
      seventhOrderZ2 T x ∈ ball x_star (holderRho κ₀ κ q) ∧
      seventhOrderNext T x ∈ ball x_star (holderRho κ₀ κ q) ∧
      ‖seventhOrderY T x - x_star‖ ≤ holderMu1 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖ ∧
      ‖seventhOrderZ1 T x - x_star‖ ≤ holderMu2 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖ ∧
      ‖seventhOrderZ2 T x - x_star‖ ≤ holderMu3 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖ ∧
      ‖seventhOrderNext T x - x_star‖ ≤ holderMu4 κ₀ κ q ‖x - x_star‖ * ‖x - x_star‖ := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have hCont : ContinuousOn (fderiv ℝ T) D := continuousOn_fderiv_of_holder hq hκ.le hHolder
  set ρ := holderRho κ₀ κ q
  set a := ‖x - x_star‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha_rho : a < ρ := by simpa [mem_ball, dist_eq_norm] using hx_ball
  have hall := holderMu_all_lt_one hκ₀ hκ₀κ hq ha0 ha_rho
  obtain ⟨Ex, hEx, hEx_norm, hy_bound, hy_ball⟩ := holder_step1_estimate hD_conv hDiff hCont
    hx_star hTx_star hA hκ₀ hκ₀κ hq hHolder0 hHolder hBall hx_ball
  obtain ⟨Ey, hEy, hEy_norm, hz1_bound, hz1_ball⟩ := holder_step2_estimate hD_conv hDiff hCont
    hx_star hTx_star hA hκ₀ hκ₀κ hq hq1 hHolder0 hHolder hBall hx_ball hEx hEx_norm hy_bound
    hy_ball
  have hz2_bound : ‖seventhOrderZ2 T x - x_star‖ ≤ holderMu3 κ₀ κ q a * a := by
    rw [seventhOrderZ2_def, holderMu3_def]
    exact holder_two_step_residual_bound hD_conv hDiff hCont hx_star hTx_star hA
      hκ₀ hκ₀κ hq hq1 hHolder0 hHolder (hBall hx_ball) (hBall hy_ball) (hBall hz1_ball)
      ha_rho hall.2.1.1 hall.2.1.2.le hy_bound hz1_bound hEx hEx_norm hEy hEy_norm
  have hz2_ball : seventhOrderZ2 T x ∈ ball x_star ρ := by
    rw [mem_ball, dist_eq_norm]
    calc ‖seventhOrderZ2 T x - x_star‖ ≤ holderMu3 κ₀ κ q a * a := hz2_bound
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hall.2.2.1.2.le ha0
      _ = a := one_mul a
      _ < ρ := ha_rho
  have hnext_bound : ‖seventhOrderNext T x - x_star‖ ≤ holderMu4 κ₀ κ q a * a := by
    rw [seventhOrderNext_def, holderMu4_def]
    exact holder_two_step_residual_bound hD_conv hDiff hCont hx_star hTx_star hA
      hκ₀ hκ₀κ hq hq1 hHolder0 hHolder (hBall hx_ball) (hBall hy_ball) (hBall hz2_ball)
      ha_rho hall.2.2.1.1 hall.2.2.1.2.le hy_bound hz2_bound hEx hEx_norm hEy hEy_norm
  have hnext_ball : seventhOrderNext T x ∈ ball x_star ρ := by
    rw [mem_ball, dist_eq_norm]
    calc ‖seventhOrderNext T x - x_star‖ ≤ holderMu4 κ₀ κ q a * a := hnext_bound
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hall.2.2.2.2.le ha0
      _ = a := one_mul a
      _ < ρ := ha_rho
  exact ⟨⟨⟨Ex, hEx.symm⟩, ⟨Ey, hEy.symm⟩⟩, hy_ball, hz1_ball, hz2_ball, hnext_ball,
    hy_bound, hz1_bound, hz2_bound, hnext_bound⟩

/-- Local convergence of the Xiao--Yin four-step seventh-order method under Hölder continuity
conditions (`q ∈ (0, 1]`, `0 < κ₀ ≤ κ`): for any `x₀ ∈ B(x*, ρ) \ {x*}`, every substep is well
defined and remains in `B(x*, ρ)`, every iterate obeys the quantitative majorant bounds,
`x_n → x*`, and `x*` is the unique root of `T` in `D ∩ closedBall x* ϱ` for every
`ϱ ∈ [ρ, ((q + 1) / κ₀) ^ (1 / q))` with `closedBall x* ϱ ⊆ D`. -/
theorem holder_local_convergence {T : X → Y} {D : Set X}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hDiff : DifferentiableOn ℝ T D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {κ₀ κ q : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ κ₀ * ‖x - x_star‖ ^ q)
    (hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ κ * ‖x - y‖ ^ q)
    (hBall : ball x_star (holderRho κ₀ κ q) ⊆ D)
    {x₀ : X} (hx₀ : x₀ ∈ ball x_star (holderRho κ₀ κ q) \ {x_star}) :
    let x := seventhOrderSeq T x₀
    (∀ n : ℕ, IsSeventhOrderStepWellDefined T (x n) ∧
      x n ∈ ball x_star (holderRho κ₀ κ q) ∧
      seventhOrderY T (x n) ∈ ball x_star (holderRho κ₀ κ q) ∧
      seventhOrderZ1 T (x n) ∈ ball x_star (holderRho κ₀ κ q) ∧
      seventhOrderZ2 T (x n) ∈ ball x_star (holderRho κ₀ κ q) ∧
      ‖seventhOrderY T (x n) - x_star‖ ≤
        holderMu1 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      holderMu1 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖seventhOrderZ1 T (x n) - x_star‖ ≤
        holderMu2 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      holderMu2 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖seventhOrderZ2 T (x n) - x_star‖ ≤
        holderMu3 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      holderMu3 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖x (n + 1) - x_star‖ ≤
        holderMu4 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      holderMu4 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖) ∧
      Tendsto x atTop (𝓝 x_star) ∧
      (∀ ϱ : ℝ, holderRho κ₀ κ q ≤ ϱ → ϱ < ((q + 1) / κ₀) ^ (1 / q) →
        closedBall x_star ϱ ⊆ D →
        ∀ y_star ∈ D ∩ closedBall x_star ϱ, T y_star = 0 → y_star = x_star) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have hDiffAt : ∀ z ∈ D, DifferentiableAt ℝ T z :=
    fun z hz ↦ hDiff.differentiableAt (hD_open.mem_nhds hz)
  have hCont : ContinuousOn (fderiv ℝ T) D := continuousOn_fderiv_of_holder hq hκ.le hHolder
  set ρ := holderRho κ₀ κ q
  let x := seventhOrderSeq T x₀
  have hx₀_ball : x₀ ∈ ball x_star ρ := hx₀.1
  have hball_n : ∀ n : ℕ, x n ∈ ball x_star ρ := by
    intro n
    induction n with
    | zero => exact hx₀_ball
    | succ k ih =>
        have hstep := holder_step_estimates hD_conv hDiffAt hx_star hTx_star hA
          hκ₀ hκ₀κ hq hq1 hHolder0 hHolder hBall ih
        simpa [x, seventhOrderSeq_succ] using hstep.2.2.2.2.1
  have hsteps : ∀ n : ℕ,
      IsSeventhOrderStepWellDefined T (x n) ∧
      x n ∈ ball x_star ρ ∧
      seventhOrderY T (x n) ∈ ball x_star ρ ∧
      seventhOrderZ1 T (x n) ∈ ball x_star ρ ∧
      seventhOrderZ2 T (x n) ∈ ball x_star ρ ∧
      ‖seventhOrderY T (x n) - x_star‖ ≤ holderMu1 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      holderMu1 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖seventhOrderZ1 T (x n) - x_star‖ ≤ holderMu2 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      holderMu2 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖seventhOrderZ2 T (x n) - x_star‖ ≤ holderMu3 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      holderMu3 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖x (n + 1) - x_star‖ ≤ holderMu4 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      holderMu4 κ₀ κ q ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ := by
    intro n
    have hstep := holder_step_estimates hD_conv hDiffAt hx_star hTx_star hA
      hκ₀ hκ₀κ hq hq1 hHolder0 hHolder hBall (hball_n n)
    have hlt_rho : ‖x n - x_star‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hball_n n
    have hall := holderMu_all_lt_one hκ₀ hκ₀κ hq (norm_nonneg _) hlt_rho
    refine ⟨hstep.1, hball_n n, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
      hstep.2.2.2.2.2.1, mul_le_of_le_one_left (norm_nonneg _) hall.1.2.le,
      hstep.2.2.2.2.2.2.1, mul_le_of_le_one_left (norm_nonneg _) hall.2.1.2.le,
      hstep.2.2.2.2.2.2.2.1, mul_le_of_le_one_left (norm_nonneg _) hall.2.2.1.2.le,
      ?_, mul_le_of_le_one_left (norm_nonneg _) hall.2.2.2.2.le⟩
    simpa [x, seventhOrderSeq_succ] using hstep.2.2.2.2.2.2.2.2
  have hnorm_decr : ∀ n : ℕ, ‖x (n + 1) - x_star‖ ≤ ‖x n - x_star‖ := by
    intro n
    have hn := (hsteps n).2.2.2.2.2.2.2.2.2.2.2
    exact hn.1.trans hn.2
  have hnorm_le_init : ∀ n : ℕ, ‖x n - x_star‖ ≤ ‖x₀ - x_star‖ := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (hnorm_decr k).trans ih
  set c := holderMu4 κ₀ κ q ‖x₀ - x_star‖
  have hc_nonneg : 0 ≤ c :=
    (holderMu_all_lt_one hκ₀ hκ₀κ hq (norm_nonneg _)
      (by simpa [mem_ball, dist_eq_norm] using hx₀_ball)).2.2.2.1
  have hc_lt_one : c < 1 :=
    (holderMu_all_lt_one hκ₀ hκ₀κ hq (norm_nonneg _)
      (by simpa [mem_ball, dist_eq_norm] using hx₀_ball)).2.2.2.2
  have hρ_eq : ρ = holderRho4 κ₀ κ q := holderRho_eq_rho4 hκ₀ hκ₀κ hq
  have hρ_le_rho3 : ρ ≤ holderRho3 κ₀ κ q := by
    rw [hρ_eq]; exact (holderRho4_lt_rho3 hκ₀ hκ₀κ hq).le
  have hx₀_lt_rho3 : ‖x₀ - x_star‖ < holderRho3 κ₀ κ q :=
    (by simpa [mem_ball, dist_eq_norm] using hx₀_ball : ‖x₀ - x_star‖ < ρ).trans_le hρ_le_rho3
  have hgeom : ∀ n : ℕ, ‖x n - x_star‖ ≤ c ^ n * ‖x₀ - x_star‖ := by
    intro n
    induction n with
    | zero => simp [x]
    | succ k ih =>
        have hstep := (hsteps k).2.2.2.2.2.2.2.2.2.2.2.1
        have hxk_lt : ‖x k - x_star‖ ≤ holderRho3 κ₀ κ q :=
          ((by simpa [mem_ball, dist_eq_norm] using hball_n k : ‖x k - x_star‖ < ρ).trans_le
            hρ_le_rho3).le
        have hmu4_le : holderMu4 κ₀ κ q ‖x k - x_star‖ ≤ c :=
          (holderMu4_strictMonoOn hκ₀ hκ₀κ hq).monotoneOn
            ⟨norm_nonneg _, hxk_lt⟩ ⟨norm_nonneg _, hx₀_lt_rho3.le⟩ (hnorm_le_init k)
        calc ‖x (k + 1) - x_star‖
            ≤ holderMu4 κ₀ κ q ‖x k - x_star‖ * ‖x k - x_star‖ := hstep
          _ ≤ c * ‖x k - x_star‖ := mul_le_mul_of_nonneg_right hmu4_le (norm_nonneg _)
          _ ≤ c * (c ^ k * ‖x₀ - x_star‖) := mul_le_mul_of_nonneg_left ih hc_nonneg
          _ = c ^ (k + 1) * ‖x₀ - x_star‖ := by ring
  have htend : Tendsto x atTop (𝓝 x_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun n : ℕ ↦ c ^ n * ‖x₀ - x_star‖) atTop (𝓝 (0 * ‖x₀ - x_star‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt_one).mul_const _
    rw [zero_mul] at hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun n ↦ norm_nonneg _) (Eventually.of_forall hgeom)
  have huniq : ∀ ϱ : ℝ, ρ ≤ ϱ → ϱ < ((q + 1) / κ₀) ^ (1 / q) →
      closedBall x_star ϱ ⊆ D →
      ∀ y_star ∈ D ∩ closedBall x_star ϱ, T y_star = 0 → y_star = x_star := by
    intro ϱ hρϱ hϱ_lt _ y_star hy_mem hTy
    have hϱ_nn : 0 ≤ ϱ := (holderRho_chain hκ₀ hκ₀κ hq).1.le.trans hρϱ
    exact holder_uniqueness_in_closedBall hD_conv hDiffAt hCont hx_star hTx_star hA
      hκ₀ hq hϱ_nn hϱ_lt hHolder0 hy_mem hTy
  exact ⟨hsteps, htend, huniq⟩

end HolderConvergence

end Papers.arxiv_2112_04080.SeventhOrderConvergence
