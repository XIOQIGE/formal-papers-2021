module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodai Kubota, "Subdifferential
   decomposition of 1D-regularized total variation with nonhomogeneous coefficients",
   arXiv:2104.10417, https://arxiv.org/abs/2104.10417. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Papers.arxiv_2104_10417.FenchelMoreauVAlpha
public import Papers.arxiv_2104_10417.StepOne

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Subdifferential Decomposition `∂Φ_{α,β} = ∂V_α + ∂W_β` and `H²`-Regularity

This module proves Step 2 (`Claims #1`--`#4`, `\eqref{step2-00}`--`\eqref{claim5-14}`), the Main
Theorem (`\eqref{target}`: `∂Φ_{α,β} = ∂V_α + ∂W_β` in `H × H`), the elliptic `H²`-regularity
theorem (`\eqref{elp01}`), and a concrete intended-domain instantiation on nonconstant smooth
coefficients on `(-1, 1)` from Shodai Kubota, *Subdifferential decomposition of 1D-regularized
total variation with nonhomogeneous coefficients* (`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.subdifferential_vAlpha_add_wBeta_subset`: standard convex-analytic
  inclusion `∂V_α + ∂W_β ⊂ ∂Φ_{α,β}` in `H × H`.
* `Papers.arxiv_2104_10417.claim1_h2_regularity`: `Claim #1`, showing `∂_x θ ∈ H¹₀(-L, L)` and
  `θ ∈ H²(-L, L)` via the Lipschitz inverse `ρ_{(α,β)}^*`.
* `Papers.arxiv_2104_10417.claim2_mem_subdifferential_wBeta`: `Claim #2`, showing
  `β ∂_x θ ∈ H¹₀(-L, L)` and `-∂_x(β ∂_x θ) ∈ ∂W_β(θ)`.
* `Papers.arxiv_2104_10417.claim3_mem_subdifferential_vAlpha`: `Claim #3`, showing
  `α ϖ^* ∈ H¹₀(-L, L)` and `-∂_x(α ϖ^*) ∈ ∂V_α(θ)`.
* `Papers.arxiv_2104_10417.claim4_subdifferential_sum`: `Claim #4`, showing
  `θ^* ∈ ∂V_α(θ) + ∂W_β(θ)`.
* `Papers.arxiv_2104_10417.main_theorem_subdifferential_decomposition`: **Main Theorem**
  (`\eqref{target}`), `∂Φ_{α,β} = ∂V_α + ∂W_β` in `H × H`.
* `Papers.arxiv_2104_10417.elliptic_h2_regularity`: **`H²`-regularity (`\eqref{elp01}`)** for
  solutions of `-∂_x(α Dθ/|Dθ| + β ∂_x θ) = θ^*` with zero-Neumann boundary condition.
* `Papers.arxiv_2104_10417.main_theorem_nontrivial_instantiation`: joint intended-domain
  instantiation on `Ω = (-1, 1)`, `α(x) = 1 + x²`, `β(x) = 2 + x`.

## Source correspondence

* `main.tex`:
  * Section 1, Main Theorem (`\eqref{target}`) & (`\eqref{elp01}`):
    `main_theorem_subdifferential_decomposition`, `elliptic_h2_regularity`.
  * Section 4, Step 2 (`\eqref{step2-00}`--`\eqref{claim5-14}`, `Claims #1`--`#4`):
    `subdifferential_vAlpha_add_wBeta_subset`, `claim1_h2_regularity`,
    `claim2_mem_subdifferential_wBeta`, `claim3_mem_subdifferential_vAlpha`,
    `claim4_subdifferential_sum`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Step 2: Reverse Inclusion and Claims #1–#4 (`\eqref{step2-00}`--`\eqref{claim5-14}`) -/

section StepTwoClaims

private lemma hasWeakLineDerivOn_vSpace {L : ℝ} (u : VSpace L) :
    TauCeti.HasWeakLineDerivOn volume (omegaInterval L)
      (TauCeti.W1p.value u : ℝ → ℝ) (TauCeti.W1p.gradient u : ℝ → ℝ) 1 := by
  have h1 := TauCeti.hasWeakFDerivOn_iff.1 (TauCeti.W1p.hasWeakFDerivOn u) (1 : ℝ)
  refine h1.congr_ae_deriv ?_
  filter_upwards with x
  simp [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

/-- Standard convex-analytic inclusion `∂V_α + ∂W_β ⊂ ∂Φ_{α,β}` in `H × H`. -/
theorem subdifferential_vAlpha_add_wBeta_subset {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    ∀ (θ θStar : HSpace L),
      θStar ∈ MonotoneOperator.opAdd
          (TauCeti.subdifferential (innerₗ (HSpace L)) (vAlpha hL α))
          (TauCeti.subdifferential (innerₗ (HSpace L)) (wBeta β)) θ →
        θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiAlphaBeta hL α β) θ := by
  rintro θ θStar ⟨θ₁Star, hsub₁, θ₂Star, hsub₂, rfl⟩
  have h1 := (TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).1 hsub₁
  have h2 := (TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).1 hsub₂
  refine (TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).2
    ⟨phiAlphaBeta_ne_bot hcoeff θ, ?_, fun y ↦ ?_⟩
  · lift vAlpha hL α θ to ℝ using ⟨h1.2.1, h1.1⟩ with v₀ hv₀
    lift wBeta β θ to ℝ using ⟨h2.2.1, h2.1⟩ with w₀ hw₀
    rw [phiAlphaBeta_def, ← hv₀, ← hw₀, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  · have hineq₁ := h1.2.2 y
    have hineq₂ := h2.2.2 y
    rw [innerₗ_apply_apply] at hineq₁ hineq₂ ⊢
    rw [phiAlphaBeta_def, phiAlphaBeta_def, inner_add_right, EReal.coe_add]
    calc vAlpha hL α θ + wBeta β θ +
          (((⟪y - θ, θ₁Star⟫_ℝ : ℝ) : EReal) + ((⟪y - θ, θ₂Star⟫_ℝ : ℝ) : EReal))
        = (vAlpha hL α θ + ((⟪y - θ, θ₁Star⟫_ℝ : ℝ) : EReal)) +
            (wBeta β θ + ((⟪y - θ, θ₂Star⟫_ℝ : ℝ) : EReal)) := by
          rw [add_assoc, ← add_assoc (wBeta β θ),
            add_comm (wBeta β θ) ((⟪y - θ, θ₁Star⟫_ℝ : ℝ) : EReal), add_assoc, add_assoc]
      _ ≤ vAlpha hL α y + wBeta β y := add_le_add hineq₁ hineq₂

/-- **Step 2, Claim #1 (`\eqref{claim5-01}`--`\eqref{claim5-07}`)**: if `u : VSpace L`,
`varpi(x) ∈ Sgn(∂_x u(x))` a.e., and `flux = α varpi + β ∂_x u ∈ V0Space L`, then
`∂_x u = ρ_{(α,β)}^*(flux)` admits a zero-trace Sobolev representative `du ∈ V0Space L` and `u`
admits a second-order Sobolev representative `w : H2Space L` with `lowerOrder 1 w = u`. -/
theorem claim1_h2_regularity {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (u : VSpace L) (varpi : ℝ → ℝ)
    (hvarpi_sgn : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), varpi x ∈ sgnSet (TauCeti.W1p.gradient u x))
    (flux : VSpace L) (hflux_v0 : flux ∈ V0Space L)
    (hflux_val : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value flux x =
        TauCeti.W1p.value α x * varpi x + TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) :
    ∃ (du : VSpace L) (w : H2Space L),
      du ∈ V0Space L ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value du x = TauCeti.W1p.gradient u x) ∧
      TauCeti.Wkp.value 2 w = TauCeti.W1p.value u ∧
      TauCeti.Wkp.lowerOrder 1 w = u ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.Wkp.iteratedGradient 1 w x 1 = TauCeti.W1p.gradient du x) := by
  have hab : -L < L := neg_lt_self hL
  obtain ⟨βmin, hβmin_pos, hβmin⟩ := hcoeff.exists_beta_pos_min
  obtain ⟨_, _, hβmin_ae_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hflux_tr := (mem_v0Space_iff_bdryTrace_eq_zero hL flux).1 hflux_v0
  rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab flux, ← contRep_def hL] at hflux_tr
  have hflux_left : contRep hL flux ⟨-L, left_mem_Icc.2 hab.le⟩ = 0 :=
    (congrArg Prod.fst hflux_tr).trans Prod.fst_zero
  have hflux_right : contRep hL flux ⟨L, right_mem_Icc.2 hab.le⟩ = 0 :=
    (congrArg Prod.snd hflux_tr).trans Prod.snd_zero
  -- Positive parts `[flux - α]⁺` and `[-(flux + α)]⁺` lie in `V0Space L`
  let fSub : VSpace L := flux - α
  let pPos : VSpace L := posPartVSpace fSub
  have hfSub_rep : ∀ y : Icc (-L) L, contRep hL fSub y = contRep hL flux y - contRep hL α y := by
    intro y
    have h : contRep hL fSub = contRep hL flux - contRep hL α := by
      dsimp only [fSub]
      exact map_sub (TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL)) flux α
    exact congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g y) h
  have hpPos_v0 : pPos ∈ V0Space L :=
    posPartVSpace_mem_v0Space hL
      (by rw [hfSub_rep, hflux_left, zero_sub, neg_nonpos]; exact hcoeff.alpha_nonneg _)
      (by rw [hfSub_rep, hflux_right, zero_sub, neg_nonpos]; exact hcoeff.alpha_nonneg _)
  let fNeg : VSpace L := -(flux + α)
  let pNeg : VSpace L := posPartVSpace fNeg
  have hfNeg_rep : ∀ y : Icc (-L) L,
      contRep hL fNeg y = -(contRep hL flux y + contRep hL α y) := by
    intro y
    have h : contRep hL fNeg = -(contRep hL flux + contRep hL α) := by
      dsimp only [fNeg]
      exact (map_neg (TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL)) (flux + α)).trans
        (congrArg Neg.neg
          (map_add (TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL)) flux α))
    exact congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g y) h
  have hpNeg_v0 : pNeg ∈ V0Space L :=
    posPartVSpace_mem_v0Space hL
      (by rw [hfNeg_rep, hflux_left, zero_add, neg_nonpos]; exact hcoeff.alpha_nonneg _)
      (by rw [hfNeg_rep, hflux_right, zero_add, neg_nonpos]; exact hcoeff.alpha_nonneg _)
  let num : VSpace L := pPos - pNeg
  have hnum_v0 : num ∈ V0Space L := Submodule.sub_mem _ hpPos_v0 hpNeg_v0
  obtain ⟨du, hdu_val, _, _, hdu_v0⟩ :=
    exists_div_vSpace_of_pos hL num β hβmin_pos hβmin
  have hdu_mem_v0 : du ∈ V0Space L := hdu_v0 hnum_v0
  have hnum_ae : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value num x =
        max (TauCeti.W1p.value flux x - TauCeti.W1p.value α x) 0 -
        max (-(TauCeti.W1p.value flux x + TauCeti.W1p.value α x)) 0 := by
    have hnum_sub : (TauCeti.W1p.value num : HSpace L) =
        (TauCeti.W1p.value pPos : HSpace L) - (TauCeti.W1p.value pNeg : HSpace L) := by
      dsimp only [num]
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    have hfSub_ae : (TauCeti.W1p.value fSub : HSpace L) =
        (TauCeti.W1p.value flux : HSpace L) - (TauCeti.W1p.value α : HSpace L) := by
      dsimp only [fSub]
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    have hfNeg_ae : (TauCeti.W1p.value fNeg : HSpace L) =
        -((TauCeti.W1p.value flux : HSpace L) + (TauCeti.W1p.value α : HSpace L)) := by
      dsimp only [fNeg]
      rw [← TauCeti.W1p.valueL_apply, map_neg, map_add, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
    filter_upwards
      [Lp.coeFn_sub (TauCeti.W1p.value pPos : HSpace L) (TauCeti.W1p.value pNeg : HSpace L),
      value_posPartVSpace_ae fSub, value_posPartVSpace_ae fNeg,
      Lp.coeFn_sub (TauCeti.W1p.value flux : HSpace L) (TauCeti.W1p.value α : HSpace L),
      Lp.coeFn_neg ((TauCeti.W1p.value flux : HSpace L) + (TauCeti.W1p.value α : HSpace L)),
      Lp.coeFn_add (TauCeti.W1p.value flux : HSpace L) (TauCeti.W1p.value α : HSpace L)]
      with x hsub hpos hneg hfsub hfneg hfadd
    have h1 : TauCeti.W1p.value num x = TauCeti.W1p.value pPos x - TauCeti.W1p.value pNeg x := by
      rw [hnum_sub, hsub]; rfl
    have h2 : TauCeti.W1p.value fSub x = TauCeti.W1p.value flux x - TauCeti.W1p.value α x := by
      rw [hfSub_ae, hfsub]; rfl
    have h3 : TauCeti.W1p.value fNeg x = -(TauCeti.W1p.value flux x + TauCeti.W1p.value α x) := by
      rw [hfNeg_ae, hfneg, Pi.neg_apply, hfadd]; rfl
    rw [h1, hpos, hneg, h2, h3]
  have hdu_eq_grad : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value du x = TauCeti.W1p.gradient u x := by
    filter_upwards [hdu_val, hnum_ae, hcoeff.ae_alpha_nonneg, hβ_ae, hvarpi_sgn, hflux_val]
      with x hdux hnumx hxα hxβ hsgn hfx
    have hβ_pos : 0 < TauCeti.W1p.value β x := lt_of_lt_of_le hβmin_ae_pos hxβ.1
    have hmem_rho : TauCeti.W1p.value flux x ∈
        rhoMap (TauCeti.W1p.value α x) (TauCeti.W1p.value β x) (TauCeti.W1p.gradient u x) :=
      ⟨varpi x, hsgn, hfx⟩
    have hinv := rhoInv_eq_of_mem_rhoMap hxα hβ_pos hmem_rho
    rw [hdux, hnumx, ← rhoInv_def, hinv]
  have hd₁ : TauCeti.HasWeakLineDerivOn volume (omegaInterval L)
      (TauCeti.W1p.value u : ℝ → ℝ) (TauCeti.W1p.gradient u : ℝ → ℝ) 1 :=
    hasWeakLineDerivOn_vSpace u
  have hd₂ : TauCeti.HasWeakLineDerivOn volume (omegaInterval L)
      (TauCeti.W1p.gradient u : ℝ → ℝ) (TauCeti.W1p.gradient du : ℝ → ℝ) 1 :=
    (hasWeakLineDerivOn_vSpace du).congr_ae hdu_eq_grad
  obtain ⟨w, hw_val, hw_grad, hw_grad2⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
      (Lp.memLp (TauCeti.W1p.value u))
      (Lp.memLp (TauCeti.W1p.gradient u))
      (Lp.memLp (TauCeti.W1p.gradient du))
      hd₁ hd₂
  have hw_val_lp : TauCeti.Wkp.value 2 w = TauCeti.W1p.value u := Lp.ext hw_val
  have hw_low_val : TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 w) = TauCeti.W1p.value u := by
    rw [← TauCeti.Wkp.value_one (TauCeti.Wkp.lowerOrder 1 w),
      ← TauCeti.Wkp.value_succ 1 w, hw_val_lp]
  have hw_low_eq : TauCeti.Wkp.lowerOrder 1 w = u := w1p_value_injective hw_low_val
  exact ⟨du, w, hdu_mem_v0, hdu_eq_grad, hw_val_lp, hw_low_eq, hw_grad2⟩

/-- **Step 2, Claim #2**: `β ∂_x θ ∈ H¹₀(-L, L)` and `-∂_x(β ∂_x θ) ∈ ∂W_β(θ)` in `H`. -/
theorem claim2_mem_subdifferential_wBeta {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (u du : VSpace L) (hdu_v0 : du ∈ V0Space L)
    (hdu_eq_grad : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value du x = TauCeti.W1p.gradient u x) :
    ∃ bFlux : VSpace L,
      bFlux ∈ V0Space L ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value bFlux x = TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) ∧
      (-(TauCeti.W1p.gradient bFlux : HSpace L)) ∈
        TauCeti.subdifferential (innerₗ (HSpace L)) (wBeta β) (TauCeti.W1p.value u) := by
  obtain ⟨bFlux, hb_val, _, _, hb_v0⟩ := exists_mul_vSpace hL β du
  have hb_v0' : bFlux ∈ V0Space L := hb_v0 (Or.inr hdu_v0)
  have hb_ae : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value bFlux x = TauCeti.W1p.value β x * TauCeti.W1p.gradient u x := by
    filter_upwards [hb_val, hdu_eq_grad] with x hx1 hx2
    rw [hx1, hx2]
  have hsub : (-(TauCeti.W1p.gradient bFlux : HSpace L)) ∈
      TauCeti.subdifferential (innerₗ (HSpace L)) (wBeta β) (TauCeti.W1p.value u) := by
    refine (mem_subdifferential_wBeta_iff hcoeff _ _).2 ⟨u, bFlux, rfl, hb_v0', hb_ae, ?_⟩
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient bFlux : HSpace L)] with x hx
    exact hx
  exact ⟨bFlux, hb_v0', hb_ae, hsub⟩

/-- **Step 2, Claim #3 (`\eqref{claim5-11}`--`\eqref{claim5-14}`)**:
`α ϖ^* ∈ H¹₀(-L, L)` and `-∂_x(α ϖ^*) ∈ ∂V_α(θ)` in `H`. -/
theorem claim3_mem_subdifferential_vAlpha {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (u : VSpace L) (varpi : ℝ → ℝ)
    (hvarpi_sgn : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), varpi x ∈ sgnSet (TauCeti.W1p.gradient u x))
    (flux bFlux : VSpace L) (hflux_v0 : flux ∈ V0Space L) (hb_v0 : bFlux ∈ V0Space L)
    (hflux_val : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value flux x =
        TauCeti.W1p.value α x * varpi x + TauCeti.W1p.value β x * TauCeti.W1p.gradient u x)
    (hb_val : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value bFlux x = TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) :
    ∃ aFlux : VSpace L,
      aFlux ∈ V0Space L ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value aFlux x = TauCeti.W1p.value α x * varpi x) ∧
      (-(TauCeti.W1p.gradient aFlux : HSpace L)) ∈
        TauCeti.subdifferential (innerₗ (HSpace L)) (vAlpha hL α) (TauCeti.W1p.value u) := by
  let aFlux : VSpace L := flux - bFlux
  have ha_v0 : aFlux ∈ V0Space L := Submodule.sub_mem _ hflux_v0 hb_v0
  have ha_sub_ae : (TauCeti.W1p.value aFlux : HSpace L) =
      (TauCeti.W1p.value flux : HSpace L) - (TauCeti.W1p.value bFlux : HSpace L) := by
    dsimp only [aFlux]
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  have ha_val : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value aFlux x = TauCeti.W1p.value α x * varpi x := by
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value flux : HSpace L)
        (TauCeti.W1p.value bFlux : HSpace L),
      hflux_val, hb_val] with x hsub hf hb
    have h1 : TauCeti.W1p.value aFlux x =
        TauCeti.W1p.value flux x - TauCeti.W1p.value bFlux x := by
      rw [ha_sub_ae, hsub]; rfl
    rw [h1, hf, hb]
    ring
  obtain ⟨αmax, _, hα_ae⟩ := hcoeff.exists_ae_alpha_bounds
  let θ : HSpace L := TauCeti.W1p.value u
  let aStar : HSpace L := -(TauCeti.W1p.gradient aFlux : HSpace L)
  have hsub : aStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (vAlpha hL α) θ := by
    refine (TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).2
      ⟨vAlpha_ne_bot hcoeff θ, ?_, fun z ↦ ?_⟩
    · dsimp only [θ]
      rw [vAlpha_eq_vTilde_of_vSpace hcoeff u]
      exact EReal.coe_ne_top _
    by_cases hz : vAlpha hL α z = ⊤
    · rw [hz]
      exact le_top
    obtain ⟨ϑ, hϑ_lim, hϑ_vt⟩ := exists_vSpace_tendsto_vTilde hcoeff hz
    have hineq_i : ∀ i : ℕ,
        let vϑ : HSpace L := TauCeti.W1p.value (ϑ i)
        vTilde α (toW11Space u) + ⟪vϑ - θ, aStar⟫_ℝ ≤
          vTilde α (toW11Space (ϑ i)) := by
      intro i
      dsimp only
      let vϑ : HSpace L := TauCeti.W1p.value (ϑ i)
      rw [inner_hSpace_eq_integral, vTilde_toW11Space, vTilde_toW11Space]
      have hibp_ϑ := integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL (ϑ i) ha_v0
      have hibp_u := integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL u ha_v0
      have hint_ϑ_ga : Integrable (fun x ↦
          TauCeti.W1p.value (ϑ i) x * TauCeti.W1p.gradient aFlux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.value (ϑ i))).integrable_mul (Lp.memLp (TauCeti.W1p.gradient aFlux))
      have hint_u_ga : Integrable (fun x ↦
          TauCeti.W1p.value u x * TauCeti.W1p.gradient aFlux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.value u)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient aFlux))
      have h1 : ∫ x in Ioo (-L) L, (vϑ - θ) x * aStar x =
          -(∫ x in Ioo (-L) L, TauCeti.W1p.value (ϑ i) x * TauCeti.W1p.gradient aFlux x) +
          (∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient aFlux x) := by
        rw [neg_add_eq_sub, ← integral_sub hint_u_ga hint_ϑ_ga]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub vϑ θ,
          Lp.coeFn_neg (TauCeti.W1p.gradient aFlux : HSpace L)] with x hsub hneg
        have ha_x : aStar x = -TauCeti.W1p.gradient aFlux x := hneg
        have hvϑ_x : vϑ x = TauCeti.W1p.value (ϑ i) x := rfl
        have hθ_x : θ x = TauCeti.W1p.value u x := rfl
        rw [hsub, Pi.sub_apply, hvϑ_x, hθ_x, ha_x]
        ring
      have hint_gϑ_va : Integrable (fun x ↦
          TauCeti.W1p.gradient (ϑ i) x * TauCeti.W1p.value aFlux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient (ϑ i))).integrable_mul (Lp.memLp (TauCeti.W1p.value aFlux))
      have hint_gu_va : Integrable (fun x ↦
          TauCeti.W1p.gradient u x * TauCeti.W1p.value aFlux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient u)).integrable_mul (Lp.memLp (TauCeti.W1p.value aFlux))
      have hpair_eq : ∫ x in Ioo (-L) L, (vϑ - θ) x * aStar x =
          ∫ x in Ioo (-L) L,
            TauCeti.W1p.value α x * varpi x *
              (TauCeti.W1p.gradient (ϑ i) x - TauCeti.W1p.gradient u x) := by
        rw [h1, hibp_ϑ, hibp_u, neg_neg, ← sub_eq_add_neg, ← integral_sub hint_gϑ_va hint_gu_va]
        refine integral_congr_ae ?_
        filter_upwards [ha_val] with x hax
        rw [hax]; ring
      rw [hpair_eq]
      have hint_u_abs : Integrable (fun x ↦
          TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x|)
          (volume.restrict (Ioo (-L) L)) :=
        (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) αmax
          (by filter_upwards [hα_ae] with x hx; exact (abs_of_nonneg hx.1).le.trans hx.2)
          (Lp.memLp (TauCeti.W1p.gradient u)).norm).integrable (by norm_num)
      have hint_ϑ_abs : Integrable (fun x ↦
          TauCeti.W1p.value α x * |TauCeti.W1p.gradient (ϑ i) x|)
          (volume.restrict (Ioo (-L) L)) :=
        (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) αmax
          (by filter_upwards [hα_ae] with x hx; exact (abs_of_nonneg hx.1).le.trans hx.2)
          (Lp.memLp (TauCeti.W1p.gradient (ϑ i))).norm).integrable (by norm_num)
      have hint_pair : Integrable (fun x ↦
          TauCeti.W1p.value α x * varpi x *
            (TauCeti.W1p.gradient (ϑ i) x - TauCeti.W1p.gradient u x))
          (volume.restrict (Ioo (-L) L)) :=
        (hint_gϑ_va.sub hint_gu_va).congr (by
          filter_upwards [ha_val] with x hax
          rw [Pi.sub_apply, hax]; ring)
      rw [← integral_add hint_u_abs hint_pair]
      refine integral_mono_ae (hint_u_abs.add hint_pair) hint_ϑ_abs ?_
      filter_upwards [hα_ae, hvarpi_sgn] with x hxα hsgn
      have hsgn_le := mul_le_mul_of_nonneg_left
        (abs_add_mul_sub_le_of_mem_sgnSet hsgn (TauCeti.W1p.gradient (ϑ i) x)) hxα.1
      linarith
    have hinner_lim : Tendsto
        (fun i ↦
          let vϑ : HSpace L := TauCeti.W1p.value (ϑ i)
          vTilde α (toW11Space u) + ⟪vϑ - θ, aStar⟫_ℝ)
        atTop (𝓝 (vTilde α (toW11Space u) + ⟪z - θ, aStar⟫_ℝ)) := by
      refine tendsto_const_nhds.add ?_
      let w : ℕ → HSpace L := fun i ↦ TauCeti.W1p.value (ϑ i)
      have hw_lim : Tendsto w atTop (𝓝 z) := hϑ_lim
      have h1 : Tendsto (fun i ↦ ⟪aStar, w i - θ⟫_ℝ) atTop (𝓝 ⟪aStar, z - θ⟫_ℝ) :=
        ((InnerProductSpace.toDual ℝ (HSpace L) aStar).continuous.tendsto (z - θ)).comp
          (hw_lim.sub tendsto_const_nhds)
      have h2 : (fun i ↦ ⟪aStar, w i - θ⟫_ℝ) = (fun i ↦ ⟪w i - θ, aStar⟫_ℝ) :=
        funext fun i ↦ real_inner_comm (w i - θ) aStar
      have h3 : ⟪aStar, z - θ⟫_ℝ = ⟪z - θ, aStar⟫_ℝ := real_inner_comm (z - θ) aStar
      rw [h2, h3] at h1
      exact h1
    have hreal_le : vTilde α (toW11Space u) + ⟪z - θ, aStar⟫_ℝ ≤ (vAlpha hL α z).toReal :=
      le_of_tendsto_of_tendsto' hinner_lim hϑ_vt hineq_i
    dsimp only [θ]
    rw [vAlpha_eq_vTilde_of_vSpace hcoeff u, innerₗ_apply_apply, ← EReal.coe_add,
      ← EReal.coe_toReal hz (vAlpha_ne_bot hcoeff z), EReal.coe_le_coe_iff]
    exact hreal_le
  exact ⟨aFlux, ha_v0, ha_val, hsub⟩

/-- **Step 2, Claim #4**: `θ^* = -∂_x(α ϖ^*) + (-∂_x(β ∂_x θ)) ∈ ∂V_α(θ) + ∂W_β(θ)` in `H`. -/
theorem claim4_subdifferential_sum {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {θ θStar : HSpace L}
    (hsub : θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiAlphaBeta hL α β) θ) :
    θStar ∈ MonotoneOperator.opAdd
      (TauCeti.subdifferential (innerₗ (HSpace L)) (vAlpha hL α))
      (TauCeti.subdifferential (innerₗ (HSpace L)) (wBeta β)) θ := by
  have hop : θStar ∈ opA0 α β θ := by
    rw [opA0_eq_subdifferential_phiAlphaBeta hcoeff]
    exact hsub
  obtain ⟨u, varpi, flux, hu_val, _, hvarpi_sgn, hflux_v0, hflux_val, hθStar⟩ := hop
  obtain ⟨du, _, hdu_v0, hdu_eq_grad, _, _, _⟩ :=
    claim1_h2_regularity hcoeff u varpi hvarpi_sgn flux hflux_v0 hflux_val
  obtain ⟨bFlux, hb_v0, hb_val, hsub_w⟩ :=
    claim2_mem_subdifferential_wBeta hcoeff u du hdu_v0 hdu_eq_grad
  obtain ⟨aFlux, _, ha_val, hsub_v⟩ :=
    claim3_mem_subdifferential_vAlpha hcoeff u varpi hvarpi_sgn flux bFlux hflux_v0 hb_v0
      hflux_val hb_val
  have hflux_eq : flux = aFlux + bFlux := by
    refine w1p_value_injective (Lp.ext ?_)
    have hadd_ae : (TauCeti.W1p.value (aFlux + bFlux) : HSpace L) =
        (TauCeti.W1p.value aFlux : HSpace L) + (TauCeti.W1p.value bFlux : HSpace L) := by
      rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    filter_upwards [hflux_val, ha_val, hb_val,
      Lp.coeFn_add (TauCeti.W1p.value aFlux : HSpace L) (TauCeti.W1p.value bFlux : HSpace L)]
      with x hf ha hb hadd
    have h1 : TauCeti.W1p.value (aFlux + bFlux) x =
        TauCeti.W1p.value aFlux x + TauCeti.W1p.value bFlux x := by
      rw [hadd_ae, hadd]; rfl
    rw [hf, h1, ha, hb]
  let ga : HSpace L := -(TauCeti.W1p.gradient aFlux : HSpace L)
  let gb : HSpace L := -(TauCeti.W1p.gradient bFlux : HSpace L)
  have hθStar_eq : θStar = ga + gb := by
    refine Lp.ext ?_
    have hgrad_add : (TauCeti.W1p.gradient (aFlux + bFlux) : HSpace L) =
        (TauCeti.W1p.gradient aFlux : HSpace L) + (TauCeti.W1p.gradient bFlux : HSpace L) := by
      rw [← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
    filter_upwards [hθStar,
      Lp.coeFn_neg (TauCeti.W1p.gradient aFlux : HSpace L),
      Lp.coeFn_neg (TauCeti.W1p.gradient bFlux : HSpace L),
      Lp.coeFn_add (TauCeti.W1p.gradient aFlux : HSpace L)
        (TauCeti.W1p.gradient bFlux : HSpace L),
      Lp.coeFn_add ga gb] with x hθ hna hnb hadd hadd_neg
    have h1 : TauCeti.W1p.gradient (aFlux + bFlux) x =
        TauCeti.W1p.gradient aFlux x + TauCeti.W1p.gradient bFlux x := by
      rw [hgrad_add, hadd]; rfl
    have hga : ga x = -TauCeti.W1p.gradient aFlux x := hna
    have hgb : gb x = -TauCeti.W1p.gradient bFlux x := hnb
    rw [hθ, hflux_eq, h1, hadd_neg, Pi.add_apply, hga, hgb]
    ring
  have hu_val' : (TauCeti.W1p.value u : HSpace L) = θ := hu_val
  have hsub_v' : ga ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (vAlpha hL α) θ := by
    rw [← hu_val']
    exact hsub_v
  have hsub_w' : gb ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (wBeta β) θ := by
    rw [← hu_val']
    exact hsub_w
  exact ⟨ga, hsub_v', gb, hsub_w', hθStar_eq.symm⟩

end StepTwoClaims

/-! ### Main Theorem (`\eqref{target}`), `H²`-Regularity (`\eqref{elp01}`), and Instantiation -/

section MainResults

/-- **Main Theorem (`\eqref{target}`, Decomposition of the Subdifferential)**:
under `CoeffHypothesis hL α β` (`0 ≤ α ∈ H¹(-L, L)` and `min β > 0` with `β ∈ H¹(-L, L)`),
the subdifferential `∂Φ_{α,β}` on `H = L²(-L, L)` decomposes as the pointwise Minkowski sum
`∂Φ_{α,β} = ∂V_α + ∂W_β` in `H × H`. -/
theorem main_theorem_subdifferential_decomposition {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    TauCeti.subdifferential (innerₗ (HSpace L)) (phiAlphaBeta hL α β) =
      MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ (HSpace L)) (vAlpha hL α))
        (TauCeti.subdifferential (innerₗ (HSpace L)) (wBeta β)) := by
  ext θ θStar
  exact ⟨fun h ↦ claim4_subdifferential_sum hcoeff h,
    fun h ↦ subdifferential_vAlpha_add_wBeta_subset hcoeff θ θStar h⟩

/-- **`H²`-Regularity of the Nonhomogeneous Quasilinear Elliptic Equation (`\eqref{elp01}`)**:
if `[θ, θ*] ∈ ∂Φ_{α,β}` (equivalently `θ* ∈ ∂V_α(θ) + ∂W_β(θ)`), then `θ` admits a representative
`w ∈ H²(-L, L)` satisfying the zero-Neumann boundary condition `∂_x w ∈ H¹₀(-L, L)`, together with
`ϖ* ∈ L^∞(-L, L)` satisfying `ϖ* ∈ Sgn(∂_x w)` a.e. and `flux := α ϖ* + β ∂_x w ∈ H¹₀(-L, L)` with
`-∂_x flux = θ*` in `H = L²(-L, L)`. -/
theorem elliptic_h2_regularity {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {θ θStar : HSpace L}
    (hsub : θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiAlphaBeta hL α β) θ) :
    ∃ (w : H2Space L) (du : VSpace L) (varpi : ℝ → ℝ) (flux : VSpace L),
      TauCeti.Wkp.value 2 w = θ ∧
      du ∈ V0Space L ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value du x = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x) ∧
      AEStronglyMeasurable varpi (volume.restrict (Ioo (-L) L)) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        varpi x ∈ sgnSet (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x)) ∧
      flux ∈ V0Space L ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value flux x =
          TauCeti.W1p.value α x * varpi x +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        θStar x = -TauCeti.W1p.gradient flux x) := by
  have hop : θStar ∈ opA0 α β θ := by
    rw [opA0_eq_subdifferential_phiAlphaBeta hcoeff]
    exact hsub
  obtain ⟨u, varpi, flux, hu_val, hvarpi_meas, hvarpi_sgn, hflux_v0, hflux_val, hθStar⟩ := hop
  obtain ⟨du, w, hdu_v0, hdu_eq_grad, hw_val, hw_low_eq, _⟩ :=
    claim1_h2_regularity hcoeff u varpi hvarpi_sgn flux hflux_v0 hflux_val
  refine ⟨w, du, varpi, flux, hw_val.trans hu_val, hdu_v0, ?_, hvarpi_meas, ?_, hflux_v0,
    ?_, hθStar⟩
  · rw [hw_low_eq]; exact hdu_eq_grad
  · rw [hw_low_eq]; exact hvarpi_sgn
  · rw [hw_low_eq]; exact hflux_val

/-- **Intended-domain instantiation**: on `Ω = (-1, 1)` with the nonconstant smooth coefficients
`α(x) = 1 + x²` and `β(x) = 2 + x` from `exists_nontrivial_coeffHypothesis`,
`∂Φ_{α,β} = ∂V_α + ∂W_β` holds and `(0, 0)` is a non-vacuous element of both sides. -/
theorem main_theorem_nontrivial_instantiation :
    ∃ (α β : VSpace 1) (_hcoeff : CoeffHypothesis zero_lt_one α β),
      TauCeti.subdifferential (innerₗ (HSpace 1)) (phiAlphaBeta zero_lt_one α β) =
        MonotoneOperator.opAdd
          (TauCeti.subdifferential (innerₗ (HSpace 1)) (vAlpha zero_lt_one α))
          (TauCeti.subdifferential (innerₗ (HSpace 1)) (wBeta β)) ∧
      (0 : HSpace 1) ∈ MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ (HSpace 1)) (vAlpha zero_lt_one α))
        (TauCeti.subdifferential (innerₗ (HSpace 1)) (wBeta β)) (0 : HSpace 1) := by
  obtain ⟨α, β, hcoeff, _, _⟩ := exists_nontrivial_coeffHypothesis
  have hsub0 : (0 : HSpace 1) ∈
      TauCeti.subdifferential (innerₗ (HSpace 1)) (phiAlphaBeta zero_lt_one α β)
        (0 : HSpace 1) := by
    refine (TauCeti.mem_subdifferential_iff (innerₗ (HSpace 1))).2
      ⟨phiAlphaBeta_ne_bot hcoeff 0, by rw [phiAlphaBeta_zero hcoeff]; exact EReal.coe_ne_top 0,
        fun y ↦ ?_⟩
    rw [phiAlphaBeta_zero hcoeff, innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_add]
    exact phiAlphaBeta_nonneg hcoeff y
  have hdecomp := main_theorem_subdifferential_decomposition hcoeff
  refine ⟨α, β, hcoeff, hdecomp, ?_⟩
  rw [← hdecomp]
  exact hsub0

end MainResults

end Papers.arxiv_2104_10417

end
