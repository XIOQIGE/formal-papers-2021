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

public import Papers.arxiv_2104_10417.SubdifferentialWBeta
public import Papers.arxiv_2104_10417.VAlphaRelaxation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularized Subdifferentials and First Inclusion of Step 1

This module establishes the regularized coincidence and subdifferential characterizations from
Section 2 (`Remarks \ref{Rem.Phi_eps}` and `\ref{lem.op.ap}`) and the first half of Step 1
(`\mathcal{A}^0 \subset \partial \Phi_{\alpha,\beta}`, `\eqref{claim3-01}`) of Shodai Kubota,
*Subdifferential decomposition of 1D-regularized total variation with nonhomogeneous coefficients*
(`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.phiEps_zero_eq_phiAlphaBeta`: coincidence `Φ_{α,β}^0 = Φ_{α,β}`
  (`Remark \ref{Rem.Phi_eps}`).
* `Papers.arxiv_2104_10417.opAEpsGraph_iff_mem_subdifferential_phiEps`: coincidence
  `\mathcal{A}^ε = ∂Φ_{α,β}^ε` for `ε > 0` (`Remark \ref{lem.op.ap}`).
* `Papers.arxiv_2104_10417.opA0_subset_subdifferential_phiAlphaBeta`: the inclusion
  `\mathcal{A}^0 \subset \partial Φ_{α,β}` in `H × H` (`\eqref{claim3-01}`).

## Source correspondence

* `main.tex`:
  * `Remark \ref{Rem.Phi_eps}`: `phiEps_zero_eq_phiAlphaBeta`.
  * `Remark \ref{lem.op.ap}`: `opAEpsGraph_iff_mem_subdifferential_phiEps`.
  * Section 4 (`\eqref{claim3-01}`): `opA0_subset_subdifferential_phiAlphaBeta`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Coincidence `Φ_{α,β}^0 = Φ_{α,β}` and `𝒜^ε = ∂Φ_{α,β}^ε` (`Remarks \ref{Rem.Phi_eps}`,
`\ref{lem.op.ap}`) -/

section PhiEpsProperties

/-- **Coincidence at `ε = 0` (`Remark \ref{Rem.Phi_eps}`)**: `Φ_{α,β}^0 = Φ_{α,β}` on `H`. -/
theorem phiEps_zero_eq_phiAlphaBeta {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ : HSpace L) :
    phiEps α β 0 θ = phiAlphaBeta hL α β θ := by
  by_cases h : ∃ u : VSpace L, TauCeti.W1p.value u = θ
  · obtain ⟨u, hu_val⟩ := h
    rw [phiEps_eq_of_value_eq α β 0 hu_val, phiAlphaBeta_def, ← hu_val,
      vAlpha_eq_vTilde_of_vSpace hcoeff u, wBeta_eq_of_value_eq β rfl, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, vTilde_toW11Space]
    have hint_eq : (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * fEps 0 (TauCeti.W1p.gradient u x)) =
        ∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x| := by
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [fEps_zero]
    congr 1
  · rw [phiEps_eq_top_of_not_exists α β 0 h, phiAlphaBeta_def, wBeta_eq_top_of_not_exists β h,
      EReal.add_top_of_ne_bot (vAlpha_ne_bot hcoeff θ)]

private lemma coeff_bounds_and_fEps_regularity {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℝ} (hε : 0 < ε) :
    ∃ (αmax βmin βmax : ℝ),
      0 < βmin ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        0 ≤ TauCeti.W1p.value α x ∧ TauCeti.W1p.value α x ≤ αmax) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        βmin ≤ TauCeti.W1p.value β x ∧ TauCeti.W1p.value β x ≤ βmax) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax) ∧
      Continuous (fEps ε) ∧
      Measurable (fEpsDeriv ε) := by
  obtain ⟨αmax, _, hα_ae⟩ := hcoeff.exists_ae_alpha_bounds
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hcont_fEps : Continuous (fEps ε) := by
    have h1 : fEps ε = fun y ↦ Real.sqrt (ε ^ 2 + y ^ 2) := funext fun y ↦ fEps_def ε y
    rw [h1]
    exact (continuous_const.add (continuous_id.pow 2)).sqrt
  have hcont_d : Continuous (fEpsDeriv ε) := by
    have h1 : fEpsDeriv ε = fun y ↦ y / Real.sqrt (ε ^ 2 + y ^ 2) :=
      funext fun y ↦ fEpsDeriv_def ε y
    rw [h1]
    exact continuous_id.div (continuous_const.add (continuous_id.pow 2)).sqrt
      (fun s ↦ (Real.sqrt_pos.2 (by positivity)).ne')
  exact ⟨αmax, βmin, βmax, hβmin_pos, hα_ae, hβ_ae, hβ_abs, hcont_fEps, hcont_d.measurable⟩

private lemma mem_subdifferential_phiEps_of_opAEpsGraph {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℝ} (hε : 0 < ε) (θ θStar : HSpace L)
    (hmem : opAEpsGraph α β ε θ θStar) :
    θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiEps α β ε) θ := by
  obtain ⟨αmax, βmin, βmax, hβmin_pos, hα_ae, hβ_ae, hβ_abs, hcont_fEps, hmeas_fEpsDeriv⟩ :=
    coeff_bounds_and_fEps_regularity hcoeff hε
  obtain ⟨u, flux, hu_val, hflux_v0, hflux_val, hθStar⟩ := hmem
  refine (TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).2
    ⟨phiEps_ne_bot hcoeff ε _, ?_, fun y ↦ ?_⟩
  · rw [phiEps_eq_of_value_eq α β ε hu_val]; exact EReal.coe_ne_top _
  by_cases hy : ∃ v : VSpace L, TauCeti.W1p.value v = y
  · obtain ⟨v, hv_val⟩ := hy
    rw [phiEps_eq_of_value_eq α β ε hu_val, phiEps_eq_of_value_eq α β ε hv_val, innerₗ_apply_apply,
      ← EReal.coe_add, EReal.coe_le_coe_iff, inner_hSpace_eq_integral]
    have hibp_v :=
      integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL v hflux_v0
    have hibp_u :=
      integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL u hflux_v0
    have hpair_eq : ∫ x in Ioo (-L) L, (y - θ) x * θStar x =
        ∫ x in Ioo (-L) L,
          (TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
            (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) := by
      have hint_v_gf : Integrable (fun x ↦
          TauCeti.W1p.value v x * TauCeti.W1p.gradient flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.value v)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient flux))
      have hint_u_gf : Integrable (fun x ↦
          TauCeti.W1p.value u x * TauCeti.W1p.gradient flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.value u)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient flux))
      have h1 : ∫ x in Ioo (-L) L, (y - θ) x * θStar x =
          -(∫ x in Ioo (-L) L, TauCeti.W1p.value v x * TauCeti.W1p.gradient flux x) +
          (∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient flux x) := by
        rw [neg_add_eq_sub, ← integral_sub hint_u_gf hint_v_gf]
        refine integral_congr_ae ?_
        filter_upwards [hθStar, Lp.coeFn_sub y θ] with x hx hsub
        have hvx : (y : ℝ → ℝ) x = (TauCeti.W1p.value v : ℝ → ℝ) x := by
          rw [← hv_val]; rfl
        have hux : (θ : ℝ → ℝ) x = (TauCeti.W1p.value u : ℝ → ℝ) x := by
          rw [← hu_val]; rfl
        rw [hsub, Pi.sub_apply, hvx, hux, hx]
        ring
      rw [h1, hibp_v, hibp_u, neg_neg, ← sub_eq_add_neg]
      have hint_gv_vf : Integrable (fun x ↦
          TauCeti.W1p.gradient v x * TauCeti.W1p.value flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient v)).integrable_mul (Lp.memLp (TauCeti.W1p.value flux))
      have hint_gu_vf : Integrable (fun x ↦
          TauCeti.W1p.gradient u x * TauCeti.W1p.value flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient u)).integrable_mul (Lp.memLp (TauCeti.W1p.value flux))
      rw [← integral_sub hint_gv_vf hint_gu_vf]
      refine integral_congr_ae ?_
      filter_upwards [hflux_val] with x hfv
      rw [hfv]; ring
    rw [hpair_eq]
    have hgu_mem : MemLp (fun x ↦ TauCeti.W1p.gradient u x) 2 (volume.restrict (Ioo (-L) L)) :=
      Lp.memLp (TauCeti.W1p.gradient u)
    have hgv_mem : MemLp (fun x ↦ TauCeti.W1p.gradient v x) 2 (volume.restrict (Ioo (-L) L)) :=
      Lp.memLp (TauCeti.W1p.gradient v)
    have h1_u : Integrable (fun x ↦
        TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x))
        (volume.restrict (Ioo (-L) L)) := by
      have hgu_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖)
          (volume.restrict (Ioo (-L) L)) :=
        hgu_mem.norm.integrable (by norm_num)
      refine Integrable.mono'
        (hgu_norm.const_mul αmax |>.add (integrable_const (αmax * |ε|)))
        ((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
          (hcont_fEps.aestronglyMeasurable.comp_aemeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).aemeasurable)) ?_
      filter_upwards [hα_ae] with x hxα
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_of_nonneg (fEps_nonneg ε _)]
      have hfe := fEps_le_abs_add_abs ε (TauCeti.W1p.gradient u x)
      rw [Real.norm_eq_abs]
      nlinarith [hxα.1, hxα.2, abs_nonneg (TauCeti.W1p.gradient u x), abs_nonneg ε]
    have h2_u : Integrable (fun x ↦
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2))
        (volume.restrict (Ioo (-L) L)) :=
      (((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs hgu_mem).integrable_mul
        hgu_mem).const_mul (1 / 2)).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hint_fu : Integrable (fun x ↦
        TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x) +
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2))
        (volume.restrict (Ioo (-L) L)) := h1_u.add h2_u
    have h1_v : Integrable (fun x ↦
        TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient v x))
        (volume.restrict (Ioo (-L) L)) := by
      have hgv_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient v x‖)
          (volume.restrict (Ioo (-L) L)) :=
        hgv_mem.norm.integrable (by norm_num)
      refine Integrable.mono'
        (hgv_norm.const_mul αmax |>.add (integrable_const (αmax * |ε|)))
        ((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
          (hcont_fEps.aestronglyMeasurable.comp_aemeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v)).aemeasurable)) ?_
      filter_upwards [hα_ae] with x hxα
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_of_nonneg (fEps_nonneg ε _)]
      have hfe := fEps_le_abs_add_abs ε (TauCeti.W1p.gradient v x)
      rw [Real.norm_eq_abs]
      nlinarith [hxα.1, hxα.2, abs_nonneg (TauCeti.W1p.gradient v x), abs_nonneg ε]
    have h2_v : Integrable (fun x ↦
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2))
        (volume.restrict (Ioo (-L) L)) :=
      (((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs hgv_mem).integrable_mul
        hgv_mem).const_mul (1 / 2)).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hint_fv : Integrable (fun x ↦
        TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient v x) +
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2))
        (volume.restrict (Ioo (-L) L)) := h1_v.add h2_v
    have hint_pair : Integrable (fun x ↦
        (TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
          (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x))
        (volume.restrict (Ioo (-L) L)) := by
      have hm1 : AEStronglyMeasurable
          (fun x ↦ TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x))
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.aestronglyMeasurable _).mul
          (hmeas_fEpsDeriv.comp_aemeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).aemeasurable).aestronglyMeasurable
      have hm2 : MemLp (fun x ↦
          TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x)) 2
          (volume.restrict (Ioo (-L) L)) := by
        refine memLp_two_of_ae_abs_le hm1 αmax ?_
        filter_upwards [hα_ae] with x hxα
        rw [abs_mul, abs_of_nonneg hxα.1]
        exact (mul_le_of_le_one_right hxα.1 (abs_fEpsDeriv_le_one ε _)).trans hxα.2
      have hm3 : MemLp (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) 2
          (volume.restrict (Ioo (-L) L)) :=
        memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs hgu_mem
      have hdiff_grad : MemLp (fun x ↦ TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) 2
          (volume.restrict (Ioo (-L) L)) :=
        hgv_mem.sub hgu_mem
      exact (hm2.add hm3).integrable_mul hdiff_grad
    have hadd_u : (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x)) +
        (∫ x in Ioo (-L) L, (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2)) =
        ∫ x in Ioo (-L) L,
          (TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x) +
            (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2)) :=
      (integral_add h1_u h2_u).symm
    have hadd_v : ∫ x in Ioo (-L) L,
          (TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient v x) +
            (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2)) =
        (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient v x)) +
          ∫ x in Ioo (-L) L, (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2) :=
      integral_add h1_v h2_v
    rw [← MeasureTheory.integral_const_mul, hadd_u, ← integral_add hint_fu hint_pair]
    refine le_trans (integral_mono_ae (hint_fu.add hint_pair) hint_fv ?_) ?_
    · filter_upwards [hα_ae, hβ_ae] with x hxα hxβ
      have hconv := mul_le_mul_of_nonneg_left
        (fEps_add_deriv_mul_sub_le hε (TauCeti.W1p.gradient u x) (TauCeti.W1p.gradient v x))
        hxα.1
      have hβ0 : 0 ≤ TauCeti.W1p.value β x := le_trans hβmin_pos.le hxβ.1
      have hsq : 0 ≤ (1 / 2 : ℝ) * TauCeti.W1p.value β x *
          (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) ^ 2 := by positivity
      linarith
    · rw [hadd_v, MeasureTheory.integral_const_mul]
  · rw [phiEps_eq_top_of_not_exists α β ε hy]
    exact le_top

private lemma tendsto_fEps_diff_quot {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℝ} (hε : 0 < ε) (u φ : VSpace L) :
    Tendsto (fun n : ℕ ↦
      ∫ x in Ioo (-L) L,
        TauCeti.W1p.value α x *
          (TauCeti.W1p.gradient φ x *
            (2 * TauCeti.W1p.gradient u x + (1 / ((n : ℝ) + 1)) * TauCeti.W1p.gradient φ x) /
            (fEps ε (TauCeti.W1p.gradient u x + (1 / ((n : ℝ) + 1)) * TauCeti.W1p.gradient φ x) +
              fEps ε (TauCeti.W1p.gradient u x)))) atTop
      (𝓝 (∫ x in Ioo (-L) L,
        TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) *
          TauCeti.W1p.gradient φ x)) := by
  obtain ⟨αmax, _, _, _, hα_ae, _, _, hcont_fEps, _⟩ :=
    coeff_bounds_and_fEps_regularity hcoeff hε
  let tSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let F : ℕ → ℝ → ℝ := fun n x ↦
    TauCeti.W1p.value α x *
      (TauCeti.W1p.gradient φ x *
        (2 * TauCeti.W1p.gradient u x + tSeq n * TauCeti.W1p.gradient φ x) /
        (fEps ε (TauCeti.W1p.gradient u x + tSeq n * TauCeti.W1p.gradient φ x) +
          fEps ε (TauCeti.W1p.gradient u x)))
  let Flim : ℝ → ℝ := fun x ↦
    TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) *
      TauCeti.W1p.gradient φ x
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioo (-L) L)) := by
    intro n
    have hm_u := (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).aemeasurable
    have hm_φ := (Lp.aestronglyMeasurable (TauCeti.W1p.gradient φ)).aemeasurable
    refine (Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul ?_
    refine
      (hm_φ.mul ((hm_u.const_mul 2).add (hm_φ.const_mul (tSeq n)))).div ?_
        |>.aestronglyMeasurable
    exact (hcont_fEps.measurable.comp_aemeasurable
      (hm_u.add (hm_φ.const_mul (tSeq n)))).add
      (hcont_fEps.measurable.comp_aemeasurable hm_u)
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      ‖F n x‖ ≤ αmax * ‖TauCeti.W1p.gradient φ x‖ := by
    intro n
    filter_upwards [hα_ae] with x hxα
    dsimp only [F]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_div, abs_mul]
    set a := TauCeti.W1p.gradient u x
    set b := TauCeti.W1p.gradient φ x
    set t := tSeq n
    have hfe1 : 0 < fEps ε (a + t * b) := by
      rw [fEps_def]; exact Real.sqrt_pos.2 (by positivity)
    have hfe2 : 0 < fEps ε a := by
      rw [fEps_def]; exact Real.sqrt_pos.2 (by positivity)
    have hden_pos : 0 < fEps ε (a + t * b) + fEps ε a := by linarith
    rw [abs_of_pos hden_pos]
    have hnum_le : |2 * a + t * b| ≤ fEps ε (a + t * b) + fEps ε a := by
      have h2a : 2 * a + t * b = (a + t * b) + a := by ring
      rw [h2a]
      exact (abs_add_le _ _).trans (add_le_add (abs_le_fEps ε _) (abs_le_fEps ε _))
    have hquot_le : |2 * a + t * b| / (fEps ε (a + t * b) + fEps ε a) ≤ 1 :=
      (div_le_one hden_pos).2 hnum_le
    have hprod : |b| * |2 * a + t * b| / (fEps ε (a + t * b) + fEps ε a) ≤ |b| := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _) hquot_le
    exact mul_le_mul hxα.2 hprod (by positivity) (by linarith [hxα.1, hxα.2])
  have hF_lim : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      Tendsto (fun n ↦ F n x) atTop (𝓝 (Flim x)) := by
    filter_upwards with x
    dsimp only [F, Flim]
    set a := TauCeti.W1p.gradient u x
    set b := TauCeti.W1p.gradient φ x
    have ht_tendsto : Tendsto tSeq atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hnum : Tendsto (fun n ↦ b * (2 * a + tSeq n * b)) atTop (𝓝 (b * (2 * a + 0 * b))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (ht_tendsto.mul tendsto_const_nhds))
    have hden : Tendsto (fun n ↦ fEps ε (a + tSeq n * b) + fEps ε a) atTop
        (𝓝 (fEps ε (a + 0 * b) + fEps ε a)) :=
      (hcont_fEps.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (ht_tendsto.mul tendsto_const_nhds))).add tendsto_const_nhds
    have hfe_pos : 0 < fEps ε a := by
      rw [fEps_def]; exact Real.sqrt_pos.2 (by positivity)
    have hden_ne : fEps ε (a + 0 * b) + fEps ε a ≠ 0 := by
      simp only [zero_mul, add_zero]; linarith
    have hdiv := hnum.div hden hden_ne
    have hlim_eq : b * (2 * a + 0 * b) / (fEps ε (a + 0 * b) + fEps ε a) =
        fEpsDeriv ε a * b := by
      simp only [zero_mul, add_zero]
      have hsq_pos : 0 < √(ε ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
      rw [fEpsDeriv_def, fEps_def]
      field_simp [hsq_pos.ne']
      ring
    rw [hlim_eq] at hdiv
    have hmul := (tendsto_const_nhds (x := TauCeti.W1p.value α x)).mul hdiv
    simpa [mul_assoc] using hmul
  have hgφ_mem : MemLp (fun x ↦ TauCeti.W1p.gradient φ x) 2 (volume.restrict (Ioo (-L) L)) :=
    Lp.memLp (TauCeti.W1p.gradient φ)
  have hgφ_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient φ x‖)
      (volume.restrict (Ioo (-L) L)) :=
    hgφ_mem.norm.integrable (by norm_num)
  have hdom_int : Integrable (fun x ↦ αmax * ‖TauCeti.W1p.gradient φ x‖)
      (volume.restrict (Ioo (-L) L)) :=
    hgφ_norm.const_mul αmax
  exact MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x ↦ αmax * ‖TauCeti.W1p.gradient φ x‖) hF_meas hdom_int hF_bound hF_lim

private lemma phiEps_subdifferential_dir_le {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℝ} (hε : 0 < ε) (θ θStar : HSpace L)
    (hsub : θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiEps α β ε) θ)
    (u : VSpace L) (hu_val : TauCeti.W1p.value u = θ) (φ : VSpace L) :
    ⟪θStar, (TauCeti.W1p.value φ : HSpace L)⟫_ℝ ≤
      ∫ x in Ioo (-L) L,
        (TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
          TauCeti.W1p.gradient φ x := by
  obtain ⟨αmax, βmin, βmax, _, hα_ae, _, hβ_abs, hcont_fEps, hmeas_fEpsDeriv⟩ :=
    coeff_bounds_and_fEps_regularity hcoeff hε
  let vφ : HSpace L := TauCeti.W1p.value φ
  have hgrad_c : ∀ t : ℝ, (TauCeti.W1p.gradient (u + t • φ) : HSpace L) =
      (TauCeti.W1p.gradient u : HSpace L) + t • (TauCeti.W1p.gradient φ : HSpace L) := by
    intro t
    rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  have hint_fu : Integrable (fun x ↦
      TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x))
      (volume.restrict (Ioo (-L) L)) := by
    have hgu_mem : MemLp (fun x ↦ TauCeti.W1p.gradient u x) 2 (volume.restrict (Ioo (-L) L)) :=
      Lp.memLp (TauCeti.W1p.gradient u)
    have hgu_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖)
        (volume.restrict (Ioo (-L) L)) :=
      hgu_mem.norm.integrable (by norm_num)
    refine Integrable.mono'
      (hgu_norm.const_mul αmax |>.add (integrable_const (αmax * |ε|)))
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
        (hcont_fEps.aestronglyMeasurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).aemeasurable)) ?_
    filter_upwards [hα_ae] with x hxα
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_of_nonneg (fEps_nonneg ε _)]
    have hfe := fEps_le_abs_add_abs ε (TauCeti.W1p.gradient u x)
    rw [Real.norm_eq_abs]
    nlinarith [hxα.1, hxα.2, abs_nonneg (TauCeti.W1p.gradient u x), abs_nonneg ε]
  have hint_ft : ∀ t : ℝ, Integrable (fun x ↦
      TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient (u + t • φ) x))
      (volume.restrict (Ioo (-L) L)) := by
    intro t
    have hgut_mem : MemLp (fun x ↦ TauCeti.W1p.gradient (u + t • φ) x) 2
        (volume.restrict (Ioo (-L) L)) :=
      Lp.memLp (TauCeti.W1p.gradient (u + t • φ))
    have hgut_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient (u + t • φ) x‖)
        (volume.restrict (Ioo (-L) L)) :=
      hgut_mem.norm.integrable (by norm_num)
    refine Integrable.mono'
      (hgut_norm.const_mul αmax |>.add (integrable_const (αmax * |ε|)))
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
        (hcont_fEps.aestronglyMeasurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (u + t • φ))).aemeasurable)) ?_
    filter_upwards [hα_ae] with x hxα
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_of_nonneg (fEps_nonneg ε _)]
    have hfe := fEps_le_abs_add_abs ε (TauCeti.W1p.gradient (u + t • φ) x)
    rw [Real.norm_eq_abs]
    nlinarith [hxα.1, hxα.2, abs_nonneg (TauCeti.W1p.gradient (u + t • φ) x), abs_nonneg ε]
  have hint_uu : Integrable (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2)
      (volume.restrict (Ioo (-L) L)) :=
    ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
      (Lp.memLp (TauCeti.W1p.gradient u))).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient u))).congr
      (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hint_uφ : Integrable (fun x ↦
      TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x)
      (volume.restrict (Ioo (-L) L)) :=
    (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
      (Lp.memLp (TauCeti.W1p.gradient u))).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient φ))
  have hint_φφ : Integrable (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2)
      (volume.restrict (Ioo (-L) L)) :=
    ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
      (Lp.memLp (TauCeti.W1p.gradient φ))).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient φ))).congr
      (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hgφ_mem : MemLp (fun x ↦ TauCeti.W1p.gradient φ x) 2 (volume.restrict (Ioo (-L) L)) :=
    Lp.memLp (TauCeti.W1p.gradient φ)
  have hgφ_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient φ x‖)
      (volume.restrict (Ioo (-L) L)) :=
    hgφ_mem.norm.integrable (by norm_num)
  have hdom_int : Integrable (fun x ↦ αmax * ‖TauCeti.W1p.gradient φ x‖)
      (volume.restrict (Ioo (-L) L)) :=
    hgφ_norm.const_mul αmax
  let tSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let F : ℕ → ℝ → ℝ := fun n x ↦
    TauCeti.W1p.value α x *
      (TauCeti.W1p.gradient φ x *
        (2 * TauCeti.W1p.gradient u x + tSeq n * TauCeti.W1p.gradient φ x) /
        (fEps ε (TauCeti.W1p.gradient u x + tSeq n * TauCeti.W1p.gradient φ x) +
          fEps ε (TauCeti.W1p.gradient u x)))
  let Flim : ℝ → ℝ := fun x ↦
    TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) *
      TauCeti.W1p.gradient φ x
  have hint_F_tendsto :
      Tendsto (fun n ↦ ∫ x in Ioo (-L) L, F n x) atTop
        (𝓝 (∫ x in Ioo (-L) L, Flim x)) :=
    tendsto_fEps_diff_quot hcoeff hε u φ
  have hbound_n : ∀ n : ℕ,
      ⟪θStar, vφ⟫_ℝ ≤
        (∫ x in Ioo (-L) L, F n x) +
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
        (tSeq n / 2) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2 := by
    intro n
    set t := tSeq n
    have ht_pos : 0 < t := div_pos one_pos (by positivity)
    let vut : HSpace L := TauCeti.W1p.value (u + t • φ)
    have hsub_t :=
      ((TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).1 hsub).2.2 vut
    rw [phiEps_eq_of_value_eq α β ε hu_val,
      phiEps_eq_of_value_eq α β ε (rfl : TauCeti.W1p.value (u + t • φ) = vut),
      innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_t
    have hval_diff : vut - θ = t • vφ := by
      dsimp only [vut, vφ]
      rw [← hu_val, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
        ← TauCeti.W1p.valueL_apply, map_add, map_smul]
      change (TauCeti.W1p.valueL u : HSpace L) + t • (TauCeti.W1p.valueL φ : HSpace L) -
        (TauCeti.W1p.valueL u : HSpace L) = _
      exact add_sub_cancel_left _ _
    rw [hval_diff, real_inner_smul_left, real_inner_comm] at hsub_t
    have hdiff_f : (∫ x in Ioo (-L) L,
        TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient (u + t • φ) x)) -
        (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x)) =
        t * ∫ x in Ioo (-L) L, F n x := by
      rw [← integral_sub (hint_ft t) hint_fu, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u : HSpace L)
          (t • (TauCeti.W1p.gradient φ : HSpace L)),
        Lp.coeFn_smul t (TauCeti.W1p.gradient φ : HSpace L)] with x hadd hsm
      have hgx : TauCeti.W1p.gradient (u + t • φ) x =
          TauCeti.W1p.gradient u x + t * TauCeti.W1p.gradient φ x := by
        rw [hgrad_c t, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
      dsimp only [F]
      rw [hgx]
      set a := TauCeti.W1p.gradient u x
      set b := TauCeti.W1p.gradient φ x
      have hfe1 : 0 < fEps ε (a + t * b) := by
        rw [fEps_def]; exact Real.sqrt_pos.2 (by positivity)
      have hfe2 : 0 < fEps ε a := by
        rw [fEps_def]; exact Real.sqrt_pos.2 (by positivity)
      have hden_ne : fEps ε (a + t * b) + fEps ε a ≠ 0 := by linarith
      have hsq_diff : fEps ε (a + t * b) ^ 2 - fEps ε a ^ 2 = t * (b * (2 * a + t * b)) := by
        rw [fEps_def, fEps_def,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have hdiff_alg : fEps ε (a + t * b) - fEps ε a =
          t * (b * (2 * a + t * b) / (fEps ε (a + t * b) + fEps ε a)) := by
        field_simp [hden_ne]
        nlinarith [hsq_diff]
      calc TauCeti.W1p.value α x * fEps ε (a + t * b) -
            TauCeti.W1p.value α x * fEps ε a
          = TauCeti.W1p.value α x * (fEps ε (a + t * b) - fEps ε a) := by ring
        _ = t * (TauCeti.W1p.value α x *
              (b * (2 * a + t * b) / (fEps ε (a + t * b) + fEps ε a))) := by
            rw [hdiff_alg]; ring
    have hdiff_w : (1 / 2 : ℝ) * (∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * TauCeti.W1p.gradient (u + t • φ) x ^ 2) -
        (1 / 2 : ℝ) * (∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2) =
        t * ((∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
        (t / 2) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2) := by
      have hae_pt : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
          TauCeti.W1p.value β x * TauCeti.W1p.gradient (u + t • φ) x ^ 2 =
            (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2 +
              2 * t * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
                TauCeti.W1p.gradient φ x)) +
            t ^ 2 * (TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2) := by
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u)
            (t • TauCeti.W1p.gradient φ),
          Lp.coeFn_smul t (TauCeti.W1p.gradient φ)] with x hadd hsm
        have hgx : TauCeti.W1p.gradient (u + t • φ) x =
            TauCeti.W1p.gradient u x + t * TauCeti.W1p.gradient φ x := by
          rw [hgrad_c t, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
        rw [hgx]; ring
      have hint_12 := integral_add (hint_uu.add (hint_uφ.const_mul (2 * t)))
        (hint_φφ.const_mul (t ^ 2))
      have hint_1 := integral_add hint_uu (hint_uφ.const_mul (2 * t))
      have hint_exp : ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient (u + t • φ) x ^ 2 =
          (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2) +
          (2 * t) * (∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
          t ^ 2 * ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2 := by
        calc ∫ x in Ioo (-L) L,
              TauCeti.W1p.value β x * TauCeti.W1p.gradient (u + t • φ) x ^ 2
            = ∫ x in Ioo (-L) L,
                ((TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2 +
                  2 * t * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
                    TauCeti.W1p.gradient φ x)) +
                  t ^ 2 * (TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2)) :=
              integral_congr_ae hae_pt
          _ = (∫ x in Ioo (-L) L,
                (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2 +
                  2 * t * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
                    TauCeti.W1p.gradient φ x))) +
              ∫ x in Ioo (-L) L,
                t ^ 2 * (TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2) := hint_12
          _ = ((∫ x in Ioo (-L) L, TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2) +
                ∫ x in Ioo (-L) L,
                  2 * t * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
                    TauCeti.W1p.gradient φ x)) +
              ∫ x in Ioo (-L) L,
                t ^ 2 * (TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2) := by
              rw [hint_1]
          _ = _ := by
              rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hint_exp]; ring
    set I1 := ∫ x in Ioo (-L) L, F n x
    set I2 := (∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
      (t / 2) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2
    have hmul_sum : t * ⟪θStar, vφ⟫_ℝ ≤ t * I1 + t * I2 := by
      linarith
    have hmul : t * ⟪θStar, vφ⟫_ℝ ≤ t * (I1 + I2) := by
      linarith [hmul_sum, show t * I1 + t * I2 = t * (I1 + I2) by ring]
    dsimp only [I2] at hmul
    rw [← add_assoc] at hmul
    exact le_of_mul_le_mul_left hmul ht_pos
  have hrhs_tendsto : Tendsto (fun n ↦
      (∫ x in Ioo (-L) L, F n x) +
      (∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
      (tSeq n / 2) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2) atTop
      (𝓝 ((∫ x in Ioo (-L) L, Flim x) +
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
        (0 / 2) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2)) :=
    (hint_F_tendsto.add tendsto_const_nhds).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2).mul tendsto_const_nhds)
  have hlim_le_raw := ge_of_tendsto' hrhs_tendsto hbound_n
  have hlim_le : ⟪θStar, vφ⟫_ℝ ≤
      (∫ x in Ioo (-L) L, Flim x) +
        ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x := by
    linarith [hlim_le_raw]
  have hint_sum : (∫ x in Ioo (-L) L, Flim x) +
      (∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) =
      ∫ x in Ioo (-L) L,
        (TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
          TauCeti.W1p.gradient φ x := by
    have hint_flim : Integrable Flim (volume.restrict (Ioo (-L) L)) := by
      refine Integrable.mono' hdom_int ?_ ?_
      · exact (((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
          (hmeas_fEpsDeriv.comp_aemeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).aemeasurable).aestronglyMeasurable
          ).mul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient φ)))
      · filter_upwards [hα_ae] with x hxα
        dsimp only [Flim]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hxα.1]
        have h1 := mul_le_of_le_one_right hxα.1
          (abs_fEpsDeriv_le_one ε (TauCeti.W1p.gradient u x))
        exact mul_le_mul_of_nonneg_right (h1.trans hxα.2) (abs_nonneg _)
    rw [← integral_add hint_flim hint_uφ]
    refine integral_congr_ae ?_
    filter_upwards with x
    dsimp only [Flim]; ring
  rw [hint_sum] at hlim_le
  exact hlim_le

private lemma opAEpsGraph_of_mem_subdifferential_phiEps {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℝ} (hε : 0 < ε) (θ θStar : HSpace L)
    (hsub : θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiEps α β ε) θ) :
    opAEpsGraph α β ε θ θStar := by
  obtain ⟨αmax, βmin, βmax, _, hα_ae, _, hβ_abs, _, hmeas_fEpsDeriv⟩ :=
    coeff_bounds_and_fEps_regularity hcoeff hε
  have hφ_ne_top : phiEps α β ε θ ≠ ⊤ := by
    intro htop
    have h0 := ((TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).1 hsub).2.2 (0 : HSpace L)
    rw [htop, innerₗ_apply_apply, EReal.top_add_coe] at h0
    exact phiEps_zero_ne_top α β ε (top_le_iff.1 h0)
  have hex_u : ∃ u : VSpace L, TauCeti.W1p.value u = θ := by
    by_contra h
    exact hφ_ne_top (phiEps_eq_top_of_not_exists α β ε h)
  obtain ⟨u, hu_val⟩ := hex_u
  have hweak_id : ∀ φ : VSpace L,
      ∫ x in Ioo (-L) L,
        (TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
          TauCeti.W1p.gradient φ x =
      ∫ x in Ioo (-L) L, θStar x * TauCeti.W1p.value φ x := by
    intro φ
    let vφ : HSpace L := TauCeti.W1p.value φ
    have h1 := phiEps_subdifferential_dir_le hcoeff hε θ θStar hsub u hu_val φ
    have h2 := phiEps_subdifferential_dir_le hcoeff hε θ θStar hsub u hu_val (-φ)
    have hval_neg : (TauCeti.W1p.value (-φ) : HSpace L) = -vφ := by
      dsimp only [vφ]
      rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
      rfl
    have hgrad_neg : (TauCeti.W1p.gradient (-φ) : HSpace L) = -TauCeti.W1p.gradient φ := by
      rw [← TauCeti.W1p.gradientL_apply, map_neg, TauCeti.W1p.gradientL_apply]
    have hint_neg : ∫ x in Ioo (-L) L,
        (TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
          TauCeti.W1p.gradient (-φ) x =
        -∫ x in Ioo (-L) L,
          (TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
            TauCeti.W1p.gradient φ x := by
      rw [← MeasureTheory.integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient φ)] with x hx
      have hgx : TauCeti.W1p.gradient (-φ) x = -TauCeti.W1p.gradient φ x := by
        rw [hgrad_neg, hx]; rfl
      rw [hgx]; ring
    simp only [hval_neg, inner_neg_right, hint_neg] at h2
    have hA_int : ⟪θStar, vφ⟫_ℝ =
        ∫ x in Ioo (-L) L, θStar x * TauCeti.W1p.value φ x :=
      inner_hSpace_eq_integral θStar vφ
    linarith
  have hm1 : AEStronglyMeasurable
      (fun x ↦ TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x))
      (volume.restrict (Ioo (-L) L)) :=
    (Lp.aestronglyMeasurable _).mul
      (hmeas_fEpsDeriv.comp_aemeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).aemeasurable).aestronglyMeasurable
  have hm2 : MemLp (fun x ↦
      TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x)) 2
      (volume.restrict (Ioo (-L) L)) := by
    refine memLp_two_of_ae_abs_le hm1 αmax ?_
    filter_upwards [hα_ae] with x hxα
    rw [abs_mul, abs_of_nonneg hxα.1]
    exact (mul_le_of_le_one_right hxα.1 (abs_fEpsDeriv_le_one ε _)).trans hxα.2
  have hm3 : MemLp (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) 2
      (volume.restrict (Ioo (-L) L)) :=
    memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
      (Lp.memLp (TauCeti.W1p.gradient u))
  let w : HSpace L := toHSpace (hm2.add hm3)
  have hibp_w : ∀ φ : VSpace L,
      ∫ x in Ioo (-L) L, w x * TauCeti.W1p.gradient φ x =
        ∫ x in Ioo (-L) L, θStar x * TauCeti.W1p.value φ x := by
    intro φ
    have h1 : ∫ x in Ioo (-L) L, w x * TauCeti.W1p.gradient φ x =
        ∫ x in Ioo (-L) L,
          (TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
            TauCeti.W1p.gradient φ x := by
      refine integral_congr_ae ?_
      filter_upwards [toHSpace_ae_eq (hm2.add hm3)] with x hx
      rw [hx]; dsimp only [Pi.add_apply]
    rw [h1, hweak_id φ]
  obtain ⟨flux, hflux_val, hflux_grad, hflux_v0⟩ :=
    exists_vSpace_of_weak_ibp hL w θStar hibp_w
  refine ⟨u, flux, hu_val, hflux_v0, ?_, ?_⟩
  · filter_upwards [toHSpace_ae_eq (hm2.add hm3)] with x hx
    rw [hflux_val]; exact hx
  · filter_upwards [Lp.coeFn_neg θStar] with x hx
    have hgx : TauCeti.W1p.gradient flux x = -θStar x := by
      rw [hflux_grad]; exact hx
    linarith

/-- **Characterization of `∂Φ_{α,β}^ε` for `ε > 0` (`Remark \ref{lem.op.ap}`)**:
`[θ, θ*] ∈ graph(𝒜^ε)` if and only if `θ* ∈ ∂Φ_{α,β}^ε(θ)`. -/
theorem opAEpsGraph_iff_mem_subdifferential_phiEps {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℝ} (hε : 0 < ε) (θ θStar : HSpace L) :
    opAEpsGraph α β ε θ θStar ↔
      θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiEps α β ε) θ :=
  ⟨mem_subdifferential_phiEps_of_opAEpsGraph hcoeff hε θ θStar,
   opAEpsGraph_of_mem_subdifferential_phiEps hcoeff hε θ θStar⟩

end PhiEpsProperties

/-! ### First Half of Step 1: `𝒜^0 ⊂ ∂Φ_{α,β}` (`\eqref{claim3-01}`) -/

section OpA0Subset

/-- **Step 1, Part 1 (`\eqref{claim3-01}`)**: `𝒜^0 ⊂ ∂Φ_{α,β}` in `H × H`. -/
theorem opA0_subset_subdifferential_phiAlphaBeta {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {θ θStar : HSpace L}
    (hmem : θStar ∈ opA0 α β θ) :
    θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiAlphaBeta hL α β) θ := by
  obtain ⟨u, varpi, flux, hu_val, hvarpi_meas, hvarpi_sgn, hflux_v0, hflux_val, hθStar⟩ := hmem
  obtain ⟨αmax, _, hα_ae⟩ := hcoeff.exists_ae_alpha_bounds
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hβmin_pos hx.1)]
    exact hx.2
  have hφ_u : phiAlphaBeta hL α β θ =
      ((vTilde α (toW11Space u) +
        (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2 : ℝ) : EReal) := by
    rw [phiAlphaBeta_def, wBeta_eq_of_value_eq β hu_val]
    have hv_u : vAlpha hL α θ = (vTilde α (toW11Space u) : EReal) := by
      rw [← hu_val]; exact vAlpha_eq_vTilde_of_vSpace hcoeff u
    rw [hv_u, ← EReal.coe_add]
  refine (TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).2
    ⟨phiAlphaBeta_ne_bot hcoeff _, ?_, fun y ↦ ?_⟩
  · rw [hφ_u]; exact EReal.coe_ne_top _
  rw [hφ_u]
  by_cases hy : ∃ v : VSpace L, TauCeti.W1p.value v = y
  · obtain ⟨v, hv_val⟩ := hy
    have hφ_v : phiAlphaBeta hL α β y =
        ((vTilde α (toW11Space v) +
          (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2 : ℝ) : EReal) := by
      rw [phiAlphaBeta_def, wBeta_eq_of_value_eq β hv_val]
      have hv_v : vAlpha hL α y = (vTilde α (toW11Space v) : EReal) := by
        rw [← hv_val]; exact vAlpha_eq_vTilde_of_vSpace hcoeff v
      rw [hv_v, ← EReal.coe_add]
    rw [hφ_v, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_hSpace_eq_integral,
      vTilde_toW11Space, vTilde_toW11Space]
    have hibp_v :=
      integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL v hflux_v0
    have hibp_u :=
      integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL u hflux_v0
    have hpair_eq : ∫ x in Ioo (-L) L, (y - θ) x * θStar x =
        ∫ x in Ioo (-L) L,
          (TauCeti.W1p.value α x * varpi x +
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
            (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) := by
      have hint_v_gf : Integrable (fun x ↦
          TauCeti.W1p.value v x * TauCeti.W1p.gradient flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.value v)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient flux))
      have hint_u_gf : Integrable (fun x ↦
          TauCeti.W1p.value u x * TauCeti.W1p.gradient flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.value u)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient flux))
      have h1 : ∫ x in Ioo (-L) L, (y - θ) x * θStar x =
          -(∫ x in Ioo (-L) L, TauCeti.W1p.value v x * TauCeti.W1p.gradient flux x) +
          (∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient flux x) := by
        rw [neg_add_eq_sub, ← integral_sub hint_u_gf hint_v_gf]
        refine integral_congr_ae ?_
        filter_upwards [hθStar, Lp.coeFn_sub y θ] with x hx hsub
        have hvx : (y : ℝ → ℝ) x = (TauCeti.W1p.value v : ℝ → ℝ) x := by
          rw [← hv_val]; rfl
        have hux : (θ : ℝ → ℝ) x = (TauCeti.W1p.value u : ℝ → ℝ) x := by
          rw [← hu_val]; rfl
        rw [hsub, Pi.sub_apply, hvx, hux, hx]
        ring
      rw [h1, hibp_v, hibp_u, neg_neg, ← sub_eq_add_neg]
      have hint_gv_vf : Integrable (fun x ↦
          TauCeti.W1p.gradient v x * TauCeti.W1p.value flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient v)).integrable_mul (Lp.memLp (TauCeti.W1p.value flux))
      have hint_gu_vf : Integrable (fun x ↦
          TauCeti.W1p.gradient u x * TauCeti.W1p.value flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient u)).integrable_mul (Lp.memLp (TauCeti.W1p.value flux))
      rw [← integral_sub hint_gv_vf hint_gu_vf]
      refine integral_congr_ae ?_
      filter_upwards [hflux_val] with x hfv
      rw [hfv]; ring
    rw [hpair_eq]
    have hα_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value α x| ≤ αmax := by
      filter_upwards [hα_ae] with x hx
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have h1_u : Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x|)
        (volume.restrict (Ioo (-L) L)) :=
      (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) αmax hα_abs
        (Lp.memLp (TauCeti.W1p.gradient u)).norm).integrable (by norm_num)
    have h2_u : Integrable (fun x ↦
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2))
        (volume.restrict (Ioo (-L) L)) :=
      (((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
        (Lp.memLp (TauCeti.W1p.gradient u))).integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient u))).const_mul (1 / 2)).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hint_vu : Integrable (fun x ↦
        TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x| +
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2))
        (volume.restrict (Ioo (-L) L)) := h1_u.add h2_u
    have h1_v : Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient v x|)
        (volume.restrict (Ioo (-L) L)) :=
      (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) αmax hα_abs
        (Lp.memLp (TauCeti.W1p.gradient v)).norm).integrable (by norm_num)
    have h2_v : Integrable (fun x ↦
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2))
        (volume.restrict (Ioo (-L) L)) :=
      (((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
        (Lp.memLp (TauCeti.W1p.gradient v))).integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient v))).const_mul (1 / 2)).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hint_vv : Integrable (fun x ↦
        TauCeti.W1p.value α x * |TauCeti.W1p.gradient v x| +
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2))
        (volume.restrict (Ioo (-L) L)) := h1_v.add h2_v
    have hint_pair : Integrable (fun x ↦
        (TauCeti.W1p.value α x * varpi x +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
          (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x))
        (volume.restrict (Ioo (-L) L)) := by
      have hm1 : MemLp (fun x ↦ TauCeti.W1p.value α x * varpi x) 2
          (volume.restrict (Ioo (-L) L)) := by
        refine memLp_two_of_ae_abs_le ((Lp.aestronglyMeasurable _).mul hvarpi_meas) αmax ?_
        filter_upwards [hα_ae, hvarpi_sgn] with x hxα hsgn
        rw [abs_mul, abs_of_nonneg hxα.1]
        have hv1 : |varpi x| ≤ 1 := by
          rcases lt_trichotomy (TauCeti.W1p.gradient u x) 0 with hneg | h0 | hpos
          · rw [sgnSet_of_neg hneg, mem_singleton_iff] at hsgn; rw [hsgn]; norm_num
          · rw [h0, sgnSet_zero, mem_Icc] at hsgn; exact abs_le.2 hsgn
          · rw [sgnSet_of_pos hpos, mem_singleton_iff] at hsgn; rw [hsgn]; norm_num
        exact (mul_le_of_le_one_right hxα.1 hv1).trans hxα.2
      have hm2 : MemLp (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) 2
          (volume.restrict (Ioo (-L) L)) :=
        memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
          (Lp.memLp (TauCeti.W1p.gradient u))
      have hdiff_grad : MemLp (fun x ↦ TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) 2
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient v)).sub (Lp.memLp (TauCeti.W1p.gradient u))
      exact (hm1.add hm2).integrable_mul hdiff_grad
    rw [← MeasureTheory.integral_const_mul, ← integral_add h1_u h2_u,
      ← integral_add hint_vu hint_pair]
    refine le_trans (integral_mono_ae (hint_vu.add hint_pair) hint_vv ?_) ?_
    · filter_upwards [hα_ae, hβ_ae, hvarpi_sgn] with x hxα hxβ hsgn
      have hsgn_le := mul_le_mul_of_nonneg_left
        (abs_add_mul_sub_le_of_mem_sgnSet hsgn (TauCeti.W1p.gradient v x)) hxα.1
      have hβ0 : 0 ≤ TauCeti.W1p.value β x := le_trans hβmin_pos.le hxβ.1
      have hsq : 0 ≤ (1 / 2 : ℝ) * TauCeti.W1p.value β x *
          (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) ^ 2 := by positivity
      linarith
    · rw [integral_add h1_v h2_v, MeasureTheory.integral_const_mul]
  · rw [phiAlphaBeta_def, wBeta_eq_top_of_not_exists β hy,
      EReal.add_top_of_ne_bot (vAlpha_ne_bot hcoeff y)]
    exact le_top

end OpA0Subset

end Papers.arxiv_2104_10417
