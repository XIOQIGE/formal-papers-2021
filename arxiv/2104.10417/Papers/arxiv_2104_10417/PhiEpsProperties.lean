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

public import Papers.arxiv_2104_10417.MoscoConvergencePhiEps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convexity and Lower Semicontinuity of the Regularized Functionals (`Remark \ref{Rem.Phi_eps}`)

This module establishes convexity and lower semicontinuity of the `ε`-regularized functionals
`Φ_{α,β}^ε` on `H = L²(-L, L)` for `ε > 0` (`Remark \ref{Rem.Phi_eps}`) from Section 2 of
Shodai Kubota, *Subdifferential decomposition of 1D-regularized total variation with
nonhomogeneous coefficients* (`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.phiEps_convex`: convexity of the epigraph of `Φ_{α,β}^ε` on `HSpace L`
  for `ε > 0` (`Remark \ref{Rem.Phi_eps}`).
* `Papers.arxiv_2104_10417.lowerSemicontinuous_phiEps`: lower semicontinuity of `Φ_{α,β}^ε` on
  `HSpace L` for `ε > 0` (`Remark \ref{Rem.Phi_eps}`).

## Source correspondence

* `main.tex`:
  * Section 2, `Remark \ref{Rem.Phi_eps}`: `phiEps_convex`, `lowerSemicontinuous_phiEps`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Convexity and Lower Semicontinuity of `Φ_{α,β}^ε` (`Remark \ref{Rem.Phi_eps}`) -/

section PhiEpsRegularity

private lemma fEps_convex_comb {ε : ℝ} (hε : 0 < ε) (a b x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    fEps ε (a * x + b * y) ≤ a * fEps ε x + b * fEps ε y := by
  set z := a * x + b * y
  have hx := mul_le_mul_of_nonneg_left (fEps_add_deriv_mul_sub_le hε z x) ha
  have hy := mul_le_mul_of_nonneg_left (fEps_add_deriv_mul_sub_le hε z y) hb
  have hz_comb : a * z + b * z = z := by linear_combination z * hab
  have hlin : a * (x - z) + b * (y - z) = 0 := by
    dsimp only [z]
    linear_combination -((a * x + b * y) * hab)
  have hmul : a * (fEpsDeriv ε z * (x - z)) + b * (fEpsDeriv ε z * (y - z)) =
      fEpsDeriv ε z * (a * (x - z) + b * (y - z)) := by ring
  have h1 : a * (fEps ε z + fEpsDeriv ε z * (x - z)) +
      b * (fEps ε z + fEpsDeriv ε z * (y - z)) = fEps ε z := by
    calc a * (fEps ε z + fEpsDeriv ε z * (x - z)) +
          b * (fEps ε z + fEpsDeriv ε z * (y - z))
        = (a + b) * fEps ε z + fEpsDeriv ε z * (a * (x - z) + b * (y - z)) := by ring
      _ = 1 * fEps ε z + fEpsDeriv ε z * 0 := by rw [hab, hlin]
      _ = fEps ε z := by ring
  linarith

/-- Convexity of the epigraph of `Φ_{α,β}^ε` on `H = L²(-L, L)` for `ε > 0`
(`Remark \ref{Rem.Phi_eps}`). -/
theorem phiEps_convex {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℝ} (hε : 0 < ε) :
    Convex ℝ {p : HSpace L × ℝ | phiEps α β ε p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hne1 : phiEps α β ε p₁.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁
  have hne2 : phiEps α β ε p₂.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂
  have hex1 : ∃ u₁ : VSpace L, TauCeti.W1p.value u₁ = p₁.1 := by
    by_contra h
    exact hne1 (phiEps_eq_top_of_not_exists α β ε h)
  have hex2 : ∃ u₂ : VSpace L, TauCeti.W1p.value u₂ = p₂.1 := by
    by_contra h
    exact hne2 (phiEps_eq_top_of_not_exists α β ε h)
  obtain ⟨u₁, hu₁⟩ := hex1
  obtain ⟨u₂, hu₂⟩ := hex2
  rw [phiEps_eq_of_value_eq α β ε hu₁, EReal.coe_le_coe_iff] at hp₁
  rw [phiEps_eq_of_value_eq α β ε hu₂, EReal.coe_le_coe_iff] at hp₂
  have hval_comb : TauCeti.W1p.value (a • u₁ + b • u₂) = (a • p₁ + b • p₂).1 := by
    rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hu₁, hu₂]
    rfl
  rw [phiEps_eq_of_value_eq α β ε hval_comb, EReal.coe_le_coe_iff]
  obtain ⟨αmax, _, hα_ae⟩ := hcoeff.exists_ae_alpha_bounds
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hβmin_pos hx.1)]
    exact hx.2
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  have hfin_om : IsFiniteMeasure (volume.restrict ((omegaInterval L : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  have hcont_fEps : Continuous (fEps ε) := by
    have h1 : fEps ε = fun y ↦ Real.sqrt (ε ^ 2 + y ^ 2) := funext fun y ↦ fEps_def ε y
    rw [h1]
    exact (continuous_const.add (continuous_id.pow 2)).sqrt
  have hint_f : ∀ w : VSpace L,
      Integrable (fun x ↦ TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient w x))
        (volume.restrict (Ioo (-L) L)) := fun w ↦ by
    have hgw_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient w x‖)
        (volume.restrict (Ioo (-L) L)) :=
      (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable (by norm_num)
    refine Integrable.mono'
      (hgw_norm.const_mul αmax |>.add
        ((integrable_const (1 : ℝ)).const_mul (αmax * |ε|)))
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
        (hcont_fEps.aestronglyMeasurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)).aemeasurable)) ?_
    filter_upwards [hα_ae] with x hxα
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_of_nonneg (fEps_nonneg ε _)]
    have hfe := fEps_le_abs_add_abs ε (TauCeti.W1p.gradient w x)
    rw [Real.norm_eq_abs]
    nlinarith [hxα.1, hxα.2, abs_nonneg (TauCeti.W1p.gradient w x), abs_nonneg ε]
  have hint_w : ∀ w : VSpace L,
      Integrable (fun x ↦ TauCeti.W1p.value β x * (TauCeti.W1p.gradient w x) ^ 2)
        (volume.restrict (Ioo (-L) L)) := fun w ↦
    ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
      (Lp.memLp (TauCeti.W1p.gradient w))).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient w))).congr
      (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
  have hgrad_comb : (TauCeti.W1p.gradient (a • u₁ + b • u₂) : HSpace L) =
      a • (TauCeti.W1p.gradient u₁ : HSpace L) + b • (TauCeti.W1p.gradient u₂ : HSpace L) := by
    rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  have hle_f : ∫ x in Ioo (-L) L,
      TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient (a • u₁ + b • u₂) x) ≤
      a * (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u₁ x)) +
      b * (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u₂ x)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add ((hint_f u₁).const_mul a) ((hint_f u₂).const_mul b)]
    refine integral_mono_ae (hint_f _)
      (((hint_f u₁).const_mul a).add ((hint_f u₂).const_mul b)) ?_
    filter_upwards [hα_ae, Lp.coeFn_add (a • (TauCeti.W1p.gradient u₁ : HSpace L))
        (b • (TauCeti.W1p.gradient u₂ : HSpace L)),
      Lp.coeFn_smul a (TauCeti.W1p.gradient u₁ : HSpace L),
      Lp.coeFn_smul b (TauCeti.W1p.gradient u₂ : HSpace L)] with x hxα hadd hsm1 hsm2
    have hgx : TauCeti.W1p.gradient (a • u₁ + b • u₂) x =
        a * TauCeti.W1p.gradient u₁ x + b * TauCeti.W1p.gradient u₂ x := by
      rw [hgrad_comb, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    rw [hgx]
    have hfc := mul_le_mul_of_nonneg_left
      (fEps_convex_comb hε a b (TauCeti.W1p.gradient u₁ x) (TauCeti.W1p.gradient u₂ x) ha hb hab)
      hxα.1
    linarith
  have hle_w : ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient (a • u₁ + b • u₂) x) ^ 2 ≤
      a * (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₁ x) ^ 2) +
      b * (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₂ x) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add ((hint_w u₁).const_mul a) ((hint_w u₂).const_mul b)]
    refine integral_mono_ae (hint_w _)
      (((hint_w u₁).const_mul a).add ((hint_w u₂).const_mul b)) ?_
    filter_upwards [hβ_ae, Lp.coeFn_add (a • (TauCeti.W1p.gradient u₁ : HSpace L))
        (b • (TauCeti.W1p.gradient u₂ : HSpace L)),
      Lp.coeFn_smul a (TauCeti.W1p.gradient u₁ : HSpace L),
      Lp.coeFn_smul b (TauCeti.W1p.gradient u₂ : HSpace L)] with x hxβ hadd hsm1 hsm2
    have hgx : TauCeti.W1p.gradient (a • u₁ + b • u₂) x =
        a * TauCeti.W1p.gradient u₁ x + b * TauCeti.W1p.gradient u₂ x := by
      rw [hgrad_comb, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    rw [hgx]
    have hconv : (a * TauCeti.W1p.gradient u₁ x + b * TauCeti.W1p.gradient u₂ x) ^ 2 ≤
        a * (TauCeti.W1p.gradient u₁ x) ^ 2 + b * (TauCeti.W1p.gradient u₂ x) ^ 2 := by
      have hsq : 0 ≤ a * b * (TauCeti.W1p.gradient u₁ x - TauCeti.W1p.gradient u₂ x) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hab1 : a + b = 1 := hab
      nlinarith
    have hβ_nonneg : 0 ≤ TauCeti.W1p.value β x := le_trans hβmin_pos.le hxβ.1
    nlinarith
  have hprod : (a • p₁ + b • p₂).2 = a * p₁.2 + b * p₂.2 := rfl
  rw [hprod]
  have ha_le : a * ((∫ x in Ioo (-L) L,
      TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u₁ x)) +
      (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₁ x) ^ 2) ≤ a * p₁.2 :=
    mul_le_mul_of_nonneg_left hp₁ ha
  have hb_le : b * ((∫ x in Ioo (-L) L,
      TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u₂ x)) +
      (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₂ x) ^ 2) ≤ b * p₂.2 :=
    mul_le_mul_of_nonneg_left hp₂ hb
  linarith

/-- Lower semicontinuity of `Φ_{α,β}^ε` on `H = L²(-L, L)` for `ε > 0`
(`Remark \ref{Rem.Phi_eps}`). -/
theorem lowerSemicontinuous_phiEps {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℝ} (hε : 0 < ε) :
    LowerSemicontinuous (phiEps α β ε) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦
    isSeqClosed_iff_isClosed.1 fun θ θ₀ hθ_mem hθ_lim ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Iic] at hθ_mem ⊢
  rcases r with _ | _ | r
  · exact absurd (le_bot_iff.1 (hθ_mem 0)) (phiEps_ne_bot hcoeff ε (θ 0))
  · exact le_top
  · obtain ⟨αmax, _, hα_ae⟩ := hcoeff.exists_ae_alpha_bounds
    obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
    have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
      filter_upwards [hβ_ae] with x hx
      rw [abs_of_pos (lt_of_lt_of_le hβmin_pos hx.1)]
      exact hx.2
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
    have hfin_om : IsFiniteMeasure (volume.restrict ((omegaInterval L : Opens ℝ) : Set ℝ)) :=
      ⟨by simp⟩
    have hcont_fEps : Continuous (fEps ε) := by
      have h1 : fEps ε = fun y ↦ Real.sqrt (ε ^ 2 + y ^ 2) := funext fun y ↦ fEps_def ε y
      rw [h1]
      exact (continuous_const.add (continuous_id.pow 2)).sqrt
    have hex_u : ∀ n : ℕ, ∃ u : VSpace L,
        TauCeti.W1p.value u = θ n ∧
        (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x)) +
        (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient u x) ^ 2 ≤ r := by
      intro n
      have hn : phiEps α β ε (θ n) ≤ (r : EReal) := hθ_mem n
      have hne : phiEps α β ε (θ n) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hn
      have hex : ∃ u : VSpace L, TauCeti.W1p.value u = θ n := by
        by_contra h
        exact hne (phiEps_eq_top_of_not_exists α β ε h)
      obtain ⟨u, hu⟩ := hex
      rw [phiEps_eq_of_value_eq α β ε hu, EReal.coe_le_coe_iff] at hn
      exact ⟨u, hu, hn⟩
    choose u hu_val hu_en using hex_u
    obtain ⟨Cθ, hCθ⟩ :=
      isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hθ_lim)
    have hu_bdd : Bornology.IsBounded (range u) := by
      refine isBounded_iff_forall_norm_le.2
        ⟨max Cθ 0 + Real.sqrt (max (2 * r / βmin) 0), ?_⟩
      rintro _ ⟨n, rfl⟩
      have hnorm_u := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (u n)
      have hval_le : ‖TauCeti.W1p.value (u n)‖ ≤ max Cθ 0 := by
        rw [hu_val n]
        exact (hCθ _ (mem_range_self n)).trans (le_max_left Cθ 0)
      have hf_nonneg : 0 ≤ ∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient (u n) x) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hα_ae] with x hxα
        exact mul_nonneg hxα.1 (fEps_nonneg ε _)
      have hgrad_sq : ‖TauCeti.W1p.gradient (u n)‖ ^ 2 ≤ max (2 * r / βmin) 0 := by
        have hnorm_sq : ‖TauCeti.W1p.gradient (u n)‖ ^ 2 =
            ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (u n) x) ^ 2 := by
          let gn : HSpace L := TauCeti.W1p.gradient (u n)
          change ‖gn‖ ^ 2 = ∫ x in Ioo (-L) L, (gn x) ^ 2
          rw [← real_inner_self_eq_norm_sq, inner_hSpace_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards with x
          ring
        have hdiff_mem := Lp.memLp (TauCeti.W1p.gradient (u n))
        have hint_lhs : Integrable (fun x ↦ (TauCeti.W1p.gradient (u n) x) ^ 2)
            (volume.restrict (Ioo (-L) L)) :=
          (hdiff_mem.integrable_mul hdiff_mem).congr (ae_of_all _ fun x ↦ by simp [sq])
        have hint_rhs : Integrable (fun x ↦ βmin⁻¹ * (TauCeti.W1p.value β x *
            (TauCeti.W1p.gradient (u n) x) ^ 2)) (volume.restrict (Ioo (-L) L)) :=
          (((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs hdiff_mem).integrable_mul
            hdiff_mem).congr (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])).const_mul βmin⁻¹
        have hmono : ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (u n) x) ^ 2 ≤
            βmin⁻¹ * ∫ x in Ioo (-L) L, TauCeti.W1p.value β x *
              (TauCeti.W1p.gradient (u n) x) ^ 2 := by
          rw [← MeasureTheory.integral_const_mul]
          refine integral_mono_ae hint_lhs hint_rhs ?_
          filter_upwards [hβ_ae] with x hx
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv_mul₀ hβmin_pos).2 hx.1)
        have hdiv : ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (u n) x) ^ 2 ≤ 2 * r / βmin := by
          have h2r : ∫ x in Ioo (-L) L, TauCeti.W1p.value β x *
              (TauCeti.W1p.gradient (u n) x) ^ 2 ≤ 2 * r := by linarith [hu_en n]
          have hmul := mul_le_mul_of_nonneg_left h2r (inv_nonneg.2 hβmin_pos.le)
          rw [div_eq_inv_mul]
          linarith
        exact (hnorm_sq.trans_le hdiv).trans (le_max_left _ 0)
      have hgrad_le : ‖TauCeti.W1p.gradient (u n)‖ ≤ Real.sqrt (max (2 * r / βmin) 0) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hgrad_sq
      linarith
    obtain ⟨u₀, φ, hφ, _, hval_strong, hgrad_weak⟩ :=
      exists_subseq_weak_vSpace_and_strong_hSpace hL hu_bdd
    have hval_u₀ : TauCeti.W1p.value u₀ = θ₀ := by
      have h1 : Tendsto (fun k ↦ TauCeti.W1p.value (u (φ k))) atTop
          (𝓝 (TauCeti.W1p.value u₀)) := hval_strong
      have h2 : Tendsto (fun k ↦ TauCeti.W1p.value (u (φ k))) atTop (𝓝 θ₀) := by
        have heq : (fun k ↦ TauCeti.W1p.value (u (φ k))) = fun k ↦ θ (φ k) :=
          funext fun k ↦ hu_val (φ k)
        rw [heq]
        exact hθ_lim.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    change phiEps α β ε θ₀ ≤ (r : EReal)
    rw [phiEps_eq_of_value_eq α β ε hval_u₀, EReal.coe_le_coe_iff]
    have hw_le : (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2 : ℝ) : EReal) ≤
        liminf (fun k ↦ (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient (u (φ k)) x) ^ 2 : ℝ) : EReal)) atTop := by
      have hθ_weak : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (θ (φ k))) atTop
          (𝓝 (toWeakSpace ℝ (HSpace L) θ₀)) :=
        ((toWeakSpaceCLM ℝ (HSpace L)).continuous.tendsto θ₀).comp
          (hθ_lim.comp hφ.tendsto_atTop)
      have hw_lsc := TauCeti.isWeakSeqLowerSemicontinuous_iff.1
        (isWeakSeqLowerSemicontinuous_wBeta hcoeff) hθ_weak
      rw [wBeta_eq_of_value_eq β hval_u₀] at hw_lsc
      have heq_w : (fun k ↦ wBeta β (θ (φ k))) =
          fun k ↦ (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * (TauCeti.W1p.gradient (u (φ k)) x) ^ 2 : ℝ) : EReal) :=
        funext fun k ↦ wBeta_eq_of_value_eq β (hu_val (φ k))
      rw [heq_w] at hw_lsc
      exact hw_lsc
    have hcont_d : Continuous (fEpsDeriv ε) := by
      have h1 : fEpsDeriv ε = fun y ↦ y / Real.sqrt (ε ^ 2 + y ^ 2) :=
        funext fun y ↦ fEpsDeriv_def ε y
      rw [h1]
      exact continuous_id.div (continuous_const.add (continuous_id.pow 2)).sqrt
        (fun s ↦ (Real.sqrt_pos.2 (by positivity)).ne')
    have hm_deriv : AEStronglyMeasurable
        (fun x ↦ TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u₀ x))
        (volume.restrict (Ioo (-L) L)) :=
      (Lp.aestronglyMeasurable _).mul
        (hcont_d.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u₀)).aemeasurable).aestronglyMeasurable
    have hm_mem : MemLp (fun x ↦ TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u₀ x)) 2
        (volume.restrict (Ioo (-L) L)) := by
      refine memLp_two_of_ae_abs_le hm_deriv αmax ?_
      filter_upwards [hα_ae] with x hxα
      rw [abs_mul, abs_of_nonneg hxα.1]
      exact (mul_le_of_le_one_right hxα.1 (abs_fEpsDeriv_le_one ε _)).trans hxα.2
    let αf' : HSpace L := toHSpace hm_mem
    have hint_f : ∀ w : VSpace L,
        Integrable (fun x ↦ TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient w x))
          (volume.restrict (Ioo (-L) L)) := fun w ↦ by
      have hgw_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient w x‖)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable (by norm_num)
      refine Integrable.mono'
        (hgw_norm.const_mul αmax |>.add
          ((integrable_const (1 : ℝ)).const_mul (αmax * |ε|)))
        ((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
          (hcont_fEps.aestronglyMeasurable.comp_aemeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)).aemeasurable)) ?_
      filter_upwards [hα_ae] with x hxα
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_of_nonneg (fEps_nonneg ε _)]
      have hfe := fEps_le_abs_add_abs ε (TauCeti.W1p.gradient w x)
      rw [Real.norm_eq_abs]
      nlinarith [hxα.1, hxα.2, abs_nonneg (TauCeti.W1p.gradient w x), abs_nonneg ε]
    have hlin_tendsto : Tendsto
        (fun k ↦ ∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u₀ x) *
            (TauCeti.W1p.gradient (u (φ k)) x - TauCeti.W1p.gradient u₀ x))
        atTop (𝓝 0) := by
      have hweak_diff : Tendsto
          (fun k ↦ toWeakSpace ℝ (HSpace L)
            ((TauCeti.W1p.gradient (u (φ k)) : HSpace L) - (TauCeti.W1p.gradient u₀ : HSpace L)))
          atTop (𝓝 (toWeakSpace ℝ (HSpace L) 0)) := by
        have h1 := hgrad_weak.sub
          (tendsto_const_nhds (x := toWeakSpace ℝ (HSpace L) (TauCeti.W1p.gradient u₀)))
        have h1' : Tendsto
            (fun k ↦ toWeakSpace ℝ (HSpace L)
              ((TauCeti.W1p.gradient (u (φ k)) : HSpace L) - (TauCeti.W1p.gradient u₀ : HSpace L)))
            atTop
            (𝓝 (toWeakSpace ℝ (HSpace L) (TauCeti.W1p.gradient u₀) -
              toWeakSpace ℝ (HSpace L) (TauCeti.W1p.gradient u₀))) := h1
        simpa only [sub_self, map_zero] using h1'
      have hdual := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak_diff
        (InnerProductSpace.toDual ℝ (HSpace L) αf')
      have heq : ∀ k : ℕ,
          (InnerProductSpace.toDual ℝ (HSpace L) αf')
            ((TauCeti.W1p.gradient (u (φ k)) : HSpace L) - (TauCeti.W1p.gradient u₀ : HSpace L)) =
          ∫ x in Ioo (-L) L,
            TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u₀ x) *
              (TauCeti.W1p.gradient (u (φ k)) x - TauCeti.W1p.gradient u₀ x) := by
        intro k
        let dk : HSpace L :=
          (TauCeti.W1p.gradient (u (φ k)) : HSpace L) - (TauCeti.W1p.gradient u₀ : HSpace L)
        change (InnerProductSpace.toDual ℝ (HSpace L) αf') dk = _
        rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [toHSpace_ae_eq hm_mem,
          Lp.coeFn_sub (TauCeti.W1p.gradient (u (φ k)) : HSpace L)
            (TauCeti.W1p.gradient u₀ : HSpace L)] with x hx hsub
        have hdk : (dk : ℝ → ℝ) x =
            (TauCeti.W1p.gradient (u (φ k)) : HSpace L) x -
              (TauCeti.W1p.gradient u₀ : HSpace L) x := hsub
        rw [hx, hdk]
      simp_rw [heq, map_zero] at hdual
      exact hdual
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev_lin : ∀ᶠ k in atTop,
        -(δ / 2) ≤ ∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u₀ x) *
            (TauCeti.W1p.gradient (u (φ k)) x - TauCeti.W1p.gradient u₀ x) :=
      ((tendsto_order.1 hlin_tendsto).1 (-(δ / 2)) (by linarith)).mono fun _ h ↦ h.le
    have hev_w : ∀ᶠ k in atTop,
        (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2 : ℝ) : EReal) -
        ((δ / 2 : ℝ) : EReal) ≤
        (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient (u (φ k)) x) ^ 2 : ℝ) : EReal) := by
      have hlt : (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2 : ℝ) : EReal) -
          ((δ / 2 : ℝ) : EReal) <
          liminf (fun k ↦ (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * (TauCeti.W1p.gradient (u (φ k)) x) ^ 2 : ℝ) : EReal))
            atTop := by
        refine lt_of_lt_of_le ?_ hw_le
        rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
        linarith
      exact (eventually_lt_of_lt_liminf hlt).mono fun _ h ↦ h.le
    obtain ⟨k, hk_lin, hk_w⟩ := (hev_lin.and hev_w).exists
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hk_w
    have hint_lin : Integrable (fun x ↦
        TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u₀ x) *
          (TauCeti.W1p.gradient (u (φ k)) x - TauCeti.W1p.gradient u₀ x))
        (volume.restrict (Ioo (-L) L)) :=
      hm_mem.integrable_mul
        ((Lp.memLp (TauCeti.W1p.gradient (u (φ k)))).sub (Lp.memLp (TauCeti.W1p.gradient u₀)))
    have hf_sub_le : (∫ x in Ioo (-L) L,
        TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u₀ x)) +
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u₀ x) *
            (TauCeti.W1p.gradient (u (φ k)) x - TauCeti.W1p.gradient u₀ x)) ≤
        ∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient (u (φ k)) x) := by
      rw [← integral_add (hint_f u₀) hint_lin]
      refine integral_mono_ae ((hint_f u₀).add hint_lin) (hint_f (u (φ k))) ?_
      filter_upwards [hα_ae] with x hxα
      have h1 := mul_le_mul_of_nonneg_left
        (fEps_add_deriv_mul_sub_le hε (TauCeti.W1p.gradient u₀ x)
          (TauCeti.W1p.gradient (u (φ k)) x)) hxα.1
      linarith
    linarith [hu_en (φ k)]

end PhiEpsRegularity

end Papers.arxiv_2104_10417

end
