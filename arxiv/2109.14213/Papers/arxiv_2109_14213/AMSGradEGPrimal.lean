/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_14213.AMSGradEGMeas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-Block Stochastic Convergence Engine for AMSGrad-EG and AMSGrad-EG-DRD

Abstract primal-block stochastic bound (`amsgrad_primal_block_bound`) combining the pointwise
stepwise dominance inequalities (`AMSGradEGPointwise.lean`) with filtration measurability,
integrability, and Appendix A telescoping estimates (`AMSGradEGMeas.lean`). Used by both
`AMSGradEG.lean` (`thm_amsgradeg`, `Y = Sy = 0`) and `AMSGradEGDRD.lean` (`thm_amsgradeg_drd`,
with dual rate-decay remainder `Y t ω = L * ‖ŷ_t - y_{t-1}‖`, `Sy t ω = δ * ‖ŷ_t - y_{t-1}‖²`).

## Main declarations

- `amsgrad_primal_block_bound`: expected primal-block gradient sum bound under bounded stochastic
  gradients, one-sided primal MVI on `x̂_t`, step-size condition `η * L ≤ δ / 3`, and Lipschitz
  drift controlled by `(Y, Sy)` with expected sum caps `(C_Y, C_Sy)`.
-/

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2109_14213

section PrimalBlockEngine

private lemma sm_sub_const {Ω E : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {f : Ω → E} (hf : StronglyMeasurable[m₀] f) (c : E) :
    StronglyMeasurable[m₀] (fun ω ↦ f ω - c) :=
  hf.sub stronglyMeasurable_const

private lemma sm_div_const {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m₀] f) (c : ℝ) :
    StronglyMeasurable[m₀] (fun ω ↦ f ω / c) :=
  (continuous_id.div_const c).comp_stronglyMeasurable hf

private lemma sm_diagNormSq_inv {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {w : Ω → Fin n → ℝ} (hw : ∀ i, StronglyMeasurable[m₀] (fun ω ↦ w ω i))
    {u : Ω → EuclideanSpace ℝ (Fin n)} (hu : StronglyMeasurable[m₀] u) :
    StronglyMeasurable[m₀] (fun ω ↦ diagNormSq (diagInv (w ω)) (u ω)) :=
  stronglyMeasurable_diagNormSq (m₀ := m₀)
    (fun i ↦ by simpa only [diagInv_apply] using sm_inv (m₀ := m₀) (hw i)) hu

private lemma primal_block_t_err_hat {n₁ N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {δ G L D σ : ℝ} (M : ℕ → ℕ) (hδ : 0 < δ)
    {gHatX VxHat : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)} {HhatX : ℕ → Ω → Fin n₁ → ℝ}
    {Y : ℕ → Ω → ℝ}
    (hH_ge : ∀ t ∈ Finset.Icc 1 N, ∀ ω i, δ ≤ HhatX t ω i)
    (hY_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ (Y t ω) ^ 2) μ)
    (hHhatX_meas : ∀ t ∈ Finset.Icc 1 N, ∀ i, StronglyMeasurable (fun ω ↦ HhatX t ω i))
    (hgHatX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable (gHatX t))
    (hVxHat_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (VxHat t))
    (hgHatX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gHatX t ω‖ ≤ G)
    (hVxHat_aeG : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖VxHat t ω‖ ≤ 3 * L * D + G + Y t ω)
    (hvar_hat : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ‖gHatX t ω - VxHat t ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (M t : ℝ)) :
    (∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ diagNormSq (diagInv (HhatX t ω)) (gHatX t ω - VxHat t ω)) μ) ∧
    ∑ t ∈ Finset.Icc 1 N, ∫ ω, diagNormSq (diagInv (HhatX t ω)) (gHatX t ω - VxHat t ω) ∂μ ≤
      (σ ^ 2 / δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) := by
  have hsq_cap : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ,
      ‖gHatX t ω - VxHat t ω‖ ^ 2 ≤ 2 * (3 * L * D + 2 * G) ^ 2 + 2 * (Y t ω) ^ 2 := by
    intro t ht
    filter_upwards [hVxHat_aeG t ht] with ω _
    have hcap : ‖gHatX t ω - VxHat t ω‖ ≤ 3 * L * D + 2 * G + Y t ω := by
      linarith [norm_sub_le (gHatX t ω) (VxHat t ω), hgHatX_bdd t ht ω]
    have h1 := sq_le_sq' (by linarith [norm_nonneg (gHatX t ω - VxHat t ω)]) hcap
    have h2 : (3 * L * D + 2 * G + Y t ω) ^ 2 ≤
        2 * (3 * L * D + 2 * G) ^ 2 + 2 * (Y t ω) ^ 2 := by
      linarith [sq_nonneg ((3 * L * D + 2 * G) - Y t ω)]
    exact h1.trans h2
  have hi_int : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ diagNormSq (diagInv (HhatX t ω)) (gHatX t ω - VxHat t ω)) μ :=
    fun t ht ↦ by
      let A := 2 * (3 * L * D + 2 * G) ^ 2 / δ
      let B := 2 / δ
      refine ((integrable_const A).add ((hY_int t ht).const_mul B)).mono' ?_ ?_
      · exact (sm_diagNormSq_inv (m₀ := mΩ) (hHhatX_meas t ht)
          ((hgHatX_meas t ht).sub ((hVxHat_meas t ht).mono (ℱ.le _)))).aestronglyMeasurable
      · filter_upwards [hsq_cap t ht] with ω hsq
        have hnn := diagNormSq_nonneg
          (diagInv_nonneg fun i ↦ lt_of_lt_of_le hδ (hH_ge t ht ω i))
          (gHatX t ω - VxHat t ω)
        rw [Real.norm_of_nonneg hnn]
        have hinv := (diagNormSq_inv_le_div hδ (hH_ge t ht ω) (gHatX t ω - VxHat t ω)).trans
          (div_le_div_of_nonneg_right hsq hδ.le)
        dsimp only [Pi.add_apply, A, B]
        linarith [show (2 * (3 * L * D + 2 * G) ^ 2 + 2 * (Y t ω) ^ 2) / δ = A + B * (Y t ω) ^ 2
          by dsimp only [A, B]; ring]
  refine ⟨hi_int, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have herr_sq_int : Integrable (fun ω ↦ ‖gHatX t ω - VxHat t ω‖ ^ 2 / δ) μ := by
    let A := 2 * (3 * L * D + 2 * G) ^ 2 / δ
    let B := 2 / δ
    refine ((integrable_const A).add ((hY_int t ht).const_mul B)).mono' ?_ ?_
    · exact (sm_div_const (m₀ := mΩ)
        (sm_pow_two (m₀ := mΩ)
          ((hgHatX_meas t ht).sub ((hVxHat_meas t ht).mono (ℱ.le _))).norm)
        δ).aestronglyMeasurable
    · filter_upwards [hsq_cap t ht] with ω hsq
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hδ.le)]
      dsimp only [Pi.add_apply, A, B]
      linarith [div_le_div_of_nonneg_right hsq hδ.le,
        show (2 * (3 * L * D + 2 * G) ^ 2 + 2 * (Y t ω) ^ 2) / δ = A + B * (Y t ω) ^ 2 by
          dsimp only [A, B]; ring]
  have hmono := integral_mono (hi_int t ht) herr_sq_int fun ω ↦
    diagNormSq_inv_le_div hδ (hH_ge t ht ω) _
  rw [integral_div] at hmono
  exact hmono.trans ((div_le_div_of_nonneg_right (hvar_hat t ht) hδ.le).trans_eq (by ring))

private lemma primal_block_t_err_prev {n₁ N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {δ G σ : ℝ} (M : ℕ → ℕ) (hδ : 0 < δ)
    {gX VxPrev : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)} {Hx : ℕ → Ω → Fin n₁ → ℝ}
    (hH_ge : ∀ t ∈ Finset.Icc 1 N, ∀ ω i, δ ≤ Hx t ω i)
    (hHx_meas : ∀ t ∈ Finset.Icc 1 N, ∀ i,
      StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (fun ω ↦ Hx t ω i))
    (hgX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (gX (t - 1)))
    (hVxPrev_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1))] (VxPrev t))
    (hgX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gX (t - 1) ω‖ ≤ G)
    (hVxPrev_aeG : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖VxPrev t ω‖ ≤ G)
    (hvar_prev : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (M t : ℝ)) :
    (∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ diagNormSq (diagInv (Hx t ω)) (gX (t - 1) ω - VxPrev t ω)) μ) ∧
    ∑ t ∈ Finset.Icc 1 N, ∫ ω, diagNormSq (diagInv (Hx t ω)) (gX (t - 1) ω - VxPrev t ω) ∂μ ≤
      (σ ^ 2 / δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) := by
  have hi_int : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ diagNormSq (diagInv (Hx t ω)) (gX (t - 1) ω - VxPrev t ω)) μ :=
    fun t ht ↦ by
      refine int_bdd (C := (2 * G) ^ 2 / δ) ?_ (hVxPrev_aeG t ht |>.mono fun ω _ ↦ ?_)
      · exact (sm_diagNormSq_inv (m₀ := mΩ)
          (fun i ↦ (hHx_meas t ht i).mono (ℱ.le _))
          (((hgX_meas t ht).mono (ℱ.le _)).sub
            ((hVxPrev_meas t ht).mono (ℱ.le _)))).aestronglyMeasurable
      · have hnn := diagNormSq_nonneg
          (diagInv_nonneg fun i ↦ lt_of_lt_of_le hδ (hH_ge t ht ω i))
          (gX (t - 1) ω - VxPrev t ω)
        rw [Real.norm_of_nonneg hnn]
        have hcap : ‖gX (t - 1) ω - VxPrev t ω‖ ≤ 2 * G := by
          linarith [norm_sub_le (gX (t - 1) ω) (VxPrev t ω), hgX_bdd t ht ω]
        exact (diagNormSq_inv_le_div hδ (hH_ge t ht ω) _).trans
          (div_le_div_of_nonneg_right
            (sq_le_sq' (by linarith [norm_nonneg (gX (t - 1) ω - VxPrev t ω)]) hcap) hδ.le)
  refine ⟨hi_int, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have herr_sq_int : Integrable (fun ω ↦ ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 / δ) μ := by
    refine int_bdd (C := (2 * G) ^ 2 / δ) ?_ (hVxPrev_aeG t ht |>.mono fun ω _ ↦ ?_)
    · exact (sm_div_const (m₀ := mΩ)
        (sm_pow_two (m₀ := mΩ)
          (((hgX_meas t ht).mono (ℱ.le _)).sub ((hVxPrev_meas t ht).mono (ℱ.le _))).norm)
        δ).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hδ.le)]
      have hcap : ‖gX (t - 1) ω - VxPrev t ω‖ ≤ 2 * G := by
        linarith [norm_sub_le (gX (t - 1) ω) (VxPrev t ω), hgX_bdd t ht ω]
      exact div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith [norm_nonneg (gX (t - 1) ω - VxPrev t ω)]) hcap) hδ.le
  have hmono := integral_mono (hi_int t ht) herr_sq_int fun ω ↦
    diagNormSq_inv_le_div hδ (hH_ge t ht ω) _
  rw [integral_div] at hmono
  exact hmono.trans ((div_le_div_of_nonneg_right (hvar_prev t ht) hδ.le).trans_eq (by ring))

private lemma primal_block_t_U {n₁ N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {η δ G L D σ : ℝ} (β₁ : ℕ → ℝ) (M : ℕ → ℕ)
    (hδ : 0 < δ) (hη : 0 ≤ η) (hG : 0 < G) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hstep_eta : η * L ≤ δ / 3) (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    {x xHat mX mHatX gX gHatX VxPrev VxHat : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    {Hx : ℕ → Ω → Fin n₁ → ℝ} {Y : ℕ → Ω → ℝ} {C_Y : ℝ}
    (hY_nn : ∀ t ∈ Finset.Icc 1 N, ∀ ω, 0 ≤ Y t ω)
    (hY_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ (Y t ω) ^ 2) μ)
    (hY_sum : ∑ t ∈ Finset.Icc 1 N, ∫ ω, (Y t ω) ^ 2 ∂μ ≤ C_Y)
    (hmHat0 : ∀ ω, mHatX 0 ω = 0)
    (hm_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      mX t ω = amsgradMomStep (β₁ t) (mHatX (t - 1) ω) (gX (t - 1) ω))
    (hmHat_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      mHatX t ω = amsgradMomStep (β₁ t) (mX t ω) (gHatX t ω))
    (hxHat_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      xHat t ω = x (t - 1) ω + η • diagMul (diagInv (Hx t ω)) (mX t ω))
    (hmHat_meas : ∀ t ≤ N, StronglyMeasurable (mHatX t))
    (hgX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (gX (t - 1)))
    (hgHatX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable (gHatX t))
    (hVxPrev_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1))] (VxPrev t))
    (hVxHat_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (VxHat t))
    (hHx_ge : ∀ t ∈ Finset.Icc 1 N, ∀ ω i, δ ≤ Hx t ω i)
    (hmHat_bdd : ∀ t ≤ N, ∀ ω, ‖mHatX t ω‖ ≤ G)
    (hgX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gX (t - 1) ω‖ ≤ G)
    (hgHatX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gHatX t ω‖ ≤ G)
    (hVxPrev_lip : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖VxPrev t ω‖ ≤ 2 * L * D)
    (hVxPrev_aeG : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖VxPrev t ω‖ ≤ G)
    (hVxHat_lip : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      ‖VxHat t ω - VxPrev t ω‖ ≤ L * ‖xHat t ω - x (t - 1) ω‖ + Y t ω)
    (hVxHat_aeG : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖VxHat t ω‖ ≤ 3 * L * D + G + Y t ω)
    (hvar_prev : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (M t : ℝ))
    (hvar_hat : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ‖gHatX t ω - VxHat t ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (M t : ℝ)) :
    let bcoef : ℕ → ℝ := fun t ↦ if β₁ t < 7 / 50 then (β₁ t) ^ 2 else 0
    (∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦
        (113314 / 637) * bcoef t * (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 / δ) μ) ∧
    ∑ t ∈ Finset.Icc 1 N, ((113314 / 637) * bcoef t / δ) *
      ∫ ω, (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ∂μ ≤
      (56657 / 13975) / δ *
        (3 * (σ ^ 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ)) + 5 * C_Y) := by
  intro bcoef
  have hbcoef_le : ∀ t ∈ Finset.Icc 1 N, bcoef t ≤ (49 / 2150) * (1 - β₁ t) := fun t ht ↦ by
    obtain ⟨hb0, hb1⟩ := hβ₁ t ht
    dsimp only [bcoef]
    split_ifs with hlt
    · have h1 : (β₁ t) ^ 2 ≤ (7 / 50 : ℝ) ^ 2 := by nlinarith
      have h2 : (49 / 2150 : ℝ) * (43 / 50) ≤ (49 / 2150) * (1 - β₁ t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      linarith
    · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hb1)
  have hmax_sm : ∀ t ∈ Finset.Icc 1 N,
      StronglyMeasurable (fun ω ↦ (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2) := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
    exact sm_pow_two (m₀ := mΩ)
      (sm_max (m₀ := mΩ) (stronglyMeasurable_const : StronglyMeasurable fun _ : Ω ↦ (0 : ℝ))
        (sm_sub_const (m₀ := mΩ)
          (StronglyMeasurable.norm (hmHat_meas (t - 1) (by omega))) (3 * L * D)))
  have hB4e : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦
      (113314 / 637) * bcoef t * (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 / δ) μ :=
    fun t ht ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
      have hb_nn : 0 ≤ bcoef t := by dsimp only [bcoef]; split_ifs <;> positivity
      refine int_bdd (C := (113314 / 637) * bcoef t * G ^ 2 / δ)
        ((sm_div_const (m₀ := mΩ) (sm_const_mul (m₀ := mΩ) _ (hmax_sm t ht))
          δ).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      have hnn : 0 ≤ (113314 / 637) * bcoef t *
          (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 / δ := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hu : max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D) ≤ G :=
        max_le hG.le (by linarith [hmHat_bdd (t - 1) (by omega) ω, mul_nonneg hL hD])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [le_max_left (0 : ℝ) (‖mHatX (t - 1) ω‖ - 3 * L * D)]) hu)
        (by positivity)) hδ.le
  refine ⟨hB4e, ?_⟩
  have hU_int : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ (1 - β₁ t) * (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2) μ :=
    fun t ht ↦ by
      have ht1 := (Finset.mem_Icc.mp ht).1
      have htN := (Finset.mem_Icc.mp ht).2
      have h1b : 0 ≤ 1 - β₁ t := sub_nonneg.mpr (hβ₁ t ht).2
      refine int_bdd (C := (1 - β₁ t) * G ^ 2)
        ((sm_const_mul (m₀ := mΩ) (1 - β₁ t) (hmax_sm t ht)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg h1b (sq_nonneg _))]
      have hu : max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D) ≤ G :=
        max_le hG.le (by linarith [hmHat_bdd (t - 1) (by omega) ω, mul_nonneg hL hD])
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [le_max_left (0 : ℝ) (‖mHatX (t - 1) ω‖ - 3 * L * D)]) hu) h1b
  have he1_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2) μ :=
    fun t ht ↦ by
      refine int_bdd (C := (2 * G) ^ 2) ?_ (hVxPrev_aeG t ht |>.mono fun ω _ ↦ ?_)
      · exact (sm_pow_two (m₀ := mΩ) (((hgX_meas t ht).sub ((hVxPrev_meas t ht).mono
          (ℱ.mono (by omega)))).mono (ℱ.le _)).norm).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hcap : ‖gX (t - 1) ω - VxPrev t ω‖ ≤ 2 * G := by
          linarith [norm_sub_le (gX (t - 1) ω) (VxPrev t ω), hgX_bdd t ht ω]
        exact sq_le_sq' (by linarith [norm_nonneg (gX (t - 1) ω - VxPrev t ω)]) hcap
  have he2_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ ‖gHatX t ω - VxHat t ω‖ ^ 2) μ :=
    fun t ht ↦ by
      let A := 2 * (3 * L * D + 2 * G) ^ 2
      refine ((integrable_const A).add ((hY_int t ht).const_mul 2)).mono' ?_ ?_
      · exact (sm_pow_two ((hgHatX_meas t ht).sub
          ((hVxHat_meas t ht).mono (ℱ.le _))).norm).aestronglyMeasurable
      · filter_upwards [hVxHat_aeG t ht] with ω _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hcap : ‖gHatX t ω - VxHat t ω‖ ≤ 3 * L * D + 2 * G + Y t ω := by
          linarith [norm_sub_le (gHatX t ω) (VxHat t ω), hgHatX_bdd t ht ω]
        have hsq := (sq_le_sq' (by linarith [norm_nonneg (gHatX t ω - VxHat t ω)]) hcap).trans
          (by linarith [sq_nonneg ((3 * L * D + 2 * G) - Y t ω)] :
            (3 * L * D + 2 * G + Y t ω) ^ 2 ≤ 2 * (3 * L * D + 2 * G) ^ 2 + 2 * (Y t ω) ^ 2)
        dsimp only [Pi.add_apply, A]; linarith
  have hrhs_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦
      (1 / 2) * ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 +
      (5 / 2) * ‖gHatX t ω - VxHat t ω‖ ^ 2 + 5 * (Y t ω) ^ 2) μ := fun t ht ↦
    int_add (int_add ((he1_int t ht).const_mul _) ((he2_int t ht).const_mul _))
      ((hY_int t ht).const_mul _)
  have hstep1 : ∑ t ∈ Finset.Icc 1 N, ((113314 / 637) * bcoef t / δ) *
      ∫ ω, (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ∂μ ≤
      (56657 / 13975) / δ *
        ∑ t ∈ Finset.Icc 1 N, ∫ ω, (1 - β₁ t) * (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ∂μ :=
    by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [integral_const_mul]
      have hint_nn : 0 ≤ ∫ ω, (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbcoef_le t ht) (show (0 : ℝ) ≤ 113314 / 637 by norm_num))
        hδ.le) hint_nn).trans_eq (by ring)
  have hU_sum_int : ∫ ω, ∑ t ∈ Finset.Icc 1 N,
      (1 - β₁ t) * (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ∂μ ≤
      ∫ ω, ∑ t ∈ Finset.Icc 1 N, ((1 / 2) * ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 +
        (5 / 2) * ‖gHatX t ω - VxHat t ω‖ ^ 2 + 5 * (Y t ω) ^ 2) ∂μ :=
    integral_mono (int_sum _ _ hU_int) (int_sum _ _ hrhs_int)
      (primal_excess_mom_sum_le hδ hη hL hD hstep_eta hβ₁ hmHat0 hm_rec hmHat_rec
        hxHat_rec hHx_ge hVxPrev_lip hVxHat_lip hY_nn)
  rw [integral_sum_finset (Finset.Icc 1 N) _ hU_int,
    integral_sum_finset (Finset.Icc 1 N) _ hrhs_int] at hU_sum_int
  have hrhs_eval : ∑ t ∈ Finset.Icc 1 N, ∫ ω,
      ((1 / 2) * ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 +
        (5 / 2) * ‖gHatX t ω - VxHat t ω‖ ^ 2 + 5 * (Y t ω) ^ 2) ∂μ ≤
      3 * (σ ^ 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ)) + 5 * C_Y := by
    have hstep_eq : ∀ t ∈ Finset.Icc 1 N, ∫ ω,
        ((1 / 2) * ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 +
          (5 / 2) * ‖gHatX t ω - VxHat t ω‖ ^ 2 + 5 * (Y t ω) ^ 2) ∂μ =
        (1 / 2) * ∫ ω, ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 ∂μ +
          (5 / 2) * ∫ ω, ‖gHatX t ω - VxHat t ω‖ ^ 2 ∂μ + 5 * ∫ ω, (Y t ω) ^ 2 ∂μ := fun t ht ↦
      by
        rw [integral_add (int_add ((he1_int t ht).const_mul _) ((he2_int t ht).const_mul _))
          ((hY_int t ht).const_mul _),
          integral_add ((he1_int t ht).const_mul _) ((he2_int t ht).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
    rw [Finset.sum_congr rfl hstep_eq, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hs1 : ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 ∂μ ≤
        σ ^ 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht ↦ (hvar_prev t ht).trans_eq (by ring)
    have hs2 : ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖gHatX t ω - VxHat t ω‖ ^ 2 ∂μ ≤
        σ ^ 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht ↦ (hvar_hat t ht).trans_eq (by ring)
    nlinarith [hY_sum]
  exact hstep1.trans (mul_le_mul_of_nonneg_left (hU_sum_int.trans hrhs_eval) (by positivity))

/-- Abstract primal-block stochastic convergence bound shared by `AMSGrad-EG` (`Y = Sy = 0`) and
`AMSGrad-EG-DRD` (`Y t ω = L * ‖ŷ_t - y_{t-1}‖`, `Sy t ω = δ * ‖ŷ_t - y_{t-1}‖²`). -/
theorem amsgrad_primal_block_bound {n₁ N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {η δ β₂ G L D σ : ℝ} (β₁ : ℕ → ℝ) (M : ℕ → ℕ)
    (hN : 1 ≤ N) (hδ : 0 < δ) (hη : 0 < η) (hG : 0 < G) (hL : 0 ≤ L) (hD : 0 < D)
    (hstep_eta : η * L ≤ δ / 3) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    {x xHat mX mHatX gX gHatX VxPrev VxHat : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    {Hx HhatX : ℕ → Ω → Fin n₁ → ℝ} {xStar : EuclideanSpace ℝ (Fin n₁)}
    (Y Sy : ℕ → Ω → ℝ) (C_Y C_Sy : ℝ)
    (hY_nn : ∀ t ∈ Finset.Icc 1 N, ∀ ω, 0 ≤ Y t ω)
    (hSy_nn : ∀ t ∈ Finset.Icc 1 N, ∀ ω, 0 ≤ Sy t ω)
    (hY_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ (Y t ω) ^ 2) μ)
    (hSy_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ Sy t ω / η ^ 2) μ)
    (hY_sum : ∑ t ∈ Finset.Icc 1 N, ∫ ω, (Y t ω) ^ 2 ∂μ ≤ C_Y)
    (hSy_sum : ∑ t ∈ Finset.Icc 1 N, ∫ ω, Sy t ω / η ^ 2 ∂μ ≤ C_Sy)
    (hm0 : ∀ ω, mX 0 ω = 0) (hmHat0 : ∀ ω, mHatX 0 ω = 0)
    (hm_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      mX t ω = amsgradMomStep (β₁ t) (mHatX (t - 1) ω) (gX (t - 1) ω))
    (hmHat_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      mHatX t ω = amsgradMomStep (β₁ t) (mX t ω) (gHatX t ω))
    (hxHat_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      xHat t ω = x (t - 1) ω + η • diagMul (diagInv (Hx t ω)) (mX t ω))
    (hx_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      x t ω = x (t - 1) ω + η • diagMul (diagInv (HhatX t ω)) (mHatX t ω))
    (hx_meas : ∀ t ≤ N, StronglyMeasurable[ℱ (2 * t)] (x t))
    (hm_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (mX t))
    (hHx_meas : ∀ t ∈ Finset.Icc 1 N, ∀ i,
      StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (fun ω ↦ Hx t ω i))
    (hHhatX_meas : ∀ t ∈ Finset.Icc 1 N, ∀ i, StronglyMeasurable (fun ω ↦ HhatX t ω i))
    (hgX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (gX (t - 1)))
    (hgHatX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable (gHatX t))
    (hVxPrev_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1))] (VxPrev t))
    (hVxHat_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (VxHat t))
    (hgX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gX (t - 1) ω‖ ≤ G)
    (hgHatX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gHatX t ω‖ ≤ G)
    (hHx_eq : ∀ t ∈ Finset.Icc 1 N, ∀ ω, Hx t ω = amsgradH δ β₂ (gX · ω) (gHatX · ω) t)
    (hHhatX_eq : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      HhatX t ω = amsgradHhat δ β₂ (gX · ω) (gHatX · ω) t)
    (hx_bdd : ∀ t ≤ N, ∀ ω, ‖x t ω - xStar‖ ≤ 2 * D)
    (hmvi : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ⟪VxHat t ω, xHat t ω - xStar⟫_ℝ ≤ 0)
    (hVxPrev_lip : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖VxPrev t ω‖ ≤ 2 * L * D)
    (hVxPrev_aeG : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖VxPrev t ω‖ ≤ G)
    (hVxHat_lip : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      ‖VxHat t ω - VxPrev t ω‖ ≤ L * ‖xHat t ω - x (t - 1) ω‖ + Y t ω)
    (hVxHat_lip_sq : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      ‖VxHat t ω - VxPrev t ω‖ ^ 2 ≤
        L ^ 2 * ‖xHat t ω - x (t - 1) ω‖ ^ 2 + (L ^ 2 / δ) * Sy t ω)
    (hcross_zero : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ ∂μ = 0)
    (hvar_prev : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (M t : ℝ))
    (hvar_hat : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ‖gHatX t ω - VxHat t ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (M t : ℝ)) :
    ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖VxPrev t ω‖ ^ 2 ∂μ ≤
      6 * (n₁ : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 +
      12 * (n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 +
      150 * σ ^ 2 * (δ + G) / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
      48 * G * D * (δ + G) / η * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      108 * η ^ 2 * G ^ 2 * (δ + G) / δ * ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 +
      (212 / 637) * (δ + G) * C_Sy +
      (13880965 / 684775) * ((δ + G) / δ) * C_Y := by
  have hm_eq : ∀ ω {k : ℕ}, k ≤ N →
      mX k ω = amsgradMom β₁ (gX · ω) (gHatX · ω) k ∧
        mHatX k ω = amsgradMomHat β₁ (gX · ω) (gHatX · ω) k :=
    fun ω {_} hk ↦ amsgrad_primal_mom_eq β₁ hm0 hmHat0 hm_rec hmHat_rec ω hk
  have hm_bdd : ∀ t ≤ N, ∀ ω, ‖mX t ω‖ ≤ G ∧ ‖mHatX t ω‖ ≤ G := fun t ht ω ↦ by
    have hsub := icc_sub ht
    rw [(hm_eq ω ht).1, (hm_eq ω ht).2]
    exact amsgradMom_norm_le (g := (gX · ω)) (gHat := (gHatX · ω))
      hG.le (fun s hs ↦ hβ₁ s (hsub s hs))
      (fun s hs ↦ hgX_bdd s (hsub s hs) ω) (fun s hs ↦ hgHatX_bdd s (hsub s hs) ω)
  have hH_ge_le : ∀ t ∈ Finset.Icc 1 N, ∀ ω i,
      δ ≤ Hx t ω i ∧ Hx t ω i ≤ HhatX t ω i ∧ HhatX t ω i ≤ δ + G := fun t ht ω i ↦ by
    have hsub := icc_sub (Finset.mem_Icc.mp ht).2
    rw [hHx_eq t ht ω, hHhatX_eq t ht ω]
    have hb := amsgradH_bounds (δ := δ) (g := (gX · ω)) (gHat := (gHatX · ω))
      hG.le hβ₂0 hβ₂1 (fun s hs ↦ hgX_bdd s (hsub s hs) ω)
      (fun s hs ↦ hgHatX_bdd s (hsub s hs) ω) i
    exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
  have hxHat_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable (xHat t) := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
    rw [show xHat t = fun ω ↦ x (t - 1) ω + η • diagMul (diagInv (Hx t ω)) (mX t ω) from
      funext (hxHat_rec t ht)]
    exact ((hx_meas (t - 1) (by omega)).mono (ℱ.le _)).add
      (((stronglyMeasurable_diagMul_inv (hHx_meas t ht) (hm_meas t ht)).const_smul η).mono
        (ℱ.le _))
  have hmHat_meas : ∀ t ≤ N, StronglyMeasurable (mHatX t) := fun t ht ↦ by
    induction t with
    | zero =>
      rw [show mHatX 0 = fun _ ↦ 0 from funext hmHat0]
      exact stronglyMeasurable_const
    | succ r _ =>
      have hrs : r + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, ht⟩
      have h1 : mHatX (r + 1) =
          fun ω ↦ β₁ (r + 1) • mX (r + 1) ω + (1 - β₁ (r + 1)) • gHatX (r + 1) ω := by
        ext ω; rw [hmHat_rec (r + 1) hrs ω, amsgradMomStep_apply]
      rw [h1]
      exact ((hm_meas (r + 1) hrs).mono (ℱ.le _)).const_smul (β₁ (r + 1)) |>.add
        ((hgHatX_meas (r + 1) hrs).const_smul (1 - β₁ (r + 1)))
  have hVxHat_aeG : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖VxHat t ω‖ ≤ 3 * L * D + G + Y t ω := by
    intro t ht
    filter_upwards [hVxPrev_aeG t ht] with ω _
    have hdx : ‖xHat t ω - x (t - 1) ω‖ ≤ η * G / δ := by
      rw [hxHat_rec t ht ω, add_sub_cancel_left]
      exact (norm_smul_diagMul_diagInv_le hδ hη.le (fun i ↦ (hH_ge_le t ht ω i).1) _).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hm_bdd t (Finset.mem_Icc.mp ht).2 ω).1 hη.le) hδ.le)
    have htri : ‖VxHat t ω‖ ≤ ‖VxPrev t ω‖ + ‖VxHat t ω - VxPrev t ω‖ := by
      simpa [add_sub_cancel] using norm_add_le (VxPrev t ω) (VxHat t ω - VxPrev t ω)
    have hηL_div : η * L / δ ≤ 1 / 3 := (div_le_iff₀ hδ).mpr (by linarith)
    have hηL : L * (η * G / δ) ≤ G := by
      rw [show L * (η * G / δ) = (η * L / δ) * G by ring]
      exact (mul_le_mul_of_nonneg_right hηL_div hG.le).trans (by linarith)
    linarith [hVxPrev_lip t ht ω, hVxHat_lip t ht ω, mul_le_mul_of_nonneg_left hdx hL,
      mul_nonneg hL hD.le]
  let bcoef : ℕ → ℝ := fun t ↦ if β₁ t < 7 / 50 then (β₁ t) ^ 2 else 0
  have hf_le : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ,
      diagNormSq (diagInv (Hx t ω)) (VxPrev t ω) ≤
        (954 / 637) * ((diagNormSq (HhatX t ω) (x (t - 1) ω - xStar) -
            diagNormSq (HhatX t ω) (x t ω - xStar)) / η ^ 2) +
        (30528 / 3185) * diagNormSq (HhatX t ω)
          (diagMul (fun i ↦ (Hx t ω i)⁻¹ - (HhatX t ω i)⁻¹) (mX t ω)) +
        (636100 / 13377) * β₁ t * G * D / η +
        (113314 / 637) * bcoef t * (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 / δ +
        (30528 / 637) * diagNormSq (diagInv (HhatX t ω)) (gHatX t ω - VxHat t ω) +
        (159106 / 1911) * diagNormSq (diagInv (Hx t ω)) (gX (t - 1) ω - VxPrev t ω) +
        (212 / 637) * (Sy t ω / η ^ 2) +
        (if β₁ t < 7 / 50 then
          (1908 / 637) * (1 - β₁ t) * ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ / η
        else 0) := by
    intro t ht
    obtain ⟨hb0, hb1⟩ := hβ₁ t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
    filter_upwards [hVxPrev_aeG t ht] with ω hVG
    dsimp only [bcoef]
    by_cases hgood : β₁ t < 7 / 50
    · simp only [hgood, ↓reduceIte]
      have hgood_bd := primal_good_step_pointwise hδ hη hG hL hD hstep_eta hb0 hgood (Sy t ω)
        (hm_rec t ht ω) (hmHat_rec t ht ω) (hxHat_rec t ht ω) (hx_rec t ht ω)
        (fun i ↦ (hH_ge_le t ht ω i).1) (fun i ↦ (hH_ge_le t ht ω i).2.1)
        (hm_bdd t htN ω).1 (hm_bdd (t - 1) (by omega) ω).2 (hx_bdd t htN ω)
        (hmvi t ht ω) (hVxPrev_lip t ht ω) hVG (hVxHat_lip_sq t ht ω) (hSy_nn t ht ω)
      have hGD : 0 ≤ β₁ t * G * D / η := by positivity
      have hcoef := mul_le_mul_of_nonneg_right
        (show (453839 / 9555 : ℝ) ≤ 636100 / 13377 by norm_num) hGD
      linarith [show (453839 / 9555 : ℝ) * (β₁ t * G * D / η) =
          453839 / 9555 * β₁ t * G * D / η by ring,
        show (636100 / 13377 : ℝ) * (β₁ t * G * D / η) =
          636100 / 13377 * β₁ t * G * D / η by ring]
    · simp only [hgood, ↓reduceIte, mul_zero, zero_mul, zero_div, add_zero]
      have hbad := primal_bad_step_pointwise hδ hη hG hD hstep_eta (not_lt.mp hgood) (Sy t ω)
        (mCur := mX t ω) (gPrev := gX (t - 1) ω) (gHat := gHatX t ω) (VxHat := VxHat t ω)
        (hx_rec t ht ω) (fun i ↦ (hH_ge_le t ht ω i).1) (fun i ↦ (hH_ge_le t ht ω i).2.1)
        (hm_bdd t htN ω).2 (hx_bdd (t - 1) (by omega) ω) (hx_bdd t htN ω)
        (hVxPrev_lip t ht ω) hVG (hSy_nn t ht ω)
      linarith
  have hAe : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ diagNormSq (diagInv (Hx t ω)) (VxPrev t ω)) μ := fun t ht ↦ by
    refine int_bdd (C := (2 * L * D) ^ 2 / δ) ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (sm_diagNormSq_inv (m₀ := mΩ)
        (fun i ↦ (hHx_meas t ht i).mono (ℱ.le _))
        ((hVxPrev_meas t ht).mono (ℱ.le _))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (diagNormSq_nonneg
        (diagInv_nonneg fun i ↦ lt_of_lt_of_le hδ (hH_ge_le t ht ω i).1) _)]
      have h2LD : 0 ≤ 2 * L * D := by positivity
      exact (diagNormSq_inv_le_div hδ (fun i ↦ (hH_ge_le t ht ω i).1) _).trans
        (div_le_div_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (VxPrev t ω)])
          (hVxPrev_lip t ht ω)) hδ.le)
  have hB1_base : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦
      (diagNormSq (HhatX t ω) (x (t - 1) ω - xStar) -
        diagNormSq (HhatX t ω) (x t ω - xStar)) / η ^ 2) μ := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
    refine int_bdd (C := (δ + G) * (2 * D) ^ 2 / η ^ 2) ?_ (ae_of_all _ fun ω ↦ ?_)
    · have hm1 := stronglyMeasurable_diagNormSq (m₀ := mΩ) (hHhatX_meas t ht)
        (sm_sub_const (m₀ := mΩ) ((hx_meas (t - 1) (by omega)).mono (ℱ.le _)) xStar)
      have hm2 := stronglyMeasurable_diagNormSq (m₀ := mΩ) (hHhatX_meas t ht)
        (sm_sub_const (m₀ := mΩ) ((hx_meas t htN).mono (ℱ.le _)) xStar)
      exact (sm_div_const (m₀ := mΩ) (hm1.sub hm2) _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_le]
      have hb1 := diagNormSq_le_mul_norm_sq (fun i ↦ (hH_ge_le t ht ω i).2.2) (x (t - 1) ω - xStar)
      have hb2 := diagNormSq_le_mul_norm_sq (fun i ↦ (hH_ge_le t ht ω i).2.2) (x t ω - xStar)
      have hn1 := diagNormSq_nonneg (fun i ↦ (lt_of_lt_of_le hδ
        ((hH_ge_le t ht ω i).1.trans (hH_ge_le t ht ω i).2.1)).le) (x (t - 1) ω - xStar)
      have hn2 := diagNormSq_nonneg (fun i ↦ (lt_of_lt_of_le hδ
        ((hH_ge_le t ht ω i).1.trans (hH_ge_le t ht ω i).2.1)).le) (x t ω - xStar)
      have hs1 : ‖x (t - 1) ω - xStar‖ ^ 2 ≤ (2 * D) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x (t - 1) ω - xStar)]) (hx_bdd (t - 1) (by omega) ω)
      have hs2 : ‖x t ω - xStar‖ ^ 2 ≤ (2 * D) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x t ω - xStar)]) (hx_bdd t htN ω)
      have hcap : 0 ≤ (δ + G) * (2 * D) ^ 2 := by positivity
      have hdiv1 : -((δ + G) * (2 * D) ^ 2 / η ^ 2) ≤
          (diagNormSq (HhatX t ω) (x (t - 1) ω - xStar) -
            diagNormSq (HhatX t ω) (x t ω - xStar)) / η ^ 2 := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg η)
      have hdiv2 : (diagNormSq (HhatX t ω) (x (t - 1) ω - xStar) -
            diagNormSq (HhatX t ω) (x t ω - xStar)) / η ^ 2 ≤
          (δ + G) * (2 * D) ^ 2 / η ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg η)
      exact ⟨hdiv1, hdiv2⟩
  have hB2_base := amsgrad_primal_b2_int (mX := mX) (gX := gX) (gHatX := gHatX)
    (Hx := Hx) (HhatX := HhatX) μ hδ hG hβ₂0 hβ₂1 hm_meas hHx_meas hHhatX_meas
    hgX_bdd hgHatX_bdd hHx_eq hHhatX_eq (fun t ht ω ↦ (hm_bdd t ht ω).1)
  obtain ⟨hB4e, hT_U⟩ := primal_block_t_U (x := x) (xHat := xHat) (mX := mX) (mHatX := mHatX)
    (gX := gX) (gHatX := gHatX) (VxPrev := VxPrev) (VxHat := VxHat) (Hx := Hx)
    μ ℱ β₁ M hδ hη.le hG hL hD.le hstep_eta hβ₁
    hY_nn hY_int hY_sum hmHat0 hm_rec hmHat_rec hxHat_rec hmHat_meas hgX_meas hgHatX_meas
    hVxPrev_meas hVxHat_meas (fun t ht ω i ↦ (hH_ge_le t ht ω i).1)
    (fun t ht ω ↦ (hm_bdd t ht ω).2) hgX_bdd hgHatX_bdd hVxPrev_lip hVxPrev_aeG
    hVxHat_lip hVxHat_aeG hvar_prev hvar_hat
  obtain ⟨herr_hat_int, hT_err_hat⟩ := primal_block_t_err_hat (gHatX := gHatX)
    (VxHat := VxHat) (HhatX := HhatX) μ ℱ M hδ
    (fun t ht ω i ↦ (hH_ge_le t ht ω i).1.trans (hH_ge_le t ht ω i).2.1)
    hY_int hHhatX_meas hgHatX_meas hVxHat_meas hgHatX_bdd hVxHat_aeG hvar_hat
  obtain ⟨herr_prev_int, hT_err_prev⟩ := primal_block_t_err_prev (gX := gX)
    (VxPrev := VxPrev) (Hx := Hx) μ ℱ M hδ
    (fun t ht ω i ↦ (hH_ge_le t ht ω i).1)
    hHx_meas hgX_meas hVxPrev_meas hgX_bdd hVxPrev_aeG hvar_prev
  have hB8e : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ if β₁ t < 7 / 50 then
      (1908 / 637) * (1 - β₁ t) * ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ / η else 0) μ :=
    fun t ht ↦ by
      by_cases hgood : β₁ t < 7 / 50
      · simp only [hgood, ↓reduceIte]
        have hdx : ∀ ω, ‖xHat t ω - xStar‖ ≤ 2 * D + η * G / δ := fun ω ↦ by
          have ht1 := (Finset.mem_Icc.mp ht).1
          have htN := (Finset.mem_Icc.mp ht).2
          have h2 : ‖xHat t ω - x (t - 1) ω‖ ≤ η * G / δ := by
            rw [hxHat_rec t ht ω, add_sub_cancel_left]
            exact (norm_smul_diagMul_diagInv_le hδ hη.le
              (fun i ↦ (hH_ge_le t ht ω i).1) _).trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hm_bdd t htN ω).1 hη.le) hδ.le)
          calc ‖xHat t ω - xStar‖
              = ‖(xHat t ω - x (t - 1) ω) + (x (t - 1) ω - xStar)‖ := by congr 1; abel
            _ ≤ ‖xHat t ω - x (t - 1) ω‖ + ‖x (t - 1) ω - xStar‖ := norm_add_le _ _
            _ ≤ η * G / δ + 2 * D := add_le_add h2 (hx_bdd (t - 1) (by omega) ω)
            _ = 2 * D + η * G / δ := by ring
        let R := 2 * D + η * G / δ
        let C := |(1908 / 637 : ℝ) * (1 - β₁ t) / η| * R
        refine ((integrable_const (C * (3 * L * D + 2 * G + 1))).add
          ((hY_int t ht).const_mul C)).mono' ?_ ?_
        · have hm : StronglyMeasurable
              (fun ω ↦ ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ) :=
            ((hgHatX_meas t ht).sub ((hVxHat_meas t ht).mono (ℱ.le _))).inner
              (sm_sub_const (m₀ := mΩ) (hxHat_meas t ht) xStar)
          exact (sm_div_const (m₀ := mΩ) (hm.const_mul _) _).aestronglyMeasurable
        · filter_upwards [hVxHat_aeG t ht] with ω _
          have h1 : ‖gHatX t ω - VxHat t ω‖ ≤ 3 * L * D + 2 * G + Y t ω := by
            linarith [norm_sub_le (gHatX t ω) (VxHat t ω), hgHatX_bdd t ht ω]
          have hY1 : Y t ω ≤ 1 + (Y t ω) ^ 2 := by nlinarith [sq_nonneg (Y t ω - 1)]
          have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
          have h2 : |⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ| ≤
              R * (3 * L * D + 2 * G + 1) + R * (Y t ω) ^ 2 :=
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hdx ω) (norm_nonneg _))).trans
              ((mul_le_mul_of_nonneg_right
                (show ‖gHatX t ω - VxHat t ω‖ ≤ 3 * L * D + 2 * G + (1 + (Y t ω) ^ 2) by linarith)
                hR_nn).trans_eq (by ring))
          rw [show (1908 / 637 : ℝ) * (1 - β₁ t) *
              ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ / η =
            ((1908 / 637) * (1 - β₁ t) / η) *
              ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ by ring,
            Real.norm_eq_abs, abs_mul]
          dsimp only [Pi.add_apply, C]
          exact (mul_le_mul_of_nonneg_left h2
            (abs_nonneg ((1908 / 637 : ℝ) * (1 - β₁ t) / η))).trans_eq (by ring)
      · simp only [hgood, ↓reduceIte]; exact integrable_zero _ _ _
  have hint_step : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, diagNormSq (diagInv (Hx t ω)) (VxPrev t ω) ∂μ ≤
        (954 / 637) * ∫ ω, ((diagNormSq (HhatX t ω) (x (t - 1) ω - xStar) -
            diagNormSq (HhatX t ω) (x t ω - xStar)) / η ^ 2) ∂μ +
        (30528 / 3185) * ∫ ω, diagNormSq (HhatX t ω)
          (diagMul (fun i ↦ (Hx t ω i)⁻¹ - (HhatX t ω i)⁻¹) (mX t ω)) ∂μ +
        (636100 / 13377) * β₁ t * G * D / η +
        ((113314 / 637) * bcoef t / δ) *
          ∫ ω, (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ∂μ +
        (30528 / 637) * ∫ ω, diagNormSq (diagInv (HhatX t ω)) (gHatX t ω - VxHat t ω) ∂μ +
        (159106 / 1911) * ∫ ω, diagNormSq (diagInv (Hx t ω)) (gX (t - 1) ω - VxPrev t ω) ∂μ +
        (212 / 637) * ∫ ω, Sy t ω / η ^ 2 ∂μ := by
    intro t ht
    have hB1e := (hB1_base t ht).const_mul (954 / 637 : ℝ)
    have hB2e := (hB2_base t ht).const_mul (30528 / 3185 : ℝ)
    have hB5e := (herr_hat_int t ht).const_mul (30528 / 637 : ℝ)
    have hB6e := (herr_prev_int t ht).const_mul (159106 / 1911 : ℝ)
    have hB7e := (hSy_int t ht).const_mul (212 / 637 : ℝ)
    have hsum1 := int_add hB1e hB2e
    have hsum2 := int_add hsum1 (integrable_const ((636100 / 13377 : ℝ) * β₁ t * G * D / η))
    have hsum3 := int_add hsum2 (hB4e t ht)
    have hsum4 := int_add hsum3 hB5e
    have hsum5 := int_add hsum4 hB6e
    have hsum6 := int_add hsum5 hB7e
    have hmono := integral_mono_ae (hAe t ht) (int_add hsum6 (hB8e t ht)) (hf_le t ht)
    rw [integral_add hsum6 (hB8e t ht), integral_add hsum5 hB7e, integral_add hsum4 hB6e,
      integral_add hsum3 hB5e, integral_add hsum2 (hB4e t ht),
      integral_add hsum1 (integrable_const _), integral_add hB1e hB2e] at hmono
    have hB8_zero : ∫ ω, (if β₁ t < 7 / 50 then
        (1908 / 637) * (1 - β₁ t) * ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ / η else 0) ∂μ =
        0 := by
      by_cases hgood : β₁ t < 7 / 50
      · simp only [hgood, ↓reduceIte]
        rw [show (fun ω ↦ (1908 / 637) * (1 - β₁ t) *
            ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ / η) =
          fun ω ↦ ((1908 / 637) * (1 - β₁ t) / η) *
            ⟪gHatX t ω - VxHat t ω, xHat t ω - xStar⟫_ℝ by ext ω; ring,
          integral_const_mul, hcross_zero t ht, mul_zero]
      · simp [hgood]
    rw [hB8_zero, add_zero] at hmono
    simp only [integral_const, probReal_univ, one_smul] at hmono
    have heq4 : ∫ ω, (113314 / 637) * bcoef t *
          (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 / δ ∂μ =
        ((113314 / 637) * bcoef t / δ) *
          ∫ ω, (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ∂μ := by
      rw [show (fun ω ↦ (113314 / 637) * bcoef t *
            (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 / δ) =
          fun ω ↦ ((113314 / 637) * bcoef t / δ) *
            (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 by ext ω; ring, integral_const_mul]
    rw [integral_const_mul, integral_const_mul, heq4, integral_const_mul, integral_const_mul,
      integral_const_mul] at hmono
    exact hmono
  have hsum_A : ∑ t ∈ Finset.Icc 1 N, ∫ ω, diagNormSq (diagInv (Hx t ω)) (VxPrev t ω) ∂μ ≤
      (954 / 637) * ∑ t ∈ Finset.Icc 1 N, ∫ ω, ((diagNormSq (HhatX t ω) (x (t - 1) ω - xStar) -
        diagNormSq (HhatX t ω) (x t ω - xStar)) / η ^ 2) ∂μ +
      (30528 / 3185) * ∑ t ∈ Finset.Icc 1 N, ∫ ω, diagNormSq (HhatX t ω)
        (diagMul (fun i ↦ (Hx t ω i)⁻¹ - (HhatX t ω i)⁻¹) (mX t ω)) ∂μ +
      (636100 / 13377) * G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      ∑ t ∈ Finset.Icc 1 N, ((113314 / 637) * bcoef t / δ) *
        ∫ ω, (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ∂μ +
      (30528 / 637) * ∑ t ∈ Finset.Icc 1 N,
        ∫ ω, diagNormSq (diagInv (HhatX t ω)) (gHatX t ω - VxHat t ω) ∂μ +
      (159106 / 1911) * ∑ t ∈ Finset.Icc 1 N,
        ∫ ω, diagNormSq (diagInv (Hx t ω)) (gX (t - 1) ω - VxPrev t ω) ∂μ +
      (212 / 637) * ∑ t ∈ Finset.Icc 1 N, ∫ ω, Sy t ω / η ^ 2 ∂μ := by
    have hs := Finset.sum_le_sum hint_step
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hbeta_eq : ∑ t ∈ Finset.Icc 1 N, (636100 / 13377 : ℝ) * β₁ t * G * D / η =
        (636100 / 13377) * G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hbeta_eq]
  have hx_eq_iter : ∀ ω t, t ≤ N →
      x t ω = amsgradEGIter η δ β₁ β₂ (x 0 ω) (gX · ω) (gHatX · ω) t := by
    intro ω t ht
    induction t with
    | zero => rw [amsgradEGIter_zero]
    | succ r ih =>
      have hrs : r + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, ht⟩
      rw [hx_rec (r + 1) hrs ω, Nat.add_sub_cancel, amsgradEGIter_succ, ih (by omega),
        hHhatX_eq (r + 1) hrs ω, (hm_eq ω ht).2]
  have hT1 := amsgrad_primal_T1 (x := x) (gX := gX) (gHatX := gHatX) (HhatX := HhatX)
    hN hδ hG hβ₂0 hβ₂1 hx_eq_iter hHhatX_eq hgX_bdd hgHatX_bdd hx_bdd hB1_base
  have hT2 := amsgrad_primal_T2 (mX := mX) (gX := gX) (gHatX := gHatX) (Hx := Hx) (HhatX := HhatX)
    hδ hG hβ₂0 hβ₂1 hβ₁ (fun ω {_} hk ↦ (hm_eq ω hk).1)
    hHx_eq hHhatX_eq hgX_bdd hgHatX_bdd hB2_base
  have hsum_inv_bd : ∑ t ∈ Finset.Icc 1 N, ∫ ω, diagNormSq (diagInv (Hx t ω)) (VxPrev t ω) ∂μ ≤
      6 * (n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2 +
      12 * (n₁ : ℝ) * G ^ 2 * (δ + G) / δ ^ 2 +
      150 * σ ^ 2 / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
      48 * G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      (212 / 637) * C_Sy + (13880965 / 684775) / δ * C_Y := by
    have hm1 := mul_le_mul_of_nonneg_left hT1 (show (0 : ℝ) ≤ 954 / 637 by norm_num)
    have hm2 := mul_le_mul_of_nonneg_left hT2 (show (0 : ℝ) ≤ 30528 / 3185 by norm_num)
    have hm3 := mul_le_mul_of_nonneg_left hT_err_hat (show (0 : ℝ) ≤ 30528 / 637 by norm_num)
    have hm4 := mul_le_mul_of_nonneg_left hT_err_prev (show (0 : ℝ) ≤ 159106 / 1911 by norm_num)
    have hm5 := mul_le_mul_of_nonneg_left hSy_sum (show (0 : ℝ) ≤ 212 / 637 by norm_num)
    have hD_nn : 0 ≤ (n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2 := by positivity
    have hG_nn : 0 ≤ (n₁ : ℝ) * G ^ 2 * (δ + G) / δ ^ 2 := by positivity
    have hS_nn : 0 ≤ σ ^ 2 / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hB_nn : 0 ≤ G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦ (hβ₁ t ht).1)
    have hc1 := mul_le_mul_of_nonneg_right (show (3816 / 637 : ℝ) ≤ 6 by norm_num) hD_nn
    have hc2 := mul_le_mul_of_nonneg_right (show (30528 / 3185 : ℝ) ≤ 12 by norm_num) hG_nn
    have hc3 := mul_le_mul_of_nonneg_right (show (636100 / 13377 : ℝ) ≤ 48 by norm_num) hB_nn
    have hc4 := mul_le_mul_of_nonneg_right
      (show (30528 / 637 + 159106 / 1911 + (56657 / 13975) * 3 : ℝ) ≤ 150 by norm_num) hS_nn
    linarith [show (954 / 637 : ℝ) * (4 * (n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2) =
        (3816 / 637) * ((n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2) by ring,
      show 6 * (n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2 =
        6 * ((n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2) by ring,
      show 12 * (n₁ : ℝ) * G ^ 2 * (δ + G) / δ ^ 2 =
        12 * ((n₁ : ℝ) * G ^ 2 * (δ + G) / δ ^ 2) by ring,
      show (636100 / 13377 : ℝ) * G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t =
        (636100 / 13377) * (G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t) by ring,
      show 48 * G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t =
        48 * (G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t) by ring,
      show 150 * σ ^ 2 / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) =
        150 * (σ ^ 2 / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ)) by ring,
      show (56657 / 13975 : ℝ) / δ * (3 * (σ ^ 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ)) +
          5 * C_Y) =
        ((56657 / 13975) * 3) * (σ ^ 2 / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ)) +
          (13880965 / 684775) / δ * C_Y by ring]
  have hVx_sq_le : ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖VxPrev t ω‖ ^ 2 ∂μ ≤
      (δ + G) * ∑ t ∈ Finset.Icc 1 N, ∫ ω, diagNormSq (diagInv (Hx t ω)) (VxPrev t ω) ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hV_int : Integrable (fun ω ↦ ‖VxPrev t ω‖ ^ 2) μ := by
      refine int_bdd (C := (2 * L * D) ^ 2) ?_ (ae_of_all _ fun ω ↦ by
        have h2LD : 0 ≤ 2 * L * D := by positivity
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg (VxPrev t ω)]) (hVxPrev_lip t ht ω))
      exact (sm_pow_two ((hVxPrev_meas t ht).mono (ℱ.le _)).norm).aestronglyMeasurable
    have hmono := integral_mono hV_int ((hAe t ht).const_mul (δ + G)) fun ω ↦ by
      have h1 := div_le_diagNormSq_inv (fun i ↦ lt_of_lt_of_le hδ (hH_ge_le t ht ω i).1)
        (fun i ↦ (hH_ge_le t ht ω i).2.1.trans (hH_ge_le t ht ω i).2.2) (VxPrev t ω)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ + G by positivity)
      simpa only [mul_div_cancel₀ _ (show δ + G ≠ 0 by positivity)] using h2
    exact hmono.trans_eq (integral_const_mul _ _)
  have h_b2_nn : 0 ≤ 108 * η ^ 2 * G ^ 2 * (δ + G) / δ * ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_left hsum_inv_bd (show 0 ≤ δ + G by positivity)
  linarith [show (δ + G) * (6 * (n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2 +
      12 * (n₁ : ℝ) * G ^ 2 * (δ + G) / δ ^ 2 +
      150 * σ ^ 2 / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
      48 * G * D / η * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      (212 / 637) * C_Sy + (13880965 / 684775) / δ * C_Y) =
      6 * (n₁ : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 +
      12 * (n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 +
      150 * σ ^ 2 * (δ + G) / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
      48 * G * D * (δ + G) / η * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      (212 / 637) * (δ + G) * C_Sy +
      (13880965 / 684775) * ((δ + G) / δ) * C_Y by ring]

end PrimalBlockEngine

end Papers.arxiv_2109_14213
