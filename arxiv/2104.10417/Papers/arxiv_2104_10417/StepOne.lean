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

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Papers.arxiv_2104_10417.PhiEpsProperties

import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_10417.MoscoTheory
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Step 1: Maximal Monotonicity of `𝒜^0` and Coincidence `𝒜^0 = ∂Φ_{α,β}`

This module proves the second half of Step 1 (`(𝒜^0 + I_H)H = H`, `\eqref{claim4-01}`--
`\eqref{claim4-14}`) and concludes `𝒜^0 = ∂Φ_{α,β}` in `H × H` via Minty's theorem from Section 4
of Shodai Kubota, *Subdifferential decomposition of 1D-regularized total variation with
nonhomogeneous coefficients* (`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.surjective_id_add_opA0`: surjectivity `(𝒜^0 + I_H)H = H` obtained by
  solving `θ^ε + 𝒜^ε θ^ε = h` and passing to the limit `ε → 0` (`\eqref{claim4-01}`--
  `\eqref{claim4-13}`).
* `Papers.arxiv_2104_10417.opA0_eq_subdifferential_phiAlphaBeta`: Step 1 coincidence
  `𝒜^0 = ∂Φ_{α,β}` in `H × H`.

## Source correspondence

* `main.tex`:
  * Section 4, Step 1 (`\eqref{claim4-01}`--`\eqref{claim4-13}`): `surjective_id_add_opA0`,
    `opA0_eq_subdifferential_phiAlphaBeta`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Second Half of Step 1: `(𝒜^0 + I_H)H = H` and `𝒜^0 = ∂Φ_{α,β}` -/

section StepOneSurjectivity

/-- **Step 1, Part 2 (`\eqref{claim4-01}`--`\eqref{claim4-14}`)**: the operator `𝒜^0 + I_H` is
surjective on `H = L²(-L, L)`. -/
theorem surjective_id_add_opA0 {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (h : HSpace L) :
    ∃ θ : HSpace L, h - θ ∈ opA0 α β θ := by
  obtain ⟨αmax, _, hα_ae⟩ := hcoeff.exists_ae_alpha_bounds
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hβmin_pos hx.1)]
    exact hx.2
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  have hfin_om : IsFiniteMeasure (volume.restrict ((omegaInterval L : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos one_pos (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hproper : ∀ n : ℕ, VariationalAnalysis.IsProperPotential (phiEps α β (ε n)) := fun n ↦
    ⟨phiEps_ne_bot hcoeff (ε n), ⟨0, phiEps_zero_ne_top α β (ε n)⟩⟩
  let θEps : ℕ → HSpace L := fun n ↦ VariationalAnalysis.proximalOp (phiEps α β (ε n)) 1 h
  have hsub_eps : ∀ n : ℕ,
      h - θEps n ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (phiEps α β (ε n)) (θEps n) := by
    intro n
    have h1 := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      (hproper n) (phiEps_convex hcoeff (hε_pos n)) (lowerSemicontinuous_phiEps hcoeff (hε_pos n))
      zero_lt_one h
    simpa [θEps] using h1
  have hex_eps : ∀ n : ℕ, ∃ (u : VSpace L) (flux : VSpace L),
      TauCeti.W1p.value u = θEps n ∧
      flux ∈ V0Space L ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value flux x =
          TauCeti.W1p.value α x * fEpsDeriv (ε n) (TauCeti.W1p.gradient u x) +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        (h - θEps n) x = -TauCeti.W1p.gradient flux x) := fun n ↦
    (opAEpsGraph_iff_mem_subdifferential_phiEps hcoeff (hε_pos n) (θEps n) (h - θEps n)).2
      (hsub_eps n)
  choose uEps fluxEps huEps_val hfluxEps_v0 hfluxEps_val hfluxEps_grad using hex_eps
  -- Energy estimate (`\eqref{claim4-03}`)
  have henergy_bound : ∀ n : ℕ,
      (1 / 2 : ℝ) * ‖θEps n‖ ^ 2 +
        (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps n) x) ^ 2) ≤
      (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    intro n
    have hibp :=
      integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL (uEps n) (hfluxEps_v0 n)
    have hpair : ⟪h - θEps n, θEps n⟫_ℝ =
        ∫ x in Ioo (-L) L,
          (TauCeti.W1p.value α x * fEpsDeriv (ε n) (TauCeti.W1p.gradient (uEps n) x) +
            TauCeti.W1p.value β x * TauCeti.W1p.gradient (uEps n) x) *
            TauCeti.W1p.gradient (uEps n) x := by
      rw [inner_hSpace_eq_integral]
      have h1 : ∫ x in Ioo (-L) L, (h - θEps n) x * θEps n x =
          -∫ x in Ioo (-L) L,
            TauCeti.W1p.value (uEps n) x * TauCeti.W1p.gradient (fluxEps n) x := by
        rw [← MeasureTheory.integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hfluxEps_grad n] with x hx
        have hux : (θEps n : ℝ → ℝ) x = (TauCeti.W1p.value (uEps n) : ℝ → ℝ) x := by
          rw [← huEps_val n]
          rfl
        rw [hux, hx]
        ring
      rw [h1, hibp, neg_neg]
      refine integral_congr_ae ?_
      filter_upwards [hfluxEps_val n] with x hfv
      rw [hfv]
      ring
    have hint1 : Integrable (fun x ↦
        TauCeti.W1p.value α x * fEpsDeriv (ε n) (TauCeti.W1p.gradient (uEps n) x) *
          TauCeti.W1p.gradient (uEps n) x)
        (volume.restrict (Ioo (-L) L)) := by
      have hcont_d : Continuous (fEpsDeriv (ε n)) := by
        have h1 : fEpsDeriv (ε n) = fun y ↦ y / Real.sqrt ((ε n) ^ 2 + y ^ 2) :=
          funext fun y ↦ fEpsDeriv_def (ε n) y
        rw [h1]
        exact continuous_id.div (continuous_const.add (continuous_id.pow 2)).sqrt
          (fun s ↦ (Real.sqrt_pos.2 (by positivity)).ne')
      have hm1 : AEStronglyMeasurable
          (fun x ↦ TauCeti.W1p.value α x * fEpsDeriv (ε n) (TauCeti.W1p.gradient (uEps n) x))
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.aestronglyMeasurable _).mul
          (hcont_d.measurable.comp_aemeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (uEps n))).aemeasurable
            ).aestronglyMeasurable
      have hm2 : MemLp (fun x ↦
          TauCeti.W1p.value α x * fEpsDeriv (ε n) (TauCeti.W1p.gradient (uEps n) x)) 2
          (volume.restrict (Ioo (-L) L)) := by
        refine memLp_two_of_ae_abs_le hm1 αmax ?_
        filter_upwards [hα_ae] with x hxα
        rw [abs_mul, abs_of_nonneg hxα.1]
        exact (mul_le_of_le_one_right hxα.1 (abs_fEpsDeriv_le_one (ε n) _)).trans hxα.2
      exact hm2.integrable_mul (Lp.memLp (TauCeti.W1p.gradient (uEps n)))
    have hint2 : Integrable (fun x ↦
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps n) x) ^ 2)
        (volume.restrict (Ioo (-L) L)) :=
      ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
        (Lp.memLp (TauCeti.W1p.gradient (uEps n)))).integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient (uEps n)))).congr
        (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
    have hsplit : ∫ x in Ioo (-L) L,
        (TauCeti.W1p.value α x * fEpsDeriv (ε n) (TauCeti.W1p.gradient (uEps n) x) +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient (uEps n) x) *
          TauCeti.W1p.gradient (uEps n) x =
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEpsDeriv (ε n) (TauCeti.W1p.gradient (uEps n) x) *
            TauCeti.W1p.gradient (uEps n) x) +
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps n) x) ^ 2) := by
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards with x
      ring
    have halpha_nonneg : 0 ≤ ∫ x in Ioo (-L) L,
        TauCeti.W1p.value α x * fEpsDeriv (ε n) (TauCeti.W1p.gradient (uEps n) x) *
          TauCeti.W1p.gradient (uEps n) x := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hα_ae] with x hxα
      have hpos_f : 0 < fEps (ε n) (TauCeti.W1p.gradient (uEps n) x) :=
        lt_of_lt_of_le (hε_pos n) (by
          rw [fEps_def]
          have hsq : (ε n) ^ 2 ≤ (ε n) ^ 2 + (TauCeti.W1p.gradient (uEps n) x) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
          simpa [Real.sqrt_sq (hε_pos n).le] using Real.sqrt_le_sqrt hsq)
      have hy_prod : 0 ≤ fEpsDeriv (ε n) (TauCeti.W1p.gradient (uEps n) x) *
          TauCeti.W1p.gradient (uEps n) x := by
        rw [fEpsDeriv_def, div_mul_eq_mul_div, ← sq]
        exact div_nonneg (sq_nonneg _) hpos_f.le
      rw [mul_assoc]
      exact mul_nonneg hxα.1 hy_prod
    have hinner_id : ⟪h - θEps n, θEps n⟫_ℝ = ⟪h, θEps n⟫_ℝ - ‖θEps n‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hcs : ⟪h, θEps n⟫_ℝ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 + (1 / 2 : ℝ) * ‖θEps n‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm h (θEps n)
      have h2 := le_abs_self ⟪h, θEps n⟫_ℝ
      nlinarith [sq_nonneg (‖h‖ - ‖θEps n‖)]
    linarith
  -- Uniform `VSpace L` bound and Rellich--Kondrachov subsequence (`\eqref{claim4-05}`)
  have hu_bdd : Bornology.IsBounded (range uEps) := by
    refine isBounded_iff_forall_norm_le.2
      ⟨‖h‖ + Real.sqrt (‖h‖ ^ 2 / βmin), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hnorm_u := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (uEps n)
    have hβ_int_nn : 0 ≤ ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps n) x) ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hβ_ae] with x hx
      exact mul_nonneg (le_trans hβmin_pos.le hx.1) (sq_nonneg _)
    have hval_le : ‖TauCeti.W1p.value (uEps n)‖ ≤ ‖h‖ := by
      rw [huEps_val n]
      have hsq : ‖θEps n‖ ^ 2 ≤ ‖h‖ ^ 2 := by linarith [henergy_bound n]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hgrad_sq : ‖TauCeti.W1p.gradient (uEps n)‖ ^ 2 ≤ ‖h‖ ^ 2 / βmin := by
      have hnorm_sq : ‖TauCeti.W1p.gradient (uEps n)‖ ^ 2 =
          ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (uEps n) x) ^ 2 := by
        let gn : HSpace L := TauCeti.W1p.gradient (uEps n)
        change ‖gn‖ ^ 2 = ∫ x in Ioo (-L) L, (gn x) ^ 2
        rw [← real_inner_self_eq_norm_sq, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards with x
        ring
      have hdiff_mem := Lp.memLp (TauCeti.W1p.gradient (uEps n))
      have hint_lhs : Integrable (fun x ↦ (TauCeti.W1p.gradient (uEps n) x) ^ 2)
          (volume.restrict (Ioo (-L) L)) :=
        (hdiff_mem.integrable_mul hdiff_mem).congr (ae_of_all _ fun x ↦ by simp [sq])
      have hint_rhs : Integrable (fun x ↦ βmin⁻¹ * (TauCeti.W1p.value β x *
          (TauCeti.W1p.gradient (uEps n) x) ^ 2)) (volume.restrict (Ioo (-L) L)) :=
        (((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs hdiff_mem).integrable_mul
          hdiff_mem).congr (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])).const_mul βmin⁻¹
      have hmono : ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (uEps n) x) ^ 2 ≤
          βmin⁻¹ * ∫ x in Ioo (-L) L, TauCeti.W1p.value β x *
            (TauCeti.W1p.gradient (uEps n) x) ^ 2 := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [hβ_ae] with x hx
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv_mul₀ hβmin_pos).2 hx.1)
      have h2r : ∫ x in Ioo (-L) L, TauCeti.W1p.value β x *
          (TauCeti.W1p.gradient (uEps n) x) ^ 2 ≤ ‖h‖ ^ 2 := by
        linarith [henergy_bound n, sq_nonneg ‖θEps n‖]
      have hmul := mul_le_mul_of_nonneg_left h2r (inv_nonneg.2 hβmin_pos.le)
      rw [div_eq_inv_mul]
      linarith
    have hgrad_le : ‖TauCeti.W1p.gradient (uEps n)‖ ≤ Real.sqrt (‖h‖ ^ 2 / βmin) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hgrad_sq
    linarith
  obtain ⟨u₀, φ, hφ, _, hval_strong, hgrad_weak⟩ :=
    exists_subseq_weak_vSpace_and_strong_hSpace hL hu_bdd
  let θ₀ : HSpace L := TauCeti.W1p.value u₀
  have hθ_sub_lim : Tendsto (fun k ↦ θEps (φ k)) atTop (𝓝 θ₀) := by
    have heq : (fun k ↦ θEps (φ k)) = fun k ↦ TauCeti.W1p.value (uEps (φ k)) :=
      funext fun k ↦ (huEps_val (φ k)).symm
    rw [heq]
    exact hval_strong
  -- Attouch Mosco subdifferential closure (`\eqref{claim4-06}`)
  have hMosco_sub : TauCeti.TendstoMosco (fun k ↦ phiEps α β (ε (φ k))) (phiAlphaBeta hL α β) :=
    tendstoMosco_phiEps hcoeff (fun k ↦ hε_pos (φ k)) (hε_lim.comp hφ.tendsto_atTop)
  have hwStar_weak : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (h - θEps (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (HSpace L) (h - θ₀))) :=
    ((toWeakSpaceCLM ℝ (HSpace L)).continuous.tendsto _).comp
      (tendsto_const_nhds.sub hθ_sub_lim)
  obtain ⟨_, hphi_energy_lim⟩ := tendsto_subdifferential_of_tendstoMosco
    (phiAlphaBeta_ne_bot hcoeff) ⟨0, by rw [phiAlphaBeta_zero hcoeff]; exact EReal.coe_ne_top 0⟩
    hMosco_sub (fun k ↦ hsub_eps (φ k)) hθ_sub_lim hwStar_weak
  -- Weighted `L²` gradient energy convergence (`\eqref{claim4-07}`--`\eqref{claim4-08-1}`)
  have hphi_real_lim : Tendsto
      (fun k ↦ (∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEps (ε (φ k)) (TauCeti.W1p.gradient (uEps (φ k)) x)) +
        (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps (φ k)) x) ^ 2)
      atTop
      (𝓝 ((∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₀ x|) +
        (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2)) := by
    have heq_lhs : (fun k ↦ phiEps α β (ε (φ k)) (θEps (φ k))) =
        fun k ↦ (((∫ x in Ioo (-L) L,
            TauCeti.W1p.value α x * fEps (ε (φ k)) (TauCeti.W1p.gradient (uEps (φ k)) x)) +
          (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps (φ k)) x) ^ 2 : ℝ) : EReal) :=
      funext fun k ↦ phiEps_eq_of_value_eq α β (ε (φ k)) (huEps_val (φ k))
    have heq_rhs : phiAlphaBeta hL α β θ₀ =
        (((∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₀ x|) +
          (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2 : ℝ) : EReal) := by
      have hvα₀ : vAlpha hL α θ₀ = ((vTilde α (toW11Space u₀) : ℝ) : EReal) :=
        vAlpha_eq_vTilde_of_vSpace hcoeff u₀
      rw [phiAlphaBeta_def, hvα₀, wBeta_eq_of_value_eq β rfl, ← EReal.coe_add, vTilde_toW11Space]
    rw [heq_lhs, heq_rhs] at hphi_energy_lim
    exact EReal.tendsto_coe.1 hphi_energy_lim
  have hβ_liminf : (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2 : ℝ) : EReal) ≤
      liminf (fun k ↦ (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps (φ k)) x) ^ 2 : ℝ) : EReal)) atTop := by
    have hθ_weak : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (θEps (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (HSpace L) θ₀)) :=
      ((toWeakSpaceCLM ℝ (HSpace L)).continuous.tendsto _).comp hθ_sub_lim
    have hw_lsc := TauCeti.isWeakSeqLowerSemicontinuous_iff.1
      (isWeakSeqLowerSemicontinuous_wBeta hcoeff) hθ_weak
    rw [wBeta_eq_of_value_eq β rfl] at hw_lsc
    have heq_w : (fun k ↦ wBeta β (θEps (φ k))) =
        fun k ↦ (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps (φ k)) x) ^ 2 : ℝ) : EReal) :=
      funext fun k ↦ wBeta_eq_of_value_eq β (huEps_val (φ k))
    rw [heq_w] at hw_lsc
    exact hw_lsc
  have hα_liminf : ((∫ x in Ioo (-L) L,
      TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₀ x| : ℝ) : EReal) ≤
      liminf (fun k ↦ ((∫ x in Ioo (-L) L,
        TauCeti.W1p.value α x * fEps (ε (φ k)) (TauCeti.W1p.gradient (uEps (φ k)) x) : ℝ) :
        EReal)) atTop := by
    have hθ_weak : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (θEps (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (HSpace L) θ₀)) :=
      ((toWeakSpaceCLM ℝ (HSpace L)).continuous.tendsto _).comp hθ_sub_lim
    have hv_lsc := TauCeti.isWeakSeqLowerSemicontinuous_iff.1
      (isWeakSeqLowerSemicontinuous_vAlpha hL α) hθ_weak
    rw [vAlpha_eq_vTilde_of_vSpace hcoeff u₀, vTilde_toW11Space] at hv_lsc
    have hint_abs : ∀ w : VSpace L,
        Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient w x|)
          (volume.restrict (Ioo (-L) L)) := fun w ↦
      (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) αmax
        (by filter_upwards [hα_ae] with x hx; exact (abs_of_nonneg hx.1).le.trans hx.2)
        (Lp.memLp (TauCeti.W1p.gradient w)).norm).integrable (by norm_num)
    have hint_feps : ∀ (r : ℝ) (w : VSpace L),
        Integrable (fun x ↦ TauCeti.W1p.value α x * fEps r (TauCeti.W1p.gradient w x))
          (volume.restrict (Ioo (-L) L)) := fun r w ↦ by
      have hcont_r : Continuous (fEps r) := by
        have h1 : fEps r = fun y ↦ Real.sqrt (r ^ 2 + y ^ 2) := funext fun y ↦ fEps_def r y
        rw [h1]
        exact (continuous_const.add (continuous_id.pow 2)).sqrt
      have hgw_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient w x‖)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable (by norm_num)
      refine Integrable.mono'
        (hgw_norm.const_mul αmax |>.add
          ((integrable_const (1 : ℝ)).const_mul (αmax * |r|)))
        ((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
          (hcont_r.aestronglyMeasurable.comp_aemeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)).aemeasurable)) ?_
      filter_upwards [hα_ae] with x hxα
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_of_nonneg (fEps_nonneg r _)]
      have hfe := fEps_le_abs_add_abs r (TauCeti.W1p.gradient w x)
      rw [Real.norm_eq_abs]
      nlinarith [hxα.1, hxα.2, abs_nonneg (TauCeti.W1p.gradient w x), abs_nonneg r]
    have hle_k : ∀ k : ℕ,
        vAlpha hL α (θEps (φ k)) ≤
        ((∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEps (ε (φ k)) (TauCeti.W1p.gradient (uEps (φ k)) x) : ℝ) :
          EReal) := by
      intro k
      rw [← huEps_val (φ k), vAlpha_eq_vTilde_of_vSpace hcoeff (uEps (φ k)),
        vTilde_toW11Space, EReal.coe_le_coe_iff]
      refine integral_mono_ae (hint_abs _) (hint_feps _ _) ?_
      filter_upwards [hα_ae] with x hxα
      exact mul_le_mul_of_nonneg_left (abs_le_fEps _ _) hxα.1
    exact hv_lsc.trans (liminf_le_liminf (Eventually.of_forall hle_k))
  -- Squeeze `∫ β (∂_x u_k)² → ∫ β (∂_x u₀)²` (`\eqref{claim4-07}`)
  have hβ_energy_lim : Tendsto
      (fun k ↦ ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps (φ k)) x) ^ 2)
      atTop
      (𝓝 (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2)) := by
    set A₀ := ∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₀ x|
    set B₀ := (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2
    let A : ℕ → ℝ := fun k ↦ ∫ x in Ioo (-L) L,
      TauCeti.W1p.value α x * fEps (ε (φ k)) (TauCeti.W1p.gradient (uEps (φ k)) x)
    let B : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps (φ k)) x) ^ 2
    have hB_lim : Tendsto B atTop (𝓝 B₀) := by
      refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · have hlt : (r : EReal) < liminf (fun k ↦ (B k : EReal)) atTop :=
          (EReal.coe_lt_coe_iff.2 hr).trans_le hβ_liminf
        exact (eventually_lt_of_lt_liminf hlt).mono fun _ h ↦ EReal.coe_lt_coe_iff.1 h
      · set δ := (r - B₀) / 2
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        have hlt_A : ((A₀ - δ : ℝ) : EReal) < liminf (fun k ↦ (A k : EReal)) atTop :=
          (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le hα_liminf
        have hev_A : ∀ᶠ k in atTop, A₀ - δ < A k :=
          (eventually_lt_of_lt_liminf hlt_A).mono fun _ h ↦ EReal.coe_lt_coe_iff.1 h
        have hev_sum : ∀ᶠ k in atTop, A k + B k < A₀ + B₀ + δ :=
          (tendsto_order.1 hphi_real_lim).2 (A₀ + B₀ + δ) (by linarith)
        filter_upwards [hev_A, hev_sum] with k hAk hABk
        have h1 : A₀ - δ < A k := hAk
        have h2 : A k + B k < A₀ + B₀ + δ := hABk
        dsimp only [δ] at h1 h2
        linarith
    have hmul2 := hB_lim.const_mul 2
    have heq_lhs : (fun k ↦ 2 * B k) =
        fun k ↦ ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient (uEps (φ k)) x) ^ 2 := by
      funext k; dsimp only [B]; ring
    have heq_rhs : 2 * B₀ =
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₀ x) ^ 2 := by
      dsimp only [B₀]; ring
    rw [heq_lhs, heq_rhs] at hmul2
    exact hmul2
  have hgrad_strong : Tendsto (fun k ↦ (TauCeti.W1p.gradient (uEps (φ k)) : HSpace L)) atTop
      (𝓝 (TauCeti.W1p.gradient u₀)) :=
    tendsto_gradient_of_weighted_norm_sq_tendsto hcoeff hgrad_weak hβ_energy_lim
  -- Weak `L²` compactness for `ϖ^* ∈ Sgn(∂_x u₀)` (`\eqref{claim4-10}`--`\eqref{claim4-11}`)
  have hg_mem : ∀ k : ℕ, MemLp
      (fun x ↦ fEpsDeriv (ε (φ k)) (TauCeti.W1p.gradient (uEps (φ k)) x)) 2
      (volume.restrict (Ioo (-L) L)) := by
    intro k
    have hcont_d : Continuous (fEpsDeriv (ε (φ k))) := by
      have h1 : fEpsDeriv (ε (φ k)) = fun y ↦ y / Real.sqrt ((ε (φ k)) ^ 2 + y ^ 2) :=
        funext fun y ↦ fEpsDeriv_def (ε (φ k)) y
      rw [h1]
      exact continuous_id.div (continuous_const.add (continuous_id.pow 2)).sqrt
        (fun s ↦ (Real.sqrt_pos.2 (by positivity)).ne')
    exact memLp_two_of_ae_abs_le
      (hcont_d.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (uEps (φ k)))).aemeasurable
        ).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ abs_fEpsDeriv_le_one _ _)
  let gSeq : ℕ → HSpace L := fun k ↦ toHSpace (hg_mem k)
  have hgSeq_bdd : Bornology.IsBounded (range gSeq) := by
    refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (2 * L), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hnorm_sq : ‖gSeq k‖ ^ 2 ≤ 2 * L := by
      rw [← real_inner_self_eq_norm_sq, inner_hSpace_eq_integral]
      calc ∫ x in Ioo (-L) L, gSeq k x * gSeq k x
          ≤ ∫ _ in Ioo (-L) L, (1 : ℝ) := by
            refine integral_mono_ae
              ((Lp.memLp (gSeq k)).integrable_mul (Lp.memLp (gSeq k)))
              (integrable_const (1 : ℝ)) ?_
            filter_upwards [toHSpace_ae_eq (hg_mem k)] with x hx
            rw [hx]
            have h1 := abs_le.1 (abs_fEpsDeriv_le_one (ε (φ k))
              (TauCeti.W1p.gradient (uEps (φ k)) x))
            nlinarith [h1.1, h1.2]
        _ = 2 * L := by
            rw [integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
              univ_inter, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hnorm_sq
  obtain ⟨varpi, ψ, hψ, hvarpi_weak⟩ := exists_subseq_tendsto_toWeakSpace_hSpace hgSeq_bdd
  have hvarpi_sgn : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      varpi x ∈ sgnSet (TauCeti.W1p.gradient u₀ x) :=
    ae_mem_sgnSet_of_tendsto_fEpsDeriv hL
      (fun m ↦ hε_pos (φ (ψ m)))
      ((hε_lim.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop)
      (hgrad_strong.comp hψ.tendsto_atTop)
      (fun m ↦ toHSpace_ae_eq (hg_mem (ψ m)))
      hvarpi_weak
  -- Pass to the limit in the weak PDE (`\eqref{claim4-12}`--`\eqref{claim4-13}`)
  have hm1 : MemLp (fun x ↦ TauCeti.W1p.value α x * varpi x) 2
      (volume.restrict (Ioo (-L) L)) :=
    memLp_two_bdd_mul (Lp.aestronglyMeasurable _) αmax
      (by filter_upwards [hα_ae] with x hx; exact (abs_of_nonneg hx.1).le.trans hx.2)
      (Lp.memLp varpi)
  have hm2 : MemLp (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient u₀ x) 2
      (volume.restrict (Ioo (-L) L)) :=
    memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
      (Lp.memLp (TauCeti.W1p.gradient u₀))
  let wLim : HSpace L := toHSpace (hm1.add hm2)
  have hibp_lim : ∀ η : VSpace L,
      ∫ x in Ioo (-L) L, wLim x * TauCeti.W1p.gradient η x =
        ∫ x in Ioo (-L) L, (h - θ₀) x * TauCeti.W1p.value η x := by
    intro η
    have hαη_mem : MemLp (fun x ↦ TauCeti.W1p.value α x * TauCeti.W1p.gradient η x) 2
        (volume.restrict (Ioo (-L) L)) :=
      memLp_two_bdd_mul (Lp.aestronglyMeasurable _) αmax
        (by filter_upwards [hα_ae] with x hx; exact (abs_of_nonneg hx.1).le.trans hx.2)
        (Lp.memLp (TauCeti.W1p.gradient η))
    let αη : HSpace L := toHSpace hαη_mem
    have hβη_mem : MemLp (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient η x) 2
        (volume.restrict (Ioo (-L) L)) :=
      memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
        (Lp.memLp (TauCeti.W1p.gradient η))
    let βη : HSpace L := toHSpace hβη_mem
    have hlim1 : Tendsto
        (fun m ↦ ∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * gSeq (ψ m) x * TauCeti.W1p.gradient η x)
        atTop
        (𝓝 (∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * varpi x * TauCeti.W1p.gradient η x)) := by
      have hdual := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hvarpi_weak
        (InnerProductSpace.toDual ℝ (HSpace L) αη)
      have heq_m : ∀ m : ℕ,
          (InnerProductSpace.toDual ℝ (HSpace L) αη) (gSeq (ψ m)) =
          ∫ x in Ioo (-L) L,
            TauCeti.W1p.value α x * gSeq (ψ m) x * TauCeti.W1p.gradient η x := by
        intro m
        rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [toHSpace_ae_eq hαη_mem] with x hx
        rw [hx]; ring
      have heq_0 : (InnerProductSpace.toDual ℝ (HSpace L) αη) varpi =
          ∫ x in Ioo (-L) L,
            TauCeti.W1p.value α x * varpi x * TauCeti.W1p.gradient η x := by
        rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [toHSpace_ae_eq hαη_mem] with x hx
        rw [hx]; ring
      simp_rw [heq_m, heq_0] at hdual
      exact hdual
    have hlim2 : Tendsto
        (fun m ↦ ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient (uEps (φ (ψ m))) x *
            TauCeti.W1p.gradient η x)
        atTop
        (𝓝 (∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u₀ x * TauCeti.W1p.gradient η x)) := by
      have hgrad_sub := hgrad_strong.comp hψ.tendsto_atTop
      have hcont := ((InnerProductSpace.toDual ℝ (HSpace L) βη).continuous.tendsto
        (TauCeti.W1p.gradient u₀)).comp hgrad_sub
      have heq_m : ∀ m : ℕ,
          (InnerProductSpace.toDual ℝ (HSpace L) βη)
            (TauCeti.W1p.gradient (uEps (φ (ψ m)))) =
          ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * TauCeti.W1p.gradient (uEps (φ (ψ m))) x *
              TauCeti.W1p.gradient η x := by
        intro m
        let gm : HSpace L := TauCeti.W1p.gradient (uEps (φ (ψ m)))
        change (InnerProductSpace.toDual ℝ (HSpace L) βη) gm = _
        rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [toHSpace_ae_eq hβη_mem] with x hx
        rw [hx]
        change (TauCeti.W1p.value β x * TauCeti.W1p.gradient η x) * gm x =
          TauCeti.W1p.value β x * gm x * TauCeti.W1p.gradient η x
        ring
      have heq_0 : (InnerProductSpace.toDual ℝ (HSpace L) βη) (TauCeti.W1p.gradient u₀) =
          ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u₀ x * TauCeti.W1p.gradient η x := by
        let g0 : HSpace L := TauCeti.W1p.gradient u₀
        change (InnerProductSpace.toDual ℝ (HSpace L) βη) g0 = _
        rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [toHSpace_ae_eq hβη_mem] with x hx
        rw [hx]
        change (TauCeti.W1p.value β x * TauCeti.W1p.gradient η x) * g0 x =
          TauCeti.W1p.value β x * g0 x * TauCeti.W1p.gradient η x
        ring
      have hcont' : Tendsto
          (fun m ↦ (InnerProductSpace.toDual ℝ (HSpace L) βη)
            (TauCeti.W1p.gradient (uEps (φ (ψ m)))))
          atTop (𝓝 ((InnerProductSpace.toDual ℝ (HSpace L) βη) (TauCeti.W1p.gradient u₀))) :=
        hcont
      simp_rw [heq_m, heq_0] at hcont'
      exact hcont'
    have hlim_rhs : Tendsto
        (fun m ↦ ∫ x in Ioo (-L) L, (h - θEps (φ (ψ m))) x * TauCeti.W1p.value η x)
        atTop
        (𝓝 (∫ x in Ioo (-L) L, (h - θ₀) x * TauCeti.W1p.value η x)) := by
      have hsub_lim : Tendsto (fun m ↦ h - θEps (φ (ψ m))) atTop (𝓝 (h - θ₀)) :=
        tendsto_const_nhds.sub (hθ_sub_lim.comp hψ.tendsto_atTop)
      let vη : HSpace L := TauCeti.W1p.value η
      have hcont := ((InnerProductSpace.toDual ℝ (HSpace L) vη).continuous.tendsto
        (h - θ₀)).comp hsub_lim
      have heq_m : ∀ m : ℕ,
          (InnerProductSpace.toDual ℝ (HSpace L) vη)
            (h - θEps (φ (ψ m))) =
          ∫ x in Ioo (-L) L, (h - θEps (φ (ψ m))) x * vη x := by
        intro m
        rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards with x; ring
      have heq_0 : (InnerProductSpace.toDual ℝ (HSpace L) vη) (h - θ₀) =
          ∫ x in Ioo (-L) L, (h - θ₀) x * vη x := by
        rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards with x; ring
      have hcont' : Tendsto
          (fun m ↦ (InnerProductSpace.toDual ℝ (HSpace L) vη) (h - θEps (φ (ψ m))))
          atTop (𝓝 ((InnerProductSpace.toDual ℝ (HSpace L) vη) (h - θ₀))) :=
        hcont
      simp_rw [heq_m, heq_0] at hcont'
      exact hcont'
    have heq_m : ∀ m : ℕ,
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * gSeq (ψ m) x * TauCeti.W1p.gradient η x) +
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient (uEps (φ (ψ m))) x *
            TauCeti.W1p.gradient η x) =
        ∫ x in Ioo (-L) L, (h - θEps (φ (ψ m))) x * TauCeti.W1p.value η x := by
      intro m
      let idx := φ (ψ m)
      have hibp_m :=
        integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL η (hfluxEps_v0 idx)
      have h1 : ∫ x in Ioo (-L) L, (h - θEps idx) x * TauCeti.W1p.value η x =
          -∫ x in Ioo (-L) L, TauCeti.W1p.value η x * TauCeti.W1p.gradient (fluxEps idx) x := by
        rw [← MeasureTheory.integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hfluxEps_grad idx] with x hx
        rw [hx]; ring
      have hi1 : Integrable (fun x ↦
          TauCeti.W1p.value α x * gSeq (ψ m) x * TauCeti.W1p.gradient η x)
          (volume.restrict (Ioo (-L) L)) :=
        (hαη_mem.integrable_mul (Lp.memLp (gSeq (ψ m)))).congr
          (ae_of_all _ fun x ↦ by dsimp; ring)
      have hi2 : Integrable (fun x ↦
          TauCeti.W1p.value β x * TauCeti.W1p.gradient (uEps idx) x *
            TauCeti.W1p.gradient η x)
          (volume.restrict (Ioo (-L) L)) :=
        (hβη_mem.integrable_mul (Lp.memLp (TauCeti.W1p.gradient (uEps idx)))).congr
          (ae_of_all _ fun x ↦ by dsimp; ring)
      rw [h1, hibp_m, neg_neg, ← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [hfluxEps_val idx, toHSpace_ae_eq (hg_mem (ψ m))] with x hfv hg
      rw [hfv, hg]
      ring
    have hsum_lim := hlim1.add hlim2
    simp_rw [heq_m] at hsum_lim
    have heq_0 : ∫ x in Ioo (-L) L, wLim x * TauCeti.W1p.gradient η x =
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * varpi x * TauCeti.W1p.gradient η x) +
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u₀ x * TauCeti.W1p.gradient η x) := by
      have hi1 : Integrable (fun x ↦
          TauCeti.W1p.value α x * varpi x * TauCeti.W1p.gradient η x)
          (volume.restrict (Ioo (-L) L)) :=
        (hαη_mem.integrable_mul (Lp.memLp varpi)).congr
          (ae_of_all _ fun x ↦ by dsimp; ring)
      have hi2 : Integrable (fun x ↦
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u₀ x * TauCeti.W1p.gradient η x)
          (volume.restrict (Ioo (-L) L)) :=
        (hβη_mem.integrable_mul (Lp.memLp (TauCeti.W1p.gradient u₀))).congr
          (ae_of_all _ fun x ↦ by dsimp; ring)
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [toHSpace_ae_eq (hm1.add hm2)] with x hx
      rw [hx]
      dsimp only [Pi.add_apply]
      ring
    rw [heq_0]
    exact tendsto_nhds_unique hsum_lim hlim_rhs
  obtain ⟨flux, hflux_val, hflux_grad, hflux_v0⟩ :=
    exists_vSpace_of_weak_ibp hL wLim (h - θ₀) hibp_lim
  refine ⟨θ₀, u₀, varpi, flux, rfl, Lp.aestronglyMeasurable varpi, hvarpi_sgn, hflux_v0, ?_, ?_⟩
  · filter_upwards [toHSpace_ae_eq (hm1.add hm2)] with x hx
    rw [hflux_val]; exact hx
  · filter_upwards [Lp.coeFn_neg (h - θ₀)] with x hx
    have hgx : TauCeti.W1p.gradient flux x = -(h - θ₀) x := by
      rw [hflux_grad]; exact hx
    linarith

/-- **Step 1 (`𝒜^0 = ∂Φ_{α,β}`)**: the limiting operator `𝒜^0` coincides with the convex
subdifferential `∂Φ_{α,β}` in `H × H`. -/
theorem opA0_eq_subdifferential_phiAlphaBeta {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    opA0 α β = TauCeti.subdifferential (innerₗ (HSpace L)) (phiAlphaBeta hL α β) := by
  have hmono : MonotoneOperator.IsSetMonotone (opA0 α β) := by
    intro x y u v hu hv
    exact MonotoneOperator.isSetMonotone_subdifferential (phiAlphaBeta hL α β)
      (opA0_subset_subdifferential_phiAlphaBeta hcoeff hu)
      (opA0_subset_subdifferential_phiAlphaBeta hcoeff hv)
  have hmax : MonotoneOperator.IsMaximalMonotone (opA0 α β) :=
    hmono.isMaximalMonotone_of_surjective_id_add (surjective_id_add_opA0 hcoeff)
  ext θ θStar
  exact ⟨fun h ↦ opA0_subset_subdifferential_phiAlphaBeta hcoeff h,
    fun h ↦ hmax.2 θ θStar fun z w hz ↦
      MonotoneOperator.isSetMonotone_subdifferential (phiAlphaBeta hL α β) h
        (opA0_subset_subdifferential_phiAlphaBeta hcoeff hz)⟩

end StepOneSurjectivity

end Papers.arxiv_2104_10417

end
