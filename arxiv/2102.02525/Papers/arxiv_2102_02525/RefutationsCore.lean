module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02525.ChainProtocol
public import Papers.arxiv_2102_02525.ChainMRBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Refutations of Lemma 3 (Cross-Term Identity and Unscaled Bias)

This module establishes standard-Lean-axioms formal disproofs of Lemma 3 from
Liang and Wu (`arXiv:2102.02525v1`, Section IV-B and Appendix A), together with shared
measurability, integrability, and two-client chain helpers for `RefutationsChain`.

## Main results

- `single_step_subsampling_mse_cross_term`: Exact single-step subsampling MSE identity for a
  general rotated estimator independent of the uniform `s`-subset `S`, exhibiting the nonzero
  cross term omitted in `final.tex:641-643`.
- `lemma3_single_step_biased_counterexample`: Concrete biased-estimator counterexample at
  `d = 4, s = 1, μ = 1/4, Δ = 1 > 0` where the cross term causes single-step subsampling MSE (`13`)
  to strictly exceed `α(Q_{M,R})/μ + Δ^2/μ` (`8`).
- `lemma3_refutation_chainPro_unscaled`: Refutation of Lemma 3's bias identity
  `β_{i_l}(Q_Pro) = β_{i_l}(Q_{M,R})` for both shared-randomness and independent-randomness
  `Q_Pro` under literal unscaled Eq. (9) (`c = 1`) on strictly positive `Δs = ![1/100, 1]` and
  `Δc = 1/100`.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators ENNReal

/-! ### Exact Cross-Term Identity and Single-Step Counterexample to Lemma 3 -/

private theorem zeroPadVec_sub {d d' : ℕ} (hd : d ≤ d') (u v : EuclideanSpace ℝ (Fin d)) :
    zeroPadVec hd (u - v) = zeroPadVec hd u - zeroPadVec hd v := by
  ext j; simp only [zeroPadVec_apply, PiLp.sub_apply]; split_ifs <;> simp

private theorem unpadVec_sub {d d' : ℕ} (u v : EuclideanSpace ℝ (Fin d')) :
    (unpadVec (u - v) : EuclideanSpace ℝ (Fin d)) = unpadVec u - unpadVec v := by
  ext j; by_cases hj : (j : ℕ) < d' <;> simp [unpadVec_apply, hj]

/-- Coordinatewise measurability of randomized Hadamard rotation under a measurable sign map. -/
theorem measurable_hadamardRotate_coord_of {α : Type*} [MeasurableSpace α] {d' : ℕ}
    (W : Matrix (Fin d') (Fin d') ℝ) {rSign : α → Fin d' → ℝ} (hr : Measurable rSign)
    (v : EuclideanSpace ℝ (Fin d')) (j : Fin d') :
    Measurable (fun a ↦ hadamardRotate W (rSign a) v j) := by
  simp only [hadamardRotate_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
    measurable_const.mul (((measurable_pi_apply l).comp hr).mul measurable_const))

/-- Measurability of inverse Hadamard rotation composed with measurable signs and coordinates. -/
theorem measurable_hadamardInvRotate_comp {α : Type*} [MeasurableSpace α] {d' : ℕ}
    (W : Matrix (Fin d') (Fin d') ℝ) {rSign : α → Fin d' → ℝ} {v : α → Fin d' → ℝ}
    (hr : Measurable rSign) (hv : ∀ j, Measurable fun a ↦ v a j) :
    Measurable (fun a ↦ hadamardInvRotate W (rSign a) (WithLp.toLp 2 (v a))) := by
  refine (WithLp.measurable_toLp 2 (Fin d' → ℝ)).comp (measurable_pi_iff.mpr fun k ↦ ?_)
  rw [show (fun a ↦ (hadamardInvRotate W (rSign a) (WithLp.toLp 2 (v a))).ofLp k) =
      fun a ↦ (Real.sqrt d')⁻¹ * rSign a k * ∑ j : Fin d', W j k * v a j from
    funext fun a ↦ hadamardInvRotate_apply W (rSign a) (WithLp.toLp 2 (v a)) k]
  exact (measurable_const.mul ((measurable_pi_apply k).comp hr)).mul
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hv j))

private theorem norm_subsampleRotatedVec_sub_le {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, rSign k = 1 ∨ rSign k = -1)
    (c : ℝ) (S : Finset (Fin d)) (zHat y : EuclideanSpace ℝ (Fin d)) :
    ‖subsampleRotatedVec W rSign c S zHat y - y‖ ≤
      |c| * ‖zHat - hadamardRotate W rSign y‖ := by
  rw [← norm_hadamardRotate hW hs, hadamardRotate_sub, EuclideanSpace.norm_eq]
  have hsq : ∑ j : Fin d, ‖(hadamardRotate W rSign (subsampleRotatedVec W rSign c S zHat y) -
      hadamardRotate W rSign y) j‖ ^ 2 ≤ (|c| * ‖zHat - hadamardRotate W rSign y‖) ^ 2 := by
    calc ∑ j : Fin d, ‖(hadamardRotate W rSign (subsampleRotatedVec W rSign c S zHat y) -
            hadamardRotate W rSign y) j‖ ^ 2
        ≤ ∑ j : Fin d, |c| ^ 2 * (zHat j - hadamardRotate W rSign y j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [PiLp.sub_apply, hadamardRotate_subsampleRotatedVec hW hs, Real.norm_eq_abs, sq_abs]
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte, add_sub_cancel_left, mul_pow, sq_abs]; exact le_rfl
          · simp only [hj, ↓reduceIte, add_zero, sub_self, zero_pow (by decide : 2 ≠ 0)]
            positivity
      _ = (|c| * ‖zHat - hadamardRotate W rSign y‖) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow, EuclideanSpace.real_norm_sq_eq]; rfl
  simpa [Real.norm_eq_abs, sq_abs] using Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Product-measure integrability of the squared error of `subsampleRotatedVec`. -/
theorem integrable_subsample_sq_prod {d s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Matrix (Fin d) (Fin d) ℝ}
    (hsd : s ≤ d) (hW : W.IsHadamard) {rSign : Ω → (Fin d → ℝ)} (hrSign : Measurable rSign)
    (hsign_ae : ∀ᵐ ω ∂P, ∀ k, rSign ω k = 1 ∨ rSign ω k = -1)
    {zHat : Ω → EuclideanSpace ℝ (Fin d)} (hzMeas : Measurable zHat) (hzHat : MemLp zHat 2 P)
    (y x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Integrable (fun p : Ω × Finset (Fin d) ↦
      ‖subsampleRotatedVec W (rSign p.1) c p.2 (zHat p.1) y - x‖ ^ 2)
      (P.prod (uniformSubsetMeasure d s)) := by
  have hprobS : IsProbabilityMeasure (uniformSubsetMeasure d s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd
  have hfst : Measurable (Prod.fst : Ω × Finset (Fin d) → Ω) := measurable_fst
  have hsnd : Measurable (Prod.snd : Ω × Finset (Fin d) → Finset (Fin d)) := measurable_snd
  have hmeas_sub : Measurable (fun p : Ω × Finset (Fin d) ↦
      subsampleRotatedVec W (rSign p.1) c p.2 (zHat p.1) y) := by
    simp only [subsampleRotatedVec_def]
    refine measurable_hadamardInvRotate_comp W (hrSign.comp hfst) fun j ↦ ?_
    have hRy := measurable_hadamardRotate_coord_of W (hrSign.comp hfst) y j
    have hz : Measurable (fun p : Ω × Finset (Fin d) ↦ (zHat p.1) j) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hzMeas).comp hfst
    exact hRy.add (Measurable.ite ((measurableSet_mem_finset j).preimage hsnd)
      (measurable_const.mul (hz.sub hRy)) measurable_const)
  let C0 : ℝ := 2 * (1 + |c|) ^ 2
  have hz_sq_int : Integrable (fun ω ↦ ‖zHat ω‖ ^ 2) P := hzHat.integrable_norm_pow (by norm_num)
  have hdom0 : Integrable (fun ω ↦ 2 * (C0 * (‖zHat ω‖ ^ 2 + ‖y‖ ^ 2)) + 2 * ‖x‖ ^ 2) P :=
    (((hz_sq_int.add (integrable_const (‖y‖ ^ 2))).const_mul C0).const_mul 2).add
      (integrable_const (2 * ‖x‖ ^ 2))
  have hdom_int : Integrable (fun p : Ω × Finset (Fin d) ↦
      2 * (C0 * (‖zHat p.1‖ ^ 2 + ‖y‖ ^ 2)) + 2 * ‖x‖ ^ 2)
      (P.prod (uniformSubsetMeasure d s)) :=
    hdom0.comp_fst (uniformSubsetMeasure d s)
  refine hdom_int.mono' ((hmeas_sub.sub measurable_const).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsign_ae] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsub_le : ‖subsampleRotatedVec W (rSign p.1) c p.2 (zHat p.1) y‖ ≤
      (1 + |c|) * (‖zHat p.1‖ + ‖y‖) := by
    calc ‖subsampleRotatedVec W (rSign p.1) c p.2 (zHat p.1) y‖
        ≤ ‖subsampleRotatedVec W (rSign p.1) c p.2 (zHat p.1) y - y‖ + ‖y‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub
              (subsampleRotatedVec W (rSign p.1) c p.2 (zHat p.1) y) y 0
      _ ≤ |c| * ‖zHat p.1 - hadamardRotate W (rSign p.1) y‖ + ‖y‖ :=
            add_le_add (norm_subsampleRotatedVec_sub_le hW hp c p.2 (zHat p.1) y) le_rfl
      _ ≤ |c| * (‖zHat p.1‖ + ‖hadamardRotate W (rSign p.1) y‖) + ‖y‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg c)) le_rfl
      _ = (1 + |c|) * (‖zHat p.1‖ + ‖y‖) - ‖zHat p.1‖ := by
            rw [norm_hadamardRotate hW hp y]; ring
      _ ≤ (1 + |c|) * (‖zHat p.1‖ + ‖y‖) := sub_le_self _ (norm_nonneg _)
  have h1 : ‖subsampleRotatedVec W (rSign p.1) c p.2 (zHat p.1) y - x‖ ^ 2 ≤
      ((1 + |c|) * (‖zHat p.1‖ + ‖y‖) + ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hsub_le le_rfl)) 2
  have h2 : ((1 + |c|) * (‖zHat p.1‖ + ‖y‖) + ‖x‖) ^ 2 ≤
      2 * (C0 * (‖zHat p.1‖ ^ 2 + ‖y‖ ^ 2)) + 2 * ‖x‖ ^ 2 := by
    dsimp [C0]
    nlinarith [sq_nonneg ((1 + |c|) * (‖zHat p.1‖ + ‖y‖) - ‖x‖),
      sq_nonneg (‖zHat p.1‖ - ‖y‖), sq_nonneg (1 + |c|)]
  exact h1.trans h2

/-- Exact single-step subsampling MSE identity for a general rotated estimator `zHat` independent
of the uniform `s`-subset `S`, exhibiting the cross term omitted in `final.tex:641-643`. -/
theorem single_step_subsampling_mse_cross_term {d s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Matrix (Fin d) (Fin d) ℝ}
    (hs_pos : 1 ≤ s) (hsd : s ≤ d) (hW : W.IsHadamard)
    {rSign : Ω → (Fin d → ℝ)} (hrSign : Measurable rSign)
    (hsign_ae : ∀ᵐ ω ∂P, ∀ k, rSign ω k = 1 ∨ rSign ω k = -1)
    {zHat : Ω → EuclideanSpace ℝ (Fin d)} (hzMeas : Measurable zHat) (hzHat : MemLp zHat 2 P)
    (y x : EuclideanSpace ℝ (Fin d)) :
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let qHat : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ hadamardInvRotate W (rSign ω) (zHat ω)
    ∫ p : Ω × Finset (Fin d),
        ‖subsampleRotatedVec W (rSign p.1) μ⁻¹ p.2 (zHat p.1) y - x‖ ^ 2
          ∂(P.prod (uniformSubsetMeasure d s)) =
      (1 / μ) * (∫ ω, ‖qHat ω - x‖ ^ 2 ∂P) +
        ((1 - μ) / μ) * ‖x - y‖ ^ 2 +
        2 * ((1 - μ) / μ) * inner ℝ ((∫ ω, qHat ω ∂P) - x) (x - y) := by
  intro μ qHat
  have hprobS : IsProbabilityMeasure (uniformSubsetMeasure d s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd
  rw [integral_prod _ (integrable_subsample_sq_prod hsd hW hrSign hsign_ae hzMeas hzHat y x μ⁻¹)]
  have hae_inner : ∀ᵐ ω ∂P,
      (∫ S, ‖subsampleRotatedVec W (rSign ω) μ⁻¹ S (zHat ω) y - x‖ ^ 2
        ∂uniformSubsetMeasure d s) =
      (1 / μ) * ‖qHat ω - x‖ ^ 2 + ((1 - μ) / μ) * ‖x - y‖ ^ 2 +
        2 * ((1 - μ) / μ) * inner ℝ (qHat ω - x) (x - y) := by
    filter_upwards [hsign_ae] with ω hω
    simpa [μ, qHat, one_div] using integral_subsampleRotatedVec_mse_exact hs_pos hsd hW hω
      (zHat ω) y x
  rw [integral_congr_ae hae_inner]
  have hmeas_q : Measurable qHat :=
    measurable_hadamardInvRotate_comp W hrSign fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hzMeas
  have hq_mem : MemLp qHat 2 P := by
    refine hzHat.norm.mono' hmeas_q.aestronglyMeasurable ?_
    filter_upwards [hsign_ae] with ω hω; rw [norm_hadamardInvRotate hW hω]
  have hqx_mem : MemLp (fun ω ↦ qHat ω - x) 2 P := hq_mem.sub (memLp_const x)
  have h1 : Integrable (fun ω ↦ (1 / μ) * ‖qHat ω - x‖ ^ 2) P :=
    (hqx_mem.integrable_norm_pow (by norm_num)).const_mul _
  have h2 : Integrable (fun _ : Ω ↦ ((1 - μ) / μ) * ‖x - y‖ ^ 2) P :=
    integrable_const (((1 - μ) / μ) * ‖x - y‖ ^ 2)
  have h12 : Integrable (fun ω ↦ (1 / μ) * ‖qHat ω - x‖ ^ 2 + ((1 - μ) / μ) * ‖x - y‖ ^ 2) P :=
    h1.add h2
  have h3 : Integrable (fun ω ↦ 2 * ((1 - μ) / μ) * inner ℝ (qHat ω - x) (x - y)) P := by
    have hclm : Integrable (fun ω ↦ inner ℝ (x - y) (qHat ω - x)) P :=
      (innerSL ℝ (x - y)).integrable_comp (hqx_mem.integrable one_le_two)
    simpa [real_inner_comm] using hclm.const_mul (2 * ((1 - μ) / μ))
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_const_mul]
  have hinner_comm : ∫ ω, inner ℝ (qHat ω - x) (x - y) ∂P =
      inner ℝ ((∫ ω, qHat ω ∂P) - x) (x - y) := by
    rw [show (∫ ω, inner ℝ (qHat ω - x) (x - y) ∂P) =
        ∫ ω, inner ℝ (x - y) (qHat ω - x) ∂P from
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)]
    conv_rhs => rw [real_inner_comm]
    exact ((innerSL ℝ (x - y)).integral_comp_comm (hqx_mem.integrable one_le_two)).trans <| by
      rw [integral_sub (hq_mem.integrable one_le_two) (integrable_const x),
        integral_const, probReal_univ, one_smul]; rfl
  rw [hinner_comm]

/-- Biased single-step counterexample to Lemma 3 (`\label{lossyq}`, `final.tex:626-656`) at
`d = 4, s = 1, μ = 1/4, Δ = 1 > 0`: for `Q_MR` outputting `2 • x - y`, `α(Q_MR) ≤ 1` while the
single-step subsampled estimator `Q_sub` has `α(Q_sub) ≥ 13 > 8 ≥ α(Q_MR)/μ + Δ^2/μ`. -/
theorem lemma3_single_step_biased_counterexample :
    let d : ℕ := 4
    let s : ℕ := 1
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let W : Matrix (Fin d) (Fin d) ℝ := sylvesterHadamard 2
    let Δs : Fin 1 → ℝ := fun _ ↦ 1
    let Δc : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let P_MR : Measure ((Fin d → ℝ) × ℝ) := (rademacherSignMeasure d).prod unitIntervalMeasure
    let Q_MR : ClientEstimator 1 d ((Fin d → ℝ) × ℝ) :=
      { estimate := fun i x y _ ↦ (2 : ℝ) • x i - y i }
    let Q_sub : ClientEstimator 1 d (ClientRand d) :=
      { estimate := fun i x y ω ↦
          subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2
            (hadamardRotate W ω.1 (Q_MR.estimate i x y (ω.1, ω.2.1))) (y i) }
    0 < Δs 0 ∧
      worstCaseMSE P_MR Δs Δc Q_MR 0 / ENNReal.ofReal μ + ENNReal.ofReal ((Δs 0) ^ 2 / μ) <
        worstCaseMSE (clientRandMeasure d s) Δs Δc Q_sub 0 := by
  intro d s μ W Δs Δc P_MR Q_MR Q_sub
  have hW : W.IsHadamard := isHadamard_sylvesterHadamard 2
  have hμ_eq : μ = 1 / 4 := by norm_num [μ, s, d]
  have hprobS : IsProbabilityMeasure (uniformSubsetMeasure d s) :=
    isProbabilityMeasure_uniformSubsetMeasure (by decide : s ≤ d)
  have hprobC : IsProbabilityMeasure (clientRandMeasure d s) :=
    isProbabilityMeasure_clientRandMeasure (by decide : s ≤ d)
  have hMR_le : worstCaseMSE P_MR Δs Δc Q_MR 0 ≤ ENNReal.ofReal 1 := by
    refine worstCaseMSE_le (fun _ _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ _ ↦ by dsimp [Q_MR]; exact integrable_const _) fun x y hxy ↦ ?_
    simp_rw [show ∀ p : (Fin d → ℝ) × ℝ, Q_MR.estimate 0 x y p - x 0 = x 0 - y 0 from
      fun _ ↦ by dsimp [Q_MR]; module]
    rw [integral_const, probReal_univ, one_smul]
    simpa [Δs] using pow_le_pow_left₀ (norm_nonneg _) (hxy.side_le 0) 2
  have hmeas_qsub : ∀ (x y : Fin 1 → EuclideanSpace ℝ (Fin d)),
      Measurable (fun ω : ClientRand d ↦ Q_sub.estimate 0 x y ω) := fun x y ↦ by
    have hfst : Measurable (Prod.fst : ClientRand d → Fin d → ℝ) := measurable_fst
    have hsnd : Measurable (Prod.snd : ClientRand d → ℝ × Finset (Fin d)) := measurable_snd
    dsimp [Q_sub, Q_MR]; simp only [subsampleRotatedVec_def]
    refine measurable_hadamardInvRotate_comp W hfst fun j ↦ ?_
    have hRy := measurable_hadamardRotate_coord_of W hfst (y 0) j
    have hz := measurable_hadamardRotate_coord_of W hfst ((2 : ℝ) • x 0 - y 0) j
    exact hRy.add (Measurable.ite
      ((measurableSet_mem_finset j).preimage (measurable_snd.comp hsnd))
      (measurable_const.mul (hz.sub hRy)) measurable_const)
  have hint_qsub : ∀ (x y : Fin 1 → EuclideanSpace ℝ (Fin d)),
      Integrable (fun ω : ClientRand d ↦ ‖Q_sub.estimate 0 x y ω - x 0‖ ^ 2)
        (clientRandMeasure d s) := fun x y ↦ by
    let B : ℝ := ((1 + |μ⁻¹|) * (‖(2 : ℝ) • x 0 - y 0‖ + ‖y 0‖) + ‖x 0‖) ^ 2
    refine Integrable.of_bound
      (((hmeas_qsub x y).sub measurable_const).norm.pow_const 2).aestronglyMeasurable B ?_
    rw [clientRandMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)]
      with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsub : ‖Q_sub.estimate 0 x y ω‖ ≤
        (1 + |μ⁻¹|) * (‖(2 : ℝ) • x 0 - y 0‖ + ‖y 0‖) := by
      dsimp [Q_sub, Q_MR]
      calc ‖subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2
              (hadamardRotate W ω.1 ((2 : ℝ) • x 0 - y 0)) (y 0)‖
          ≤ ‖subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2
              (hadamardRotate W ω.1 ((2 : ℝ) • x 0 - y 0)) (y 0) - y 0‖ + ‖y 0‖ := by
              simpa using norm_sub_le_norm_sub_add_norm_sub _ (y 0) 0
        _ ≤ |μ⁻¹| * ‖hadamardRotate W ω.1 ((2 : ℝ) • x 0 - y 0) -
              hadamardRotate W ω.1 (y 0)‖ + ‖y 0‖ :=
              add_le_add (norm_subsampleRotatedVec_sub_le hW hω μ⁻¹ ω.2.2 _ (y 0)) le_rfl
        _ ≤ |μ⁻¹| * (‖hadamardRotate W ω.1 ((2 : ℝ) • x 0 - y 0)‖ +
              ‖hadamardRotate W ω.1 (y 0)‖) + ‖y 0‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)) le_rfl
        _ = (1 + |μ⁻¹|) * (‖(2 : ℝ) • x 0 - y 0‖ + ‖y 0‖) - ‖(2 : ℝ) • x 0 - y 0‖ := by
              rw [norm_hadamardRotate hW hω, norm_hadamardRotate hW hω]; ring
        _ ≤ (1 + |μ⁻¹|) * (‖(2 : ℝ) • x 0 - y 0‖ + ‖y 0‖) :=
              sub_le_self _ (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add hsub le_rfl)) 2
  have hsub_eval : ∀ (x y : Fin 1 → EuclideanSpace ℝ (Fin d)),
      ∫ ω, ‖Q_sub.estimate 0 x y ω - x 0‖ ^ 2 ∂(clientRandMeasure d s) =
        13 * ‖x 0 - y 0‖ ^ 2 := fun x y ↦ by
    let zHat : (Fin d → ℝ) × ℝ → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ hadamardRotate W p.1 ((2 : ℝ) • x 0 - y 0)
    have hmeas_z : Measurable zHat :=
      (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
        measurable_hadamardRotate_coord_of W measurable_fst ((2 : ℝ) • x 0 - y 0) j)
    have hsign_ae : ∀ᵐ p : (Fin d → ℝ) × ℝ ∂P_MR, ∀ k, p.1 k = 1 ∨ p.1 k = -1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)
    have hz_mem : MemLp zHat 2 P_MR := by
      refine (memLp_const ‖(2 : ℝ) • x 0 - y 0‖).mono' hmeas_z.aestronglyMeasurable ?_
      filter_upwards [hsign_ae] with p hp; rw [norm_hadamardRotate hW hp]
    have hcs := single_step_subsampling_mse_cross_term (by decide : 1 ≤ s) (by decide : s ≤ d) hW
      measurable_fst hsign_ae hmeas_z hz_mem (y 0) (x 0)
    dsimp only at hcs
    have hq_ae : ∀ᵐ p : (Fin d → ℝ) × ℝ ∂P_MR,
        hadamardInvRotate W p.1 (zHat p) = (2 : ℝ) • x 0 - y 0 := by
      filter_upwards [hsign_ae] with p hp; exact hadamardInvRotate_hadamardRotate hW hp _
    have hq_sub_ae : ∀ᵐ p : (Fin d → ℝ) × ℝ ∂P_MR,
        ‖hadamardInvRotate W p.1 (zHat p) - x 0‖ ^ 2 = ‖x 0 - y 0‖ ^ 2 := by
      filter_upwards [hq_ae] with p hp
      rw [hp, show (2 : ℝ) • x 0 - y 0 - x 0 = x 0 - y 0 by module]
    rw [integral_congr_ae hq_sub_ae, integral_congr_ae hq_ae, integral_const, integral_const,
      probReal_univ, one_smul, one_smul, show (2 : ℝ) • x 0 - y 0 - x 0 = x 0 - y 0 by module,
      real_inner_self_eq_norm_sq, show (s : ℝ) / (d : ℝ) = 1 / 4 from hμ_eq] at hcs
    have hprod_eq :
        (∫ p : ((Fin d → ℝ) × ℝ) × Finset (Fin d),
          ‖subsampleRotatedVec W p.1.1 ((s : ℝ) / (d : ℝ))⁻¹ p.2 (zHat p.1) (y 0) - x 0‖ ^ 2
            ∂(P_MR.prod (uniformSubsetMeasure d s))) =
        ∫ ω : ClientRand d, ‖Q_sub.estimate 0 x y ω - x 0‖ ^ 2 ∂(clientRandMeasure d s) := by
      have hint1 := integrable_subsample_sq_prod (by decide : s ≤ d) hW measurable_fst hsign_ae
        hmeas_z hz_mem (y 0) (x 0) ((s : ℝ) / (d : ℝ))⁻¹
      conv_lhs =>
        rw [integral_prod _ hint1]
        dsimp only [P_MR]
        rw [integral_prod _ hint1.integral_prod_left]
      conv_rhs =>
        rw [clientRandMeasure_def,
          integral_prod _ (by simpa [clientRandMeasure_def] using hint_qsub x y)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun rSign ↦ ?_)
      let f_r : Finset (Fin d) → ℝ := fun S ↦
        ‖subsampleRotatedVec W rSign ((s : ℝ) / (d : ℝ))⁻¹ S
          (hadamardRotate W rSign ((2 : ℝ) • x 0 - y 0)) (y 0) - x 0‖ ^ 2
      have hint_r : Integrable (fun p : ℝ × Finset (Fin d) ↦ f_r p.2)
          (unitIntervalMeasure.prod (uniformSubsetMeasure d s)) := by
        refine Integrable.of_bound
          (Measurable.comp (measurable_of_countable f_r)
            (measurable_snd : Measurable (Prod.snd : ℝ × Finset (Fin d) →
              Finset (Fin d)))).aestronglyMeasurable
          (∑ S : Finset (Fin d), ‖f_r S‖) (Filter.Eventually.of_forall fun p ↦ ?_)
        exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p.2)
      exact (integral_prod (fun p : ℝ × Finset (Fin d) ↦ f_r p.2) hint_r).symm
    rw [show (s : ℝ) / (d : ℝ) = 1 / 4 from hμ_eq] at hprod_eq
    rw [← hprod_eq, hcs]; ring
  let x₀ : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ EuclideanSpace.single 0 1
  have hvalid₀ : ValidDistances x₀ 0 Δs Δc := by
    rw [validDistances_iff]
    refine ⟨fun _ ↦ by norm_num [Δs], fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i; simp [x₀, Δs]
    · fin_cases i; fin_cases j; simp [x₀, Δc]
  have hsub_ge : ENNReal.ofReal 13 ≤ worstCaseMSE (clientRandMeasure d s) Δs Δc Q_sub 0 := by
    have hle := integral_norm_sq_le_worstCaseMSE hvalid₀
      (hmeas_qsub x₀ 0).aestronglyMeasurable (hint_qsub x₀ 0)
    rw [hsub_eval x₀ 0] at hle
    simpa [x₀] using hle
  refine ⟨by norm_num [Δs], ?_⟩
  calc worstCaseMSE P_MR Δs Δc Q_MR 0 / ENNReal.ofReal μ + ENNReal.ofReal ((Δs 0) ^ 2 / μ)
      ≤ ENNReal.ofReal 1 / ENNReal.ofReal (1 / 4) + ENNReal.ofReal ((1 : ℝ) ^ 2 / (1 / 4)) := by
        rw [hμ_eq]; dsimp only [Δs]
        exact add_le_add (ENNReal.div_le_div_right hMR_le _) le_rfl
    _ = ENNReal.ofReal 8 := by
        rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1; norm_num
    _ < ENNReal.ofReal 13 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ ≤ worstCaseMSE (clientRandMeasure d s) Δs Δc Q_sub 0 := hsub_ge

/-! ### Uniform Moment Bounds and Unscaled (`c = 1`) Refutation of Lemma 3 -/

/-- Coordinatewise `ℓ₂`-norm deviation bound for `moduloQuantize` from side information `h`. -/
theorem norm_moduloQuantizeVec_sub_le {d' : ℕ} (k : ℕ) [NeZero k] (ε u : ℝ)
    (h x : EuclideanSpace ℝ (Fin d')) :
    ‖(WithLp.toLp 2 fun j ↦ moduloQuantize k ε (h j) (x j) u) - h‖ ≤
      Real.sqrt d' * ((k : ℝ) * |ε| / 2) := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ j : Fin d',
      ‖((WithLp.toLp 2 fun j ↦ moduloQuantize k ε (h j) (x j) u) - h) j‖ ^ 2 ≤
      (Real.sqrt d' * ((k : ℝ) * |ε| / 2)) ^ 2 := by
    calc ∑ j : Fin d', ‖((WithLp.toLp 2 fun j ↦ moduloQuantize k ε (h j) (x j) u) - h) j‖ ^ 2
        ≤ ∑ _j : Fin d', ((k : ℝ) * |ε| / 2) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          change (moduloQuantize k ε (h j) (x j) u - h j) ^ 2 ≤ _
          by_cases hε : 0 ≤ ε
          · rw [abs_of_nonneg hε, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_moduloQuantize_sub_h_le k hε (h j) (x j) u) 2
          · push Not at hε
            rw [moduloQuantize_of_nonpos hε.le, sub_self, zero_pow (by decide : 2 ≠ 0)]
            positivity
      _ = (Real.sqrt d' * ((k : ℝ) * |ε| / 2)) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d')]
  simpa [Real.norm_eq_abs, sq_abs] using Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private theorem exists_chainProRev_bound {n d' : ℕ} (k : ℕ) [NeZero k]
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard) (c : ℝ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∀ rev : List (Fin n), ∃ M : ℝ, 0 ≤ M ∧
      ∀ (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d'),
        ValidDistances x y Δs Δc →
        (∀ i j, (ω i).1 j = 1 ∨ (ω i).1 j = -1) →
        ‖chainProRev k W c (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) x y ω rev -
          match rev with | [] => 0 | i :: _ => y i‖ ≤ M
  | [] => ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩
  | [i₁] => by
      let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d' (Δs a)
      let ε₁ : ℝ := chainEpsParam k (Δs' i₁)
      refine ⟨|c| * (Real.sqrt d' * ((k : ℝ) * |ε₁| / 2)), by positivity,
        fun x y ω _ hsign ↦ ?_⟩
      rw [chainProRev_singleton]
      exact (norm_subsampleRotatedVec_sub_le hW (hsign i₁) c (ω i₁).2.2 _ (y i₁)).trans
        (mul_le_mul_of_nonneg_left (norm_moduloQuantizeVec_sub_le k ε₁ (ω i₁).2.1
          (hadamardRotate W (ω i₁).1 (y i₁)) (hadamardRotate W (ω i₁).1 (x i₁))) (abs_nonneg c))
  | i_t :: i_prev :: rest => by
      obtain ⟨M_prev, hM_prev, ih⟩ := exists_chainProRev_bound k hW c Δs Δc (i_prev :: rest)
      let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d' (Δs a)
      let Δc' : Fin n → Fin n → ℝ := fun a b ↦ chainEdgeParam n d' (Δc a b)
      let εt : ℝ := chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest))
      let M_raw : ℝ := |c| * (Real.sqrt d' * ((k : ℝ) * |εt| / 2) +
        (M_prev + (Δs i_prev + Δc i_prev i_t + Δs i_t)))
      refine ⟨max 0 M_raw, le_max_left 0 M_raw, fun x y ω hxy hsign ↦ ?_⟩
      refine le_trans ?_ (le_max_right 0 M_raw)
      rw [chainProRev_cons_cons]
      refine (norm_subsampleRotatedVec_sub_le hW (hsign i_t) c (ω i_t).2.2 _ (y i_t)).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
      let prev := chainProRev k W c Δs' Δc' x y ω (i_prev :: rest)
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (WithLp.toLp 2 fun j ↦ moduloQuantize k εt (hadamardRotate W (ω i_t).1 prev j)
          (hadamardRotate W (ω i_t).1 (x i_t) j) (ω i_t).2.1)
        (hadamardRotate W (ω i_t).1 prev) (hadamardRotate W (ω i_t).1 (y i_t))
      have hz_bound := norm_moduloQuantizeVec_sub_le k εt (ω i_t).2.1
        (hadamardRotate W (ω i_t).1 prev) (hadamardRotate W (ω i_t).1 (x i_t))
      have hprev_y : ‖hadamardRotate W (ω i_t).1 prev - hadamardRotate W (ω i_t).1 (y i_t)‖ ≤
          M_prev + (Δs i_prev + Δc i_prev i_t + Δs i_t) := by
        rw [← hadamardRotate_sub, norm_hadamardRotate hW (hsign i_t)]
        have h2 : ‖y i_prev - y i_t‖ ≤ Δs i_prev + Δc i_prev i_t + Δs i_t := by
          calc ‖y i_prev - y i_t‖ ≤ ‖y i_prev - x i_prev‖ + ‖x i_prev - y i_t‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ‖x i_prev - y i_prev‖ + (‖x i_prev - x i_t‖ + ‖x i_t - y i_t‖) := by
                rw [norm_sub_rev (y i_prev) (x i_prev)]
                exact add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            _ ≤ Δs i_prev + (Δc i_prev i_t + Δs i_t) :=
                add_le_add (hxy.side_le i_prev)
                  (add_le_add (hxy.pair_le i_prev i_t) (hxy.side_le i_t))
            _ = Δs i_prev + Δc i_prev i_t + Δs i_t := by ring
        linarith [norm_sub_le_norm_sub_add_norm_sub prev (y i_prev) (y i_t), ih x y ω hxy hsign]
      linarith

private theorem measurable_chainProRev {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) :
    ∀ rev : List (Fin n),
      Measurable (fun ω : Fin n → ClientRand d' ↦ chainProRev k W c Δs' Δc' x y ω rev)
  | [] => by simp only [chainProRev_nil]; exact measurable_const
  | [i₁] => by
      simp only [chainProRev_singleton, subsampleRotatedVec_def]
      have hr : Measurable (fun ω : Fin n → ClientRand d' ↦ (ω i₁).1) :=
        measurable_fst.comp (measurable_pi_apply i₁)
      refine measurable_hadamardInvRotate_comp W hr fun j ↦ ?_
      have hRy := measurable_hadamardRotate_coord_of W hr (y i₁) j
      have hq := measurable_moduloQuantize_comp k (chainEpsParam k (Δs' i₁)) hRy
        (measurable_hadamardRotate_coord_of W hr (x i₁) j)
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i₁)))
      exact hRy.add (Measurable.ite ((measurableSet_mem_finset j).preimage
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i₁))))
        (measurable_const.mul (hq.sub hRy)) measurable_const)
  | i_t :: i_prev :: rest => by
      have ih := measurable_chainProRev k W c Δs' Δc' x y (i_prev :: rest)
      simp only [chainProRev_cons_cons, subsampleRotatedVec_def]
      have hr : Measurable (fun ω : Fin n → ClientRand d' ↦ (ω i_t).1) :=
        measurable_fst.comp (measurable_pi_apply i_t)
      refine measurable_hadamardInvRotate_comp W hr fun j ↦ ?_
      have hRy := measurable_hadamardRotate_coord_of W hr (y i_t) j
      have hRprev : Measurable (fun ω : Fin n → ClientRand d' ↦
          hadamardRotate W (ω i_t).1 (chainProRev k W c Δs' Δc' x y ω (i_prev :: rest)) j) := by
        simp only [hadamardRotate_apply]
        exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
          measurable_const.mul (((measurable_pi_apply l).comp hr).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin d' ↦ ℝ) l).measurable.comp ih)))
      have hq := measurable_moduloQuantize_comp k
        (chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest))) hRprev
        (measurable_hadamardRotate_coord_of W hr (x i_t) j)
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i_t)))
      exact hRy.add (Measurable.ite ((measurableSet_mem_finset j).preimage
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i_t))))
        (measurable_const.mul (hq.sub hRy)) measurable_const)

private theorem measurable_unpad_chainProVec {n d d' k : ℕ} [NeZero k] (hd : d ≤ d')
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) {i : Fin n} (L : ClientChain n i) :
    Measurable (fun ω : Fin n → ClientRand d' ↦
      (unpadVec (chainProVec k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω L) :
        EuclideanSpace ℝ (Fin d))) := by
  have hbase := measurable_chainProRev k W c
    (fun a ↦ chainSideParam n d' (Δs a)) (fun a b ↦ chainEdgeParam n d' (Δc a b))
    (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) L.nodes.reverse
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  simp only [chainProVec_def, unpadVec_apply]
  split_ifs with hj
  · exact (PiLp.continuous_apply 2 (fun _ : Fin d' ↦ ℝ) ⟨j, hj⟩).measurable.comp hbase
  · exact measurable_const

private theorem chainPro_diff_ae_le {n d d' k : ℕ} [NeZero k] (hd : d ≤ d')
    {W : Matrix (Fin d') (Fin d') ℝ} (_hW : W.IsHadamard) (c : ℝ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) {i : Fin n} (L : ClientChain n i)
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} (hxy : ValidDistances x y Δs Δc)
    {M : ℝ}
    (hM : ∀ (x' y' : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d'),
      ValidDistances x' y' Δs Δc → (∀ a j, (ω a).1 j = 1 ∨ (ω a).1 j = -1) →
      ‖chainProRev k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b)) x' y' ω L.nodes.reverse -
        match L.nodes.reverse with | [] => 0 | a :: _ => y' a‖ ≤ M)
    {ω : Fin n → ClientRand d'} (hω : ∀ a j, (ω a).1 j = 1 ∨ (ω a).1 j = -1) :
    ‖unpadVec (chainProVec k W c (fun a ↦ chainSideParam n d' (Δs a))
      (fun a b ↦ chainEdgeParam n d' (Δc a b))
      (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω L) - x i‖ ≤
      M + Δs i := by
  have hxy_pad : ValidDistances (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a))
      Δs Δc := by
    rw [validDistances_iff]
    refine ⟨hxy.nonneg_side, hxy.nonneg_pair, hxy.symm_pair,
      fun a ↦ by rw [← zeroPadVec_sub, norm_zeroPadVec]; exact hxy.side_le a,
      fun a b ↦ by rw [← zeroPadVec_sub, norm_zeroPadVec]; exact hxy.pair_le a b⟩
  rw [← unpadVec_zeroPadVec hd (x i), ← unpadVec_sub]
  refine (norm_unpadVec_le _).trans ?_
  have hhead : (match L.nodes.reverse with
      | [] => (0 : EuclideanSpace ℝ (Fin d'))
      | a :: _ => zeroPadVec hd (y a)) = zeroPadVec hd (y i) := by
    cases hrev : L.nodes.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) L.nonempty
    | cons a rest =>
        have hlast : L.nodes.getLast L.nonempty = a := by
          have hhd := List.head_reverse (by simp [hrev] : L.nodes.reverse ≠ [])
          simp only [hrev, List.head_cons] at hhd
          exact hhd.symm
        rw [← hlast, L.last_eq]
  have hbnd := hM (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω hxy_pad hω
  rw [hhead] at hbnd
  rw [chainProVec_def]
  calc ‖chainProRev k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω L.nodes.reverse -
        zeroPadVec hd (x i)‖
      ≤ ‖chainProRev k W c (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b))
          (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω L.nodes.reverse -
          zeroPadVec hd (y i)‖ +
          ‖zeroPadVec hd (y i) - zeroPadVec hd (x i)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M + Δs i := by
        refine add_le_add hbnd ?_; rw [norm_sub_rev, ← zeroPadVec_sub, norm_zeroPadVec]
        exact hxy.side_le i

/-- Measurability of `chainProSharedEstimator` under `ClientRand d'`. -/
theorem measurable_chainProShared {n d d' k : ℕ} [NeZero k] (hd : d ≤ d')
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (L : ∀ i : Fin n, ClientChain n i)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Measurable (fun ω : ClientRand d' ↦
      (chainProSharedEstimator n d d' k hd c Δs Δc W L).estimate i x y ω) := by
  have hest_eq : ∀ ω : ClientRand d',
      (chainProSharedEstimator n d d' k hd c Δs Δc W L).estimate i x y ω =
      (unpadVec (chainProVec k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) (fun _ ↦ ω) (L i)) :
        EuclideanSpace ℝ (Fin d)) := fun ω ↦ chainProSharedEstimator_apply ..
  simp_rw [hest_eq]
  exact (measurable_unpad_chainProVec hd W c Δs Δc x y (L i)).comp
    (Measurable.of_eval (fun _ ↦ measurable_id))

/-- Integrability of the squared estimation error of `chainProSharedEstimator` under
`clientRandMeasure d' s` for valid inputs `(x, y)`. -/
theorem integrable_chainProShared_sub_sq {n d d' s k : ℕ} [NeZero k] (hd : d ≤ d')
    (hsd' : s ≤ d') {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard) (c : ℝ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (L : ∀ i : Fin n, ClientChain n i)
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} (hxy : ValidDistances x y Δs Δc) (i : Fin n) :
    Integrable (fun ω : ClientRand d' ↦
      ‖(chainProSharedEstimator n d d' k hd c Δs Δc W L).estimate i x y ω - x i‖ ^ 2)
      (clientRandMeasure d' s) := by
  have hprob : IsProbabilityMeasure (clientRandMeasure d' s) :=
    isProbabilityMeasure_clientRandMeasure hsd'
  obtain ⟨M, _, hM⟩ := exists_chainProRev_bound k hW c Δs Δc (L i).nodes.reverse
  have hm : Measurable (fun ω : ClientRand d' ↦
      ‖(chainProSharedEstimator n d d' k hd c Δs Δc W L).estimate i x y ω - x i‖ ^ 2) :=
    ((measurable_chainProShared (k := k) hd W c Δs Δc L x y i).sub
      measurable_const).norm.pow_const 2
  have hsign : ∀ᵐ ω : ClientRand d' ∂(clientRandMeasure d' s),
      ∀ j, ω.1 j = 1 ∨ ω.1 j = -1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d')
  refine Integrable.of_bound hm.aestronglyMeasurable ((M + Δs i) ^ 2) ?_
  filter_upwards [hsign] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), chainProSharedEstimator_apply]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (chainPro_diff_ae_le hd hW c Δs Δc (L i) hxy hM (fun _ ↦ hω)) 2

private theorem integral_subsampleRotatedVec_one_zero {d s : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hs_pos : 1 ≤ s) (hsd : s ≤ d) (hW : W.IsHadamard)
    (hs : ∀ k, rSign k = 1 ∨ rSign k = -1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ S, subsampleRotatedVec W rSign 1 S 0 y ∂uniformSubsetMeasure d s =
      (1 - (s : ℝ) / (d : ℝ)) • y := by
  have hd_pos : 0 < d := lt_of_lt_of_le hs_pos hsd
  have hcard_pos : (0 : ℝ) < (subsetCardFinset d s).card :=
    Nat.cast_pos.mpr (subsetCardFinset_nonempty hsd).card_pos
  have hrot : hadamardRotate W rSign
      (∫ S, subsampleRotatedVec W rSign 1 S 0 y ∂uniformSubsetMeasure d s) =
      (1 - (s : ℝ) / (d : ℝ)) • hadamardRotate W rSign y := by
    rw [integral_uniformSubsetMeasure, hadamardRotate_smul, hadamardRotate_sum]
    ext j; simp only [PiLp.smul_apply, smul_eq_mul]; rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hpt : ∀ S : Finset (Fin d),
        (hadamardRotate W rSign (subsampleRotatedVec W rSign 1 S 0 y)).ofLp j =
          (hadamardRotate W rSign y) j -
            (hadamardRotate W rSign y) j * (if j ∈ S then (1 : ℝ) else 0) := fun S ↦ by
      rw [hadamardRotate_subsampleRotatedVec hW hs]; split_ifs <;> simp
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      ← Finset.mul_sum]
    have hmem_avg : ((subsetCardFinset d s).card : ℝ)⁻¹ *
        ((hadamardRotate W rSign y) j * ∑ S ∈ subsetCardFinset d s, if j ∈ S then (1 : ℝ) else 0) =
        (hadamardRotate W rSign y) j * ((s : ℝ) / (d : ℝ)) := by
      have hm := uniformSubsetMeasure_mem_prob hsd j
      rw [measureReal_def, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply,
        ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hm
      simp only [Set.mem_ofPred_eq] at hm
      have hcard_sum : (((subsetCardFinset d s).filter (fun S ↦ j ∈ S)).card : ℝ) =
          ∑ S ∈ subsetCardFinset d s, if j ∈ S then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hcard_sum] at hm
      calc ((subsetCardFinset d s).card : ℝ)⁻¹ *
            ((hadamardRotate W rSign y) j *
              ∑ S ∈ subsetCardFinset d s, if j ∈ S then (1 : ℝ) else 0)
          = (hadamardRotate W rSign y) j *
              ((∑ S ∈ subsetCardFinset d s, if j ∈ S then (1 : ℝ) else 0) /
                ((subsetCardFinset d s).card : ℝ)) := by ring
        _ = (hadamardRotate W rSign y) j * ((s : ℝ) / (d : ℝ)) := by rw [hm]
    rw [hmem_avg]; field_simp [hcard_pos.ne']
  have hinv := congrArg (hadamardInvRotate W rSign) hrot
  rw [hadamardInvRotate_hadamardRotate hW hs, ← hadamardRotate_smul,
    hadamardInvRotate_hadamardRotate hW hs] at hinv
  exact hinv

/-- Chain family assigning the two-node chain `[0, 1]` to client `1` and singleton chains to all
other clients. -/
def pairChains (n : ℕ) [NeZero n] (hne : (0 : Fin n) ≠ 1) :
    ∀ i : Fin n, ClientChain n i
  | ⟨0, _⟩ => ClientChain.singleton 0
  | ⟨1, h1⟩ =>
      have h01 : (0 : Fin n) ≠ ⟨1, h1⟩ := by
        intro h; apply hne; rw [h]; ext; simp [Nat.mod_eq_of_lt h1]
      ClientChain.pair h01
  | ⟨m + 2, hm⟩ => ClientChain.singleton ⟨m + 2, hm⟩

/-- Value of `pairChains` at client `0`. -/
@[simp]
theorem pairChains_zero {n : ℕ} [NeZero n] (hne : (0 : Fin n) ≠ 1) :
    pairChains n hne 0 = ClientChain.singleton 0 := by
  have h0 : (0 : Fin n) = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ :=
    Fin.ext (by simp)
  apply ClientChain.ext
  calc (pairChains n hne 0).nodes
      = (pairChains n hne ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).nodes := by rw [h0]
    _ = [0] := by simp [pairChains, ClientChain.singleton_nodes]
    _ = (ClientChain.singleton 0).nodes := by simp [ClientChain.singleton_nodes]

/-- Value of `pairChains` at client `1` when `2 ≤ n`. -/
theorem pairChains_one {n : ℕ} [NeZero n] (hne : (0 : Fin n) ≠ 1) (hn : 2 ≤ n) :
    pairChains n hne 1 = ClientChain.pair hne := by
  have h1_lt : 1 < n := lt_of_lt_of_le (by decide : 1 < 2) hn
  have h1 : (1 : Fin n) = ⟨1, h1_lt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt h1_lt])
  apply ClientChain.ext
  calc (pairChains n hne 1).nodes
      = (pairChains n hne ⟨1, h1_lt⟩).nodes := by rw [h1]
    _ = [0, ⟨1, h1_lt⟩] := by simp [pairChains, ClientChain.pair_nodes]
    _ = [0, 1] := by rw [← h1]
    _ = (ClientChain.pair hne).nodes := by simp [ClientChain.pair_nodes]

private theorem moduloQuantize_zero_zero_of_pos {k : ℕ} [NeZero k] {ε u : ℝ}
    (hε : 0 < ε) (hu : 0 ≤ u) : moduloQuantize k ε 0 0 u = 0 := by
  rw [moduloQuantize_of_pos hε, moduloEncodeFin_val_cast, moduloEncodeInt_def,
    moduloGridInt_def, moduloFrac_def]
  have hnot : ¬ u < 0 / ε - (Int.floor (0 / ε) : ℝ) := by
    simp only [zero_div, Int.floor_zero, Int.cast_zero, sub_zero, not_lt]
    exact hu
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  simp only [zero_div, Int.floor_zero, Int.zero_emod]
  rw [moduloDecode_of_pos hε, moduloDecodeZ_def]
  have hfl : Int.floor ((0 / ε - ((0 : ℤ) : ℝ)) / (k : ℝ) + 1 / 2) = 0 := by
    rw [zero_div, Int.cast_zero, sub_zero, zero_div, zero_add]
    exact Int.floor_eq_iff.mpr (by norm_num)
  rw [hfl]
  simp

private theorem chainCoeffC_two_two_lt : chainCoeffC 2 2 < 848 := by
  rw [chainCoeffC_def]
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he23 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) / 3) := Real.one_le_exp (by positivity)
  have hleft : 576 * ((2 : ℝ) ^ 2) / Real.exp 1 < 848 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
  have hright : 3 * (2 : ℝ) + 36 / Real.exp ((2 : ℝ) / 3) < 848 := by
    have hdiv : 36 / Real.exp ((2 : ℝ) / 3) ≤ 36 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  exact max_lt hleft hright

/-- Lower bound `ENNReal.ofReal ((1 - s / d)^2) ≤ β_1(Q_Pro)` for both shared-randomness and
independent-randomness `Q_Pro` under unscaled `c = 1` on strictly positive `Δs = ![δ, 1]`,
`Δc = fun _ _ ↦ δ` (with `0 < δ`), exercising the genuine `ε > 0` modulo quantizer branch. -/
theorem unscaled_chainPro_bias_ge {d s : ℕ} (hs_pos : 1 ≤ s) (hsd : s ≤ d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) (hd_pos : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    let n : ℕ := 2
    let k : ℕ := wynerZivK n
    let Δs : Fin n → ℝ := ![δ, 1]
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ δ
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (by decide)
    ENNReal.ofReal ((1 - (s : ℝ) / (d : ℝ)) ^ 2) ≤
      worstCaseSqBias (clientRandMeasure d s) Δs Δc
        (chainProSharedEstimator n d d k le_rfl 1 Δs Δc W L) 1 ∧
    ENNReal.ofReal ((1 - (s : ℝ) / (d : ℝ)) ^ 2) ≤
      worstCaseSqBias (wynerZivRandMeasure n d s) Δs Δc
        (chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L) 1 := by
  intro n k Δs Δc L
  have hprobS : IsProbabilityMeasure (uniformSubsetMeasure d s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd
  have hprobC : IsProbabilityMeasure (clientRandMeasure d s) :=
    isProbabilityMeasure_clientRandMeasure hsd
  have hprobW : IsProbabilityMeasure (wynerZivRandMeasure n d s) :=
    isProbabilityMeasure_wynerZivRandMeasure n hsd
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
  let x₀ : Fin n → EuclideanSpace ℝ (Fin d) := 0
  let y₀ : Fin n → EuclideanSpace ℝ (Fin d) := ![0, e0]
  have hvalid₀ : ValidDistances x₀ y₀ Δs Δc := by
    rw [validDistances_iff]
    refine ⟨fun i ↦ by fin_cases i <;> [exact hδ.le; exact zero_le_one],
      fun _ _ ↦ hδ.le, fun _ _ ↦ rfl, fun i ↦ ?_, fun _ _ ↦ by simpa [x₀, Δc] using hδ.le⟩
    fin_cases i
    · simpa [x₀, y₀, Δs] using hδ.le
    · simp [x₀, y₀, e0, Δs]
  have hL1 : L 1 = ClientChain.pair (by decide : (0 : Fin n) ≠ 1) :=
    pairChains_one (by decide) le_rfl
  have hlog_pos : 0 < Real.log (Real.sqrt (n : ℝ)) := by
    refine Real.log_pos ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num [n])
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast eight_le_wynerZivK (by norm_num : 2 ≤ n)
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hside0_pos : 0 < chainSideParam n d (Δs 0) := by
    rw [chainSideParam_def]
    exact Real.sqrt_pos.mpr (by dsimp only [Δs]; simp only [Matrix.cons_val_zero]; positivity)
  have hedge01_pos : 0 < chainEdgeParam n d (Δc 0 1) := by
    rw [chainEdgeParam_def]
    exact Real.sqrt_pos.mpr (by dsimp only [Δc]; positivity)
  have hε0_pos : 0 < chainEpsParam k (chainSideParam n d (Δs 0)) := by
    rw [chainEpsParam_def]; positivity
  have hε1_pos : 0 < chainEpsParam k (revChainWeight (fun a ↦ chainSideParam n d (Δs a))
      (fun a b ↦ chainEdgeParam n d (Δc a b)) [1, 0]) := by
    rw [revChainWeight_cons_cons, revChainWeight_singleton, chainEpsParam_def]
    have hw_pos : 0 < chainSideParam n d (Δs 0) + chainEdgeParam n d (Δc 0 1) :=
      add_pos hside0_pos hedge01_pos
    positivity
  have hpt : ∀ (ω : Fin n → ClientRand d),
      0 ≤ (ω 0).2.1 → 0 ≤ (ω 1).2.1 →
      unpadVec (chainProVec k W 1 (fun a ↦ chainSideParam n d (Δs a))
        (fun a b ↦ chainEdgeParam n d (Δc a b))
        (fun a ↦ zeroPadVec le_rfl (x₀ a)) (fun a ↦ zeroPadVec le_rfl (y₀ a)) ω (L 1)) =
      subsampleRotatedVec W (ω 1).1 1 (ω 1).2.2 0 e0 := by
    intro ω hu0 hu1
    rw [chainProVec_def,
      show (L 1).nodes.reverse = [1, 0] by rw [hL1, ClientChain.pair_nodes]; rfl,
      chainProRev_cons_cons, chainProRev_singleton]
    have hx0 : zeroPadVec le_rfl (x₀ 0) = 0 := by ext j; simp [x₀, zeroPadVec_apply]
    have hy0 : zeroPadVec le_rfl (y₀ 0) = 0 := by ext j; simp [y₀, zeroPadVec_apply]
    have hx1 : zeroPadVec le_rfl (x₀ 1) = 0 := by ext j; simp [x₀, zeroPadVec_apply]
    have hy1 : zeroPadVec le_rfl (y₀ 1) = e0 := by ext j; simp [y₀, zeroPadVec_apply]
    have hstep0 : subsampleRotatedVec W (ω 0).1 1 (ω 0).2.2
        (WithLp.toLp 2 fun j ↦ moduloQuantize k (chainEpsParam k (chainSideParam n d (Δs 0)))
          (hadamardRotate W (ω 0).1 (zeroPadVec le_rfl (y₀ 0)) j)
          (hadamardRotate W (ω 0).1 (zeroPadVec le_rfl (x₀ 0)) j) (ω 0).2.1)
        (zeroPadVec le_rfl (y₀ 0)) = 0 := by
      rw [hx0, hy0, hadamardRotate_zero]
      simp only [PiLp.zero_apply, moduloQuantize_zero_zero_of_pos hε0_pos hu0,
        subsampleRotatedVec_def]
      ext j; simp [hadamardInvRotate_apply]
    rw [hstep0, hx1, hy1, hadamardRotate_zero]
    have hzero : (WithLp.toLp 2 fun j : Fin d ↦
        moduloQuantize k (chainEpsParam k (revChainWeight (fun a ↦ chainSideParam n d (Δs a))
          (fun a b ↦ chainEdgeParam n d (Δc a b)) [1, 0]))
          ((0 : EuclideanSpace ℝ (Fin d)) j) ((0 : EuclideanSpace ℝ (Fin d)) j) (ω 1).2.1) =
        0 := by
      ext j
      simp only [PiLp.zero_apply, moduloQuantize_zero_zero_of_pos hε1_pos hu1]
    rw [hzero]; ext j; simp [unpadVec_apply]
  have hmeas_sub : Measurable (fun ω : ClientRand d ↦ subsampleRotatedVec W ω.1 1 ω.2.2 0 e0) := by
    simp only [subsampleRotatedVec_def]
    have hfst : Measurable (Prod.fst : ClientRand d → Fin d → ℝ) := measurable_fst
    have hsnd : Measurable (Prod.snd : ClientRand d → ℝ × Finset (Fin d)) := measurable_snd
    refine measurable_hadamardInvRotate_comp W hfst fun j ↦ ?_
    have hRy := measurable_hadamardRotate_coord_of W hfst e0 j
    exact hRy.add (Measurable.ite
      ((measurableSet_mem_finset j).preimage (measurable_snd.comp hsnd))
      (measurable_const.mul (measurable_const.sub hRy)) measurable_const)
  have hint_sub : Integrable (fun ω : ClientRand d ↦ subsampleRotatedVec W ω.1 1 ω.2.2 0 e0)
      (clientRandMeasure d s) := by
    refine Integrable.of_bound hmeas_sub.aestronglyMeasurable 2 ?_
    rw [clientRandMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)]
      with ω hω
    calc ‖subsampleRotatedVec W ω.1 1 ω.2.2 0 e0‖
        ≤ ‖subsampleRotatedVec W ω.1 1 ω.2.2 0 e0 - e0‖ + ‖e0‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub (subsampleRotatedVec W ω.1 1 ω.2.2 0 e0)
              e0 0
      _ ≤ |1| * ‖(0 : EuclideanSpace ℝ (Fin d)) - hadamardRotate W ω.1 e0‖ + ‖e0‖ :=
            add_le_add (norm_subsampleRotatedVec_sub_le hW hω 1 ω.2.2 0 e0) le_rfl
      _ = 2 := by
            rw [zero_sub, norm_neg, norm_hadamardRotate hW hω, abs_one]; simp [e0]; norm_num
  have hsub_int : (∫ ω : ClientRand d, subsampleRotatedVec W ω.1 1 ω.2.2 0 e0
      ∂(clientRandMeasure d s)) = (1 - (s : ℝ) / (d : ℝ)) • e0 := by
    rw [clientRandMeasure_def] at hint_sub ⊢
    rw [integral_prod _ hint_sub]
    have hae_r : ∀ᵐ rSign : Fin d → ℝ ∂rademacherSignMeasure d,
        (∫ p : ℝ × Finset (Fin d), subsampleRotatedVec W rSign 1 p.2 0 e0
          ∂(unitIntervalMeasure.prod (uniformSubsetMeasure d s))) =
        (1 - (s : ℝ) / (d : ℝ)) • e0 := by
      filter_upwards [ae_sign_rademacherSignMeasure d] with rSign hrSign
      have hmeas_r : Measurable (fun p : ℝ × Finset (Fin d) ↦
          subsampleRotatedVec W rSign 1 p.2 0 e0) :=
        Measurable.comp
          (measurable_of_countable fun S : Finset (Fin d) ↦
            subsampleRotatedVec W rSign 1 S 0 e0)
          (measurable_snd : Measurable (Prod.snd : ℝ × Finset (Fin d) → Finset (Fin d)))
      have hint_r : Integrable (fun p : ℝ × Finset (Fin d) ↦
          subsampleRotatedVec W rSign 1 p.2 0 e0)
          (unitIntervalMeasure.prod (uniformSubsetMeasure d s)) := by
        refine Integrable.of_bound hmeas_r.aestronglyMeasurable 2
          (Filter.Eventually.of_forall fun p ↦ ?_)
        calc ‖subsampleRotatedVec W rSign 1 p.2 0 e0‖
            ≤ ‖subsampleRotatedVec W rSign 1 p.2 0 e0 - e0‖ + ‖e0‖ := by
                simpa using norm_sub_le_norm_sub_add_norm_sub _ e0 0
          _ ≤ |1| * ‖(0 : EuclideanSpace ℝ (Fin d)) - hadamardRotate W rSign e0‖ + ‖e0‖ :=
                add_le_add (norm_subsampleRotatedVec_sub_le hW hrSign 1 p.2 0 e0) le_rfl
          _ = 2 := by
                rw [zero_sub, norm_neg, norm_hadamardRotate hW hrSign, abs_one]
                simp [e0]; norm_num
      rw [integral_prod _ hint_r]; dsimp only
      rw [integral_const, probReal_univ, one_smul]
      exact integral_subsampleRotatedVec_one_zero hs_pos hsd hW hrSign e0
    rw [integral_congr_ae hae_r, integral_const, probReal_univ, one_smul]
  have huC : ∀ᵐ ω : ClientRand d ∂(clientRandMeasure d s), 0 ≤ ω.2.1 := by
    rw [clientRandMeasure_def]
    have hu_prod : ∀ᵐ p : ℝ × Finset (Fin d) ∂(unitIntervalMeasure.prod (uniformSubsetMeasure d s)),
        0 ≤ p.1 :=
      (Measure.quasiMeasurePreserving_fst.ae ae_unitIntervalMeasure_mem).mono fun _ hp ↦ hp.1
    exact Measure.quasiMeasurePreserving_snd.ae hu_prod
  have huW : ∀ᵐ ω : Fin n → ClientRand d ∂(wynerZivRandMeasure n d s),
      ∀ a, 0 ≤ (ω a).2.1 := by
    rw [wynerZivRandMeasure_def]
    exact ae_all_iff.mpr fun a ↦
      (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d s) a).quasiMeasurePreserving.ae
        huC
  refine ⟨?_, ?_⟩
  · have hae : (fun ω : ClientRand d ↦
        (chainProSharedEstimator n d d k le_rfl 1 Δs Δc W L).estimate 1 x₀ y₀ ω) =ᵐ[
        clientRandMeasure d s]
        fun ω : ClientRand d ↦ subsampleRotatedVec W ω.1 1 ω.2.2 0 e0 := by
      filter_upwards [huC] with ω hω
      rw [chainProSharedEstimator_apply]; exact hpt (fun _ ↦ ω) hω hω
    have hint_est : Integrable
        ((chainProSharedEstimator n d d k le_rfl 1 Δs Δc W L).estimate 1 x₀ y₀)
        (clientRandMeasure d s) := hint_sub.congr hae.symm
    have hle := norm_sq_bias_le_worstCaseSqBias hvalid₀ hint_est
    rw [integral_congr_ae hae, hsub_int] at hle
    simpa [x₀, e0, norm_smul, Real.norm_eq_abs, sq_abs] using hle
  · have hae : (fun ω : Fin n → ClientRand d ↦
        (chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L).estimate 1 x₀ y₀ ω) =ᵐ[
        wynerZivRandMeasure n d s]
        fun ω : Fin n → ClientRand d ↦ subsampleRotatedVec W (ω 1).1 1 (ω 1).2.2 0 e0 := by
      filter_upwards [huW] with ω hω
      rw [chainProIndepEstimator_apply]; exact hpt ω (hω 0) (hω 1)
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d s) 1
    have hint_subW : Integrable
        (fun ω : Fin n → ClientRand d ↦ subsampleRotatedVec W (ω 1).1 1 (ω 1).2.2 0 e0)
        (wynerZivRandMeasure n d s) := by
      rw [wynerZivRandMeasure_def]
      exact hmp.integrable_comp_of_integrable hint_sub
    have hint_est : Integrable
        ((chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L).estimate 1 x₀ y₀)
        (wynerZivRandMeasure n d s) := hint_subW.congr hae.symm
    have hmap := hmp.map_eq
    have heval_int :
        (∫ ω : Fin n → ClientRand d, subsampleRotatedVec W (ω 1).1 1 (ω 1).2.2 0 e0
          ∂(Measure.pi fun _ : Fin n ↦ clientRandMeasure d s)) =
        ∫ ω₁ : ClientRand d, subsampleRotatedVec W ω₁.1 1 ω₁.2.2 0 e0
          ∂(clientRandMeasure d s) := by
      conv_rhs => rw [← hmap]
      rw [integral_map (measurable_pi_apply 1).aemeasurable
        (by rw [hmap]; exact hmeas_sub.aestronglyMeasurable)]
    have hint_eq : (∫ ω : Fin n → ClientRand d,
        (chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L).estimate 1 x₀ y₀ ω
          ∂wynerZivRandMeasure n d s) = ((1 : ℝ) - (s : ℝ) / (d : ℝ)) • e0 := by
      rw [integral_congr_ae hae, wynerZivRandMeasure_def, heval_int, hsub_int]
    have hle := norm_sq_bias_le_worstCaseSqBias hvalid₀ hint_est
    rw [hint_eq] at hle
    simpa [x₀, e0, norm_smul, Real.norm_eq_abs, sq_abs] using hle

/-- Refutation of Lemma 3 (`\label{lossyq}`, `final.tex:626-673`) under literal unscaled Eq. (9)
(`c = 1`, `final.tex:331-332`): for `n = 2, d = 8, r = 6, s = 2 (μ = 1/4)`, strictly positive
`Δs = ![1/100, 1]` and `Δc = fun _ _ ↦ 1/100` (so every quantizer step `ε > 0`),
`chainMREstimator` has `β_1(Q_{M,R}) < 9/16`, whereas BOTH `chainProSharedEstimator` and
`chainProIndepEstimator` have `β_1(Q_Pro) ≥ 9/16`, refuting `β_1(Q_Pro) = β_1(Q_{M,R})`. -/
theorem lemma3_refutation_chainPro_unscaled :
    let n : ℕ := 2
    let d : ℕ := 8
    let k : ℕ := wynerZivK n
    let s : ℕ := 2
    let W : Matrix (Fin d) (Fin d) ℝ := sylvesterHadamard 3
    let δ : ℝ := (1 : ℝ) / 100
    let Δs : Fin n → ℝ := ![δ, 1]
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ δ
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (by decide)
    let P_MR : Measure ((Fin d → ℝ) × ℝ) := (rademacherSignMeasure d).prod unitIntervalMeasure
    (∀ i, 0 < Δs i) ∧
      (∀ i j, 0 < Δc i j) ∧
      worstCaseSqBias P_MR Δs Δc (chainMREstimator n d d k le_rfl Δs Δc W L) 1 <
        ENNReal.ofReal ((9 : ℝ) / 16) ∧
      ENNReal.ofReal ((9 : ℝ) / 16) ≤ worstCaseSqBias (clientRandMeasure d s) Δs Δc
        (chainProSharedEstimator n d d k le_rfl 1 Δs Δc W L) 1 ∧
      ENNReal.ofReal ((9 : ℝ) / 16) ≤ worstCaseSqBias (wynerZivRandMeasure n d s) Δs Δc
        (chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L) 1 := by
  intro n d k s W δ Δs Δc L P_MR
  have hW : W.IsHadamard := isHadamard_sylvesterHadamard 3
  have hδ : (0 : ℝ) < δ := by norm_num [δ]
  have hL1 : L 1 = ClientChain.pair (by decide : (0 : Fin n) ≠ 1) :=
    pairChains_one (by decide) le_rfl
  have hrev1 : (L 1).nodes.reverse = [1, 0] := by rw [hL1, ClientChain.pair_nodes]; rfl
  have hk8 : 8 ≤ k := eight_le_wynerZivK (by norm_num : 2 ≤ n)
  have hk4 : 4 ≤ k := le_trans (by norm_num) hk8
  have hzero_rfl : ∀ v : EuclideanSpace ℝ (Fin d), zeroPadVec (le_refl d) v = v := fun v ↦ by
    ext j; simp [zeroPadVec_apply]
  have hunpad_rfl : ∀ v : EuclideanSpace ℝ (Fin d),
      (unpadVec v : EuclideanSpace ℝ (Fin d)) = v := fun v ↦ by
    ext j; simp [unpadVec_apply]
  have hest_eq : ∀ (x y : Fin n → EuclideanSpace ℝ (Fin d)),
      (chainMREstimator n d d k le_rfl Δs Δc W L).estimate 1 x y =
        fun p : (Fin d → ℝ) × ℝ ↦
          chainMRRev k W (fun a ↦ chainSideParam n d (Δs a))
            (fun a b ↦ chainEdgeParam n d (Δc a b)) x y p.1 p.2 [1, 0] := fun x y ↦ by
    funext p
    rw [chainMREstimator_apply, chainMRVec_def, hrev1, hunpad_rfl]
    simp_rw [hzero_rfl]
  have hMR_le : worstCaseSqBias P_MR Δs Δc (chainMREstimator n d d k le_rfl Δs Δc W L) 1 ≤
      ENNReal.ofReal (1 / 5) := by
    refine worstCaseSqBias_le (fun x y _ ↦ ?_) (fun x y hxy ↦ ?_)
    · rw [hest_eq x y]
      exact (integrable_chainMRRev_err (k := k) hW (fun a ↦ chainSideParam n d (Δs a))
        (fun a b ↦ chainEdgeParam n d (Δc a b)) x y [1, 0] 1).2.2
    · rw [hest_eq x y]
      have hbase := chainMR_alpha_beta_base (k := k) (by decide : 1 ≤ n) (by decide : 1 ≤ d)
        hk4 hW hxy 0
      have hstep := chainMR_alpha_beta_step (k := k) (by decide : 1 ≤ n) (by decide : 1 ≤ d)
        hk4 hW hxy 1 0 []
      dsimp only at hbase hstep
      rw [show ([1, 0] : List (Fin n)).length = 2 from rfl,
        revChainWeight_cons_cons, revChainWeight_singleton] at hstep
      have hlog_le : Real.log (Real.sqrt (2 : ℝ)) ≤ 1 := by
        rw [Real.log_sqrt (by norm_num)]
        linarith only [Real.log_two_lt_d9]
      have hk_r : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
      have h36_le : (36 : ℝ) ≤ ((k : ℝ) - 2) ^ 2 := by nlinarith only [hk_r]
      have hΔ0 : Δs 0 = δ := by simp [Δs]
      have hΔ01 : Δc 0 1 = δ := rfl
      have hterm_base : 24 * (Δs 0) ^ 2 * Real.log (Real.sqrt (n : ℝ)) / ((k : ℝ) - 2) ^ 2 ≤
          δ ^ 2 := by
        rw [hΔ0, div_le_iff₀ (by linarith only [h36_le] : (0 : ℝ) < ((k : ℝ) - 2) ^ 2)]
        have h1 : 24 * δ ^ 2 * Real.log (Real.sqrt (2 : ℝ)) ≤ 24 * δ ^ 2 := by
          nlinarith only [hlog_le, sq_nonneg δ]
        change 24 * δ ^ 2 * Real.log (Real.sqrt (2 : ℝ)) ≤ δ ^ 2 * ((k : ℝ) - 2) ^ 2
        nlinarith only [h1, h36_le, sq_nonneg δ]
      have hn2 : (n : ℝ) = 2 := by norm_num [n]
      have hmse0 : ∫ p : (Fin d → ℝ) × ℝ,
          ‖chainMRRev k W (fun a ↦ chainSideParam n d (Δs a))
            (fun a b ↦ chainEdgeParam n d (Δc a b)) x y p.1 p.2 [0] - x 0‖ ^ 2 ∂P_MR ≤
          78 * δ ^ 2 := by
        have hb1 := hbase.1
        rw [hΔ0, hn2] at hb1
        have htb : 24 * δ ^ 2 * Real.log (Real.sqrt 2) / ((k : ℝ) - 2) ^ 2 ≤ δ ^ 2 := by
          simpa only [hΔ0, hn2] using hterm_base
        dsimp only [P_MR] at hb1 ⊢
        calc _ ≤ 24 * δ ^ 2 * Real.log (Real.sqrt 2) / ((k : ℝ) - 2) ^ 2 +
              154 * δ ^ 2 / 2 := hb1
          _ ≤ δ ^ 2 + 154 * δ ^ 2 / 2 := add_le_add htb le_rfl
          _ = 78 * δ ^ 2 := by ring
      have hC_lt : chainCoeffC 2 2 < 848 := chainCoeffC_two_two_lt
      have hstep_b := hstep.2
      rw [hΔ0, hΔ01] at hstep_b
      have hcoeff_bd : chainCoeffC 2 n * (δ ^ 2 + δ ^ 2 + δ ^ 2) / (n : ℝ) ≤
          1272 * δ ^ 2 := by
        rw [hn2]
        change chainCoeffC 2 2 * (δ ^ 2 + δ ^ 2 + δ ^ 2) / (2 : ℝ) ≤ 1272 * δ ^ 2
        nlinarith only [hC_lt, sq_nonneg δ]
      have hfinal : ‖(∫ p : (Fin d → ℝ) × ℝ,
          chainMRRev k W (fun a ↦ chainSideParam n d (Δs a))
            (fun a b ↦ chainEdgeParam n d (Δc a b)) x y p.1 p.2 [1, 0] ∂P_MR) - x 1‖ ^ 2 ≤
          1506 * δ ^ 2 := by
        dsimp only [P_MR] at hstep_b hmse0 ⊢
        calc _ ≤ chainCoeffC 2 n * (δ ^ 2 + δ ^ 2 + δ ^ 2) / (n : ℝ) +
              3 * ∫ p : (Fin d → ℝ) × ℝ,
                ‖chainMRRev k W (fun a ↦ chainSideParam n d (Δs a))
                  (fun a b ↦ chainEdgeParam n d (Δc a b)) x y p.1 p.2 [0] - x 0‖ ^ 2
                ∂((rademacherSignMeasure d).prod unitIntervalMeasure) := hstep_b
          _ ≤ 1272 * δ ^ 2 + 3 * (78 * δ ^ 2) :=
              add_le_add hcoeff_bd (mul_le_mul_of_nonneg_left hmse0 (by norm_num))
          _ = 1506 * δ ^ 2 := by ring
      have hnum : 1506 * δ ^ 2 ≤ 1 / 5 := by norm_num [δ]
      exact hfinal.trans hnum
  have hMR_lt : worstCaseSqBias P_MR Δs Δc (chainMREstimator n d d k le_rfl Δs Δc W L) 1 <
      ENNReal.ofReal ((9 : ℝ) / 16) :=
    lt_of_le_of_lt hMR_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have hpro := unscaled_chainPro_bias_ge (by decide : 1 ≤ s) (by decide : s ≤ d) hW
    (by decide : 0 < d) hδ
  dsimp only at hpro
  have h916 : (1 - (s : ℝ) / (d : ℝ)) ^ 2 = 9 / 16 := by norm_num [s, d]
  rw [h916] at hpro
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [Δs, δ], fun _ _ ↦ hδ, hMR_lt, hpro.1, hpro.2⟩

end Papers.arxiv_2102_02525
