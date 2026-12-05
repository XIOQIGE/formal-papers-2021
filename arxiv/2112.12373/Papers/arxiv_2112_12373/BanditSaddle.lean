module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navjot Singh, Xuanyu Cao, Suhas Diggavi,
   Tamer Basar, "Decentralized Multi-Task Stochastic Optimization With Compressed
   Communications", arXiv:2112.12373, https://arxiv.org/abs/2112.12373. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12373.BanditBounds
public import Papers.arxiv_2112_12373.SampleConvergence

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bandit-Feedback Saddle-Point Bound, Smoothing Perturbations, and Key Inequality

Formalization of the bandit-feedback saddle-point bound, direct
chaining with Proposition 2, Proposition 1, and Lemma 4 for the
smoothed Lagrangian inequality (`\eqref{eq:proofb_11}`), uniform dual-iterate norm bound,
ball-smoothing and shrunk-optimum perturbation bounds (`\eqref{eq:interim_6}`,
`\eqref{eq:interim_9}`, `\eqref{eq:interim_13}`), and the aggregated key inequality
(`\eqref{eq:proofb_13}`) for Algorithm 2.

## Main declarations

- **Lemma 3**: `lemma3_bandit_saddle_bound`,
  `lemma3_bandit_saddle_bound_paper_sum`.
- **Smoothed Lagrangian saddle inequality (`\eqref{eq:proofb_11}`)**: `bandit_proofb_11_ineq`.
- **Dual norm and perturbation bounds**: `norm_banditDualState_le_div`,
  `bandit_smoothed_lower_bound`, `bandit_smoothed_shrunkOpt_upper_bound`,
  `bandit_dual_constr_shrunkOpt_bound`, `bandit_proofb_13_ineq`.

## Source correspondence

Anchored to `proof_bandit.tex` and `appendix_bandit.tex`
(`\eqref{eq:proofb_9}`–`\eqref{eq:proofb_13}`,
`\eqref{eq:interim_6}`, `\eqref{eq:interim_9}`, `\eqref{eq:interim_13}`).
-/

public section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_12373

/-! ### 1. Lemma 3: Surrogate Saddle-Point Bound -/

section Lemma3

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_sq_int {E : Type*} [NormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E}
    (hf : MemLp f 2 μ) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
  have h : @MemLp Ω E _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace f 2 μ := by
    convert hf
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private lemma integrable_inner_of_memLp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _))

private lemma bandit_dual_quad_diff_le (P : MultiTaskProblem n d G Ξ) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hη : 0 < η) (ζ : ℝ) (ξ : ∀ i, Ξ i) (x₀ : PrimalVec n d) (lam₀ lam : DualVec G) :
    banditLagrangian P δ η ζ ξ x₀ lam - banditLagrangian P δ η ζ ξ x₀ lam₀ ≤
      ⟪dualGradBanditL P δ η x₀ lam₀, lam - lam₀⟫_ℝ := by
  have hid : (banditLagrangian P δ η ζ ξ x₀ lam - banditLagrangian P δ η ζ ξ x₀ lam₀) -
      ⟪dualGradBanditL P δ η x₀ lam₀, lam - lam₀⟫_ℝ = -(δ * η / 2) * ‖lam - lam₀‖ ^ 2 := by
    rw [banditLagrangian_def, banditLagrangian_def, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, dualGradBanditL_apply,
      Real.norm_eq_abs, sq_abs]; ring
  linarith [show 0 ≤ (δ * η / 2) * ‖lam - lam₀‖ ^ 2 by positivity]

private lemma metricProj_inner_step_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {η : ℝ} (hη : 0 < η) {S : Set H} {u u1 a g : H}
    (h1 : u1 = Optimization.metricProj S (u + η • g)) (hmem : a ∈ S) :
    ⟪g, a - u⟫_ℝ ≤ (1 / (2 * η)) * (‖a - u‖ ^ 2 - ‖a - u1‖ ^ 2) + (η / 2) * ‖g‖ ^ 2 := by
  have hp := fact1_proj_bound_sq (y := u + η • g) hmem
  rw [← h1, show a - (u + η • g) = (a - u) - η • g by abel, norm_sub_sq_real (a - u) (η • g),
    inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow,
    real_inner_comm g (a - u)] at hp
  rw [← mul_le_mul_iff_right₀ (show 0 < 2 * η by positivity)]
  linarith [show ((1 / (2 * η)) * (‖a - u‖ ^ 2 - ‖a - u1‖ ^ 2) + (η / 2) * ‖g‖ ^ 2) *
    (2 * η) = (‖a - u‖ ^ 2 - ‖a - u1‖ ^ 2) + η ^ 2 * ‖g‖ ^ 2 by field_simp [hη.ne']]

private lemma bandit_abstract_sum_bound (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    {δ η : ℝ} (hη : 0 < η) {x : PrimalVec n d} (hx : x ∈ primalSet (shrunkSet P.domain y₀ r ζ))
    {lam : DualVec G} (hlam : lam ∈ DualNonneg G) (T : ℕ) {diff : ℕ → Ω → ℝ}
    (hdiff_int : ∀ t, Integrable (diff t) src.prob)
    (hstep_le : ∀ t ω, diff t ω ≤
      ⟪banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω),
          banditPrimalState C src δ η t ω - x⟫_ℝ +
        ⟪dualGradBanditL P δ η (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω),
          lam - banditDualState C src δ η t ω⟫_ℝ) :
    ∑ t ∈ Finset.range T, ∫ ω, diff t ω ∂src.prob ≤
      (η / 2) * ∑ t ∈ Finset.range T, ∫ ω,
        (2 * ‖banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)‖ ^ 2 +
          ‖dualGradBanditL P δ η (banditPrimalState C src δ η t ω)
            (banditDualState C src δ η t ω)‖ ^ 2) ∂src.prob +
      (1 / (2 * η)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖banditPrimalState C src δ η t ω - banditRawState C src δ η t ω‖ ^ 2 ∂src.prob +
      (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) := by
  let rS := banditRawState C src δ η; let pS := banditPrimalState C src δ η
  let lS := banditDualState C src δ η; have h2η : 0 < 2 * η := by positivity
  let pV (t : ℕ) (ω : Ω) := banditGradEst P ζ (fun i ↦ src.dir t i ω)
    (fun i ↦ src.sample t i ω) (pS t ω) (lS t ω)
  let gL (t : ℕ) (ω : Ω) := dualGradBanditL P δ η (pS t ω) (lS t ω)
  have hstep_pt (t : ℕ) (ω : Ω) : diff t ω ≤
      (1 / (2 * η)) * (‖lam - lS t ω‖ ^ 2 - ‖lam - lS (t + 1) ω‖ ^ 2) +
      (1 / (2 * η)) * (‖x - rS t ω‖ ^ 2 - ‖x - rS (t + 1) ω‖ ^ 2) +
      (1 / (2 * η)) * ‖pS t ω - rS t ω‖ ^ 2 + (η / 2) * (2 * ‖pV t ω‖ ^ 2 + ‖gL t ω‖ ^ 2) := by
    have hp_step : ⟪pV t ω, rS t ω - x⟫_ℝ ≤
        (1 / (2 * η)) * (‖x - rS t ω‖ ^ 2 - ‖x - rS (t + 1) ω‖ ^ 2) + (η / 2) * ‖pV t ω‖ ^ 2 := by
      have h1 : rS (t + 1) ω = Optimization.metricProj (primalSet (shrunkSet P.domain y₀ r ζ))
          (rS t ω + η • (-pV t ω)) := by
        dsimp only [rS, pV]; rw [banditRawState_succ, smul_neg, sub_eq_add_neg]
      simpa only [inner_neg_left, ← inner_neg_right, neg_sub, norm_neg] using
        metricProj_inner_step_le hη h1 hx
    have hd_step : ⟪gL t ω, lam - lS t ω⟫_ℝ ≤ (1 / (2 * η)) *
        (‖lam - lS t ω‖ ^ 2 - ‖lam - lS (t + 1) ω‖ ^ 2) + (η / 2) * ‖gL t ω‖ ^ 2 :=
      metricProj_inner_step_le hη (show lS (t + 1) ω =
        Optimization.metricProj (DualNonneg G) (lS t ω + η • gL t ω) by
          dsimp only [lS, gL]; rw [banditDualState_succ, metricProj_dualNonneg]) hlam
    have hyoung : ⟪pV t ω, pS t ω - rS t ω⟫_ℝ ≤
        (η / 2) * ‖pV t ω‖ ^ 2 + (1 / (2 * η)) * ‖pS t ω - rS t ω‖ ^ 2 := by
      rw [← mul_le_mul_iff_right₀ h2η]
      linarith [show ((η / 2) * ‖pV t ω‖ ^ 2 + (1 / (2 * η)) * ‖pS t ω - rS t ω‖ ^ 2) * (2 * η) =
          η ^ 2 * ‖pV t ω‖ ^ 2 + ‖pS t ω - rS t ω‖ ^ 2 by field_simp [hη.ne'],
        mul_le_mul_of_nonneg_right (real_inner_le_norm (pV t ω) (pS t ω - rS t ω)) h2η.le,
        sq_nonneg (η * ‖pV t ω‖ - ‖pS t ω - rS t ω‖)]
    have hsplit : ⟪pV t ω, pS t ω - x⟫_ℝ =
        ⟪pV t ω, rS t ω - x⟫_ℝ + ⟪pV t ω, pS t ω - rS t ω⟫_ℝ := by
      rw [← inner_add_right, show (rS t ω - x) + (pS t ω - rS t ω) = pS t ω - x by abel]
    linarith [hstep_le t ω]
  have hpr_int (t : ℕ) : Integrable (fun ω ↦ ‖pS t ω - rS t ω‖ ^ 2) src.prob :=
    memLp_sq_int ((memLp_banditPrimalState hA1 hA5 hReg hζ0 hζr hC src δ η t).sub
      (memLp_banditRawState hA1 hA5 hReg hζ0 hζr hC src δ η t))
  have hgrad_int (t : ℕ) : Integrable (fun ω ↦ 2 * ‖pV t ω‖ ^ 2 + ‖gL t ω‖ ^ 2) src.prob :=
    ((memLp_sq_int (memLp_banditGradEst_step hA1 hA2 hA3 hA4 hA5 hReg hζ0 hζr hC src δ η
      t)).const_mul 2).add (memLp_sq_int (memLp_dualGradBanditL_step hA1 hA4 hA5 hReg hζ0 hζr hC
        src δ η t))
  let f1 (ω : Ω) := (η / 2) * ∑ t ∈ Finset.range T, (2 * ‖pV t ω‖ ^ 2 + ‖gL t ω‖ ^ 2)
  let f2 (ω : Ω) := (1 / (2 * η)) * ∑ t ∈ Finset.range T, ‖pS t ω - rS t ω‖ ^ 2
  have hsum_pt (ω : Ω) : ∑ t ∈ Finset.range T, diff t ω ≤
      f1 ω + f2 ω + (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) := by
    have hs := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ hstep_pt t ω
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have htele_l : ∑ t ∈ Finset.range T, (‖lam - lS t ω‖ ^ 2 - ‖lam - lS (t + 1) ω‖ ^ 2) ≤
        ‖lam‖ ^ 2 := by
      rw [Finset.sum_range_sub' (fun t ↦ ‖lam - lS t ω‖ ^ 2) T, show lS 0 ω = 0 from rfl, sub_zero]
      linarith [sq_nonneg ‖lam - lS T ω‖]
    have htele_x : ∑ t ∈ Finset.range T, (‖x - rS t ω‖ ^ 2 - ‖x - rS (t + 1) ω‖ ^ 2) ≤
        4 * R ^ 2 := by
      rw [Finset.sum_range_sub' (fun t ↦ ‖x - rS t ω‖ ^ 2) T]
      have hnorm : ‖x - rS 0 ω‖ ≤ 2 * R := (norm_sub_le _ _).trans (by
        linarith [norm_primalVec_le hA1 (fun i ↦ shrunkSet_subset hA1 hA5 hζ0 hζr (hx i)),
          norm_banditRawState_le C src δ η hA1 hA5 hζ0 hζr 0 ω])
      linarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2, sq_nonneg ‖x - rS T ω‖]
    have hf1_eq : f1 ω = (η / 2) * (2 * ∑ t ∈ Finset.range T, ‖pV t ω‖ ^ 2 +
        ∑ t ∈ Finset.range T, ‖gL t ω‖ ^ 2) := by
      dsimp only [f1]; rw [Finset.sum_add_distrib, Finset.mul_sum]
    linarith [hs, hf1_eq, mul_le_mul_of_nonneg_left htele_l (by positivity : 0 ≤ 1 / (2 * η)),
      mul_le_mul_of_nonneg_left htele_x (by positivity : 0 ≤ 1 / (2 * η))]
  have hf1 := (integrable_finsetSum (Finset.range T) fun t _ ↦ hgrad_int t).const_mul (η / 2)
  have hf2 := (integrable_finsetSum (Finset.range T) fun t _ ↦ hpr_int t).const_mul (1 / (2 * η))
  have hint := integral_mono (integrable_finsetSum _ fun t _ ↦ hdiff_int t)
    ((hf1.add hf2).add (integrable_const _)) hsum_pt
  have ha1 := integral_add (hf1.add hf2)
    (integrable_const ((1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2)))
  have ha2 := integral_add hf1 hf2
  dsimp only [Pi.add_apply] at hint ha1 ha2
  rw [← integral_finsetSum (Finset.range T) fun t _ ↦ hdiff_int t]
  refine hint.trans_eq ?_
  dsimp only [f1, f2, pV, gL, pS, rS, lS] at ha1 ha2 ⊢
  rw [ha1, ha2, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun t _ ↦ hgrad_int t, integral_finsetSum _ fun t _ ↦ hpr_int t]

/-- Saddle-point regret bound for the linearized bandit surrogate along Algorithm 2 iterates
(in its sharp telescoped form used in `\eqref{eq:proofb_9}`). -/
theorem lemma3_bandit_saddle_bound (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ : 0 < ζ)
    (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {δ η : ℝ}
    (hη : 0 < η) (hδ : 0 ≤ δ) {x : PrimalVec n d}
    (hx : x ∈ primalSet (shrunkSet P.domain y₀ r ζ)) {lam : DualVec G}
    (hlam : lam ∈ DualNonneg G) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω,
      (banditSurrogate P δ η ζ
          (banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω))
          (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)
          (banditPrimalState C src δ η t ω) lam -
        banditSurrogate P δ η ζ
          (banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω))
          (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)
          x (banditDualState C src δ η t ω)) ∂src.prob ≤
      (η / 2) * ∑ t ∈ Finset.range T, ∫ ω,
        (2 * ‖banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)‖ ^ 2 +
          ‖dualGradBanditL P δ η (banditPrimalState C src δ η t ω)
            (banditDualState C src δ η t ω)‖ ^ 2) ∂src.prob +
      (1 / (2 * η)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖banditPrimalState C src δ η t ω - banditRawState C src δ η t ω‖ ^ 2 ∂src.prob +
      (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) := by
  refine bandit_abstract_sum_bound hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr hC src hη hx hlam T
    (fun t ↦ ?_) (fun t ω ↦ ?_)
  · simp_rw [banditSurrogate_sub_eq]
    obtain ⟨B, _, hB⟩ := norm_banditDualState_le C src δ η hA1 hA4 hA5 hζ.le hζr t
    exact ((integrable_banditLagrangian_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr src δ η t
        (banditIterates_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t).2.2.2.1
        (banditPrimalState_mem C src δ η hA1 hA5 t) measurable_const ⟨‖lam‖, fun _ ↦ le_rfl⟩).sub
      (integrable_banditLagrangian_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr src δ η t
        measurable_const (fun _ ↦ hx)
        (banditDualState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t) ⟨B, hB⟩)).add
      (integrable_inner_of_memLp
        ((memLp_banditGradEst_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr hC src δ η t).sub
          (memLp_primalGradBanditL_step hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src δ η t))
        ((memLp_banditPrimalState hA1 hA5 hReg hζ.le hζr hC src δ η t).sub (memLp_const x)))
  · let x₀ := banditPrimalState C src δ η t ω; let l₀ := banditDualState C src δ η t ω
    let ξ := fun i ↦ src.sample t i ω; let pVal := banditGradEst P ζ (fun i ↦ src.dir t i ω) ξ x₀ l₀
    have hgrad_p := hasGradientAt_banditSurrogate_primal hA1 hReg δ η hζ pVal ξ
      (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ.le hζr t ω) l₀
    have hp_tan := local_convexOn_inner_gradient_sub_le
      (convexOn_banditSurrogate_primal hA1 hA5 hA2 hReg hζ.le hζr δ η pVal ξ x₀ l₀
        (banditDualState_mem_dualNonneg C src δ η t ω))
      (banditPrimalState_mem C src δ η hA1 hA5 t ω) hx hgrad_p.differentiableAt
    rw [hgrad_p.gradient, show ⟪pVal, x - x₀⟫_ℝ = -⟪pVal, x₀ - x⟫_ℝ by
      rw [← inner_neg_right, neg_sub]] at hp_tan
    have hd_diff : banditSurrogate P δ η ζ pVal ξ x₀ l₀ x₀ lam -
        banditSurrogate P δ η ζ pVal ξ x₀ l₀ x₀ l₀ ≤ ⟪dualGradBanditL P δ η x₀ l₀, lam - l₀⟫_ℝ := by
      simp only [banditSurrogate_def, add_sub_add_right_eq_sub]
      exact bandit_dual_quad_diff_le P hδ hη ζ ξ x₀ l₀ lam
    linarith

/-- Literal display form of  with the outer sum
`(1 / (2 * η)) * ∑ _ ∈ Finset.range T, (‖lam‖ ^ 2 + 4 * R ^ 2)` for `1 ≤ T`. -/
theorem lemma3_bandit_saddle_bound_paper_sum (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ : 0 < ζ) (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {δ η : ℝ}
    (hη : 0 < η) (hδ : 0 ≤ δ) {x : PrimalVec n d}
    (hx : x ∈ primalSet (shrunkSet P.domain y₀ r ζ)) {lam : DualVec G}
    (hlam : lam ∈ DualNonneg G) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, ∫ ω,
      (banditSurrogate P δ η ζ
          (banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω))
          (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)
          (banditPrimalState C src δ η t ω) lam -
        banditSurrogate P δ η ζ
          (banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω))
          (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)
          x (banditDualState C src δ η t ω)) ∂src.prob ≤
      (η / 2) * ∑ t ∈ Finset.range T, ∫ ω,
        (2 * ‖banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)‖ ^ 2 +
          ‖dualGradBanditL P δ η (banditPrimalState C src δ η t ω)
            (banditDualState C src δ η t ω)‖ ^ 2) ∂src.prob +
      (1 / (2 * η)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖banditPrimalState C src δ η t ω - banditRawState C src δ η t ω‖ ^ 2 ∂src.prob +
      (1 / (2 * η)) * ∑ _t ∈ Finset.range T, (‖lam‖ ^ 2 + 4 * R ^ 2) := by
  have h1 := lemma3_bandit_saddle_bound hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src hη hδ hx hlam T
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT)
    (by positivity : 0 ≤ ‖lam‖ ^ 2 + 4 * R ^ 2), show (0 : ℝ) ≤ 1 / (2 * η) by positivity]

end Lemma3

/-! ### 2. Smoothed Saddle Inequality (`\eqref{eq:proofb_11}`) and Expectation Helpers -/

section SmoothedSaddleInequality

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def projUnitBall (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨Optimization.metricProj (Metric.closedBall 0 1) u, Optimization.metricProj_mem
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ isClosed_closedBall (convex_closedBall 0 1) u⟩

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun a ↦ f a ^ 2) μ) : (∫ a, f a ∂μ) ^ 2 ≤ ∫ a, f a ^ 2 ∂μ := by
  set m := ∫ a, f a ∂μ; have hnn : 0 ≤ ∫ a, (f a - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun a ↦ f a ^ 2 - 2 * m * f a) μ := hf2.sub (hf.const_mul (2 * m))
  rw [show (fun a ↦ (f a - m) ^ 2) = fun a ↦ (f a ^ 2 - 2 * m * f a) + m ^ 2 by ext a; ring,
    integral_add h1 (integrable_const (m ^ 2)), integral_sub hf2 (hf.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  linarith

private lemma integral_abs_cost_sub_le (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hReg : IsRegularProblem P) (i : Fin n) {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    ∫ ξ, |P.cost i u ξ - P.cost i v ξ| ∂P.sampleLaw i ≤ 2 * P.objectiveBound i * ‖u - v‖ := by
  have : IsProbabilityMeasure (P.sampleLaw i) := hReg.1 i
  have hsq : ∫ ξ, |P.cost i u ξ - P.cost i v ξ| ^ 2 ∂P.sampleLaw i ≤
      (2 * P.objectiveBound i * ‖u - v‖) ^ 2 := by
    simp_rw [sq_abs]
    exact (fact5_cost_diff_sq_bound (i := i) hA2 hA3 hReg hu hv).trans_eq (by ring)
  have h2 : Integrable (fun ξ ↦ |P.cost i u ξ - P.cost i v ξ| ^ 2) (P.sampleLaw i) := by
    simp_rw [sq_abs]; exact integrable_cost_sub_sq hA2 hA3 hReg hu hv
  exact (abs_le_of_sq_le_sq' ((sq_integral_le_integral_sq_prob
    ((hReg.2.1 i u hu).2.sub (hReg.2.1 i v hv).2).abs h2).trans hsq)
    (mul_nonneg (mul_nonneg (by norm_num) (hA3.1 i).le) (norm_nonneg _))).2

private lemma fubini_bandit_cost_node (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ) (i : Fin n)
    {X : Ω → P.domain} (hX_step : Measurable[banditStepSigma src t] X) :
    Integrable (fun ω ↦ P.cost i (X ω).1 (src.sample t i ω)) src.prob ∧
      ∫ ω, P.cost i (X ω).1 (src.sample t i ω) ∂src.prob =
        ∫ ω, expectedNodeCost P i (X ω).1 ∂src.prob := by
  have : IsProbabilityMeasure (P.sampleLaw i) := hReg.1 i
  have hX_meas : Measurable X := hX_step.mono (banditStepSigma_le src t) le_rfl
  have : IsProbabilityMeasure (src.prob.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hind : X ⟂ᵢ[src.prob] src.sample t i :=
    (indep_of_indep_of_le (indep_sample_banditStepSigma_sup_dir src t i) le_rfl
      (measurable_iff_comap_le.mp (hX_step.mono le_sup_left le_rfl))).symm
  have hmap : src.prob.map (fun ω ↦ (X ω, src.sample t i ω)) =
      (src.prob.map X).prod (P.sampleLaw i) := by
    rw [hind.map_prod_eq_prod_map_map hX_meas.aemeasurable (src.sample_meas t i).aemeasurable,
      src.sample_law t i]
  let Φ : P.domain × Ξ i → ℝ := fun p ↦ P.cost i p.1.1 p.2
  have hΦ_meas : Measurable Φ := caratheodory_cost_measurable hReg i
  have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast i.pos)
  let M₀ : ℝ := (∫ ξ, |P.cost i y₀ ξ| ∂P.sampleLaw i) + 4 * P.objectiveBound i * R
  have hslice (u : P.domain) : ∫ ξ, |P.cost i u.1 ξ| ∂P.sampleLaw i ≤ M₀ := by
    have h1 := (hA1.2.2.2.2 u.1 u.2).trans (div_le_self hA1.2.2.2.1.le h1n)
    have h2 := (hA1.2.2.2.2 y₀ hA5.center_mem).trans (div_le_self hA1.2.2.2.1.le h1n)
    have htri : ∫ ξ, |P.cost i u.1 ξ| ∂P.sampleLaw i ≤ (∫ ξ, |P.cost i y₀ ξ| ∂P.sampleLaw i) +
        ∫ ξ, |P.cost i u.1 ξ - P.cost i y₀ ξ| ∂P.sampleLaw i :=
      (integral_mono (hReg.2.1 i u.1 u.2).2.abs ((hReg.2.1 i y₀ hA5.center_mem).2.abs.add
        ((hReg.2.1 i u.1 u.2).2.sub (hReg.2.1 i y₀ hA5.center_mem).2).abs) fun ξ ↦ by
          simpa [sub_add_cancel] using abs_add_le (P.cost i y₀ ξ) (P.cost i u.1 ξ - P.cost i y₀
            ξ)).trans_eq (integral_add (hReg.2.1 i y₀ hA5.center_mem).2.abs
          ((hReg.2.1 i u.1 u.2).2.sub (hReg.2.1 i y₀ hA5.center_mem).2).abs)
    dsimp only [M₀]; linarith [htri, integral_abs_cost_sub_le hA2 hA3 hReg i u.2 hA5.center_mem,
      mul_le_mul_of_nonneg_left (show ‖u.1 - y₀‖ ≤ 2 * R from (norm_sub_le _ _).trans
        (by linarith)) (by positivity [hA3.1 i] : 0 ≤ 2 * P.objectiveBound i)]
  have hΦ_int : Integrable Φ ((src.prob.map X).prod (P.sampleLaw i)) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have hlin : ∫⁻ a : P.domain × Ξ i, ‖Φ a‖ₑ ∂((src.prob.map X).prod (P.sampleLaw i)) ≤
        ENNReal.ofReal M₀ := by
      rw [lintegral_prod _ hΦ_meas.eNorm.aemeasurable]
      have hprob_map : (src.prob.map X) Set.univ = 1 := by simp
      refine (lintegral_mono fun u : P.domain ↦ ?_).trans_eq (by
        rw [lintegral_const, hprob_map, mul_one])
      rw [show (fun ξ ↦ ‖Φ (u, ξ)‖ₑ) = fun ξ ↦ ENNReal.ofReal |P.cost i u.1 ξ| from
          funext fun _ ↦ Real.eNorm_eq_ofReal_abs _,
        ← ofReal_integral_eq_lintegral_ofReal (hReg.2.1 i u.1 u.2).2.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hslice u)
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hω_int : Integrable (fun ω ↦ Φ (X ω, src.sample t i ω)) src.prob := by
    have h := hΦ_int; rw [← hmap] at h
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hX_meas.prodMk (src.sample_meas t i)).aemeasurable).mp h
  refine ⟨hω_int, ?_⟩
  rw [← integral_map (hX_meas.prodMk (src.sample_meas t i)).aemeasurable
      hΦ_meas.aestronglyMeasurable, hmap, integral_prod Φ hΦ_int,
    integral_map hX_meas.aemeasurable hΦ_int.integral_prod_left.aestronglyMeasurable]; rfl

private lemma ballSmoothed_sub_cost_bound (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ)
    {x : Ω → PrimalVec n d} (hx_step : Measurable[banditStepSigma src t] x)
    (hx_mem : ∀ ω, x ω ∈ primalSet (shrunkSet P.domain y₀ r ζ)) (i : Fin n) :
    Integrable (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i z (src.sample t i ω)) (x ω i)) src.prob ∧
      ∫ ω, |NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (src.sample t i ω))
        (x ω i) - P.cost i (x ω i) (src.sample t i ω)| ∂src.prob ≤
        2 * ζ * P.objectiveBound i := by
  have hx_meas : Measurable x := hx_step.mono (banditStepSigma_le src t) le_rfl
  let μB := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
  have : IsProbabilityMeasure μB := isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hxi_step : Measurable[banditStepSigma src t] (fun ω ↦ (⟨x ω i,
      shrunkSet_subset hA1 hA5 hζ0 hζr (hx_mem ω i)⟩ : P.domain)) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp hx_step).subtype_mk
  have hcost_int := (fubini_bandit_cost_node hA1 hA2 hA3 hA5 hReg src t i hxi_step).1
  have hmeas_sm : Measurable (fun ω ↦
      NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (src.sample t i ω)) (x ω i)) :=
    (ballSmoothedFun_cost_measurable hA1 hA5 hReg hζ0 hζr i).comp
      ((((PiLp.continuous_apply 2 _ i).measurable.comp hx_meas).subtype_mk
        (h := fun ω ↦ hx_mem ω i)).prodMk (src.sample_meas t i))
  have hcost_m : Measurable (fun ω ↦ P.cost i (x ω i) (src.sample t i ω)) :=
    (caratheodory_cost_measurable hReg i).comp
      ((hxi_step.mono (banditStepSigma_le src t) le_rfl).prodMk (src.sample_meas t i))
  let Φ : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |P.cost i (x p.1 i + ζ • (projUnitBall d p.2).1) (src.sample t i p.1) -
      P.cost i (x p.1 i) (src.sample t i p.1)|
  have hΦ_meas : Measurable Φ := by
    have hv (p : Ω × EuclideanSpace ℝ (Fin d)) : ‖(projUnitBall d p.2).1‖ ≤ 1 := by
      simpa only [mem_closedBall_zero_iff] using (projUnitBall d p.2).2
    have hx_fst : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ x p.1 i) :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp hx_meas).comp measurable_fst
    have hu_snd : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ (projUnitBall d p.2).1) :=
      continuous_subtype_val.measurable.comp
        ((Optimization.continuous_metricProj (Metric.closedBall 0 1)).measurable.subtype_mk.comp
          measurable_snd)
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (((caratheodory_cost_measurable hReg i).comp
        (((hx_fst.add (hu_snd.const_smul ζ)).subtype_mk (h := fun p ↦
          add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr (hx_mem p.1 i) (hv p))).prodMk
          ((src.sample_meas t i).comp measurable_fst))).sub (hcost_m.comp measurable_fst)))
  have hlin_u (u : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ ω, Φ (ω, u) ∂src.prob ≤ ENNReal.ofReal (2 * ζ * P.objectiveBound i) := by
    let v := (projUnitBall d u).1
    have hv1 : ‖v‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using (projUnitBall d u).2
    let y : Ω → shrunkSet P.domain y₀ r ζ := fun ω ↦ ⟨x ω i, hx_mem ω i⟩
    have hy_step : Measurable[banditStepSigma src t] y :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp hx_step).subtype_mk
    have hy_meas : Measurable y := hy_step.mono (banditStepSigma_le src t) le_rfl
    have hmap : src.prob.map (fun ω ↦ (src.sample t i ω, y ω)) =
        (P.sampleLaw i).prod (src.prob.map y) := by
      have hind : src.sample t i ⟂ᵢ[src.prob] y :=
        indep_of_indep_of_le (indep_sample_banditStepSigma_sup_dir src t i) le_rfl
          (measurable_iff_comap_le.mp (hy_step.mono le_sup_left le_rfl))
      rw [hind.map_prod_eq_prod_map_map (src.sample_meas t i).aemeasurable hy_meas.aemeasurable,
        src.sample_law t i]
    let ψ : Ξ i × shrunkSet P.domain y₀ r ζ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal |P.cost i (p.2.1 + ζ • v) p.1 - P.cost i p.2.1 p.1|
    have hψ_meas : Measurable ψ := by
      have hp2 : Measurable (fun p : Ξ i × shrunkSet P.domain y₀ r ζ ↦ p.2.1) :=
        continuous_subtype_val.measurable.comp measurable_snd
      exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (((caratheodory_cost_measurable hReg i).comp (((hp2.add measurable_const).subtype_mk
            (h := fun p ↦ add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr p.2.2 hv1)).prodMk
          measurable_fst)).sub
        ((caratheodory_cost_measurable hReg i).comp ((hp2.subtype_mk (h := fun p ↦
          shrunkSet_subset hA1 hA5 hζ0 hζr p.2.2)).prodMk measurable_fst))))
    have : IsProbabilityMeasure (P.sampleLaw i) := hReg.1 i
    have : IsProbabilityMeasure (src.prob.map y) := ⟨by rw [Measure.map_apply hy_meas .univ]; simp⟩
    change ∫⁻ ω, ψ (src.sample t i ω, y ω) ∂src.prob ≤ _
    rw [← lintegral_map hψ_meas ((src.sample_meas t i).prodMk hy_meas), hmap,
      lintegral_prod_symm _ hψ_meas.aemeasurable]
    calc ∫⁻ w : shrunkSet P.domain y₀ r ζ, ∫⁻ ξ : Ξ i, ψ (ξ, w) ∂(P.sampleLaw i) ∂(src.prob.map y)
        = ∫⁻ w : shrunkSet P.domain y₀ r ζ, ENNReal.ofReal
            (∫ ξ, |P.cost i (w.1 + ζ • v) ξ - P.cost i w.1 ξ| ∂P.sampleLaw i) ∂(src.prob.map y) :=
          lintegral_congr fun w ↦ (ofReal_integral_eq_lintegral_ofReal
            (((hReg.2.1 i _ (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr w.2 hv1)).2.sub
              (hReg.2.1 i w.1 (shrunkSet_subset hA1 hA5 hζ0 hζr w.2)).2).abs)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
      _ ≤ ∫⁻ _ : shrunkSet P.domain y₀ r ζ, ENNReal.ofReal (2 * ζ * P.objectiveBound i)
            ∂(src.prob.map y) := lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal <| by
          have hb := integral_abs_cost_sub_le hA2 hA3 hReg i
            (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr w.2 hv1)
            (shrunkSet_subset hA1 hA5 hζ0 hζr w.2)
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hζ0] at hb
          nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv1 hζ0)
            (by positivity [hA3.1 i] : 0 ≤ 2 * P.objectiveBound i)]
      _ = ENNReal.ofReal (2 * ζ * P.objectiveBound i) := by simp
  have hlin_diff : ∫⁻ ω, ‖NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i z (src.sample t i ω)) (x ω i) - P.cost i (x ω i) (src.sample t i ω)‖ₑ
      ∂src.prob ≤ ENNReal.ofReal (2 * ζ * P.objectiveBound i) := by
    calc ∫⁻ ω, ‖NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (src.sample t i ω))
            (x ω i) - P.cost i (x ω i) (src.sample t i ω)‖ₑ ∂src.prob
        ≤ ∫⁻ ω, ∫⁻ u, Φ (ω, u) ∂μB ∂src.prob := lintegral_mono fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs,
            ← ballSmoothedFun_cost_metricProj_eq hA1 hA5 hζ0 hζr i (src.sample t i ω) (hx_mem ω i)]
          have haeB := ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
          let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
            fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)
          have hc_on : ContinuousOn (fun u ↦ φ (x ω i + ζ • u)) (Metric.closedBall 0 1) :=
            ((continuous_cost_metricProj hA1 hReg i (src.sample t i ω)).comp
              (continuous_const.add (continuous_id.const_smul ζ))).continuousOn
          obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
            1).exists_bound_of_continuousOn hc_on
          have hasm := hc_on.aestronglyMeasurable_of_isCompact (μ := μB)
            (isCompact_closedBall 0 1) measurableSet_closedBall
          rw [Measure.restrict_eq_self_of_ae_mem haeB] at hasm
          have hae_eq : ∀ᵐ u ∂μB, φ (x ω i + ζ • u) =
              P.cost i (x ω i + ζ • (projUnitBall d u).1) (src.sample t i ω) := by
            filter_upwards [haeB] with u hu
            dsimp only [φ]
            rw [show (projUnitBall d u).1 = u from Optimization.metricProj_eq_self hu,
              Optimization.metricProj_eq_self (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr
                (hx_mem ω i) (by simpa only [mem_closedBall_zero_iff] using hu))]
          have hball_proj := (Integrable.of_bound hasm M
            (by filter_upwards [haeB] with u hu; exact hM u hu)).congr hae_eq
          have hsub := integral_sub hball_proj (integrable_const
            (P.cost i (x ω i) (src.sample t i ω)))
          rw [integral_const, probReal_univ, one_smul] at hsub
          rw [NonsmoothOptimization.ballSmoothedFun_def, integral_congr_ae hae_eq, ← hsub]
          have hni := norm_integral_le_integral_norm (μ := μB)
            (fun u ↦ P.cost i (x ω i + ζ • (projUnitBall d u).1) (src.sample t i ω) -
              P.cost i (x ω i) (src.sample t i ω))
          rw [Real.norm_eq_abs] at hni
          exact (ENNReal.ofReal_le_ofReal hni).trans_eq
            (ofReal_integral_eq_lintegral_ofReal (hball_proj.sub (integrable_const _)).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _))
      _ = ∫⁻ u, ∫⁻ ω, Φ (ω, u) ∂src.prob ∂μB :=
            lintegral_lintegral_swap (f := fun ω u ↦ Φ (ω, u)) hΦ_meas.aemeasurable
      _ ≤ ∫⁻ _, ENNReal.ofReal (2 * ζ * P.objectiveBound i) ∂μB := lintegral_mono hlin_u
      _ = ENNReal.ofReal (2 * ζ * P.objectiveBound i) := by simp
  have hdiff_int : Integrable (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i z (src.sample t i ω)) (x ω i) - P.cost i (x ω i) (src.sample t i ω))
      src.prob := ⟨(hmeas_sm.sub hcost_m).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr (lt_of_le_of_lt hlin_diff ENNReal.ofReal_lt_top)⟩
  refine ⟨(hdiff_int.add hcost_int).congr (Eventually.of_forall fun _ ↦ sub_add_cancel _ _), ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity [hA3.1 i]),
    ofReal_integral_eq_lintegral_ofReal hdiff_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  simpa only [Real.eNorm_eq_ofReal_abs] using hlin_diff

/-- Integrability of any pairwise constraint `g_{i,j}` along any measurable domain-valued
random vector on `src.prob`. -/
theorem integrable_constr_bandit_of_measurable (hA4 : AssumpA4 P) (hReg : IsRegularProblem P)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {x : Ω → PrimalVec n d}
    (hx_meas : Measurable x) (hx_dom : ∀ ω, x ω ∈ primalSet P.domain) (e : DirEdge G) :
    Integrable (fun ω ↦ P.constr e (x ω e.src) (x ω e.dst)) src.prob := by
  have : IsProbabilityMeasure src.prob := src.isProb
  have hg_cont : Continuous (fun z : pairDomain P.domain ↦ P.constr e z.1.fst z.1.snd) :=
    continuous_iff_continuousAt.mpr fun q ↦ ((WithLp.toLp_ofLp 2 q.1 : WithLp.toLp 2
      (q.1.fst, q.1.snd) = q.1) ▸ (hReg.2.2.2.2 e q.1.fst q.2.1 q.1.snd q.2.2).continuousAt).comp
        continuous_subtype_val.continuousAt
  have hm := hg_cont.measurable.comp (((WithLp.measurable_toLp 2 _).comp
    (((PiLp.continuous_apply 2 _ e.src).measurable.comp hx_meas).prodMk
      ((PiLp.continuous_apply 2 _ e.dst).measurable.comp hx_meas))).subtype_mk
    (h := fun ω ↦ ⟨hx_dom ω e.src, hx_dom ω e.dst⟩))
  exact Integrable.of_bound hm.aestronglyMeasurable (P.constrValBound e)
    (Eventually.of_forall fun ω ↦
      (Real.norm_eq_abs _).trans_le (hA4.2 e _ (hx_dom ω e.src) _ (hx_dom ω e.dst)))

private lemma integrable_expectedNodeCost_bandit_of_measurable (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {x : Ω → PrimalVec n d}
    (hx_meas : Measurable x) (hx_dom : ∀ ω, x ω ∈ primalSet P.domain) (i : Fin n) :
    Integrable (fun ω ↦ expectedNodeCost P i (x ω i)) src.prob := by
  have : IsProbabilityMeasure src.prob := src.isProb
  have hX := ((PiLp.continuous_apply 2 _ i).measurable.comp hx_meas).subtype_mk (h := fun ω ↦
    hx_dom ω i)
  have hlip (u v : P.domain) : |expectedNodeCost P i u.1 - expectedNodeCost P i v.1| ≤
      2 * P.objectiveBound i * ‖u.1 - v.1‖ := by
    rw [expectedNodeCost_def, expectedNodeCost_def,
      ← integral_sub (hReg.2.1 i u.1 u.2).2 (hReg.2.1 i v.1 v.2).2]
    exact abs_integral_le_integral_abs.trans (integral_abs_cost_sub_le hA2 hA3 hReg i u.2 v.2)
  have hcont : Continuous (fun u : P.domain ↦ expectedNodeCost P i u.1) :=
    continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ by
      have hK : 0 < 2 * P.objectiveBound i := by positivity [hA3.1 i]
      exact ⟨ε / (2 * P.objectiveBound i), div_pos hε hK, fun {v} hv ↦ (Real.dist_eq _ _).trans_lt
        ((hlip v u).trans_lt ((mul_lt_mul_of_pos_left (by simpa [Subtype.dist_eq, dist_eq_norm]
          using hv) hK).trans_eq (mul_div_cancel₀ _ hK.ne')))⟩
  have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast i.pos)
  refine Integrable.of_bound (hcont.measurable.comp hX).aestronglyMeasurable
    (|expectedNodeCost P i y₀| + 4 * P.objectiveBound i * R) (Eventually.of_forall fun ω ↦ ?_)
  have h1 := (hA1.2.2.2.2 _ (hx_dom ω i)).trans (div_le_self hA1.2.2.2.1.le h1n)
  have h2 := (hA1.2.2.2.2 _ hA5.center_mem).trans (div_le_self hA1.2.2.2.1.le h1n)
  rw [Real.norm_eq_abs]
  nlinarith [hlip ⟨x ω i, hx_dom ω i⟩ ⟨y₀, hA5.center_mem⟩, show |expectedNodeCost P i (x ω i)| ≤
    |expectedNodeCost P i (x ω i) - expectedNodeCost P i y₀| + |expectedNodeCost P i y₀| by
      simpa [sub_add_cancel] using abs_add_le
        (expectedNodeCost P i (x ω i) - expectedNodeCost P i y₀) (expectedNodeCost P i y₀),
    mul_le_mul_of_nonneg_left (show ‖x ω i - y₀‖ ≤ 2 * R from (norm_sub_le _ _).trans (by linarith))
      (by positivity [hA3.1 i] : 0 ≤ 2 * P.objectiveBound i)]

/-- Integrability of `expectedCost P` along any measurable domain-valued random vector on
`src.prob`. -/
theorem integrable_expectedCost_bandit_of_measurable (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {x : Ω → PrimalVec n d}
    (hx_meas : Measurable x) (hx_dom : ∀ ω, x ω ∈ primalSet P.domain) :
    Integrable (fun ω ↦ expectedCost P (x ω)) src.prob :=
  (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_expectedNodeCost_bandit_of_measurable hA1 hA2 hA3 hA5 hReg src hx_meas hx_dom
      i).congr (Eventually.of_forall fun _ ↦ (expectedCost_def _ _).symm)

/-- Smoothed Lagrangian saddle inequality (`\eqref{eq:proofb_11}`), proved by chaining
`lemma3_bandit_saddle_bound`, `prop2_bandit_surrogate_eq`, `sum_bandit_error_bound`, and
Proposition 1 (`prop1_bandit_grad_bound_i`, `prop1_bandit_grad_bound_ii`). -/
theorem bandit_proofb_11_ineq (hd : 1 ≤ d) (hSymm : IsSymmetricConstr P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r)
    (hReg : IsRegularProblem P) (hζ : 0 < ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {δ η : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hquad : (16 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 +
      δ ^ 2 * η ^ 2 - δ / 2 ≤ 0)
    {xRef : PrimalVec n d} (hxRef : xRef ∈ primalSet (shrunkSet P.domain y₀ r ζ))
    {lam : DualVec G} (hlam : lam ∈ DualNonneg G) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω,
      (banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) lam -
        banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
          xRef (banditDualState C src δ η t ω)) ∂src.prob ≤
      (1 / (2 * η)) * (4 * R ^ 2 + ‖lam‖ ^ 2) +
      η * (T : ℝ) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        gradNormSqSum P + constrValNormSq P) +
      (δ * η / 2) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖banditDualState C src δ η t ω‖ ^ 2 ∂src.prob := by
  let pS := banditPrimalState C src δ η; let lS := banditDualState C src δ η
  let rS := banditRawState C src δ η
  have h3 := lemma3_bandit_saddle_bound hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src hη hδ hxRef hlam T
  rw [prop2_bandit_surrogate_eq hd hSymm hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src δ η hxRef lam T]
    at h3
  set SP := ∑ t ∈ Finset.range T, ∫ ω, ‖banditGradEst P ζ (fun i ↦ src.dir t i ω)
    (fun i ↦ src.sample t i ω) (pS t ω) (lS t ω)‖ ^ 2 ∂src.prob
  set SL := ∑ t ∈ Finset.range T, ∫ ω, ‖dualGradBanditL P δ η (pS t ω) (lS t ω)‖ ^ 2 ∂src.prob
  set SQ := ∑ t ∈ Finset.range T, ∫ ω, ‖lS t ω‖ ^ 2 ∂src.prob
  set SE := ∑ t ∈ Finset.range T, ∫ ω, ‖pS t ω - rS t ω‖ ^ 2 ∂src.prob
  have hcomb : ∑ t ∈ Finset.range T, ∫ ω, (banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
      (pS t ω) lam - banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) xRef (lS t ω)) ∂src.prob ≤
      (η / 2) * (2 * SP + SL) + (1 / (2 * η)) * SE + (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) := by
    refine h3.trans_eq ?_
    rw [show ∑ t ∈ Finset.range T, ∫ ω, (2 * ‖banditGradEst P ζ (fun i ↦ src.dir t i ω)
        (fun i ↦ src.sample t i ω) (pS t ω) (lS t ω)‖ ^ 2 +
        ‖dualGradBanditL P δ η (pS t ω) (lS t ω)‖ ^ 2) ∂src.prob = 2 * SP + SL from by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_add ((memLp_sq_int (memLp_banditGradEst_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le
        hζr hC src δ η t)).const_mul 2) (memLp_sq_int (memLp_dualGradBanditL_step hA1 hA4 hA5
        hReg hζ.le hζr hC src δ η t)), integral_const_mul]]
  have herr := sum_bandit_error_bound hC hReg hA1 hA2 hA3 hA4 hA5 hζ.le hζr src δ η T
  have hS_p : SP ≤ (T : ℝ) * (4 * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P) +
      4 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 * SQ := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] using Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
      prop1_bandit_grad_bound_i hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src δ η t
  have hS_l : SL ≤ (T : ℝ) * (2 * constrValNormSq P) + 2 * δ ^ 2 * η ^ 2 * SQ := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] using Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
      prop1_bandit_grad_bound_ii hA1 hA4 hA5 hReg hζ.le hζr hC src δ η t
  have h1_le_4 : (1 : ℝ) + 2 / ωc ^ 2 ≤ 4 / ωc ^ 2 := by
    have hω0 := hC.2.1; have hω1 := hC.2.2.1
    rw [show (4 / ωc ^ 2 : ℝ) = 2 / ωc ^ 2 + 2 / ωc ^ 2 by ring]
    linarith [(le_div_iff₀ (sq_pos_of_pos hω0)).mpr (by nlinarith : 1 * ωc ^ 2 ≤ 2)]
  have hSP_nn : 0 ≤ SP := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hSQ_nn : 0 ≤ SQ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep1 : (η / 2) * (2 * SP + SL) + (1 / (2 * η)) * SE +
        (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) ≤
      (1 / (2 * η)) * (4 * R ^ 2 + ‖lam‖ ^ 2) + η * (1 + 2 / ωc ^ 2) * SP + (η / 2) * SL := by
    linarith [mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 1 / (2 * η)),
      show (1 / (2 * η)) * ((4 * η ^ 2 / ωc ^ 2) * SP) = η * (2 / ωc ^ 2) * SP by
        field_simp [hη.ne']; ring,
      show (η / 2) * (2 * SP + SL) + η * (2 / ωc ^ 2) * SP =
        η * (1 + 2 / ωc ^ 2) * SP + (η / 2) * SL by ring,
      show (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) = (1 / (2 * η)) * (4 * R ^ 2 + ‖lam‖ ^ 2) by
        ring]
  have hstep23 : η * (1 + 2 / ωc ^ 2) * SP + (η / 2) * SL ≤
      η * (T : ℝ) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        gradNormSqSum P + constrValNormSq P) + (δ * η / 2) * SQ := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_4 hη.le) hSP_nn,
      mul_le_mul_of_nonneg_left hS_p (by positivity [hC.2.1] : 0 ≤ η * (4 / ωc ^ 2)),
      mul_le_mul_of_nonneg_left hS_l (by positivity : 0 ≤ η / 2),
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη.le hquad) hSQ_nn,
      show η * (4 / ωc ^ 2) * ((T : ℝ) * (4 * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
          gradNormSqSum P) + 4 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 * SQ) +
        (η / 2) * ((T : ℝ) * (2 * constrValNormSq P) + 2 * δ ^ 2 * η ^ 2 * SQ) =
        η * (T : ℝ) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P +
          constrValNormSq P) + η * ((16 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) *
          constrLipMax P ^ 2 + δ ^ 2 * η ^ 2 - δ / 2) * SQ + (δ * η / 2) * SQ by ring]
  linarith [hcomb, hstep1, hstep23]

end SmoothedSaddleInequality

/-! ### 3. Dual Norm, Perturbation Bounds, and Aggregated Inequality (`\eqref{eq:proofb_13}`) -/

section PerturbationsAndKeyIneq

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform dual-iterate norm bound `‖λ^{(t)}‖ ≤ C / (δ η)` when `0 < δ`, `0 < η`, and
`δ η^2 ≤ 1`. -/
theorem norm_banditDualState_le_div {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (hA1 : AssumpA1 P R) (hA4 : AssumpA4 P)
    (hA5 : AssumpA5 P y₀ r) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hδη2 : δ * η ^ 2 ≤ 1) (t : ℕ) (ω : Ω) :
    ‖banditDualState C src δ η t ω‖ ≤ constrValNorm P / (δ * η) := by
  induction t with
  | zero =>
    rw [banditDualState_zero, norm_zero]; exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
  | succ t ih =>
    rw [banditDualState_succ]; refine (norm_dualPosPart_le _).trans ?_
    rw [show banditDualState C src δ η t ω + η • dualGradBanditL P δ η
        (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω) =
        (1 - δ * η ^ 2) • banditDualState C src δ η t ω +
        η • constrVec P (banditPrimalState C src δ η t ω) from by
      ext e; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dualGradBanditL_apply,
        constrVec_apply]; ring]
    have hcon : ‖constrVec P (banditPrimalState C src δ η t ω)‖ ≤ constrValNorm P :=
      (norm_constrVec_le (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t ω)
        hA4).trans_eq (constrValNorm_def P).symm
    have htri := norm_add_le ((1 - δ * η ^ 2) • banditDualState C src δ η t ω)
      (η • constrVec P (banditPrimalState C src δ η t ω))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hη.le]
      at htri
    linarith [mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - δ * η ^ 2),
      mul_le_mul_of_nonneg_left hcon hη.le,
      show (1 - δ * η ^ 2) * (constrValNorm P / (δ * η)) + η * constrValNorm P =
        constrValNorm P / (δ * η) by field_simp [hδ.ne', hη.ne']; ring]

private lemma sum_objectiveBound_le_sqrt_mul_gradNormConst :
    ∑ i : Fin n, P.objectiveBound i ≤ Real.sqrt (n : ℝ) * gradNormConst P := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ))
    P.objectiveBound
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← gradNormSqSum_def, ← gradNormConst_sq] at hcs
  exact (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact hcs)
    (mul_nonneg (Real.sqrt_nonneg _) (gradNormConst_nonneg P))).2

private lemma norm_xRef_sub_xStar_le (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r)
    {xStar : PrimalVec n d} (hxStar : xStar ∈ primalSet P.domain) (hζ0 : 0 ≤ ζ) :
    let α : ℝ := ζ / r
    ‖((1 - α) • xStar + α • stackConst y₀) - xStar‖ ≤ 2 * α * R := by
  intro α; have hα : 0 ≤ α := div_nonneg hζ0 hA5.1.le
  rw [show (1 - α) • xStar + α • stackConst y₀ - xStar = α • (stackConst y₀ - xStar) by
    rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hα]
  have hdist : ‖stackConst (n := n) y₀ - xStar‖ ≤ 2 * R := (norm_sub_le _ _).trans (by
    linarith [norm_primalVec_le hA1 (stackConst_mem_primalSet (n := n) hA5.center_mem),
      norm_primalVec_le hA1 hxStar])
  exact (mul_le_mul_of_nonneg_left hdist hα).trans_eq (by ring)

/-- Smoothing lower bound (`\eqref{eq:interim_6}`): expected smoothed cost at `banditPrimalState`
is at least `𝔼[F(x^{(t)})] - 2 ζ √n G`. -/
theorem bandit_smoothed_lower_bound (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) :
    ∫ ω, expectedCost P (banditPrimalState C src δ η t ω) ∂src.prob -
        2 * ζ * Real.sqrt (n : ℝ) * gradNormConst P ≤
      ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i z (src.sample t i ω)) (banditPrimalState C src δ η t ω i)) ∂src.prob := by
  let pS := banditPrimalState C src δ η
  have hp_step := (banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).2.2.2.1
  have hp_mem := banditPrimalState_mem C src δ η hA1 hA5 t
  have hsm (i : Fin n) := ballSmoothed_sub_cost_bound hA1 hA2 hA3 hA5 hReg hζ0 hζr src t hp_step
    hp_mem i
  have hfub (i : Fin n) := fubini_bandit_cost_node hA1 hA2 hA3 hA5 hReg src t i
    (((PiLp.continuous_apply 2 _ i).measurable.comp hp_step).subtype_mk (h := fun ω ↦
      shrunkSet_subset hA1 hA5 hζ0 hζr (hp_mem ω i)))
  have hexp_int (i : Fin n) := integrable_expectedNodeCost_bandit_of_measurable hA1 hA2 hA3 hA5
    hReg src (banditPrimalState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t)
    (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t) i
  have hnode (i : Fin n) : ∫ ω, expectedNodeCost P i (pS t ω i) ∂src.prob -
        2 * ζ * P.objectiveBound i ≤
      ∫ ω, NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (src.sample t i ω))
        (pS t ω i) ∂src.prob := by
    have hneg := (neg_le_abs _).trans (abs_integral_le_integral_abs.trans (hsm i).2)
    have hf_sub : ∫ ω, (NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z
        (src.sample t i ω)) (pS t ω i) - P.cost i (pS t ω i) (src.sample t i ω)) ∂src.prob =
      (∫ ω, NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (src.sample t i ω))
        (pS t ω i) ∂src.prob) - ∫ ω, P.cost i (pS t ω i) (src.sample t i ω) ∂src.prob :=
      integral_sub (hsm i).1 (hfub i).1
    have hf_eq : ∫ ω, expectedNodeCost P i (pS t ω i) ∂src.prob =
        ∫ ω, P.cost i (pS t ω i) (src.sample t i ω) ∂src.prob := (hfub i).2.symm
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hnode i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun i _ ↦ (hsm i).1,
    ← integral_finsetSum Finset.univ fun i _ ↦ hexp_int i] at hsum
  have heq : ∫ ω, (∑ i : Fin n, expectedNodeCost P i (pS t ω i)) ∂src.prob =
      ∫ ω, expectedCost P (pS t ω) ∂src.prob :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ (expectedCost_def P (pS t ω)).symm)
  linarith [mul_le_mul_of_nonneg_left (sum_objectiveBound_le_sqrt_mul_gradNormConst (P := P))
    (by positivity : 0 ≤ 2 * ζ)]

/-- Shrunk-optimum smoothing upper bound (`\eqref{eq:interim_9}`): expected smoothed cost at
`xRef = (1 - α) • xStar + α • stackConst y₀` (`α = ζ / r`) is at most
`F(x*) + 4 G α R + 2 ζ G √n`. -/
theorem bandit_smoothed_shrunkOpt_upper_bound (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ)
    (hζr : ζ ≤ r) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ)
    {xStar : PrimalVec n d} (hxStar : xStar ∈ primalSet P.domain) :
    let α : ℝ := ζ / r
    let xRef : PrimalVec n d := (1 - α) • xStar + α • stackConst y₀
    ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i z (src.sample t i ω)) (xRef i)) ∂src.prob ≤
      expectedCost P xStar + 4 * gradNormConst P * α * R +
        2 * ζ * gradNormConst P * Real.sqrt (n : ℝ) := by
  intro α xRef
  have hxRef_sh := convexComb_stackConst_mem_primalSet_shrunkSet (y₀ := y₀) (r := r) (ζ := ζ) hxStar
  have hxRef_dom : xRef ∈ primalSet P.domain :=
    fun i ↦ shrunkSet_subset hA1 hA5 hζ0 hζr (hxRef_sh i)
  have hsm (i : Fin n) := ballSmoothed_sub_cost_bound hA1 hA2 hA3 hA5 hReg hζ0 hζr src t
    (x := fun _ ↦ xRef) measurable_const (fun _ ↦ hxRef_sh) i
  have hfub (i : Fin n) := fubini_bandit_cost_node hA1 hA2 hA3 hA5 hReg src t i
    (X := fun _ ↦ ⟨xRef i, hxRef_dom i⟩) measurable_const
  have hnode (i : Fin n) : ∫ ω, NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i z (src.sample t i ω)) (xRef i) ∂src.prob ≤
      expectedNodeCost P i (xRef i) + 2 * ζ * P.objectiveBound i := by
    have hpos := (le_abs_self _).trans (abs_integral_le_integral_abs.trans (hsm i).2)
    rw [integral_sub (hsm i).1 (hfub i).1, (hfub i).2, integral_const, probReal_univ, one_smul]
      at hpos; linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hnode i
  rw [← integral_finsetSum Finset.univ fun i _ ↦ (hsm i).1, Finset.sum_add_distrib,
    ← expectedCost_def, ← Finset.mul_sum] at hsum
  linarith [mul_le_mul_of_nonneg_left (sum_objectiveBound_le_sqrt_mul_gradNormConst (P := P))
    (by positivity : 0 ≤ 2 * ζ), (le_abs_self _).trans (abs_expectedCost_sub_le hA2 hA3 hReg
      hxRef_dom hxStar), mul_le_mul_of_nonneg_left (norm_xRef_sub_xStar_le hA1 hA5 hxStar hζ0)
      (by positivity [gradNormConst_nonneg P] : 0 ≤ 2 * gradNormConst P)]

/-- Dual-constraint shrunk-optimum bound (`\eqref{eq:interim_13}`): handles both nonempty and
empty `DirEdge G` without requiring an extra `0 < δ` assumption when `DirEdge G` is empty. -/
theorem bandit_dual_constr_shrunkOpt_bound (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {δ η : ℝ}
    (hη : 0 < η) (hδη2 : δ * η ^ 2 ≤ 1) (hδ_pos_of_ne : Nonempty (DirEdge G) → 0 < δ)
    {xStar : PrimalVec n d} (hxStar : IsFeasible P xStar) (T : ℕ) :
    let α : ℝ := ζ / r
    let xRef : PrimalVec n d := (1 - α) • xStar + α • stackConst y₀
    ∑ t ∈ Finset.range T, ∫ ω, ⟪banditDualState C src δ η t ω, constrVec P xRef⟫_ℝ ∂src.prob ≤
      2 * α * R * constrValNorm P * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P *
        (T : ℝ) / (δ * η) := by
  intro α xRef
  by_cases hne : IsEmpty (DirEdge G)
  · have hzero (t : ℕ) (ω : Ω) : ⟪banditDualState C src δ η t ω, constrVec P xRef⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun e _ ↦ (hne.false e).elim
    simp [hzero, dirEdgeCount_def, Fintype.card_eq_zero]
  have hδ := hδ_pos_of_ne (not_isEmpty_iff.mp hne)
  have hα_nn : 0 ≤ α := div_nonneg hζ0 hA5.1.le
  have hxRef_dom : xRef ∈ primalSet P.domain := fun i ↦
    shrunkSet_subset hA1 hA5 hζ0 hζr (convexComb_stackConst_mem_primalSet_shrunkSet hxStar.1 i)
  have hnorm_x := norm_xRef_sub_xStar_le hA1 hA5 hxStar.1 hζ0
  have hconstr_diff : ‖constrVec P xRef - constrVec P xStar‖ ≤
      2 * α * R * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P := by
    have hG_nn := constrLipMax_nonneg P fun e ↦ (hA3.2.2.1 e).le
    have hsq : ‖constrVec P xRef - constrVec P xStar‖ ^ 2 ≤
        (2 * α * R * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have he_le (e : DirEdge G) : ‖(constrVec P xRef - constrVec P xStar) e‖ ^ 2 ≤
          constrLipMax P ^ 2 * (2 * α * R) ^ 2 := by
        simp only [PiLp.sub_apply, constrVec_apply, Real.norm_eq_abs, sq_abs]
        have hlip := constr_lipschitzOn hA2 hA3 hReg e (hxRef_dom e.src) (hxStar.1 e.src)
          (hxRef_dom e.dst) (hxStar.1 e.dst)
        have hpair : ‖(WithLp.toLp 2 (xRef e.src - xStar e.src,
            xRef e.dst - xStar e.dst) : PairVec d)‖ ^ 2 ≤ ‖xRef - xStar‖ ^ 2 := by
          rw [norm_toLp_pairVec_sq]; conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun i : Fin n ↦ ‖(xRef - xStar) i‖ ^ 2)
            (Finset.subset_univ ({e.src, e.dst} : Finset (Fin n))) fun _ _ _ ↦ sq_nonneg _
          rw [Finset.sum_pair e.adj.ne] at hsum; simpa only [PiLp.sub_apply] using hsum
        have hpair' : ‖(WithLp.toLp 2 (xRef e.src - xStar e.src,
            xRef e.dst - xStar e.dst) : PairVec d)‖ ≤ 2 * α * R :=
          (abs_le_of_sq_le_sq' (hpair.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_x 2))
            (by positivity [hA1.2.2.2.1.le])).2
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hlip.trans (mul_le_mul (le_constrLipMax P e)
          hpair' (norm_nonneg _) hG_nn)) 2
        rwa [sq_abs, mul_pow] at h1
      calc ∑ e : DirEdge G, ‖(constrVec P xRef - constrVec P xStar) e‖ ^ 2
          ≤ ∑ _e : DirEdge G, constrLipMax P ^ 2 * (2 * α * R) ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ he_le e
        _ = (2 * α * R * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dirEdgeCount_def,
              mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity [hA1.2.2.2.1.le])).2
  have hstep (t : ℕ) : ∫ ω, ⟪banditDualState C src δ η t ω, constrVec P xRef⟫_ℝ ∂src.prob ≤
      2 * α * R * constrValNorm P * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P / (δ * η) := by
    refine (integral_mono (integrable_inner_of_memLp
      (memLp_banditDualState hA1 hA5 hReg hζ0 hζr hC src δ η hA4 t)
      (memLp_const (constrVec P xRef))) (integrable_const _) fun ω ↦ ?_).trans_eq (by
      rw [integral_const, probReal_univ, one_smul])
    have hfeas : ⟪banditDualState C src δ η t ω, constrVec P xStar⟫_ℝ ≤ 0 := by
      rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun e _ ↦ ?_
      change constrVec P xStar e * banditDualState C src δ η t ω e ≤ 0; rw [constrVec_apply]
      exact mul_nonpos_of_nonpos_of_nonneg (hxStar.2 e)
        (banditDualState_mem_dualNonneg C src δ η t ω e)
    have hsplit : ⟪banditDualState C src δ η t ω, constrVec P xRef⟫_ℝ =
        ⟪banditDualState C src δ η t ω, constrVec P xStar⟫_ℝ +
        ⟪banditDualState C src δ η t ω, constrVec P xRef - constrVec P xStar⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have hinner_bd : ⟪banditDualState C src δ η t ω, constrVec P xRef - constrVec P xStar⟫_ℝ ≤
        2 * α * R * constrValNorm P * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P / (δ * η) :=
      (real_inner_le_norm (banditDualState C src δ η t ω)
        (constrVec P xRef - constrVec P xStar)).trans ((mul_le_mul
          (norm_banditDualState_le_div (C := C) src hA1 hA4 hA5 hζ0 hζr hδ hη hδη2 t ω)
          hconstr_diff (norm_nonneg _)
          (div_nonneg (Real.sqrt_nonneg _) (by positivity))).trans_eq (by ring))
    linarith
  exact (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

/-- Aggregated bandit key inequality (`\eqref{eq:proofb_13}`), combining `bandit_proofb_11_ineq`,
the three perturbation bounds, and the optimal dual multiplier choice. -/
theorem bandit_proofb_13_ineq (hd : 1 ≤ d) (hSymm : IsSymmetricConstr P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r)
    (hReg : IsRegularProblem P) (hζ : 0 < ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {δ η : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hδη2 : δ * η ^ 2 ≤ 1) (hδ_pos_of_ne : Nonempty (DirEdge G) → 0 < δ)
    (hquad : (16 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 +
      δ ^ 2 * η ^ 2 - δ / 2 ≤ 0)
    {xStar : PrimalVec n d} (hxStar : IsOptimal P xStar) (T : ℕ) :
    let α : ℝ := ζ / r
    ∑ t ∈ Finset.range T,
        (∫ ω, expectedCost P (banditPrimalState C src δ η t ω) ∂src.prob - expectedCost P xStar) +
      (1 / (2 * (δ * η * (T : ℝ) + 1 / η))) * ∑ e : DirEdge G,
        (max (∑ t ∈ Finset.range T, ∫ ω, P.constr e (banditPrimalState C src δ η t ω e.src)
          (banditPrimalState C src δ η t ω e.dst) ∂src.prob) 0) ^ 2 ≤
      2 * R ^ 2 / η +
      η * (T : ℝ) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        gradNormSqSum P + constrValNormSq P) +
      2 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * α * R * constrValNorm P *
        (T : ℝ) / (δ * η) +
      4 * α * R * gradNormConst P * (T : ℝ) +
      4 * ζ * Real.sqrt (n : ℝ) * gradNormConst P * (T : ℝ) := by
  intro α
  let pS := banditPrimalState C src δ η; let lS := banditDualState C src δ η
  let xRef : PrimalVec n d := (1 - α) • xStar + α • stackConst y₀
  have hxRef_sh := convexComb_stackConst_mem_primalSet_shrunkSet (y₀ := y₀) (r := r) (ζ := ζ)
    hxStar.1.1
  let cSum (e : DirEdge G) : ℝ :=
    ∑ t ∈ Finset.range T, ∫ ω, P.constr e (pS t ω e.src) (pS t ω e.dst) ∂src.prob
  let denom : ℝ := δ * η * (T : ℝ) + 1 / η
  have hdenom_pos : 0 < denom := by positivity
  let lam : DualVec G := denom⁻¹ • dualPosPart (WithLp.toLp 2 cSum)
  have hlam : lam ∈ DualNonneg G := fun e ↦
    mul_nonneg (inv_nonneg.mpr hdenom_pos.le) (dualPosPart_mem_dualNonneg _ e)
  have h11 := bandit_proofb_11_ineq hd hSymm hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src hη hδ hquad
    hxRef_sh hlam T
  have hstep_expand (t : ℕ) :
      ∫ ω, (banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) (pS t ω) lam -
          banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) xRef (lS t ω)) ∂src.prob =
        (∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
            (fun z ↦ P.cost i z (src.sample t i ω)) (pS t ω i)) ∂src.prob -
          ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
            (fun z ↦ P.cost i z (src.sample t i ω)) (xRef i)) ∂src.prob) +
        (∑ e : DirEdge G, lam e * ∫ ω, P.constr e (pS t ω e.src) (pS t ω e.dst) ∂src.prob) -
        (δ * η / 2) * ‖lam‖ ^ 2 - (∫ ω, ⟪lS t ω, constrVec P xRef⟫_ℝ ∂src.prob) +
        (δ * η / 2) * ∫ ω, ‖lS t ω‖ ^ 2 ∂src.prob := by
    have hL1 := integrable_banditLagrangian_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr src δ η t
      (banditIterates_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t).2.2.2.1
      (banditPrimalState_mem C src δ η hA1 hA5 t) measurable_const ⟨‖lam‖, fun _ ↦ le_rfl⟩
    obtain ⟨B, _, hB⟩ := norm_banditDualState_le C src δ η hA1 hA4 hA5 hζ.le hζr t
    have hL2 := integrable_banditLagrangian_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr src δ η t
      measurable_const (fun _ ↦ hxRef_sh)
      (banditDualState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t) ⟨B, hB⟩
    have hsm_p (i : Fin n) := (ballSmoothed_sub_cost_bound hA1 hA2 hA3 hA5 hReg hζ.le hζr src t
      (banditIterates_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t).2.2.2.1
      (banditPrimalState_mem C src δ η hA1 hA5 t) i).1
    have hsm_r (i : Fin n) := (ballSmoothed_sub_cost_bound hA1 hA2 hA3 hA5 hReg hζ.le hζr src t
      (x := fun _ ↦ xRef) measurable_const (fun _ ↦ hxRef_sh) i).1
    have hcon_p (e : DirEdge G) := integrable_constr_bandit_of_measurable hA4 hReg src
      (banditPrimalState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t)
      (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ.le hζr t) e
    have hp_eq : ∫ ω, banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) (pS t ω) lam ∂src.prob =
        ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i z (src.sample t i ω)) (pS t ω i)) ∂src.prob +
        (∑ e : DirEdge G, lam e * ∫ ω, P.constr e (pS t ω e.src) (pS t ω e.dst) ∂src.prob) -
        (δ * η / 2) * ‖lam‖ ^ 2 := by
      let g_e (e : DirEdge G) (ω : Ω) : ℝ :=
        lam e * P.constr e (pS t ω e.src) (pS t ω e.dst) - (δ * η / 2) * lam e ^ 2
      have hcon_i (e : DirEdge G) : Integrable (g_e e) src.prob :=
        ((hcon_p e).const_mul (lam e)).sub (integrable_const _)
      have ha := integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hsm_p i)
        (integrable_finsetSum Finset.univ fun e _ ↦ hcon_i e)
      have he_eq (e : DirEdge G) : ∫ ω, g_e e ω ∂src.prob =
          lam e * ∫ ω, P.constr e (pS t ω e.src) (pS t ω e.dst) ∂src.prob -
            (δ * η / 2) * lam e ^ 2 := by
        have hs := integral_sub ((hcon_p e).const_mul (lam e))
          (integrable_const ((δ * η / 2) * lam e ^ 2))
        dsimp only [Pi.sub_apply] at hs
        rw [show ∫ ω, g_e e ω ∂src.prob = _ from hs, integral_const_mul, integral_const,
          probReal_univ, one_smul]
      have hp_rew (ω : Ω) : banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) (pS t ω) lam =
          (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
            (fun z ↦ P.cost i z (src.sample t i ω)) (pS t ω i)) + ∑ e : DirEdge G, g_e e ω := by
        rw [banditLagrangian_def]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ ballSmoothedFun_cost_metricProj_eq hA1 hA5 hζ.le hζr i
          (src.sample t i ω) (banditPrimalState_mem C src δ η hA1 hA5 t ω i)
      dsimp only [Pi.add_apply] at ha
      rw [integral_congr_ae (Eventually.of_forall hp_rew), ha,
        integral_finsetSum Finset.univ fun e _ ↦ hcon_i e]
      simp_rw [he_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ e : DirEdge G, lam e ^ 2 =
        ‖lam‖ ^ 2 from (PiLp.norm_sq_eq_of_L2 _ _).trans (Finset.sum_congr rfl fun e _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]) |>.symm]; ring
    have hl_L2 := memLp_banditDualState hA1 hA5 hReg hζ.le hζr hC src δ η hA4 t
    have hcon_r := integrable_inner_of_memLp hl_L2 (memLp_const (constrVec P xRef))
    have hsm_r_sum := integrable_finsetSum Finset.univ fun i _ ↦ hsm_r i
    have hr_eq : ∫ ω, banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) xRef (lS t ω) ∂src.prob =
        ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i z (src.sample t i ω)) (xRef i)) ∂src.prob +
        ∫ ω, ⟪lS t ω, constrVec P xRef⟫_ℝ ∂src.prob -
        (δ * η / 2) * ∫ ω, ‖lS t ω‖ ^ 2 ∂src.prob := by
      have hrew (ω : Ω) : banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) xRef (lS t ω) =
          ((∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
              (fun z ↦ P.cost i z (src.sample t i ω)) (xRef i)) +
            ⟪lS t ω, constrVec P xRef⟫_ℝ) - (δ * η / 2) * ‖lS t ω‖ ^ 2 := by
        rw [banditLagrangian_def, show (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
            (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))
            (xRef i)) = ∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
            (fun z ↦ P.cost i z (src.sample t i ω)) (xRef i) from Finset.sum_congr rfl fun i _ ↦
              ballSmoothedFun_cost_metricProj_eq hA1 hA5 hζ.le hζr i (src.sample t i ω)
                (hxRef_sh i),
          PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.sum_sub_distrib, ← Finset.mul_sum,
          show ∑ e : DirEdge G, lS t ω e * P.constr e (xRef e.src) (xRef e.dst) =
            ∑ e : DirEdge G, ⟪lS t ω e, constrVec P xRef e⟫_ℝ from Finset.sum_congr rfl fun e _ ↦ by
              simp only [RCLike.inner_apply, conj_trivial, constrVec_apply]; ring,
          show ∑ e : DirEdge G, lS t ω e ^ 2 = ∑ e : DirEdge G, ‖lS t ω e‖ ^ 2 from
            Finset.sum_congr rfl fun e _ ↦ by rw [Real.norm_eq_abs, sq_abs]]; ring
      have hs1 := integral_sub (hsm_r_sum.add hcon_r) ((memLp_sq_int hl_L2).const_mul (δ * η / 2))
      have hs2 := integral_add hsm_r_sum hcon_r
      dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2
      rw [integral_congr_ae (Eventually.of_forall hrew), hs1, hs2, integral_const_mul]
    rw [integral_sub hL1 hL2, hp_eq, hr_eq]; ring
  have hlo : (∑ t ∈ Finset.range T, ∫ ω, expectedCost P (pS t ω) ∂src.prob) -
      (T : ℝ) * (2 * ζ * Real.sqrt (n : ℝ) * gradNormConst P) ≤
      ∑ t ∈ Finset.range T, ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i z (src.sample t i ω)) (pS t ω i)) ∂src.prob := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
        bandit_smoothed_lower_bound hA1 hA2 hA3 hA5 hReg hζ.le hζr hC src δ η t
  have hhi : ∑ t ∈ Finset.range T, ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i z (src.sample t i ω)) (xRef i)) ∂src.prob ≤
      (T : ℝ) * expectedCost P xStar + 4 * α * R * gradNormConst P * (T : ℝ) +
        (T : ℝ) * (2 * ζ * gradNormConst P * Real.sqrt (n : ℝ)) := by
    have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      bandit_smoothed_shrunkOpt_upper_bound hA1 hA2 hA3 hA5 hReg hζ.le hζr src t hxStar.1.1
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    refine hs.trans_eq ?_; change (T : ℝ) * expectedCost P xStar + (T : ℝ) *
      (4 * gradNormConst P * (ζ / r) * R) + (T : ℝ) * (2 * ζ * gradNormConst P * Real.sqrt n) = _
    dsimp only [α]; ring
  have hdu := (bandit_dual_constr_shrunkOpt_bound hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr hC src hη hδη2
    hδ_pos_of_ne hxStar.1 T).trans_eq (by dsimp only [α]; ring :
      2 * (ζ / r) * R * constrValNorm P * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P *
        (T : ℝ) / (δ * η) =
      2 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * α * R * constrValNorm P *
        (T : ℝ) / (δ * η))
  have h11_rew : ∑ t ∈ Finset.range T, ∫ ω, (banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
      (pS t ω) lam - banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) xRef (lS t ω)) ∂src.prob =
      (∑ t ∈ Finset.range T, ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i z (src.sample t i ω)) (pS t ω i)) ∂src.prob) -
      (∑ t ∈ Finset.range T, ∫ ω, (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i z (src.sample t i ω)) (xRef i)) ∂src.prob) +
      (∑ e : DirEdge G, lam e * cSum e) - (T : ℝ) * ((δ * η / 2) * ‖lam‖ ^ 2) -
      (∑ t ∈ Finset.range T, ∫ ω, ⟪lS t ω, constrVec P xRef⟫_ℝ ∂src.prob) +
      (δ * η / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖lS t ω‖ ^ 2 ∂src.prob := by
    rw [Finset.sum_congr rfl fun t _ ↦ hstep_expand t]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm, show ∑ e : DirEdge G, ∑ t ∈ Finset.range T,
      lam e * ∫ ω, P.constr e (pS t ω e.src) (pS t ω e.dst) ∂src.prob =
      ∑ e : DirEdge G, lam e * cSum e from Finset.sum_congr rfl fun e _ ↦
        (Finset.mul_sum _ _ _).symm]
  have hlam_sub : (∑ e : DirEdge G, lam e * cSum e) - (T : ℝ) * ((δ * η / 2) * ‖lam‖ ^ 2) -
      (1 / (2 * η)) * ‖lam‖ ^ 2 = (1 / (2 * denom)) * ∑ e : DirEdge G, (max (cSum e) 0) ^ 2 := by
    have hle (e : DirEdge G) : lam e = denom⁻¹ * max (cSum e) 0 := by
      simp [lam, PiLp.smul_apply, dualPosPart_apply]
    have hterm (e : DirEdge G) : lam e * cSum e = denom⁻¹ * (max (cSum e) 0) ^ 2 := by
      rw [hle e]
      rcases le_total 0 (cSum e) with h | h <;> [rw [max_eq_left h]; rw [max_eq_right h]] <;> ring
    have hnorm : ‖lam‖ ^ 2 = denom⁻¹ ^ 2 * ∑ e : DirEdge G, (max (cSum e) 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [hle e, Real.norm_eq_abs, sq_abs, mul_pow]
    linarith [show (∑ e : DirEdge G, lam e * cSum e) - (denom / 2) * ‖lam‖ ^ 2 =
        (1 / (2 * denom)) * ∑ e : DirEdge G, (max (cSum e) 0) ^ 2 by
          simp_rw [hterm, ← Finset.mul_sum, hnorm]; field_simp [hdenom_pos.ne']; ring,
      show (T : ℝ) * ((δ * η / 2) * ‖lam‖ ^ 2) + (1 / (2 * η)) * ‖lam‖ ^ 2 =
        (denom / 2) * ‖lam‖ ^ 2 by dsimp only [denom]; field_simp [hη.ne']]
  change (∑ t ∈ Finset.range T,
      (∫ ω, expectedCost P (pS t ω) ∂src.prob - expectedCost P xStar)) +
      (1 / (2 * denom)) * ∑ e : DirEdge G, (max (cSum e) 0) ^ 2 ≤ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith [h11, h11_rew, hlam_sub, hlo, hhi, hdu,
    show (1 / (2 * η)) * (4 * R ^ 2 + ‖lam‖ ^ 2) = 2 * R ^ 2 / η + (1 / (2 * η)) * ‖lam‖ ^ 2 by
      field_simp [hη.ne']; ring,
    show (T : ℝ) * (2 * ζ * Real.sqrt (n : ℝ) * gradNormConst P) +
      (T : ℝ) * (2 * ζ * gradNormConst P * Real.sqrt (n : ℝ)) =
      4 * ζ * Real.sqrt (n : ℝ) * gradNormConst P * (T : ℝ) by ring]

end PerturbationsAndKeyIneq
end Papers.arxiv_2112_12373
