module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Natasa Krejic, Benedetta
   Morini, Simone Rebegoldi, "A stochastic first-order trust-region method with inexact
   restoration for finite-sum minimization", arXiv:2107.03129 (v3),
   https://arxiv.org/abs/2107.03129. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03129.BCMSComplexity
public import Papers.arxiv_2107_03129.ModelAndThreshold

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.ProductMeasure

/-!
# SIRTR Stochastic Process, Lemma 3.12, and Expected Hitting-Time Complexity (`v3`)

Hitting time `K_ε` (`Definition 3.9`, ``, `L807–813`), indicators `I_k, J_k`
(`(3.40)`, ``, `L826–829`), random walk `W_k` (`(3.50)`, ``,
`L1009–1014`), `Lemma 3.12` (``, `(3.51)`–`(3.56)`, `L1017–1062`), `Theorem 3.13`
(``, `(3.57)`, `L1067–1076`), and non-vacuity witness `teo_E_standing_nonvacuous` for
`arXiv:2107.03129v3`, proved under standard Lean axioms. `Lemma 3.12(iii)` (`L1034`, `L1061`) uses
`\ell(\Delta) = \Delta^2`, which satisfies `MonotoneOn \ell (Set.Ici 0)` and `0 < \ell d` for all
`d > 0` (see `ell_sq_at_zero_counterexample` for `\ell(0) = 0`).
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2107_03129

public section

/-! ### Hitting time `K_ε` and stopping-time measurability (`Definition 3.9`) -/

section HittingTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order `ε`-stationarity hitting time `K_ε = min {k ≥ 0 : ‖∇f_N(X_k)‖ ≤ ε}`
(`Definition 3.9`, ``, `L807–813`). Returns `⊤` if never reached. -/
noncomputable def hittingTime {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ε : ℝ) (ω : Ω) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ ‖gradient (fullObj alg.φ) ((tr ω).x n)‖ ≤ ε}

theorem hittingTime_def {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ε : ℝ) (ω : Ω) : hittingTime alg tr ε ω =
    sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ ‖gradient (fullObj alg.φ) ((tr ω).x n)‖ ≤ ε} := by rfl

theorem hittingTime_le_iff {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ε : ℝ) (ω : Ω) (k : ℕ) :
    hittingTime alg tr ε ω ≤ (k : ℕ∞) ↔ ∃ j ≤ k, ‖gradient (fullObj alg.φ) ((tr ω).x j)‖ ≤ ε := by
  rw [hittingTime_def]
  refine ⟨fun hle ↦ ?_, fun ⟨j, hjk, hj⟩ ↦ le_trans (sInf_le ⟨j, rfl, hj⟩) (Nat.cast_le.mpr hjk)⟩
  by_contra hnot; push Not at hnot
  have hlow : ((k + 1 : ℕ) : ℕ∞) ≤ sInf {m : ℕ∞ | ∃ n : ℕ, m = n ∧
      ‖gradient (fullObj alg.φ) ((tr ω).x n)‖ ≤ ε} := le_sInf fun m ⟨n, hm, hn⟩ ↦ by
    subst hm; refine Nat.cast_le.mpr ?_; by_contra hlt
    exact (not_le_of_gt (hnot n (Nat.le_of_not_lt hlt))) hn
  have : k + 1 ≤ k := Nat.cast_le.mp (hlow.trans hle); omega

theorem hittingTime_gt_iff {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ε : ℝ) (ω : Ω) (k : ℕ) :
    (k : ℕ∞) < hittingTime alg tr ε ω ↔ ∀ j ≤ k, ε < ‖gradient (fullObj alg.φ) ((tr ω).x j)‖ := by
  rw [← not_le, hittingTime_le_iff]; push Not; rfl

/-- Under component-wise Lipschitz gradients (`Assumption 3.3`) and adapted iterates `X_k`, the
hitting time `K_ε` is a stopping time with respect to the filtration `ℱ`. -/
theorem isStoppingTime_hittingTime [MeasurableSpace E] [BorelSpace E] {N : ℕ} [NeZero N]
    {alg : SIRTRAlgorithm E N} {L_comp : Fin N → ℝ} (hc : HasComponentLipschitzGrad alg.φ L_comp)
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {tr : Ω → SIRTRTrajectory E N}
    (hx_meas : ∀ k : ℕ, Measurable[ℱ k] (fun ω ↦ (tr ω).x k)) (ε : ℝ) :
    IsStoppingTime ℱ (hittingTime alg tr ε) := by
  intro k
  have hset : {ω | hittingTime alg tr ε ω ≤ (k : ℕ∞)} =
      ⋃ j ∈ Finset.range (k + 1), {ω | ‖gradient (fullObj alg.φ) ((tr ω).x j)‖ ≤ ε} := by
    ext ω; simp only [Set.mem_ofPred_eq, hittingTime_le_iff, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]
  change MeasurableSet[ℱ k] {ω | hittingTime alg tr ε ω ≤ (k : ℕ∞)}; rw [hset]
  refine Finset.measurableSet_biUnion _ fun j hj ↦ measurableSet_Iic.preimage
    (((hasLipschitzGrad_fullObj hc).continuous_grad.norm.measurable.comp (hx_meas j)).mono
      (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) le_rfl)

end HittingTime

/-! ### Gradient accuracy indicators `(3.40)` and random walk `W_k` `(3.50)` -/

section IndicatorsAndWalk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Indicator `I_k = 𝟙_{\mathcal{G}_{k,1}}` (`(3.40)`, ``, `L826–829`). -/
noncomputable def indG1 {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) (k : ℕ) : Ω → ℝ :=
  ({ω | accurateGradEst1 alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ))

lemma indG1_def {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*} (tr : Ω → SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) : indG1 alg tr ν k =
      ({ω | accurateGradEst1 alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) := by rfl

lemma indG1_apply {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*} (tr : Ω → SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) (ω : Ω) : indG1 alg tr ν k ω =
      ({ω' | accurateGradEst1 alg (tr ω') ν k}).indicator (fun _ ↦ (1 : ℝ)) ω := by rfl

/-- Indicator `J_k = 𝟙_{\mathcal{G}_{k,2}}` (`(3.40)`, ``, `L826–829`). -/
noncomputable def indG2 {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) (k : ℕ) : Ω → ℝ :=
  ({ω | accurateGradEst2 alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ))

lemma indG2_def {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*} (tr : Ω → SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) : indG2 alg tr ν k =
      ({ω | accurateGradEst2 alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) := by rfl

lemma indG2_apply {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*} (tr : Ω → SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) (ω : Ω) : indG2 alg tr ν k ω =
      ({ω' | accurateGradEst2 alg (tr ω') ν k}).indicator (fun _ ↦ (1 : ℝ)) ω := by rfl

/-- Random walk `W_k` (`(3.50)`, ``, `L1009–1014`): `W_0 = 1`,
`W_{k+1} = 2 (I_k J_k - 1 / 2)`. -/
noncomputable def walkStep {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | k + 1, ω => 2 * (indG1 alg tr ν k ω * indG2 alg tr ν k ω - 1 / 2)

@[simp, grind =]
lemma walkStep_zero {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) (ω : Ω) : walkStep alg tr ν 0 ω = 1 := by rfl

lemma walkStep_succ {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*} (tr : Ω → SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) (ω : Ω) : walkStep alg tr ν (k + 1) ω =
      2 * (indG1 alg tr ν k ω * indG2 alg tr ν k ω - 1 / 2) := by rfl

private lemma walkStep_succ_eq_ite {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) (k : ℕ) (ω : Ω)
    [Decidable (isTrueIter alg (tr ω) ν k)] :
    walkStep alg tr ν (k + 1) ω = if isTrueIter alg (tr ω) ν k then (1 : ℝ) else -1 := by
  classical
  rw [walkStep_succ, indG1_apply, indG2_apply]
  by_cases h1 : accurateGradEst1 alg (tr ω) ν k <;>
    by_cases h2 : accurateGradEst2 alg (tr ω) ν k <;> simp [isTrueIter_iff, h1, h2]
  norm_num

theorem walkStep_succ_eq_one_iff {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) (k : ℕ) (ω : Ω) :
    walkStep alg tr ν (k + 1) ω = 1 ↔ isTrueIter alg (tr ω) ν k := by
  classical
  rw [walkStep_succ_eq_ite]; split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false (by norm_num) h]

theorem walkStep_succ_eq_neg_one_iff {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) (k : ℕ) (ω : Ω) :
    walkStep alg tr ν (k + 1) ω = -1 ↔ ¬ isTrueIter alg (tr ω) ν k := by
  classical
  rw [walkStep_succ_eq_ite]; split_ifs with h
  exacts [iff_of_false (by norm_num) (not_not.2 h), iff_of_true rfl h]

theorem walkStep_succ_eq_one_or_neg_one {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) (k : ℕ) (ω : Ω) :
    walkStep alg tr ν (k + 1) ω = 1 ∨ walkStep alg tr ν (k + 1) ω = -1 :=
  (em (isTrueIter alg (tr ω) ν k)).imp (walkStep_succ_eq_one_iff alg tr ν k ω).2
    (walkStep_succ_eq_neg_one_iff alg tr ν k ω).2

private lemma set_walkStep_eq_one {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    (tr : Ω → SIRTRTrajectory E N) (ν : ℝ) (k : ℕ) :
    {ω | walkStep alg tr ν (k + 1) ω = 1} = {ω | isTrueIter alg (tr ω) ν k} :=
  Set.ext (walkStep_succ_eq_one_iff alg tr ν k)

private lemma measurable_walkStep_of_events {N : ℕ} (alg : SIRTRAlgorithm E N) {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {tr : Ω → SIRTRTrajectory E N} {ν : ℝ} {k : ℕ}
    (hG1 : MeasurableSet {ω | accurateGradEst1 alg (tr ω) ν k})
    (hG2 : MeasurableSet {ω | accurateGradEst2 alg (tr ω) ν k}) :
    Measurable (walkStep alg tr ν (k + 1)) := by
  rw [show walkStep alg tr ν (k + 1) = fun ω ↦ 2 * (indG1 alg tr ν k ω * indG2 alg tr ν k ω -
    1 / 2) from funext (walkStep_succ alg tr ν k)]
  exact (((measurable_const.indicator hG1).mul
    (measurable_const.indicator hG2)).sub_const (1 / 2)).const_mul 2

end IndicatorsAndWalk

/-! ### Initial Lyapunov constant and integrability -/

section LyapunovIntegrability

/-- Deterministic initial Lyapunov potential `Φ₀ = v (Ψ(x₀, N₀, θ₀) + θ₀ Σ) + (1 - v) δ₀^2`. -/
noncomputable def initialLyapunov {E : Type*} {N : ℕ} (alg : SIRTRAlgorithm E N)
    (v Sigma : ℝ) : ℝ :=
  v * (meritFun alg.φ alg.h alg.x₀ alg.sample₀ alg.θ₀ + alg.θ₀ * Sigma) + (1 - v) * alg.Δ₀ ^ 2

lemma initialLyapunov_def {E : Type*} {N : ℕ} (alg : SIRTRAlgorithm E N) (v Sigma : ℝ) :
    initialLyapunov alg v Sigma = v * (meritFun alg.φ alg.h alg.x₀ alg.sample₀ alg.θ₀ +
      alg.θ₀ * Sigma) + (1 - v) * alg.Δ₀ ^ 2 := by rfl

/-- On any valid SIRTR trajectory, `lyapunovFun alg tr v Sigma 0` equals `initialLyapunov`. -/
theorem lyapunovFun_zero_eq_initialLyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} (htr : IsSIRTRTrajectory alg tr) (v Sigma : ℝ) :
    lyapunovFun alg tr v Sigma 0 = initialLyapunov alg v Sigma := by
  rw [lyapunovFun_def, initialLyapunov_def, htr.x_zero, htr.sample_zero, htr.theta_zero,
    htr.radius_zero]

/-- Boundedness of subsampled objectives and trust-region radii implies `Integrable` for `Φ_k`. -/
theorem integrable_lyapunovFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {tr : Ω → SIRTRTrajectory E N} {Ω_dom : Set E} {fLow fUp : ℝ}
    (hw : alg.WellPosed) (htr : ∀ ω, IsSIRTRTrajectory alg (tr ω))
    (hb : ∀ ω, HasSubsampledBounded alg.φ (tr ω).x Ω_dom fLow fUp) (v Sigma : ℝ) {k : ℕ}
    (hΦ_meas : Measurable (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k)) :
    Integrable (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k) μ := by
  refine Integrable.of_bound hΦ_meas.stronglyMeasurable.aestronglyMeasurable
    (|v| * (kappaPhi fLow fUp + alg.h 1 + |Sigma|) + |1 - v| * alg.ΔMax ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  have hθ := theta_pos_and_le_theta0 hw (htr ω) k; have hθ_lt := theta_lt_one hw (htr ω) k
  have hθ_abs : |(tr ω).theta k| ≤ 1 := abs_le.2 ⟨by linarith [hθ.1], hθ_lt.le⟩
  have h1θ_abs : |1 - (tr ω).theta k| ≤ 1 := abs_le.2 ⟨by linarith [hθ_lt], by linarith [hθ.1]⟩
  have hf_abs := (hb ω).abs_le_kappaPhi ((htr ω).sample_nonempty hw k) ((hb ω).2 k)
  have hh_abs : |alg.h ((tr ω).sample k).card| ≤ alg.h 1 := by
    have hp := (htr ω).sample_card_pos hw k; have hl := IsSIRTRTrajectory.sample_card_le (tr ω) k
    rw [abs_of_nonneg (hw.h_measure.nonneg hp hl)]; exact hw.h_measure.le_h_one hp hl
  have hmerit : |meritFun alg.φ alg.h ((tr ω).x k) ((tr ω).sample k) ((tr ω).theta k)| ≤
      kappaPhi fLow fUp + alg.h 1 := by
    rw [meritFun_apply]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul hθ_abs hf_abs (abs_nonneg _) zero_le_one,
      mul_le_mul h1θ_abs hh_abs (abs_nonneg _) zero_le_one]
  have hΔ := (htr ω).radius_pos_and_le_ΔMax hw k
  rw [Real.norm_eq_abs, lyapunovFun_def]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ((tr ω).radius k))]
  exact add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hmerit
    ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) hθ_abs)))) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (by nlinarith [hΔ.1, hΔ.2]) (abs_nonneg _))

/-- Boundedness `0 < Δ_k ≤ Δ_max` implies `Integrable` for `Δ_k^2`. -/
theorem integrable_radius_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {tr : Ω → SIRTRTrajectory E N} (hw : alg.WellPosed) (htr : ∀ ω, IsSIRTRTrajectory alg (tr ω))
    {k : ℕ} (hΔ_adapted : Measurable[ℱ k] (fun ω ↦ (tr ω).radius k)) :
    Integrable (fun ω ↦ ((tr ω).radius k) ^ 2) μ :=
  Integrable.of_bound ((hΔ_adapted.mono (ℱ.le k) le_rfl).pow_const
    2).stronglyMeasurable.aestronglyMeasurable (alg.ΔMax ^ 2) (Eventually.of_forall fun ω ↦ by
      have hΔ := (htr ω).radius_pos_and_le_ΔMax hw k
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hΔ.1, hΔ.2])

end LyapunovIntegrability

/-! ### Verification of BCMS Assumption 2.1 (`Lemma 3.12`, ``) -/

section Lemma37

private lemma ae_prob_isTrueIter_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {tr : Ω → SIRTRTrajectory E N}
    {ν π₁ π₂ : ℝ} (hπ₁ : π₁ ∈ Set.Ioc (0 : ℝ) 1) (hπ₂ : π₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hP1 : ∀ k, (fun _ : Ω ↦ π₁) ≤ᵐ[μ] μ[indG1 alg tr ν k | ℱ k])
    (hP2 : ∀ k, (fun _ : Ω ↦ π₂) ≤ᵐ[μ] μ[indG2 alg tr ν k | ℱ k])
    (hIndep : ∀ k, μ[({ω | isTrueIter alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      μ[indG1 alg tr ν k | ℱ k] * μ[indG2 alg tr ν k | ℱ k]) (k : ℕ) :
    (fun _ : Ω ↦ π₁ * π₂) ≤ᵐ[μ]
      μ[({ω | walkStep alg tr ν (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] := by
  rw [set_walkStep_eq_one]; filter_upwards [hP1 k, hP2 k, hIndep k] with ω h1 h2 hind
  change π₁ * π₂ ≤ μ[({ω' | isTrueIter alg (tr ω') ν k}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω
  rw [hind]; exact mul_le_mul h1 h2 hπ₂.1.le (hπ₁.1.le.trans h1)

private lemma radius_succ_indicator_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N} {Ω : Type*}
    {tr : Ω → SIRTRTrajectory E N} {Ω_dom : Set E} {fLow fUp hHigh gMax ε ν ξ : ℝ}
    {L_comp : Fin N → ℝ} {jMax jε : ℤ} (hw : alg.WellPosed)
    (htr : ∀ ω, IsSIRTRTrajectory alg (tr ω))
    (hb : ∀ ω, HasSubsampledBounded alg.φ (tr ω).x Ω_dom fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : ∀ ω, HasBoundedGradNorm (tr ω) gMax)
    (hε : 0 < ε) (hν : 0 < ν) (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (hjMax : 0 ≤ jMax)
    (hξ : xiMin ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh
      (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
      alg.η (halfMaxLip L_comp) ≤ ξ)
    (hjε : jε ≤ 0) (hδε_grid : ε / ξ = alg.γ ^ jε * alg.Δ₀) (k : ℕ) (ω : Ω) :
    ({ω' | (k : ℕ∞) < hittingTime alg tr ε ω'}).indicator (fun ω' ↦ min ((tr ω').radius k *
      Real.exp (Real.log alg.γ * walkStep alg tr ν (k + 1) ω')) (ε / ξ)) ω ≤
    ({ω' | (k : ℕ∞) < hittingTime alg tr ε ω'}).indicator (fun ω' ↦ (tr ω').radius (k + 1)) ω := by
  classical
  by_cases hk : (k : ℕ∞) < hittingTime alg tr ε ω
  · simp only [Set.indicator_of_mem (show ω ∈ {ω' | (k : ℕ∞) < hittingTime alg tr ε ω'} from hk)]
    have hθL_lt : thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp) < 1 :=
      (min_le_left _ _).trans_lt hw.θ₀_lt_one
    have hη₃_pos := eta3_pos hw.ΔMax_pos (hg ω).pos hw.θ₀_pos hθL_lt hw.η_pos hw.η_lt_one
      hw.r_lt_one hw.hLow_pos hw.μ_pos hν.le (halfMaxLip_nonneg hc)
    rw [walkStep_succ_eq_ite]; exact radius_succ_ge_min_walk hw (htr ω) (hb ω) hhHigh hc (hg ω)
      hε hν ((hittingTime_gt_iff alg tr ε ω k).1 hk k le_rfl) hMax hjMax hδε_grid hjε
      (div_xi_le_deltaDagger hε hν hw.η₂_pos hη₃_pos hw.η_lt_one (halfMaxLip_nonneg hc) hξ)
  · simp only [Set.indicator_of_notMem (show ω ∉ {ω' | (k : ℕ∞) < hittingTime alg tr ε ω'} from hk),
      le_refl]

private lemma lyapunovFun_condExp_indicator_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N}
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {tr : Ω → SIRTRTrajectory E N} {Ω_dom : Set E}
    {fLow fUp hHigh v Sigma ε : ℝ} (hw : alg.WellPosed) (htr : ∀ ω, IsSIRTRTrajectory alg (tr ω))
    (hb : ∀ ω, HasSubsampledBounded alg.φ (tr ω).x Ω_dom fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hSigma : ∀ ω k, 0 ≤ subsampleObj alg.φ ((tr ω).sample k) ((tr ω).x k) -
      alg.h ((tr ω).sample k).card + Sigma)
    (hv : v ∈ Set.Ioo (lyapunovMinWeight alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
      (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))) 1)
    (hΔ_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ (tr ω).radius k))
    (hΦ_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k)) (k : ℕ) :
    ({ω | (k : ℕ∞) < hittingTime alg tr ε ω}).indicator
        (μ[fun ω ↦ lyapunovFun alg (tr ω) v Sigma (k + 1) | ℱ k]) ≤ᵐ[μ]
      ({ω | (k : ℕ∞) < hittingTime alg tr ε ω}).indicator
        (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k - lyapunovSigma v alg.γ alg.η alg.η₂ alg.r
          alg.hLow alg.ΔMax (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) *
          ((tr ω).radius k) ^ 2) := by
  let θL := thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)
  let σ := lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax θL
  let Φ (j : ℕ) (ω : Ω) := lyapunovFun alg (tr ω) v Sigma j
  let rhs (ω : Ω) := Φ k ω - σ * ((tr ω).radius k) ^ 2
  have hΦ1_int := integrable_lyapunovFun (μ := μ) hw htr hb v Sigma
    ((hΦ_adapted (k + 1)).mono (ℱ.le (k + 1)) le_rfl)
  have hrhs_int : Integrable rhs μ := (integrable_lyapunovFun (μ := μ) hw htr hb v Sigma
    ((hΦ_adapted k).mono (ℱ.le k) le_rfl)).sub ((integrable_radius_sq (μ := μ) hw htr
    (hΔ_adapted k)).const_mul σ)
  have hpt (ω : Ω) : Φ (k + 1) ω ≤ rhs ω := by
    have hdec := lyapunov_decrease_of_weight hw (htr ω) (hb ω) hhHigh (hSigma ω) hv k
    change Φ (k + 1) ω - Φ k ω ≤ -σ * ((tr ω).radius k) ^ 2 at hdec; linarith
  have hrhs_sm : StronglyMeasurable[ℱ k] rhs := (hΦ_adapted k).stronglyMeasurable.sub
    (stronglyMeasurable_const.mul ((hΔ_adapted k).pow_const 2).stronglyMeasurable)
  have hmono : μ[Φ (k + 1) | ℱ k] ≤ᵐ[μ] rhs := by
    have h := condExp_mono hΦ1_int hrhs_int (Filter.Eventually.of_forall hpt) (m := ℱ k)
    rwa [condExp_of_stronglyMeasurable (ℱ.le k) hrhs_sm hrhs_int] at h
  filter_upwards [hmono] with ω hω; exact Set.indicator_le_indicator hω

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  have h1 : (1 : ℝ≥0∞) = 0 := by
    simpa [Set.univ_eq_empty_iff.2 h] using (measure_univ (μ := μ)).symm
  exact one_ne_zero h1

private lemma exists_xi_of_deltaDagger {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N} {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {tr : Ω → SIRTRTrajectory E N}
    {fLow fUp hHigh gMax ε ν : ℝ} {L_comp : Fin N → ℝ}
    (hw : alg.WellPosed) (hc : HasComponentLipschitzGrad alg.φ L_comp)
    (hg : ∀ ω, HasBoundedGradNorm (tr ω) gMax) (hε : 0 < ε) (hν : 0 < ν)
    (hΔ₀_gt : deltaDagger ε ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀
      (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))
      alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp)) alg.η (halfMaxLip L_comp) < alg.Δ₀) :
    ∃ (ξ : ℝ) (jε : ℤ), xiMin ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η
      alg.r alg.hLow hHigh (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
      alg.η (halfMaxLip L_comp) ≤ ξ ∧ jε < 0 ∧ ε / ξ = alg.γ ^ jε * alg.Δ₀ := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (μ := μ)
  have hθL_lt : thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp) < 1 :=
    (min_le_left _ _).trans_lt hw.θ₀_lt_one
  have hη₃_pos := eta3_pos hw.ΔMax_pos (hg ω₀).pos hw.θ₀_pos hθL_lt hw.η_pos
    hw.η_lt_one hw.r_lt_one hw.hLow_pos hw.μ_pos hν.le (halfMaxLip_nonneg hc)
  have hlt : ε / xiMin ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow
      hHigh (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
      alg.η (halfMaxLip L_comp) < alg.Δ₀ := by
    rwa [div_xiMin_eq_deltaDagger hε.le hν hw.η₂_pos hη₃_pos hw.η_lt_one (halfMaxLip_nonneg hc)]
  exact exists_xi_pow_delta_epsilon_lt hε hw.Δ₀_pos hw.one_lt_γ (xiMin_pos hν) hlt

section Lemma37Public

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N} {Ω : Type*} {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {tr : Ω → SIRTRTrajectory E N} {Ω_dom : Set E}
  {fLow fUp hHigh gMax v Sigma ε ν π₁ π₂ : ℝ} {L_comp : Fin N → ℝ} {jMax : ℤ}

variable (hw : alg.WellPosed) (htr : ∀ ω, IsSIRTRTrajectory alg (tr ω))
  (hb : ∀ ω, HasSubsampledBounded alg.φ (tr ω).x Ω_dom fLow fUp)
  (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
  (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : ∀ ω, HasBoundedGradNorm (tr ω) gMax)
  (hSigma : ∀ ω k, 0 ≤ subsampleObj alg.φ ((tr ω).sample k) ((tr ω).x k) -
    alg.h ((tr ω).sample k).card + Sigma)
  (hv : v ∈ Set.Ioo (lyapunovMinWeight alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
    (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))) 1)
  (hε : 0 < ε) (hν : 0 < ν) (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (hjMax : 0 ≤ jMax)
  (hΔ₀_gt : deltaDagger ε ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀
    (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))
    alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp)) alg.η (halfMaxLip L_comp) < alg.Δ₀)
  (hΔ_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ (tr ω).radius k))
  (hΦ_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k))
  (hπ₁ : π₁ ∈ Set.Ioc (0 : ℝ) 1) (hπ₂ : π₂ ∈ Set.Ioc (0 : ℝ) 1)

include hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hΔ₀_gt hΔ_adapted hΦ_adapted hπ₁ hπ₂

/-- **`Lemma 3.12` (``, `(3.51)`–`(3.56)`, `L1017–1062`)**: verification of
Assumption 2.1 of Blanchet–Cartis–Menickelly–Scheinberg (2019) under conditional probability lower
bounds `≥ π₁`, `≥ π₂` (`L824`) and conditional independence of the true-iteration indicator. -/
theorem lemma_ass_bcs
    (hP1 : ∀ k, (fun _ : Ω ↦ π₁) ≤ᵐ[μ] μ[indG1 alg tr ν k | ℱ k])
    (hP2 : ∀ k, (fun _ : Ω ↦ π₂) ≤ᵐ[μ] μ[indG2 alg tr ν k | ℱ k])
    (hIndep : ∀ k, μ[({ω | isTrueIter alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      μ[indG1 alg tr ν k | ℱ k] * μ[indG2 alg tr ν k | ℱ k]) :
    (∃ lam > 0, (∀ k ω, (tr ω).radius k ≤ alg.Δ₀ * Real.exp (lam * (jMax : ℝ))) ∧
      (∃ (ξ : ℝ) (jε : ℤ), xiMin ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η
        alg.r alg.hLow hHigh (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν
        (halfMaxLip L_comp)) alg.η (halfMaxLip L_comp) ≤ ξ ∧
        jε ≤ 0 ∧ ε / ξ = alg.Δ₀ * Real.exp (lam * (jε : ℝ)) ∧
        (∀ (k : ℕ) ω, ({ω' | (k : ℕ∞) < hittingTime alg tr ε ω'}).indicator (fun ω' ↦ min
          ((tr ω').radius k * Real.exp (lam * walkStep alg tr ν (k + 1) ω')) (ε / ξ)) ω ≤
          ({ω' | (k : ℕ∞) < hittingTime alg tr ε ω'}).indicator
            (fun ω' ↦ (tr ω').radius (k + 1)) ω) ∧
        (∀ k, (fun _ : Ω ↦ π₁ * π₂) ≤ᵐ[μ]
          μ[({ω | walkStep alg tr ν (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k]))) ∧
    (∃ (ℓ : ℝ → ℝ) (Θ : ℝ), MonotoneOn ℓ (Set.Ici 0) ∧ (∀ d > 0, 0 < ℓ d) ∧ 0 < Θ ∧
      ∀ k : ℕ, ({ω | (k : ℕ∞) < hittingTime alg tr ε ω}).indicator
          (μ[fun ω ↦ lyapunovFun alg (tr ω) v Sigma (k + 1) | ℱ k]) ≤ᵐ[μ]
        ({ω | (k : ℕ∞) < hittingTime alg tr ε ω}).indicator
          (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k - Θ * ℓ ((tr ω).radius k))) := by
  have hhHigh_pos := hw.h_measure.h_one_pos.trans_le (hhHigh 1 zero_lt_one hw.h_measure.one_le)
  have hθL_pos := thetaLow_pos hw.θ₀_pos hw.η_lt_one hw.r_lt_one hw.hLow_pos hhHigh_pos
    (kappaPhi_nonneg fLow fUp)
  obtain ⟨ξ, jε, hξ, hjε, hδε_grid⟩ := exists_xi_of_deltaDagger (μ := μ) hw hc hg hε hν hΔ₀_gt
  have hδε_exp : ε / ξ = alg.Δ₀ * Real.exp (Real.log alg.γ * (jε : ℝ)) := by
    rw [hδε_grid, ← Real.rpow_intCast alg.γ jε, Real.rpow_def_of_pos hw.γ_pos, mul_comm]
  exact ⟨⟨Real.log alg.γ, Real.log_pos hw.one_lt_γ,
    fun k ω ↦ radius_le_exp_log_mul hw (htr ω) hMax k, ξ, jε, hξ, hjε.le, hδε_exp,
    radius_succ_indicator_ge hw htr hb hhHigh hc hg hε hν hMax hjMax hξ hjε.le hδε_grid,
    ae_prob_isTrueIter_le hπ₁ hπ₂ hP1 hP2 hIndep⟩, fun d ↦ d ^ 2,
    lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax (thetaLow alg.θ₀ alg.η alg.r
      alg.hLow hHigh (kappaPhi fLow fUp)), fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2,
    fun _ hd ↦ sq_pos_of_pos hd, lyapunovSigma_pos hw.one_lt_γ hw.η_pos hw.η₂_pos hw.r_lt_one
      hw.hLow_pos hw.ΔMax_pos hθL_pos hv,
    lyapunovFun_condExp_indicator_le hw htr hb hhHigh hSigma hv hΔ_adapted hΦ_adapted⟩

/-- Exact `(3.51)`/`(3.53)` equality variant of `Lemma 3.12` (``, `L1021, L1032`). -/
theorem lemma_ass_bcs_eq (hp : (1 / 2 : ℝ) < π₁ * π₂)
    (hP1 : ∀ k, μ[indG1 alg tr ν k | ℱ k] =ᵐ[μ] fun _ ↦ π₁)
    (hP2 : ∀ k, μ[indG2 alg tr ν k | ℱ k] =ᵐ[μ] fun _ ↦ π₂)
    (hIndep : ∀ k, μ[({ω | isTrueIter alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      μ[indG1 alg tr ν k | ℱ k] * μ[indG2 alg tr ν k | ℱ k]) :
    (∃ lam > 0, (∀ k ω, (tr ω).radius k ≤ alg.Δ₀ * Real.exp (lam * (jMax : ℝ))) ∧
      (∃ (ξ : ℝ) (jε : ℤ), xiMin ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η
        alg.r alg.hLow hHigh (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν
        (halfMaxLip L_comp)) alg.η (halfMaxLip L_comp) ≤ ξ ∧
        jε ≤ 0 ∧ ε / ξ = alg.Δ₀ * Real.exp (lam * (jε : ℝ)) ∧
        (∀ (k : ℕ) ω, ({ω' | (k : ℕ∞) < hittingTime alg tr ε ω'}).indicator (fun ω' ↦ min
          ((tr ω').radius k * Real.exp (lam * walkStep alg tr ν (k + 1) ω')) (ε / ξ)) ω ≤
          ({ω' | (k : ℕ∞) < hittingTime alg tr ε ω'}).indicator
            (fun ω' ↦ (tr ω').radius (k + 1)) ω) ∧
        (∀ k, μ[({ω | walkStep alg tr ν (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
          fun _ ↦ π₁ * π₂) ∧
        (∀ k, μ[({ω | walkStep alg tr ν (k + 1) ω = -1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
          fun _ ↦ 1 - π₁ * π₂))) ∧
    (∃ (ℓ : ℝ → ℝ) (Θ : ℝ), MonotoneOn ℓ (Set.Ici 0) ∧ (∀ d > 0, 0 < ℓ d) ∧ 0 < Θ ∧
      ∀ k : ℕ, ({ω | (k : ℕ∞) < hittingTime alg tr ε ω}).indicator
          (μ[fun ω ↦ lyapunovFun alg (tr ω) v Sigma (k + 1) | ℱ k]) ≤ᵐ[μ]
        ({ω | (k : ℕ∞) < hittingTime alg tr ε ω}).indicator
          (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k - Θ * ℓ ((tr ω).radius k))) := by
  rcases lemma_ass_bcs hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hΔ₀_gt
    hΔ_adapted hΦ_adapted hπ₁ hπ₂ (fun k ↦ (hP1 k).symm.le) (fun k ↦ (hP2 k).symm.le)
    hIndep with ⟨⟨lam, hlam, hrad, ξ, jε, hξ, hjε, hδε_exp, hwalk, _⟩, hiii⟩
  have hpos_ae (k : ℕ) : μ[({ω | walkStep alg tr ν (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) |
      ℱ k] =ᵐ[μ] fun _ ↦ π₁ * π₂ := by
    rw [set_walkStep_eq_one]; filter_upwards [hP1 k, hP2 k, hIndep k] with ω h1 h2 hind
    change μ[({ω' | isTrueIter alg (tr ω') ν k}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω = π₁ * π₂
    rw [hind]; change μ[indG1 alg tr ν k | ℱ k] ω * μ[indG2 alg tr ν k | ℱ k] ω = π₁ * π₂
    rw [h1, h2]
  have hneg_ae (k : ℕ) : μ[({ω | walkStep alg tr ν (k + 1) ω = -1}).indicator (fun _ ↦ (1 : ℝ)) |
      ℱ k] =ᵐ[μ] fun _ ↦ 1 - π₁ * π₂ := by
    let Ipos : Ω → ℝ := ({ω | walkStep alg tr ν (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ))
    have hIpos_int : Integrable Ipos μ := by
      by_contra hnot
      have hzero : (fun _ : Ω ↦ (0 : ℝ)) =ᵐ[μ] fun _ ↦ π₁ * π₂ := by
        filter_upwards [hpos_ae k] with ω hω
        rw [← hω, condExp_of_not_integrable hnot, Pi.zero_apply]
      rcases hzero.exists with ⟨_, hcontr⟩; linarith [hp]
    rw [show ({ω | walkStep alg tr ν (k + 1) ω = -1}).indicator (fun _ ↦ (1 : ℝ)) =
        (fun _ : Ω ↦ (1 : ℝ)) - Ipos by
      ext ω; dsimp only [Ipos, Pi.sub_apply, Set.indicator, Set.mem_ofPred_eq]
      rcases walkStep_succ_eq_one_or_neg_one alg tr ν k ω with h1 | hm1 <;>
        [simp [h1]; simp [hm1]] <;> norm_num]
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hIpos_int (ℱ k), hpos_ae k] with ω hw hp
    change μ[(fun _ ↦ (1 : ℝ)) - Ipos | ℱ k] ω = 1 - π₁ * π₂
    rw [hw, Pi.sub_apply, condExp_const (μ := μ) (ℱ.le k) (1 : ℝ), hp]
  exact ⟨⟨lam, hlam, hrad, ξ, jε, hξ, hjε, hδε_exp, hwalk, hpos_ae, hneg_ae⟩, hiii⟩

end Lemma37Public

end Lemma37

/-! ### Expected hitting-time complexity (`Theorem 3.13`, ``, `(3.57)`,
  `L1067–1076`) -/

section Theorem38Base

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
  {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {tr : Ω → SIRTRTrajectory E N} {Ω_dom : Set E}
  {fLow fUp hHigh gMax v Sigma ε ν π₁ π₂ : ℝ} {L_comp : Fin N → ℝ} {jMax : ℤ}

variable (hw : alg.WellPosed) (htr : ∀ ω, IsSIRTRTrajectory alg (tr ω))
  (hb : ∀ ω, HasSubsampledBounded alg.φ (tr ω).x Ω_dom fLow fUp)
  (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
  (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : ∀ ω, HasBoundedGradNorm (tr ω) gMax)
  (hSigma : ∀ ω k, 0 ≤ subsampleObj alg.φ ((tr ω).sample k) ((tr ω).x k) -
    alg.h ((tr ω).sample k).card + Sigma)
  (hv : v ∈ Set.Ioo (lyapunovMinWeight alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
    (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))) 1)
  (hε : 0 < ε) (hν : 0 < ν) (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (hjMax : 0 ≤ jMax)

section Theorem38

variable {ξ : ℝ} {jε : ℤ}
  (hξ : xiMin ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh
    (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
    alg.η (halfMaxLip L_comp) ≤ ξ) (hjε : jε ≤ 0) (hδε_grid : ε / ξ = alg.γ ^ jε * alg.Δ₀)
  (hx_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ (tr ω).x k))
  (hΔ_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ (tr ω).radius k))
  (hΦ_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k))
  (hG1_meas : ∀ k, MeasurableSet {ω | accurateGradEst1 alg (tr ω) ν k})
  (hG2_meas : ∀ k, MeasurableSet {ω | accurateGradEst2 alg (tr ω) ν k})
  (hπ₁ : π₁ ∈ Set.Ioc (0 : ℝ) 1) (hπ₂ : π₂ ∈ Set.Ioc (0 : ℝ) 1) (hp : (1 / 2 : ℝ) < π₁ * π₂)
  (hP1 : ∀ k, (fun _ : Ω ↦ π₁) ≤ᵐ[μ] μ[indG1 alg tr ν k | ℱ k])
  (hP2 : ∀ k, (fun _ : Ω ↦ π₂) ≤ᵐ[μ] μ[indG2 alg tr ν k | ℱ k])
  (hIndep : ∀ k, μ[({ω | isTrueIter alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
    μ[indG1 alg tr ν k | ℱ k] * μ[indG2 alg tr ν k | ℱ k])

section Theorem38Main

include hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε hδε_grid hx_adapted
  hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp hP1 hP2 hIndep

private lemma teo_E_bcms_all :
    (∫⁻ ω, (hittingTime alg tr ε ω : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((π₁ * π₂) / (2 * (π₁ * π₂) - 1) * (initialLyapunov alg v Sigma * ξ ^ 2 /
        (lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
          (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) * ε ^ 2)))) ∧
    (∀ᵐ ω ∂μ, hittingTime alg tr ε ω < ⊤) ∧
    Integrable (fun ω ↦ ((hittingTime alg tr ε ω).toNat : ℝ)) μ ∧
    ∫ ω, ((hittingTime alg tr ε ω).toNat : ℝ) ∂μ ≤
      (π₁ * π₂) / (2 * (π₁ * π₂) - 1) * (initialLyapunov alg v Sigma * ξ ^ 2 /
        (lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
          (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) * ε ^ 2)) := by
  have hhHigh_pos := hw.h_measure.h_one_pos.trans_le (hhHigh 1 zero_lt_one hw.h_measure.one_le)
  let θL := thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)
  let σ := lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax θL
  have hθL_pos := thetaLow_pos hw.θ₀_pos hw.η_lt_one hw.r_lt_one hw.hLow_pos hhHigh_pos
    (kappaPhi_nonneg fLow fUp)
  have hv_unit : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨(lyapunovMinWeight_mem_Ioo hw.one_lt_γ hw.η_pos
    hw.η₂_pos hw.r_lt_one hw.hLow_pos hw.ΔMax_pos hθL_pos).1.trans hv.1, hv.2⟩
  have hlam := Real.log_pos hw.one_lt_γ; have hξ_pos := (xiMin_pos hν).trans_le hξ
  have hσ_pos := lyapunovSigma_pos hw.one_lt_γ hw.η_pos hw.η₂_pos hw.r_lt_one hw.hLow_pos
    hw.ΔMax_pos hθL_pos hv
  have hδε_exp : ε / ξ = alg.Δ₀ * Real.exp (Real.log alg.γ * (jε : ℝ)) := by
    rw [hδε_grid, ← Real.rpow_intCast alg.γ jε, Real.rpow_def_of_pos hw.γ_pos, mul_comm]
  have hΦ_zero : ∫ ω, lyapunovFun alg (tr ω) v Sigma 0 ∂μ ≤ initialLyapunov alg v Sigma := by
    simp_rw [fun ω ↦ lyapunovFun_zero_eq_initialLyapunov (htr ω) v Sigma, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, le_refl]
  have hΔ_zero (ω : Ω) : ε / ξ ≤ (tr ω).radius 0 := by
    rw [(htr ω).radius_zero, hδε_grid]
    exact mul_le_of_le_one_left hw.Δ₀_pos.le (zpow_le_one_of_nonpos₀ hw.one_lt_γ.le hjε)
  have hrew : initialLyapunov alg v Sigma / (σ * (ε / ξ) ^ 2) =
      initialLyapunov alg v Sigma * ξ ^ 2 / (σ * ε ^ 2) := by
    field_simp [hε.ne', hξ_pos.ne', hσ_pos.ne']
  let Φ (k : ℕ) (ω : Ω) := lyapunovFun alg (tr ω) v Sigma k
  let Δ (k : ℕ) (ω : Ω) := (tr ω).radius k; let ℓ (d : ℝ) := d ^ 2
  have hΔ_rec (k : ℕ) (ω : Ω) (hk : (k : ℕ∞) < hittingTime alg tr ε ω) :
      min (Δ k ω * Real.exp (Real.log alg.γ * walkStep alg tr ν (k + 1) ω)) (ε / ξ) ≤
        Δ (k + 1) ω := by
    simpa only [Set.indicator_of_mem (show ω ∈ {ω' | (k : ℕ∞) < hittingTime alg tr ε ω'} from hk)]
      using radius_succ_indicator_ge hw htr hb hhHigh hc hg hε hν hMax hjMax hξ hjε hδε_grid k ω
  have hT_stop := isStoppingTime_hittingTime hc hx_adapted ε
  have hΦ_nn (k : ℕ) (ω : Ω) : 0 ≤ Φ k ω := lyapunovFun_nonneg hw (htr ω) hv_unit (hSigma ω k)
  have hΦ_int (k : ℕ) : Integrable (Φ k) μ :=
    integrable_lyapunovFun hw htr hb v Sigma ((hΦ_adapted k).mono (ℱ.le k) le_rfl)
  have hΔ_sm (k : ℕ) : StronglyMeasurable[ℱ k] (Δ k) := (hΔ_adapted k).stronglyMeasurable
  have hΔ_lat (k : ℕ) (ω : Ω) : ∃ i : ℤ, Δ k ω = (ε / ξ) * Real.exp (Real.log alg.γ * (i : ℝ)) :=
    radius_eq_mul_exp_log hw (htr ω) hMax hδε_grid k
  have hΔ_int (k : ℕ) := integrable_radius_sq (μ := μ) hw htr (hΔ_adapted k)
  have hW_v := walkStep_succ_eq_one_or_neg_one alg tr ν
  have hW_m (k : ℕ) := measurable_walkStep_of_events alg (hG1_meas k) (hG2_meas k)
  have hW_p := ae_prob_isTrueIter_le hπ₁ hπ₂ hP1 hP2 hIndep
  have hΦ_dec := lyapunovFun_condExp_indicator_le (μ := μ) (ε := ε) hw htr hb hhHigh hSigma hv
    hΔ_adapted hΦ_adapted
  have hℓ_m : MonotoneOn ℓ (Set.Ici 0) := fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2
  have hℓ_p : 0 < ℓ (ε / ξ) := sq_pos_of_pos (div_pos hε hξ_pos)
  have hℓ_nn : ∀ d, 0 ≤ d → 0 ≤ ℓ d := fun _ _ ↦ sq_nonneg _
  have h1 := bcms_lintegral_hittingTime_le (μ := μ) (ℱ := ℱ) (Φ := Φ) (Δ := Δ) (ℓ := ℓ)
    (W := walkStep alg tr ν) (T := hittingTime alg tr ε) hw.Δ₀_pos hlam hδε_exp hp
    hσ_pos hℓ_m hℓ_p hℓ_nn hT_stop hΦ_nn hΦ_int hΦ_zero hΔ_sm hΔ_zero hΔ_lat hΔ_int hW_v hW_m hW_p
    hΔ_rec hΦ_dec
  have h2 := bcms_hittingTime_ae_lt_top (μ := μ) (ℱ := ℱ) (Φ := Φ) (Δ := Δ) (ℓ := ℓ)
    (W := walkStep alg tr ν) (T := hittingTime alg tr ε) hw.Δ₀_pos hlam hδε_exp hp
    hσ_pos hℓ_m hℓ_p hℓ_nn hT_stop hΦ_nn hΦ_int hΦ_zero hΔ_sm hΔ_zero hΔ_lat hΔ_int hW_v hW_m hW_p
    hΔ_rec hΦ_dec
  have h3 := bcms_integrable_hittingTime_toNat (μ := μ) (ℱ := ℱ) (Φ := Φ) (Δ := Δ) (ℓ := ℓ)
    (W := walkStep alg tr ν) (T := hittingTime alg tr ε) hw.Δ₀_pos hlam hδε_exp hp
    hσ_pos hℓ_m hℓ_p hℓ_nn hT_stop hΦ_nn hΦ_int hΦ_zero hΔ_sm hΔ_zero hΔ_lat hΔ_int hW_v hW_m hW_p
    hΔ_rec hΦ_dec
  have h4 := bcms_integral_hittingTime_toNat_le (μ := μ) (ℱ := ℱ) (Φ := Φ) (Δ := Δ) (ℓ := ℓ)
    (W := walkStep alg tr ν) (T := hittingTime alg tr ε) hw.Δ₀_pos hlam hδε_exp hp
    hσ_pos hℓ_m hℓ_p hℓ_nn hT_stop hΦ_nn hΦ_int hΦ_zero hΔ_sm hΔ_zero hΔ_lat hΔ_int hW_v hW_m hW_p
    hΔ_rec hΦ_dec
  rw [hrew] at h1 h4; exact ⟨h1, h2, h3, h4⟩

/-- Lebesgue integral bound for `Theorem 3.13` (``, `(3.57)`, `L1067–1076`). -/
theorem teo_E_lintegral :
    ∫⁻ ω, (hittingTime alg tr ε ω : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((π₁ * π₂) / (2 * (π₁ * π₂) - 1) * (initialLyapunov alg v Sigma * ξ ^ 2 /
        (lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
          (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) * ε ^ 2)) + 1) :=
  (teo_E_bcms_all hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε hδε_grid hx_adapted
    hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp hP1 hP2 hIndep).1.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

/-- Almost-sure finiteness `K_ε < ⊤` (`Theorem 3.13`, ``). -/
theorem teo_E_ae_lt_top : ∀ᵐ ω ∂μ, hittingTime alg tr ε ω < ⊤ :=
  (teo_E_bcms_all hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε hδε_grid hx_adapted
    hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp hP1 hP2 hIndep).2.1

/-- Integrability of `(hittingTime alg tr ε ω).toNat : ℝ` (`Theorem 3.13`, ``). -/
theorem teo_E_integrable : Integrable (fun ω ↦ ((hittingTime alg tr ε ω).toNat : ℝ)) μ :=
  (teo_E_bcms_all hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε hδε_grid hx_adapted
    hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp hP1 hP2 hIndep).2.2.1

/-- Sharp expected hitting-time bound without `+ 1` (`Theorem 3.13`, ``). -/
theorem teo_E_sharp :
    ∫ ω, ((hittingTime alg tr ε ω).toNat : ℝ) ∂μ ≤
      (π₁ * π₂) / (2 * (π₁ * π₂) - 1) * (initialLyapunov alg v Sigma * ξ ^ 2 /
        (lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
          (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) * ε ^ 2)) :=
  (teo_E_bcms_all hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε hδε_grid hx_adapted
    hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp hP1 hP2 hIndep).2.2.2

/-- **`Theorem 3.13` (``, `(3.57)`, `L1067–1076`)**: expected hitting-time complexity
bound `E[K_ε] ≤ p / (2 p - 1) * (Φ₀ ξ^2 / (σ ε^2)) + 1`. -/
theorem teo_E :
    ∫ ω, ((hittingTime alg tr ε ω).toNat : ℝ) ∂μ ≤
      (π₁ * π₂) / (2 * (π₁ * π₂) - 1) * (initialLyapunov alg v Sigma * ξ ^ 2 /
        (lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
          (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) * ε ^ 2)) + 1 :=
  (teo_E_sharp hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε hδε_grid hx_adapted
    hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp hP1 hP2 hIndep).trans
    (le_add_of_nonneg_right zero_le_one)

end Theorem38Main

include hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε hδε_grid hx_adapted
  hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp hIndep

/-- Exact `(3.51)` equality variant of `Theorem 3.13` (``). -/
theorem teo_E_of_ae_eq (hP1 : ∀ k, μ[indG1 alg tr ν k | ℱ k] =ᵐ[μ] fun _ ↦ π₁)
    (hP2 : ∀ k, μ[indG2 alg tr ν k | ℱ k] =ᵐ[μ] fun _ ↦ π₂) :
    ∫ ω, ((hittingTime alg tr ε ω).toNat : ℝ) ∂μ ≤
      (π₁ * π₂) / (2 * (π₁ * π₂) - 1) * (initialLyapunov alg v Sigma * ξ ^ 2 /
        (lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
          (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) * ε ^ 2)) + 1 :=
  teo_E hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε hδε_grid hx_adapted
    hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp (fun k ↦ (hP1 k).symm.le)
    (fun k ↦ (hP2 k).symm.le) hIndep

end Theorem38

include hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax

/-- Existential wrapper for `Theorem 3.13` (``, `(3.57)`): obtains `ξ ≥ xiMin ...`
and `jε < 0` from `δ₀ > δ†` via `exists_xi_pow_delta_epsilon_lt` and concludes `teo_E`. -/
theorem exists_xi_teo_E
    (hΔ₀_gt : deltaDagger ε ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀
      (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))
      alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp)) alg.η (halfMaxLip L_comp) < alg.Δ₀)
    (hx_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ (tr ω).x k))
    (hΔ_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ (tr ω).radius k))
    (hΦ_adapted : ∀ k, Measurable[ℱ k] (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k))
    (hG1_meas : ∀ k, MeasurableSet {ω | accurateGradEst1 alg (tr ω) ν k})
    (hG2_meas : ∀ k, MeasurableSet {ω | accurateGradEst2 alg (tr ω) ν k})
    (hπ₁ : π₁ ∈ Set.Ioc (0 : ℝ) 1) (hπ₂ : π₂ ∈ Set.Ioc (0 : ℝ) 1) (hp : (1 / 2 : ℝ) < π₁ * π₂)
    (hP1 : ∀ k, (fun _ : Ω ↦ π₁) ≤ᵐ[μ] μ[indG1 alg tr ν k | ℱ k])
    (hP2 : ∀ k, (fun _ : Ω ↦ π₂) ≤ᵐ[μ] μ[indG2 alg tr ν k | ℱ k])
    (hIndep : ∀ k, μ[({ω | isTrueIter alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      μ[indG1 alg tr ν k | ℱ k] * μ[indG2 alg tr ν k | ℱ k]) :
    ∃ ξ : ℝ, xiMin ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow
        hHigh (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
        alg.η (halfMaxLip L_comp) ≤ ξ ∧
      ∫ ω, ((hittingTime alg tr ε ω).toNat : ℝ) ∂μ ≤
        (π₁ * π₂) / (2 * (π₁ * π₂) - 1) * (initialLyapunov alg v Sigma * ξ ^ 2 /
          (lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
            (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) * ε ^ 2)) + 1 := by
  obtain ⟨ξ, jε, hξ, hjε, hδε_grid⟩ := exists_xi_of_deltaDagger (μ := μ) hw hc hg hε hν hΔ₀_gt
  exact ⟨ξ, hξ, teo_E hw htr hb hhHigh hc hg hSigma hv hε hν hMax hjMax hξ hjε.le hδε_grid
    hx_adapted hΔ_adapted hΦ_adapted hG1_meas hG2_meas hπ₁ hπ₂ hp hP1 hP2 hIndep⟩

end Theorem38Base

/-! ### Unconditional non-degenerate joint-hypothesis witness (`teo_E_standing_nonvacuous`) -/

section NonvacuityWitness

private lemma integrable_indicator_one {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
  Integrable.of_bound (measurable_const.indicator hs).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by dsimp [Set.indicator]; split_ifs <;> norm_num)

private noncomputable def witnessCoinMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_witnessCoinMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (witnessCoinMeasure p) :=
  ⟨by simp [witnessCoinMeasure, ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]⟩

private noncomputable def witnessCoinPi (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ witnessCoinMeasure p)

private lemma isProbabilityMeasure_witnessCoinPi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (witnessCoinPi p) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (witnessCoinMeasure p) :=
    fun _ ↦ isProbabilityMeasure_witnessCoinMeasure hp0 hp1
  rw [witnessCoinPi]; infer_instance

private def witnessPrefixMap (k : ℕ) (ω : ℕ → Bool) (j : Fin k) : Bool := ω j.1

@[instance_reducible]
private def witnessSigma (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.pi.comap (witnessPrefixMap k)

private def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq := witnessSigma
  mono' k₁ k₂ hk := by
    rw [witnessSigma, witnessSigma, show witnessPrefixMap k₁ = (fun (u : Fin k₂ → Bool)
        (j : Fin k₁) ↦ u (Fin.castLE hk j)) ∘ witnessPrefixMap k₂ from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castLE hk j)).comap_le
  le' _ := Measurable.comap_le (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1)

private lemma measurableSet_finite_bool {ι : Type*} [Finite ι] (S : Set (ι → Bool)) :
    MeasurableSet S := by
  classical
  have := Fintype.ofFinite ι
  rw [show S = ⋃ u ∈ (Finset.univ.filter (· ∈ S) : Finset (ι → Bool)), {u} by ext; simp]
  refine Finset.measurableSet_biUnion _ fun u _ ↦ ?_
  rw [show ({u} : Set (ι → Bool)) = Set.univ.pi (fun i ↦ {u i}) by ext; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _

private lemma measurable_of_prefix_determined {α : Type*} [MeasurableSpace α] {k : ℕ}
    {f : (ℕ → Bool) → α} (hf : ∀ ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) → f ω₁ = f ω₂) :
    Measurable[witnessFiltration k] f := by
  let extP (u : Fin k → Bool) (j : ℕ) : Bool := if hj : j < k then u ⟨j, hj⟩ else false
  rw [show f = (fun u ↦ f (extP u)) ∘ witnessPrefixMap k by
    ext ω; exact hf ω (extP (witnessPrefixMap k ω)) fun j hj ↦ by simp [extP, witnessPrefixMap, hj]]
  exact Measurable.comp (fun s _ ↦ measurableSet_finite_bool _) (measurable_iff_comap_le.2 le_rfl)

private lemma witnessCoinPi_eval_true_inter_sigma {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k : ℕ) {A : Set (ℕ → Bool)} (hA : MeasurableSet[witnessFiltration k] A) :
    witnessCoinPi p ({ω | ω k = true} ∩ A) = ENNReal.ofReal p * witnessCoinPi p A := by
  classical
  change MeasurableSet[witnessSigma k] A at hA
  rw [witnessSigma, MeasurableSpace.measurableSet_comap] at hA; rcases hA with ⟨S, _, rfl⟩
  let cyl (u : Fin k → Bool) : Set (ℕ → Bool) :=
    Set.pi (Finset.range k) fun j ↦ if hj : j < k then {u ⟨j, hj⟩} else Set.univ
  let cylS (u : Fin k → Bool) : Set (ℕ → Bool) :=
    Set.pi (Finset.range (k + 1)) fun j ↦ if hj : j < k then {u ⟨j, hj⟩} else {true}
  have hpre (u : Fin k → Bool) : witnessPrefixMap k ⁻¹' {u} = cyl u := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, witnessPrefixMap, cyl,
      Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h j hj ↦ by simp [hj, h ⟨j, hj⟩], fun h ⟨j, hj⟩ ↦ by simpa [hj] using h j hj⟩
  have hinter (u : Fin k → Bool) : {ω | ω k = true} ∩ cyl u = cylS u := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cyl, cylS, Set.mem_pi,
      Finset.mem_coe, Finset.mem_range]
    refine ⟨fun ⟨hk, hc⟩ j hj ↦ ?_, fun hs ↦ ⟨by simpa using hs k (Nat.lt_succ_self k),
      fun j hlt ↦ by simpa [hlt] using hs j (Nat.lt_succ_of_lt hlt)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl <;> [simpa [hlt] using hc j hlt; simp [hk]]
  have hdisj : (Finset.univ.filter (· ∈ S) : Set (Fin k → Bool)).PairwiseDisjoint cyl :=
    fun u _ v _ huv ↦ Set.disjoint_left.2 fun ω hu hv ↦ by
      rw [← hpre u] at hu; rw [← hpre v] at hv; exact huv (hu.symm.trans hv)
  have hdisjS : (Finset.univ.filter (· ∈ S) : Set (Fin k → Bool)).PairwiseDisjoint cylS :=
    fun u hu v hv huv ↦ by dsimp only [Function.onFun]; rw [← hinter u, ← hinter v]; exact
      (hdisj hu hv huv).mono Set.inter_subset_right Set.inter_subset_right
  have hA_eq : witnessPrefixMap k ⁻¹' S = ⋃ u ∈ Finset.univ.filter (· ∈ S), cyl u := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]; exact ⟨fun hω ↦ ⟨witnessPrefixMap k ω, hω, by rw [← hpre]; rfl⟩,
      fun ⟨u, _, hω⟩ ↦ by rw [← hpre] at hω; rwa [Set.mem_preimage.1 hω]⟩
  have hIA_eq : {ω | ω k = true} ∩ witnessPrefixMap k ⁻¹' S =
      ⋃ u ∈ Finset.univ.filter (· ∈ S), cylS u := by
    rw [hA_eq, Set.inter_iUnion₂]; exact Set.iUnion₂_congr fun u _ ↦ hinter u
  have hpi (_ : ℕ) := isProbabilityMeasure_witnessCoinMeasure hp0 hp1
  have hmPi (n : ℕ) (f : ℕ → Set Bool) (hf : ∀ j, MeasurableSet (f j)) :
      MeasurableSet (Set.pi (Finset.range n) f) := MeasurableSet.pi (Finset.countable_toSet _)
    fun j _ ↦ hf j
  rw [hIA_eq, hA_eq, measure_biUnion_finset hdisjS (fun _ _ ↦ hmPi _ _ fun _ ↦ by split_ifs <;>
      simp), measure_biUnion_finset hdisj (fun _ _ ↦ hmPi _ _ fun _ ↦ by split_ifs <;> simp),
    Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only [cylS, cyl]
  rw [witnessCoinPi, Measure.infinitePi_pi _ (hμ := hpi) (fun _ _ ↦ by split_ifs <;> simp),
    Measure.infinitePi_pi _ (hμ := hpi) (fun _ _ ↦ by split_ifs <;> simp),
    Finset.prod_range_succ, dite_eq_right (lt_irrefl k), mul_comm]
  congr 1; · simp [witnessCoinMeasure]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_range.1 hj]

private lemma witness_condExp_eval_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (witnessCoinPi p)[({ω : ℕ → Bool | ω k = true}).indicator (fun _ ↦ (1 : ℝ)) |
        witnessFiltration k] =ᵐ[witnessCoinPi p] fun _ ↦ p := by
  let _ : IsProbabilityMeasure (witnessCoinPi p) := isProbabilityMeasure_witnessCoinPi hp0 hp1
  have hm := witnessFiltration.le k
  have hk_meas : MeasurableSet {ω : ℕ → Bool | ω k = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply k)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_indicator_one _ hk_meas)
    (fun s _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_) aestronglyMeasurable_const).symm
  rw [setIntegral_const, smul_eq_mul, mul_comm, ← integral_indicator (hm _ hs),
    Set.indicator_indicator, Set.inter_comm, integral_indicator (hk_meas.inter (hm _ hs)),
    setIntegral_const, smul_eq_mul, mul_one]
  simp only [Measure.real_def, witnessCoinPi_eval_true_inter_sigma hp0 hp1 k hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0]

private noncomputable def witnessAlg : SIRTRAlgorithm ℝ 2 where
  φ := ![fun _ : ℝ ↦ (0 : ℝ), fun x : ℝ ↦ 2 * Real.arctan x]
  h := stdInfeas 2; hLow := 1 / 2; x₀ := 0; sample₀ := Finset.univ; θ₀ := 1 / 2
  Δ₀ := 1; ΔMax := 2; γ := 2; r := 1 / 2; η := 1 / 2; μ := 1; η₂ := 1 / 2

private lemma witnessAlg_wellPosed : witnessAlg.WellPosed := by
  rw [SIRTRAlgorithm.wellPosed_def]
  refine ⟨isInfeasibilityMeasure_stdInfeas (by norm_num), ⟨?_, fun M h0 h2 ↦ by
    have hM1 : M = 1 := by omega
    subst hM1; simp [witnessAlg, stdInfeas_apply]; norm_num⟩, Finset.univ_nonempty, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [witnessAlg]

private lemma witnessAlg_fullObj_eq : fullObj witnessAlg.φ = Real.arctan := by
  ext x; simp [fullObj_apply, witnessAlg, Fin.sum_univ_two]

private lemma witnessAlg_gradient_fullObj (x : ℝ) :
    gradient (fullObj witnessAlg.φ) x = (1 + x ^ 2)⁻¹ := by
  rw [witnessAlg_fullObj_eq, gradient_eq_deriv', (Real.hasDerivAt_arctan' x).deriv]

private lemma witnessAlg_componentLipschitzGrad :
    HasComponentLipschitzGrad witnessAlg.φ ![0, 2] := by
  have harctan_lip (x y : ℝ) : |(1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| ≤ |x - y| := by
    have hdx := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)
    have hdy := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg y)
    have h1x : 2 * |x| ≤ 1 + x ^ 2 := by linarith [sq_nonneg (|x| - 1), sq_abs x]
    have h1y : 2 * |y| ≤ 1 + y ^ 2 := by linarith [sq_nonneg (|y| - 1), sq_abs y]
    have hbound : |x + y| ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
      nlinarith [abs_add_le x y, sq_nonneg x, sq_nonneg y]
    rw [show (1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹ = -(x - y) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) by
      field_simp [hdx.ne', hdy.ne']; ring, abs_div, abs_mul, abs_neg,
      abs_of_pos (mul_pos hdx hdy), div_eq_mul_inv, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ hbound (mul_pos hdx hdy).le)
  rw [hasComponentLipschitzGrad_iff]; intro i; fin_cases i <;> dsimp
  · have hg0 (x : ℝ) : gradient (fun _ : ℝ ↦ (0 : ℝ)) x = 0 :=
      (hasDerivAt_const x (0 : ℝ)).hasGradientAt'.gradient
    rw [show witnessAlg.φ 0 = fun _ ↦ (0 : ℝ) from rfl, TauCeti.hasLipschitzGrad_iff]
    exact ⟨le_rfl, fun x ↦ by rw [hg0, map_zero]; exact hasFDerivAt_const (0 : ℝ) x,
      fun x y ↦ by simp [hg0]⟩
  · have hg : gradient (fun x : ℝ ↦ 2 * Real.arctan x) = fun x : ℝ ↦ 2 * (1 + x ^ 2)⁻¹ :=
      funext fun x ↦ by rw [gradient_eq_deriv', ((Real.hasDerivAt_arctan' x).const_mul 2).deriv]
    rw [show witnessAlg.φ 1 = fun x ↦ 2 * Real.arctan x from rfl, hg, TauCeti.hasLipschitzGrad_iff]
    exact ⟨by norm_num,
      fun x ↦ ((Real.hasDerivAt_arctan' x).const_mul 2).hasGradientAt'.hasFDerivAt,
      fun x y ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, show 2 * (1 + x ^ 2)⁻¹ -
        2 * (1 + y ^ 2)⁻¹ = 2 * ((1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹) by ring, abs_mul,
        abs_of_pos zero_lt_two]; linarith [harctan_lip x y]⟩

private lemma witnessAlg_subsampledBounded (x : ℕ → ℝ) :
    HasSubsampledBounded witnessAlg.φ x Set.univ (-4) 4 := by
  rw [hasSubsampledBounded_def]; refine ⟨fun I hI y _ ↦ ?_, fun _ ↦ Set.mem_univ _⟩
  have hcomp (i : Fin 2) : -4 < witnessAlg.φ i y ∧ witnessAlg.φ i y < 4 := by
    fin_cases i; · simp [witnessAlg]
    · have := Real.pi_lt_four; change -4 < 2 * Real.arctan y ∧ 2 * Real.arctan y < 4
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y]
  have hc : (0 : ℝ) < I.card := Nat.cast_pos.2 (Finset.card_pos.2 hI)
  rw [subsampleObj_apply]; refine ⟨?_, ?_⟩
  · have hsum := Finset.sum_lt_sum_of_nonempty hI (fun i _ ↦ (hcomp i).1)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum; rwa [lt_inv_mul_iff₀ hc]
  · have hsum := Finset.sum_lt_sum_of_nonempty hI (fun i _ ↦ (hcomp i).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum; rwa [inv_mul_lt_iff₀ hc]

private noncomputable def witnessNextTheta (b : Bool) (st : ℝ × ℝ × ℝ) : ℝ :=
  let g : ℝ := if b then (1 + st.1 ^ 2)⁻¹ else 0
  nextTheta witnessAlg.η st.2.2 (subsampleObj witnessAlg.φ Finset.univ st.1)
    (linearModel (subsampleObj witnessAlg.φ Finset.univ st.1) g (trStep st.2.1 g))
    (witnessAlg.h 2) (witnessAlg.h 2)

private noncomputable def witnessStepCond (b : Bool) (st : ℝ × ℝ × ℝ) : Prop :=
  let g : ℝ := if b then (1 + st.1 ^ 2)⁻¹ else 0; let θ' := witnessNextTheta b st
  witnessAlg.η * predRed witnessAlg.φ witnessAlg.h st.1 Finset.univ Finset.univ 2 g st.2.1 θ' ≤
    aredRed witnessAlg.φ witnessAlg.h st.1 (st.1 + trStep st.2.1 g) Finset.univ Finset.univ θ' ∧
    witnessAlg.η₂ * st.2.1 ≤ ‖g‖

private noncomputable def witnessStepState (b : Bool) (st : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let _ := Classical.propDecidable (witnessStepCond b st)
  let g : ℝ := if b then (1 + st.1 ^ 2)⁻¹ else 0
  if witnessStepCond b st then (st.1 + trStep st.2.1 g,
    nextRadiusSucc witnessAlg.ΔMax witnessAlg.γ st.2.1, witnessNextTheta b st)
  else (st.1, st.2.1 / witnessAlg.γ, witnessNextTheta b st)

private noncomputable def witnessStateSeq (ω : ℕ → Bool) : ℕ → ℝ × ℝ × ℝ
  | 0 => (witnessAlg.x₀, witnessAlg.Δ₀, witnessAlg.θ₀)
  | k + 1 => witnessStepState (ω k) (witnessStateSeq ω k)

private noncomputable def witnessTraj (ω : ℕ → Bool) : SIRTRTrajectory ℝ 2 where
  x := fun k ↦ (witnessStateSeq ω k).1
  sample := fun _ ↦ Finset.univ; nTilde := fun _ ↦ 2; trialSample := fun _ ↦ Finset.univ
  gradSample := fun k ↦ if ω k then Finset.univ else {0}
  grad := fun k ↦ if ω k then (1 + (witnessStateSeq ω k).1 ^ 2)⁻¹ else 0
  radius := fun k ↦ (witnessStateSeq ω k).2.1; theta := fun k ↦ (witnessStateSeq ω k).2.2
  succ := fun k ↦ let _ := Classical.propDecidable (witnessStepCond (ω k) (witnessStateSeq ω k))
    if witnessStepCond (ω k) (witnessStateSeq ω k) then true else false

private lemma isSIRTRTrajectory_witnessTraj (ω : ℕ → Bool) :
    IsSIRTRTrajectory witnessAlg (witnessTraj ω) := by
  classical
  rw [isSIRTRTrajectory_def]; have h2 : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  refine ⟨rfl, rfl, rfl, rfl, fun k _ ↦ ⟨by simp [witnessTraj, h2], le_rfl,
      by simp [witnessTraj, witnessAlg, stdInfeas_apply]⟩, fun _ _ ↦ rfl,
    fun k ↦ ⟨Finset.univ_nonempty, fun _ ↦ by simp [witnessTraj, h2],
      fun hlt ↦ absurd (h2 ▸ hlt) (lt_irrefl 2)⟩, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · cases hk : ω k <;> simp only [witnessTraj, hk, Bool.false_eq_true, ↓reduceIte,
      Finset.singleton_nonempty, Finset.univ_nonempty, true_and]
    · rw [show subsampleObj witnessAlg.φ ({0} : Finset (Fin 2)) = Function.const ℝ (0 : ℝ) by
        ext y; simp [subsampleObj_apply, witnessAlg], gradient_const]
    · rw [← fullObj_eq_subsampleObj_univ, witnessAlg_gradient_fullObj]
  · change (witnessStepState (ω k) (witnessStateSeq ω k)).2.2 = _
    dsimp only [witnessStepState]; split_ifs <;> rfl
  · have hsucc : (witnessTraj ω).succ k = true ↔ witnessStepCond (ω k) (witnessStateSeq ω k) := by
      dsimp only [witnessTraj]; simp
    have hth : (witnessTraj ω).theta (k + 1) = witnessNextTheta (ω k) (witnessStateSeq ω k) := by
      change (witnessStepState (ω k) (witnessStateSeq ω k)).2.2 = _
      dsimp only [witnessStepState]; split_ifs <;> rfl
    refine ⟨(by rw [hsucc, hth]; rfl), fun hs ↦ ?_, fun hu ↦ ?_⟩
    · have hc := hsucc.1 hs; refine ⟨?_, rfl, ?_⟩ <;>
        (dsimp only [witnessTraj, witnessStateSeq, witnessStepState]
         rw [ite_eq_left_iff.2 fun h ↦ absurd hc h])
    · have hnc : ¬ witnessStepCond (ω k) (witnessStateSeq ω k) :=
        fun hc ↦ absurd (hsucc.2 hc) (by rw [hu]; decide)
      refine ⟨?_, rfl, ?_⟩ <;>
        (dsimp only [witnessTraj, witnessStateSeq, witnessStepState]
         rw [ite_eq_right_iff.2 fun h ↦ absurd h hnc])

private lemma witnessStateSeq_prefix {k : ℕ} {ω₁ ω₂ : ℕ → Bool}
    (h : ∀ j < k, ω₁ j = ω₂ j) : witnessStateSeq ω₁ k = witnessStateSeq ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [witnessStateSeq, witnessStateSeq, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
      h k (Nat.lt_succ_self k)]

private lemma witnessTraj_hasBoundedGradNorm (ω : ℕ → Bool) :
    HasBoundedGradNorm (witnessTraj ω) 1 := ⟨zero_lt_one, fun k ↦ by
  change ‖if ω k then (1 + (witnessStateSeq ω k).1 ^ 2)⁻¹ else (0 : ℝ)‖ ≤ 1; split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (witnessStateSeq ω k).1])
  · simp⟩

private lemma witnessTraj_accurateGradEst2 (ω : ℕ → Bool) (k : ℕ) :
    accurateGradEst2 witnessAlg (witnessTraj ω) 1 k := by
  rw [accurateGradEst2_def, show (witnessTraj ω).trialSample k = Finset.univ from rfl,
    ← fullObj_eq_subsampleObj_univ, sub_self, norm_zero, one_mul]
  exact ((isSIRTRTrajectory_witnessTraj ω).radius_pos witnessAlg_wellPosed k).le

private lemma witnessTraj_accurateGradEst1_of_true {ω : ℕ → Bool} {k : ℕ} (hk : ω k = true) :
    accurateGradEst1 witnessAlg (witnessTraj ω) 1 k := by
  rw [accurateGradEst1_def, show (witnessTraj ω).grad k =
      gradient (fullObj witnessAlg.φ) ((witnessTraj ω).x k) by
    change (if ω k then (1 + (witnessStateSeq ω k).1 ^ 2)⁻¹ else 0) = _
    rw [hk, witnessAlg_gradient_fullObj]; rfl, sub_self, norm_zero, one_mul]
  exact ((isSIRTRTrajectory_witnessTraj ω).radius_pos witnessAlg_wellPosed k).le

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness for `Lemma 3.12` and
`Theorem 3.13` (`arXiv:2107.03129v3`), constructed on `E = ℝ`, `N = 2` with
`φ = ![fun _ ↦ 0, fun x ↦ 2 * arctan x]`, `π₁ = π₂ = 4 / 5`, `p = 16 / 25 ∈ (1 / 2, 1)` on the
i.i.d. Bernoulli(`4 / 5`) infinite product space `(ℕ → Bool, witnessCoinPi (4 / 5))`. -/
theorem teo_E_standing_nonvacuous :
    ∃ (alg : SIRTRAlgorithm ℝ 2) (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (tr : (ℕ → Bool) → SIRTRTrajectory ℝ 2) (Ω_dom : Set ℝ)
      (fLow fUp hHigh gMax v Sigma ε ν π₁ π₂ : ℝ) (L_comp : Fin 2 → ℝ) (jMax : ℤ)
      (ξ : ℝ) (jε : ℤ),
      IsProbabilityMeasure μ ∧ alg.WellPosed ∧ (∀ ω, IsSIRTRTrajectory alg (tr ω)) ∧
      (∀ ω, HasSubsampledBounded alg.φ (tr ω).x Ω_dom fLow fUp) ∧
      (∀ M, 0 < M → M ≤ 2 → alg.h M ≤ hHigh) ∧ HasComponentLipschitzGrad alg.φ L_comp ∧
      (∀ ω, HasBoundedGradNorm (tr ω) gMax) ∧ (∀ ω k, 0 ≤ subsampleObj alg.φ ((tr ω).sample k)
        ((tr ω).x k) - alg.h ((tr ω).sample k).card + Sigma) ∧
      v ∈ Set.Ioo (lyapunovMinWeight alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
        (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))) 1 ∧
      0 < ε ∧ 0 < ν ∧ alg.ΔMax = alg.γ ^ jMax * alg.Δ₀ ∧ 0 ≤ jMax ∧
      deltaDagger ε ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow
        hHigh (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
        alg.η (halfMaxLip L_comp) < alg.Δ₀ ∧
      xiMin ν alg.η₂ (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh
        (kappaPhi fLow fUp)) alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
        alg.η (halfMaxLip L_comp) ≤ ξ ∧ jε ≤ 0 ∧ ε / ξ = alg.γ ^ jε * alg.Δ₀ ∧
      (∀ k, Measurable[ℱ k] (fun ω ↦ (tr ω).x k)) ∧
      (∀ k, Measurable[ℱ k] (fun ω ↦ (tr ω).radius k)) ∧
      (∀ k, Measurable[ℱ k] (fun ω ↦ lyapunovFun alg (tr ω) v Sigma k)) ∧
      (∀ k, MeasurableSet {ω | accurateGradEst1 alg (tr ω) ν k}) ∧
      (∀ k, MeasurableSet {ω | accurateGradEst2 alg (tr ω) ν k}) ∧
      π₁ ∈ Set.Ioc (0 : ℝ) 1 ∧ π₂ ∈ Set.Ioc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) < π₁ * π₂ ∧
      (∀ k, (fun _ : ℕ → Bool ↦ π₁) ≤ᵐ[μ] μ[indG1 alg tr ν k | ℱ k]) ∧
      (∀ k, (fun _ : ℕ → Bool ↦ π₂) ≤ᵐ[μ] μ[indG2 alg tr ν k | ℱ k]) ∧
      (∀ k, μ[({ω | isTrueIter alg (tr ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
        μ[indG1 alg tr ν k | ℱ k] * μ[indG2 alg tr ν k | ℱ k]) ∧
      (∀ ω, (0 : ℕ∞) < hittingTime alg tr ε ω) ∧
      ∫ ω, ((hittingTime alg tr ε ω).toNat : ℝ) ∂μ ≤ (π₁ * π₂) / (2 * (π₁ * π₂) - 1) *
        (initialLyapunov alg v Sigma * ξ ^ 2 / (lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow
          alg.ΔMax (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) * ε ^ 2)) +
            1 := by
  let μ := witnessCoinPi (4 / 5); let hHigh := witnessAlg.h 1; let fLow : ℝ := -4
  let fUp : ℝ := 4; let gMax : ℝ := 1; let ε : ℝ := 1 / 4; let ν : ℝ := 1; let π₁ : ℝ := 4 / 5
  let π₂ : ℝ := 4 / 5; let L_comp : Fin 2 → ℝ := ![0, 2]; let Sigma := kappaPhi fLow fUp + hHigh
  let θL := thetaLow witnessAlg.θ₀ witnessAlg.η witnessAlg.r witnessAlg.hLow hHigh
    (kappaPhi fLow fUp)
  let v := lyapunovWeight witnessAlg.γ witnessAlg.η witnessAlg.η₂ witnessAlg.r witnessAlg.hLow
    witnessAlg.ΔMax θL (1 / 2)
  have hprob := isProbabilityMeasure_witnessCoinPi (p := 4 / 5) (by norm_num) (by norm_num)
  have hw := witnessAlg_wellPosed; have htr := isSIRTRTrajectory_witnessTraj
  have hc := witnessAlg_componentLipschitzGrad; have hg := witnessTraj_hasBoundedGradNorm
  have hb (ω : ℕ → Bool) := witnessAlg_subsampledBounded (witnessTraj ω).x
  have hhHigh (M : ℕ) (h0 : 0 < M) (h2 : M ≤ 2) := hw.h_measure.le_h_one h0 h2
  have hSigma (ω : ℕ → Bool) (k : ℕ) : 0 ≤ subsampleObj witnessAlg.φ ((witnessTraj ω).sample k)
      ((witnessTraj ω).x k) - witnessAlg.h ((witnessTraj ω).sample k).card + Sigma :=
    lyapunovShift_nonneg hw (htr ω) (hb ω) k (Set.mem_univ _)
  have hθL_pos : 0 < θL := thetaLow_pos hw.θ₀_pos hw.η_lt_one hw.r_lt_one hw.hLow_pos
    hw.h_measure.h_one_pos (kappaPhi_nonneg fLow fUp)
  have hv : v ∈ Set.Ioo (lyapunovMinWeight witnessAlg.γ witnessAlg.η witnessAlg.η₂ witnessAlg.r
      witnessAlg.hLow witnessAlg.ΔMax θL) 1 := lyapunovWeight_mem_Ioo hw.one_lt_γ hw.η_pos
    hw.η₂_pos hw.r_lt_one hw.hLow_pos hw.ΔMax_pos hθL_pos (by norm_num) (by norm_num)
  have hMax : witnessAlg.ΔMax = witnessAlg.γ ^ (1 : ℤ) * witnessAlg.Δ₀ := by simp [witnessAlg]
  have hδ_lt : deltaDagger ε ν witnessAlg.η₂ (eta3 witnessAlg.ΔMax gMax witnessAlg.θ₀ θL
      witnessAlg.η witnessAlg.r witnessAlg.hLow witnessAlg.μ ν (halfMaxLip L_comp))
      witnessAlg.η (halfMaxLip L_comp) < witnessAlg.Δ₀ :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num [ε, ν, witnessAlg])
  obtain ⟨ξ, jε, hξ, hjε, hδε_grid⟩ :=
    exists_xi_of_deltaDagger (μ := μ) hw hc hg (by norm_num) (by norm_num) hδ_lt
  have hx_ad (k : ℕ) : Measurable[witnessFiltration k] (fun ω ↦ (witnessTraj ω).x k) :=
    measurable_of_prefix_determined fun _ _ h ↦ by simp [witnessTraj, witnessStateSeq_prefix h]
  have hΔ_ad (k : ℕ) : Measurable[witnessFiltration k] (fun ω ↦ (witnessTraj ω).radius k) :=
    measurable_of_prefix_determined fun _ _ h ↦ by simp [witnessTraj, witnessStateSeq_prefix h]
  have hΦ_ad (k : ℕ) : Measurable[witnessFiltration k] (fun ω ↦ lyapunovFun witnessAlg
      (witnessTraj ω) v Sigma k) := measurable_of_prefix_determined fun _ _ h ↦ by
    simp [lyapunovFun_def, meritFun_apply, witnessTraj, witnessStateSeq_prefix h]
  have hG1_m (k : ℕ) : MeasurableSet {ω | accurateGradEst1 witnessAlg (witnessTraj ω) ν k} := by
    classical
    let ind (ω) : Bool := if accurateGradEst1 witnessAlg (witnessTraj ω) ν k then true else false
    have hind : Measurable[witnessFiltration (k + 1)] ind :=
      measurable_of_prefix_determined fun ω₁ ω₂ h ↦ by
        have hacc : accurateGradEst1 witnessAlg (witnessTraj ω₁) ν k ↔
            accurateGradEst1 witnessAlg (witnessTraj ω₂) ν k := by simp only [accurateGradEst1_def,
          witnessTraj, witnessStateSeq_prefix fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (by omega)]
        simp only [ind, hacc]
    rw [show {ω | accurateGradEst1 witnessAlg (witnessTraj ω) ν k} =
      ind ⁻¹' {true} by ext; simp [ind]]
    exact (measurableSet_singleton true).preimage (hind.mono (witnessFiltration.le _) le_rfl)
  have hG2_m (k : ℕ) : MeasurableSet {ω | accurateGradEst2 witnessAlg (witnessTraj ω) ν k} :=
    (show {ω | accurateGradEst2 witnessAlg (witnessTraj ω) ν k} = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ witnessTraj_accurateGradEst2 ω k) ▸ MeasurableSet.univ
  have hindG2_one (k : ℕ) : indG2 witnessAlg witnessTraj ν k = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
    rw [indG2_apply, Set.indicator_of_mem (witnessTraj_accurateGradEst2 ω k)]
  have hP1 (k : ℕ) : (fun _ : ℕ → Bool ↦ π₁) ≤ᵐ[μ]
      μ[indG1 witnessAlg witnessTraj ν k | witnessFiltration k] := by
    refine (witness_condExp_eval_true (p := 4 / 5) (by norm_num) (by norm_num) k).symm.le.trans
      (condExp_mono (integrable_indicator_one μ ((measurableSet_singleton true).preimage
        (measurable_pi_apply k))) (integrable_indicator_one μ (hG1_m k))
        (Eventually.of_forall fun ω ↦ ?_))
    by_cases hk : ω k = true
    · rw [Set.indicator_of_mem (show ω ∈ {ω' : ℕ → Bool | ω' k = true} from hk), indG1_apply,
        Set.indicator_of_mem (witnessTraj_accurateGradEst1_of_true hk)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' : ℕ → Bool | ω' k = true} from hk)]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hP2 (k : ℕ) : (fun _ : ℕ → Bool ↦ π₂) ≤ᵐ[μ]
      μ[indG2 witnessAlg witnessTraj ν k | witnessFiltration k] := by
    rw [hindG2_one k, condExp_const (μ := μ) (witnessFiltration.le k) (1 : ℝ)]
    exact Eventually.of_forall fun _ ↦ by norm_num [π₂]
  have hIndep (k : ℕ) : μ[({ω | isTrueIter witnessAlg (witnessTraj ω) ν k}).indicator
      (fun _ ↦ (1 : ℝ)) | witnessFiltration k] =ᵐ[μ] μ[indG1 witnessAlg witnessTraj ν k |
      witnessFiltration k] * μ[indG2 witnessAlg witnessTraj ν k | witnessFiltration k] := by
    have hset : ({ω | isTrueIter witnessAlg (witnessTraj ω) ν k}).indicator (fun _ ↦ (1 : ℝ)) =
        indG1 witnessAlg witnessTraj ν k := by
      ext ω; rw [indG1_apply]; congr 1; ext ω'
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, witnessTraj_accurateGradEst2 ω' k⟩⟩
    rw [hset, hindG2_one k, condExp_const (μ := μ) (witnessFiltration.le k) (1 : ℝ)]
    exact Eventually.of_forall fun ω ↦ by simp
  have hhit_pos (ω : ℕ → Bool) : (0 : ℕ∞) < hittingTime witnessAlg witnessTraj ε ω := by
    change ((0 : ℕ) : ℕ∞) < hittingTime witnessAlg witnessTraj ε ω; rw [hittingTime_gt_iff]
    intro j hj; obtain rfl := Nat.le_zero.1 hj; rw [(htr ω).x_zero]
    change ε < ‖gradient (fullObj witnessAlg.φ) 0‖; rw [witnessAlg_gradient_fullObj]; norm_num [ε]
  exact ⟨witnessAlg, μ, witnessFiltration, witnessTraj, Set.univ, fLow, fUp, hHigh, gMax, v,
    Sigma, ε, ν, π₁, π₂, L_comp, 1, ξ, jε, hprob, hw, htr, hb, hhHigh, hc, hg, hSigma, hv,
    by norm_num, by norm_num, hMax, by omega, hδ_lt, hξ, hjε.le, hδε_grid, hx_ad, hΔ_ad, hΦ_ad,
    hG1_m, hG2_m, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num [π₁, π₂],
    hP1, hP2, hIndep, hhit_pos, teo_E (μ := μ) (ℱ := witnessFiltration) hw htr hb hhHigh hc hg
      hSigma hv (by norm_num) (by norm_num) hMax (by omega) hξ hjε.le hδε_grid hx_ad hΔ_ad hΦ_ad
      hG1_m hG2_m ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num [π₁, π₂])
      hP1 hP2 hIndep⟩

end NonvacuityWitness

/-- Counterexample witness at `0` for `Lemma 3.12(iii)` (`SIRTR_arxiv_v3.tex:1034, 1061`):
`ℓ(Δ) = Δ^2` satisfies `ℓ(0) = 0`, so `ℓ` maps `[0, ∞)` into `[0, ∞)` rather than `(0, ∞)`. -/
theorem ell_sq_at_zero_counterexample :
    (fun d : ℝ ↦ d ^ 2) 0 = 0 ∧ ¬ (∀ d ∈ Set.Ici (0 : ℝ), 0 < (fun d : ℝ ↦ d ^ 2) d) := by
  refine ⟨by norm_num, ?_⟩
  intro h
  have h0 := h 0 le_rfl
  norm_num at h0

end

end Papers.arxiv_2107_03129
