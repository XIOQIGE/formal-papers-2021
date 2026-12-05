module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
public import PaperLib.Probability.MarkovChain.MixingMcDiarmid

/-!
# Policy Evaluation and Occupancy-to-Policy Gap Bounds

Formalization of policy performance-difference identities, occupancy-to-policy duality-gap bounds,
and Monte Carlo policy evaluation sample complexity via burn-in and Markov McDiarmid concentration.

## Main declarations

* `Papers.arxiv_2110_12929.policyAverageCost_eq_stationary_sum`,
  `Papers.arxiv_2110_12929.lam_sub_policyAverageCost_eq`: average-reward Bellman identity.
* `Papers.arxiv_2110_12929.occupancyPolicy`,
  `Papers.arxiv_2110_12929.avgOccupancyPolicy`,
  `Papers.arxiv_2110_12929.isStochasticMatrix_occupancyPolicy`,
  `Papers.arxiv_2110_12929.isStochasticMatrix_avgOccupancyPolicy`,
  `Papers.arxiv_2110_12929.avg_reward_sub_policyAverageCost_le_tau_mul`:
  occupancy-to-policy duality-gap bound.
* `Papers.arxiv_2110_12929.evalTransitionMatrix`,
  `Papers.arxiv_2110_12929.isStochasticMatrix_evalTransitionMatrix`,
  `Papers.arxiv_2110_12929.evalStationaryDist`,
  `Papers.arxiv_2110_12929.isProbDist_evalStationaryDist`,
  `Papers.arxiv_2110_12929.isStationaryMeasure_evalStationaryDist`,
  `Papers.arxiv_2110_12929.evalTransitionMatrix_pow_apply`,
  `Papers.arxiv_2110_12929.tvDistVec_evalTransitionMatrix_pow_succ`,
  `Papers.arxiv_2110_12929.mixingDist_evalTransitionMatrix_le`: augmented state-action-next
  transition chain and exact mixing-time transfer.
* `Papers.arxiv_2110_12929.evalInitDist`,
  `Papers.arxiv_2110_12929.evalInitMeasure`,
  `Papers.arxiv_2110_12929.evalKernel`,
  `Papers.arxiv_2110_12929.policyEvalLaw`,
  `Papers.arxiv_2110_12929.evalEstimator`,
  `Papers.arxiv_2110_12929.abs_integral_evalEstimator_sub_policyAverageCost_le`,
  `Papers.arxiv_2110_12929.markovChainLaw_map_shift`,
  `Papers.arxiv_2110_12929.burnInSteps`,
  `Papers.arxiv_2110_12929.evalSampleCount`,
  `Papers.arxiv_2110_12929.burnInSteps_add_evalSampleCount_le`,
  `Papers.arxiv_2110_12929.evalPolicy_sample_complexity`: explicit burn-in + McDiarmid
  Monte Carlo policy evaluation algorithm and sample complexity bound.

## Source correspondence

Corresponds to `arXiv:2110.12929` (`arXiv:2110.12929`, CC0 1.0 public domain):
* `appendix.tex` (``): `policyAverageCost_eq_stationary_sum`,
  `lam_sub_policyAverageCost_eq`.
* `appendix.tex` (`` / `conv_analysis.tex` ``):
  `avg_reward_sub_policyAverageCost_le_tau_mul`.
* `conv_analysis.tex` (``), `appendix.tex` (``):
  `evalTransitionMatrix`, `evalStationaryDist`, `mixingDist_evalTransitionMatrix_le`,
  `policyEvalLaw`, `evalEstimator`, `burnInSteps`, `evalSampleCount`,
  `evalPolicy_sample_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2110_12929

/-! ### 1. Wang (2020) Lemma A.7 -/

section PolicyAvgReward

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Bellman identity expressing `policyAverageCost r hPπ` in terms of an arbitrary potential `v`.
-/
theorem policyAverageCost_eq_stationary_sum {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (hπ : ∀ s, ∑ a, π s a = 1)
    (v : S → ℝ) :
    policyAverageCost r hPπ =
      ∑ s, policyStationary hPπ s * ∑ a, π s a * (∑ s', P s a s' * v s' - v s + r s a) := by
  have hsub := policyAverageCost_sub_eq_stationary_dotProduct r hPπ 0 v
  simp only [sub_zero, zero_smul, zero_add, dotProduct, Pi.sub_apply, Pi.add_apply] at hsub
  rw [hsub]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (policyStationary hPπ s * ·) ?_
  have hr : ∑ a, π s a * r s a = mdpPolicyCost r π s := by
    rw [mdpPolicyCost_apply]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hP : ∑ a, π s a * ∑ s', P s a s' * v s' = (mdpPolicyTransitionMatrix P π *ᵥ v) s := by
    simp only [mdpPolicyTransitionMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hv : ∑ a, π s a * v s = v s := by rw [← Finset.sum_mul, hπ s, one_mul]
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hr, hP, hv]; ring

/-- Average-reward performance difference relative to any scalar `lam` and potential `v`. -/
theorem lam_sub_policyAverageCost_eq {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (hπ : ∀ s, ∑ a, π s a = 1)
    (lam : ℝ) (v : S → ℝ) :
    lam - policyAverageCost r hPπ =
      ∑ s, policyStationary hPπ s *
        ∑ a, π s a * (lam + (v s - ∑ s', P s a s' * v s') - r s a) := by
  have hsum := policyAverageCost_eq_stationary_sum r hPπ hπ v
  have h1 : ∑ s, policyStationary hPπ s * ∑ a, π s a * lam = lam := by
    simp_rw [← Finset.sum_mul, hπ, one_mul, ← Finset.sum_mul,
      (isProbDist_policyStationary hPπ).sum_eq_one, one_mul]
  calc lam - policyAverageCost r hPπ
      = (∑ s, policyStationary hPπ s * ∑ a, π s a * lam) -
          (∑ s, policyStationary hPπ s * ∑ a, π s a * (∑ s', P s a s' * v s' - v s + r s a)) := by
        rw [h1, hsum]
    _ = ∑ s, policyStationary hPπ s *
          ∑ a, π s a * (lam + (v s - ∑ s', P s a s' * v s') - r s a) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg (policyStationary hPπ s * ·) (Finset.sum_congr rfl fun a _ ↦ by ring)

end PolicyAvgReward

/-! ### 2. Occupancy-to-Policy Gap Bound -/

section OccupancyGapDef

variable {S A : Type*} [Fintype A]

/-- Stationary policy induced by normalizing a state-action occupancy measure `μ`. -/
noncomputable def occupancyPolicy (μ : S × A → ℝ) : Matrix S A ℝ :=
  Matrix.of fun s a ↦ μ (s, a) / ∑ a', μ (s, a')

/-- Definitional equality for `Papers.arxiv_2110_12929.occupancyPolicy`. -/
lemma occupancyPolicy_def (μ : S × A → ℝ) :
    occupancyPolicy μ = Matrix.of fun s a ↦ μ (s, a) / ∑ a', μ (s, a') := rfl

/-- Pointwise evaluation of `Papers.arxiv_2110_12929.occupancyPolicy`. -/
@[simp, grind =]
lemma occupancyPolicy_apply (μ : S × A → ℝ) (s : S) (a : A) :
    occupancyPolicy μ s a = μ (s, a) / ∑ a', μ (s, a') := rfl

/-- Time-averaged normalized policy associated with a sequence of occupancy measures `μSeq`. -/
noncomputable def avgOccupancyPolicy {T : ℕ} (μSeq : Fin T → S × A → ℝ) : Matrix S A ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin T, occupancyPolicy (μSeq t)

/-- Definitional equality for `Papers.arxiv_2110_12929.avgOccupancyPolicy`. -/
lemma avgOccupancyPolicy_def {T : ℕ} (μSeq : Fin T → S × A → ℝ) :
    avgOccupancyPolicy μSeq = (T : ℝ)⁻¹ • ∑ t : Fin T, occupancyPolicy (μSeq t) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2110_12929.avgOccupancyPolicy`. -/
@[simp, grind =]
lemma avgOccupancyPolicy_apply {T : ℕ} (μSeq : Fin T → S × A → ℝ) (s : S) (a : A) :
    avgOccupancyPolicy μSeq s a = (T : ℝ)⁻¹ * ∑ t : Fin T, occupancyPolicy (μSeq t) s a := by
  simp only [avgOccupancyPolicy_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]

/-- Normalization of any nonnegative occupancy measure with positive state marginals yields a
row-stochastic policy matrix. -/
theorem isStochasticMatrix_occupancyPolicy {μ : S × A → ℝ} (hμ_nn : ∀ p, 0 ≤ μ p)
    (hμ_pos : ∀ s, 0 < ∑ a, μ (s, a)) : IsStochasticMatrix (occupancyPolicy μ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ div_nonneg (hμ_nn (s, a)) (hμ_pos s).le, fun s ↦ ?_⟩
  simp only [occupancyPolicy_apply, ← Finset.sum_div]; exact div_self (hμ_pos s).ne'

/-- Time-averaging the normalized policies of a nonempty sequence of valid occupancy measures
yields a row-stochastic policy matrix. -/
theorem isStochasticMatrix_avgOccupancyPolicy {T : ℕ} (hT : 0 < T)
    {μSeq : Fin T → S × A → ℝ} (hμ_nn : ∀ t p, 0 ≤ μSeq t p)
    (hμ_pos : ∀ t s, 0 < ∑ a, μSeq t (s, a)) :
    IsStochasticMatrix (avgOccupancyPolicy μSeq) := by
  rw [isStochasticMatrix_iff]
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [avgOccupancyPolicy_apply]
    exact mul_nonneg (inv_nonneg.mpr hTpos.le) (Finset.sum_nonneg fun t _ ↦
      (isStochasticMatrix_occupancyPolicy (hμ_nn t) (hμ_pos t)).nonneg s a)
  · simp_rw [avgOccupancyPolicy_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum1 (t : Fin T) : ∑ a, occupancyPolicy (μSeq t) s a = 1 :=
      (isStochasticMatrix_occupancyPolicy (hμ_nn t) (hμ_pos t)).row_sum s
    simp_rw [hsum1]; simp [hTpos.ne']

end OccupancyGapDef

section OccupancyGap

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Deterministic occupancy-to-policy duality-gap bound under ergodic stationary bounds and
dual feasibility. -/
theorem avg_reward_sub_policyAverageCost_le_tau_mul {P : S → A → S → ℝ} (r : S → A → ℝ)
    {T : ℕ} (hT : 0 < T) {μSeq : Fin T → S × A → ℝ} (hμ_nn : ∀ t p, 0 ≤ μSeq t p)
    (hμ_sum : ∀ t, ∑ p, μSeq t p = 1) {τ : ℝ} (hτ : 1 < τ)
    (hμ_lb : ∀ t s, (Real.sqrt τ * (Fintype.card S : ℝ))⁻¹ ≤ ∑ a, μSeq t (s, a))
    (hPπhat : (mdpPolicyTransitionMatrix P (avgOccupancyPolicy μSeq)).IsUnichain)
    (hπ_ub : ∀ s, policyStationary hPπhat s ≤ Real.sqrt τ / (Fintype.card S : ℝ))
    {lam : ℝ} {v : S → ℝ}
    (hDual : ∀ s a, 0 ≤ lam + (v s - ∑ s', P s a s' * v s') - r s a) :
    lam - policyAverageCost r hPπhat ≤
      τ * ((T : ℝ)⁻¹ * ∑ t : Fin T,
        (∑ s, ∑ a, μSeq t (s, a) * (v s - ∑ s', P s a s' * v s' - r s a)) + lam) := by
  have hne : Nonempty S := hPπhat.nonempty
  have hcard : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hsqrt : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hχ_pos (t : Fin T) (s : S) : 0 < ∑ a, μSeq t (s, a) :=
    lt_of_lt_of_le (inv_pos.mpr (mul_pos hsqrt hcard)) (hμ_lb t s)
  have hπhat_stoch := isStochasticMatrix_avgOccupancyPolicy hT hμ_nn hχ_pos
  let Δ : S → A → ℝ := fun s a ↦ lam + (v s - ∑ s', P s a s' * v s') - r s a
  have hstat_le (t : Fin T) (s : S) : policyStationary hPπhat s ≤ τ * ∑ a, μSeq t (s, a) := by
    have hsq : τ * (Real.sqrt τ * (Fintype.card S : ℝ))⁻¹ =
        Real.sqrt τ / (Fintype.card S : ℝ) := by
      field_simp [hsqrt.ne', hcard.ne']; rw [Real.sq_sqrt hτ0.le]
    exact (hπ_ub s).trans (hsq ▸ mul_le_mul_of_nonneg_left (hμ_lb t s) hτ0.le)
  have hterm_le (t : Fin T) (s : S) :
      policyStationary hPπhat s * ∑ a, occupancyPolicy (μSeq t) s a * Δ s a ≤
        τ * ∑ a, μSeq t (s, a) * Δ s a := by
    have hsum_nn : 0 ≤ ∑ a, occupancyPolicy (μSeq t) s a * Δ s a :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg
        ((isStochasticMatrix_occupancyPolicy (hμ_nn t) (hχ_pos t)).nonneg s a) (hDual s a)
    calc policyStationary hPπhat s * ∑ a, occupancyPolicy (μSeq t) s a * Δ s a
        ≤ (τ * ∑ a', μSeq t (s, a')) * ∑ a, occupancyPolicy (μSeq t) s a * Δ s a :=
          mul_le_mul_of_nonneg_right (hstat_le t s) hsum_nn
      _ = τ * ∑ a, (∑ a', μSeq t (s, a')) * (occupancyPolicy (μSeq t) s a * Δ s a) := by
          rw [mul_assoc, Finset.mul_sum]
      _ = τ * ∑ a, μSeq t (s, a) * Δ s a := by
          refine congrArg (τ * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
          rw [occupancyPolicy_apply, ← mul_assoc, mul_div_cancel₀ _ (hχ_pos t s).ne']
  have hrep : lam - policyAverageCost r hPπhat =
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s, policyStationary hPπhat s *
        ∑ a, occupancyPolicy (μSeq t) s a * Δ s a := by
    rw [lam_sub_policyAverageCost_eq r hPπhat hπhat_stoch.row_sum lam v]
    have hrow (s : S) : ∑ a, avgOccupancyPolicy μSeq s a * Δ s a =
        (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ a, occupancyPolicy (μSeq t) s a * Δ s a := by
      have hsum1 : ∑ a, avgOccupancyPolicy μSeq s a * Δ s a =
          ∑ a, ∑ t : Fin T, (T : ℝ)⁻¹ * (occupancyPolicy (μSeq t) s a * Δ s a) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [avgOccupancyPolicy_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [hsum1, Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum ..).symm
    calc ∑ s, policyStationary hPπhat s * ∑ a, avgOccupancyPolicy μSeq s a * Δ s a
        = ∑ s, ∑ t : Fin T, (T : ℝ)⁻¹ * (policyStationary hPπhat s *
            ∑ a, occupancyPolicy (μSeq t) s a * Δ s a) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [hrow s, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ t : Fin T, ∑ s, (T : ℝ)⁻¹ * (policyStationary hPπhat s *
            ∑ a, occupancyPolicy (μSeq t) s a * Δ s a) := by rw [Finset.sum_comm]
      _ = (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s, policyStationary hPπhat s *
            ∑ a, occupancyPolicy (μSeq t) s a * Δ s a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum ..).symm
  have hμ_split (t : Fin T) :
      ∑ s, ∑ a, μSeq t (s, a) * Δ s a =
        (∑ s, ∑ a, μSeq t (s, a) * (v s - ∑ s', P s a s' * v s' - r s a)) + lam := by
    have hlam : ∑ s, ∑ a, μSeq t (s, a) * lam = lam := by
      simp_rw [← Finset.sum_mul]; rw [← Fintype.sum_prod_type', hμ_sum t, one_mul]
    rw [← hlam, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [Δ]; ring
  calc lam - policyAverageCost r hPπhat
      = (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s, policyStationary hPπhat s *
          ∑ a, occupancyPolicy (μSeq t) s a * Δ s a := hrep
    _ ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s, τ * ∑ a, μSeq t (s, a) * Δ s a :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
          Finset.sum_le_sum fun s _ ↦ hterm_le t s) (inv_nonneg.mpr hTpos.le)
    _ = τ * ((T : ℝ)⁻¹ * ∑ t : Fin T,
          ((∑ s, ∑ a, μSeq t (s, a) * (v s - ∑ s', P s a s' * v s' - r s a)) + lam)) := by
        simp_rw [← Finset.mul_sum, hμ_split]; ring
    _ = τ * ((T : ℝ)⁻¹ * ∑ t : Fin T,
          (∑ s, ∑ a, μSeq t (s, a) * (v s - ∑ s', P s a s' * v s' - r s a)) + lam) := by
        congr 1; rw [Finset.sum_add_distrib, _root_.mul_add]; simp [hTpos.ne']

end OccupancyGap

/-! ### 3. Policy Evaluation via Burn-In and Markov McDiarmid -/

section EvalMatrixDef

variable {S A : Type*} [DecidableEq S]

/-- Transition matrix of the augmented `(state, action, nextState)` Markov chain induced by MDP
transition kernel `P` and stationary policy `π`. -/
def evalTransitionMatrix (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    Matrix (S × A × S) (S × A × S) ℝ :=
  Matrix.of fun u v ↦ if v.1 = u.2.2 then π v.1 v.2.1 * P v.1 v.2.1 v.2.2 else 0

/-- Definitional equality for `Papers.arxiv_2110_12929.evalTransitionMatrix`. -/
lemma evalTransitionMatrix_def (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    evalTransitionMatrix P π =
      Matrix.of fun u v ↦ if v.1 = u.2.2 then π v.1 v.2.1 * P v.1 v.2.1 v.2.2 else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2110_12929.evalTransitionMatrix`. -/
@[simp, grind =]
lemma evalTransitionMatrix_apply (P : S → A → S → ℝ) (π : Matrix S A ℝ) (u v : S × A × S) :
    evalTransitionMatrix P π u v = if v.1 = u.2.2 then π v.1 v.2.1 * P v.1 v.2.1 v.2.2 else 0 :=
  rfl

end EvalMatrixDef

section EvalChain

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

omit [DecidableEq S] in
private lemma sum_mul_policy_kernel {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (g : S → ℝ) :
    ∑ s : S, ∑ a : A, ∑ s' : S, g s * π s a * P s a s' = ∑ s : S, g s := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  calc ∑ a : A, ∑ s' : S, g s * π s a * P s a s'
      = g s * ∑ a : A, π s a * ∑ s' : S, P s a s' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ mul_assoc _ _ _
    _ = g s * ∑ a : A, π s a := congrArg (g s * ·)
        (Finset.sum_congr rfl fun a _ ↦ by rw [hP.sum_eq_one, mul_one])
    _ = g s := by rw [hπ.row_sum s, mul_one]

/-- `evalTransitionMatrix P π` is row-stochastic whenever `P` is an MDP transition kernel and
`π` is a row-stochastic policy. -/
theorem isStochasticMatrix_evalTransitionMatrix {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsStochasticMatrix (evalTransitionMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [evalTransitionMatrix_apply]
    split_ifs
    · exact mul_nonneg (hπ.nonneg v.1 v.2.1) (hP.nonneg v.1 v.2.1 v.2.2)
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, evalTransitionMatrix_apply]
    have hinner (s : S) : (∑ a : A, ∑ s' : S, if s = u.2.2 then π s a * P s a s' else 0) =
        if s = u.2.2 then 1 else 0 := by
      by_cases hs : s = u.2.2
      · simp only [hs, ite_true]
        calc ∑ a : A, ∑ s' : S, π u.2.2 a * P u.2.2 a s'
            = ∑ a : A, π u.2.2 a * ∑ s' : S, P u.2.2 a s' :=
              Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
          _ = ∑ a : A, π u.2.2 a := Finset.sum_congr rfl fun a _ ↦ by
              rw [hP.sum_eq_one, mul_one]
          _ = 1 := hπ.row_sum u.2.2
      · simp [hs]
    rw [Finset.sum_congr rfl fun s _ ↦ hinner s]; simp [Finset.sum_ite_eq']

/-- Unique stationary distribution of the augmented transition matrix `evalTransitionMatrix P π`
associated with a unichain policy `π`. -/
noncomputable def evalStationaryDist (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : S × A × S → ℝ :=
  fun v ↦ policyStationary hPπ v.1 * π v.1 v.2.1 * P v.1 v.2.1 v.2.2

/-- Definitional equality for `Papers.arxiv_2110_12929.evalStationaryDist`. -/
lemma evalStationaryDist_def (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    evalStationaryDist P π hPπ =
      fun v ↦ policyStationary hPπ v.1 * π v.1 v.2.1 * P v.1 v.2.1 v.2.2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2110_12929.evalStationaryDist`. -/
@[simp, grind =]
lemma evalStationaryDist_apply (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (v : S × A × S) :
    evalStationaryDist P π hPπ v = policyStationary hPπ v.1 * π v.1 v.2.1 * P v.1 v.2.1 v.2.2 :=
  rfl

/-- `evalStationaryDist P π hPπ` is a probability distribution on `S × A × S`. -/
theorem isProbDist_evalStationaryDist {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsProbDist (evalStationaryDist P π hPπ) := by
  rw [isProbDist_iff]
  refine ⟨fun v ↦ mul_nonneg (mul_nonneg ((isProbDist_policyStationary hPπ).nonneg v.1)
    (hπ.nonneg v.1 v.2.1)) (hP.nonneg v.1 v.2.1 v.2.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, evalStationaryDist_apply]
  rw [sum_mul_policy_kernel hP hπ (policyStationary hPπ)]
  exact (isProbDist_policyStationary hPπ).sum_eq_one

/-- `evalStationaryDist P π hPπ` is stationary for `evalTransitionMatrix P π`. -/
theorem isStationaryMeasure_evalStationaryDist (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsStationaryMeasure (evalTransitionMatrix P π) (evalStationaryDist P π hPπ) := by
  rw [isStationaryMeasure_iff]; ext v
  simp only [Matrix.vecMul, dotProduct, evalTransitionMatrix_apply, evalStationaryDist_apply]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have hcol (s₀ : S) (a₀ : A) :
      (∑ s₁ : S, policyStationary hPπ s₀ * π s₀ a₀ * P s₀ a₀ s₁ *
        if v.1 = s₁ then π v.1 v.2.1 * P v.1 v.2.1 v.2.2 else 0) =
        (policyStationary hPπ s₀ * (P s₀ a₀ v.1 * π s₀ a₀)) *
          (π v.1 v.2.1 * P v.1 v.2.1 v.2.2) := by
    have hpt (s₁ : S) :
        policyStationary hPπ s₀ * π s₀ a₀ * P s₀ a₀ s₁ *
            (if v.1 = s₁ then π v.1 v.2.1 * P v.1 v.2.1 v.2.2 else 0) =
          if s₁ = v.1 then (policyStationary hPπ s₀ * (P s₀ a₀ v.1 * π s₀ a₀)) *
            (π v.1 v.2.1 * P v.1 v.2.1 v.2.2) else 0 := by
      by_cases h : s₁ = v.1
      · subst h; simp only [eq_self, ite_true]; ring
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun s₁ _ ↦ hpt s₁]; simp [Finset.sum_ite_eq']
  simp_rw [hcol, ← Finset.sum_mul, ← Finset.mul_sum]
  have hstat := congrFun (isStationaryMeasure_policyStationary hPπ) v.1
  simp only [Matrix.vecMul, dotProduct, mdpPolicyTransitionMatrix_apply] at hstat
  rw [hstat, mul_assoc]

/-- Exact `(t + 1)`-step transition matrix entry formula for `evalTransitionMatrix P π`. -/
theorem evalTransitionMatrix_pow_apply [DecidableEq A] (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (t : ℕ) (s₀ : S) (a₀ : A) (s₁ s : S) (a : A) (s' : S) :
    ((evalTransitionMatrix P π) ^ (t + 1)) (s₀, a₀, s₁) (s, a, s') =
      ((mdpPolicyTransitionMatrix P π) ^ t) s₁ s * π s a * P s a s' := by
  induction t generalizing s a s' with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Matrix.one_apply, evalTransitionMatrix_apply]
    by_cases h : s₁ = s
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ t ih =>
    rw [pow_succ (evalTransitionMatrix P π) (t + 1), Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ih, evalTransitionMatrix_apply]
    have hpt (s'' : S) (a'' : A) (s''' : S) :
        ((mdpPolicyTransitionMatrix P π ^ t) s₁ s'' * π s'' a'' * P s'' a'' s''') *
            (if s = s''' then π s a * P s a s' else 0) =
          if s''' = s then ((mdpPolicyTransitionMatrix P π ^ t) s₁ s'' *
            (P s'' a'' s * π s'' a'')) * (π s a * P s a s') else 0 := by
      by_cases h : s''' = s
      · subst h; simp only [eq_self, ite_true]; ring
      · simp [h, Ne.symm h]
    have hrow (s'' : S) (a'' : A) :
        (∑ s''' : S, ((mdpPolicyTransitionMatrix P π ^ t) s₁ s'' * π s'' a'' * P s'' a'' s''') *
            (if s = s''' then π s a * P s a s' else 0)) =
          ((mdpPolicyTransitionMatrix P π ^ t) s₁ s'' * (P s'' a'' s * π s'' a'')) *
            (π s a * P s a s') := by
      rw [Finset.sum_congr rfl fun s''' _ ↦ hpt s'' a'' s''']; simp [Finset.sum_ite_eq']
    simp_rw [hrow, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [pow_succ (mdpPolicyTransitionMatrix P π) t, Matrix.mul_apply]
    simp_rw [mdpPolicyTransitionMatrix_apply, mul_assoc]

/-- Exact total-variation distance identity relating the `(t + 1)`-step distribution of
`evalTransitionMatrix P π` to the `t`-step distribution of `mdpPolicyTransitionMatrix P π`. -/
theorem tvDistVec_evalTransitionMatrix_pow_succ [DecidableEq A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (t : ℕ) (s₀ : S) (a₀ : A) (s₁ : S) :
    tvDistVec (fun v ↦ ((evalTransitionMatrix P π) ^ (t + 1)) (s₀, a₀, s₁) v)
        (evalStationaryDist P π hPπ) =
      tvDistVec (fun s ↦ ((mdpPolicyTransitionMatrix P π) ^ t) s₁ s) (policyStationary hPπ) := by
  rw [tvDistVec_apply, tvDistVec_apply, Fintype.sum_prod_type]
  congr 1
  simp_rw [Fintype.sum_prod_type, evalTransitionMatrix_pow_apply, evalStationaryDist_apply]
  have hterm (s : S) (a : A) (s' : S) :
      |(mdpPolicyTransitionMatrix P π ^ t) s₁ s * π s a * P s a s' -
          policyStationary hPπ s * π s a * P s a s'| =
        |(mdpPolicyTransitionMatrix P π ^ t) s₁ s - policyStationary hPπ s| *
          π s a * P s a s' := by
    rw [show (mdpPolicyTransitionMatrix P π ^ t) s₁ s * π s a * P s a s' -
        policyStationary hPπ s * π s a * P s a s' =
        ((mdpPolicyTransitionMatrix P π ^ t) s₁ s - policyStationary hPπ s) *
          (π s a * P s a s') by ring,
      abs_mul, abs_of_nonneg (mul_nonneg (hπ.nonneg s a) (hP.nonneg s a s')), mul_assoc]
  simp_rw [hterm]
  exact sum_mul_policy_kernel hP hπ _

/-- Mixing time transfer: if `mdpPolicyTransitionMatrix P π` mixes to `≤ 1 / 4` in `tMix` steps,
then the augmented chain `evalTransitionMatrix P π` mixes to `≤ 1 / 4` in `tMix + 1` steps. -/
theorem mixingDist_evalTransitionMatrix_le [DecidableEq A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {tMix : ℕ}
    (hmix : mixingDist (mdpPolicyTransitionMatrix P π) (policyStationary hPπ) tMix ≤ 1 / 4) :
    mixingDist (evalTransitionMatrix P π) (evalStationaryDist P π hPπ) (tMix + 1) ≤ 1 / 4 := by
  rw [mixingDist_le_iff (by norm_num)]
  rintro ⟨s₀, a₀, s₁⟩
  rw [tvDistVec_evalTransitionMatrix_pow_succ hP hπ hPπ]
  exact (tvDistVec_pow_le_mixingDist (mdpPolicyTransitionMatrix P π) (policyStationary hPπ)
    tMix s₁).trans hmix

end EvalChain

section EvalInitDef

variable {S A : Type*}

/-- Initial `(state, action, nextState)` distribution induced by initial state law `ν₀`, policy `π`,
and transition kernel `P`. -/
def evalInitDist (ν₀ : S → ℝ) (P : S → A → S → ℝ) (π : Matrix S A ℝ) : S × A × S → ℝ :=
  fun v ↦ ν₀ v.1 * π v.1 v.2.1 * P v.1 v.2.1 v.2.2

/-- Definitional equality for `Papers.arxiv_2110_12929.evalInitDist`. -/
lemma evalInitDist_def (ν₀ : S → ℝ) (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    evalInitDist ν₀ P π = fun v ↦ ν₀ v.1 * π v.1 v.2.1 * P v.1 v.2.1 v.2.2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2110_12929.evalInitDist`. -/
@[simp, grind =]
lemma evalInitDist_apply (ν₀ : S → ℝ) (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (v : S × A × S) :
    evalInitDist ν₀ P π v = ν₀ v.1 * π v.1 v.2.1 * P v.1 v.2.1 v.2.2 := rfl

/-- Empirical Monte Carlo policy-evaluation estimator averaging `N_eval` transition rewards after
a burn-in of `N₀` steps. -/
noncomputable def evalEstimator (rStep : S → A → S → ℝ) (N₀ N_eval : ℕ)
    (ω : ℕ → S × A × S) : ℝ :=
  (N_eval : ℝ)⁻¹ * ∑ j : Fin N_eval,
    rStep (ω (N₀ + j.1)).1 (ω (N₀ + j.1)).2.1 (ω (N₀ + j.1)).2.2

/-- Definitional equality for `Papers.arxiv_2110_12929.evalEstimator`. -/
lemma evalEstimator_def (rStep : S → A → S → ℝ) (N₀ N_eval : ℕ) :
    evalEstimator rStep N₀ N_eval = fun ω ↦ (N_eval : ℝ)⁻¹ * ∑ j : Fin N_eval,
      rStep (ω (N₀ + j.1)).1 (ω (N₀ + j.1)).2.1 (ω (N₀ + j.1)).2.2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2110_12929.evalEstimator`. -/
@[simp, grind =]
lemma evalEstimator_apply (rStep : S → A → S → ℝ) (N₀ N_eval : ℕ) (ω : ℕ → S × A × S) :
    evalEstimator rStep N₀ N_eval ω = (N_eval : ℝ)⁻¹ * ∑ j : Fin N_eval,
      rStep (ω (N₀ + j.1)).1 (ω (N₀ + j.1)).2.1 (ω (N₀ + j.1)).2.2 := rfl

/-- `evalEstimator rStep N₀ N_eval` depends only on the first `N₀ + N_eval` trajectory entries. -/
theorem evalEstimator_eq_of_eqOn (rStep : S → A → S → ℝ) (N₀ N_eval : ℕ)
    {ω ω' : ℕ → S × A × S} (h : ∀ k < N₀ + N_eval, ω k = ω' k) :
    evalEstimator rStep N₀ N_eval ω = evalEstimator rStep N₀ N_eval ω' := by
  simp only [evalEstimator_apply]
  refine congrArg ((N_eval : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [h (N₀ + j.1) (by omega)]

end EvalInitDef

section EvalLawAndBias

variable {S A : Type*} [Fintype S] [Fintype A]

/-- `evalInitDist ν₀ P π` is a probability distribution on `S × A × S`. -/
theorem isProbDist_evalInitDist {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsProbDist (evalInitDist ν₀ P π) := by
  rw [isProbDist_iff]
  refine ⟨fun v ↦ mul_nonneg (mul_nonneg (hν₀.nonneg v.1) (hπ.nonneg v.1 v.2.1))
    (hP.nonneg v.1 v.2.1 v.2.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, evalInitDist_apply]
  calc ∑ s : S, ∑ a : A, ∑ s' : S, ν₀ s * π s a * P s a s'
      = ∑ s : S, ν₀ s * ∑ a : A, π s a * ∑ s' : S, P s a s' := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ mul_assoc _ _ _
    _ = ∑ s : S, ν₀ s * ∑ a : A, π s a :=
        Finset.sum_congr rfl fun s _ ↦ congrArg (ν₀ s * ·)
          (Finset.sum_congr rfl fun a _ ↦ by rw [hP.sum_eq_one, mul_one])
    _ = ∑ s : S, ν₀ s := Finset.sum_congr rfl fun s _ ↦ by rw [hπ.row_sum s, mul_one]
    _ = 1 := hν₀.sum_eq_one

/-- Initial probability measure on `S × A × S` for the policy-evaluation Markov chain. -/
noncomputable def evalInitMeasure [MeasurableSpace (S × A × S)] {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) : Measure (S × A × S) :=
  (isProbDist_evalInitDist hν₀ hP hπ).toPMF.toMeasure

/-- Definitional equality for `Papers.arxiv_2110_12929.evalInitMeasure`. -/
lemma evalInitMeasure_def [MeasurableSpace (S × A × S)] {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    evalInitMeasure hν₀ hP hπ = (isProbDist_evalInitDist hν₀ hP hπ).toPMF.toMeasure := rfl

/-- `evalInitMeasure hν₀ hP hπ` is a probability measure. -/
instance instIsProbabilityMeasureEvalInitMeasure [MeasurableSpace (S × A × S)] {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsProbabilityMeasure (evalInitMeasure hν₀ hP hπ) := by
  rw [evalInitMeasure_def]; infer_instance

/-- Real singleton mass of `evalInitMeasure hν₀ hP hπ`. -/
@[simp, grind =]
lemma evalInitMeasure_toReal_apply_singleton [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (v : S × A × S) :
    (evalInitMeasure hν₀ hP hπ {v}).toReal = evalInitDist ν₀ P π v := by
  rw [evalInitMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    IsProbDist.toReal_toPMF_apply]

variable [DecidableEq S]

/-- Markov transition kernel on `S × A × S` associated with `evalTransitionMatrix P π`. -/
noncomputable def evalKernel [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) : Kernel (S × A × S) (S × A × S) :=
  let _ := Classical.typeDecidableEq (S × A × S)
  Matrix.rowStochastic.toKernel (isStochasticMatrix_evalTransitionMatrix hP hπ).toRowStochastic

/-- Definitional equality for `Papers.arxiv_2110_12929.evalKernel`. -/
lemma evalKernel_def [MeasurableSpace (S × A × S)] [MeasurableSingletonClass (S × A × S)]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    evalKernel hP hπ =
      let _ := Classical.typeDecidableEq (S × A × S)
      Matrix.rowStochastic.toKernel
        (isStochasticMatrix_evalTransitionMatrix hP hπ).toRowStochastic := rfl

/-- `evalKernel hP hπ` is a Markov kernel. -/
instance instIsMarkovKernelEvalKernel [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsMarkovKernel (evalKernel hP hπ) := by
  let _ := Classical.typeDecidableEq (S × A × S)
  rw [evalKernel_def]; infer_instance

/-- Real singleton transition mass of `evalKernel hP hπ`. -/
@[simp, grind =]
lemma evalKernel_toReal_apply_singleton [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (u v : S × A × S) :
    (evalKernel hP hπ u {v}).toReal = evalTransitionMatrix P π u v := by
  let _ := Classical.typeDecidableEq (S × A × S)
  rw [evalKernel_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    IsStochasticMatrix.coe_toRowStochastic_apply]

/-- Path law on `ℕ → S × A × S` of the Monte Carlo policy-evaluation Markov chain. -/
noncomputable def policyEvalLaw [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) : Measure (ℕ → S × A × S) :=
  TauCeti.Probability.markovChainLaw (evalInitMeasure hν₀ hP hπ) (evalKernel hP hπ)

/-- Definitional equality for `Papers.arxiv_2110_12929.policyEvalLaw`. -/
lemma policyEvalLaw_def [MeasurableSpace (S × A × S)] [MeasurableSingletonClass (S × A × S)]
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    policyEvalLaw hν₀ hP hπ =
      TauCeti.Probability.markovChainLaw (evalInitMeasure hν₀ hP hπ) (evalKernel hP hπ) := rfl

/-- `policyEvalLaw hν₀ hP hπ` is a probability measure on path space `ℕ → S × A × S`. -/
instance instIsProbabilityMeasurePolicyEvalLaw [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    IsProbabilityMeasure (policyEvalLaw hν₀ hP hπ) := by
  rw [policyEvalLaw_def]; infer_instance

private lemma evalInitDist_vecMul_evalTransitionMatrix_pow [DecidableEq A] {ν₀ : S → ℝ}
    {P : S → A → S → ℝ} {π : Matrix S A ℝ} (k : ℕ) (s : S) (a : A) (s' : S) :
    (evalInitDist ν₀ P π ᵥ* (evalTransitionMatrix P π) ^ k) (s, a, s') =
      (ν₀ ᵥ* (mdpPolicyTransitionMatrix P π) ^ k) s * π s a * P s a s' := by
  cases k with
  | zero => simp [Matrix.vecMul_one, evalInitDist_apply]
  | succ t =>
    simp only [Matrix.vecMul, dotProduct]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, evalInitDist_apply, evalTransitionMatrix_pow_apply]
    have hinner (s₀ : S) (a₀ : A) (s₁ : S) :
        (ν₀ s₀ * π s₀ a₀ * P s₀ a₀ s₁) *
            ((mdpPolicyTransitionMatrix P π ^ t) s₁ s * π s a * P s a s') =
          (ν₀ s₀ * ((P s₀ a₀ s₁ * π s₀ a₀) * (mdpPolicyTransitionMatrix P π ^ t) s₁ s)) *
            (π s a * P s a s') := by ring
    simp_rw [hinner, ← Finset.sum_mul]; rw [mul_assoc]; congr 1
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    simp_rw [← Finset.mul_sum]; congr 1
    rw [pow_succ' (mdpPolicyTransitionMatrix P π) t, Matrix.mul_apply]
    simp_rw [mdpPolicyTransitionMatrix_apply, Finset.sum_mul]; rw [Finset.sum_comm]

private lemma policyEvalLaw_step_toReal_singleton [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (k : ℕ) (s : S) (a : A) (s' : S) :
    ((((evalKernel hP hπ : Kernel (S × A × S) (S × A × S)) ^ k) ∘ₘ
        evalInitMeasure hν₀ hP hπ) {(s, a, s')}).toReal =
      (ν₀ ᵥ* (mdpPolicyTransitionMatrix P π) ^ k) s * π s a * P s a s' := by
  classical
  let κ : Kernel (S × A × S) (S × A × S) := evalKernel hP hπ
  have hvec := Kernel.comp_apply_singleton_eq_vecMul
    (κ ^ k) (evalInitMeasure hν₀ hP hπ) (s, a, s')
  have hreal := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hvec
  have hlhs : ((((κ ^ k : Kernel (S × A × S) (S × A × S)) ∘ₘ
        evalInitMeasure hν₀ hP hπ) {(s, a, s')})).toReal =
      ((((κ ^ k : Kernel (S × A × S) (S × A × S)) ∘ₘ
        evalInitMeasure hν₀ hP hπ) {(s, a, s')}).toNNReal : ℝ) := by
    rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  rw [hlhs, hreal, Kernel.toMatrix_pow, Matrix.vecMul, dotProduct, NNReal.coe_sum]
  have hpow_coe (m : ℕ) (u v : S × A × S) :
      ((κ.toMatrix ^ m) u v : ℝ) = (evalTransitionMatrix P π ^ m) u v := by
    induction m generalizing u v with
    | zero => rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    | succ m ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [NNReal.coe_mul, ih u x, Kernel.toMatrix_apply, ← ENNReal.coe_toReal,
        ENNReal.coe_toNNReal (measure_ne_top _ _), evalKernel_toReal_apply_singleton]
  have hterm (u : S × A × S) :
      ((evalInitMeasure hν₀ hP hπ {u}).toNNReal *
          ((κ.toMatrix ^ k) u (s, a, s')) : ℝ≥0).toReal =
        evalInitDist ν₀ P π u * ((evalTransitionMatrix P π ^ k) u (s, a, s')) := by
    rw [NNReal.coe_mul, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top _ _),
      evalInitMeasure_toReal_apply_singleton, hpow_coe k]
  simp_rw [hterm]
  exact evalInitDist_vecMul_evalTransitionMatrix_pow k s a s'

/-- Burn-in expectation bias bound for `evalEstimator`: after `N₀` burn-in steps, the expected
estimate differs from `policyAverageCost` by at most `(1 / 2) ^ (N₀ / tMix)`. -/
theorem abs_integral_evalEstimator_sub_policyAverageCost_le [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    {rStep : S → A → S → ℝ} (hr_mem : ∀ s a s', rStep s a s' ∈ Set.Icc 0 1)
    {tMix : ℕ}
    (hmix : mixingDist (mdpPolicyTransitionMatrix P π) (policyStationary hPπ) tMix ≤ 1 / 4)
    (N₀ : ℕ) {N_eval : ℕ} (hNeval : 0 < N_eval) :
    |∫ ω, evalEstimator rStep N₀ N_eval ω ∂(policyEvalLaw hν₀ hP hπ) -
        policyAverageCost (fun s a ↦ ∑ s', P s a s' * rStep s a s') hPπ| ≤
      (1 / 2 : ℝ) ^ (N₀ / tMix) := by
  classical
  let rbar : S → A → ℝ := fun s a ↦ ∑ s', P s a s' * rStep s a s'
  let Pπ := mdpPolicyTransitionMatrix P π
  have hPπ_stoch : IsStochasticMatrix Pπ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  have hrbar_mem (s : S) (a : A) : rbar s a ∈ Set.Icc 0 1 := by
    refine ⟨Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hP.nonneg s a s') (hr_mem s a s').1, ?_⟩
    calc ∑ s', P s a s' * rStep s a s' ≤ ∑ s', P s a s' * 1 := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hr_mem s a s').2 (hP.nonneg s a s')
      _ = 1 := by simp [hP.sum_eq_one]
  have hcost_abs (s : S) : |mdpPolicyCost rbar π s - 1 / 2| ≤ 1 / 2 := by
    have hc_mem : mdpPolicyCost rbar π s ∈ Set.Icc 0 1 := by
      rw [mdpPolicyCost_apply]
      refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg (hrbar_mem s a).1 (hπ.nonneg s a), ?_⟩
      calc ∑ a, rbar s a * π s a ≤ ∑ a, 1 * π s a := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_right (hrbar_mem s a).2 (hπ.nonneg s a)
        _ = 1 := by simp [hπ.row_sum]
    exact abs_le.mpr ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
  have hstep_exp (k : ℕ) :
      ∫ ω, rStep (ω k).1 (ω k).2.1 (ω k).2.2 ∂(policyEvalLaw hν₀ hP hπ) =
        ∑ s : S, (ν₀ ᵥ* Pπ ^ k) s * mdpPolicyCost rbar π s := by
    let g : S × A × S → ℝ := fun u ↦ rStep u.1 u.2.1 u.2.2
    have hmap : (policyEvalLaw hν₀ hP hπ).map (fun ω ↦ ω k) =
        ((evalKernel hP hπ : Kernel (S × A × S) (S × A × S)) ^ k) ∘ₘ
          evalInitMeasure hν₀ hP hπ := by
      rw [policyEvalLaw_def, Measure.markovChainLaw_map_eval]
    change ∫ ω, g (ω k) ∂(policyEvalLaw hν₀ hP hπ) = _
    rw [← integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_countable g).aestronglyMeasurable,
      hmap, integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, Measure.real_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [policyEvalLaw_step_toReal_singleton hν₀ hP hπ k s]
    rw [mdpPolicyCost_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [rbar, g]; rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  have hstep_bias (k : ℕ) (hk : N₀ ≤ k) :
      |∫ ω, rStep (ω k).1 (ω k).2.1 (ω k).2.2 ∂(policyEvalLaw hν₀ hP hπ) -
          policyAverageCost rbar hPπ| ≤ (1 / 2 : ℝ) ^ (N₀ / tMix) := by
    have hq_prob : IsProbDist (ν₀ ᵥ* Pπ ^ k) := (hPπ_stoch.pow k).vecMul_isProbDist hν₀
    have hξ_prob : IsProbDist (policyStationary hPπ) := isProbDist_policyStationary hPπ
    have hdiff : ∫ ω, rStep (ω k).1 (ω k).2.1 (ω k).2.2 ∂(policyEvalLaw hν₀ hP hπ) -
          policyAverageCost rbar hPπ =
        ∑ s : S, ((ν₀ ᵥ* Pπ ^ k) s - policyStationary hPπ s) *
          (mdpPolicyCost rbar π s - 1 / 2) := by
      rw [hstep_exp k, policyAverageCost_def]
      have h0 : ∑ s : S, ((ν₀ ᵥ* Pπ ^ k) s - policyStationary hPπ s) * (1 / 2 : ℝ) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hq_prob.sum_eq_one, hξ_prob.sum_eq_one,
          sub_self, zero_mul]
      rw [← sub_zero (_ - _), ← h0]; simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    have htv_step : tvDistVec (ν₀ ᵥ* Pπ ^ k) (policyStationary hPπ) ≤
        (1 / 2 : ℝ) ^ (N₀ / tMix) := by
      have hanti1 : tvDistVec (ν₀ ᵥ* Pπ ^ k) (policyStationary hPπ) ≤
          tvDistVec (ν₀ ᵥ* Pπ ^ ((N₀ / tMix) * tMix)) (policyStationary hPπ) :=
        hPπ_stoch.tvDistVec_vecMul_pow_antitone (isStationaryMeasure_policyStationary hPπ) ν₀
          ((Nat.div_mul_le_self N₀ tMix).trans hk)
      have hsum_le : tvDistVec (ν₀ ᵥ* Pπ ^ ((N₀ / tMix) * tMix)) (policyStationary hPπ) ≤
          mixingDist Pπ (policyStationary hPπ) ((N₀ / tMix) * tMix) := by
        refine (Matrix.tvDistVec_vecMul_le_sum (Pπ ^ ((N₀ / tMix) * tMix)) (policyStationary hPπ)
          hν₀).trans ?_
        calc ∑ s : S, ν₀ s * tvDistVec ((Pπ ^ ((N₀ / tMix) * tMix)) s) (policyStationary hPπ)
            ≤ ∑ s : S, ν₀ s * mixingDist Pπ (policyStationary hPπ) ((N₀ / tMix) * tMix) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
                (tvDistVec_pow_le_mixingDist Pπ (policyStationary hPπ) _ s) (hν₀.nonneg s)
          _ = mixingDist Pπ (policyStationary hPπ) ((N₀ / tMix) * tMix) := by
              rw [← Finset.sum_mul, hν₀.sum_eq_one, one_mul]
      have hmix_pow : mixingDist Pπ (policyStationary hPπ) ((N₀ / tMix) * tMix) ≤
          (1 / 2 : ℝ) ^ (N₀ / tMix) := by
        have h1 := mixingDist_le_pairwiseMixingDist hξ_prob.nonneg hξ_prob.sum_eq_one
          (fun v ↦ congrFun (isStationaryMeasure_policyStationary hPπ) v) ((N₀ / tMix) * tMix)
        have h2 := pairwiseMixingDist_mul_le_pow hPπ_stoch.nonneg hPπ_stoch.row_sum
          (N₀ / tMix) tMix
        have h3 : pairwiseMixingDist Pπ tMix ≤ 1 / 2 :=
          (pairwiseMixingDist_le_two_mul_mixingDist Pπ (policyStationary hPπ) tMix).trans
            (by linarith)
        exact h1.trans (h2.trans (pow_le_pow_left₀ (pairwiseMixingDist_nonneg Pπ tMix) h3 _))
      exact hanti1.trans (hsum_le.trans hmix_pow)
    calc |∫ ω, rStep (ω k).1 (ω k).2.1 (ω k).2.2 ∂(policyEvalLaw hν₀ hP hπ) -
            policyAverageCost rbar hPπ|
        ≤ ∑ s : S, |((ν₀ ᵥ* Pπ ^ k) s - policyStationary hPπ s) *
            (mdpPolicyCost rbar π s - 1 / 2)| := by rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : S, |(ν₀ ᵥ* Pπ ^ k) s - policyStationary hPπ s| * (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcost_abs s) (abs_nonneg _)
      _ = tvDistVec (ν₀ ᵥ* Pπ ^ k) (policyStationary hPπ) := by
          rw [tvDistVec_apply, ← Finset.sum_mul, mul_comm]
      _ ≤ (1 / 2 : ℝ) ^ (N₀ / tMix) := htv_step
  have hNeval_pos : (0 : ℝ) < (N_eval : ℝ) := Nat.cast_pos.mpr hNeval
  have hint_j (j : Fin N_eval) :
      Integrable (fun ω : ℕ → S × A × S ↦
        rStep (ω (N₀ + j.1)).1 (ω (N₀ + j.1)).2.1 (ω (N₀ + j.1)).2.2) (policyEvalLaw hν₀ hP hπ) :=
    Integrable.of_bound ((measurable_of_countable (fun u : S × A × S ↦ rStep u.1 u.2.1 u.2.2)).comp
      (measurable_pi_apply (N₀ + j.1))).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦
        by rw [Real.norm_eq_abs, abs_of_nonneg (hr_mem _ _ _).1]; exact (hr_mem _ _ _).2)
  have hint_est :
      ∫ ω, evalEstimator rStep N₀ N_eval ω ∂(policyEvalLaw hν₀ hP hπ) =
        (N_eval : ℝ)⁻¹ * ∑ j : Fin N_eval,
          ∫ ω, rStep (ω (N₀ + j.1)).1 (ω (N₀ + j.1)).2.1 (ω (N₀ + j.1)).2.2
            ∂(policyEvalLaw hν₀ hP hπ) := by
    simp only [evalEstimator_def]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  have havg_const : policyAverageCost rbar hPπ =
      (N_eval : ℝ)⁻¹ * ∑ _j : Fin N_eval, policyAverageCost rbar hPπ := by simp [hNeval_pos.ne']
  rw [hint_est, havg_const, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNeval_pos.le),
    ← Finset.sum_sub_distrib]
  calc (N_eval : ℝ)⁻¹ * |∑ j : Fin N_eval,
          (∫ ω, rStep (ω (N₀ + j.1)).1 (ω (N₀ + j.1)).2.1 (ω (N₀ + j.1)).2.2
              ∂(policyEvalLaw hν₀ hP hπ) - policyAverageCost rbar hPπ)|
      ≤ (N_eval : ℝ)⁻¹ * ∑ j : Fin N_eval,
          |∫ ω, rStep (ω (N₀ + j.1)).1 (ω (N₀ + j.1)).2.1 (ω (N₀ + j.1)).2.2
              ∂(policyEvalLaw hν₀ hP hπ) - policyAverageCost rbar hPπ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNeval_pos.le)
    _ ≤ (N_eval : ℝ)⁻¹ * ∑ _j : Fin N_eval, (1 / 2 : ℝ) ^ (N₀ / tMix) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          hstep_bias (N₀ + j.1) (Nat.le_add_right N₀ j.1)) (inv_nonneg.mpr hNeval_pos.le)
    _ = (1 / 2 : ℝ) ^ (N₀ / tMix) := by simp [hNeval_pos.ne']

end EvalLawAndBias

section ShiftAndSampleComplexity

private lemma measure_finset_coe {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (s : Finset α) : μ (s : Set α) = ∑ x ∈ s, μ {x} := by
  have hbi : (s : Set α) = ⋃ x ∈ s, ({x} : Set α) := by ext x; simp
  rw [hbi]
  exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    fun x _ ↦ measurableSet_singleton x

/-- Time-shift Markov property for finite-horizon blocks: the law of
`(ω N₀, ..., ω (N₀ + N_eval - 1))` under `markovChainLaw ν κ` equals the law of
`(ω 0, ..., ω (N_eval - 1))` under `markovChainLaw ((κ ^ N₀) ∘ₘ ν) κ`. -/
theorem markovChainLaw_map_shift {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (ν : Measure V) [IsProbabilityMeasure ν] (κ : Kernel V V)
    [IsMarkovKernel κ] (N₀ N_eval : ℕ) :
    (TauCeti.Probability.markovChainLaw ν κ).map (fun ω (j : Fin N_eval) ↦ ω (N₀ + j.1)) =
      (TauCeti.Probability.markovChainLaw ((κ ^ N₀) ∘ₘ ν) κ).map
        (fun ω (j : Fin N_eval) ↦ ω j.1) := by
  classical
  have := Fintype.ofFinite V
  cases N_eval with
  | zero =>
    refine Measure.ext_of_singleton fun w ↦ ?_
    have hw_univ : ({w} : Set (Fin 0 → V)) = Set.univ := by ext y; simp [Subsingleton.elim y w]
    rw [hw_univ, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp
  | succ n =>
    refine Measure.ext_of_singleton fun w ↦ ?_
    let proj₁ : (ℕ → V) → (Fin (N₀ + n + 1) → V) := fun ω i ↦ ω i.1
    let shift : (Fin (N₀ + n + 1) → V) → (Fin (n + 1) → V) :=
      fun u j ↦ u ⟨N₀ + j.1, by omega⟩
    have hproj₁ : Measurable proj₁ := by fun_prop
    have hshift : Measurable shift := by fun_prop
    rw [show (fun (ω : ℕ → V) (j : Fin (n + 1)) ↦ ω (N₀ + j.1)) = shift ∘ proj₁ from rfl,
      ← Measure.map_map hshift hproj₁, Measure.map_apply hshift (measurableSet_singleton w),
      show shift ⁻¹' {w} = ↑(Finset.univ.filter (fun u : Fin (N₀ + n + 1) → V ↦ shift u = w))
        from Set.ext fun u ↦ by simp,
      measure_finset_coe]
    have hm1 (u : Fin (N₀ + n + 1) → V) :
        ((TauCeti.Probability.markovChainLaw ν κ).map proj₁) {u} =
          ν {u 0} * ∏ i : Fin (N₀ + n), κ (u i.castSucc) {u i.succ} :=
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton ν κ (N₀ + n) u
    simp_rw [hm1]
    have hsum_bij :
        (∑ u ∈ Finset.univ.filter (fun u : Fin (N₀ + n + 1) → V ↦ shift u = w),
          ν {u 0} * ∏ i : Fin (N₀ + n), κ (u i.castSucc) {u i.succ}) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin (N₀ + 1) → V ↦ p (Fin.last N₀) = w 0),
          ν {p 0} * ∏ i : Fin N₀, κ (p i.castSucc) {p i.succ}) *
          ∏ j : Fin n, κ (w j.castSucc) {w j.succ} := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun u _ (k : Fin (N₀ + 1)) ↦ u ⟨k.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simpa [shift] using congrFun hu 0
      · intro u₁ hu₁ u₂ hu₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂; ext i
        by_cases hi : i.1 ≤ N₀
        · exact congrFun hEq ⟨i.1, Nat.lt_succ_of_le hi⟩
        · have hi1 : i = ⟨N₀ + (i.1 - N₀), by omega⟩ := by ext; simp; omega
          rw [hi1]
          exact (congrFun hu₁ ⟨i.1 - N₀, by omega⟩).trans
            (congrFun hu₂ ⟨i.1 - N₀, by omega⟩).symm
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let u : Fin (N₀ + n + 1) → V := fun m ↦
          if h : m.1 ≤ N₀ then p ⟨m.1, Nat.lt_succ_of_le h⟩ else w ⟨m.1 - N₀, by omega⟩
        have hu_shift : shift u = w := by
          ext j; dsimp only [shift, u]
          by_cases hj : N₀ + j.1 ≤ N₀
          · have hj0 : j = 0 := by ext; rw [Fin.val_zero]; omega
            subst hj0; simp only [Fin.val_zero, add_zero, le_refl, ↓reduceDIte]
            simpa [Fin.last] using hp
          · simp [hj]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_shift⟩, ?_⟩
        ext k; dsimp only [u]; simp [Nat.le_of_lt_succ k.2]
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hprod : ∏ i : Fin (N₀ + n), κ (u i.castSucc) {u i.succ} =
            (∏ i : Fin N₀, κ (u ⟨i.castSucc.1, by omega⟩) {u ⟨i.succ.1, by omega⟩}) *
              ∏ j : Fin n, κ (w j.castSucc) {w j.succ} := by
          rw [Fin.prod_univ_add]; congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have h1 := congrFun hu j.castSucc; have h2 := congrFun hu j.succ
          dsimp only [shift] at h1 h2
          have hcs : (Fin.natAdd N₀ j).castSucc = ⟨N₀ + j.castSucc.1, by omega⟩ := by ext; simp
          have hsc : (Fin.natAdd N₀ j).succ = ⟨N₀ + j.succ.1, by omega⟩ := by
            ext; simp; omega
          rw [hcs, hsc, h1, h2]
        rw [show u 0 = u ⟨(0 : Fin (N₀ + 1)).1, by omega⟩ from rfl, hprod, mul_assoc]
    rw [hsum_bij]
    have hpre_p :
        (∑ p ∈ Finset.univ.filter (fun p : Fin (N₀ + 1) → V ↦ p (Fin.last N₀) = w 0),
          ν {p 0} * ∏ i : Fin N₀, κ (p i.castSucc) {p i.succ}) = ((κ ^ N₀) ∘ₘ ν) {w 0} := by
      simp_rw [fun p ↦
        (TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton ν κ N₀ p).symm]
      rw [← measure_finset_coe,
        show (↑(Finset.univ.filter (fun p : Fin (N₀ + 1) → V ↦ p (Fin.last N₀) = w 0)) :
          Set (Fin (N₀ + 1) → V)) = (fun p : Fin (N₀ + 1) → V ↦ p (Fin.last N₀)) ⁻¹' {w 0}
          from Set.ext fun p ↦ by simp,
        ← Measure.map_apply (measurable_pi_apply (Fin.last N₀)) (measurableSet_singleton (w 0)),
        Measure.map_map (measurable_pi_apply (Fin.last N₀)) (by fun_prop),
        show (fun p : Fin (N₀ + 1) → V ↦ p (Fin.last N₀)) ∘
            (fun (x : ℕ → V) (k : Fin (N₀ + 1)) ↦ x k.1) = fun x : ℕ → V ↦ x N₀
          from funext fun _ ↦ rfl,
        Measure.markovChainLaw_map_eval]
    rw [hpre_p]
    exact (TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
      ((κ ^ N₀) ∘ₘ ν) κ n w).symm

/-- Number of burn-in trajectory steps `tMix * ⌈log₂ ⌈2 / η⌉⌉` for target accuracy `η > 0`. -/
noncomputable def burnInSteps (tMix : ℕ) (η : ℝ) : ℕ :=
  tMix * Nat.clog 2 (Nat.ceil (2 / η))

/-- Definitional equality for `Papers.arxiv_2110_12929.burnInSteps`. -/
lemma burnInSteps_def (tMix : ℕ) (η : ℝ) :
    burnInSteps tMix η = tMix * Nat.clog 2 (Nat.ceil (2 / η)) := rfl

/-- Number of evaluation samples `⌈18 * (tMix + 1) * log(2 / δ') / η²⌉ + 1` for confidence `1 - δ'`
and accuracy `η > 0`. -/
noncomputable def evalSampleCount (tMix : ℕ) (η δ' : ℝ) : ℕ :=
  Nat.ceil (18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2) + 1

/-- Definitional equality for `Papers.arxiv_2110_12929.evalSampleCount`. -/
lemma evalSampleCount_def (tMix : ℕ) (η δ' : ℝ) :
    evalSampleCount tMix η δ' =
      Nat.ceil (18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2) + 1 := rfl

/-- Explicit upper bound on total trajectory samples
`burnInSteps tMix η + evalSampleCount tMix η δ'`. -/
theorem burnInSteps_add_evalSampleCount_le (tMix : ℕ) {η δ' : ℝ} (hη : 0 < η)
    (hδ' : δ' ∈ Set.Ioc 0 1) :
    (burnInSteps tMix η + evalSampleCount tMix η δ' : ℝ) ≤
      (tMix : ℝ) * (Real.log (2 / η + 1) / Real.log 2 + 1) +
        18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2 + 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hclog : (Nat.clog 2 (Nat.ceil (2 / η)) : ℝ) ≤
      Real.log (2 / η + 1) / Real.log 2 + 1 := by
    by_cases hc : Nat.clog 2 (Nat.ceil (2 / η)) = 0
    · rw [hc, Nat.cast_zero]
      have hlog_pos : 0 ≤ Real.log (2 / η + 1) :=
        Real.log_nonneg (by linarith [div_pos two_pos hη])
      positivity
    · have hc1 : 1 ≤ Nat.clog 2 (Nat.ceil (2 / η)) := Nat.one_le_iff_ne_zero.mpr hc
      have hreal_lt : ((2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (2 / η)) - 1)) < 2 / η + 1 := by
        have h1 : ((2 ^ (Nat.clog 2 (Nat.ceil (2 / η)) - 1) : ℕ) : ℝ) <
            (Nat.ceil (2 / η) : ℝ) := by
          exact_mod_cast Nat.pow_lt_of_lt_clog (b := 2) (x := Nat.ceil (2 / η)) (by omega)
        exact_mod_cast h1.trans (Nat.ceil_lt_add_one (div_pos two_pos hη).le)
      have hlog_lt := Real.log_lt_log (by positivity) hreal_lt
      rw [Real.log_pow] at hlog_lt
      have hdiv := (lt_div_iff₀ hlog2).mpr hlog_lt
      have hcast : ((Nat.clog 2 (Nat.ceil (2 / η)) : ℕ) : ℝ) =
          ((Nat.clog 2 (Nat.ceil (2 / η)) - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hc1).symm
      linarith
  have hburn : (burnInSteps tMix η : ℝ) ≤
      (tMix : ℝ) * (Real.log (2 / η + 1) / Real.log 2 + 1) := by
    rw [burnInSteps_def, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg tMix)
  have hlog_delta : 0 ≤ Real.log (2 / δ') :=
    Real.log_nonneg ((le_div_iff₀ hδ'.1).mpr (by linarith [hδ'.2]))
  have heval_le : (evalSampleCount tMix η δ' : ℝ) ≤
      18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2 + 2 := by
    rw [evalSampleCount_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one
      (show 0 ≤ 18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2 by positivity)]
  linarith

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Main policy-evaluation sample complexity theorem: with `N₀ = burnInSteps tMix η` burn-in steps
and `N_eval = evalSampleCount tMix η δ'` evaluation samples, the Monte Carlo estimator
`evalEstimator rStep N₀ N_eval` lies within `η` of `policyAverageCost` with probability at least
`1 - δ'`. -/
theorem evalPolicy_sample_complexity [MeasurableSpace (S × A × S)]
    [MeasurableSingletonClass (S × A × S)] {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    {rStep : S → A → S → ℝ} (hr_mem : ∀ s a s', rStep s a s' ∈ Set.Icc 0 1)
    {tMix : ℕ} (htMix : 1 ≤ tMix)
    (hmix : mixingDist (mdpPolicyTransitionMatrix P π) (policyStationary hPπ) tMix ≤ 1 / 4)
    {η δ' : ℝ} (hη : 0 < η) (hδ' : δ' ∈ Set.Ioc 0 1) :
    let N₀ := burnInSteps tMix η
    let N_eval := evalSampleCount tMix η δ'
    let rbar : S → A → ℝ := fun s a ↦ ∑ s', P s a s' * rStep s a s'
    (policyEvalLaw hν₀ hP hπ).real
        {ω | η < |evalEstimator rStep N₀ N_eval ω - policyAverageCost rbar hPπ|} ≤
      δ' := by
  classical
  dsimp only
  let N₀ := burnInSteps tMix η
  let N_eval := evalSampleCount tMix η δ'
  let rbar : S → A → ℝ := fun s a ↦ ∑ s', P s a s' * rStep s a s'
  have hNeval_pos : 0 < N_eval := Nat.succ_pos _
  have hNeval_real : (0 : ℝ) < (N_eval : ℝ) := Nat.cast_pos.mpr hNeval_pos
  have hbias_pow : (1 / 2 : ℝ) ^ (N₀ / tMix) ≤ η / 2 := by
    rw [show N₀ / tMix = Nat.clog 2 (Nat.ceil (2 / η)) by
      dsimp only [N₀, burnInSteps]; exact Nat.mul_div_right _ htMix]
    have hreal : 2 / η ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 / η)) :=
      (Nat.le_ceil (2 / η)).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two (Nat.ceil (2 / η)))
    rw [one_div, inv_pow, ← one_div]
    calc (1 : ℝ) / (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 / η))
        ≤ (1 : ℝ) / (2 / η) := one_div_le_one_div_of_le (div_pos two_pos hη) hreal
      _ = η / 2 := by field_simp [hη.ne']
  have hbias := (abs_integral_evalEstimator_sub_policyAverageCost_le hν₀ hP hπ hPπ hr_mem hmix N₀
    hNeval_pos).trans hbias_pow
  have hmono : (policyEvalLaw hν₀ hP hπ).real
        {ω | η < |evalEstimator rStep N₀ N_eval ω - policyAverageCost rbar hPπ|} ≤
      (policyEvalLaw hν₀ hP hπ).real {ω | η / 2 ≤ |evalEstimator rStep N₀ N_eval ω -
        ∫ ω', evalEstimator rStep N₀ N_eval ω' ∂(policyEvalLaw hν₀ hP hπ)|} := by
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri := abs_sub_le (evalEstimator rStep N₀ N_eval ω)
      (∫ ω', evalEstimator rStep N₀ N_eval ω' ∂(policyEvalLaw hν₀ hP hπ))
      (policyAverageCost rbar hPπ)
    linarith [(abs_le.mp hbias).2]
  let νShift : Measure (S × A × S) :=
    ((evalKernel hP hπ ^ N₀ : Kernel (S × A × S) (S × A × S)) ∘ₘ evalInitMeasure hν₀ hP hπ)
  have hνShift_prob : IsProbabilityMeasure νShift := by dsimp only [νShift]; infer_instance
  let PShift := TauCeti.Probability.markovChainLaw νShift (evalKernel hP hπ)
  let f : (Fin N_eval → S × A × S) → ℝ :=
    fun w ↦ (N_eval : ℝ)⁻¹ * ∑ j : Fin N_eval, rStep (w j).1 (w j).2.1 (w j).2.2
  let c : Fin N_eval → ℝ := fun _ ↦ (N_eval : ℝ)⁻¹
  have hshift := markovChainLaw_map_shift (evalInitMeasure hν₀ hP hπ) (evalKernel hP hπ) N₀ N_eval
  have hmap_shift : Measurable (fun (ω : ℕ → S × A × S) (j : Fin N_eval) ↦ ω (N₀ + j.1)) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply (N₀ + j.1)
  have hmap_pref : Measurable (fun (ω : ℕ → S × A × S) (j : Fin N_eval) ↦ ω j.1) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1
  have hint_eq : ∫ ω, evalEstimator rStep N₀ N_eval ω ∂(policyEvalLaw hν₀ hP hπ) =
      ∫ ω, f (fun j : Fin N_eval ↦ ω j.1) ∂PShift := by
    have hf_meas : Measurable f := measurable_of_countable f
    have h1 : ∫ ω, f (fun j : Fin N_eval ↦ ω (N₀ + j.1)) ∂(policyEvalLaw hν₀ hP hπ) =
        ∫ y, f y ∂((policyEvalLaw hν₀ hP hπ).map (fun ω (j : Fin N_eval) ↦ ω (N₀ + j.1))) :=
      (integral_map hmap_shift.aemeasurable hf_meas.aestronglyMeasurable).symm
    have h2 : ∫ ω, f (fun j : Fin N_eval ↦ ω j.1) ∂PShift =
        ∫ y, f y ∂(PShift.map (fun ω (j : Fin N_eval) ↦ ω j.1)) :=
      (integral_map hmap_pref.aemeasurable hf_meas.aestronglyMeasurable).symm
    change ∫ ω, f (fun j : Fin N_eval ↦ ω (N₀ + j.1)) ∂(policyEvalLaw hν₀ hP hπ) = _
    rw [h1, policyEvalLaw_def, hshift]; exact h2.symm
  have hprob_eq :
      (policyEvalLaw hν₀ hP hπ).real {ω | η / 2 ≤ |evalEstimator rStep N₀ N_eval ω -
          ∫ ω', evalEstimator rStep N₀ N_eval ω' ∂(policyEvalLaw hν₀ hP hπ)|} =
        PShift.real {ω | η / 2 ≤ |f (fun j ↦ ω j) - ∫ ω', f (fun j ↦ ω' j) ∂PShift|} := by
    rw [hint_eq]
    let m0 := ∫ ω', f (fun j : Fin N_eval ↦ ω' j.1) ∂PShift
    let S0 : Set (Fin N_eval → S × A × S) := {y | η / 2 ≤ |f y - m0|}
    have hS0 : MeasurableSet S0 := MeasurableSet.of_discrete
    rw [show {ω : ℕ → S × A × S | η / 2 ≤ |evalEstimator rStep N₀ N_eval ω - m0|} =
          (fun ω (j : Fin N_eval) ↦ ω (N₀ + j.1)) ⁻¹' S0 from rfl,
      show {ω : ℕ → S × A × S | η / 2 ≤ |f (fun j ↦ ω j) - m0|} =
          (fun ω (j : Fin N_eval) ↦ ω j.1) ⁻¹' S0 from rfl,
      Measure.real_def, Measure.real_def, ← Measure.map_apply hmap_shift hS0,
      ← Measure.map_apply hmap_pref hS0, policyEvalLaw_def, hshift]
  have hbd : ∀ x y : Fin N_eval → S × A × S, ∀ i : Fin N_eval,
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i := by
    intro x y i hdiff
    have hsub : ∑ j : Fin N_eval,
        (rStep (x j).1 (x j).2.1 (x j).2.2 - rStep (y j).1 (y j).2.1 (y j).2.2) =
        rStep (x i).1 (x i).2.1 (x i).2.2 - rStep (y i).1 (y i).2.1 (y i).2.2 :=
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [hdiff j hj, sub_self])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [show f x - f y = (N_eval : ℝ)⁻¹ * ∑ j : Fin N_eval,
          (rStep (x j).1 (x j).2.1 (x j).2.2 - rStep (y j).1 (y j).2.1 (y j).2.2) by
        dsimp only [f]; rw [← mul_sub, ← Finset.sum_sub_distrib],
      hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNeval_real.le)]
    have hri : |rStep (x i).1 (x i).2.1 (x i).2.2 - rStep (y i).1 (y i).2.1 (y i).2.2| ≤ 1 := by
      have hx := hr_mem (x i).1 (x i).2.1 (x i).2.2
      have hy := hr_mem (y i).1 (y i).2.1 (y i).2.2
      exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    simpa only [c, mul_one] using mul_le_mul_of_nonneg_left hri (inv_nonneg.mpr hNeval_real.le)
  have hsum_c : ∑ j : Fin N_eval, c j ^ 2 = (N_eval : ℝ)⁻¹ := by
    simp only [c, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sq]; field_simp [hNeval_real.ne']
  have hsum_c_pos : 0 < ∑ j : Fin N_eval, c j ^ 2 := by
    rw [hsum_c]; exact inv_pos.mpr hNeval_real
  have hmcd := markovChainLaw_measureReal_abs_sub_integral_ge_le_of_mixingDist_le_quarter
    νShift (evalKernel hP hπ) (evalKernel_toReal_apply_singleton hP hπ)
    (Nat.succ_pos tMix) (mixingDist_evalTransitionMatrix_le hP hπ hPπ hmix)
    (fun _ ↦ inv_nonneg.mpr hNeval_real.le) hbd (by positivity : 0 ≤ η / 2) hsum_c_pos
  have hexp_le :
      2 * Real.exp (- 2 * (η / 2) ^ 2 /
          (9 * ((tMix + 1 : ℕ) : ℝ) * ∑ j : Fin N_eval, c j ^ 2)) ≤ δ' := by
    have hden_pos : 0 < 18 * ((tMix : ℝ) + 1) := by positivity
    have hceil : 18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2 ≤ (N_eval : ℝ) := by
      have h1 := Nat.le_ceil (18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2)
      dsimp only [N_eval, evalSampleCount]
      have h2 : (Nat.ceil (18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2) : ℝ) ≤
          (Nat.ceil (18 * ((tMix : ℝ) + 1) * Real.log (2 / δ') / η ^ 2) + 1 : ℕ) := by
        exact_mod_cast Nat.le_succ _
      linarith
    have hlog_le : Real.log (2 / δ') ≤ (N_eval : ℝ) * η ^ 2 / (18 * ((tMix : ℝ) + 1)) := by
      rw [le_div_iff₀ hden_pos]; linarith [(div_le_iff₀ (sq_pos_of_pos hη)).mp hceil]
    have hneg : - 2 * (η / 2) ^ 2 / (9 * ((tMix + 1 : ℕ) : ℝ) * ∑ j : Fin N_eval, c j ^ 2) ≤
        Real.log (δ' / 2) := by
      rw [hsum_c, Nat.cast_add, Nat.cast_one,
        show - 2 * (η / 2) ^ 2 / (9 * ((tMix : ℝ) + 1) * (N_eval : ℝ)⁻¹) =
          - ((N_eval : ℝ) * η ^ 2 / (18 * ((tMix : ℝ) + 1))) by
            field_simp [hNeval_real.ne', hden_pos.ne']; ring,
        show Real.log (δ' / 2) = - Real.log (2 / δ') by rw [← Real.log_inv, inv_div]]
      linarith
    calc 2 * Real.exp (- 2 * (η / 2) ^ 2 /
            (9 * ((tMix + 1 : ℕ) : ℝ) * ∑ j : Fin N_eval, c j ^ 2))
        ≤ 2 * Real.exp (Real.log (δ' / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by norm_num)
      _ = δ' := by rw [Real.exp_log (half_pos hδ'.1)]; ring
  exact hmono.trans (hprob_eq ▸ hmcd.trans hexp_le)

end ShiftAndSampleComplexity

end Papers.arxiv_2110_12929
