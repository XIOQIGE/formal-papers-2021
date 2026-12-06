module

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2111_05821.CollectiveDynamics

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists

/-!
# Cooperative Discrete-Time Kalman Filtering and Observability of MQS

Formalization of Section 4 (`State Estimation of MQS`) of Hamid Emadi, Harshvardhan Uppaluru,
Hashem Ashrafiuon, and Hossein Rastgoftar, *Collision-Free Continuum Deformation Coordination of
a Multi-Quadcopter System Using Cooperative Localization* (`arXiv:2111.05821`, 2021-11-10):

1. **Euler-discretized collective state-space model**: `discreteSysF` (`Δt • A_SYS + I`) and
   `discreteSysG` (`Δt • B_SYS`) with `_def`, `_apply`, and `_mulVec` APIs.
2. **Continuous and discrete observability**: `isObservable_collectiveSysA`,
   `isObservable_discreteSysF`, and full observability rank `12 * (3 + m)` under
   `IsLeaderReachableByNbr`, plus an isolated-follower sharpness counterexample
   (`not_isObservable_of_isolated_follower`).
3. **General linear state-space estimation error, unbiasedness, and covariance tracking**:
   coordinatewise `MemLp · 2 P`, recursive error dynamics `stateEstError` and `predEstError`,
   uncorrelatedness with future process and measurement noises, zero-mean unbiasedness, and exact
   covariance tracking under `IsWellPosedStateSpaceCov` and `IsSecondOrderRealization` (plus
   `IsGaussianRealization`).
4. **MQS discrete-time Kalman filter recursion**: `mqsStateTrajectory`, `mqsMeasurementSeq`,
   `mqsFilteredCov`, `mqsPredictedCov`, `mqsInnovCov`, `mqsKalmanGain`, `mqsFilteredState`,
   `mqsPredictedState`, `mqsSeqInnovation`, `mqsStateEstError`, `mqsPredEstError`, positivity,
   invertibility, Joseph form, Riccati step, precision form, `MemLp`, unbiasedness, and
   covariance tracking.
5. **Source erratum 3 (`literalMeasurementSeq`, `erratum_literalMeasEq_biased_innovation`)**:
   Gaussian counterexample showing the literal Eq. (17) measurement `C_SYS *ᵥ x_{[k]} + ν_{[k]}`
   produces biased innovations and a mismatched covariance, whereas `mqsMeasurementSeq` yields
   zero-mean innovations with covariance `mqsInnovCov`.
6. **Non-vacuity witness**: joint construction of a `[Nontrivial]` Gaussian probability space on
   `(witnessLeaders, witnessFollowers, witnessNbr, K = (10, 35, 50, 35), Δt = 0.01,
   Q = 0.01 • 1, R = 0.01 • 1)`.

## Main declarations

- `Papers.arxiv_2111_05821.discreteSysF`, `Papers.arxiv_2111_05821.discreteSysG`,
  `Papers.arxiv_2111_05821.discreteSysF_mulVec`, `Papers.arxiv_2111_05821.discreteSysG_mulVec`
- `Papers.arxiv_2111_05821.isObservable_collectiveSysA`,
  `Papers.arxiv_2111_05821.isObservable_discreteSysF`,
  `Papers.arxiv_2111_05821.observabilityRank_collectiveSysA`,
  `Papers.arxiv_2111_05821.observabilityRank_discreteSysF`,
  `Papers.arxiv_2111_05821.observabilityRank_collectiveSysA_eq_card_iff_isObservable`,
  `Papers.arxiv_2111_05821.observabilityRank_discreteSysF_eq_card_iff_isObservable`,
  `Papers.arxiv_2111_05821.not_isObservable_of_isolated_follower`
- `Papers.arxiv_2111_05821.stateEstError`, `Papers.arxiv_2111_05821.predEstError`,
  `Papers.arxiv_2111_05821.predEstError_eq`,
  `Papers.arxiv_2111_05821.seqInnovation_eq_predEstError`,
  `Papers.arxiv_2111_05821.stateEstError_succ`,
  `Papers.arxiv_2111_05821.stateEstError_succ_expanded`,
  `Papers.arxiv_2111_05821.memLp_filteredState`, `Papers.arxiv_2111_05821.memLp_predictedState`,
  `Papers.arxiv_2111_05821.memLp_stateEstError`, `Papers.arxiv_2111_05821.memLp_predEstError`,
  `Papers.arxiv_2111_05821.memLp_seqInnovation`,
  `Papers.arxiv_2111_05821.vecMean_stateEstError_eq_zero`,
  `Papers.arxiv_2111_05821.vecCov_stateEstError_eq_filteredCov`,
  `Papers.arxiv_2111_05821.isVecUncorrelated_stateEstError_processNoise`,
  `Papers.arxiv_2111_05821.isVecUncorrelated_stateEstError_measNoise`,
  `Papers.arxiv_2111_05821.vecMean_predEstError_eq_zero`,
  `Papers.arxiv_2111_05821.vecCov_predEstError_eq_predictedCov`,
  `Papers.arxiv_2111_05821.vecMean_seqInnovation_eq_zero`,
  `Papers.arxiv_2111_05821.vecCov_seqInnovation_eq_seqInnovCov`
- `Papers.arxiv_2111_05821.mqsStateTrajectory`, `Papers.arxiv_2111_05821.mqsMeasurementSeq`,
  `Papers.arxiv_2111_05821.mqsFilteredCov`, `Papers.arxiv_2111_05821.mqsPredictedCov`,
  `Papers.arxiv_2111_05821.mqsInnovCov`, `Papers.arxiv_2111_05821.mqsKalmanGain`,
  `Papers.arxiv_2111_05821.mqsFilteredState`, `Papers.arxiv_2111_05821.mqsPredictedState`,
  `Papers.arxiv_2111_05821.mqsSeqInnovation`, `Papers.arxiv_2111_05821.mqsStateEstError`,
  `Papers.arxiv_2111_05821.mqsPredEstError`,
  `Papers.arxiv_2111_05821.posSemidef_mqsFilteredCov`,
  `Papers.arxiv_2111_05821.posSemidef_mqsPredictedCov`,
  `Papers.arxiv_2111_05821.posDef_mqsInnovCov`,
  `Papers.arxiv_2111_05821.isUnit_mqsInnovCov`,
  `Papers.arxiv_2111_05821.mqsFilteredCov_succ_eq_joseph`,
  `Papers.arxiv_2111_05821.mqsPredictedCov_succ_eq_kalmanCovarianceStep`,
  `Papers.arxiv_2111_05821.mqsFilteredCov_succ_eq_inv_precision`,
  `Papers.arxiv_2111_05821.mqsKalmanGain_eq_filteredCov_succ_mul_inv`
- `Papers.arxiv_2111_05821.exists_isGaussianRealization_of_isWellPosedStateSpaceCov`,
  `Papers.arxiv_2111_05821.literalMeasurementSeq`,
  `Papers.arxiv_2111_05821.erratum_literalMeasEq_biased_innovation`,
  `Papers.arxiv_2111_05821.witness_mqs_kalman_estimation`

## Source correspondence

- `mainECC.tex`, Section 4
  (State Estimation of MQS, lines 358–376): discrete model
  (discrete network state space, lines 363–366) and Kalman filter recursions
  (lines 368–375, with `R k` indexing measurement noise covariance at filter step `k + 1`).

## Formalization Notes

- **Erratum 3 (`literalMeasurementSeq`, `erratum_literalMeasEq_biased_innovation`,
  `mainECC.tex:365, 372`)**: line 365 states `y_{[k+1]} = C_{SYS} x_{[k]} + ν_{[k]}`, whereas
  line 372 forms the innovation `y_{[k+1]} - C_{SYS} x^-_{[k+1]}` against `x^-_{[k+1]}`. Using
  `x_{[k]}` introduces nonzero innovation mean bias and a mismatched covariance; using
  `y_{[k+1]} = C_{SYS} x_{[k+1]} + ν_{[k]}` yields centered innovations with covariance
  `mqsInnovCov`. Lines 369 and 372 also omit subscripts on `A`, `Q_{[]k]}`, and `C`, and line 375
  reverses the words "prior" and "posterior".
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2111_05821

section DiscreteStateSpace

/-- Euler-discretized collective state-transition matrix `F = Δt • A_SYS + I` (Eq. 16). -/
def discreteSysF {m : ℕ} (Δt K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ :=
  Δt • collectiveSysA K₁ K₂ K₃ K₄ W₀ + 1

lemma discreteSysF_def {m : ℕ} (Δt K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    discreteSysF Δt K₁ K₂ K₃ K₄ W₀ = Δt • collectiveSysA K₁ K₂ K₃ K₄ W₀ + 1 := by rfl

@[simp, grind =] theorem discreteSysF_apply {m : ℕ} (Δt K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (i j : Fin 4 × (Fin 3 × AgentIdx m)) :
    discreteSysF Δt K₁ K₂ K₃ K₄ W₀ i j =
      Δt * collectiveSysA K₁ K₂ K₃ K₄ W₀ i j + if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [discreteSysF_def, h]

/-- Matrix-vector action of `discreteSysF`: `F *ᵥ v = Δt • (A_SYS *ᵥ v) + v`. -/
theorem discreteSysF_mulVec {m : ℕ} (Δt K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (v : Fin 4 × (Fin 3 × AgentIdx m) → ℝ) :
    discreteSysF Δt K₁ K₂ K₃ K₄ W₀ *ᵥ v = Δt • (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ v) + v := by
  rw [discreteSysF_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Euler-discretized collective input matrix `G = Δt • B_SYS` (Eq. 16). -/
def discreteSysG (Δt K₁ K₂ K₃ K₄ : ℝ) (m : ℕ) :
    Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × Fin 3)) ℝ :=
  Δt • collectiveSysB K₁ K₂ K₃ K₄ m

lemma discreteSysG_def (Δt K₁ K₂ K₃ K₄ : ℝ) (m : ℕ) :
    discreteSysG Δt K₁ K₂ K₃ K₄ m = Δt • collectiveSysB K₁ K₂ K₃ K₄ m := by rfl

@[simp, grind =] theorem discreteSysG_apply (Δt K₁ K₂ K₃ K₄ : ℝ) (m : ℕ)
    (i : Fin 4 × (Fin 3 × AgentIdx m)) (j : Fin 4 × (Fin 3 × Fin 3)) :
    discreteSysG Δt K₁ K₂ K₃ K₄ m i j = Δt * collectiveSysB K₁ K₂ K₃ K₄ m i j := by rfl

/-- Matrix-vector action of `discreteSysG`: `G *ᵥ v = Δt • (B_SYS *ᵥ v)`. -/
theorem discreteSysG_mulVec (Δt K₁ K₂ K₃ K₄ : ℝ) (m : ℕ) (v : Fin 4 × (Fin 3 × Fin 3) → ℝ) :
    discreteSysG Δt K₁ K₂ K₃ K₄ m *ᵥ v = Δt • (collectiveSysB K₁ K₂ K₃ K₄ m *ᵥ v) := by
  rw [discreteSysG_def, Matrix.smul_mulVec]

end DiscreteStateSpace

section CollectiveObservability

/-- The continuous-time collective pair `(A_SYS, C_SYS)` is observable under
`IsLeaderReachableByNbr nbr`. -/
theorem isObservable_collectiveSysA {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    {nbr : Fin m → Fin 3 → AgentIdx m} (hreach : IsLeaderReachableByNbr nbr) :
    Matrix.IsObservable (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) :=
  Matrix.isObservable_iff_forall_eq_zero.mpr fun _ hx ↦
    measMatrixC_mulVec_eq_zero hreach (by simpa using hx 0)

/-- The Euler-discretized collective pair `(discreteSysF, C_SYS)` is observable under
`IsLeaderReachableByNbr nbr`. -/
theorem isObservable_discreteSysF {m : ℕ} (Δt K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    {nbr : Fin m → Fin 3 → AgentIdx m} (hreach : IsLeaderReachableByNbr nbr) :
    Matrix.IsObservable (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) :=
  Matrix.isObservable_iff_forall_eq_zero.mpr fun _ hx ↦
    measMatrixC_mulVec_eq_zero hreach (by simpa using hx 0)

private lemma card_collectiveState (m : ℕ) :
    Fintype.card (Fin 4 × (Fin 3 × AgentIdx m)) = 12 * (3 + m) := by
  simp [Fintype.card_sum]; ring

/-- Under `IsLeaderReachableByNbr nbr`, `(A_SYS, C_SYS)` has observability rank `12 * (3 + m)`. -/
theorem observabilityRank_collectiveSysA {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) {nbr : Fin m → Fin 3 → AgentIdx m}
    (hreach : IsLeaderReachableByNbr nbr) :
    Matrix.observabilityRank (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) = 12 * (3 + m) := by
  rw [← card_collectiveState m, Matrix.observabilityRank_eq_card_iff_isObservable]
  exact isObservable_collectiveSysA K₁ K₂ K₃ K₄ W₀ hreach

/-- Under `IsLeaderReachableByNbr nbr`, `(discreteSysF, C_SYS)` has observability rank
`12 * (3 + m)`. -/
theorem observabilityRank_discreteSysF {m : ℕ} (Δt K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) {nbr : Fin m → Fin 3 → AgentIdx m}
    (hreach : IsLeaderReachableByNbr nbr) :
    Matrix.observabilityRank (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) =
      12 * (3 + m) := by
  rw [← card_collectiveState m, Matrix.observabilityRank_eq_card_iff_isObservable]
  exact isObservable_discreteSysF Δt K₁ K₂ K₃ K₄ W₀ hreach

/-- Full observability rank `12 * (3 + m)` equivalence for `(A_SYS, C_SYS)`. -/
theorem observabilityRank_collectiveSysA_eq_card_iff_isObservable {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (nbr : Fin m → Fin 3 → AgentIdx m) :
    Matrix.observabilityRank (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) = 12 * (3 + m) ↔
      Matrix.IsObservable (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) := by
  rw [← card_collectiveState m]; exact Matrix.observabilityRank_eq_card_iff_isObservable _ _

/-- Full observability rank `12 * (3 + m)` equivalence for `(discreteSysF, C_SYS)`. -/
theorem observabilityRank_discreteSysF_eq_card_iff_isObservable {m : ℕ} (Δt K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (nbr : Fin m → Fin 3 → AgentIdx m) :
    Matrix.observabilityRank (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) = 12 * (3 + m) ↔
      Matrix.IsObservable (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) := by
  rw [← card_collectiveState m]; exact Matrix.observabilityRank_eq_card_iff_isObservable _ _

private lemma collectiveSysA_preserves_isolated_support {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (i₀ : Fin m) {x : Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
    (hx : ∀ r c a, a ≠ Sum.inr i₀ → x (r, (c, a)) = 0) :
    ∀ r c a, a ≠ Sum.inr i₀ → (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ x) (r, (c, a)) = 0 := by
  intro r c a ha; rw [collectiveSysA_mulVec]; fin_cases r
  · exact hx 1 c a ha
  · exact hx 2 c a ha
  · exact hx 3 c a ha
  · have hM : ∀ q : Fin 4,
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian W₀) *ᵥ
          fun j ↦ x (q, j)) (c, a) = 0 := fun q ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hc'.symm])
        (fun hc ↦ (hc (Finset.mem_univ c)).elim)]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : b = Sum.inr i₀
      · subst hb; rcases a with j | i
        · simp
        · have hne : i ≠ i₀ := fun h ↦ ha (congrArg Sum.inr h); simp [hne]
      · rw [hx q c b hb, mul_zero]
    simp [hM]

private lemma discreteSysF_preserves_isolated_support {m : ℕ} (Δt K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (i₀ : Fin m) {x : Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
    (hx : ∀ r c a, a ≠ Sum.inr i₀ → x (r, (c, a)) = 0) :
    ∀ r c a, a ≠ Sum.inr i₀ → (discreteSysF Δt K₁ K₂ K₃ K₄ W₀ *ᵥ x) (r, (c, a)) = 0 := by
  intro r c a ha
  rw [discreteSysF_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    collectiveSysA_preserves_isolated_support K₁ K₂ K₃ K₄ W₀ i₀ hx r c a ha, hx r c a ha,
    mul_zero, zero_add]

/-- Non-reachability sharpness counterexample: for every `m ≥ 1`, isolating follower `0`
(`nbr 0 _ = Sum.inr 0`, all other followers observing leader `0`) violates `IsLeaderReachableByNbr`
and causes both `(A_SYS, C_SYS)` and `(discreteSysF, C_SYS)` to fail `Matrix.IsObservable` and have
observability rank `< 12 * (3 + m)` for all `Δt, K₁, K₂, K₃, K₄`, and `W₀`. -/
theorem not_isObservable_of_isolated_follower {m : ℕ} (hm : 1 ≤ m) (Δt K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    let i₀ : Fin m := ⟨0, hm⟩
    let nbr : Fin m → Fin 3 → AgentIdx m := fun i _ ↦ if i = i₀ then Sum.inr i₀ else Sum.inl 0
    ¬ IsLeaderReachableByNbr nbr ∧ measMatrixC nbr ≠ 0 ∧
      ¬ Matrix.IsObservable (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) ∧
      ¬ Matrix.IsObservable (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) ∧
      Matrix.observabilityRank (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) < 12 * (3 + m) ∧
      Matrix.observabilityRank (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) <
        12 * (3 + m) := by
  intro i₀ nbr
  let x₀ : Fin 4 × (Fin 3 × AgentIdx m) → ℝ := fun (_, (_, a)) ↦ if a = Sum.inr i₀ then 1 else 0
  have hx₀_supp : ∀ r c a, a ≠ Sum.inr i₀ → x₀ (r, (c, a)) = 0 :=
    fun _ _ _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun h (0, (0, Sum.inr i₀)); simp [x₀] at h1
  have hC_supp : ∀ {x : Fin 4 × (Fin 3 × AgentIdx m) → ℝ},
      (∀ r c a, a ≠ Sum.inr i₀ → x (r, (c, a)) = 0) → measMatrixC nbr *ᵥ x = 0 := by
    intro x hx; ext ⟨r, c, row⟩; rw [measMatrixC_mulVec_apply, Pi.zero_apply]
    rcases row with j | ⟨i, k⟩
    · rw [measMatrixC₀_mulVec_inl]; exact hx r c (Sum.inl j) Sum.inl_ne_inr
    · rw [measMatrixC₀_mulVec_inr]
      by_cases hi : i = i₀
      · subst hi; simp [nbr]
      · have hnbr : nbr i k = Sum.inl 0 := by simp [nbr, hi]
        rw [hnbr, hx r c (Sum.inl 0) Sum.inl_ne_inr,
          hx r c (Sum.inr i) (fun h ↦ hi (Sum.inr.inj h)), sub_zero]
  have hNotReach : ¬ IsLeaderReachableByNbr nbr := fun hreach ↦ by
    obtain ⟨_, hj⟩ := (isLeaderReachableByNbr_iff nbr).mp hreach i₀
    have hfixed : ∀ {u v : AgentIdx m}, Relation.ReflTransGen
        (fun a b ↦ ∃ (fi : Fin m) (k : Fin 3), b = Sum.inr fi ∧ a = nbr fi k) u v →
        v = Sum.inr i₀ → u = Sum.inr i₀ := fun huv hv ↦ by
      induction huv with
      | refl => exact hv
      | @tail _ _ _ hbc ih =>
        rcases hbc with ⟨fi, _, rfl, rfl⟩; obtain rfl := Sum.inr.inj hv; exact ih (by simp [nbr])
    exact Sum.inl_ne_inr (hfixed hj rfl)
  have hC_ne : measMatrixC nbr ≠ 0 := fun h0 ↦ by
    let eL : Fin 4 × (Fin 3 × AgentIdx m) → ℝ := fun (_, (_, a)) ↦ if a = Sum.inl 0 then 1 else 0
    have h1 := congrFun (congrArg (fun M ↦ M *ᵥ eL) h0) (0, (0, Sum.inl 0))
    rw [Matrix.zero_mulVec, measMatrixC_mulVec_apply, measMatrixC₀_mulVec_inl] at h1
    simp [eL] at h1
  have hNotObsA : ¬ Matrix.IsObservable (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) := by
    intro hObs; apply hx₀_ne
    refine (Matrix.isObservable_iff_forall_eq_zero.mp hObs) x₀ fun k ↦ ?_
    rw [← Matrix.mulVec_mulVec]; refine hC_supp ?_
    induction k with
    | zero => simpa using hx₀_supp
    | succ k ih => simpa only [pow_succ', Matrix.mulVec_mulVec] using
        collectiveSysA_preserves_isolated_support K₁ K₂ K₃ K₄ W₀ i₀ ih
  have hNotObsF : ¬ Matrix.IsObservable (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) := by
    intro hObs; apply hx₀_ne
    refine (Matrix.isObservable_iff_forall_eq_zero.mp hObs) x₀ fun k ↦ ?_
    rw [← Matrix.mulVec_mulVec]; refine hC_supp ?_
    induction k with
    | zero => simpa using hx₀_supp
    | succ k ih => simpa only [pow_succ', Matrix.mulVec_mulVec] using
        discreteSysF_preserves_isolated_support Δt K₁ K₂ K₃ K₄ W₀ i₀ ih
  have hRankA : Matrix.observabilityRank (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) <
      12 * (3 + m) := by
    have hle := Matrix.observabilityRank_le (collectiveSysA K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr)
    rw [card_collectiveState m] at hle
    exact lt_of_le_of_ne hle fun heq ↦ hNotObsA
      ((observabilityRank_collectiveSysA_eq_card_iff_isObservable K₁ K₂ K₃ K₄ W₀ nbr).mp heq)
  have hRankF : Matrix.observabilityRank (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) <
      12 * (3 + m) := by
    have hle := Matrix.observabilityRank_le (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr)
    rw [card_collectiveState m] at hle
    exact lt_of_le_of_ne hle fun heq ↦ hNotObsF
      ((observabilityRank_discreteSysF_eq_card_iff_isObservable Δt K₁ K₂ K₃ K₄ W₀ nbr).mp heq)
  exact ⟨hNotReach, hC_ne, hNotObsA, hNotObsF, hRankA, hRankF⟩

end CollectiveObservability

section GeneralKalmanErrorTracking

open MeasureTheory ProbabilityTheory

section ErrorDefsAndIdentities

variable {nx nu nw nz Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]
  (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
  (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
  (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (x₀ : Ω → nx → ℝ)
  (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ)

/-- Filtered state estimation error `e_k(ω) = x_k(ω) - x̂_{k|k}(z(ω))`. -/
noncomputable def stateEstError (k : ℕ) (ω : Ω) : nx → ℝ :=
  stateTrajectory F B u G x₀ w k ω -
    filteredState m₀ P₀ F B u G Θ H R (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k
lemma stateEstError_def : stateEstError m₀ P₀ F B u G Θ H R x₀ w v =
    fun k ω ↦ stateTrajectory F B u G x₀ w k ω -
      filteredState m₀ P₀ F B u G Θ H R (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k := by rfl
@[simp, grind =] theorem stateEstError_zero (ω : Ω) :
    stateEstError m₀ P₀ F B u G Θ H R x₀ w v 0 ω = x₀ ω - m₀ := by rfl

/-- One-step-ahead prediction error `e^-_{k+1}(ω) = x_{k+1}(ω) - x̂_{k+1|k}(z(ω))`. -/
noncomputable def predEstError (k : ℕ) (ω : Ω) : nx → ℝ :=
  stateTrajectory F B u G x₀ w (k + 1) ω -
    predictedState m₀ P₀ F B u G Θ H R (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k
lemma predEstError_def : predEstError m₀ P₀ F B u G Θ H R x₀ w v =
    fun k ω ↦ stateTrajectory F B u G x₀ w (k + 1) ω -
      predictedState m₀ P₀ F B u G Θ H R (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k := by rfl

/-- Prediction error recursion: `e^-_{k+1}(ω) = F_k *ᵥ e_k(ω) + G_k *ᵥ w_k(ω)`. -/
theorem predEstError_eq (k : ℕ) (ω : Ω) :
    predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω =
      F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + G k *ᵥ w k ω := by
  rw [predEstError_def, stateEstError_def]; dsimp only
  rw [stateTrajectory_succ, predictedState_apply, Matrix.mulVec_sub]; abel

/-- Innovation decomposition: `seqInnovation ... k = H_k *ᵥ e^-_{k+1}(ω) + v_k(ω)`. -/
theorem seqInnovation_eq_predEstError (k : ℕ) (ω : Ω) :
    seqInnovation m₀ P₀ F B u G Θ H R (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k =
      H k *ᵥ predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + v k ω := by
  rw [seqInnovation_apply, measurementSeq_apply, predEstError_def]; dsimp only
  rw [Matrix.mulVec_sub]; abel

/-- Filtered estimation-error measurement update:
`e_{k+1}(ω) = (1 - K_k * H_k) *ᵥ e^-_{k+1}(ω) - K_k *ᵥ v_k(ω)`. -/
theorem stateEstError_succ (k : ℕ) (ω : Ω) :
    stateEstError m₀ P₀ F B u G Θ H R x₀ w v (k + 1) ω =
      ((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k) *ᵥ
          predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω -
        seqKalmanGain P₀ F G Θ H R k *ᵥ v k ω := by
  rw [stateEstError_def]; dsimp only
  rw [filteredState_succ, seqInnovation_eq_predEstError, Matrix.mulVec_add, Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, predEstError_def]; dsimp only; abel

/-- Full one-step closed-loop recursion for the Kalman filtered estimation error. -/
theorem stateEstError_succ_expanded (k : ℕ) (ω : Ω) :
    stateEstError m₀ P₀ F B u G Θ H R x₀ w v (k + 1) ω =
      ((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k) *ᵥ
          (F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + G k *ᵥ w k ω) -
        seqKalmanGain P₀ F G Θ H R k *ᵥ v k ω := by
  rw [stateEstError_succ, predEstError_eq]

end ErrorDefsAndIdentities

section ErrorMemLp

variable {nx nu nw nz Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
  (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
  (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) {x₀ : Ω → nx → ℝ}
  {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}

/-- Coordinatewise `L²(P)` membership of `stateEstError`. -/
theorem memLp_stateEstError (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 P)
    (k : ℕ) (i : nx) :
    MemLp (fun ω ↦ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω i) 2 P := by
  induction k generalizing i with
  | zero => exact (hx₀ i).sub (memLp_const (m₀ i))
  | succ k ih =>
    have hsucc : (fun ω ↦ stateEstError m₀ P₀ F B u G Θ H R x₀ w v (k + 1) ω i) =
        fun ω ↦ (((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k) *ᵥ
          (F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + G k *ᵥ w k ω) -
          seqKalmanGain P₀ F G Θ H R k *ᵥ v k ω) i :=
      funext fun ω ↦ congrFun (stateEstError_succ_expanded m₀ P₀ F B u G Θ H R x₀ w v k ω) i
    rw [hsucc]
    have hpred : ∀ j, MemLp (fun ω ↦ (F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω +
        G k *ᵥ w k ω) j) 2 P := fun j ↦ (memLp_mulVec (F k) ih j).add (memLp_mulVec (G k) (hw k) j)
    exact (memLp_mulVec ((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k) hpred i).sub
      (memLp_mulVec (seqKalmanGain P₀ F G Θ H R k) (hv k) i)

/-- Coordinatewise `L²(P)` membership of `predEstError`. -/
theorem memLp_predEstError (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 P)
    (k : ℕ) (i : nx) :
    MemLp (fun ω ↦ predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω i) 2 P := by
  have hpe : (fun ω ↦ predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω i) =
      fun ω ↦ (F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + G k *ᵥ w k ω) i :=
    funext fun ω ↦ congrFun (predEstError_eq m₀ P₀ F B u G Θ H R x₀ w v k ω) i
  rw [hpe]
  exact (memLp_mulVec (F k) (memLp_stateEstError m₀ P₀ F B u G Θ H R hx₀ hw hv k) i).add
    (memLp_mulVec (G k) (hw k) i)

/-- Coordinatewise `L²(P)` membership of `filteredState`. -/
theorem memLp_filteredState (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 P)
    (k : ℕ) (i : nx) :
    MemLp (fun ω ↦ filteredState m₀ P₀ F B u G Θ H R
      (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k i) 2 P := by
  have heq : (fun ω ↦ filteredState m₀ P₀ F B u G Θ H R
        (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k i) =
      fun ω ↦ stateTrajectory F B u G x₀ w k ω i -
        stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω i := by
    ext ω; rw [stateEstError_def]; simp
  rw [heq]
  exact (memLp_stateTrajectory F B u G hx₀ hw k i).sub
    (memLp_stateEstError m₀ P₀ F B u G Θ H R hx₀ hw hv k i)

/-- Coordinatewise `L²(P)` membership of `predictedState`. -/
theorem memLp_predictedState (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 P)
    (k : ℕ) (i : nx) :
    MemLp (fun ω ↦ predictedState m₀ P₀ F B u G Θ H R
      (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k i) 2 P := by
  have heq : (fun ω ↦ predictedState m₀ P₀ F B u G Θ H R
        (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k i) =
      fun ω ↦ (F k *ᵥ filteredState m₀ P₀ F B u G Θ H R
        (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k + B k *ᵥ u k) i := by
    ext ω; rw [predictedState_apply]
  rw [heq]
  exact (memLp_mulVec (F k) (memLp_filteredState m₀ P₀ F B u G Θ H R hx₀ hw hv k) i).add
    (memLp_const ((B k *ᵥ u k) i))

/-- Coordinatewise `L²(P)` membership of `seqInnovation`. -/
theorem memLp_seqInnovation (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 P)
    (k : ℕ) (i : nz) :
    MemLp (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
      (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k i) 2 P := by
  have heq : (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
        (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k i) =
      fun ω ↦ (H k *ᵥ predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + v k ω) i :=
    funext fun ω ↦ congrFun (seqInnovation_eq_predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω) i
  rw [heq]
  exact (memLp_mulVec (H k) (memLp_predEstError m₀ P₀ F B u G Θ H R hx₀ hw hv k) i).add (hv k i)

end ErrorMemLp

section ErrorSecondOrderMoments

variable {nx nw nz nu Ω : Type*} [Fintype nx] [Fintype nw] [Fintype nz] [Fintype nu]
  [DecidableEq nx] [DecidableEq nz] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
  (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ}
  (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} {x₀ : Ω → nx → ℝ}
  {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}

private lemma stateEstError_inductive_moments (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecMean P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) = 0 ∧
      vecCov P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) = filteredCov P₀ F G Θ H R k ∧
      (∀ m, k ≤ m → IsVecUncorrelated P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) (w m)) ∧
      (∀ m, k ≤ m → IsVecUncorrelated P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) (v m)) := by
  rcases hSO with ⟨hx₀, hw, hv, hx₀m, hwm, hvm, hx₀c, hwc, hvc, hx₀w, hx₀v, hwv, hww, hvv⟩
  induction k with
  | zero =>
    have h0 : stateEstError m₀ P₀ F B u G Θ H R x₀ w v 0 = fun ω ↦ x₀ ω - m₀ := rfl
    rw [h0]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [vecMean_sub (fun i ↦ (hx₀ i).integrable one_le_two) (fun i ↦ integrable_const (m₀ i)),
        vecMean_const, hx₀m, sub_self]
    · rw [vecCov_sub_const (fun i ↦ (hx₀ i).integrable one_le_two), hx₀c, filteredCov_zero]
    · exact fun m _ ↦ isVecUncorrelated_sub_left hx₀ (fun _ ↦ memLp_const _) (hw m) (hx₀w m)
        (isVecUncorrelated_const_left m₀ (w m))
    · exact fun m _ ↦ isVecUncorrelated_sub_left hx₀ (fun _ ↦ memLp_const _) (hv m) (hx₀v m)
        (isVecUncorrelated_const_left m₀ (v m))
  | succ k ih =>
    rcases ih with ⟨hmean_k, hcov_k, huw_k, huv_k⟩
    have hmem_k := memLp_stateEstError m₀ P₀ F B u G Θ H R hx₀ hw hv k
    have hmem_pred := memLp_predEstError m₀ P₀ F B u G Θ H R hx₀ hw hv k
    have hpred_eq : predEstError m₀ P₀ F B u G Θ H R x₀ w v k =
        fun ω ↦ F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + G k *ᵥ w k ω :=
      funext (predEstError_eq m₀ P₀ F B u G Θ H R x₀ w v k)
    have hpred_cov :
        vecCov P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) = predictedCov P₀ F G Θ H R k := by
      rw [hpred_eq, vecCov_add_of_isVecUncorrelated (memLp_mulVec (F k) hmem_k)
        (memLp_mulVec (G k) (hw k)) (isVecUncorrelated_mulVec_right (memLp_mulVec (F k) hmem_k)
          (hw k) (isVecUncorrelated_mulVec_left hmem_k (hw k) (huw_k k le_rfl) (F k)) (G k)),
        vecCov_mulVec (F k) hmem_k, vecCov_mulVec (G k) (hw k), hcov_k, hwc k,
        predictedCov_apply, kalmanTimeUpdateCov_def]
    have hpred_mean : vecMean P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) = 0 := by
      rw [hpred_eq, vecMean_add (fun i ↦ ((memLp_mulVec (F k) hmem_k) i).integrable one_le_two)
        (fun i ↦ ((memLp_mulVec (G k) (hw k)) i).integrable one_le_two),
        vecMean_mulVec (F k) (fun i ↦ (hmem_k i).integrable one_le_two),
        vecMean_mulVec (G k) (fun i ↦ (hw k i).integrable one_le_two),
        hmean_k, hwm k, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have hpred_w : ∀ m, k + 1 ≤ m →
        IsVecUncorrelated P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) (w m) := fun m hm ↦ by
      rw [hpred_eq]
      exact isVecUncorrelated_add_left (memLp_mulVec (F k) hmem_k) (memLp_mulVec (G k) (hw k))
        (hw m) (isVecUncorrelated_mulVec_left hmem_k (hw m) (huw_k m (Nat.le_of_succ_le hm)) (F k))
        (isVecUncorrelated_mulVec_left (hw k) (hw m) (hww k m (Nat.ne_of_lt hm)) (G k))
    have hpred_v : ∀ m, k ≤ m →
        IsVecUncorrelated P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) (v m) := fun m hm ↦ by
      rw [hpred_eq]
      exact isVecUncorrelated_add_left (memLp_mulVec (F k) hmem_k) (memLp_mulVec (G k) (hw k))
        (hv m) (isVecUncorrelated_mulVec_left hmem_k (hv m) (huv_k m hm) (F k))
        (isVecUncorrelated_mulVec_left (hw k) (hv m) (hwv k m) (G k))
    set A := (1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k
    set K := seqKalmanGain P₀ F G Θ H R k
    have hsucc_eq : stateEstError m₀ P₀ F B u G Θ H R x₀ w v (k + 1) =
        fun ω ↦ A *ᵥ predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω - K *ᵥ v k ω :=
      funext (stateEstError_succ m₀ P₀ F B u G Θ H R x₀ w v k)
    have hsucc_add : stateEstError m₀ P₀ F B u G Θ H R x₀ w v (k + 1) =
        fun ω ↦ A *ᵥ predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + (-K) *ᵥ v k ω := by
      ext ω i; rw [congrFun (congrFun hsucc_eq ω) i, Pi.sub_apply, Pi.add_apply,
        Matrix.neg_mulVec, Pi.neg_apply, sub_eq_add_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsucc_eq, vecMean_sub (fun i ↦ ((memLp_mulVec A hmem_pred) i).integrable one_le_two)
        (fun i ↦ ((memLp_mulVec K (hv k)) i).integrable one_le_two),
        vecMean_mulVec A (fun i ↦ (hmem_pred i).integrable one_le_two),
        vecMean_mulVec K (fun i ↦ (hv k i).integrable one_le_two),
        hpred_mean, hvm k, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self]
    · have hunc_kv := isVecUncorrelated_mulVec_right (memLp_mulVec A hmem_pred) (hv k)
        (isVecUncorrelated_mulVec_left hmem_pred (hv k) (hpred_v k le_rfl) A) (-K)
      rw [hsucc_add, vecCov_add_of_isVecUncorrelated (memLp_mulVec A hmem_pred)
        (memLp_mulVec (-K) (hv k)) hunc_kv,
        vecCov_mulVec A hmem_pred, vecCov_mulVec (-K) (hv k), hpred_cov, hvc k]
      simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg, filteredCov_succ]
      exact (kalmanMeasUpdateCov_eq_joseph (H k) (posSemidef_predictedCov F G H hCov k)
        (hCov.2.2 k)).symm
    · exact fun m hm ↦ hsucc_eq ▸ isVecUncorrelated_sub_left (memLp_mulVec A hmem_pred)
        (memLp_mulVec K (hv k)) (hw m)
        (isVecUncorrelated_mulVec_left hmem_pred (hw m) (hpred_w m hm) A)
        (isVecUncorrelated_mulVec_left (hv k) (hw m) (hwv m k).symm K)
    · exact fun m hm ↦ hsucc_eq ▸ isVecUncorrelated_sub_left (memLp_mulVec A hmem_pred)
        (memLp_mulVec K (hv k)) (hv m)
        (isVecUncorrelated_mulVec_left hmem_pred (hv m) (hpred_v m (Nat.le_of_succ_le hm)) A)
        (isVecUncorrelated_mulVec_left (hv k) (hv m) (hvv k m (Nat.ne_of_lt hm)) K)

/-- Unbiasedness of the Kalman filtered state estimate: `vecMean P e_k = 0`. -/
theorem vecMean_stateEstError_eq_zero (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecMean P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) = 0 :=
  (stateEstError_inductive_moments F B u G H hCov hSO k).1

/-- Exact covariance tracking for the Kalman filtered error: `vecCov P e_k = filteredCov ... k`. -/
theorem vecCov_stateEstError_eq_filteredCov (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecCov P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) = filteredCov P₀ F G Θ H R k :=
  (stateEstError_inductive_moments F B u G H hCov hSO k).2.1

/-- Filtered estimation error `e_k` is uncorrelated with `w_m` for `k ≤ m`. -/
theorem isVecUncorrelated_stateEstError_processNoise (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) {k m : ℕ} (hkm : k ≤ m) :
    IsVecUncorrelated P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) (w m) :=
  (stateEstError_inductive_moments F B u G H hCov hSO k).2.2.1 m hkm

/-- Filtered estimation error `e_k` is uncorrelated with `v_m` for `k ≤ m`. -/
theorem isVecUncorrelated_stateEstError_measNoise (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) {k m : ℕ} (hkm : k ≤ m) :
    IsVecUncorrelated P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) (v m) :=
  (stateEstError_inductive_moments F B u G H hCov hSO k).2.2.2 m hkm

/-- Unbiasedness of the Kalman one-step prediction error: `vecMean P (x_{k+1} - x̂_{k+1|k}) = 0`.
-/
theorem vecMean_predEstError_eq_zero (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecMean P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) = 0 := by
  have hpe : predEstError m₀ P₀ F B u G Θ H R x₀ w v k =
      fun ω ↦ F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + G k *ᵥ w k ω :=
    funext (predEstError_eq m₀ P₀ F B u G Θ H R x₀ w v k)
  have hmem_e := memLp_stateEstError m₀ P₀ F B u G Θ H R hSO.1 hSO.2.1 hSO.2.2.1 k
  rw [hpe, vecMean_add (fun i ↦ ((memLp_mulVec (F k) hmem_e) i).integrable one_le_two)
      (fun i ↦ ((memLp_mulVec (G k) (hSO.2.1 k)) i).integrable one_le_two),
    vecMean_mulVec (F k) (fun i ↦ (hmem_e i).integrable one_le_two),
    vecMean_mulVec (G k) (fun i ↦ (hSO.2.1 k i).integrable one_le_two),
    vecMean_stateEstError_eq_zero F B u G H hCov hSO k, hSO.2.2.2.2.1 k,
    Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- Exact covariance tracking for the Kalman prediction error. -/
theorem vecCov_predEstError_eq_predictedCov (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecCov P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) = predictedCov P₀ F G Θ H R k := by
  have hpe : predEstError m₀ P₀ F B u G Θ H R x₀ w v k =
      fun ω ↦ F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + G k *ᵥ w k ω :=
    funext (predEstError_eq m₀ P₀ F B u G Θ H R x₀ w v k)
  have hmem_e := memLp_stateEstError m₀ P₀ F B u G Θ H R hSO.1 hSO.2.1 hSO.2.2.1 k
  have hunc := isVecUncorrelated_mulVec_right (memLp_mulVec (F k) hmem_e) (hSO.2.1 k)
    (isVecUncorrelated_mulVec_left hmem_e (hSO.2.1 k)
      (isVecUncorrelated_stateEstError_processNoise F B u G H hCov hSO le_rfl) (F k)) (G k)
  rw [hpe, vecCov_add_of_isVecUncorrelated (memLp_mulVec (F k) hmem_e)
      (memLp_mulVec (G k) (hSO.2.1 k)) hunc,
    vecCov_mulVec (F k) hmem_e, vecCov_mulVec (G k) (hSO.2.1 k),
    vecCov_stateEstError_eq_filteredCov F B u G H hCov hSO k, hSO.2.2.2.2.2.2.2.1 k,
    predictedCov_apply, kalmanTimeUpdateCov_def]

/-- Exact zero-mean property of the Kalman innovation sequence. -/
theorem vecMean_seqInnovation_eq_zero (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecMean P (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
      (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k) = 0 := by
  have hin : (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
        (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k) =
      fun ω ↦ H k *ᵥ predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + v k ω :=
    funext (seqInnovation_eq_predEstError m₀ P₀ F B u G Θ H R x₀ w v k)
  have hmem_p := memLp_predEstError m₀ P₀ F B u G Θ H R hSO.1 hSO.2.1 hSO.2.2.1 k
  rw [hin, vecMean_add (fun i ↦ ((memLp_mulVec (H k) hmem_p) i).integrable one_le_two)
      (fun i ↦ (hSO.2.2.1 k i).integrable one_le_two),
    vecMean_mulVec (H k) (fun i ↦ (hmem_p i).integrable one_le_two),
    vecMean_predEstError_eq_zero F B u G H hCov hSO k, hSO.2.2.2.2.2.1 k,
    Matrix.mulVec_zero, add_zero]

/-- Exact covariance tracking for the Kalman innovation sequence. -/
theorem vecCov_seqInnovation_eq_seqInnovCov (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecCov P (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
      (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k) = seqInnovCov P₀ F G Θ H R k := by
  have hin : (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
        (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k) =
      fun ω ↦ H k *ᵥ predEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + v k ω :=
    funext (seqInnovation_eq_predEstError m₀ P₀ F B u G Θ H R x₀ w v k)
  have hmem_e := memLp_stateEstError m₀ P₀ F B u G Θ H R hSO.1 hSO.2.1 hSO.2.2.1 k
  have hmem_p := memLp_predEstError m₀ P₀ F B u G Θ H R hSO.1 hSO.2.1 hSO.2.2.1 k
  have hpe : predEstError m₀ P₀ F B u G Θ H R x₀ w v k =
      fun ω ↦ F k *ᵥ stateEstError m₀ P₀ F B u G Θ H R x₀ w v k ω + G k *ᵥ w k ω :=
    funext (predEstError_eq m₀ P₀ F B u G Θ H R x₀ w v k)
  have hunc_pv : IsVecUncorrelated P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) (v k) := by
    rw [hpe]
    exact isVecUncorrelated_add_left (memLp_mulVec (F k) hmem_e) (memLp_mulVec (G k) (hSO.2.1 k))
      (hSO.2.2.1 k) (isVecUncorrelated_mulVec_left hmem_e (hSO.2.2.1 k)
        (isVecUncorrelated_stateEstError_measNoise F B u G H hCov hSO le_rfl) (F k))
      (isVecUncorrelated_mulVec_left (hSO.2.1 k) (hSO.2.2.1 k)
        (hSO.2.2.2.2.2.2.2.2.2.2.2.1 k k) (G k))
  rw [hin, vecCov_add_of_isVecUncorrelated (memLp_mulVec (H k) hmem_p) (hSO.2.2.1 k)
      (isVecUncorrelated_mulVec_left hmem_p (hSO.2.2.1 k) hunc_pv (H k)),
    vecCov_mulVec (H k) hmem_p, vecCov_predEstError_eq_predictedCov F B u G H hCov hSO k,
    hSO.2.2.2.2.2.2.2.2.1 k, seqInnovCov_def]
  dsimp only; rw [kalmanInnovCov_def]

end ErrorSecondOrderMoments

section GaussianBridge

universe u

variable {nx nw nz : Type u} {nu Ω : Type*} [Fintype nx] [Fintype nw] [Fintype nz] [Fintype nu]
  [DecidableEq nx] [DecidableEq nw] [DecidableEq nz] [MeasurableSpace Ω]
  {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
  (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ}
  (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} {P : Measure Ω}
  {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}

/-- Gaussian unbiasedness of the Kalman filtered state estimate. -/
theorem vecMean_stateEstError_eq_zero_of_isGaussianRealization
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecMean P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) = 0 := by
  have : IsProbabilityMeasure P := hG.1.hasGaussianLaw.isProbabilityMeasure
  exact vecMean_stateEstError_eq_zero F B u G H hCov (hG.isSecondOrderRealization hCov) k

/-- Gaussian exact covariance tracking for the Kalman filtered error. -/
theorem vecCov_stateEstError_eq_filteredCov_of_isGaussianRealization
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecCov P (stateEstError m₀ P₀ F B u G Θ H R x₀ w v k) = filteredCov P₀ F G Θ H R k := by
  have : IsProbabilityMeasure P := hG.1.hasGaussianLaw.isProbabilityMeasure
  exact vecCov_stateEstError_eq_filteredCov F B u G H hCov (hG.isSecondOrderRealization hCov) k

/-- Gaussian unbiasedness of the Kalman one-step prediction error. -/
theorem vecMean_predEstError_eq_zero_of_isGaussianRealization
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecMean P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) = 0 := by
  have : IsProbabilityMeasure P := hG.1.hasGaussianLaw.isProbabilityMeasure
  exact vecMean_predEstError_eq_zero F B u G H hCov (hG.isSecondOrderRealization hCov) k

/-- Gaussian exact covariance tracking for the Kalman prediction error. -/
theorem vecCov_predEstError_eq_predictedCov_of_isGaussianRealization
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecCov P (predEstError m₀ P₀ F B u G Θ H R x₀ w v k) = predictedCov P₀ F G Θ H R k := by
  have : IsProbabilityMeasure P := hG.1.hasGaussianLaw.isProbabilityMeasure
  exact vecCov_predEstError_eq_predictedCov F B u G H hCov (hG.isSecondOrderRealization hCov) k

/-- Gaussian zero-mean property of the Kalman innovation sequence. -/
theorem vecMean_seqInnovation_eq_zero_of_isGaussianRealization
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecMean P (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
      (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k) = 0 := by
  have : IsProbabilityMeasure P := hG.1.hasGaussianLaw.isProbabilityMeasure
  exact vecMean_seqInnovation_eq_zero F B u G H hCov (hG.isSecondOrderRealization hCov) k

/-- Gaussian exact covariance tracking for the Kalman innovation sequence. -/
theorem vecCov_seqInnovation_eq_seqInnovCov_of_isGaussianRealization
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecCov P (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
      (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k) = seqInnovCov P₀ F G Θ H R k := by
  have : IsProbabilityMeasure P := hG.1.hasGaussianLaw.isProbabilityMeasure
  exact vecCov_seqInnovation_eq_seqInnovCov F B u G H hCov (hG.isSecondOrderRealization hCov) k

end GaussianBridge

end GeneralKalmanErrorTracking

section MQSKalmanFilter

open MeasureTheory ProbabilityTheory

section MQSTrajectories

variable {m : ℕ} {Ω : Type*} (Δt K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
  (nbr : Fin m → Fin 3 → AgentIdx m) (u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ)
  (x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ) (η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)

/-- Euler-discretized MQS stochastic state trajectory `x_{[k]}` (Eq. 16). -/
def mqsStateTrajectory : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
  stateTrajectory (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
    (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) x₀ η
lemma mqsStateTrajectory_def : mqsStateTrajectory Δt K₁ K₂ K₃ K₄ W₀ u x₀ η =
    stateTrajectory (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
      (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) x₀ η := by rfl
@[simp, grind =] theorem mqsStateTrajectory_zero :
    mqsStateTrajectory Δt K₁ K₂ K₃ K₄ W₀ u x₀ η 0 = x₀ := by rfl
@[simp, grind =] theorem mqsStateTrajectory_succ (k : ℕ) (ω : Ω) :
    mqsStateTrajectory Δt K₁ K₂ K₃ K₄ W₀ u x₀ η (k + 1) ω =
      discreteSysF Δt K₁ K₂ K₃ K₄ W₀ *ᵥ mqsStateTrajectory Δt K₁ K₂ K₃ K₄ W₀ u x₀ η k ω +
        discreteSysG Δt K₁ K₂ K₃ K₄ m *ᵥ u k + η k ω := by simp [mqsStateTrajectory_def]

/-- Repaired MQS discrete-time measurement sequence `y_{[k+1]} = C_SYS *ᵥ x_{[k+1]} + ν_{[k]}`
at filter epoch `k + 1` (repaired Eq. 17). -/
def mqsMeasurementSeq (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ) :
    ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ :=
  measurementSeq (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
    (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) (fun _ ↦ measMatrixC nbr) x₀ η ν
lemma mqsMeasurementSeq_def (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ) :
    mqsMeasurementSeq Δt K₁ K₂ K₃ K₄ W₀ nbr u x₀ η ν =
      measurementSeq (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
        (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) (fun _ ↦ measMatrixC nbr)
        x₀ η ν := by rfl
@[simp, grind =] theorem mqsMeasurementSeq_apply
    (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ) (k : ℕ) (ω : Ω) :
    mqsMeasurementSeq Δt K₁ K₂ K₃ K₄ W₀ nbr u x₀ η ν k ω =
      measMatrixC nbr *ᵥ mqsStateTrajectory Δt K₁ K₂ K₃ K₄ W₀ u x₀ η (k + 1) ω + ν k ω := by rfl

end MQSTrajectories

section MQSFilterDefs

variable {m : ℕ}
  (P₀ : Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ)
  (Δt K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ) (nbr : Fin m → Fin 3 → AgentIdx m)
  (Q : ℕ → Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ)
  (R : ℕ → Matrix (Fin 4 × (Fin 3 × MeasRowIdx m)) (Fin 4 × (Fin 3 × MeasRowIdx m)) ℝ)

/-- Posterior filtered covariance sequence `P^+_{[k]}` of the MQS Kalman filter (Eq. 22). -/
noncomputable def mqsFilteredCov :
    ℕ → Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ :=
  filteredCov P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (fun _ ↦ 1) Q
    (fun _ ↦ measMatrixC nbr) R
lemma mqsFilteredCov_def : mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R =
    filteredCov P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (fun _ ↦ 1) Q
      (fun _ ↦ measMatrixC nbr) R := by rfl
@[simp, grind =] theorem mqsFilteredCov_zero :
    mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R 0 = P₀ := by rfl
@[simp, grind =] theorem mqsFilteredCov_succ (k : ℕ) :
    mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R (k + 1) =
      kalmanMeasUpdateCov (measMatrixC nbr) (R k)
        (kalmanTimeUpdateCov (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) 1 (Q k)
          (mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k)) := by rfl

/-- Prior predicted covariance sequence `P^-_{[k+1]}` of the MQS Kalman filter (Eq. 18). -/
noncomputable def mqsPredictedCov (k : ℕ) :
    Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ :=
  predictedCov P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (fun _ ↦ 1) Q
    (fun _ ↦ measMatrixC nbr) R k
lemma mqsPredictedCov_def : mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R =
    predictedCov P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (fun _ ↦ 1) Q
      (fun _ ↦ measMatrixC nbr) R := by rfl
/-- Explicit time-update formula for `mqsPredictedCov` matching Eq. (18). -/
theorem mqsPredictedCov_eq (k : ℕ) : mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k =
    discreteSysF Δt K₁ K₂ K₃ K₄ W₀ * mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k *
        (discreteSysF Δt K₁ K₂ K₃ K₄ W₀)ᵀ + Q k := by
  rw [mqsPredictedCov_def, predictedCov_apply, kalmanTimeUpdateCov_def, mqsFilteredCov_def]; simp

/-- Innovation covariance sequence `C_SYS P^-_{[k+1]} C_SYSᵀ + R_{[k+1]}` (Eq. 19). -/
noncomputable def mqsInnovCov (k : ℕ) :
    Matrix (Fin 4 × (Fin 3 × MeasRowIdx m)) (Fin 4 × (Fin 3 × MeasRowIdx m)) ℝ :=
  seqInnovCov P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (fun _ ↦ 1) Q
    (fun _ ↦ measMatrixC nbr) R k
lemma mqsInnovCov_def : mqsInnovCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R =
    seqInnovCov P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (fun _ ↦ 1) Q
      (fun _ ↦ measMatrixC nbr) R := by rfl

/-- Kalman gain sequence `K_{[k+1]}` of the MQS Kalman filter (Eq. 19). -/
noncomputable def mqsKalmanGain (k : ℕ) :
    Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × MeasRowIdx m)) ℝ :=
  seqKalmanGain P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (fun _ ↦ 1) Q
    (fun _ ↦ measMatrixC nbr) R k
lemma mqsKalmanGain_def : mqsKalmanGain P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R =
    seqKalmanGain P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (fun _ ↦ 1) Q
      (fun _ ↦ measMatrixC nbr) R := by rfl

section MQSStateEstimates

variable (m₀ : Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
  (u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ) (z : ℕ → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ)

/-- Posterior filtered state estimate `x̂^+_{[k]}` of the MQS Kalman filter (Eq. 21). -/
noncomputable def mqsFilteredState : ℕ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
  filteredState m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
    (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q (fun _ ↦ measMatrixC nbr) R z
lemma mqsFilteredState_def : mqsFilteredState P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z =
    filteredState m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
      (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q
      (fun _ ↦ measMatrixC nbr) R z := by rfl
@[simp, grind =] theorem mqsFilteredState_zero :
    mqsFilteredState P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z 0 = m₀ := by rfl

/-- Prior predicted state estimate `x̂^-_{[k+1]}` of the MQS Kalman filter (Eq. 20). -/
noncomputable def mqsPredictedState (k : ℕ) : Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
  predictedState m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
    (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q (fun _ ↦ measMatrixC nbr) R z k
lemma mqsPredictedState_def : mqsPredictedState P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z =
    predictedState m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
      (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q
      (fun _ ↦ measMatrixC nbr) R z := by rfl
@[simp, grind =] theorem mqsPredictedState_apply (k : ℕ) :
    mqsPredictedState P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z k =
      discreteSysF Δt K₁ K₂ K₃ K₄ W₀ *ᵥ mqsFilteredState P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z k +
        discreteSysG Δt K₁ K₂ K₃ K₄ m *ᵥ u k := by rfl

/-- Innovation vector `y_{[k+1]} - C_SYS *ᵥ x̂^-_{[k+1]}` of the MQS Kalman filter (Eq. 21). -/
noncomputable def mqsSeqInnovation (k : ℕ) : Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ :=
  seqInnovation m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
    (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q (fun _ ↦ measMatrixC nbr) R z k
lemma mqsSeqInnovation_def : mqsSeqInnovation P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z =
    seqInnovation m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
      (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q
      (fun _ ↦ measMatrixC nbr) R z := by rfl
@[simp, grind =] theorem mqsSeqInnovation_apply (k : ℕ) :
    mqsSeqInnovation P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z k =
      z k - measMatrixC nbr *ᵥ mqsPredictedState P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z k := by rfl
@[simp, grind =] theorem mqsFilteredState_succ (k : ℕ) :
    mqsFilteredState P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z (k + 1) =
      mqsPredictedState P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z k +
        mqsKalmanGain P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k *ᵥ
          mqsSeqInnovation P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u z k := by rfl

end MQSStateEstimates

section MQSErrorDefs

variable {Ω : Type*} (m₀ : Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
  (u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ) (x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
  (η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
  (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ)

/-- Filtered state estimation error `x_{[k]} - x̂^+_{[k]}` for the MQS discrete Kalman filter. -/
noncomputable def mqsStateEstError (k : ℕ) (ω : Ω) : Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
  stateEstError m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
    (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q (fun _ ↦ measMatrixC nbr) R
    x₀ η ν k ω
lemma mqsStateEstError_def : mqsStateEstError P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u x₀ η ν =
    stateEstError m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
      (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q (fun _ ↦ measMatrixC nbr) R
      x₀ η ν := by rfl
@[simp, grind =] theorem mqsStateEstError_zero (ω : Ω) :
    mqsStateEstError P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u x₀ η ν 0 ω = x₀ ω - m₀ := by rfl

/-- One-step-ahead prediction error `x_{[k+1]} - x̂^-_{[k+1]}` for the MQS Kalman filter. -/
noncomputable def mqsPredEstError (k : ℕ) (ω : Ω) : Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
  predEstError m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
    (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q (fun _ ↦ measMatrixC nbr) R
    x₀ η ν k ω
lemma mqsPredEstError_def : mqsPredEstError P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u x₀ η ν =
    predEstError m₀ P₀ (fun _ ↦ discreteSysF Δt K₁ K₂ K₃ K₄ W₀)
      (fun _ ↦ discreteSysG Δt K₁ K₂ K₃ K₄ m) u (fun _ ↦ 1) Q (fun _ ↦ measMatrixC nbr) R
      x₀ η ν := by rfl

end MQSErrorDefs

end MQSFilterDefs

section MQSCovarianceProperties

variable {m : ℕ}
  {P₀ : Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ}
  (Δt K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ) (nbr : Fin m → Fin 3 → AgentIdx m)
  {Q : ℕ → Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ}
  {R : ℕ → Matrix (Fin 4 × (Fin 3 × MeasRowIdx m)) (Fin 4 × (Fin 3 × MeasRowIdx m)) ℝ}

/-- Positive semidefiniteness of `mqsFilteredCov` under `IsWellPosedStateSpaceCov`. -/
theorem posSemidef_mqsFilteredCov (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosSemidef :=
  posSemidef_filteredCov _ _ _ hCov k

/-- Positive semidefiniteness of `mqsPredictedCov` under `IsWellPosedStateSpaceCov`. -/
theorem posSemidef_mqsPredictedCov (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosSemidef :=
  posSemidef_predictedCov _ _ _ hCov k

/-- Strict positive definiteness of `mqsInnovCov` under `IsWellPosedStateSpaceCov`. -/
theorem posDef_mqsInnovCov (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (mqsInnovCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosDef :=
  posDef_seqInnovCov _ _ _ hCov k

/-- Invertibility of `mqsInnovCov` under `IsWellPosedStateSpaceCov`. -/
theorem isUnit_mqsInnovCov (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    IsUnit (mqsInnovCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k) :=
  (posDef_mqsInnovCov Δt K₁ K₂ K₃ K₄ W₀ nbr hCov k).isUnit

/-- Stabilized Joseph form of the MQS posterior covariance update. -/
theorem mqsFilteredCov_succ_eq_joseph (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R (k + 1) =
      (1 - mqsKalmanGain P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k * measMatrixC nbr) *
          mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k *
          (1 - mqsKalmanGain P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k * measMatrixC nbr)ᵀ +
        mqsKalmanGain P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k * R k *
          (mqsKalmanGain P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k)ᵀ := by
  rw [mqsFilteredCov_def, filteredCov_succ, mqsKalmanGain_def, seqKalmanGain_def,
    mqsPredictedCov_def]
  exact kalmanMeasUpdateCov_eq_joseph (measMatrixC nbr)
    (posSemidef_predictedCov _ _ _ hCov k) (hCov.2.2 k)

/-- Riccati covariance recursion for `mqsPredictedCov`. -/
theorem mqsPredictedCov_succ_eq_kalmanCovarianceStep (k : ℕ) :
    mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R (k + 1) =
      kalmanCovarianceStep (discreteSysF Δt K₁ K₂ K₃ K₄ W₀) (measMatrixC nbr) (Q (k + 1)) (R k)
        (mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k) := by
  rw [mqsPredictedCov_def, predictedCov_succ_eq_kalmanCovarianceStep]; simp

/-- Strict positive definiteness of `mqsPredictedCov` when `Q k` is `PosDef`. -/
theorem posDef_mqsPredictedCov_of_posDef_noise (hCov : IsWellPosedStateSpaceCov P₀ Q R) {k : ℕ}
    (hQk : (Q k).PosDef) : (mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosDef := by
  rw [mqsPredictedCov_def]; exact posDef_predictedCov_of_posDef_noise _ _ hCov (by simpa using hQk)

/-- Strict positive definiteness of `mqsPredictedCov` when `mqsFilteredCov ... k` is `PosDef`
and `discreteSysF` is invertible. -/
theorem posDef_mqsPredictedCov_of_isUnit_discreteSysF (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    {k : ℕ} (hPk : (mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosDef)
    (hF : IsUnit (discreteSysF Δt K₁ K₂ K₃ K₄ W₀)) :
    (mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosDef := by
  rw [mqsPredictedCov_def]
  exact posDef_predictedCov_of_isUnit_transition _ _ hCov hPk hF

/-- Strict positive definiteness of `mqsFilteredCov ... (k + 1)` when `mqsPredictedCov ... k`
is `PosDef`. -/
theorem posDef_mqsFilteredCov_succ_of_posDef_predictedCov (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    {k : ℕ} (hPpred : (mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosDef) :
    (mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R (k + 1)).PosDef := by
  rw [mqsFilteredCov_def]; exact posDef_filteredCov_succ_of_posDef_predictedCov hCov hPpred

/-- Sherman–Morrison–Woodbury precision inverse identity for `mqsFilteredCov ... (k + 1)`. -/
theorem mqsFilteredCov_succ_eq_inv_precision (hCov : IsWellPosedStateSpaceCov P₀ Q R) {k : ℕ}
    (hPpred : (mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosDef) :
    mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R (k + 1) =
      ((mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k)⁻¹ +
        (measMatrixC nbr)ᵀ * (R k)⁻¹ * measMatrixC nbr)⁻¹ := by
  rw [mqsFilteredCov_def, mqsPredictedCov_def]; exact filteredCov_succ_eq_inv_precision hCov hPpred

/-- Additive precision update for `mqsFilteredCov ... (k + 1)`. -/
theorem inv_mqsFilteredCov_succ_eq_precision (hCov : IsWellPosedStateSpaceCov P₀ Q R) {k : ℕ}
    (hPpred : (mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k).PosDef) :
    (mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R (k + 1))⁻¹ =
      (mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k)⁻¹ +
        (measMatrixC nbr)ᵀ * (R k)⁻¹ * measMatrixC nbr := by
  rw [mqsFilteredCov_def, filteredCov_succ, mqsPredictedCov_def]
  exact inv_kalmanMeasUpdateCov_eq_precision (measMatrixC nbr) hPpred (hCov.2.2 k)

/-- Information-form Kalman gain identity `K_{[k+1]} = P^+_{[k+1]} C_SYSᵀ R_{[k+1]}⁻¹`. -/
theorem mqsKalmanGain_eq_filteredCov_succ_mul_inv (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (k : ℕ) :
    mqsKalmanGain P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k =
      mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R (k + 1) * (measMatrixC nbr)ᵀ * (R k)⁻¹ := by
  rw [mqsKalmanGain_def, mqsFilteredCov_def]
  exact seqKalmanGain_eq_filteredCov_succ_mul_inv _ _ _ hCov k

end MQSCovarianceProperties

section MQSStochasticMoments

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m₀ : Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
  {P₀ : Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ}
  (Δt K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ) (nbr : Fin m → Fin 3 → AgentIdx m)
  {Q : ℕ → Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ}
  {R : ℕ → Matrix (Fin 4 × (Fin 3 × MeasRowIdx m)) (Fin 4 × (Fin 3 × MeasRowIdx m)) ℝ}
  (u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ)
  {x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
  {η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
  {ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ}

/-- Unbiasedness of the MQS discrete-time Kalman filter state estimate. -/
theorem vecMean_mqsStateEstError_eq_zero (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (hSO : IsSecondOrderRealization m₀ P₀ Q R P x₀ η ν) (k : ℕ) :
    vecMean P (mqsStateEstError P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u x₀ η ν k) = 0 :=
  vecMean_stateEstError_eq_zero _ _ u _ _ hCov hSO k

/-- Exact covariance tracking of the MQS discrete-time Kalman filter estimation error. -/
theorem vecCov_mqsStateEstError_eq_mqsFilteredCov (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (hSO : IsSecondOrderRealization m₀ P₀ Q R P x₀ η ν) (k : ℕ) :
    vecCov P (mqsStateEstError P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u x₀ η ν k) =
      mqsFilteredCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k :=
  vecCov_stateEstError_eq_filteredCov _ _ u _ _ hCov hSO k

/-- Unbiasedness of the MQS Kalman one-step prediction error. -/
theorem vecMean_mqsPredEstError_eq_zero (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (hSO : IsSecondOrderRealization m₀ P₀ Q R P x₀ η ν) (k : ℕ) :
    vecMean P (mqsPredEstError P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u x₀ η ν k) = 0 :=
  vecMean_predEstError_eq_zero _ _ u _ _ hCov hSO k

/-- Exact covariance tracking of the MQS Kalman one-step prediction error. -/
theorem vecCov_mqsPredEstError_eq_mqsPredictedCov (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (hSO : IsSecondOrderRealization m₀ P₀ Q R P x₀ η ν) (k : ℕ) :
    vecCov P (mqsPredEstError P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u x₀ η ν k) =
      mqsPredictedCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k :=
  vecCov_predEstError_eq_predictedCov _ _ u _ _ hCov hSO k

/-- Zero-mean property of the MQS Kalman filter innovations. -/
theorem vecMean_mqsSeqInnovation_eq_zero (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (hSO : IsSecondOrderRealization m₀ P₀ Q R P x₀ η ν) (k : ℕ) :
    vecMean P (fun ω ↦ mqsSeqInnovation P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u
      (fun j ↦ mqsMeasurementSeq Δt K₁ K₂ K₃ K₄ W₀ nbr u x₀ η ν j ω) k) = 0 :=
  vecMean_seqInnovation_eq_zero _ _ u _ _ hCov hSO k

/-- Exact covariance tracking of the MQS Kalman filter innovations. -/
theorem vecCov_mqsSeqInnovation_eq_mqsInnovCov (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (hSO : IsSecondOrderRealization m₀ P₀ Q R P x₀ η ν) (k : ℕ) :
    vecCov P (fun ω ↦ mqsSeqInnovation P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R m₀ u
      (fun j ↦ mqsMeasurementSeq Δt K₁ K₂ K₃ K₄ W₀ nbr u x₀ η ν j ω) k) =
      mqsInnovCov P₀ Δt K₁ K₂ K₃ K₄ W₀ nbr Q R k :=
  vecCov_seqInnovation_eq_seqInnovCov _ _ u _ _ hCov hSO k

end MQSStochasticMoments

end MQSKalmanFilter

section GaussianRealizationExistenceAndErratum

open MeasureTheory ProbabilityTheory WithLp

universe u

private abbrev ShockLpSpace (nx nw nz : Type u) : Unit ⊕ ℕ ⊕ ℕ → Type u
  | Sum.inl _ => EuclideanSpace ℝ nx
  | Sum.inr (Sum.inl _) => EuclideanSpace ℝ nw
  | Sum.inr (Sum.inr _) => EuclideanSpace ℝ nz

private instance instMeasurableSpaceShockLpSpace (nx nw nz : Type u) :
    ∀ idx : Unit ⊕ ℕ ⊕ ℕ, MeasurableSpace (ShockLpSpace nx nw nz idx)
  | Sum.inl _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ nx))
  | Sum.inr (Sum.inl _) => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ nw))
  | Sum.inr (Sum.inr _) => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ nz))

/-- Existence of a genuine Gaussian state-space realization on a `[Nontrivial]` probability space
for arbitrary finite state, process-noise, and measurement dimensions with well-posed covariances
and positive-definite `R 0` on a nonempty measurement space. -/
theorem exists_isGaussianRealization_of_isWellPosedStateSpaceCov {nx nw nz : Type u}
    [Fintype nx] [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    [Nonempty nz] (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (R : ℕ → Matrix nz nz ℝ) (hCov : IsWellPosedStateSpaceCov P₀ Θ R) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ),
      IsGaussianRealization m₀ P₀ Θ R P x₀ w v := by
  let μFam : (idx : Unit ⊕ ℕ ⊕ ℕ) → Measure (ShockLpSpace nx nw nz idx)
    | Sum.inl () => multivariateGaussian (toLp 2 m₀) P₀
    | Sum.inr (Sum.inl k) => multivariateGaussian 0 (Θ k)
    | Sum.inr (Sum.inr k) => multivariateGaussian 0 (R k)
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (ShockLpSpace nx nw nz) μFam
  let x₀ : Ω → nx → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w : ℕ → Ω → nw → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inl k)) ω).ofLp
  let v : ℕ → Ω → nz → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inr k)) ω).ofLp
  have hGauss : IsGaussianRealization m₀ P₀ Θ R P x₀ w v := by
    refine ⟨by simpa [x₀, μFam] using hX_law (Sum.inl ()),
      fun k ↦ by simpa [w, μFam] using hX_law (Sum.inr (Sum.inl k)),
      fun k ↦ by simpa [v, μFam] using hX_law (Sum.inr (Sum.inr k)), ?_⟩
    let g : (idx : Unit ⊕ ℕ ⊕ ℕ) → ShockLpSpace nx nw nz idx → ShockSpace nx nw nz idx
      | Sum.inl _ => ofLp | Sum.inr (Sum.inl _) => ofLp | Sum.inr (Sum.inr _) => ofLp
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (_ | _ | _) <;> exact (PiLp.continuous_ofLp 2 _).measurable
    convert hX_ind.comp g hg_meas using 1; ext idx; rcases idx with ⟨⟨⟩⟩ | k | k <;> rfl
  have hSO := hGauss.isSecondOrderRealization hCov
  have hNontriv : Nontrivial Ω := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hv0 : v 0 = fun _ ↦ v 0 ω₀ := funext fun ω ↦ congr_arg (v 0) (Subsingleton.elim ω ω₀)
    obtain ⟨i₀⟩ := ‹Nonempty nz›
    have hR0 := congr_fun (congr_fun (hSO.2.2.2.2.2.2.2.2.1 0) i₀) i₀
    rw [hv0, vecCov_const, Matrix.zero_apply] at hR0; exact (hCov.2.2 0).diag_pos.ne hR0
  exact ⟨Ω, mΩ, hNontriv, P, hP, x₀, w, v, hGauss⟩

/-- Literal measurement sequence `y^{lit}_{[k+1]}(ω) = C_SYS *ᵥ x_{[k]}(ω) + ν_{[k]}(ω)` from
Eq. (17) (`mainECC.tex:365`), using `x_{[k]}` rather than `x_{[k+1]}`. -/
def literalMeasurementSeq {m : ℕ} {Ω : Type*} (Δt K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (nbr : Fin m → Fin 3 → AgentIdx m)
    (u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ) (x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
    (η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
    (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ) (k : ℕ) (ω : Ω) :
    Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ :=
  measMatrixC nbr *ᵥ mqsStateTrajectory Δt K₁ K₂ K₃ K₄ W₀ u x₀ η k ω + ν k ω

lemma literalMeasurementSeq_def {m : ℕ} {Ω : Type*} (Δt K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (nbr : Fin m → Fin 3 → AgentIdx m)
    (u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ) (x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
    (η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
    (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ) :
    literalMeasurementSeq Δt K₁ K₂ K₃ K₄ W₀ nbr u x₀ η ν =
      fun k ω ↦ measMatrixC nbr *ᵥ mqsStateTrajectory Δt K₁ K₂ K₃ K₄ W₀ u x₀ η k ω + ν k ω := by
  rfl

@[simp, grind =] theorem literalMeasurementSeq_apply {m : ℕ} {Ω : Type*} (Δt K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (nbr : Fin m → Fin 3 → AgentIdx m)
    (u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ) (x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
    (η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
    (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx m) → ℝ) (k : ℕ) (ω : Ω) :
    literalMeasurementSeq Δt K₁ K₂ K₃ K₄ W₀ nbr u x₀ η ν k ω =
      measMatrixC nbr *ᵥ mqsStateTrajectory Δt K₁ K₂ K₃ K₄ W₀ u x₀ η k ω + ν k ω := by rfl

private lemma collectiveSysB_witness_one_entry :
    (collectiveSysB 10 35 50 35 2 *ᵥ (fun _ : Fin 4 × (Fin 3 × Fin 3) ↦ (1 : ℝ)))
      (3, (0, Sum.inl 0)) = 130 := by
  rw [collectiveSysB_mulVec]
  have hM : (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ leaderInputMatrix 2) *ᵥ
      fun _ : Fin 3 × Fin 3 ↦ (1 : ℝ)) (0, Sum.inl 0) = 1 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM]; norm_num

private lemma discreteSysF_witness_diag_zero :
    discreteSysF 0.01 10 35 50 35 witnessW₀ (0, (0, Sum.inl 0)) (0, (0, Sum.inl 0)) = 1 := by
  rw [discreteSysF_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hA00 : collectiveSysA 10 35 50 35 witnessW₀ (0, (0, Sum.inl 0)) (0, (0, Sum.inl 0)) =
      0 := by
    have hmul := congrFun (collectiveSysA_mulVec 10 35 50 35 witnessW₀
      (Pi.single (0, (0, Sum.inl 0)) (1 : ℝ))) (0, (0, Sum.inl 0))
    simpa [Matrix.mulVec_single, Matrix.col_apply] using hmul
  rw [hA00, mul_zero, zero_add]

private lemma isWellPosed_witnessCov :
    IsWellPosedStateSpaceCov
      ((0.01 : ℝ) • (1 : Matrix (Fin 4 × (Fin 3 × AgentIdx 2)) (Fin 4 × (Fin 3 × AgentIdx 2)) ℝ))
      (fun _ ↦ (0.01 : ℝ) •
        (1 : Matrix (Fin 4 × (Fin 3 × AgentIdx 2)) (Fin 4 × (Fin 3 × AgentIdx 2)) ℝ))
      (fun _ ↦ (0.01 : ℝ) •
        (1 : Matrix (Fin 4 × (Fin 3 × MeasRowIdx 2)) (Fin 4 × (Fin 3 × MeasRowIdx 2)) ℝ)) :=
  ⟨Matrix.PosSemidef.one.smul (by norm_num), fun _ ↦ Matrix.PosSemidef.one.smul (by norm_num),
    fun _ ↦ Matrix.PosDef.one.smul (by norm_num)⟩

/-- Universal discrepancy for any second-order realization of the witness MQS filter parameters:
the literal Eq. (17) innovation at step `0` (`y^{lit}_{[1]} - C_SYS *ᵥ x̂^-_{[1]}`) has
nonzero expectation and mismatched innovation covariance, whereas `mqsMeasurementSeq` yields
zero-mean innovations with exact covariance `mqsInnovCov ... 0`. -/
theorem literalInnovation_biased_of_isSecondOrderRealization {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx 2) → ℝ}
    {η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx 2) → ℝ}
    {ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx 2) → ℝ}
    (hSO : IsSecondOrderRealization 0 ((0.01 : ℝ) • 1) (fun _ ↦ (0.01 : ℝ) • 1)
      (fun _ ↦ (0.01 : ℝ) • 1) P x₀ η ν) :
    let P₀ : Matrix _ _ ℝ := (0.01 : ℝ) • (1 : Matrix (Fin 4 × (Fin 3 × AgentIdx 2)) _ ℝ)
    let Q : ℕ → Matrix _ _ ℝ := fun _ ↦ (0.01 : ℝ) • 1
    let R : ℕ → Matrix _ _ ℝ := fun _ ↦ (0.01 : ℝ) • 1
    let u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ := fun _ _ ↦ 1
    vecMean P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
        (fun j ↦ literalMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) 0) ≠
        0 ∧
      vecCov P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
        (fun j ↦ literalMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) 0) ≠
        mqsInnovCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 ∧
      vecMean P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
        (fun j ↦ mqsMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) 0) =
        0 ∧
      vecCov P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
        (fun j ↦ mqsMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) 0) =
        mqsInnovCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 := by
  intro P₀ Q R u
  have hCov : IsWellPosedStateSpaceCov P₀ Q R := isWellPosed_witnessCov
  let xhatPred0 : Fin 4 × (Fin 3 × AgentIdx 2) → ℝ := discreteSysG 0.01 10 35 50 35 2 *ᵥ u 0
  have hlit_eq :
      (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
        (fun j ↦ literalMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) 0) =
      fun ω ↦ (measMatrixC witnessNbr *ᵥ x₀ ω + ν 0 ω) - measMatrixC witnessNbr *ᵥ xhatPred0 := by
    ext ω i; simp [mqsSeqInnovation_apply, mqsPredictedState_apply, mqsFilteredState_zero,
      literalMeasurementSeq_apply, xhatPred0]
  have hx₀_mem := hSO.1; have hν₀_mem := hSO.2.2.1 0
  have hCx₀_mem := memLp_mulVec (measMatrixC witnessNbr) hx₀_mem
  have hsum_mem : ∀ i, MemLp (fun ω ↦ (measMatrixC witnessNbr *ᵥ x₀ ω + ν 0 ω) i) 2 P :=
    fun i ↦ (hCx₀_mem i).add (hν₀_mem i)
  have hMean_ne : vecMean P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr
      Q R 0 u (fun j ↦ literalMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω)
      0) ≠ 0 := by
    intro h0; have hcoord := congrFun h0 (3, (0, Sum.inl 0))
    rw [hlit_eq, vecMean_sub (fun i ↦ (hsum_mem i).integrable one_le_two)
        (fun i ↦ integrable_const ((measMatrixC witnessNbr *ᵥ xhatPred0) i)),
      vecMean_add (fun i ↦ (hCx₀_mem i).integrable one_le_two)
        (fun i ↦ (hν₀_mem i).integrable one_le_two),
      vecMean_mulVec (measMatrixC witnessNbr) (fun i ↦ (hx₀_mem i).integrable one_le_two),
      vecMean_const, hSO.2.2.2.1, hSO.2.2.2.2.2.1 0, Matrix.mulVec_zero, add_zero, zero_sub,
      Pi.neg_apply, Pi.zero_apply, measMatrixC_mulVec_apply, measMatrixC₀_mulVec_inl] at hcoord
    have hxpred_val : xhatPred0 (3, (0, Sum.inl 0)) = 1.3 := by
      dsimp only [xhatPred0]; rw [discreteSysG_mulVec, Pi.smul_apply, smul_eq_mul,
        show u 0 = fun _ ↦ (1 : ℝ) from rfl, collectiveSysB_witness_one_entry]; norm_num
    rw [hxpred_val] at hcoord; norm_num at hcoord
  have hCov_ne : vecCov P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr
      Q R 0 u (fun j ↦ literalMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω)
      0) ≠ mqsInnovCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 := by
    intro heq; let idx : Fin 4 × (Fin 3 × MeasRowIdx 2) := (0, (0, Sum.inl 0))
    have hdiag := congrFun (congrFun heq idx) idx
    have hunc := isVecUncorrelated_mulVec_left hx₀_mem hν₀_mem (hSO.2.2.2.2.2.2.2.2.2.2.1 0)
      (measMatrixC witnessNbr)
    have hLHS :
        vecCov P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
          (fun j ↦ literalMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω)
          0) = measMatrixC witnessNbr * P₀ * (measMatrixC witnessNbr)ᵀ + R 0 := by
      rw [hlit_eq, vecCov_sub_const (fun i ↦ (hsum_mem i).integrable one_le_two),
        vecCov_add_of_isVecUncorrelated hCx₀_mem hν₀_mem hunc,
        vecCov_mulVec (measMatrixC witnessNbr) hx₀_mem, hSO.2.2.2.2.2.2.1,
        hSO.2.2.2.2.2.2.2.2.1 0]
    have hC_idx : ∀ a, measMatrixC witnessNbr idx a = if a = (0, (0, Sum.inl 0)) then 1 else 0 :=
      fun a ↦ by
        have h1 : (measMatrixC witnessNbr *ᵥ Pi.single a (1 : ℝ)) idx =
            (Pi.single a (1 : ℝ) : Fin 4 × (Fin 3 × AgentIdx 2) → ℝ) (0, (0, Sum.inl 0)) := by
          rw [measMatrixC_mulVec_apply, measMatrixC₀_mulVec_inl]
        simpa [Matrix.mulVec_single, Matrix.col_apply, Pi.single_apply, eq_comm] using h1
    have hLHS_val :
        (measMatrixC witnessNbr * P₀ * (measMatrixC witnessNbr)ᵀ + R 0) idx idx = 0.02 := by
      have hCPC : (measMatrixC witnessNbr * P₀ * (measMatrixC witnessNbr)ᵀ) idx idx = 0.01 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hC_idx, P₀, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
          zero_mul]; norm_num
      simp only [Matrix.add_apply, hCPC]; simp [R]; norm_num
    have hRHS_ge :
        0.03 ≤ mqsInnovCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 idx idx := by
      rw [mqsInnovCov_def, seqInnovCov_def]; dsimp only
      rw [kalmanInnovCov_def, ← mqsPredictedCov_def, mqsPredictedCov_eq, mqsFilteredCov_zero]
      set F := discreteSysF 0.01 10 35 50 35 witnessW₀
      have hC_P_C :
          (measMatrixC witnessNbr * (F * P₀ * Fᵀ + Q 0) * (measMatrixC witnessNbr)ᵀ) idx idx =
            (F * P₀ * Fᵀ + Q 0) (0, (0, Sum.inl 0)) (0, (0, Sum.inl 0)) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hC_idx, mul_ite, mul_one, mul_zero,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hFPF_ge : 0.01 ≤ (F * P₀ * Fᵀ) (0, (0, Sum.inl 0)) (0, (0, Sum.inl 0)) := by
        have hsum : (F * P₀ * Fᵀ) (0, (0, Sum.inl 0)) (0, (0, Sum.inl 0)) =
            ∑ b, 0.01 * (F (0, (0, Sum.inl 0)) b) ^ 2 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, P₀, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hsum]
        have hterm := Finset.single_le_sum (f := fun b ↦ 0.01 * (F (0, (0, Sum.inl 0)) b) ^ 2)
          (fun b _ ↦ by positivity) (Finset.mem_univ (0, (0, Sum.inl 0)))
        have hF00 : F (0, (0, Sum.inl 0)) (0, (0, Sum.inl 0)) = 1 := discreteSysF_witness_diag_zero
        rw [hF00] at hterm; linarith
      simp only [Matrix.add_apply, hC_P_C]
      have hQ0 : Q 0 (0, (0, Sum.inl 0)) (0, (0, Sum.inl 0)) = 0.01 := by simp [Q]
      have hR0 : R 0 idx idx = 0.01 := by simp [R]
      linarith
    rw [hLHS, hLHS_val] at hdiag; linarith
  exact ⟨hMean_ne, hCov_ne,
    vecMean_mqsSeqInnovation_eq_zero 0.01 10 35 50 35 witnessW₀ witnessNbr u hCov hSO 0,
    vecCov_mqsSeqInnovation_eq_mqsInnovCov 0.01 10 35 50 35 witnessW₀ witnessNbr u hCov hSO 0⟩

/-- **Erratum 3 (`mainECC.tex:365, 372`)**: on a genuine well-posed Gaussian realization of the
witness MQS discrete system (`witnessLeaders`, `witnessFollowers`, `witnessNbr`,
`K = (10, 35, 50, 35)`, `Δt = 0.01`, `Q = 0.01 • 1`, `R = 0.01 • 1`, `u = fun _ _ ↦ 1`), the
literal Eq. (17) measurement sequence `literalMeasurementSeq` yields nonzero innovation expectation
and a mismatched innovation covariance, whereas the repaired `mqsMeasurementSeq` yields zero-mean
innovations with exact covariance `mqsInnovCov`. -/
theorem erratum_literalMeasEq_biased_innovation :
    let P₀ : Matrix _ _ ℝ := (0.01 : ℝ) • (1 : Matrix (Fin 4 × (Fin 3 × AgentIdx 2)) _ ℝ)
    let Q : ℕ → Matrix _ _ ℝ := fun _ ↦ (0.01 : ℝ) • 1
    let R : ℕ → Matrix _ _ ℝ := fun _ ↦ (0.01 : ℝ) • 1
    let u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ := fun _ _ ↦ 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx 2) → ℝ)
      (η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx 2) → ℝ)
      (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx 2) → ℝ),
      IsWellPosedStateSpaceCov P₀ Q R ∧ IsGaussianRealization 0 P₀ Q R P x₀ η ν ∧
        vecMean P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
          (fun j ↦ literalMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω)
          0) ≠ 0 ∧
        vecCov P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
          (fun j ↦ literalMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω)
          0) ≠ mqsInnovCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 ∧
        vecMean P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
          (fun j ↦ mqsMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) 0) =
          0 ∧
        vecCov P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 u
          (fun j ↦ mqsMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) 0) =
          mqsInnovCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R 0 := by
  intro P₀ Q R u
  have hCov : IsWellPosedStateSpaceCov P₀ Q R := isWellPosed_witnessCov
  obtain ⟨Ω, mΩ, hNontriv, P, hP, x₀, η, ν, hGauss⟩ :=
    exists_isGaussianRealization_of_isWellPosedStateSpaceCov 0 P₀ Q R hCov
  obtain ⟨hMeanNe, hCovNe, hMeanEq, hCovEq⟩ :=
    literalInnovation_biased_of_isSecondOrderRealization (hGauss.isSecondOrderRealization hCov)
  exact ⟨Ω, mΩ, hNontriv, P, hP, x₀, η, ν, hCov, hGauss, hMeanNe, hCovNe, hMeanEq, hCovEq⟩

end GaussianRealizationExistenceAndErratum

section Witness

open MeasureTheory ProbabilityTheory

/-- Joint intended-domain non-vacuity witness on `(witnessLeaders, witnessFollowers, witnessNbr,
K = (10, 35, 50, 35), Δt = 0.01, Q = 0.01 • 1, R = 0.01 • 1)`: constructs an explicit
`IsGaussianRealization` on a `[Nontrivial]` probability space and verifies reachability, Hurwitz
stability, continuous and discrete observability (rank `60`), well-posedness, `L²(P)` moments,
zero-mean unbiasedness, exact covariance tracking, and strict positive definiteness. -/
theorem witness_mqs_kalman_estimation :
    let m₀ : Fin 4 × (Fin 3 × AgentIdx 2) → ℝ := fun _ ↦ 1
    let P₀ : Matrix _ _ ℝ := (0.01 : ℝ) • (1 : Matrix (Fin 4 × (Fin 3 × AgentIdx 2)) _ ℝ)
    let Q : ℕ → Matrix _ _ ℝ := fun _ ↦ (0.01 : ℝ) • 1
    let R : ℕ → Matrix _ _ ℝ := fun _ ↦ (0.01 : ℝ) • 1
    let u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ := fun _ _ ↦ 1
    witnessW₀ ≠ 0 ∧ IsLeaderReachableByNbr witnessNbr ∧
      (collectiveSysA 10 35 50 35 witnessW₀).IsHurwitzStable ∧
      Matrix.IsObservable (collectiveSysA 10 35 50 35 witnessW₀) (measMatrixC witnessNbr) ∧
      Matrix.IsObservable (discreteSysF 0.01 10 35 50 35 witnessW₀) (measMatrixC witnessNbr) ∧
      Matrix.observabilityRank (discreteSysF 0.01 10 35 50 35 witnessW₀)
        (measMatrixC witnessNbr) = 60 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx 2) → ℝ)
        (η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx 2) → ℝ)
        (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx 2) → ℝ),
        IsWellPosedStateSpaceCov P₀ Q R ∧ IsGaussianRealization m₀ P₀ Q R P x₀ η ν ∧
        IsSecondOrderRealization m₀ P₀ Q R P x₀ η ν ∧
        (∀ k i, MemLp (fun ω ↦ mqsStateTrajectory 0.01 10 35 50 35 witnessW₀ u x₀ η k ω i)
          2 P) ∧
        (∀ k i, MemLp (fun ω ↦ mqsMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η
          ν k ω i) 2 P) ∧
        (∀ k i, MemLp (fun ω ↦ mqsStateEstError P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R
          m₀ u x₀ η ν k ω i) 2 P) ∧
        (∀ k i, MemLp (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R m₀ u
          (fun j ↦ mqsMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) k i)
          2 P) ∧
        (∀ k, vecMean P (mqsStateEstError P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R m₀ u
          x₀ η ν k) = 0) ∧
        (∀ k, vecMean P (mqsPredEstError P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R m₀ u
          x₀ η ν k) = 0) ∧
        (∀ k, vecMean P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R
          m₀ u (fun j ↦ mqsMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω)
          k) = 0) ∧
        (∀ k, vecCov P (mqsStateEstError P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R m₀ u
          x₀ η ν k) = mqsFilteredCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R k) ∧
        (∀ k, vecCov P (mqsPredEstError P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R m₀ u
          x₀ η ν k) = mqsPredictedCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R k) ∧
        (∀ k, vecCov P (fun ω ↦ mqsSeqInnovation P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R m₀ u
          (fun j ↦ mqsMeasurementSeq 0.01 10 35 50 35 witnessW₀ witnessNbr u x₀ η ν j ω) k) =
          mqsInnovCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R k) ∧
        (∀ k, (mqsFilteredCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R k).PosDef ∧
          (mqsPredictedCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R k).PosDef ∧
          (mqsInnovCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R k).PosDef) := by
  intro m₀ P₀ Q R u
  have hCov : IsWellPosedStateSpaceCov P₀ Q R := isWellPosed_witnessCov
  obtain ⟨Ω, mΩ, hNontriv, P, hP, x₀, η, ν, hGauss⟩ :=
    exists_isGaussianRealization_of_isWellPosedStateSpaceCov m₀ P₀ Q R hCov
  have hSO := hGauss.isSecondOrderRealization hCov
  have hFiltPosDef : ∀ k,
      (mqsFilteredCov P₀ 0.01 10 35 50 35 witnessW₀ witnessNbr Q R k).PosDef := fun k ↦ by
    cases k with
    | zero =>
      simpa [mqsFilteredCov_zero] using
        Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 0.01)
    | succ k =>
      exact posDef_mqsFilteredCov_succ_of_posDef_predictedCov 0.01 10 35 50 35 witnessW₀ witnessNbr
        hCov (posDef_mqsPredictedCov_of_posDef_noise 0.01 10 35 50 35 witnessW₀ witnessNbr hCov
          (Matrix.PosDef.one.smul (by norm_num)))
  have hRank : Matrix.observabilityRank (discreteSysF 0.01 10 35 50 35 witnessW₀)
      (measMatrixC witnessNbr) = 60 := by
    simpa using observabilityRank_discreteSysF 0.01 10 35 50 35 witnessW₀
      isLeaderReachableByNbr_witnessNbr
  exact ⟨witness_collective_dynamics.1, isLeaderReachableByNbr_witnessNbr,
    witness_collective_dynamics.2.2.2.2.1,
    isObservable_collectiveSysA 10 35 50 35 witnessW₀ isLeaderReachableByNbr_witnessNbr,
    isObservable_discreteSysF 0.01 10 35 50 35 witnessW₀ isLeaderReachableByNbr_witnessNbr,
    hRank, Ω, mΩ, hNontriv, P, hP, x₀, η, ν, hCov, hGauss, hSO,
    memLp_stateTrajectory _ _ u _ hSO.1 hSO.2.1,
    memLp_measurementSeq _ _ u _ _ hSO.1 hSO.2.1 hSO.2.2.1,
    memLp_stateEstError m₀ P₀ _ _ u _ Q _ R hSO.1 hSO.2.1 hSO.2.2.1,
    memLp_seqInnovation m₀ P₀ _ _ u _ Q _ R hSO.1 hSO.2.1 hSO.2.2.1,
    vecMean_mqsStateEstError_eq_zero 0.01 10 35 50 35 witnessW₀ witnessNbr u hCov hSO,
    vecMean_mqsPredEstError_eq_zero 0.01 10 35 50 35 witnessW₀ witnessNbr u hCov hSO,
    vecMean_mqsSeqInnovation_eq_zero 0.01 10 35 50 35 witnessW₀ witnessNbr u hCov hSO,
    vecCov_mqsStateEstError_eq_mqsFilteredCov 0.01 10 35 50 35 witnessW₀ witnessNbr u hCov hSO,
    vecCov_mqsPredEstError_eq_mqsPredictedCov 0.01 10 35 50 35 witnessW₀ witnessNbr u hCov hSO,
    vecCov_mqsSeqInnovation_eq_mqsInnovCov 0.01 10 35 50 35 witnessW₀ witnessNbr u hCov hSO,
    fun k ↦ ⟨hFiltPosDef k,
      posDef_mqsPredictedCov_of_posDef_noise 0.01 10 35 50 35 witnessW₀ witnessNbr hCov
        (Matrix.PosDef.one.smul (by norm_num)),
      posDef_mqsInnovCov 0.01 10 35 50 35 witnessW₀ witnessNbr hCov k⟩⟩

end Witness

attribute [nolint defsWithUnderscore] discreteSysF discreteSysG stateEstError predEstError
  mqsStateTrajectory mqsMeasurementSeq mqsFilteredCov mqsPredictedCov mqsInnovCov mqsKalmanGain
  mqsFilteredState mqsPredictedState mqsSeqInnovation mqsStateEstError mqsPredEstError
  literalMeasurementSeq

end Papers.arxiv_2111_05821
