module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01466.SystemModel

/-!
# Watermarked Kalman Filter Recursion, Attack Transition, and Normal Invariance

Lean 4 formalization of the received sensor observation stream under deception attack onset,
the steady-state watermarked Kalman filter state-estimate and innovation recursions, the
closed-loop attack filter transition matrix $\mathcal{A} = (I - K C)(A + B L)$, exact sample-path
cancellation of the physical watermark in normal-operation estimation errors and innovations,
and steady-state second-order normal innovation moments from `arXiv:2101.01466v1`, proved under
standard Lean axioms.

## Main declarations

- **Received Observations & Watermarked Kalman Recursion**: `receivedObs`, `kalmanFiltSeq`,
  `kalmanPredSeq`, `kalmanInnovSeq`, `kalmanPredSeq_eq_add`, `kalmanFiltSeq_congr_obs`,
  `kalmanPredSeq_congr_obs`, `kalmanInnovSeq_congr_obs`, `kalmanFiltSeq_receivedObs_of_lt`,
  `kalmanPredSeq_receivedObs_of_lt`, `kalmanInnovSeq_receivedObs_of_lt`,
  `kalmanInnovSeq_eq_sub`, `kalmanInnovSeq_attackObsSeq`,
  `kalmanInnovSeq_receivedObs_attackObsSeq_of_le`, `kalmanFiltSeq_succ_eq_add_mulVec_innov`,
  `kalmanFiltSeq_add_mulVec_innov`, `attackFilterMatrix`,
  `kalmanFiltSeq_succ_eq_attackFilterMatrix`, `kalmanFiltSeq_add_attackFilterMatrix`.
- **Normal-Operation Coupling & Exact Watermark Invariance**: `watermarkedPlantStateSeq`,
  `watermarkedPlantObsSeq`, `watermarkedPlantStateSeq_sub_kalmanPredSeq`,
  `kalmanInnovSeq_watermarkedPlantObsSeq_eq_pred_err`, `kalmanInnovSeq_watermarkedPlantObsSeq`,
  `watermarkedPlantStateSeq_sub_kalmanFiltSeq_succ`,
  `watermarkedPlantStateSeq_sub_kalmanFiltSeq_congr`,
  `watermarkedPlantStateSeq_sub_kalmanPredSeq_congr`,
  `kalmanInnovSeq_watermarkedPlantObsSeq_congr`.
- **Normal Innovation Second-Order Moments**: `memLp_normalInnov`,
  `vecMean_normalInnov_eq_zero`, `vecCov_normalInnov`, `vecSecondMoment_normalInnov`,
  `isVecUncorrelated_normalInnov`, `vecCov_sum_normalInnov_watermark`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{fig:sche_system_attack}`, `\label{eqn:est_state_update}`–`\label{eqn:gamma_k}`,
  `\label{eqn:xF_k_k_1}`–`\label{eqn:gamma_k_attack}`, `\label{eqn:gamma_e_attack}`,
  `\label{eqn:gamma_attack_apndx}`, `\label{eqn:xf_k_k_apndx_1}`, `\label{eqn:xf_k_k_apndx_2}`,
  `\label{eqn:xF_k_1_k_1}`: `receivedObs`, `kalmanFiltSeq`, `kalmanPredSeq`, `kalmanInnovSeq`,
  `kalmanInnovSeq_eq_sub`, `kalmanInnovSeq_attackObsSeq`,
  `kalmanInnovSeq_receivedObs_attackObsSeq_of_le`, `kalmanFiltSeq_succ_eq_add_mulVec_innov`,
  `kalmanFiltSeq_add_mulVec_innov`, `attackFilterMatrix`,
  `kalmanFiltSeq_succ_eq_attackFilterMatrix`, `kalmanFiltSeq_add_attackFilterMatrix`.
- `\label{eqn:gamma_e}`, `\label{eqn:f_gamma_normal}`, `\label{eqn:sgima_sq_gamma_e}`,
  `\label{eqn:Sigma_gamma_apn_corr1p1}`: `watermarkedPlantStateSeq`, `watermarkedPlantObsSeq`,
  `watermarkedPlantStateSeq_sub_kalmanPredSeq`, `kalmanInnovSeq_watermarkedPlantObsSeq`,
  `watermarkedPlantStateSeq_sub_kalmanFiltSeq_congr`,
  `kalmanInnovSeq_watermarkedPlantObsSeq_congr`, `vecMean_normalInnov_eq_zero`,
  `vecCov_normalInnov`, `vecSecondMoment_normalInnov`, `isVecUncorrelated_normalInnov`,
  `vecCov_sum_normalInnov_watermark`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

/-! ### Received Observations and Watermarked Kalman Filter Recursion -/

section ReceivedObsAndWatermarkedKalman
variable {nx np nm : Type*}

/-- Observation stream received by the estimator under an attack onset time $\nu \in \mathbb{N}$:
$\bar{y}_k = y_k$ for $k < \nu$ and $\bar{y}_k = z_k$ for $k \ge \nu$. -/
def receivedObs (y z : ℕ → nm → ℝ) (ν k : ℕ) : nm → ℝ :=
  if k < ν then y k else z k

/-- Definitional unfolding of `receivedObs`. -/
theorem receivedObs_def (y z : ℕ → nm → ℝ) (ν k : ℕ) :
    receivedObs y z ν k = if k < ν then y k else z k := by rfl

/-- Pre-attack observation `receivedObs y z ν k = y k` for `k < ν`. -/
@[simp, grind =] lemma receivedObs_of_lt (y z : ℕ → nm → ℝ) {ν k : ℕ} (hk : k < ν) :
    receivedObs y z ν k = y k := by
  simp [receivedObs_def, hk]

/-- Post-attack observation `receivedObs y z ν k = z k` for `ν ≤ k`. -/
@[simp, grind =] lemma receivedObs_of_ge (y z : ℕ → nm → ℝ) {ν k : ℕ} (hk : ν ≤ k) :
    receivedObs y z ν k = z k := by
  simp [receivedObs_def, Nat.not_lt.mpr hk]

section KalmanFilterRecursion
variable [Fintype nx] [Fintype np] [Fintype nm]

section SeqDefs
variable (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
  (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (xhat₀ : nx → ℝ) (e : ℕ → np → ℝ)

/-- Filtered state-estimate sequence $\hat{x}_{k|k}$ driven by watermarked control
$u_k = L \hat{x}_{k|k} + e_k$ and received observations `obs`. -/
def kalmanFiltSeq (obs : ℕ → nm → ℝ) : ℕ → nx → ℝ
  | 0 => xhat₀
  | k + 1 =>
      let xPred := A *ᵥ kalmanFiltSeq obs k +
        B *ᵥ watermarkedControl L (kalmanFiltSeq obs k) (e k)
      xPred + K *ᵥ (obs (k + 1) - C *ᵥ xPred)

/-- Recursor form of `kalmanFiltSeq`. -/
theorem kalmanFiltSeq_def (obs : ℕ → nm → ℝ) :
    kalmanFiltSeq A B C K L xhat₀ e obs = Nat.rec xhat₀ fun k xk ↦
      let xPred := A *ᵥ xk + B *ᵥ watermarkedControl L xk (e k)
      xPred + K *ᵥ (obs (k + 1) - C *ᵥ xPred) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun xk ↦ A *ᵥ xk + B *ᵥ watermarkedControl L xk (e k) +
      K *ᵥ (obs (k + 1) - C *ᵥ (A *ᵥ xk + B *ᵥ watermarkedControl L xk (e k)))) ih

/-- One-step predicted state-estimate sequence $\hat{x}_{k+1|k} = A \hat{x}_{k|k} +
B(L\hat{x}_{k|k} + e_k)$. -/
def kalmanPredSeq (obs : ℕ → nm → ℝ) (k : ℕ) : nx → ℝ :=
  A *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k +
    B *ᵥ watermarkedControl L (kalmanFiltSeq A B C K L xhat₀ e obs k) (e k)

/-- Definitional unfolding of `kalmanPredSeq`. -/
theorem kalmanPredSeq_def (obs : ℕ → nm → ℝ) :
    kalmanPredSeq A B C K L xhat₀ e obs = fun k ↦
      A *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k +
        B *ᵥ watermarkedControl L (kalmanFiltSeq A B C K L xhat₀ e obs k) (e k) := by rfl

/-- Watermarked Kalman innovation $\bar{\gamma}_{k+1} = \mathrm{obs}_{k+1} - C \hat{x}_{k+1|k}$. -/
def kalmanInnovSeq (obs : ℕ → nm → ℝ) (k : ℕ) : nm → ℝ :=
  obs (k + 1) - C *ᵥ kalmanPredSeq A B C K L xhat₀ e obs k

/-- Definitional unfolding of `kalmanInnovSeq`. -/
theorem kalmanInnovSeq_def (obs : ℕ → nm → ℝ) :
    kalmanInnovSeq A B C K L xhat₀ e obs = fun k ↦
      obs (k + 1) - C *ᵥ kalmanPredSeq A B C K L xhat₀ e obs k := by rfl

/-- Initial filtered state `kalmanFiltSeq ... 0 = xhat₀`. -/
@[simp, grind =] lemma kalmanFiltSeq_zero (obs : ℕ → nm → ℝ) :
    kalmanFiltSeq A B C K L xhat₀ e obs 0 = xhat₀ := by rfl

/-- Evaluation of `kalmanPredSeq` at epoch `k`. -/
@[simp, grind =] lemma kalmanPredSeq_apply (obs : ℕ → nm → ℝ) (k : ℕ) :
    kalmanPredSeq A B C K L xhat₀ e obs k = A *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k +
      B *ᵥ watermarkedControl L (kalmanFiltSeq A B C K L xhat₀ e obs k) (e k) := by rfl

/-- Evaluation of `kalmanInnovSeq` at epoch `k`. -/
@[simp, grind =] lemma kalmanInnovSeq_apply (obs : ℕ → nm → ℝ) (k : ℕ) :
    kalmanInnovSeq A B C K L xhat₀ e obs k =
      obs (k + 1) - C *ᵥ kalmanPredSeq A B C K L xhat₀ e obs k := by rfl

/-- Measurement update recursion for `kalmanFiltSeq` at `k + 1`. -/
@[simp, grind =] lemma kalmanFiltSeq_succ (obs : ℕ → nm → ℝ) (k : ℕ) :
    kalmanFiltSeq A B C K L xhat₀ e obs (k + 1) = kalmanPredSeq A B C K L xhat₀ e obs k +
      K *ᵥ kalmanInnovSeq A B C K L xhat₀ e obs k := by rfl

/-- Closed-loop expansion $\hat{x}_{k+1|k} = (A + B L) \hat{x}_{k|k} + B e_k$ of `kalmanPredSeq`. -/
theorem kalmanPredSeq_eq_add (obs : ℕ → nm → ℝ) (k : ℕ) :
    kalmanPredSeq A B C K L xhat₀ e obs k =
      (A + B * L) *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k + B *ᵥ e k := by
  rw [kalmanPredSeq_apply, watermarkedControl_def, Matrix.mulVec_add, Matrix.add_mulVec,
    Matrix.mulVec_mulVec, add_assoc]

/-- Causal prefix congruence for `kalmanFiltSeq` over measurement epochs `1, ..., k`. -/
theorem kalmanFiltSeq_congr_obs {obs₁ obs₂ : ℕ → nm → ℝ} {k : ℕ}
    (hobs : ∀ j < k, obs₁ (j + 1) = obs₂ (j + 1)) :
    kalmanFiltSeq A B C K L xhat₀ e obs₁ k = kalmanFiltSeq A B C K L xhat₀ e obs₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hfk := ih fun j hj ↦ hobs j (Nat.lt_succ_of_lt hj)
    rw [kalmanFiltSeq_succ, kalmanFiltSeq_succ, kalmanInnovSeq_apply, kalmanInnovSeq_apply,
      kalmanPredSeq_apply, kalmanPredSeq_apply, hfk, hobs k (Nat.lt_succ_self k)]

/-- Causal prefix congruence for `kalmanPredSeq`. -/
theorem kalmanPredSeq_congr_obs {obs₁ obs₂ : ℕ → nm → ℝ} {k : ℕ}
    (hobs : ∀ j < k, obs₁ (j + 1) = obs₂ (j + 1)) :
    kalmanPredSeq A B C K L xhat₀ e obs₁ k = kalmanPredSeq A B C K L xhat₀ e obs₂ k := by
  rw [kalmanPredSeq_apply, kalmanPredSeq_apply, kalmanFiltSeq_congr_obs A B C K L xhat₀ e hobs]

/-- Causal prefix congruence for `kalmanInnovSeq`. -/
theorem kalmanInnovSeq_congr_obs {obs₁ obs₂ : ℕ → nm → ℝ} {k : ℕ}
    (hobs : ∀ j ≤ k, obs₁ (j + 1) = obs₂ (j + 1)) :
    kalmanInnovSeq A B C K L xhat₀ e obs₁ k = kalmanInnovSeq A B C K L xhat₀ e obs₂ k := by
  rw [kalmanInnovSeq_apply, kalmanInnovSeq_apply, hobs k le_rfl,
    kalmanPredSeq_congr_obs A B C K L xhat₀ e fun j hj ↦ hobs j hj.le]

/-- Pre-attack agreement of `kalmanFiltSeq` for `k < ν`. -/
theorem kalmanFiltSeq_receivedObs_of_lt (y z : ℕ → nm → ℝ) {ν k : ℕ} (hk : k < ν) :
    kalmanFiltSeq A B C K L xhat₀ e (receivedObs y z ν) k =
      kalmanFiltSeq A B C K L xhat₀ e y k :=
  kalmanFiltSeq_congr_obs A B C K L xhat₀ e fun j hj ↦ receivedObs_of_lt y z (by omega)

/-- Pre-attack agreement of `kalmanPredSeq` for `k < ν`. -/
theorem kalmanPredSeq_receivedObs_of_lt (y z : ℕ → nm → ℝ) {ν k : ℕ} (hk : k < ν) :
    kalmanPredSeq A B C K L xhat₀ e (receivedObs y z ν) k =
      kalmanPredSeq A B C K L xhat₀ e y k :=
  kalmanPredSeq_congr_obs A B C K L xhat₀ e fun j hj ↦ receivedObs_of_lt y z (by omega)

/-- Pre-attack agreement of `kalmanInnovSeq` for `k + 1 < ν`. -/
theorem kalmanInnovSeq_receivedObs_of_lt (y z : ℕ → nm → ℝ) {ν k : ℕ} (hk : k + 1 < ν) :
    kalmanInnovSeq A B C K L xhat₀ e (receivedObs y z ν) k =
      kalmanInnovSeq A B C K L xhat₀ e y k :=
  kalmanInnovSeq_congr_obs A B C K L xhat₀ e fun j hj ↦ receivedObs_of_lt y z (by omega)

/-- Explicit expansion $\bar{\gamma}_{k+1} = \mathrm{obs}_{k+1} - C(A + B L)\hat{x}_{k|k} -
C B e_k$ of `kalmanInnovSeq`. -/
theorem kalmanInnovSeq_eq_sub (obs : ℕ → nm → ℝ) (k : ℕ) :
    kalmanInnovSeq A B C K L xhat₀ e obs k =
      obs (k + 1) - (C * (A + B * L)) *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k -
        (C * B) *ᵥ e k := by
  rw [kalmanInnovSeq_apply, kalmanPredSeq_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, sub_add_eq_sub_sub]

/-- Attacked innovation expansion when `obs = attackObsSeq Aa z₀ wa`:
$\widetilde{\gamma}_{k+1} = w_{a,k} + A_a z_k - C(A + B L)\hat{x}^F_{k|k} - C B e_k$. -/
theorem kalmanInnovSeq_attackObsSeq (Aa : Matrix nm nm ℝ) (z₀ : nm → ℝ)
    (wa : ℕ → nm → ℝ) (k : ℕ) :
    kalmanInnovSeq A B C K L xhat₀ e (attackObsSeq Aa z₀ wa) k =
      wa k + Aa *ᵥ attackObsSeq Aa z₀ wa k -
        (C * (A + B * L)) *ᵥ kalmanFiltSeq A B C K L xhat₀ e (attackObsSeq Aa z₀ wa) k -
        (C * B) *ᵥ e k := by
  rw [kalmanInnovSeq_eq_sub, attackObsSeq_succ, add_comm (Aa *ᵥ _) (wa k)]

/-- Post-attack innovation expansion under `receivedObs y (attackObsSeq Aa z₀ wa) ν` for
`ν ≤ k + 1`. -/
theorem kalmanInnovSeq_receivedObs_attackObsSeq_of_le (y : ℕ → nm → ℝ) (Aa : Matrix nm nm ℝ)
    (z₀ : nm → ℝ) (wa : ℕ → nm → ℝ) {ν k : ℕ} (hk : ν ≤ k + 1) :
    kalmanInnovSeq A B C K L xhat₀ e (receivedObs y (attackObsSeq Aa z₀ wa) ν) k =
      wa k + Aa *ᵥ attackObsSeq Aa z₀ wa k -
        (C * (A + B * L)) *ᵥ
          kalmanFiltSeq A B C K L xhat₀ e (receivedObs y (attackObsSeq Aa z₀ wa) ν) k -
        (C * B) *ᵥ e k := by
  rw [kalmanInnovSeq_eq_sub, receivedObs_of_ge y _ hk, attackObsSeq_succ,
    add_comm (Aa *ᵥ _) (wa k)]

/-- Innovation-driven recursion $\hat{x}_{k+1|k+1} = (A + B L)\hat{x}_{k|k} + B e_k +
K \bar{\gamma}_{k+1}$. -/
theorem kalmanFiltSeq_succ_eq_add_mulVec_innov (obs : ℕ → nm → ℝ) (k : ℕ) :
    kalmanFiltSeq A B C K L xhat₀ e obs (k + 1) =
      (A + B * L) *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k + B *ᵥ e k +
        K *ᵥ kalmanInnovSeq A B C K L xhat₀ e obs k := by
  rw [kalmanFiltSeq_succ, kalmanPredSeq_eq_add]

end SeqDefs

section AttackFilterMatrix
variable [DecidableEq nx]

/-- Multi-step innovation-driven unrolling of `kalmanFiltSeq` from epoch `k` to `k + d`. -/
theorem kalmanFiltSeq_add_mulVec_innov (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (xhat₀ : nx → ℝ)
    (e : ℕ → np → ℝ) (obs : ℕ → nm → ℝ) (k d : ℕ) :
    kalmanFiltSeq A B C K L xhat₀ e obs (k + d) =
      ((A + B * L) ^ d) *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k +
        ∑ j ∈ Finset.range d, ((A + B * L) ^ (d - 1 - j)) *ᵥ
          (B *ᵥ e (k + j) + K *ᵥ kalmanInnovSeq A B C K L xhat₀ e obs (k + j)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, kalmanFiltSeq_succ_eq_add_mulVec_innov, add_assoc ((A + B * L) *ᵥ _), ih,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
      add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < d := Finset.mem_range.mp hj
    rw [Matrix.mulVec_mulVec, ← pow_succ', show d - 1 - j + 1 = d - j by omega]

/-- Closed-loop filter transition matrix $\mathcal{A} = (I - K C)(A + B L)$ under attack. -/
def attackFilterMatrix (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) : Matrix nx nx ℝ :=
  (1 - K * C) * (A + B * L)

/-- Definitional unfolding of `attackFilterMatrix`. -/
theorem attackFilterMatrix_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) :
    attackFilterMatrix A B C K L = (1 - K * C) * (A + B * L) := by rfl
/-- Entry `(i, j)` of `attackFilterMatrix`. -/
@[simp, grind =] lemma attackFilterMatrix_apply (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (i j : nx) :
    attackFilterMatrix A B C K L i j =
      (((1 : Matrix nx nx ℝ) - K * C) * (A + B * L)) i j := by rfl
/-- Observation-driven filtered state recursion
$\hat{x}_{k+1|k+1} = K\,\mathrm{obs}_{k+1} + \mathcal{A}\hat{x}_{k|k} + (I - K C) B e_k$. -/
theorem kalmanFiltSeq_succ_eq_attackFilterMatrix (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (xhat₀ : nx → ℝ)
    (e : ℕ → np → ℝ) (obs : ℕ → nm → ℝ) (k : ℕ) :
    kalmanFiltSeq A B C K L xhat₀ e obs (k + 1) =
      K *ᵥ obs (k + 1) +
        attackFilterMatrix A B C K L *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k +
        ((1 - K * C) * B) *ᵥ e k := by
  rw [kalmanFiltSeq_succ, kalmanInnovSeq_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    attackFilterMatrix_def]
  have h1 : kalmanPredSeq A B C K L xhat₀ e obs k +
      (K *ᵥ obs (k + 1) - (K * C) *ᵥ kalmanPredSeq A B C K L xhat₀ e obs k) =
      K *ᵥ obs (k + 1) + (1 - K * C) *ᵥ kalmanPredSeq A B C K L xhat₀ e obs k := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [h1, kalmanPredSeq_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    add_assoc]
/-- Multi-step observation-driven unrolling of `kalmanFiltSeq` via `attackFilterMatrix` from epoch
`k` to `k + d`. -/
theorem kalmanFiltSeq_add_attackFilterMatrix (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (xhat₀ : nx → ℝ)
    (e : ℕ → np → ℝ) (obs : ℕ → nm → ℝ) (k d : ℕ) :
    kalmanFiltSeq A B C K L xhat₀ e obs (k + d) =
      (attackFilterMatrix A B C K L ^ d) *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k +
        ∑ j ∈ Finset.range d, (attackFilterMatrix A B C K L ^ (d - 1 - j)) *ᵥ
          (K *ᵥ obs (k + j + 1) + ((1 - K * C) * B) *ᵥ e (k + j)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : kalmanFiltSeq A B C K L xhat₀ e obs (k + d + 1) =
        attackFilterMatrix A B C K L *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs (k + d) +
          (K *ᵥ obs (k + d + 1) + ((1 - K * C) * B) *ᵥ e (k + d)) := by
      rw [kalmanFiltSeq_succ_eq_attackFilterMatrix]; abel
    rw [← add_assoc, hstep, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Matrix.mulVec_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mulVec, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < d := Finset.mem_range.mp hj
    rw [Matrix.mulVec_mulVec, ← pow_succ', show d - 1 - j + 1 = d - j by omega]
end AttackFilterMatrix
end KalmanFilterRecursion

/-! ### Normal-Operation Plant Coupling and Exact Watermark Invariance -/

section NormalOperationInvariance
variable [Fintype nx] [Fintype np] [Fintype nm]
/-- Closed-loop plant state trajectory $x_k$ during normal watermarked operation, evolving via
$x_0$ and $x_{k+1} = A x_k + B (L \hat{x}_{k|k} + e_k) + w_k$. -/
def watermarkedPlantStateSeq (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (x₀ xhat₀ : nx → ℝ)
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) : nx → ℝ :=
  ((Nat.rec (motive := fun _ ↦ (nx → ℝ) × (nx → ℝ)) (x₀, xhat₀) fun j prev ↦
    let u := watermarkedControl L prev.2 (e j)
    let xNext := watermarkStateStep A B prev.1 u (w j)
    let yNext := watermarkObs C xNext (v (j + 1))
    let xPred := A *ᵥ prev.2 + B *ᵥ u
    (xNext, xPred + K *ᵥ (yNext - C *ᵥ xPred))) k).1
/-- Closed-loop sensor measurement sequence $y_k = C x_k + v_k$ during normal watermarked
operation. -/
def watermarkedPlantObsSeq (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (x₀ xhat₀ : nx → ℝ)
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) : nm → ℝ :=
  watermarkObs C (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v k) (v k)

section NormalIdentities
variable (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
  (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (x₀ xhat₀ : nx → ℝ)
/-- Definitional unfolding of `watermarkedPlantObsSeq`. -/
theorem watermarkedPlantObsSeq_def (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) :
    watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v = fun k ↦
      watermarkObs C (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v k) (v k) := by rfl
/-- Evaluation of `watermarkedPlantObsSeq` at epoch `k`. -/
@[simp, grind =] lemma watermarkedPlantObsSeq_apply
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v k =
      watermarkObs C (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v k) (v k) := by rfl
private lemma watermarkedNormalPair_snd_eq_kalmanFiltSeq
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    ((Nat.rec (motive := fun _ ↦ (nx → ℝ) × (nx → ℝ)) (x₀, xhat₀) fun j prev ↦
      let u := watermarkedControl L prev.2 (e j)
      let xNext := watermarkStateStep A B prev.1 u (w j)
      let yNext := watermarkObs C xNext (v (j + 1))
      let xPred := A *ᵥ prev.2 + B *ᵥ u
      (xNext, xPred + K *ᵥ (yNext - C *ᵥ xPred))) k).2 =
      kalmanFiltSeq A B C K L xhat₀ e (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [kalmanFiltSeq_succ, kalmanInnovSeq_apply, kalmanPredSeq_apply,
      watermarkedPlantObsSeq_apply, ← ih]
    rfl
/-- Initial plant state `watermarkedPlantStateSeq ... 0 = x₀`. -/
@[simp, grind =] lemma watermarkedPlantStateSeq_zero
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) :
    watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v 0 = x₀ := by rfl
/-- One-step plant state recursion for `watermarkedPlantStateSeq`. -/
@[simp, grind =] lemma watermarkedPlantStateSeq_succ
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v (k + 1) =
      watermarkStateStep A B (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v k)
        (watermarkedControl L
          (kalmanFiltSeq A B C K L xhat₀ e
            (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v) k) (e k)) (w k) := by
  exact congrArg
    (fun xhat ↦ watermarkStateStep A B
      (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v k)
      (watermarkedControl L xhat (e k)) (w k))
    (watermarkedNormalPair_snd_eq_kalmanFiltSeq A B C K L x₀ xhat₀ e w v k)

/-- Recursor characterization of `watermarkedPlantStateSeq` driven by `watermarkStateStep`,
`watermarkedControl`, and `kalmanFiltSeq`. -/
theorem watermarkedPlantStateSeq_def (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) :
    watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v =
      Nat.rec x₀ fun k xk ↦
        watermarkStateStep A B xk
          (watermarkedControl L
            (kalmanFiltSeq A B C K L xhat₀ e
              (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v) k) (e k)) (w k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v (k + 1) =
      watermarkStateStep A B _ _ (w k)
    rw [watermarkedPlantStateSeq_succ, ih]

/-- **Exact cancellation of the watermark in the one-step prediction error**:
$x_{k+1} - \hat{x}_{k+1|k} = A(x_k - \hat{x}_{k|k}) + w_k$. -/
theorem watermarkedPlantStateSeq_sub_kalmanPredSeq
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    let y := watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v
    watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v (k + 1) -
        kalmanPredSeq A B C K L xhat₀ e y k =
      A *ᵥ (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v k -
          kalmanFiltSeq A B C K L xhat₀ e y k) + w k := by
  intro y
  dsimp only [y]
  rw [watermarkedPlantStateSeq_succ, watermarkStateStep_def, kalmanPredSeq_apply,
    Matrix.mulVec_sub]
  abel

/-- Normal-operation innovation expressed via the one-step prediction error:
$\gamma_{k+1} = C (x_{k+1} - \hat{x}_{k+1|k}) + v_{k+1}$. -/
theorem kalmanInnovSeq_watermarkedPlantObsSeq_eq_pred_err
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    let y := watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v
    kalmanInnovSeq A B C K L xhat₀ e y k =
      C *ᵥ (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v (k + 1) -
          kalmanPredSeq A B C K L xhat₀ e y k) + v (k + 1) := by
  intro y
  dsimp only [y]
  rw [kalmanInnovSeq_apply, watermarkedPlantObsSeq_apply, watermarkObs_def, Matrix.mulVec_sub]
  abel

/-- Normal-operation innovation expressed via the filtered estimation error and noises:
$\gamma_{k+1} = C A (x_k - \hat{x}_{k|k}) + C w_k + v_{k+1}$. -/
theorem kalmanInnovSeq_watermarkedPlantObsSeq
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    let y := watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v
    kalmanInnovSeq A B C K L xhat₀ e y k =
      (C * A) *ᵥ (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v k -
          kalmanFiltSeq A B C K L xhat₀ e y k) + C *ᵥ w k + v (k + 1) := by
  intro y
  dsimp only [y]
  rw [kalmanInnovSeq_watermarkedPlantObsSeq_eq_pred_err,
    watermarkedPlantStateSeq_sub_kalmanPredSeq, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- One-step recursion for the filtered estimation error $x_{k+1} - \hat{x}_{k+1|k+1}$, showing
no dependence on `L` or `e`. -/
theorem watermarkedPlantStateSeq_sub_kalmanFiltSeq_succ
    (e : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    let y := watermarkedPlantObsSeq A B C K L x₀ xhat₀ e w v
    let errPred := A *ᵥ (watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v k -
        kalmanFiltSeq A B C K L xhat₀ e y k) + w k
    watermarkedPlantStateSeq A B C K L x₀ xhat₀ e w v (k + 1) -
        kalmanFiltSeq A B C K L xhat₀ e y (k + 1) =
      errPred - K *ᵥ (C *ᵥ errPred + v (k + 1)) := by
  intro y errPred
  dsimp only [y, errPred]
  rw [kalmanFiltSeq_succ, kalmanInnovSeq_watermarkedPlantObsSeq_eq_pred_err,
    sub_add_eq_sub_sub, watermarkedPlantStateSeq_sub_kalmanPredSeq]

/-- **Exact sample-path watermark invariance of the filtered estimation error** $x_k -
\hat{x}_{k|k}$ across any two watermark sequences `e₁, e₂`. -/
theorem watermarkedPlantStateSeq_sub_kalmanFiltSeq_congr
    (e₁ e₂ : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    watermarkedPlantStateSeq A B C K L x₀ xhat₀ e₁ w v k -
        kalmanFiltSeq A B C K L xhat₀ e₁
          (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e₁ w v) k =
      watermarkedPlantStateSeq A B C K L x₀ xhat₀ e₂ w v k -
        kalmanFiltSeq A B C K L xhat₀ e₂
          (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e₂ w v) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [watermarkedPlantStateSeq_sub_kalmanFiltSeq_succ,
      watermarkedPlantStateSeq_sub_kalmanFiltSeq_succ, ih]

/-- **Exact sample-path watermark invariance of the one-step prediction error**
$x_{k+1} - \hat{x}_{k+1|k}$ across any two watermark sequences `e₁, e₂`. -/
theorem watermarkedPlantStateSeq_sub_kalmanPredSeq_congr
    (e₁ e₂ : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    watermarkedPlantStateSeq A B C K L x₀ xhat₀ e₁ w v (k + 1) -
        kalmanPredSeq A B C K L xhat₀ e₁
          (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e₁ w v) k =
      watermarkedPlantStateSeq A B C K L x₀ xhat₀ e₂ w v (k + 1) -
        kalmanPredSeq A B C K L xhat₀ e₂
          (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e₂ w v) k := by
  rw [watermarkedPlantStateSeq_sub_kalmanPredSeq, watermarkedPlantStateSeq_sub_kalmanPredSeq,
    watermarkedPlantStateSeq_sub_kalmanFiltSeq_congr A B C K L x₀ xhat₀ e₁ e₂ w v k]

/-- **Exact sample-path watermark invariance of the normal Kalman innovation** $\gamma_{k+1}$
across any two watermark sequences `e₁, e₂`. -/
theorem kalmanInnovSeq_watermarkedPlantObsSeq_congr
    (e₁ e₂ : ℕ → np → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → nm → ℝ) (k : ℕ) :
    kalmanInnovSeq A B C K L xhat₀ e₁ (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e₁ w v) k =
      kalmanInnovSeq A B C K L xhat₀ e₂ (watermarkedPlantObsSeq A B C K L x₀ xhat₀ e₂ w v) k := by
  rw [kalmanInnovSeq_watermarkedPlantObsSeq, kalmanInnovSeq_watermarkedPlantObsSeq,
    watermarkedPlantStateSeq_sub_kalmanFiltSeq_congr A B C K L x₀ xhat₀ e₁ e₂ w v k]

end NormalIdentities
end NormalOperationInvariance

/-! ### Steady-State Second-Order Normal Innovation Moments -/

section NormalInnovationMoments
variable {Ω : Type*} [MeasurableSpace Ω] [Fintype nx] {μ : Measure Ω}

/-- Coordinatewise $L^2(\mu)$ membership of $\gamma(\omega) = C\,\mathrm{err}(\omega) +
v(\omega)$. -/
theorem memLp_normalInnov (C : Matrix nm nx ℝ) {err : Ω → nx → ℝ} {v : Ω → nm → ℝ}
    (herr : ∀ i, MemLp (fun ω ↦ err ω i) 2 μ) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ) (i : nm) :
    MemLp (fun ω ↦ (C *ᵥ err ω + v ω) i) 2 μ :=
  (memLp_mulVec C herr i).add (hv i)

section ProbMoments
variable [IsProbabilityMeasure μ] (C : Matrix nm nx ℝ) {err : Ω → nx → ℝ} {v : Ω → nm → ℝ}
  (herr : ∀ i, MemLp (fun ω ↦ err ω i) 2 μ) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ)
include herr hv

/-- Zero-mean property $\mathbb{E}[\gamma] = 0$ of the normal innovation. -/
theorem vecMean_normalInnov_eq_zero (herr_mean : vecMean μ err = 0)
    (hv_mean : vecMean μ v = 0) :
    vecMean μ (fun ω ↦ C *ᵥ err ω + v ω) = 0 := by
  rw [vecMean_add (fun i ↦ (memLp_mulVec C herr i).integrable one_le_two)
      (fun i ↦ (hv i).integrable one_le_two),
    vecMean_mulVec C (fun i ↦ (herr i).integrable one_le_two), herr_mean, hv_mean,
    Matrix.mulVec_zero, add_zero]

/-- Steady-state normal innovation covariance $\mathrm{Cov}(\gamma) = \mathrm{kalmanInnovCov}\; C\;
R\; P$. -/
theorem vecCov_normalInnov {P : Matrix nx nx ℝ} {R : Matrix nm nm ℝ}
    (herr_cov : vecCov μ err = P) (hv_cov : vecCov μ v = R)
    (herr_v : IsVecUncorrelated μ err v) :
    vecCov μ (fun ω ↦ C *ᵥ err ω + v ω) = kalmanInnovCov C R P := by
  rw [vecCov_add_of_isVecUncorrelated (memLp_mulVec C herr) hv
      (isVecUncorrelated_mulVec_left herr hv herr_v C),
    vecCov_mulVec C herr, herr_cov, hv_cov, kalmanInnovCov_def]

/-- Steady-state normal innovation raw second moment $\mathbb{E}[\gamma \gamma^\top] =
\mathrm{kalmanInnovCov}\; C\; R\; P$. -/
theorem vecSecondMoment_normalInnov {P : Matrix nx nx ℝ} {R : Matrix nm nm ℝ}
    (herr_mean : vecMean μ err = 0) (hv_mean : vecMean μ v = 0)
    (herr_cov : vecCov μ err = P) (hv_cov : vecCov μ v = R)
    (herr_v : IsVecUncorrelated μ err v) :
    vecSecondMoment μ (fun ω ↦ C *ᵥ err ω + v ω) = kalmanInnovCov C R P := by
  rw [vecSecondMoment_eq_secondMomentMatrix (memLp_normalInnov C herr hv),
    vecMean_normalInnov_eq_zero C herr hv herr_mean hv_mean,
    vecCov_normalInnov C herr hv herr_cov hv_cov herr_v]
  ext i j
  simp [secondMomentMatrix_apply]

/-- Uncorrelatedness between the normal innovation $\gamma(\omega) = C\,\mathrm{err}(\omega) +
v(\omega)$ and the physical watermark $e(\omega)$. -/
theorem isVecUncorrelated_normalInnov {e : Ω → np → ℝ} (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 μ)
    (herr_e : IsVecUncorrelated μ err e) (hv_e : IsVecUncorrelated μ v e) :
    IsVecUncorrelated μ (fun ω ↦ C *ᵥ err ω + v ω) e :=
  isVecUncorrelated_add_left (memLp_mulVec C herr) hv he
    (isVecUncorrelated_mulVec_left herr he herr_e C) hv_e

/-- Block-diagonal joint covariance matrix $\mathrm{diag}(\Sigma_\gamma, \Sigma_e)$ of the stacked
vector $(\gamma, e)$ during normal operation. -/
theorem vecCov_sum_normalInnov_watermark {P : Matrix nx nx ℝ} {R : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} {e : Ω → np → ℝ} (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 μ)
    (herr_cov : vecCov μ err = P) (hv_cov : vecCov μ v = R) (he_cov : vecCov μ e = Se)
    (herr_v : IsVecUncorrelated μ err v) (herr_e : IsVecUncorrelated μ err e)
    (hv_e : IsVecUncorrelated μ v e) :
    vecCov μ (fun ω ↦ Sum.elim (C *ᵥ err ω + v ω) (e ω)) =
      Matrix.fromBlocks (kalmanInnovCov C R P) 0 0 Se := by
  have hγe := isVecUncorrelated_normalInnov C herr hv he herr_e hv_e
  rw [vecCov_sum_eq_fromBlocks, vecCov_normalInnov C herr hv herr_cov hv_cov herr_v, he_cov,
    vecCrossCov_eq_zero_of_isVecUncorrelated hγe,
    vecCrossCov_eq_zero_of_isVecUncorrelated hγe.symm]

end ProbMoments
end NormalInnovationMoments
end ReceivedObsAndWatermarkedKalman

end Papers.arxiv_2101_01466

end
