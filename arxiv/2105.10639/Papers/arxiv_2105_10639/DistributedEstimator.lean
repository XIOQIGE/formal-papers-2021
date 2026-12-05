module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Nader Meskin, Usman A. Khan, "Simultaneous Distributed
   Estimation and Attack Detection/Isolation in Social Networks: Structural Observability,
   Kronecker-Product Network, and Chi-Square Detector", arXiv:2105.10639 (v1),
   https://arxiv.org/abs/2105.10639. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10639.StructuralObservability

/-!
# Single Time-Scale Distributed Estimator, Error Dynamics, and Residual Attack Isolation

This module formalizes Sections 1–3 of the distributed estimation and attack isolation pipeline
(Equations (3)–(9) from Section 3 `\label{sec_main}`, building on the sensor measurement model
`\label{eq_H_i}` from Section 2 `\label{sec_prob}`) and the Section 4 (`\label{sec_sim}`,
line 253) constrained-gain benchmark of Doostmohammadian, Charalambous, Shafie-khah, Meskin, and
Khan (`arXiv:2105.10639v1`), reusing `Matrix.rowStochastic`, `Matrix.IsSupportedOnDigraph`, and
`Matrix.IsStructurallyObservable`:

1. **Single time-scale distributed estimator**
   (Equations (3)–(4), `\label{eq_p}`, `\label{eq_m}`):
   - `aprioriEstimate` and `aprioriEstimate_eq_sum_inNeighbors`: DeGroot-type consensus prediction
     $\widehat{\mathbf{x}}^i_{k|k-1} = \sum_{j \in \mathcal{N}(i)} w_{ij} A
     \widehat{\mathbf{x}}^j_{k-1|k-1}$ over the in-neighbors $\mathcal{N}(i)$ of `G_N` when
     `W.IsSupportedOnDigraph G_N`.
   - `aposterioriEstimate`: local measurement innovation update
     $\widehat{\mathbf{x}}^i_{k|k} = \widehat{\mathbf{x}}^i_{k|k-1} +
     K_i H_i^\top (y_k^i - H_i \widehat{\mathbf{x}}^i_{k|k-1})$.
   - `estimatorTrajectory`: recursive single time-scale estimator trajectory.
2. **Collective estimation error dynamics**
   (Equations (5)–(7), `\label{eq_err1}`, `\label{eq_q}`, `\label{eq_q2}`, and `\label{eq_H_i}`):
   - `localEstimationError`, `stackedEstimationError`, `blockGainMatrix` ($K = \mathrm{diag}[K_i]$),
     `errorTransitionMatrix` ($\overline{A} = W \otimes A - K D_H (W \otimes A)$),
     `localNoiseAttackVec` ($\mathbf{q}_k^i$, Equation (6)), and `stackedNoiseAttackVec`
     ($\mathbf{q}_k$, Equation (7)).
   - `stackedNoiseAttackVec_apply`: componentwise equivalence of Equations (6) and (7).
   - `stackedEstimationError_aposteriori_eq` and `stackedEstimationError_trajectory_succ`:
     proof of the exact error dynamics $\mathbf{e}_k = \overline{A} \mathbf{e}_{k-1} + \mathbf{q}_k$
     (Equation (5), `\label{eq_err1}`) under the sensor measurement model `\label{eq_H_i}` for
     any row-stochastic fusion matrix `W ∈ Matrix.rowStochastic ℝ S`.
3. **Residuals, attack isolation, and constrained gain amplification**
   (Equations (8)–(9), `\label{eq_residual}`, `\label{eq_residual2}`, `\label{eq_H_i}`, lines
   168–170, and Section 4 `\label{sec_sim}`, line 253):
   - `estimatedOutput`, `sensorResidual`, and `sensorResidual_eq_error_add_noise_add_attack`
     (Equation (8), `\label{eq_residual}`: $r_k^i = y_k^i - \widehat{y}_k^i =
     H_i \mathbf{e}_k^i + \eta_k^i + \tau_k^i$).
   - `sensorGainScalar` ($H_i K_i H_i^\top \in \mathbb{R}$) and `dotProduct_localNoiseAttackVec_eq`
     (repaired Equation (9), `\label{eq_residual2}`:
     $H_i \mathbf{q}_k^i = H_i \nu_{k-1} - H_i K_i H_i^\top \eta_k^i -
     H_i K_i H_i^\top \tau_k^i - H_i K_i H_i^\top H_i \nu_{k-1}$), together with
     `errata_eq_residual2_sign_counterexample` (using `Matrix.IsStructurallyObservable
     fig1SocialDigraph H`) refuting the unparenthesized `+` signs in displayed Equation (9).
   - `sensorResidual_aposteriori_eq`, `localNoiseAttackVec_congr_attack`,
     `sensorResidual_aposteriori_congr_attack`, and `sensorResidual_trajectory_congr_attack`:
     one-step and trajectory-level attack isolation showing that sensor $i$'s noise/attack
     injection $\mathbf{q}_k^i$ and residual $r_{k+1}^i$ depend exclusively on $\tau_{k+1}^i$
     (given common attack history through step $k$) with direct attack term
     $(1 - H_i K_i H_i^\top) \tau_k^i = \tau_k^i - H_i K_i H_i^\top \tau_k^i$, and are invariant to
     attacks $\tau_{k+1}^j$ at $j \ne i$.
   - `le_abs_attackResidualTerm_of_constraint`, `lt_abs_attackResidualTerm_of_constraint`, and
     `fig1_lt_abs_attackResidualTerm`: under the LMI design constraint
     $|1 - H_i K_i H_i^\top| > C$, the direct attack residual term has magnitude strictly
     exceeding $C |\tau_k^i|$ for every nonzero attack $\tau_k^i \ne 0$, verified on the Section 4
     benchmark (`fig1FusionMatrix`, `fig1SensorMatrix`, $K_i = \frac{1}{2} I_{10}$, $C = 0.2$).

## Main declarations

- `Papers.arxiv_2105_10639.aprioriEstimate`
- `Papers.arxiv_2105_10639.aprioriEstimate_eq_sum_inNeighbors`
- `Papers.arxiv_2105_10639.aposterioriEstimate`
- `Papers.arxiv_2105_10639.estimatorTrajectory`
- `Papers.arxiv_2105_10639.blockGainMatrix`
- `Papers.arxiv_2105_10639.errorTransitionMatrix`
- `Papers.arxiv_2105_10639.localNoiseAttackVec`
- `Papers.arxiv_2105_10639.stackedNoiseAttackVec`
- `Papers.arxiv_2105_10639.stackedEstimationError_aposteriori_eq`
- `Papers.arxiv_2105.10639.sensorResidual`
- `Papers.arxiv_2105_10639.sensorResidual_eq_error_add_noise_add_attack`
- `Papers.arxiv_2105.10639.dotProduct_localNoiseAttackVec_eq`
- `Papers.arxiv_2105.10639.errata_eq_residual2_sign_counterexample`
- `Papers.arxiv_2105.10639.sensorResidual_aposteriori_congr_attack`
- `Papers.arxiv_2105.10639.sensorResidual_trajectory_congr_attack`
- `Papers.arxiv_2105.10639.fig1_lt_abs_attackResidualTerm`

## Source correspondence

- `social_attack_1.tex` (`arXiv:2105.10639v1`), Section 2
  (`\label{sec_prob}`, Equation (2) `\label{eq_H_i}`), Section 3 (`\label{sec_main}`,
  Equations (3)–(9), lines 125–170), and Section 4 (`\label{sec_sim}`, line 253):
  - Equations (3)–(4) (`\label{eq_p}`, `\label{eq_m}`): `aprioriEstimate`,
    `aprioriEstimate_eq_sum_inNeighbors`, `aposterioriEstimate`, `estimatorTrajectory`.
  - Equations (5)–(7) (`\label{eq_err1}`, `\label{eq_q}`, `\label{eq_q2}`) and Equation (2)
    (`\label{eq_H_i}`): `errorTransitionMatrix`, `localNoiseAttackVec`, `stackedNoiseAttackVec`,
    `stackedNoiseAttackVec_apply`, `stackedEstimationError_aposteriori_eq`,
    `stackedEstimationError_trajectory_succ`.
  - Equation (8) (`\label{eq_residual}`) and Equation (2) (`\label{eq_H_i}`): `sensorResidual`,
    `sensorResidual_eq_error_add_noise_add_attack`.
  - Equation (9) (`\label{eq_residual2}`), lines 168–170, and Section 4 (line 253):
    `sensorGainScalar`, `dotProduct_localNoiseAttackVec_eq`,
    `errata_eq_residual2_sign_counterexample`, `sensorResidual_aposteriori_eq`,
    `sensorResidual_aposteriori_congr_attack`, `sensorResidual_trajectory_congr_attack`,
    `lt_abs_attackResidualTerm_of_constraint`, `fig1_lt_abs_attackResidualTerm`.

## Formalization notes

- **Equation (9) (`\label{eq_residual2}`, lines 163–166)**: Multiplying Equation (6)
  ($\mathbf{q}_k^i = \nu_{k-1} - K_i(H_i^\top \eta_k^i + H_i^\top \tau_k^i +
  H_i^\top H_i \nu_{k-1})$) on the left by $H_i$ distributes the minus sign across all three
  parenthesized terms to yield
  $H_i \mathbf{q}_k^i = H_i \nu_{k-1} - H_i K_i H_i^\top \eta_k^i -
  H_i K_i H_i^\top \tau_k^i - H_i K_i H_i^\top H_i \nu_{k-1}$
  (`dotProduct_localNoiseAttackVec_eq`), which is the sign needed to obtain the paper's residual
  attack term $\tau_k^i - H_i K_i H_i^\top \tau_k^i$ on line 168. In the displayed Equation (9),
  splitting the line dropped the outer parentheses, leaving `+` signs on the last two terms
  (refuted by `errata_eq_residual2_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2105_10639

open Matrix
open scoped Kronecker

/-! ### 1. Single time-scale distributed estimator (Equations (3)–(4)) -/

section EstimatorRecursion

variable {S V : Type*}

/-- One-step consensus prediction (*a-priori* state estimate) at sensor `i`
(Equation (3), `\label{eq_p}`):
$$\widehat{\mathbf{x}}^i_{k|k-1} = \sum_{j \in S} w_{ij} A \widehat{\mathbf{x}}^j_{k-1|k-1}.$$ -/
def aprioriEstimate [Fintype S] [Fintype V] (W : Matrix S S ℝ) (A : Matrix V V ℝ)
    (xHatPrev : S → V → ℝ) (i : S) : V → ℝ :=
  ∑ j : S, W i j • (A *ᵥ xHatPrev j)

/-- Definitional unfolding of `aprioriEstimate`. -/
theorem aprioriEstimate_def [Fintype S] [Fintype V] (W : Matrix S S ℝ) (A : Matrix V V ℝ)
    (xHatPrev : S → V → ℝ) (i : S) :
    aprioriEstimate W A xHatPrev i = ∑ j : S, W i j • (A *ᵥ xHatPrev j) := by rfl

@[simp, grind =]
theorem aprioriEstimate_apply [Fintype S] [Fintype V] (W : Matrix S S ℝ) (A : Matrix V V ℝ)
    (xHatPrev : S → V → ℝ) (i : S) (u : V) :
    aprioriEstimate W A xHatPrev i u = ∑ j : S, W i j * (A *ᵥ xHatPrev j) u := by
  simp [aprioriEstimate]

/-- When the fusion matrix `W` is supported on the sensor network digraph `G_N`
(`W.IsSupportedOnDigraph G_N`, i.e., $w_{ij} \ne 0 \implies (j, i) \in E(\mathcal{G}_N)$),
the *a-priori* consensus prediction at sensor `i` restricts to a sum over `i`'s in-neighbors
$\mathcal{N}(i) = \{j \in S : (j, i) \in E(\mathcal{G}_N)\}$ (Equation (3), `\label{eq_p}`):
$$\widehat{\mathbf{x}}^i_{k|k-1} =
  \sum_{j \in \mathcal{N}(i)} w_{ij} A \widehat{\mathbf{x}}^j_{k-1|k-1}.$$ -/
theorem aprioriEstimate_eq_sum_inNeighbors [Fintype S] [Fintype V]
    {G_N : Digraph S} {W : Matrix S S ℝ} (hW : W.IsSupportedOnDigraph G_N)
    (A : Matrix V V ℝ) (xHatPrev : S → V → ℝ) (i : S) [DecidablePred (G_N.Adj · i)] :
    aprioriEstimate W A xHatPrev i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ G_N.Adj j i), W i j • (A *ᵥ xHatPrev j) := by
  rw [aprioriEstimate_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G_N.Adj j i
  · simp [hadj]
  · have hzero : W i j = 0 := by
      by_contra hne
      exact hadj (Matrix.isSupportedOnDigraph_iff.mp hW i j hne)
    simp [hadj, hzero]

/-- One-step measurement innovation update (*a-posteriori* state estimate) at sensor `i`
(Equation (4), `\label{eq_m}`):
$$\widehat{\mathbf{x}}^i_{k|k} = \widehat{\mathbf{x}}^i_{k|k-1} +
  K_i H_i^\top \left(y_k^i - H_i \widehat{\mathbf{x}}^i_{k|k-1}\right).$$ -/
def aposterioriEstimate [Fintype V] (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (xHatPrior : S → V → ℝ) (y : S → ℝ) (i : S) : V → ℝ :=
  xHatPrior i + K i *ᵥ ((y i - (H i ⬝ᵥ xHatPrior i)) • H i)

/-- Definitional unfolding of `aposterioriEstimate`. -/
theorem aposterioriEstimate_def [Fintype V] (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (xHatPrior : S → V → ℝ) (y : S → ℝ) (i : S) :
    aposterioriEstimate H K xHatPrior y i =
      xHatPrior i + K i *ᵥ ((y i - (H i ⬝ᵥ xHatPrior i)) • H i) := by rfl

/-- Recursive single time-scale distributed estimator trajectory $\widehat{\mathbf{x}}^i_{k|k}$
evolving according to Equations (3)–(4) (`\label{eq_p}`, `\label{eq_m}`) from initial estimates
`xHat₀ : S → V → ℝ` under measurement sequence `y : ℕ → S → ℝ`. -/
def estimatorTrajectory [Fintype S] [Fintype V] (W : Matrix S S ℝ) (A : Matrix V V ℝ)
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ) (xHat₀ : S → V → ℝ)
    (y : ℕ → S → ℝ) : ℕ → S → V → ℝ
  | 0 => xHat₀
  | k + 1 =>
      aposterioriEstimate H K
        (aprioriEstimate W A (estimatorTrajectory W A H K xHat₀ y k)) (y (k + 1))

@[simp, grind =]
theorem estimatorTrajectory_zero [Fintype S] [Fintype V] (W : Matrix S S ℝ) (A : Matrix V V ℝ)
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ) (xHat₀ : S → V → ℝ) (y : ℕ → S → ℝ) :
    estimatorTrajectory W A H K xHat₀ y 0 = xHat₀ := by rfl

@[simp, grind =]
theorem estimatorTrajectory_succ [Fintype S] [Fintype V] (W : Matrix S S ℝ) (A : Matrix V V ℝ)
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ) (xHat₀ : S → V → ℝ) (y : ℕ → S → ℝ) (k : ℕ) :
    estimatorTrajectory W A H K xHat₀ y (k + 1) =
      aposterioriEstimate H K
        (aprioriEstimate W A (estimatorTrajectory W A H K xHat₀ y k)) (y (k + 1)) := by rfl

end EstimatorRecursion

/-! ### 2. Collective estimation error dynamics (Equations (5)–(7)) -/

section ErrorDynamics

variable {S V : Type*}

/-- Local state estimation error $\mathbf{e}_k^i = \mathbf{x}_k - \widehat{\mathbf{x}}^i_{k|k}$ at
sensor `i : S` (line 133). -/
def localEstimationError (x : V → ℝ) (xHat : S → V → ℝ) (i : S) : V → ℝ :=
  x - xHat i

/-- Definitional unfolding of `localEstimationError`. -/
theorem localEstimationError_def (x : V → ℝ) (xHat : S → V → ℝ) (i : S) :
    localEstimationError x xHat i = x - xHat i := by rfl

@[simp, grind =]
theorem localEstimationError_apply (x : V → ℝ) (xHat : S → V → ℝ) (i : S) (u : V) :
    localEstimationError x xHat i u = x u - xHat i u := by rfl

/-- Stacked collective estimation error vector
$\mathbf{e}_k = [(\mathbf{e}_k^1)^\top, \dots, (\mathbf{e}_k^N)^\top]^\top$ on `S × V`
(line 133). -/
def stackedEstimationError (x : V → ℝ) (xHat : S → V → ℝ) : S × V → ℝ :=
  fun p ↦ localEstimationError x xHat p.1 p.2

/-- Definitional unfolding of `stackedEstimationError`. -/
theorem stackedEstimationError_def (x : V → ℝ) (xHat : S → V → ℝ) :
    stackedEstimationError x xHat = fun p ↦ localEstimationError x xHat p.1 p.2 := by rfl

@[simp, grind =]
theorem stackedEstimationError_apply (x : V → ℝ) (xHat : S → V → ℝ) (i : S) (u : V) :
    stackedEstimationError x xHat (i, u) = x u - xHat i u := by rfl

/-- Block-diagonal feedback gain matrix $K = \mathrm{diag}[K_i]$ on `S × V` (line 138). -/
def blockGainMatrix [DecidableEq S] (K : S → Matrix V V ℝ) : Matrix (S × V) (S × V) ℝ :=
  Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then K i₁ u v else 0

/-- Definitional unfolding of `blockGainMatrix`. -/
theorem blockGainMatrix_def [DecidableEq S] (K : S → Matrix V V ℝ) :
    blockGainMatrix K =
      Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then K i₁ u v else 0 := by rfl

@[simp, grind =]
theorem blockGainMatrix_apply [DecidableEq S] (K : S → Matrix V V ℝ) (p q : S × V) :
    blockGainMatrix K p q = if p.1 = q.1 then K p.1 p.2 q.2 else 0 := by rfl

/-- Closed-loop error transition matrix
$\overline{A} = W \otimes A - K D_H (W \otimes A)$ governing the error dynamics in Equation (5)
(`\label{eq_err1}`, line 155). -/
def errorTransitionMatrix [Fintype S] [DecidableEq S] [Fintype V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ)
    (K : S → Matrix V V ℝ) : Matrix (S × V) (S × V) ℝ :=
  W ⊗ₖ A - blockGainMatrix K * distributedMeasMatrix H * (W ⊗ₖ A)

/-- Definitional unfolding of `errorTransitionMatrix`. -/
theorem errorTransitionMatrix_def [Fintype S] [DecidableEq S] [Fintype V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ)
    (K : S → Matrix V V ℝ) :
    errorTransitionMatrix W A H K =
      W ⊗ₖ A - blockGainMatrix K * distributedMeasMatrix H * (W ⊗ₖ A) := by rfl

/-- Factorization $\overline{A} = (I_{Nn} - K D_H)(W \otimes A)$ of `errorTransitionMatrix`. -/
theorem errorTransitionMatrix_eq_sub_mul [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ)
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ) :
    errorTransitionMatrix W A H K =
      (1 - blockGainMatrix K * distributedMeasMatrix H) * (W ⊗ₖ A) := by
  rw [errorTransitionMatrix_def, sub_mul, Matrix.one_mul]

/-- Local noise and attack perturbation vector $\mathbf{q}_k^i$ at sensor `i`
(Equation (6), `\label{eq_q}`):
$$\mathbf{q}_k^i = \nu_{k-1} - K_i \left(H_i^\top \eta_k^i + H_i^\top \tau_k^i +
  H_i^\top H_i \nu_{k-1}\right).$$ -/
def localNoiseAttackVec [Fintype V] (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (ν : V → ℝ) (η τ : S → ℝ) (i : S) : V → ℝ :=
  ν - K i *ᵥ (η i • H i + τ i • H i + (H i ⬝ᵥ ν) • H i)

/-- Definitional unfolding of `localNoiseAttackVec`. -/
theorem localNoiseAttackVec_def [Fintype V] (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (ν : V → ℝ) (η τ : S → ℝ) (i : S) :
    localNoiseAttackVec H K ν η τ i =
      ν - K i *ᵥ (η i • H i + τ i • H i + (H i ⬝ᵥ ν) • H i) := by rfl

/-- Replication vector $\mathbf{1}_N \otimes \nu$ on `S × V` (Equation (7), `\label{eq_q2}`). -/
def onesKronVec (S : Type*) {V : Type*} (ν : V → ℝ) : S × V → ℝ :=
  fun (_, u) ↦ ν u

/-- Definitional unfolding of `onesKronVec`. -/
theorem onesKronVec_def (S : Type*) {V : Type*} (ν : V → ℝ) :
    onesKronVec S ν = fun (_, u) ↦ ν u := by rfl

@[simp, grind =]
theorem onesKronVec_apply (ν : V → ℝ) (i : S) (u : V) :
    onesKronVec S ν (i, u) = ν u := by rfl

/-- Collective stacked noise and attack perturbation vector $\mathbf{q}_k$ on `S × V`
(Equation (7), `\label{eq_q2}`):
$$\mathbf{q}_k = \mathbf{1}_N \otimes \nu_{k-1} - K D_H (\mathbf{1}_N \otimes \nu_{k-1}) -
  K \overline{D}_H \eta_k - K \overline{D}_H \tau_k.$$ -/
def stackedNoiseAttackVec [Fintype S] [DecidableEq S] [Fintype V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (ν : V → ℝ) (η τ : S → ℝ) : S × V → ℝ :=
  onesKronVec S ν -
    (blockGainMatrix K * distributedMeasMatrix H) *ᵥ onesKronVec S ν -
    (blockGainMatrix K * distributedNoiseMatrix H) *ᵥ η -
    (blockGainMatrix K * distributedNoiseMatrix H) *ᵥ τ

/-- Definitional unfolding of `stackedNoiseAttackVec`. -/
theorem stackedNoiseAttackVec_def [Fintype S] [DecidableEq S] [Fintype V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (ν : V → ℝ) (η τ : S → ℝ) :
    stackedNoiseAttackVec H K ν η τ =
      onesKronVec S ν -
        (blockGainMatrix K * distributedMeasMatrix H) *ᵥ onesKronVec S ν -
        (blockGainMatrix K * distributedNoiseMatrix H) *ᵥ η -
        (blockGainMatrix K * distributedNoiseMatrix H) *ᵥ τ := by rfl

private lemma blockGainMatrix_mulVec_apply [Fintype S] [DecidableEq S] [Fintype V]
    (K : S → Matrix V V ℝ) (y : S × V → ℝ) (i : S) (u : V) :
    (blockGainMatrix K *ᵥ y) (i, u) = (K i *ᵥ fun v ↦ y (i, v)) u := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [blockGainMatrix_apply, mulVec, dotProduct]
  · intro j _ hj
    exact Finset.sum_eq_zero fun v _ ↦ by simp [blockGainMatrix_apply, Ne.symm hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma distributedMeasMatrix_mulVec_apply [Fintype S] [DecidableEq S] [Fintype V]
    (H : Matrix S V ℝ) (z : S × V → ℝ) (i : S) (v : V) :
    (distributedMeasMatrix H *ᵥ z) (i, v) = ((H i ⬝ᵥ fun w ↦ z (i, w)) • H i) v := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [distributedMeasMatrix_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  · intro j _ hj
    exact Finset.sum_eq_zero fun w _ ↦ by simp [distributedMeasMatrix_apply, Ne.symm hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma blockGain_mul_distributedMeas_mulVec [Fintype S] [DecidableEq S] [Fintype V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (z : S × V → ℝ) (i : S) (u : V) :
    ((blockGainMatrix K * distributedMeasMatrix H) *ᵥ z) (i, u) =
      (K i *ᵥ ((H i ⬝ᵥ fun v ↦ z (i, v)) • H i)) u := by
  rw [← mulVec_mulVec, blockGainMatrix_mulVec_apply]
  congr 2
  ext v
  exact distributedMeasMatrix_mulVec_apply H z i v

private lemma distributedNoiseMatrix_mulVec_apply [Fintype S] [DecidableEq S]
    (H : Matrix S V ℝ) (w : S → ℝ) (i : S) (v : V) :
    (distributedNoiseMatrix H *ᵥ w) (i, v) = (w i • H i) v := by
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [distributedNoiseMatrix_apply, mul_comm]
  · intro j _ hj
    simp [distributedNoiseMatrix_apply, Ne.symm hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma blockGain_mul_distributedNoise_mulVec [Fintype S] [DecidableEq S] [Fintype V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (w : S → ℝ) (i : S) (u : V) :
    ((blockGainMatrix K * distributedNoiseMatrix H) *ᵥ w) (i, u) =
      (K i *ᵥ (w i • H i)) u := by
  rw [← mulVec_mulVec, blockGainMatrix_mulVec_apply]
  congr 2
  ext v
  exact distributedNoiseMatrix_mulVec_apply H w i v

/-- **Equivalence of Equations (6) and (7)** (`\label{eq_q}`, `\label{eq_q2}`):
Evaluating the collective vector $\mathbf{q}_k$ from Equation (7) at block `(i, u)` coincides with
the $u$-th component of the local vector $\mathbf{q}_k^i$ from Equation (6). -/
@[simp, grind =]
theorem stackedNoiseAttackVec_apply [Fintype S] [DecidableEq S] [Fintype V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (ν : V → ℝ) (η τ : S → ℝ) (i : S) (u : V) :
    stackedNoiseAttackVec H K ν η τ (i, u) = localNoiseAttackVec H K ν η τ i u := by
  simp only [stackedNoiseAttackVec, Pi.sub_apply, onesKronVec_apply,
    blockGain_mul_distributedMeas_mulVec, blockGain_mul_distributedNoise_mulVec,
    localNoiseAttackVec, mulVec_add, Pi.add_apply]
  ring

private lemma kronecker_mulVec_apply [Fintype S] [Fintype V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ)
    (e : S × V → ℝ) (i : S) (u : V) :
    ((W ⊗ₖ A) *ᵥ e) (i, u) = ∑ j : S, W i j * (A *ᵥ fun v ↦ e (j, v)) u := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [kroneckerMap_apply, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **One-Step Collective Estimation Error Dynamics (Equation (5), `\label{eq_err1}`)**:
For any row-stochastic sensor fusion matrix `W` (`W ∈ Matrix.rowStochastic ℝ S`), if the social
state updates as $x' = A x + \nu$ (Equation (1)) and the sensor measurements are
$y = H x' + \tau + \eta$ (Equation (2)), then the collective estimation error after one step of
prediction and measurement update (Equations (3)–(4)) satisfies:
$$\mathbf{e}_k = (W \otimes A - K D_H (W \otimes A)) \mathbf{e}_{k-1} + \mathbf{q}_k.$$ -/
theorem stackedEstimationError_aposteriori_eq [Fintype S] [DecidableEq S] [Fintype V]
    {W : Matrix S S ℝ} (hW : W ∈ Matrix.rowStochastic ℝ S)
    (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (x : V → ℝ) (xHat : S → V → ℝ) (ν : V → ℝ) (η τ : S → ℝ) :
    stackedEstimationError (A *ᵥ x + ν)
      (aposterioriEstimate H K (aprioriEstimate W A xHat)
        (stackedMeasurement H (A *ᵥ x + ν) τ η)) =
      errorTransitionMatrix W A H K *ᵥ stackedEstimationError x xHat +
        stackedNoiseAttackVec H K ν η τ := by
  ext ⟨i, u⟩
  have hprior : ∀ v : V,
      (A *ᵥ x + ν) v - aprioriEstimate W A xHat i v =
        ((W ⊗ₖ A) *ᵥ stackedEstimationError x xHat) (i, v) + ν v := by
    intro v
    rw [Pi.add_apply, aprioriEstimate_apply, kronecker_mulVec_apply]
    have hrow : ∑ j : S, W i j = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun (Matrix.mem_rowStochastic.mp hW).2 i
    have hstoch : (A *ᵥ x) v = ∑ j : S, W i j * (A *ᵥ x) v := by
      rw [← Finset.sum_mul, hrow, one_mul]
    have hdiff : ∀ j : S,
        (A *ᵥ x) v - (A *ᵥ xHat j) v =
          (A *ᵥ fun w ↦ stackedEstimationError x xHat (j, w)) v := by
      intro j
      change (A *ᵥ x - A *ᵥ xHat j) v = (A *ᵥ (x - xHat j)) v
      rw [← mulVec_sub]
    rw [hstoch]
    have hsum : (∑ j : S, W i j * (A *ᵥ x) v) - (∑ j : S, W i j * (A *ᵥ xHat j) v) =
        ∑ j : S, W i j * (A *ᵥ fun w ↦ stackedEstimationError x xHat (j, w)) v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, hdiff j]
    linarith
  have hinnov :
      stackedMeasurement H (A *ᵥ x + ν) τ η i - (H i ⬝ᵥ aprioriEstimate W A xHat i) =
        (H i ⬝ᵥ fun v ↦ ((W ⊗ₖ A) *ᵥ stackedEstimationError x xHat) (i, v)) +
          (H i ⬝ᵥ ν) + τ i + η i := by
    rw [stackedMeasurement_apply, sensorMeasurement_def]
    have hdot : (H i ⬝ᵥ (A *ᵥ x + ν)) - (H i ⬝ᵥ aprioriEstimate W A xHat i) =
        H i ⬝ᵥ ((A *ᵥ x + ν) - aprioriEstimate W A xHat i) :=
      (dotProduct_sub (H i) (A *ᵥ x + ν) (aprioriEstimate W A xHat i)).symm
    have hfun : (A *ᵥ x + ν) - aprioriEstimate W A xHat i =
        (fun v ↦ ((W ⊗ₖ A) *ᵥ stackedEstimationError x xHat) (i, v)) + ν := by
      ext v
      exact hprior v
    linarith [hdot, congrArg (H i ⬝ᵥ ·) hfun,
      dotProduct_add (H i) (fun v ↦ ((W ⊗ₖ A) *ᵥ stackedEstimationError x xHat) (i, v)) ν]
  simp only [stackedEstimationError_apply, aposterioriEstimate_def, Pi.add_apply,
    errorTransitionMatrix_def, sub_mulVec, stackedNoiseAttackVec_apply, localNoiseAttackVec_def,
    Pi.sub_apply]
  have hBK : ((blockGainMatrix K * distributedMeasMatrix H * (W ⊗ₖ A)) *ᵥ
      stackedEstimationError x xHat) (i, u) =
      (K i *ᵥ ((H i ⬝ᵥ fun v ↦
        ((W ⊗ₖ A) *ᵥ stackedEstimationError x xHat) (i, v)) • H i)) u := by
    rw [← mulVec_mulVec, blockGain_mul_distributedMeas_mulVec]
  have h1 := hprior u
  rw [Pi.add_apply] at h1
  rw [hinnov, hBK]
  have hsmul :
      ((H i ⬝ᵥ fun v ↦ ((W ⊗ₖ A) *ᵥ stackedEstimationError x xHat) (i, v)) +
        (H i ⬝ᵥ ν) + τ i + η i) • H i =
      ((H i ⬝ᵥ fun v ↦ ((W ⊗ₖ A) *ᵥ stackedEstimationError x xHat) (i, v)) • H i) +
        (η i • H i + τ i • H i + (H i ⬝ᵥ ν) • H i) := by
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsmul, mulVec_add, Pi.add_apply]
  linarith

/-- **Trajectory Form of the Collective Error Dynamics (Equation (5), `\label{eq_err1}`)**:
Along `socialStateTrajectory` and `estimatorTrajectory` with measurements given by
`stackedMeasurement`, the collective estimation error satisfies
$\mathbf{e}_{k+1} = \overline{A} \mathbf{e}_k + \mathbf{q}_{k+1}$ for all $k \ge 0$. -/
theorem stackedEstimationError_trajectory_succ [Fintype S] [DecidableEq S] [Fintype V]
    {W : Matrix S S ℝ} (hW : W ∈ Matrix.rowStochastic ℝ S)
    (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (x₀ : V → ℝ) (xHat₀ : S → V → ℝ) (ν : ℕ → V → ℝ) (τ η : ℕ → S → ℝ) (k : ℕ) :
    let y : ℕ → S → ℝ := fun t ↦
      stackedMeasurement H (socialStateTrajectory A x₀ ν t) (τ t) (η t)
    stackedEstimationError (socialStateTrajectory A x₀ ν (k + 1))
      (estimatorTrajectory W A H K xHat₀ y (k + 1)) =
      errorTransitionMatrix W A H K *ᵥ
        stackedEstimationError (socialStateTrajectory A x₀ ν k)
          (estimatorTrajectory W A H K xHat₀ y k) +
      stackedNoiseAttackVec H K (ν k) (η (k + 1)) (τ (k + 1)) := by
  intro y
  rw [estimatorTrajectory_succ]
  dsimp only [y]
  rw [socialStateTrajectory_succ]
  exact stackedEstimationError_aposteriori_eq hW A H K
    (socialStateTrajectory A x₀ ν k) _ (ν k) (η (k + 1)) (τ (k + 1))

end ErrorDynamics

/-! ### 3. Residuals, attack isolation, and constrained gain amplification (Equations (8)–(9)) -/

section ResidualAndIsolation

variable {S V : Type*}

/-- Estimated output $\widehat{y}_k^i = H_i \widehat{\mathbf{x}}_{k|k}^i$ at sensor `i : S`
(line 156). -/
def estimatedOutput [Fintype V] (H : Matrix S V ℝ) (xHat : S → V → ℝ) (i : S) : ℝ :=
  H i ⬝ᵥ xHat i

/-- Definitional unfolding of `estimatedOutput`. -/
theorem estimatedOutput_def [Fintype V] (H : Matrix S V ℝ) (xHat : S → V → ℝ) (i : S) :
    estimatedOutput H xHat i = H i ⬝ᵥ xHat i := by rfl

/-- Local measurement residual
$r_k^i = y_k^i - \widehat{y}_k^i = y_k^i - H_i \widehat{\mathbf{x}}_{k|k}^i$
at sensor `i : S` (Equation (8), `\label{eq_residual}`). -/
def sensorResidual [Fintype V] (H : Matrix S V ℝ) (xHat : S → V → ℝ) (y : S → ℝ) (i : S) : ℝ :=
  y i - estimatedOutput H xHat i

/-- Definitional unfolding of `sensorResidual`. -/
theorem sensorResidual_def [Fintype V] (H : Matrix S V ℝ) (xHat : S → V → ℝ)
    (y : S → ℝ) (i : S) :
    sensorResidual H xHat y i = y i - estimatedOutput H xHat i := by rfl

/-- **Residual Expansion (Equation (8), `\label{eq_residual}`)**:
For $y_k^i = H_i \mathbf{x}_k + \tau_k^i + \eta_k^i$, the residual at sensor `i` satisfies
$$r_k^i = y_k^i - H_i \widehat{\mathbf{x}}_{k|k}^i = H_i \mathbf{e}_k^i + \eta_k^i + \tau_k^i.$$ -/
theorem sensorResidual_eq_error_add_noise_add_attack [Fintype V] (H : Matrix S V ℝ)
    (x : V → ℝ) (xHat : S → V → ℝ) (τ η : S → ℝ) (i : S) :
    sensorResidual H xHat (stackedMeasurement H x τ η) i =
      (H i ⬝ᵥ localEstimationError x xHat i) + η i + τ i := by
  simp only [sensorResidual_def, estimatedOutput_def, stackedMeasurement_apply,
    sensorMeasurement_def, localEstimationError_def, dotProduct_sub]
  ring

/-- Scalar feedback gain projection $H_i K_i H_i^\top \in \mathbb{R}$ at sensor `i : S`
(Equations (9) and line 170). -/
def sensorGainScalar [Fintype V] (H : Matrix S V ℝ) (K : S → Matrix V V ℝ) (i : S) : ℝ :=
  H i ⬝ᵥ (K i *ᵥ H i)

/-- Definitional unfolding of `sensorGainScalar`. -/
theorem sensorGainScalar_def [Fintype V] (H : Matrix S V ℝ) (K : S → Matrix V V ℝ) (i : S) :
    sensorGainScalar H K i = H i ⬝ᵥ (K i *ᵥ H i) := by rfl

/-- **Projected Noise/Attack Identity (Repaired Equation (9), `\label{eq_residual2}`)**:
Multiplying $\mathbf{q}_k^i$ from Equation (6) on the left by $H_i$ distributes the minus sign
across all three parenthesized terms:
$$H_i \mathbf{q}_k^i = H_i \nu_{k-1} - H_i K_i H_i^\top \eta_k^i -
  H_i K_i H_i^\top \tau_k^i - H_i K_i H_i^\top H_i \nu_{k-1}.$$ -/
theorem dotProduct_localNoiseAttackVec_eq [Fintype V] (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (ν : V → ℝ) (η τ : S → ℝ) (i : S) :
    H i ⬝ᵥ localNoiseAttackVec H K ν η τ i =
      (H i ⬝ᵥ ν) - sensorGainScalar H K i * η i -
        sensorGainScalar H K i * τ i - sensorGainScalar H K i * (H i ⬝ᵥ ν) := by
  simp only [localNoiseAttackVec_def, sensorGainScalar_def, dotProduct_sub, mulVec_add,
    mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- **Counterexample to the Unparenthesized Sign in Equation (9) (`\label{eq_residual2}`)**:
On the concrete $4$-sensor, $10$-state social network from Figure 1 (`fig1SensorMatrix`, where
every sensor observes one state node with $H_i$ having a single entry $1$, satisfying Lemma 1 and
Lemma 2), with stabilizing gain $K_0 = \frac{1}{2} I_{10}$ (satisfying the paper's constraint
$|1 - H_0 K_0 H_0^\top| = \frac{1}{2} > 0.2$), zero noise $\nu = 0$, $\eta = 0$, and unit attack
$\tau_0 = 1$, the actual value of $H_0 \mathbf{q}^0$ from Equation (6) is $-\frac{1}{2}$, whereas
the displayed formula in Equation (9) with `+` on $H_0 K_0 H_0^\top \tau^0$ evaluates to
$+\frac{1}{2}$. -/
theorem errata_eq_residual2_sign_counterexample :
    let H : Matrix (Fin 4) (Fin 10) ℝ := fig1SensorMatrix
    let K : Fin 4 → Matrix (Fin 10) (Fin 10) ℝ :=
      fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)
    let ν : Fin 10 → ℝ := 0
    let η : Fin 4 → ℝ := 0
    let τ : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0
    Matrix.IsStructurallyObservable fig1SocialDigraph H ∧
    (0.2 : ℝ) < |1 - sensorGainScalar H K 0| ∧
    H 0 ⬝ᵥ localNoiseAttackVec H K ν η τ 0 ≠
      (H 0 ⬝ᵥ ν) - sensorGainScalar H K 0 * η 0 +
        sensorGainScalar H K 0 * τ 0 + sensorGainScalar H K 0 * (H 0 ⬝ᵥ ν) := by
  intro H K ν η τ
  have hgain : sensorGainScalar H K 0 = 1 / 2 := by
    simp only [sensorGainScalar_def, K, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : H 0 ⬝ᵥ H 0 = 1 := by
      rw [dotProduct, Finset.sum_eq_single (fig1SensedNode 0)]
      · simp [H, fig1SensorMatrix_apply]
      · intro v _ hv
        simp [H, fig1SensorMatrix_apply, hv]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hdot, mul_one]
  refine ⟨isStructurallyObservable_fig1SocialDigraph, ?_, ?_⟩
  · rw [hgain]
    norm_num
  · rw [dotProduct_localNoiseAttackVec_eq, hgain]
    have hν : H 0 ⬝ᵥ ν = 0 := by simp [ν]
    have hη : η 0 = 0 := rfl
    have hτ : τ 0 = 1 := by simp [τ]
    rw [hν, hη, hτ]
    norm_num

/-- **One-Step Residual Formula in Terms of Prior Error and Current Attack (Lines 158–168)**:
For any row-stochastic fusion matrix `W`, substituting Equation (5) and repaired Equation (9) into
Equation (8) yields
$$r_k^i = H_i (\overline{A} \mathbf{e}_{k-1})^i +
  (1 - H_i K_i H_i^\top)(H_i \nu_{k-1} + \eta_k^i) + (1 - H_i K_i H_i^\top) \tau_k^i,$$
where the direct attack term at sensor `i` is
$(1 - H_i K_i H_i^\top) \tau_k^i = \tau_k^i - H_i K_i H_i^\top \tau_k^i$ (line 168). -/
theorem sensorResidual_aposteriori_eq [Fintype S] [DecidableEq S] [Fintype V]
    {W : Matrix S S ℝ} (hW : W ∈ Matrix.rowStochastic ℝ S)
    (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (x : V → ℝ) (xHat : S → V → ℝ) (ν : V → ℝ) (η τ : S → ℝ) (i : S) :
    sensorResidual H
      (aposterioriEstimate H K (aprioriEstimate W A xHat)
        (stackedMeasurement H (A *ᵥ x + ν) τ η))
      (stackedMeasurement H (A *ᵥ x + ν) τ η) i =
      (H i ⬝ᵥ fun u ↦ (errorTransitionMatrix W A H K *ᵥ stackedEstimationError x xHat) (i, u)) +
        (1 - sensorGainScalar H K i) * ((H i ⬝ᵥ ν) + η i) +
        (τ i - sensorGainScalar H K i * τ i) := by
  rw [sensorResidual_eq_error_add_noise_add_attack]
  have herr : localEstimationError (A *ᵥ x + ν)
      (aposterioriEstimate H K (aprioriEstimate W A xHat)
        (stackedMeasurement H (A *ᵥ x + ν) τ η)) i =
      (fun u ↦ (errorTransitionMatrix W A H K *ᵥ stackedEstimationError x xHat) (i, u)) +
        localNoiseAttackVec H K ν η τ i := by
    ext u
    have hstack := congrFun
      (stackedEstimationError_aposteriori_eq hW A H K x xHat ν η τ) (i, u)
    simpa [stackedEstimationError_apply, stackedNoiseAttackVec_apply] using hstack
  rw [herr, dotProduct_add, dotProduct_localNoiseAttackVec_eq]
  ring

/-- **Local Attack Isolation in $\mathbf{q}_k^i$ (Section 3, line 168)**:
The noise/attack vector $\mathbf{q}_k^i$ at sensor `i` depends only on $\tau_k^i$ and is
independent of $\tau_k^j$ at all other sensors $j \ne i$. -/
theorem localNoiseAttackVec_congr_attack [Fintype V] (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (ν : V → ℝ) (η : S → ℝ) {τ₁ τ₂ : S → ℝ} {i : S} (hτ : τ₁ i = τ₂ i) :
    localNoiseAttackVec H K ν η τ₁ i = localNoiseAttackVec H K ν η τ₂ i := by
  simp [localNoiseAttackVec_def, hτ]

/-- **Local Attack Isolation in the Residual $r_k^i$ (Section 3, line 168)**:
At step $k$, the residual $r_k^i$ at sensor `i` depends only on sensor $i$'s own attack $\tau_k^i$
and is unaffected by attacks $\tau_k^j$ at all other sensors $j \ne i$. -/
theorem sensorResidual_aposteriori_congr_attack [Fintype S] [DecidableEq S] [Fintype V]
    {W : Matrix S S ℝ} (hW : W ∈ Matrix.rowStochastic ℝ S)
    (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (x : V → ℝ) (xHat : S → V → ℝ) (ν : V → ℝ) (η : S → ℝ)
    {τ₁ τ₂ : S → ℝ} {i : S} (hτ : τ₁ i = τ₂ i) :
    sensorResidual H
      (aposterioriEstimate H K (aprioriEstimate W A xHat)
        (stackedMeasurement H (A *ᵥ x + ν) τ₁ η))
      (stackedMeasurement H (A *ᵥ x + ν) τ₁ η) i =
    sensorResidual H
      (aposterioriEstimate H K (aprioriEstimate W A xHat)
        (stackedMeasurement H (A *ᵥ x + ν) τ₂ η))
      (stackedMeasurement H (A *ᵥ x + ν) τ₂ η) i := by
  rw [sensorResidual_aposteriori_eq hW, sensorResidual_aposteriori_eq hW, hτ]

/-- **Trajectory-Level Attack Isolation in the Residual $r_{k+1}^i$ (Section 3, line 168)**:
If two attack sequences $\tau_1, \tau_2$ agree through step $k$ ($\tau_1(t) = \tau_2(t)$ for all
$t \le k$) and agree at sensor `i` at step $k + 1$ ($\tau_1(k + 1, i) = \tau_2(k + 1, i)$), then
the recursive estimator trajectories coincide up to step $k$ and sensor `i`'s residual $r_{k+1}^i$
is unaffected by any difference in attacks $\tau_1(k + 1, j) \ne \tau_2(k + 1, j)$ at $j \ne i$. -/
theorem sensorResidual_trajectory_congr_attack [Fintype S] [DecidableEq S] [Fintype V]
    {W : Matrix S S ℝ} (hW : W ∈ Matrix.rowStochastic ℝ S)
    (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (x₀ : V → ℝ) (xHat₀ : S → V → ℝ) (ν : ℕ → V → ℝ) (η : ℕ → S → ℝ)
    {τ₁ τ₂ : ℕ → S → ℝ} {k : ℕ} {i : S}
    (hprev : ∀ t ≤ k, τ₁ t = τ₂ t) (hcurr : τ₁ (k + 1) i = τ₂ (k + 1) i) :
    let y₁ : ℕ → S → ℝ := fun t ↦
      stackedMeasurement H (socialStateTrajectory A x₀ ν t) (τ₁ t) (η t)
    let y₂ : ℕ → S → ℝ := fun t ↦
      stackedMeasurement H (socialStateTrajectory A x₀ ν t) (τ₂ t) (η t)
    sensorResidual H (estimatorTrajectory W A H K xHat₀ y₁ (k + 1)) (y₁ (k + 1)) i =
      sensorResidual H (estimatorTrajectory W A H K xHat₀ y₂ (k + 1)) (y₂ (k + 1)) i := by
  intro y₁ y₂
  have hy : ∀ t ≤ k, y₁ t = y₂ t := fun t ht ↦ by
    dsimp only [y₁, y₂]
    rw [hprev t ht]
  have hxHat : ∀ t ≤ k,
      estimatorTrajectory W A H K xHat₀ y₁ t = estimatorTrajectory W A H K xHat₀ y₂ t := by
    intro t
    induction t with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro hm
      rw [estimatorTrajectory_succ, estimatorTrajectory_succ,
        ih (Nat.le_of_succ_le hm), hy (m + 1) hm]
  rw [estimatorTrajectory_succ, estimatorTrajectory_succ, hxHat k le_rfl]
  dsimp only [y₁, y₂]
  rw [socialStateTrajectory_succ]
  exact sensorResidual_aposteriori_congr_attack hW A H K
    (socialStateTrajectory A x₀ ν k) _ (ν k) (η (k + 1)) hcurr

/-- **Constrained Gain Attack Amplification Lower Bound (Section 3, lines 168–170)**:
Under the LMI design constraint $|1 - H_i K_i H_i^\top| > C$, the direct attack residual
contribution $\tau_k^i - H_i K_i H_i^\top \tau_k^i$ at sensor `i` has magnitude at least
$C |\tau_k^i|$. -/
theorem le_abs_attackResidualTerm_of_constraint [Fintype V]
    {H : Matrix S V ℝ} {K : S → Matrix V V ℝ}
    {i : S} {C : ℝ} (hC : C < |1 - sensorGainScalar H K i|) (τ_i : ℝ) :
    C * |τ_i| ≤ |τ_i - sensorGainScalar H K i * τ_i| := by
  have hfactor : τ_i - sensorGainScalar H K i * τ_i =
      (1 - sensorGainScalar H K i) * τ_i := by ring
  rw [hfactor, abs_mul]
  exact mul_le_mul_of_nonneg_right hC.le (abs_nonneg τ_i)

/-- Strict attack amplification bound for nonzero attacks $\tau_k^i \ne 0$ under
$|1 - H_i K_i H_i^\top| > C$ (Section 3, lines 168–170). -/
theorem lt_abs_attackResidualTerm_of_constraint [Fintype V]
    {H : Matrix S V ℝ} {K : S → Matrix V V ℝ}
    {i : S} {C : ℝ} (hC : C < |1 - sensorGainScalar H K i|) {τ_i : ℝ} (hτ : τ_i ≠ 0) :
    C * |τ_i| < |τ_i - sensorGainScalar H K i * τ_i| := by
  have hfactor : τ_i - sensorGainScalar H K i * τ_i =
      (1 - sensorGainScalar H K i) * τ_i := by ring
  rw [hfactor, abs_mul]
  exact mul_lt_mul_of_pos_right hC (abs_pos.mpr hτ)

/-- **Section 4 Benchmark Constrained Gain Witness (lines 251–253)**:
On the Figure 1 benchmark (`fig1FusionMatrix` as the row-stochastic fusion matrix supported on the
$4$-sensor cycle `fig1SensorCycleDigraph`, `fig1SensorMatrix` as $H$, stabilizing block-diagonal
gain $K_i = \frac{1}{2} I_{10}$, and threshold $C = 0.2$), every sensor $i \in \mathrm{Fin}\ 4$
satisfies $|1 - H_i K_i H_i^\top| = \frac{1}{2} > 0.2$ and hence the strict attack amplification
bound $0.2 |\tau_i| < |\tau_i - H_i K_i H_i^\top \tau_i|$ for every nonzero attack
$\tau_i \ne 0$. -/
theorem fig1_lt_abs_attackResidualTerm :
    let W : Matrix (Fin 4) (Fin 4) ℝ := fig1FusionMatrix
    let H : Matrix (Fin 4) (Fin 10) ℝ := fig1SensorMatrix
    let K : Fin 4 → Matrix (Fin 10) (Fin 10) ℝ :=
      fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)
    let C : ℝ := (0.2 : ℝ)
    W ∈ Matrix.rowStochastic ℝ (Fin 4) ∧
    W.IsSupportedOnDigraph fig1SensorCycleDigraph ∧
    (∀ i : Fin 4, C < |1 - sensorGainScalar H K i|) ∧
    (∀ (i : Fin 4) {τ_i : ℝ}, τ_i ≠ 0 →
      C * |τ_i| < |τ_i - sensorGainScalar H K i * τ_i|) := by
  intro W H K C
  have hgain : ∀ i : Fin 4, sensorGainScalar H K i = 1 / 2 := fun i ↦ by
    simp only [sensorGainScalar_def, K, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : H i ⬝ᵥ H i = 1 := by
      rw [dotProduct, Finset.sum_eq_single (fig1SensedNode i)]
      · simp [H, fig1SensorMatrix_apply]
      · intro v _ hv
        simp [H, fig1SensorMatrix_apply, hv]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hdot, mul_one]
  have hC : ∀ i : Fin 4, C < |1 - sensorGainScalar H K i| := fun i ↦ by
    rw [hgain i]
    dsimp only [C]
    norm_num
  refine ⟨fig1FusionMatrix_mem_rowStochastic, fig1FusionMatrix_isSupportedOnDigraph, hC,
    fun i {τ_i} hτ ↦ lt_abs_attackResidualTerm_of_constraint (hC i) (τ_i := τ_i) hτ⟩

end ResidualAndIsolation

end Papers.arxiv_2105_10639
