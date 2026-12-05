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

public import Papers.arxiv_2105_10639.CovarianceBounds
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Windowed Chi-Square Attack Detector, False-Alarm Rate Threshold, and Algorithm 1

This module formalizes the windowed chi-square ($\chi^2$) attack detection and isolation
methodology, probabilistic false-alarm rate (FAR) decision threshold, and iterative distributed
estimation-and-detection algorithm from Section 3 (`\label{sec_main}`, Equations (15)–(17),
lines 205–245, and Algorithm 1 `\label{alg_logic}`) and Section 4 (`\label{sec_sim}`, line 253) of
Doostmohammadian, Charalambous, Shafie-khah, Meskin, and Khan (`arXiv:2105.10639v1`):

1. **Attack-free residual variance bound $\Lambda_i$** (Section 3, line 205; Section 4, line 253):
   - `residualVarianceBound`: maximum attack-free residual variance
     $\Lambda_i = \Phi (H_i \cdot H_i) + R_i = H_i (\Phi I_n) H_i^\top + R_i$ at sensor `i : S`.
   - `quadForm_add_le_residualVarianceBound`: for any local estimation error covariance matrix
     $\Xi_i : \mathrm{Matrix}\ V\ V\ \mathbb{R}$ with $\|\Xi_i\|_2 \le \Phi$, the exact residual
     variance $H_i \Xi_i H_i^\top + R_i$ is bounded above by `residualVarianceBound H Φ R i`.
   - `fig1_residualVarianceBound_eq`: verifies the Section 4 numerical benchmark (line 253:
     for `fig1SensorMatrix`, $\Phi = 4.82$, and $R_i = 0.06$, $\Lambda_i = 4.88$ at every sensor).
2. **Instantaneous and sliding-window distance measures $z_k^i$ and $v_k^i$**
   (Equation (15), `\label{eq_z}`, lines 206–211):
   - `instantaneousDistance`: $z_k^i = (r_k^i)^2 / \Lambda_i$.
   - `windowedDistance` and `slidingWindowDistance`: sliding-window distance measure
     $v_k^i = \sum_{t = k - T + 1}^k z_t^i$ over a window of length $T$, with index-equivalence
     bridge `slidingWindowDistance_eq_windowedDistance`.
   - `map_instantaneousDistance_gaussianReal` and `hasLaw_instantaneousDistance_chiSquared`:
     for a centred Gaussian residual $r_k^i \sim \mathcal{N}(0, \Lambda_i)$ with $\Lambda_i > 0$,
     $z_k^i$ has law `chiSquaredMeasure 1` ($\chi^2_1$) and expectation $\mathbb{E}[z_k^i] = 1$
     (`integral_instantaneousDistance_eq_one`).
   - `hasLaw_windowedDistance_chiSquared` and `integral_windowedDistance_eq`:
     for $T$ independent attack-free Gaussian residuals $r_t^i \sim \mathcal{N}(0, \Lambda_i)$
     ($\Lambda_i > 0$), $v_k^i$ has law `chiSquaredMeasure T` ($\chi^2_T$) and expectation
     $\mathbb{E}[v_k^i] = T$.
3. **Probabilistic decision threshold $\theta$ and exact false-alarm rate (FAR)**
   (Equation (16), `\label{eq_theta}`, lines 212–216):
   - `chiSquareThreshold`: $\theta(T, p) = 2 \Gamma^{-1}(1 - p, T / 2)$ expressed via
     `2 * TauCeti.inverseRegularizedGamma ((T : ℝ) / 2) (1 - p)`.
   - `chiSquareThreshold_eq_quantile`, `chiSquareThreshold_pos`,
     `cdf_chiSquaredMeasure_chiSquareThreshold`, and `one_sub_cdf_chiSquareThreshold`:
     proves $F_{\chi^2_T}(\theta) = 1 - p$ and $1 - F_{\chi^2_T}(\theta) = p$ for every $T > 0$
     and $p \in (0, 1)$.
   - `strictAntiOn_chiSquareThreshold`: $\theta(T, p)$ is strictly decreasing in the false-alarm
     rate $p \in (0, 1)$ for $T > 0$, so a higher allowed FAR $p_2 > p_1$ yields a strictly
     smaller (less conservative) threshold $\theta_2 < \theta_1$ (Section 4, lines 253–254).
   - `fig1_chiSquareThreshold_bounds`: verifies the Section 4 numerical bounds (line 253) for
     $T = 12$ and $p_1 = 0.05$, $p_2 = 0.35$: $21 < \theta(12, 0.05) < 21.1$ and
     $13.2 < \theta(12, 0.35) < 13.3$.
4. **Local attack detection logic (Equation (17), lines 217–227) and Algorithm 1
(`\label{alg_logic}`, lines 228–245)**:
   - `AttackHypothesis` ($\mathcal{H}_0^i$: `noAttack`, $\mathcal{H}_1^i$: `attackDetected`) and
     `detectAttack`.
   - `detectAttack_mono_far`: any anomaly flagged as `.attackDetected` at a stricter FAR $p_1$ is
     also flagged at any looser FAR $p_2 \ge p_1$ ($0 < p_1 \le p_2 < 1$).
   - `probReal_detectAttack_eq_far`, `probReal_detectAttack_windowedDistance_eq_far`,
     `fig1_windowedDistance_probReal_detectAttack_eq_far`, and
     `probReal_algorithm1Step_decision_eq_far`: proves that under the attack-free Gaussian
     residual law, the false-alarm probability
     $\mathbb{P}(\text{detectAttack}(\theta, v_k^i) = \mathcal{H}_1^i) =
     \mathbb{P}(v_k^i \ge \theta)$
     equals the pre-specified FAR $p$ exactly (both for `windowedDistance` and directly for
     `algorithm1Step`), and exhibits a concrete Section 4 product-Gaussian witness
     ($T = 12$, $\Lambda_i = 4.88$, $p_1 = 0.05$, $p_2 = 0.35$).
   - `algorithm1Step`: single time-step execution of Algorithm 1 (`\label{alg_logic}`) across all
     sensors, updating state estimates via Equations (3)–(4), computing $\Phi$ via Equation (14)
     (`estimatorPhi`) and $\Lambda_i$ from $Q$ and $R$, computing residuals via Equation (8),
     evaluating distance measures via Equation (15), and returning local hypotheses
     $\mathcal{H}_0^i / \mathcal{H}_1^i$ via Equation (16) and Equation (17).

## Main declarations

- `Papers.arxiv_2105_10639.residualVarianceBound`
- `Papers.arxiv_2105_10639.quadForm_add_le_residualVarianceBound`
- `Papers.arxiv_2105_10639.fig1_residualVarianceBound_eq`
- `Papers.arxiv_2105_10639.instantaneousDistance`
- `Papers.arxiv_2105_10639.windowedDistance`
- `Papers.arxiv_2105_10639.slidingWindowDistance`
- `Papers.arxiv_2105_10639.hasLaw_instantaneousDistance_chiSquared`
- `Papers.arxiv_2105_10639.hasLaw_windowedDistance_chiSquared`
- `Papers.arxiv_2105_10639.fig1_windowedDistance_probReal_detectAttack_eq_far`
- `Papers.arxiv_2105_10639.chiSquareThreshold`
- `Papers.arxiv_2105_10639.one_sub_cdf_chiSquareThreshold`
- `Papers.arxiv_2105_10639.strictAntiOn_chiSquareThreshold`
- `Papers.arxiv_2105_10639.fig1_chiSquareThreshold_bounds`
- `Papers.arxiv_2105_10639.AttackHypothesis`
- `Papers.arxiv_2105_10639.detectAttack`
- `Papers.arxiv_2105_10639.probReal_detectAttack_windowedDistance_eq_far`
- `Papers.arxiv_2105_10639.algorithm1Step`
- `Papers.arxiv_2105_10639.probReal_algorithm1Step_decision_eq_far`
- `Papers.arxiv_2105_10639.exists_nondegenerate_algorithm1Step`

## Source correspondence

- `social_attack_1.tex` (`arXiv:2105.10639v1`), Section 3
  (`\label{sec_main}`, lines 205–245) and Section 4 (`\label{sec_sim}`, lines 253–254):
  - Line 205 & line 253 ($\Lambda_i = \Phi (H_i \cdot H_i) + R_i$): `residualVarianceBound`,
    `quadForm_add_le_residualVarianceBound`, `fig1_residualVarianceBound_eq`.
  - Equation (15) (`\label{eq_z}`, lines 206–211): `instantaneousDistance`, `windowedDistance`,
    `slidingWindowDistance`, `map_instantaneousDistance_gaussianReal`,
    `hasLaw_instantaneousDistance_chiSquared`, `integral_instantaneousDistance_eq_one`,
    `hasLaw_windowedDistance_chiSquared`, `integral_windowedDistance_eq`.
  - Equation (16) (`\label{eq_theta}`, lines 212–216 & 253–254): `chiSquareThreshold`,
    `chiSquareThreshold_eq_quantile`, `chiSquareThreshold_pos`,
    `cdf_chiSquaredMeasure_chiSquareThreshold`, `one_sub_cdf_chiSquareThreshold`,
    `strictAntiOn_chiSquareThreshold`, `fig1_chiSquareThreshold_bounds`.
  - Equation (17) (lines 217–227) & Algorithm 1 (`\label{alg_logic}`, lines 228–245):
    `AttackHypothesis`, `detectAttack`, `detectAttack_mono_far`, `probReal_detectAttack_eq_far`,
    `probReal_detectAttack_windowedDistance_eq_far`,
    `fig1_windowedDistance_probReal_detectAttack_eq_far`, `algorithm1Step`,
    `probReal_algorithm1Step_decision_eq_far`, `exists_nondegenerate_algorithm1Step`.

## Formalization notes

- **Line 205 dimensional transpose repair**: Line 205 prints
  $\Lambda_i = \mathbb{E}((r_k^i)(r_k^i)^\top) = H_i^\top \Phi H_i + R_i$, which is
  matrix-valued for a row vector $H_i \in \mathbb{R}^{1 \times n}$ whereas $\Lambda_i, R_i \in
  \mathbb{R}$ are scalars; formalized as the scalar $\Lambda_i = \Phi (H_i \cdot H_i) + R_i$
  (`residualVarianceBound`), matching Section 4's numerical value $\Lambda_i = 4.88 = 4.82 \cdot
  1 + 0.06$.
- **Line 212 $\chi_1^2 \to \chi_T^2$ typo**: Line 212 writes $\chi_1^2$-distribution for the CDF
  $F(\cdot)$ of $v_k^i \sim \chi_T^2$ (while Equation (16) right below uses $T/2$); formalized
  with `chiSquaredMeasure T`.
-/

public section

namespace Papers.arxiv_2105_10639

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 1. Attack-free residual variance bound $\Lambda_i$ (Section 3, line 205) -/

section ResidualVarianceBound

variable {S V : Type*} [Fintype V]

/-- Conservative attack-free residual variance upper bound
$\Lambda_i = \Phi (H_i \cdot H_i) + R_i$ at sensor `i : S` (Section 3, line 205), obtained from
Equation (8) ($r_k^i = H_i \mathbf{e}_k^i + \eta_k^i$ when $\tau_k^i = 0$) by bounding the local
estimation error covariance $\mathbb{E}(\mathbf{e}_k^i (\mathbf{e}_k^i)^\top)$ by $\Phi I_n$ from
Equation (14) (`\label{eq_pinfty}`). -/
def residualVarianceBound (H : Matrix S V ℝ) (Φ : ℝ) (R : S → ℝ) (i : S) : ℝ :=
  Φ * (H i ⬝ᵥ H i) + R i

/-- Definitional unfolding of `residualVarianceBound`. -/
theorem residualVarianceBound_def (H : Matrix S V ℝ) (Φ : ℝ) (R : S → ℝ) (i : S) :
    residualVarianceBound H Φ R i = Φ * (H i ⬝ᵥ H i) + R i := by rfl

private lemma dotProduct_row_self_nonneg (H : Matrix S V ℝ) (i : S) :
    0 ≤ H i ⬝ᵥ H i :=
  Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (H i v)

/-- If $\Phi \ge 0$ and sensor $i$'s measurement noise variance satisfies $R_i > 0$, then the
attack-free residual variance bound $\Lambda_i$ is strictly positive. -/
theorem residualVarianceBound_pos_of_noise_pos (H : Matrix S V ℝ) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    {R : S → ℝ} {i : S} (hR : 0 < R i) :
    0 < residualVarianceBound H Φ R i := by
  rw [residualVarianceBound_def]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hΦ (dotProduct_row_self_nonneg H i)) hR

/-- For any local error covariance matrix $\Xi_i : \mathrm{Matrix}\ V\ V\ \mathbb{R}$ satisfying
$\|\Xi_i\|_2 \le \Phi$, the exact attack-free residual variance $H_i \Xi_i H_i^\top + R_i$ is
bounded above by $\Lambda_i = \Phi (H_i \cdot H_i) + R_i$ (Section 3, line 205). -/
theorem quadForm_add_le_residualVarianceBound [DecidableEq V] (H : Matrix S V ℝ)
    (Ξ_i : Matrix V V ℝ) {Φ : ℝ} (hΞ : ‖Ξ_i‖ ≤ Φ) (R : S → ℝ) (i : S) :
    (H i ⬝ᵥ (Ξ_i *ᵥ H i)) + R i ≤ residualVarianceBound H Φ R i := by
  rw [residualVarianceBound_def]; gcongr
  let hLp : EuclideanSpace ℝ V := WithLp.toLp 2 (H i)
  have hinner : H i ⬝ᵥ (Ξ_i *ᵥ H i) = @inner ℝ _ _ hLp (Ξ_i.toEuclideanLin hLp) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [hLp, Matrix.toEuclideanLin, mul_comm]
  have hnorm_sq : H i ⬝ᵥ H i = ‖hLp‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun v _ ↦ ?_; simp [hLp, sq]
  rw [hinner, hnorm_sq]
  calc @inner ℝ _ _ hLp (Ξ_i.toEuclideanLin hLp)
      ≤ ‖hLp‖ * ‖Ξ_i.toEuclideanLin hLp‖ := real_inner_le_norm _ _
    _ ≤ ‖hLp‖ * (‖Ξ_i‖ * ‖hLp‖) := by gcongr; exact Matrix.l2_opNorm_mulVec Ξ_i hLp
    _ = ‖Ξ_i‖ * ‖hLp‖ ^ 2 := by ring
    _ ≤ Φ * ‖hLp‖ ^ 2 := mul_le_mul_of_nonneg_right hΞ (sq_nonneg _)

/-- **Section 4 Numerical Benchmark for $\Lambda_i$ (line 253)**:
For the Figure 1 measurement matrix `fig1SensorMatrix` (where each row $H_i$ has a single non-zero
entry equal to $1$), steady-state error bound $\Phi = 4.82$, and measurement noise variance
$R_i = 0.06$, the attack-free residual variance bound at every sensor $i \in \mathrm{Fin}\ 4$ is
$\Lambda_i = 4.88$. -/
theorem fig1_residualVarianceBound_eq (i : Fin 4) :
    residualVarianceBound fig1SensorMatrix (4.82 : ℝ) (fun _ ↦ (0.06 : ℝ)) i = 4.88 := by
  rw [residualVarianceBound_def]
  have hdot : fig1SensorMatrix i ⬝ᵥ fig1SensorMatrix i = 1 := by
    rw [dotProduct, Finset.sum_eq_single (fig1SensedNode i)]
    · simp [fig1SensorMatrix_apply]
    · intro v _ hv; simp [fig1SensorMatrix_apply, hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdot]; norm_num

end ResidualVarianceBound

/-! ### 2. Distance measures $z_k^i, v_k^i$ and their $\chi^2_1 / \chi^2_T$ laws (Equation (15)) -/

section DistanceMeasures

/-- Instantaneous normalized residual distance measure
$$z_k^i = \frac{(r_k^i)^2}{\Lambda_i}$$
at sensor `i` (Equation (15), `\label{eq_z}`). -/
noncomputable def instantaneousDistance (Λ_i r : ℝ) : ℝ :=
  r ^ 2 / Λ_i

/-- Definitional unfolding of `instantaneousDistance`. -/
theorem instantaneousDistance_def (Λ_i r : ℝ) :
    instantaneousDistance Λ_i r = r ^ 2 / Λ_i := by rfl

/-- When $\Lambda_i \ge 0$, the instantaneous distance measure $z_k^i = (r_k^i)^2 / \Lambda_i$ is
nonnegative. -/
theorem instantaneousDistance_nonneg {Λ_i : ℝ} (hΛ : 0 ≤ Λ_i) (r : ℝ) :
    0 ≤ instantaneousDistance Λ_i r :=
  div_nonneg (sq_nonneg r) hΛ

@[fun_prop]
theorem measurable_instantaneousDistance (Λ_i : ℝ) :
    Measurable (instantaneousDistance Λ_i) := by
  unfold instantaneousDistance; fun_prop

/-- Windowed chi-square distance measure
$$v^i = \sum_{t \in \mathrm{Fin}\ T} z_t^i =
  \sum_{t \in \mathrm{Fin}\ T} \frac{(r_t^i)^2}{\Lambda_i}$$
over a sliding window of length `T : ℕ` (Equation (15), `\label{eq_z}`). -/
noncomputable def windowedDistance {T : ℕ} (Λ_i : ℝ) (r : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, instantaneousDistance Λ_i (r t)

/-- Definitional unfolding of `windowedDistance`. -/
theorem windowedDistance_def {T : ℕ} (Λ_i : ℝ) (r : Fin T → ℝ) :
    windowedDistance Λ_i r = ∑ t : Fin T, instantaneousDistance Λ_i (r t) := by rfl

/-- Time-series sliding-window distance measure
$$v_k^i = \sum_{t = k + 1 - T}^{k} z_t^i = \sum_{t = k + 1 - T}^{k} \frac{(r_t^i)^2}{\Lambda_i}$$
at time step `k : ℕ` with window length `T : ℕ` (Equation (15), `\label{eq_z}`). -/
noncomputable def slidingWindowDistance {S : Type*} (T : ℕ) (Λ : S → ℝ)
    (rSeq : ℕ → S → ℝ) (k : ℕ) (i : S) : ℝ :=
  ∑ t ∈ Finset.Ico (k + 1 - T) (k + 1), instantaneousDistance (Λ i) (rSeq t i)

/-- Definitional unfolding of `slidingWindowDistance`. -/
theorem slidingWindowDistance_def {S : Type*} (T : ℕ) (Λ : S → ℝ)
    (rSeq : ℕ → S → ℝ) (k : ℕ) (i : S) :
    slidingWindowDistance T Λ rSeq k i =
      ∑ t ∈ Finset.Ico (k + 1 - T) (k + 1), instantaneousDistance (Λ i) (rSeq t i) := by rfl

/-- When the time horizon satisfies $T \le k + 1$, the time-series sliding-window sum
`slidingWindowDistance T Λ rSeq k i` over $t \in [k + 1 - T, k]$ coincides with
`windowedDistance (Λ i)` applied to the $T$-element window
`fun j : Fin T ↦ rSeq (k + 1 - T + j.1) i`. -/
theorem slidingWindowDistance_eq_windowedDistance {S : Type*} {T k : ℕ} (hTk : T ≤ k + 1)
    (Λ : S → ℝ) (rSeq : ℕ → S → ℝ) (i : S) :
    slidingWindowDistance T Λ rSeq k i =
      windowedDistance (Λ i) (fun j : Fin T ↦ rSeq (k + 1 - T + j.1) i) := by
  rw [slidingWindowDistance_def, windowedDistance_def, Fin.sum_univ_eq_sum_range
    (fun j ↦ instantaneousDistance (Λ i) (rSeq (k + 1 - T + j) i)) T]
  refine Finset.sum_bij (fun t _ ↦ t - (k + 1 - T)) ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
  · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Ico] at ht₁ ht₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨k + 1 - T + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro t ht; rw [Finset.mem_Ico] at ht; congr 2; omega

/-- Normalizing a centred Gaussian measure `gaussianReal 0 v` ($v > 0$) by $(√v)^{-1}$ yields the
standard Gaussian measure `gaussianReal 0 1`. -/
theorem gaussianReal_map_inv_sqrt_mul {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal 0 v).map (fun r : ℝ ↦ (√(v : ℝ))⁻¹ * r) = gaussianReal 0 1 := by
  rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.coe_injective
  have hv' : (0 : ℝ) < (v : ℝ) := hv
  simp [inv_pow, Real.sq_sqrt hv'.le, inv_mul_cancel₀ hv'.ne']

/-- **$\chi^2_1$ Distribution of $z_k^i$ (Section 3, line 210)**:
For a zero-mean Gaussian residual $r_k^i \sim \mathcal{N}(0, \Lambda_i)$ with positive variance
$\Lambda_i > 0$, pushing `gaussianReal 0 Λ_i` forward by `instantaneousDistance Λ_i`
($r \mapsto r^2 / \Lambda_i$) yields the chi-square distribution with $1$ degree of freedom
(`chiSquaredMeasure 1`). -/
theorem map_instantaneousDistance_gaussianReal {Λ_i : ℝ≥0} (hΛ : 0 < Λ_i) :
    (gaussianReal 0 Λ_i).map (instantaneousDistance (Λ_i : ℝ)) = chiSquaredMeasure 1 := by
  have hΛ_pos : (0 : ℝ) < (Λ_i : ℝ) := hΛ
  have hcomp : instantaneousDistance (Λ_i : ℝ) =
      (fun x : ℝ ↦ x ^ 2) ∘ (fun r : ℝ ↦ (√(Λ_i : ℝ))⁻¹ * r) := by
    funext r; simp only [Function.comp_apply, instantaneousDistance_def, mul_pow, inv_pow,
      Real.sq_sqrt hΛ_pos.le, div_eq_inv_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_inv_sqrt_mul hΛ, gaussianReal_map_sq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Random-Variable Form of the $\chi^2_1$ Law for $z_k^i$ (Section 3, line 210)**:
If $r_k^i : \Omega \to \mathbb{R}$ has law `gaussianReal 0 Λ_i` with $\Lambda_i > 0$, then
$z_k^i = (r_k^i)^2 / \Lambda_i$ has law `chiSquaredMeasure 1`. -/
theorem hasLaw_instantaneousDistance_chiSquared {r : Ω → ℝ} {Λ_i : ℝ≥0} (hΛ : 0 < Λ_i)
    (hr : HasLaw r (gaussianReal 0 Λ_i) P) :
    HasLaw (fun ω ↦ instantaneousDistance (Λ_i : ℝ) (r ω)) (chiSquaredMeasure 1) P := by
  have hmap : HasLaw (instantaneousDistance (Λ_i : ℝ)) (chiSquaredMeasure 1)
      (gaussianReal 0 Λ_i) :=
    ⟨(measurable_instantaneousDistance _).aemeasurable, map_instantaneousDistance_gaussianReal hΛ⟩
  simpa [Function.comp_def] using hmap.comp hr

/-- **Expectation $\mathbb{E}[z_k^i] = 1$ (Section 3, line 210)**:
Under the attack-free Gaussian residual law $r_k^i \sim \mathcal{N}(0, \Lambda_i)$
($\Lambda_i > 0$), the expected instantaneous distance measure is $\mathbb{E}[z_k^i] = 1$. -/
theorem integral_instantaneousDistance_eq_one {r : Ω → ℝ} {Λ_i : ℝ≥0} (hΛ : 0 < Λ_i)
    (hr : HasLaw r (gaussianReal 0 Λ_i) P) :
    ∫ ω, instantaneousDistance (Λ_i : ℝ) (r ω) ∂P = 1 := by
  have hlaw := hasLaw_instantaneousDistance_chiSquared hΛ hr
  simpa using hlaw.integral_comp (f := id) measurable_id.aestronglyMeasurable

/-- **$\chi^2_T$ Distribution of the Sliding-Window Distance Measure $v_k^i$ (line 210)**:
If $r : \mathrm{Fin}\ T \to \Omega \to \mathbb{R}$ is an independent family of attack-free Gaussian
residuals with $r_t \sim \mathcal{N}(0, \Lambda_i)$ ($\Lambda_i > 0$), then the sliding-window
distance measure $v_k^i(\omega) = \sum_{t \in \mathrm{Fin}\ T} (r_t(\omega))^2 / \Lambda_i$ has the
chi-square distribution with $T$ degrees of freedom (`chiSquaredMeasure T`). -/
theorem hasLaw_windowedDistance_chiSquared {T : ℕ} {r : Fin T → Ω → ℝ}
    {Λ_i : ℝ≥0} (hΛ : 0 < Λ_i) (hindep : iIndepFun r P)
    (hlaw : ∀ t : Fin T, HasLaw (r t) (gaussianReal 0 Λ_i) P) :
    HasLaw (fun ω ↦ windowedDistance (Λ_i : ℝ) (fun t ↦ r t ω)) (chiSquaredMeasure T) P := by
  have hindepZ := hindep.comp (fun _ ↦ instantaneousDistance (Λ_i : ℝ))
    (fun _ ↦ measurable_instantaneousDistance _)
  have hlawZ : ∀ t : Fin T,
      HasLaw (fun ω ↦ instantaneousDistance (Λ_i : ℝ) (r t ω)) (chiSquaredMeasure 1) P :=
    fun t ↦ hasLaw_instantaneousDistance_chiSquared hΛ (hlaw t)
  simpa [windowedDistance_def] using iIndepFun.hasLaw_sum_chiSquared hindepZ hlawZ

/-- **Expectation $\mathbb{E}[v_k^i] = T$ (Section 3, line 210)**:
For $T$ independent attack-free Gaussian residuals $r_t \sim \mathcal{N}(0, \Lambda_i)$
($\Lambda_i > 0$), the expected sliding-window distance measure is $\mathbb{E}[v_k^i] = T$. -/
theorem integral_windowedDistance_eq {T : ℕ} {r : Fin T → Ω → ℝ}
    {Λ_i : ℝ≥0} (hΛ : 0 < Λ_i) (hindep : iIndepFun r P)
    (hlaw : ∀ t : Fin T, HasLaw (r t) (gaussianReal 0 Λ_i) P) :
    ∫ ω, windowedDistance (Λ_i : ℝ) (fun t ↦ r t ω) ∂P = T := by
  have hlawV := hasLaw_windowedDistance_chiSquared hΛ hindep hlaw
  simpa [integral_id_chiSquaredMeasure (Nat.cast_nonneg T)] using
    hlawV.integral_comp (f := id) measurable_id.aestronglyMeasurable

end DistanceMeasures

/-! ### 3. Probabilistic threshold $\theta$ and exact false-alarm rate $p$ (Equation (16)) -/

section DecisionThreshold

/-- Chi-square decision threshold
$$\theta(T, p) = 2 \Gamma^{-1}\left(1 - p, \frac{T}{2}\right)$$
for sliding-window length `T : ℕ` and false-alarm rate (FAR) `p : ℝ` (Equation (16),
`\label{eq_theta}`), where `TauCeti.inverseRegularizedGamma ((T : ℝ) / 2) (1 - p)` is the inverse
regularized lower incomplete gamma function at shape $s = T / 2$ and probability level
$u = 1 - p$. -/
noncomputable def chiSquareThreshold (T : ℕ) (p : ℝ) : ℝ :=
  2 * inverseRegularizedGamma ((T : ℝ) / 2) (1 - p)

/-- Definitional unfolding of `chiSquareThreshold`. -/
theorem chiSquareThreshold_def (T : ℕ) (p : ℝ) :
    chiSquareThreshold T p = 2 * inverseRegularizedGamma ((T : ℝ) / 2) (1 - p) := by rfl

private lemma one_sub_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    1 - p ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- For any window length `T : ℕ` and false-alarm rate $p \in (0, 1)$, `chiSquareThreshold T p`
equals the $(1 - p)$-quantile of `chiSquaredMeasure T`. -/
theorem chiSquareThreshold_eq_quantile (T : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    chiSquareThreshold T p = (chiSquaredMeasure T).quantile (1 - p) := by
  rw [chiSquareThreshold_def,
    quantile_chiSquaredMeasure (Nat.cast_nonneg T) (one_sub_mem_Ioo hp)]

/-- For positive window length $T > 0$ and false-alarm rate $p \in (0, 1)$, the decision threshold
$\theta = 2 \Gamma^{-1}(1 - p, T / 2)$ is strictly positive. -/
theorem chiSquareThreshold_pos {T : ℕ} (hT : 0 < T) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < chiSquareThreshold T p := by
  rw [chiSquareThreshold_def]
  exact mul_pos two_pos (inverseRegularizedGamma_pos (by positivity) (one_sub_mem_Ioo hp))

/-- **CDF Evaluation at the Threshold $\theta$ (Section 3, lines 212–215)**:
For $T > 0$ and $p \in (0, 1)$, the cumulative distribution function $F_{\chi^2_T}$ of
`chiSquaredMeasure T` evaluated at $\theta = 2 \Gamma^{-1}(1 - p, T / 2)$ satisfies
$F_{\chi^2_T}(\theta) = 1 - p$. -/
theorem cdf_chiSquaredMeasure_chiSquareThreshold {T : ℕ} (hT : 0 < T)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdf (chiSquaredMeasure T) (chiSquareThreshold T p) = 1 - p := by
  have hT' : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [cdf_chiSquaredMeasure_eq hT', chiSquareThreshold_def, mul_div_cancel_left₀ _ two_ne_zero,
    regularizedGamma_inverseRegularizedGamma (half_pos hT') (one_sub_mem_Ioo hp)]

/-- **Exact False-Alarm Rate Identity $p = 1 - F_{\chi^2_T}(\theta)$ (Section 3, line 212)**:
For $T > 0$ and $p \in (0, 1)$, the upper-tail probability $1 - F_{\chi^2_T}(\theta)$ at the
threshold $\theta = 2 \Gamma^{-1}(1 - p, T / 2)$ equals the pre-specified false-alarm rate $p$. -/
theorem one_sub_cdf_chiSquareThreshold {T : ℕ} (hT : 0 < T)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    1 - cdf (chiSquaredMeasure T) (chiSquareThreshold T p) = p := by
  rw [cdf_chiSquaredMeasure_chiSquareThreshold hT hp, sub_sub_cancel]

/-- **Galois Characterization of the Threshold Condition $v \ge \theta$**:
For $T > 0$ and $p \in (0, 1)$, a distance measure value $v \in \mathbb{R}$ satisfies
$\theta(T, p) \le v$ if and only if $1 - p \le F_{\chi^2_T}(v)$ (equivalently, the upper-tail
$p$-value $1 - F_{\chi^2_T}(v)$ is at most $p$). -/
theorem chiSquareThreshold_le_iff {T : ℕ} (hT : 0 < T) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (v : ℝ) :
    chiSquareThreshold T p ≤ v ↔ 1 - p ≤ cdf (chiSquaredMeasure T) v := by
  have hT' : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [chiSquareThreshold_def, cdf_chiSquaredMeasure_eq hT', ← le_div_iff₀' two_pos,
    inverseRegularizedGamma_le_iff (half_pos hT') (one_sub_mem_Ioo hp)]

/-- **Strict Antitonicity of $\theta(T, p)$ in the FAR $p$ (Section 4, lines 253–254)**:
For positive window length $T > 0$, `chiSquareThreshold T` is strictly decreasing on $p \in (0, 1)$:
a lower (more conservative) false-alarm probability $p_1 < p_2$ requires a strictly larger decision
threshold $\theta(T, p_2) < \theta(T, p_1)$. -/
theorem strictAntiOn_chiSquareThreshold {T : ℕ} (hT : 0 < T) :
    StrictAntiOn (chiSquareThreshold T) (Ioo (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rw [chiSquareThreshold_def, chiSquareThreshold_def]
  exact mul_lt_mul_of_pos_left (strictMonoOn_inverseRegularizedGamma (by positivity)
    (one_sub_mem_Ioo hp₂) (one_sub_mem_Ioo hp₁) (sub_lt_sub_left hp₁₂ 1)) two_pos

private lemma cdf_chiSquared12_eq {x : ℝ} (hx : 0 ≤ x) :
    cdf (chiSquaredMeasure ((12 : ℕ) : ℝ)) x = 1 - (Real.exp (x / 2))⁻¹ * (1 + x / 2 +
      (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6 + (x / 2) ^ 4 / 24 + (x / 2) ^ 5 / 120) := by
  rw [cdf_chiSquaredMeasure_eq (by norm_num), show ((12 : ℕ) : ℝ) / 2 = ((6 : ℕ) : ℝ) by norm_num,
    TauCeti.regularizedGamma_natCast (by norm_num) (by linarith), Real.exp_neg]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast; ring

private lemma chiSquareThreshold_12_gt {p a r : ℚ} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    (m : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (har : a / 2 = m + r)
    (hnum : p * ((2719 / 1000 : ℚ) ^ m * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 +
      r ^ 5 / 100)) < 1 + a / 2 + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 + (a / 2) ^ 4 / 24 +
      (a / 2) ^ 5 / 120) : (a : ℝ) < chiSquareThreshold 12 (p : ℝ) := by
  have he : Real.exp 1 ≤ (2719 / 1000 : ℝ) := by
    have h := Real.exp_bound' zero_le_one le_rfl (n := 8) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h ⊢; linarith
  have hb := Real.exp_bound' (by exact_mod_cast hr0 : (0 : ℝ) ≤ r)
    (by exact_mod_cast hr1 : (r : ℝ) ≤ 1) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  push_cast at hb
  have hexp : Real.exp ((a : ℝ) / 2) ≤ (2719 / 1000 : ℝ) ^ m *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 100) := by
    rw [show (a : ℝ) / 2 = (m : ℝ) + (r : ℝ) by exact_mod_cast har, Real.exp_add,
      show Real.exp (m : ℝ) = Real.exp 1 ^ m by simp]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le he m) (by linarith)
      (Real.exp_pos _).le (by positivity)
  have hnumR := Rat.cast_lt (K := ℝ).mpr hnum; push_cast at hnumR
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp hp.1.le) hnumR
  rw [← lt_div_iff₀ (Real.exp_pos _), ← inv_mul_eq_div] at hlt
  by_contra hle; rw [not_lt, chiSquareThreshold_le_iff (by norm_num) hp,
    cdf_chiSquared12_eq (by exact_mod_cast ha)] at hle; linarith

private lemma chiSquareThreshold_12_lt {p b r : ℚ} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (hb : 0 ≤ b)
    (m : ℕ) (hr0 : 0 ≤ r) (hbr : b / 2 = m + r)
    (hnum : 1 + b / 2 + (b / 2) ^ 2 / 2 + (b / 2) ^ 3 / 6 + (b / 2) ^ 4 / 24 +
      (b / 2) ^ 5 / 120 < p * ((2718 / 1000 : ℚ) ^ m *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24))) :
    chiSquareThreshold 12 (p : ℝ) < (b : ℝ) := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg zero_le_one 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h ⊢; linarith
  have hs := Real.sum_le_exp_of_nonneg (by exact_mod_cast hr0 : (0 : ℝ) ≤ r) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  push_cast at hs
  have hexp : (2718 / 1000 : ℝ) ^ m * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24) ≤
      Real.exp ((b : ℝ) / 2) := by
    rw [show (b : ℝ) / 2 = (m : ℝ) + (r : ℝ) by exact_mod_cast hbr, Real.exp_add,
      show Real.exp (m : ℝ) = Real.exp 1 ^ m by simp]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) he m) (by linarith) (by positivity)
      (pow_pos (Real.exp_pos 1) m).le
  have hnumR := Rat.cast_lt (K := ℝ).mpr hnum; push_cast at hnumR
  have hlt := lt_of_lt_of_le hnumR (mul_le_mul_of_nonneg_left hexp hp.1.le)
  rw [← div_lt_iff₀ (Real.exp_pos _), ← inv_mul_eq_div] at hlt
  have hcdf_lt : 1 - (p : ℝ) < cdf (chiSquaredMeasure ((12 : ℕ) : ℝ)) (b : ℝ) := by
    rw [cdf_chiSquared12_eq (by exact_mod_cast hb)]; linarith
  refine lt_of_le_of_ne ((chiSquareThreshold_le_iff (by norm_num) hp _).mpr hcdf_lt.le)
    fun heq ↦ ?_
  have hcdf := cdf_chiSquaredMeasure_chiSquareThreshold (by norm_num : 0 < 12) hp
  rw [heq] at hcdf; linarith

/-- **Section 4 Numerical Threshold Bounds (line 253)**:
For $T = 12$ and false-alarm rates $p_1 = 0.05$ and $p_2 = 0.35$, the chi-square thresholds satisfy
$21 < \theta(12, 0.05) < 21.1$ and $13.2 < \theta(12, 0.35) < 13.3$. -/
theorem fig1_chiSquareThreshold_bounds :
    (21 : ℝ) < chiSquareThreshold 12 (0.05 : ℝ) ∧
    chiSquareThreshold 12 (0.05 : ℝ) < (21.1 : ℝ) ∧
    (13.2 : ℝ) < chiSquareThreshold 12 (0.35 : ℝ) ∧
    chiSquareThreshold 12 (0.35 : ℝ) < (13.3 : ℝ) := by
  have hp₁ : ((1 / 20 : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp₂ : ((7 / 20 : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := chiSquareThreshold_12_gt hp₁ (a := 21) (by norm_num) 10 (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := chiSquareThreshold_12_lt hp₁ (b := 211 / 10) (by norm_num) 10 (r := 11 / 20)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := chiSquareThreshold_12_gt hp₂ (a := 66 / 5) (by norm_num) 6 (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := chiSquareThreshold_12_lt hp₂ (b := 133 / 10) (by norm_num) 6 (r := 13 / 20)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢; exact ⟨h1, h2, h3, h4⟩

end DecisionThreshold

/-! ### 4. Attack detection logic and Algorithm 1 (`\label{alg_logic}`) -/

section Algorithm1

/-- Local binary hypothesis at sensor `i` (Equation (17), lines 217–227 and Algorithm 1
`\label{alg_logic}`):
- `noAttack`: null hypothesis $\mathcal{H}_0^i$ (No Attack, returned when $v_k^i < \theta$).
- `attackDetected`: alternative hypothesis $\mathcal{H}_1^i$ (Attack Detected, returned when
  $v_k^i \ge \theta$). -/
inductive AttackHypothesis : Type
  | noAttack : AttackHypothesis
  | attackDetected : AttackHypothesis
  deriving DecidableEq, Repr

instance : Fintype AttackHypothesis where
  elems := {.noAttack, .attackDetected}
  complete := fun h ↦ by cases h <;> simp

/-- Sensor-level chi-square attack detection rule (Equation (17), lines 217–227 and Algorithm 1
lines 241–242):
given decision threshold $\theta$ and sliding-window distance measure $v_k^i$, returns
`AttackHypothesis.attackDetected` ($\mathcal{H}_1^i$) if $v_k^i \ge \theta$ and
`AttackHypothesis.noAttack` ($\mathcal{H}_0^i$) if $v_k^i < \theta$. -/
noncomputable def detectAttack (θ v : ℝ) : AttackHypothesis :=
  if θ ≤ v then .attackDetected else .noAttack

/-- Definitional unfolding of `detectAttack`. -/
theorem detectAttack_def (θ v : ℝ) :
    detectAttack θ v = if θ ≤ v then .attackDetected else .noAttack := by rfl

@[simp, grind =]
theorem detectAttack_eq_attackDetected_iff {θ v : ℝ} :
    detectAttack θ v = .attackDetected ↔ θ ≤ v := by
  rw [detectAttack_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem detectAttack_eq_noAttack_iff {θ v : ℝ} :
    detectAttack θ v = .noAttack ↔ v < θ := by
  rw [detectAttack_def]; split_ifs with h
  · simp [not_lt.mpr h]
  · simp [not_le.mp h]

/-- **Threshold Sensitivity / Monotonicity of Attack Detection (Section 4, lines 253–254)**:
For $T > 0$ and two false-alarm rates $0 < p_1 \le p_2 < 1$, any sliding-window statistic $v_k^i$
that triggers `.attackDetected` ($\mathcal{H}_1^i$) under the stricter FAR $p_1$ also triggers
`.attackDetected` under the looser FAR $p_2$. -/
theorem detectAttack_mono_far {T : ℕ} (hT : 0 < T) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) (hp₂ : p₂ ∈ Ioo (0 : ℝ) 1) (hle : p₁ ≤ p₂) {v : ℝ}
    (hdet : detectAttack (chiSquareThreshold T p₁) v = .attackDetected) :
    detectAttack (chiSquareThreshold T p₂) v = .attackDetected := by
  rw [detectAttack_eq_attackDetected_iff] at hdet ⊢
  exact ((strictAntiOn_chiSquareThreshold hT).antitoneOn hp₁ hp₂ hle).trans hdet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Exact False-Alarm Probability for Any $\chi^2_T$-Distributed Statistic (Lines 212–227)**:
If $V : \Omega \to \mathbb{R}$ has law `chiSquaredMeasure T` with $T > 0$, then for every
pre-specified false-alarm rate $p \in (0, 1)$, the probability that `detectAttack` flags
`.attackDetected` ($\mathcal{H}_1^i$, i.e., $V \ge \theta(T, p)$) is exactly $p$. -/
theorem probReal_detectAttack_eq_far {T : ℕ} (hT : 0 < T)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {V : Ω → ℝ}
    (hV : HasLaw V (chiSquaredMeasure T) P) :
    P.real {ω | detectAttack (chiSquareThreshold T p) (V ω) = .attackDetected} = p := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let _ := isProbabilityMeasure_chiSquaredMeasure hT_pos.le
  let _ := hV.isProbabilityMeasure
  let _ := nullSingletonClass_chiSquaredMeasure hT_pos
  set θ := chiSquareThreshold T p
  have hset : {ω | detectAttack θ (V ω) = .attackDetected} = V ⁻¹' Ici θ := by ext ω; simp [θ]
  rw [hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hV.aemeasurable measurableSet_Ici,
    hV.map_eq, ← measureReal_def, (measureReal_congr Ioi_ae_eq_Ici).symm,
    ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, one_sub_cdf_chiSquareThreshold hT hp]

/-- **End-to-End Exact False-Alarm Rate for the Windowed Chi-Square Detector (Lines 206–227)**:
For $T > 0$ independent attack-free Gaussian residuals $r_t^i \sim \mathcal{N}(0, \Lambda_i)$
($\Lambda_i > 0$) and any pre-specified false-alarm rate $p \in (0, 1)$, the probability that sensor
$i$'s windowed chi-square detector returns `.attackDetected` ($\mathcal{H}_1^i$) is
$$\mathbb{P}\left(\mathrm{detectAttack}\left(\theta(T, p), \sum_{t \in \mathrm{Fin}\ T}
  \frac{(r_t^i)^2}{\Lambda_i}\right) = \mathcal{H}_1^i\right) = p.$$ -/
theorem probReal_detectAttack_windowedDistance_eq_far {T : ℕ} (hT : 0 < T)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {r : Fin T → Ω → ℝ}
    {Λ_i : ℝ≥0} (hΛ : 0 < Λ_i) (hindep : iIndepFun r P)
    (hlaw : ∀ t : Fin T, HasLaw (r t) (gaussianReal 0 Λ_i) P) :
    P.real {ω | detectAttack (chiSquareThreshold T p)
      (windowedDistance (Λ_i : ℝ) (fun t ↦ r t ω)) = .attackDetected} = p :=
  probReal_detectAttack_eq_far hT hp (hasLaw_windowedDistance_chiSquared hΛ hindep hlaw)

/-- **Section 4 Product-Gaussian Witness for the Windowed Chi-Square Detector (Lines 253–254)**:
Instantiates `probReal_detectAttack_windowedDistance_eq_far` and `strictAntiOn_chiSquareThreshold`
on the Section 4 benchmark parameters ($T = 12$, $\Lambda_i = 4.88$ from `fig1SensorMatrix`,
$\Phi = 4.82$, $R_i = 0.06$, and false-alarm rates $p_1 = 0.05 < p_2 = 0.35$) over the canonical
product Gaussian probability measure $\mathbb{P} = \bigotimes_{t \in \mathrm{Fin}\ 12}
\mathcal{N}(0, 4.88)$. -/
theorem fig1_windowedDistance_probReal_detectAttack_eq_far (i : Fin 4) :
    let Λ_i : ℝ≥0 := ⟨4.88, by norm_num⟩
    let P : Measure (Fin 12 → ℝ) := Measure.pi (fun _ : Fin 12 ↦ gaussianReal 0 Λ_i)
    (Λ_i : ℝ) = residualVarianceBound fig1SensorMatrix (4.82 : ℝ) (fun _ ↦ (0.06 : ℝ)) i ∧
    chiSquareThreshold 12 (0.35 : ℝ) < chiSquareThreshold 12 (0.05 : ℝ) ∧
    P.real {ω | detectAttack (chiSquareThreshold 12 (0.05 : ℝ))
      (windowedDistance (Λ_i : ℝ) ω) = .attackDetected} = (0.05 : ℝ) ∧
    P.real {ω | detectAttack (chiSquareThreshold 12 (0.35 : ℝ))
      (windowedDistance (Λ_i : ℝ) ω) = .attackDetected} = (0.35 : ℝ) := by
  intro Λ_i P
  have hΛ_pos : (0 : ℝ≥0) < Λ_i := by change (0 : ℝ) < 4.88; norm_num
  have hp₁ : (0.05 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp₂ : (0.35 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hindep : iIndepFun (fun (t : Fin 12) (ω : Fin 12 → ℝ) ↦ ω t) P :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ t : Fin 12, HasLaw (fun ω : Fin 12 → ℝ ↦ ω t) (gaussianReal 0 Λ_i) P :=
    fun t ↦ (measurePreserving_eval (fun _ : Fin 12 ↦ gaussianReal 0 Λ_i) t).hasLaw
  refine ⟨(fig1_residualVarianceBound_eq i).symm,
    strictAntiOn_chiSquareThreshold (by norm_num) hp₁ hp₂ (by norm_num),
    probReal_detectAttack_windowedDistance_eq_far (by norm_num) hp₁ hΛ_pos hindep hlaw,
    probReal_detectAttack_windowedDistance_eq_far (by norm_num) hp₂ hΛ_pos hindep hlaw⟩

/-- Output bundle of one step of **Algorithm 1 (`\label{alg_logic}`)** at time $k$ across the sensor
network `S`:
- `xHat`: updated *a-posteriori* state estimates $\widehat{\mathbf{x}}_{k|k}^i$ at each sensor `i`
  (via Equations (3)–(4), lines 236).
- `Λ`: attack-free residual variance bounds $\Lambda_i = \Phi (H_i \cdot H_i) + R_i$ computed from
  $Q$, $R$, and Equation (14) (`estimatorPhi`) (line 237).
- `residual`: local measurement residuals $r_k^i = y_k^i - H_i \widehat{\mathbf{x}}_{k|k}^i$
  (via Equation (8), line 238).
- `z`: instantaneous distance measures $z_k^i = (r_k^i)^2 / \Lambda_i$ (via Equation (15),
  line 239).
- `v`: sliding-window distance measures $v_k^i = \sum_{t = k - T + 1}^k z_t^i$ (via Equation (15),
  line 239).
- `θ`: FAR-based chi-square decision threshold $\theta = 2 \Gamma^{-1}(1 - p, T / 2)$ (via
  Equation (16), line 240).
- `decision`: local attack detection decisions $\mathcal{H}_0^i$ or $\mathcal{H}_1^i$ for all
  sensors $i \in S$ (lines 241–243). -/
structure Algorithm1Output (S V : Type*) where
  /-- Updated *a-posteriori* state estimates $\widehat{\mathbf{x}}_{k|k}^i$ (line 236). -/
  xHat : S → V → ℝ
  /-- Attack-free residual variance bounds $\Lambda_i$ (line 237). -/
  Λ : S → ℝ
  /-- Local measurement residuals $r_k^i$ (line 238). -/
  residual : S → ℝ
  /-- Instantaneous distance measures $z_k^i$ (line 239). -/
  z : S → ℝ
  /-- Sliding-window distance measures $v_k^i$ (line 239). -/
  v : S → ℝ
  /-- Decision threshold $\theta$ (line 240). -/
  θ : ℝ
  /-- Local hypothesis decisions $\mathcal{H}_0^i / \mathcal{H}_1^i$ at every sensor $i \in S$
  (lines 241–243). -/
  decision : S → AttackHypothesis

/-- **Algorithm 1 (`\label{alg_logic}`)** of `arXiv:2105.10639v1`:
Executes the proposed simultaneous distributed estimation and local chi-square attack detection
methodology at time step $k \ge 1$ across all sensors $i \in S$, computing $\Phi$ from `(W, A, H,
K, Q, R)` via Equation (14) (`estimatorPhi`) and $\Lambda_i$ from $R$ and $\Phi$ (line 237). -/
noncomputable def algorithm1Step {S V : Type*} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) (p : ℝ) (T : ℕ)
    (xHat₀ : S → V → ℝ) (y : ℕ → S → ℝ) (k : ℕ) : Algorithm1Output S V :=
  let xHatSeq : ℕ → S → V → ℝ := estimatorTrajectory W A H K xHat₀ y
  let rSeq : ℕ → S → ℝ := fun t ↦ sensorResidual H (xHatSeq t) (y t)
  let Φ : ℝ := estimatorPhi W A H K Q R
  let Λ : S → ℝ := residualVarianceBound H Φ R
  let θ : ℝ := chiSquareThreshold T p
  let v : S → ℝ := slidingWindowDistance T Λ rSeq k
  { xHat := xHatSeq k
    Λ := Λ
    residual := rSeq k
    z := fun i ↦ instantaneousDistance (Λ i) (rSeq k i)
    v := v
    θ := θ
    decision := fun i ↦ detectAttack θ (v i) }

/-- In `algorithm1Step`, the residual variance bound $\Lambda_i$ at sensor `i` equals
`residualVarianceBound H (estimatorPhi W A H K Q R) R i` (Algorithm 1, line 237). -/
theorem algorithm1Step_Λ_eq {S V : Type*} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) (p : ℝ) (T : ℕ)
    (xHat₀ : S → V → ℝ) (y : ℕ → S → ℝ) (k : ℕ) (i : S) :
    (algorithm1Step W A H K Q R p T xHat₀ y k).Λ i =
      residualVarianceBound H (estimatorPhi W A H K Q R) R i := by rfl

/-- At time step `k`, Algorithm 1 returns `AttackHypothesis.attackDetected` ($\mathcal{H}_1^i$) at
sensor `i` if and only if sensor $i$'s sliding-window distance measure $v_k^i$ meets or exceeds the
chi-square threshold $\theta = 2 \Gamma^{-1}(1 - p, T / 2)$. -/
@[simp, grind =]
theorem algorithm1Step_decision_eq_attackDetected_iff {S V : Type*}
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) (p : ℝ) (T : ℕ)
    (xHat₀ : S → V → ℝ) (y : ℕ → S → ℝ) (k : ℕ) (i : S) :
    (algorithm1Step W A H K Q R p T xHat₀ y k).decision i = .attackDetected ↔
      chiSquareThreshold T p ≤ (algorithm1Step W A H K Q R p T xHat₀ y k).v i :=
  detectAttack_eq_attackDetected_iff

/-- **Local Attack Isolation in Algorithm 1's Instantaneous Distance Measure $z_k^i$**:
For any row-stochastic fusion matrix `W ∈ Matrix.rowStochastic ℝ S`, sensor $i$'s instantaneous
distance measure $z_k^i$ at step $k + 1$ in Algorithm 1 depends on the current attack vector
$\tau_{k+1}$ exclusively through $\tau_{k+1}^i$ and is unaffected by attacks $\tau_{k+1}^j$ at all
other sensors $j \ne i$. -/
theorem algorithm1_instantaneousDistance_congr_attack {S V : Type*}
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {W : Matrix S S ℝ} (hW : W ∈ Matrix.rowStochastic ℝ S)
    (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) (x : V → ℝ) (xHat : S → V → ℝ) (ν : V → ℝ) (η : S → ℝ)
    {τ₁ τ₂ : S → ℝ} {i : S} (hτ : τ₁ i = τ₂ i) :
    instantaneousDistance (residualVarianceBound H (estimatorPhi W A H K Q R) R i)
      (sensorResidual H
        (aposterioriEstimate H K (aprioriEstimate W A xHat)
          (stackedMeasurement H (A *ᵥ x + ν) τ₁ η))
        (stackedMeasurement H (A *ᵥ x + ν) τ₁ η) i) =
    instantaneousDistance (residualVarianceBound H (estimatorPhi W A H K Q R) R i)
      (sensorResidual H
        (aposterioriEstimate H K (aprioriEstimate W A xHat)
          (stackedMeasurement H (A *ᵥ x + ν) τ₂ η))
        (stackedMeasurement H (A *ᵥ x + ν) τ₂ η) i) := by
  rw [sensorResidual_aposteriori_congr_attack hW A H K x xHat ν η hτ]

/-- **End-to-End Exact False-Alarm Rate for `algorithm1Step`**:
For `T > 0`, `T ≤ k + 1`, `p ∈ (0, 1)`, and `Λnn : ℝ≥0` with `0 < Λnn` and
`(Λnn : ℝ) = residualVarianceBound H (estimatorPhi W A H K Q R) R i`, independent
`gaussianReal 0 Λnn` window residuals yield false-alarm probability `p`. -/
theorem probReal_algorithm1Step_decision_eq_far {S V : Type*}
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {T k : ℕ} (hT : 0 < T) (hTk : T ≤ k + 1) (xHat₀ : S → V → ℝ) (y : Ω → ℕ → S → ℝ)
    (i : S) {Λnn : ℝ≥0} (hΛ : 0 < Λnn)
    (hΛ_eq : (Λnn : ℝ) = residualVarianceBound H (estimatorPhi W A H K Q R) R i)
    (hindep : iIndepFun (fun (j : Fin T) ω ↦ sensorResidual H
      (estimatorTrajectory W A H K xHat₀ (y ω) (k + 1 - T + j.1))
      (y ω (k + 1 - T + j.1)) i) P)
    (hlaw : ∀ j : Fin T, HasLaw (fun ω ↦ sensorResidual H
      (estimatorTrajectory W A H K xHat₀ (y ω) (k + 1 - T + j.1))
      (y ω (k + 1 - T + j.1)) i) (gaussianReal 0 Λnn) P) :
    P.real {ω |
      (algorithm1Step W A H K Q R p T xHat₀ (y ω) k).decision i = .attackDetected} = p := by
  have hset :
      {ω | (algorithm1Step W A H K Q R p T xHat₀ (y ω) k).decision i = .attackDetected} =
      {ω | detectAttack (chiSquareThreshold T p) (windowedDistance (Λnn : ℝ) (fun j : Fin T ↦
        sensorResidual H (estimatorTrajectory W A H K xHat₀ (y ω) (k + 1 - T + j.1))
          (y ω (k + 1 - T + j.1)) i)) = .attackDetected} := by
    ext ω; simp only [Set.mem_ofPred_eq, algorithm1Step_decision_eq_attackDetected_iff,
      detectAttack_eq_attackDetected_iff]
    change chiSquareThreshold T p ≤ slidingWindowDistance T
      (residualVarianceBound H (estimatorPhi W A H K Q R) R)
      (fun t ↦ sensorResidual H (estimatorTrajectory W A H K xHat₀ (y ω) t) (y ω t)) k i ↔ _
    rw [slidingWindowDistance_eq_windowedDistance hTk, ← hΛ_eq]
  rw [hset]; exact probReal_detectAttack_windowedDistance_eq_far hT hp hΛ hindep hlaw

/-- **Non-Degenerate End-to-End Witness for `algorithm1Step`**:
On the $2$-sensor, $1$-state distributed estimator (`S = Fin 2`, `V = Unit`) at $k = 12$ (full
$12$-step sliding window) with `W ∈ Matrix.rowStochastic ℝ (Fin 2)` and
`‖errorTransitionMatrix W A H K‖ < 1`, Algorithm 1 produces $\Lambda_i > 0$, $\theta > 0$,
instantaneous distance $z_{12}^i > 0$, and sliding-window distance $v_{12}^i > 0$. -/
theorem exists_nondegenerate_algorithm1Step :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix Unit Unit ℝ) (H : Matrix (Fin 2) Unit ℝ)
      (K : Fin 2 → Matrix Unit Unit ℝ) (Q : Matrix Unit Unit ℝ) (R : Fin 2 → ℝ)
      (xHat₀ : Fin 2 → Unit → ℝ) (y : ℕ → Fin 2 → ℝ),
      W ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ ‖errorTransitionMatrix W A H K‖ < 1 ∧
      0 < (algorithm1Step W A H K Q R (0.05 : ℝ) 12 xHat₀ y 12).Λ 0 ∧
      0 < (algorithm1Step W A H K Q R (0.05 : ℝ) 12 xHat₀ y 12).θ ∧
      0 < (algorithm1Step W A H K Q R (0.05 : ℝ) 12 xHat₀ y 12).z 0 ∧
      0 < (algorithm1Step W A H K Q R (0.05 : ℝ) 12 xHat₀ y 12).v 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let H : Matrix (Fin 2) Unit ℝ := Matrix.of fun _ _ ↦ 1
  let K : Fin 2 → Matrix Unit Unit ℝ := fun _ ↦ (1 / 2 : ℝ) • 1
  let R : Fin 2 → ℝ := fun _ ↦ 1
  let xHat₀ : Fin 2 → Unit → ℝ := fun _ _ ↦ 0
  let y : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  let Pkron : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ := kroneckerMap (· * ·) W (1 : Matrix _ _ ℝ)
  have hW : W ∈ Matrix.rowStochastic ℝ (Fin 2) := Matrix.mem_rowStochastic.mpr
    ⟨fun _ _ ↦ by norm_num [W], funext fun _ ↦ by simp [W, Matrix.mulVec, dotProduct]⟩
  have hM : (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ) -
      blockGainMatrix K * distributedMeasMatrix H = diagonal (fun _ ↦ (1 / 2 : ℝ)) := by
    ext ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [H, K, Matrix.mul_apply,
      blockGainMatrix_apply, distributedMeasMatrix_apply, Fintype.sum_prod_type] <;> norm_num
  have hnormPW : ‖Pkron‖ ≤ 1 := by
    have hidem : Pkronᴴ * Pkron = Pkron := by
      ext ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩
      fin_cases i₁ <;> fin_cases i₂ <;> simp [Pkron, W, Matrix.mul_apply, Function.swap]
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self Pkron
    rw [hidem] at hsq; nlinarith [norm_nonneg Pkron]
  have hb_lt : ‖errorTransitionMatrix W 1 H K‖ < 1 := by
    have hAbar : errorTransitionMatrix W 1 H K = (1 / 2 : ℝ) • Pkron := by
      rw [errorTransitionMatrix_eq_sub_mul, hM]
      ext ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩; fin_cases i₁ <;> fin_cases i₂ <;>
        simp [Pkron, W, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [hAbar, norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith
  have h1mb2 : 0 < 1 - ‖errorTransitionMatrix W 1 H K‖ ^ 2 := by
    nlinarith [norm_nonneg (errorTransitionMatrix W 1 H K)]
  have hΛ_pos : 0 < (algorithm1Step W 1 H K 1 R (0.05 : ℝ) 12 xHat₀ y 12).Λ 0 := by
    rw [algorithm1Step_Λ_eq]
    exact residualVarianceBound_pos_of_noise_pos H (by rw [estimatorPhi_def]; positivity)
      (by norm_num [R])
  have hθ_pos : 0 < (algorithm1Step W 1 H K 1 R (0.05 : ℝ) 12 xHat₀ y 12).θ :=
    chiSquareThreshold_pos (by norm_num) ⟨by norm_num, by norm_num⟩
  have hx_lt : ∀ (t : ℕ) (j : Fin 2), estimatorTrajectory W 1 H K xHat₀ y t j () < 1 := by
    intro t; induction t with
    | zero => intro j; simp [xHat₀]
    | succ t ih =>
      intro j
      have hbar : aprioriEstimate W 1 (estimatorTrajectory W 1 H K xHat₀ y t) j () < 1 := by
        simp only [aprioriEstimate_apply, Matrix.one_mulVec, Fin.sum_univ_two, W, Matrix.of_apply]
        have h0 := ih 0; have h1 := ih 1; fin_cases j <;> linarith
      rw [estimatorTrajectory_succ W 1 H K xHat₀ y t, aposterioriEstimate_def]
      simp only [Pi.add_apply, K, H, y, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, Pi.smul_apply, smul_eq_mul, Finset.univ_unique,
        Finset.sum_singleton, PUnit.default_eq_unit, mul_one, one_mul]; linarith
  have hz_pos : 0 < (algorithm1Step W 1 H K 1 R (0.05 : ℝ) 12 xHat₀ y 12).z 0 := by
    have hres : sensorResidual H (estimatorTrajectory W 1 H K xHat₀ y 12) (y 12) 0 ≠ 0 := by
      rw [sensorResidual_def, estimatedOutput_def]
      simp only [H, y, Matrix.of_apply, dotProduct, Finset.univ_unique, Finset.sum_singleton,
        PUnit.default_eq_unit, one_mul]; exact ne_of_gt (by linarith [hx_lt 12 0])
    change 0 < instantaneousDistance ((algorithm1Step W 1 H K 1 R (0.05 : ℝ) 12 xHat₀ y 12).Λ 0) _
    rw [instantaneousDistance_def]; exact div_pos (sq_pos_iff.mpr hres) hΛ_pos
  have hv_pos : 0 < (algorithm1Step W 1 H K 1 R (0.05 : ℝ) 12 xHat₀ y 12).v 0 := by
    have hz' : 0 < instantaneousDistance ((algorithm1Step W 1 H K 1 R (0.05 : ℝ) 12 xHat₀ y 12).Λ 0)
        (sensorResidual H (estimatorTrajectory W 1 H K xHat₀ y 12) (y 12) 0) := hz_pos
    change 0 < slidingWindowDistance 12 (algorithm1Step W 1 H K 1 R (0.05 : ℝ) 12 xHat₀ y 12).Λ
      (fun t ↦ sensorResidual H (estimatorTrajectory W 1 H K xHat₀ y t) (y t)) 12 0
    rw [slidingWindowDistance_def]
    exact lt_of_lt_of_le hz' (Finset.single_le_sum (f := fun t ↦ instantaneousDistance
      ((algorithm1Step W 1 H K 1 R (0.05 : ℝ) 12 xHat₀ y 12).Λ 0)
      (sensorResidual H (estimatorTrajectory W 1 H K xHat₀ y t) (y t) 0))
      (fun _ _ ↦ instantaneousDistance_nonneg hΛ_pos.le _) (Finset.mem_Ico.mpr (by omega)))
  exact ⟨W, 1, H, K, 1, R, xHat₀, y, hW, hb_lt, hΛ_pos, hθ_pos, hz_pos, hv_pos⟩

end Algorithm1

end Papers.arxiv_2105_10639
