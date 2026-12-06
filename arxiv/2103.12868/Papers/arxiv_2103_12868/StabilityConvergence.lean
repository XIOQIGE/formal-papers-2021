module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer McDonald, Yingnan Cui, Joseph E.
   Gaudio, Anuradha M. Annaswamy, "A High-order Tuner for Accelerated Learning and Control",
   arXiv:2103.12868 (v1), https://arxiv.org/abs/2103.12868. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StochasticLyapunov
public import Papers.arxiv_2103_12868.DriftBound

/-!
# Stability and Exponential Convergence of the Noisy High-Order Tuner

This module formalizes the stochastic Lyapunov preliminaries and the stability and exponential
convergence theorems for the regularized high-order tuner (HOT) under noisy gradients:

1. **Euclidean-space stochastic Lyapunov theorems (`Theorem 2.1`,
   `Theorem 2.2`)**: `stochasticStable_convergence_prob_ge`,
   `stochasticStable_asympStableInProb`, `stochasticRate_exp_decay`, and
   `stochasticRate_globallyASExpStable`, specializing
   `ProbabilityTheory.stochasticLyapunov_convergence_measure_ge`,
   `ProbabilityTheory.stochasticLyapunov_asympStableInProb`,
   `ProbabilityTheory.stochasticLyapunov_exp_decay_rate`, and
   `ProbabilityTheory.stochasticLyapunov_globallyASExpStable` to `EuclideanSpace ℝ (Fin n)`.
2. **Unconditional mean-square stability and exponential convergence in expectation
   (`Theorem 4.1`, `Theorem 4.2`)**: `integral_lyapProcess_le_max`,
   `integral_norm_vartheta_sub_thetaStar_sq_le`, `integral_norm_theta_sub_vartheta_sq_le`,
   and `integral_lyapProcess_excess_le`, proving uniform $L^2$ boundedness and geometric decay
   of the expected Lyapunov excess above `expSetBoundK` under the standing conditional first- and
   second-moment noise bounds alone.
3. **Almost-sure $\ell_\infty$ boundedness and exponential convergence under bounded noise
   (`Theorem 4.1`, `Theorem 4.2`)**: `ae_lyapProcess_le_max_of_bdd_noise`,
   `ae_bddAbove_vartheta_sub_thetaStar_of_bdd_noise`,
   `ae_bddAbove_theta_sub_vartheta_of_bdd_noise`, `ae_lyapProcess_excess_le_of_bdd_noise`, and
   `ae_infDist_lyapProcess_Icc_le_of_bdd_noise`, proving almost-sure sample-path boundedness and
   geometric convergence to `[0, K]` when the additive noise is uniformly bounded almost surely.
4. **Noise-free exponential decay and truncated-Lyapunov LaSalle bridge
   (`Eq. (20)`–`Eq. (22)`)**: `noisefree_lyapProcess_exp_decay`,
   `condExp_truncatedLyap_sub_le_of_bdd_noise`, and `ae_bddAbove_of_truncatedLyap_drift`.

## Main declarations

* `Papers.arxiv_2103_12868.stochasticStable_convergence_prob_ge`,
  `Papers.arxiv_2103_12868.stochasticStable_asympStableInProb`: Euclidean-space stochastic
  Lyapunov stability and asymptotic stability in probability.
* `Papers.arxiv_2103_12868.stochasticRate_exp_decay`,
  `Papers.arxiv_2103_12868.stochasticRate_globallyASExpStable`: Euclidean-space exponential
  decay rate and global almost-sure exponential stability.
* `Papers.arxiv_2103_12868.integral_lyapProcess_le_max`,
  `Papers.arxiv_2103_12868.integral_norm_vartheta_sub_thetaStar_sq_le`,
  `Papers.arxiv_2103_12868.integral_norm_theta_sub_vartheta_sq_le`: unconditional mean-square
  boundedness of the high-order tuner under conditional first- and second-moment noise bounds.
* `Papers.arxiv_2103_12868.integral_lyapProcess_excess_le`: unconditional geometric decay of
  `max (E[V_k] - K) 0` at rate `1 - α` for every `0 < α < driftC1 M.params`.
* `Papers.arxiv_2103_12868.bddNoiseCHat`,
  `Papers.arxiv_2103_12868.ae_lyapProcess_le_max_of_bdd_noise`,
  `Papers.arxiv_2103_12868.ae_bddAbove_vartheta_sub_thetaStar_of_bdd_noise`,
  `Papers.arxiv_2103_12868.ae_bddAbove_theta_sub_vartheta_of_bdd_noise`: almost-sure
  pathwise boundedness `ϑ - θ^* ∈ ℓ_∞` and `θ - ϑ ∈ ℓ_∞` under uniformly bounded noise.
* `Papers.arxiv_2103_12868.ae_lyapProcess_excess_le_of_bdd_noise`,
  `Papers.arxiv_2103_12868.ae_infDist_lyapProcess_Icc_le_of_bdd_noise`: almost-sure geometric
  convergence of `V_k` to the compact interval `[0, K]` at rate `1 - α` under bounded noise.
* `Papers.arxiv_2103_12868.noisefree_lyapProcess_exp_decay`,
  `Papers.arxiv_2103_12868.truncatedLyap`, `Papers.arxiv_2103_12868.truncatedDissipation`,
  `Papers.arxiv_2103_12868.ae_bddAbove_of_truncatedLyap_drift`,
  `Papers.arxiv_2103_12868.condExp_truncatedLyap_sub_le_of_bdd_noise`: noise-free exponential
  decay and LaSalle invariance deduction from truncated supermartingale drift.

## Source correspondence

* `arXiv:2103.12868v1` (`main.tex`).
* `Theorem 2.1` (`main.tex:133–140`): `stochasticStable_convergence_prob_ge`,
  `stochasticStable_asympStableInProb`.
* `Theorem 2.2` (`main.tex:142–149`): `stochasticRate_exp_decay`,
  `stochasticRate_globallyASExpStable`.
* `Theorem 4.1` (`main.tex:206–275`): `integral_lyapProcess_le_max`,
  `integral_norm_vartheta_sub_thetaStar_sq_le`, `integral_norm_theta_sub_vartheta_sq_le`,
  `ae_bddAbove_vartheta_sub_thetaStar_of_bdd_noise`,
  `ae_bddAbove_theta_sub_vartheta_of_bdd_noise`, `ae_bddAbove_of_truncatedLyap_drift`.
* `Theorem 4.2` (`main.tex:281–332`): `integral_lyapProcess_excess_le`,
  `ae_lyapProcess_excess_le_of_bdd_noise`, `ae_infDist_lyapProcess_Icc_le_of_bdd_noise`,
  `noisefree_lyapProcess_exp_decay`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2103_12868/Counterexamples.lean`:
under conditional first- and second-moment bounds alone (`Eq. (1)`–`Eq. (4)`),
almost-sure sample-path boundedness and sublevel convergence fail for heavy-tailed shocks, and the
truncated excess `max(V_k - K, 0)` does not preserve the supermartingale drift inequality under
conditional expectation. Here `Theorem 4.1` and `Theorem 4.2` are established unconditionally
in expectation / $L^2$ under the paper's exact assumptions, and almost surely under either a
uniform noise bound or a truncated-Lyapunov supermartingale drift hypothesis.
-/

public section

namespace Papers.arxiv_2103_12868

noncomputable section

open MeasureTheory ProbabilityTheory Filter PaperLib
open scoped InnerProductSpace MeasureTheory ENNReal Topology

/-! ## 1. Discrete-Time Stochastic Lyapunov Preliminaries on ℝⁿ -/

section EuclideanLyapunov

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Sublevel stochastic LaSalle convergence on `EuclideanSpace ℝ (Fin n)` starting from a
deterministic initial state `x₀` with `V x₀ < lam`: trajectories remain in `{x | V x < lam}` and
converge to `{x | V x < lam ∧ ψ x = 0}` with probability at least `1 - V x₀ / lam`. -/
theorem stochasticStable_convergence_prob_ge
    {V ψ : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x) (hV_rad : ODE.IsRadiallyUnbounded V)
    (hlam : 0 < lam) (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, V x < lam → 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -ψ (X k ω))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = x₀) (hx₀ : V x₀ < lam) :
    ({x | V x < lam ∧ ψ x = 0}).Nonempty ∧
      1 - V x₀ / lam ≤
        P.real {ω | (∀ k, V (X k ω) < lam) ∧
          Tendsto (fun k ↦ Metric.infDist (X k ω) {x | V x < lam ∧ ψ x = 0}) atTop (𝓝 0)} := by
  have hVX0 : ∀ᵐ ω ∂P, V (X 0 ω) < lam := hX0.mono fun ω hω ↦ hω ▸ hx₀
  have hI0 : ∫ ω, V (X 0 ω) ∂P = V x₀ := by
    have hae : (fun ω ↦ V (X 0 ω)) =ᵐ[P] fun _ ↦ V x₀ := hX0.mono fun ω hω ↦ congrArg V hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hres := stochasticLyapunov_convergence_measure_ge hV_cont hV_nonneg hV_rad hlam hψ_cont
    hψ_nonneg hX_adp hV_int hdrift hVX0
  rwa [hI0] at hres

/-- Local stochastic asymptotic stability in probability on `EuclideanSpace ℝ (Fin n)` under
class-$\mathcal{K}$ Lyapunov bounds and positive-definite sublevel dissipation. -/
theorem stochasticStable_asympStableInProb
    {V ψ : EuclideanSpace ℝ (Fin n) → ℝ} {h₁ h₂ : ℝ → ℝ} {lam : ℝ}
    {X : EuclideanSpace ℝ (Fin n) → ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_cont : Continuous V) (hV_rad : ODE.IsRadiallyUnbounded V) (hlam : 0 < lam)
    (hψ_cont : Continuous ψ) (hψ_zero : ψ 0 = 0)
    (hψ_pos : ∀ x, V x < lam → x ≠ 0 → 0 < ψ x)
    (hh₁ : ODE.IsClassK h₁) (hh₂ : ODE.IsClassK h₂)
    (hlow : ∀ x, h₁ ‖x‖ ≤ V x) (hup : ∀ x, V x ≤ h₂ ‖x‖)
    (hX_init : ∀ x₀, V x₀ < lam → ∀ᵐ ω ∂P, X x₀ 0 ω = x₀)
    (hX_adp : ∀ x₀, V x₀ < lam → StronglyAdapted ℱ (X x₀))
    (hV_int : ∀ x₀, V x₀ < lam → ∀ k, Integrable (fun ω ↦ V (X x₀ k ω)) P)
    (hdrift : ∀ x₀, V x₀ < lam → ∀ k,
      P[fun ω ↦ V (X x₀ (k + 1) ω) | ℱ k] - (fun ω ↦ V (X x₀ k ω)) ≤ᵐ[P]
        fun ω ↦ -ψ (X x₀ k ω)) :
    IsDiscreteStochAsympStableInProb X P :=
  stochasticLyapunov_asympStableInProb hV_cont hV_rad hlam hψ_cont hψ_zero hψ_pos hh₁ hh₂
    hlow hup hX_init hX_adp hV_int hdrift

/-- Exponential decay rate `(1 - α) ^ k` in expectation and almost surely on
`EuclideanSpace ℝ (Fin n)` starting from `X 0 = x₀` a.s. -/
theorem stochasticRate_exp_decay
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -α * V (X k ω))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = x₀) :
    (∀ k, ∫ ω, V (X k ω) ∂P ≤ (1 - α) ^ k * V x₀) ∧
      (∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, V (X k ω) ≤ C * (1 - α) ^ k) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ V (X k ω)) atTop (𝓝 0)) := by
  have hI0 : ∫ ω, V (X 0 ω) ∂P = V x₀ := by
    have hae : (fun ω ↦ V (X 0 ω)) =ᵐ[P] fun _ ↦ V x₀ := hX0.mono fun ω hω ↦ congrArg V hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hres := stochasticLyapunov_exp_decay_rate hV_cont hV_nonneg hα0 hα1 hX_adp hV_int hdrift
  rwa [hI0] at hres

/-- Global almost-sure exponential stability on `EuclideanSpace ℝ (Fin n)` under polynomial
Lyapunov bounds and geometric conditional drift. -/
theorem stochasticRate_globallyASExpStable
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ a α : ℝ}
    {X : EuclideanSpace ℝ (Fin n) → ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_cont : Continuous V) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ha : 0 < a)
    (hlow : ∀ x, c₁ * ‖x‖ ^ a ≤ V x) (hup : ∀ x, V x ≤ c₂ * ‖x‖ ^ a)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hX_init : ∀ x₀, ∀ᵐ ω ∂P, X x₀ 0 ω = x₀)
    (hX_adp : ∀ x₀, StronglyAdapted ℱ (X x₀))
    (hV_int : ∀ x₀ k, Integrable (fun ω ↦ V (X x₀ k ω)) P)
    (hdrift : ∀ x₀ k,
      P[fun ω ↦ V (X x₀ (k + 1) ω) | ℱ k] - (fun ω ↦ V (X x₀ k ω)) ≤ᵐ[P]
        fun ω ↦ -α * V (X x₀ k ω)) :
    IsDiscreteStochGloballyASExpStable X P :=
  stochasticLyapunov_globallyASExpStable hV_cont hc₁ hc₂ ha hlow hup hα0 hα1 hX_init hX_adp
    hV_int hdrift

end EuclideanLyapunov

/-! ## 2. Scalar Quadratic-Square-Root Drift Lemmas -/

section ScalarDrift

private lemma quadSqrt_drift_le_zero_of_ge_threshold {c₁ c₂ cHat v : ℝ}
    (hc1 : 0 < c₁) (hc2 : 0 ≤ c₂) (hcH : 0 ≤ cHat)
    (hv : driftThresholdK c₁ c₂ cHat ≤ v) :
    -c₁ * v + c₂ * Real.sqrt v + cHat ≤ 0 := by
  set K := driftThresholdK c₁ c₂ cHat
  have hK_nn : 0 ≤ K := driftThresholdK_nonneg hc1 hcH
  have hv_nn : 0 ≤ v := hK_nn.trans hv
  have hK_spec : -c₁ * K + c₂ * Real.sqrt K + cHat = 0 := driftThresholdK_spec hc1 hc2 hcH
  have hsqrtK_ge : c₂ ≤ c₁ * Real.sqrt K := by
    have hsq4 : c₂ ^ 2 ≤ Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * cHat) := by
      calc c₂ ^ 2 = Real.sqrt (c₂ ^ 4) := by
            rw [show c₂ ^ 4 = (c₂ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg c₂)]
        _ ≤ Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * cHat) :=
            Real.sqrt_le_sqrt (by
              have hrem : 0 ≤ 4 * c₁ * c₂ ^ 2 * cHat :=
                mul_nonneg (mul_nonneg (by positivity) (sq_nonneg c₂)) hcH
              linarith)
    have hK_ge_sq : (c₂ / c₁) ^ 2 ≤ K := by
      dsimp only [K]
      rw [driftThresholdK_def, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hc1_sq_pos : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
      have hterm_nn : 0 ≤ 2 * c₁ * cHat := mul_nonneg (by positivity) hcH
      nlinarith only [hsq4, hc1_sq_pos, hterm_nn]
    have hsqrt_ge_div : c₂ / c₁ ≤ Real.sqrt K := by
      calc c₂ / c₁ = Real.sqrt ((c₂ / c₁) ^ 2) := (Real.sqrt_sq (div_nonneg hc2 hc1.le)).symm
        _ ≤ Real.sqrt K := Real.sqrt_le_sqrt hK_ge_sq
    simpa [mul_comm] using (div_le_iff₀ hc1).mp hsqrt_ge_div
  have hsqrt_le : Real.sqrt K ≤ Real.sqrt v := Real.sqrt_le_sqrt hv
  have hdiff_nn : 0 ≤ Real.sqrt v - Real.sqrt K := sub_nonneg.mpr hsqrt_le
  have hslope_nn : 0 ≤ c₁ * (Real.sqrt v + Real.sqrt K) - c₂ := by
    have h1 : c₁ * Real.sqrt K ≤ c₁ * (Real.sqrt v + Real.sqrt K) := by
      nlinarith only [hc1, Real.sqrt_nonneg v]
    linarith only [hsqrtK_ge, h1]
  have hid :
      -c₁ * v + c₂ * Real.sqrt v + cHat =
        (-c₁ * K + c₂ * Real.sqrt K + cHat) -
          (Real.sqrt v - Real.sqrt K) * (c₁ * (Real.sqrt v + Real.sqrt K) - c₂) := by
    have hsqv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_nn
    have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_nn
    calc -c₁ * v + c₂ * Real.sqrt v + cHat
        = -c₁ * Real.sqrt v ^ 2 + c₂ * Real.sqrt v + cHat := by rw [hsqv]
      _ = (-c₁ * Real.sqrt K ^ 2 + c₂ * Real.sqrt K + cHat) -
            (Real.sqrt v - Real.sqrt K) * (c₁ * (Real.sqrt v + Real.sqrt K) - c₂) := by ring
      _ = (-c₁ * K + c₂ * Real.sqrt K + cHat) -
            (Real.sqrt v - Real.sqrt K) * (c₁ * (Real.sqrt v + Real.sqrt K) - c₂) := by rw [hsqK]
  have hprod_nn : 0 ≤ (Real.sqrt v - Real.sqrt K) * (c₁ * (Real.sqrt v + Real.sqrt K) - c₂) :=
    mul_nonneg hdiff_nn hslope_nn
  linarith only [hid, hK_spec, hprod_nn]

private lemma quadSqrt_step_le_max {c₁ c₂ cHat v v' : ℝ}
    (hc1 : 0 < c₁) (hc1_lt : c₁ < 1) (hc2 : 0 ≤ c₂) (hcH : 0 ≤ cHat)
    (hv : 0 ≤ v) (hstep : v' ≤ (1 - c₁) * v + c₂ * Real.sqrt v + cHat) :
    v' ≤ max v (driftThresholdK c₁ c₂ cHat) := by
  set B := max v (driftThresholdK c₁ c₂ cHat)
  have hvB : v ≤ B := le_max_left _ _
  have hKB : driftThresholdK c₁ c₂ cHat ≤ B := le_max_right _ _
  have hB_nn : 0 ≤ B := hv.trans hvB
  have hmono :
      (1 - c₁) * v + c₂ * Real.sqrt v + cHat ≤ (1 - c₁) * B + c₂ * Real.sqrt B + cHat := by
    have h1 : (1 - c₁) * v ≤ (1 - c₁) * B :=
      mul_le_mul_of_nonneg_left hvB (by linarith only [hc1_lt])
    have h2 : c₂ * Real.sqrt v ≤ c₂ * Real.sqrt B :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvB) hc2
    linarith only [h1, h2]
  have hdriftB := quadSqrt_drift_le_zero_of_ge_threshold hc1 hc2 hcH hKB
  linarith only [hstep, hmono, hdriftB]

private lemma quadSqrt_linear_le_of_ge_expBound {c₁ c₂ cHat α x : ℝ}
    (hc2 : 0 ≤ c₂) (hα : 0 < α) (hα_lt : α < c₁)
    (hx : expSetBoundK c₁ c₂ cHat α ≤ x) :
    (α - c₁) * x + c₂ * Real.sqrt x ≤ 0 ∧ cHat ≤ α * x := by
  rw [expSetBoundK_def, max_le_iff] at hx
  have hx_nn : 0 ≤ x := (div_nonneg (sq_nonneg c₂) (sq_nonneg (α - c₁))).trans hx.1
  have hgap : 0 < c₁ - α := sub_pos.mpr hα_lt
  have hratio_sq : (c₂ / (c₁ - α)) ^ 2 ≤ x := by
    calc (c₂ / (c₁ - α)) ^ 2 = c₂ ^ 2 / (α - c₁) ^ 2 := by
          rw [div_pow, show (c₁ - α) ^ 2 = (α - c₁) ^ 2 by ring]
      _ ≤ x := hx.1
  have hratio_le : c₂ / (c₁ - α) ≤ Real.sqrt x := by
    calc c₂ / (c₁ - α) = Real.sqrt ((c₂ / (c₁ - α)) ^ 2) :=
          (Real.sqrt_sq (div_nonneg hc2 hgap.le)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hratio_sq
  have hlin_sqrt : (α - c₁) * Real.sqrt x + c₂ ≤ 0 := by
    have h1 := (div_le_iff₀ hgap).mp hratio_le
    linarith only [h1]
  have hquad : (α - c₁) * x + c₂ * Real.sqrt x ≤ 0 := by
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_nn
    have hmul := mul_le_mul_of_nonneg_right hlin_sqrt (Real.sqrt_nonneg x)
    calc (α - c₁) * x + c₂ * Real.sqrt x
        = (α - c₁) * Real.sqrt x ^ 2 + c₂ * Real.sqrt x := by rw [hsqx]
      _ = ((α - c₁) * Real.sqrt x + c₂) * Real.sqrt x := by ring
      _ ≤ 0 * Real.sqrt x := hmul
      _ = 0 := zero_mul _
  have hchat : cHat ≤ α * x := by simpa [mul_comm] using (div_le_iff₀ hα).mp hx.2
  exact ⟨hquad, hchat⟩

private lemma quadSqrt_excess_step_le {c₁ c₂ cHat α v v' : ℝ}
    (hc1_lt : c₁ < 1) (hc2 : 0 ≤ c₂)
    (hα : 0 < α) (hα_lt : α < c₁)
    (hstep : v' ≤ (1 - c₁) * v + c₂ * Real.sqrt v + cHat) :
    max (v' - expSetBoundK c₁ c₂ cHat α) 0 ≤
      (1 - α) * max (v - expSetBoundK c₁ c₂ cHat α) 0 := by
  set K := expSetBoundK c₁ c₂ cHat α
  have h1α_nn : 0 ≤ 1 - α := by linarith only [hc1_lt, hα_lt]
  obtain ⟨hquadK, hchatK⟩ := quadSqrt_linear_le_of_ge_expBound hc2 hα hα_lt le_rfl
  by_cases hgt : K < v
  · obtain ⟨hquad, _⟩ := quadSqrt_linear_le_of_ge_expBound hc2 hα hα_lt hgt.le
    have hv'_sub : v' - K ≤ (1 - α) * (v - K) := by
      have h1 : (1 - c₁) * v + c₂ * Real.sqrt v + cHat - K ≤ (1 - α) * (v - K) := by
        linarith only [hquad, hchatK]
      linarith only [hstep, h1]
    have hmax_v : max (v - K) 0 = v - K := max_eq_left (sub_nonneg.mpr hgt.le)
    rw [hmax_v]
    exact max_le hv'_sub (mul_nonneg h1α_nn (sub_nonneg.mpr hgt.le))
  · have hvK : v ≤ K := not_lt.mp hgt
    have hmono :
        (1 - c₁) * v + c₂ * Real.sqrt v + cHat ≤ (1 - c₁) * K + c₂ * Real.sqrt K + cHat := by
      have h1 : (1 - c₁) * v ≤ (1 - c₁) * K :=
        mul_le_mul_of_nonneg_left hvK (by linarith only [hc1_lt])
      have h2 : c₂ * Real.sqrt v ≤ c₂ * Real.sqrt K :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvK) hc2
      linarith only [h1, h2]
    have hv'_le_K : v' ≤ K := by linarith only [hstep, hmono, hquadK, hchatK]
    rw [max_eq_right (sub_nonpos.mpr hv'_le_K), max_eq_right (sub_nonpos.mpr hvK), mul_zero]

end ScalarDrift

/-! ## 3. Unconditional Mean-Square Stability and Convergence in Expectation -/

section ExpectationStability

variable {N : ℕ} {Ω : Type*}

private lemma model_drift_consts_props (M : HotStochasticModel N Ω) :
    0 < driftC1 M.params ∧
      driftC1 M.params < 1 ∧
      0 ≤ driftC2 M.dMax ∧
      0 ≤ driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀ :=
  ⟨driftC1_pos M.params_admissible,
    driftC1_lt_one M.params_admissible,
    driftC2_nonneg M.dMax_nonneg,
    driftCHat_nonneg M.params_admissible M.dMax_nonneg M.σMaxSq_nonneg M.θStar M.θ₀⟩

/-- Unconditional mean-square Lyapunov boundedness for the noisy high-order tuner: under the
standing conditional first- and second-moment bounds (`Eq. (1)`–`Eq. (4)`),
`E[V_k] ≤ max(E[V_0], K)` for every `k ≥ 0`. -/
theorem integral_lyapProcess_le_max (M : HotStochasticModel N Ω) (k : ℕ) :
    ∫ ω, M.lyapProcess k ω ∂M.P ≤
      max (∫ ω, M.lyapProcess 0 ω ∂M.P)
        (driftThresholdK (driftC1 M.params) (driftC2 M.dMax)
          (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀)) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  obtain ⟨hc1, hc1_lt, hc2, hcH⟩ := model_drift_consts_props M
  set K := driftThresholdK (driftC1 M.params) (driftC2 M.dMax)
    (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀)
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have hv_nn : 0 ≤ ∫ ω, M.lyapProcess k ω ∂M.P :=
      integral_nonneg fun ω ↦ M.lyapProcess_nonneg k ω
    have hstep := M.integral_lyapProcess_succ_le k
    have hle := quadSqrt_step_le_max hc1 hc1_lt hc2 hcH hv_nn hstep
    have hB_le :
        max (∫ ω, M.lyapProcess k ω ∂M.P) K ≤ max (∫ ω, M.lyapProcess 0 ω ∂M.P) K :=
      max_le ih (le_max_right _ _)
    exact hle.trans hB_le

/-- Unconditional uniform mean-square bound on the parameter error `ϑ_k - θ^*`. -/
theorem integral_norm_vartheta_sub_thetaStar_sq_le (M : HotStochasticModel N Ω) (k : ℕ) :
    ∫ ω, ‖M.ϑ k ω - M.θStar‖ ^ 2 ∂M.P ≤
      M.params.γ *
        max (∫ ω, M.lyapProcess 0 ω ∂M.P)
          (driftThresholdK (driftC1 M.params) (driftC2 M.dMax)
            (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀)) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  have hγ := M.params_admissible.γ_pos
  have h1 : MemLp (fun ω ↦ ‖M.ϑ k ω - M.θStar‖) 2 M.P :=
    ((M.memLp_ϑ k).sub (memLp_const M.θStar)).norm
  have h2 : MemLp (fun ω ↦ ‖M.θ k ω - M.ϑ k ω‖) 2 M.P :=
    ((M.memLp_θ k).sub (M.memLp_ϑ k)).norm
  have hint1 : Integrable (fun ω ↦ M.params.γ⁻¹ * ‖M.ϑ k ω - M.θStar‖ ^ 2) M.P :=
    h1.integrable_sq.const_mul _
  have hint2 : Integrable (fun ω ↦ M.params.γ⁻¹ * ‖M.θ k ω - M.ϑ k ω‖ ^ 2) M.P :=
    h2.integrable_sq.const_mul _
  have hsplit :
      ∫ ω, M.lyapProcess k ω ∂M.P =
        M.params.γ⁻¹ * ∫ ω, ‖M.ϑ k ω - M.θStar‖ ^ 2 ∂M.P +
          M.params.γ⁻¹ * ∫ ω, ‖M.θ k ω - M.ϑ k ω‖ ^ 2 ∂M.P := by
    have hadd := integral_add hint1 hint2
    have hadd' :
        ∫ ω, M.lyapProcess k ω ∂M.P =
          (∫ ω, M.params.γ⁻¹ * ‖M.ϑ k ω - M.θStar‖ ^ 2 ∂M.P) +
            ∫ ω, M.params.γ⁻¹ * ‖M.θ k ω - M.ϑ k ω‖ ^ 2 ∂M.P := by
      simpa [HotStochasticModel.lyapProcess_def, lyapV_def] using hadd
    rw [hadd', integral_const_mul, integral_const_mul]
  have hrem_nn : 0 ≤ M.params.γ⁻¹ * ∫ ω, ‖M.θ k ω - M.ϑ k ω‖ ^ 2 ∂M.P :=
    mul_nonneg (inv_nonneg.mpr hγ.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hV_le := integral_lyapProcess_le_max M k
  have hmul := mul_le_mul_of_nonneg_left (show M.params.γ⁻¹ * ∫ ω, ‖M.ϑ k ω - M.θStar‖ ^ 2 ∂M.P ≤
      max (∫ ω, M.lyapProcess 0 ω ∂M.P)
        (driftThresholdK (driftC1 M.params) (driftC2 M.dMax)
          (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀)) by
        linarith only [hsplit, hrem_nn, hV_le])
    hγ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul

/-- Unconditional uniform mean-square bound on the parameter discrepancy `θ_k - ϑ_k`. -/
theorem integral_norm_theta_sub_vartheta_sq_le (M : HotStochasticModel N Ω) (k : ℕ) :
    ∫ ω, ‖M.θ k ω - M.ϑ k ω‖ ^ 2 ∂M.P ≤
      M.params.γ *
        max (∫ ω, M.lyapProcess 0 ω ∂M.P)
          (driftThresholdK (driftC1 M.params) (driftC2 M.dMax)
            (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀)) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  have hγ := M.params_admissible.γ_pos
  have h1 : MemLp (fun ω ↦ ‖M.ϑ k ω - M.θStar‖) 2 M.P :=
    ((M.memLp_ϑ k).sub (memLp_const M.θStar)).norm
  have h2 : MemLp (fun ω ↦ ‖M.θ k ω - M.ϑ k ω‖) 2 M.P :=
    ((M.memLp_θ k).sub (M.memLp_ϑ k)).norm
  have hint1 : Integrable (fun ω ↦ M.params.γ⁻¹ * ‖M.ϑ k ω - M.θStar‖ ^ 2) M.P :=
    h1.integrable_sq.const_mul _
  have hint2 : Integrable (fun ω ↦ M.params.γ⁻¹ * ‖M.θ k ω - M.ϑ k ω‖ ^ 2) M.P :=
    h2.integrable_sq.const_mul _
  have hsplit :
      ∫ ω, M.lyapProcess k ω ∂M.P =
        M.params.γ⁻¹ * ∫ ω, ‖M.ϑ k ω - M.θStar‖ ^ 2 ∂M.P +
          M.params.γ⁻¹ * ∫ ω, ‖M.θ k ω - M.ϑ k ω‖ ^ 2 ∂M.P := by
    have hadd := integral_add hint1 hint2
    have hadd' :
        ∫ ω, M.lyapProcess k ω ∂M.P =
          (∫ ω, M.params.γ⁻¹ * ‖M.ϑ k ω - M.θStar‖ ^ 2 ∂M.P) +
            ∫ ω, M.params.γ⁻¹ * ‖M.θ k ω - M.ϑ k ω‖ ^ 2 ∂M.P := by
      simpa [HotStochasticModel.lyapProcess_def, lyapV_def] using hadd
    rw [hadd', integral_const_mul, integral_const_mul]
  have hrem_nn : 0 ≤ M.params.γ⁻¹ * ∫ ω, ‖M.ϑ k ω - M.θStar‖ ^ 2 ∂M.P :=
    mul_nonneg (inv_nonneg.mpr hγ.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hV_le := integral_lyapProcess_le_max M k
  have hmul := mul_le_mul_of_nonneg_left (show M.params.γ⁻¹ * ∫ ω, ‖M.θ k ω - M.ϑ k ω‖ ^ 2 ∂M.P ≤
      max (∫ ω, M.lyapProcess 0 ω ∂M.P)
        (driftThresholdK (driftC1 M.params) (driftC2 M.dMax)
          (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀)) by
        linarith only [hsplit, hrem_nn, hV_le])
    hγ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul

/-- Unconditional exponential convergence in expectation (`Theorem 4.2`): for every
`0 < α < driftC1 M.params`, the expected Lyapunov excess `max (E[V_k] - K) 0` above
`K = expSetBoundK c₁ c₂ cHat α` decays geometrically at rate `1 - α`. -/
theorem integral_lyapProcess_excess_le (M : HotStochasticModel N Ω) {α : ℝ}
    (hα : 0 < α) (hα_lt : α < driftC1 M.params) (k : ℕ) :
    let K := expSetBoundK (driftC1 M.params) (driftC2 M.dMax)
      (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀) α
    max (∫ ω, M.lyapProcess k ω ∂M.P - K) 0 ≤
      (1 - α) ^ k * max (∫ ω, M.lyapProcess 0 ω ∂M.P - K) 0 := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  obtain ⟨_, hc1_lt, hc2, _⟩ := model_drift_consts_props M
  set K := expSetBoundK (driftC1 M.params) (driftC2 M.dMax)
    (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀) α
  have h1α_nn : 0 ≤ 1 - α := by linarith only [hc1_lt, hα_lt]
  induction k with
  | zero => simp [K]
  | succ k ih =>
    have hstep := quadSqrt_excess_step_le hc1_lt hc2 hα hα_lt
      (M.integral_lyapProcess_succ_le k)
    calc max (∫ ω, M.lyapProcess (k + 1) ω ∂M.P - K) 0
        ≤ (1 - α) * max (∫ ω, M.lyapProcess k ω ∂M.P - K) 0 := hstep
      _ ≤ (1 - α) * ((1 - α) ^ k * max (∫ ω, M.lyapProcess 0 ω ∂M.P - K) 0) :=
          mul_le_mul_of_nonneg_left ih h1α_nn
      _ = (1 - α) ^ (k + 1) * max (∫ ω, M.lyapProcess 0 ω ∂M.P - K) 0 := by rw [pow_succ']; ring

end ExpectationStability

/-! ## 4. Almost-Sure Boundedness and Exponential Convergence under Bounded Noise -/

section BoundedNoiseStability

variable {N : ℕ} {Ω : Type*}

/-- Constant drift offset `driftC3 + driftC4 ηMax + noiseQuadCoeff * ηMax ^ 2` under a uniform
noise bound `|η_{k+1}| ≤ ηMax`. -/
@[nolint defsWithUnderscore]
def bddNoiseCHat (p : HotParams) (ηMax : ℝ) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  driftC3 p θStar θ₀ + driftC4 ηMax θStar θ₀ + noiseQuadCoeff p * ηMax ^ 2

theorem bddNoiseCHat_def (p : HotParams) (ηMax : ℝ) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) :
    bddNoiseCHat p ηMax θStar θ₀ =
      driftC3 p θStar θ₀ + driftC4 ηMax θStar θ₀ + noiseQuadCoeff p * ηMax ^ 2 := by
  unfold bddNoiseCHat; rfl

/-- Nonnegativity of `bddNoiseCHat p ηMax θStar θ₀` for admissible gains `p` and
`0 ≤ ηMax`. -/
theorem bddNoiseCHat_nonneg {p : HotParams} (hp : p.IsAdmissible) {ηMax : ℝ} (hη : 0 ≤ ηMax)
    (θStar θ₀ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ bddNoiseCHat p ηMax θStar θ₀ := by
  rw [bddNoiseCHat_def]
  have h3 := driftC3_nonneg hp θStar θ₀
  have h4 := driftC4_nonneg hη θStar θ₀
  have hq := noiseQuadCoeff_nonneg hp
  positivity

private lemma bddNoise_consts_props (M : HotStochasticModel N Ω) {ηMax : ℝ}
    (hη_nonneg : 0 ≤ ηMax) :
    0 < driftC1 M.params ∧
      driftC1 M.params < 1 ∧
      0 ≤ driftC2 ηMax ∧
      0 ≤ bddNoiseCHat M.params ηMax M.θStar M.θ₀ :=
  ⟨driftC1_pos M.params_admissible,
    driftC1_lt_one M.params_admissible,
    driftC2_nonneg hη_nonneg,
    bddNoiseCHat_nonneg M.params_admissible hη_nonneg M.θStar M.θ₀⟩

private lemma ae_all_lyapProcess_sub_le_of_bdd_noise (M : HotStochasticModel N Ω) {ηMax : ℝ}
    (hη_nonneg : 0 ≤ ηMax) (hη : ∀ k, ∀ᵐ ω ∂M.P, |M.η (k + 1) ω| ≤ ηMax) :
    ∀ᵐ ω ∂M.P, ∀ k : ℕ,
      M.lyapProcess (k + 1) ω - M.lyapProcess k ω ≤
        -driftC1 M.params * M.lyapProcess k ω + driftC2 ηMax * Real.sqrt (M.lyapProcess k ω) +
          bddNoiseCHat M.params ηMax M.θStar M.θ₀ := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  exact ae_all_iff.mpr fun k ↦ by
    simpa only [bddNoiseCHat_def] using M.ae_lyapProcess_sub_le_of_bdd_noise hη_nonneg hη k

/-- Almost-sure sample-path Lyapunov boundedness under uniformly bounded noise
`|η_{k+1}| ≤ ηMax` a.s.: `V_k(ω) ≤ max (V_0(ω)) K_bdd` for all `k` almost surely. -/
theorem ae_lyapProcess_le_max_of_bdd_noise (M : HotStochasticModel N Ω) {ηMax : ℝ}
    (hη_nonneg : 0 ≤ ηMax) (hη : ∀ k, ∀ᵐ ω ∂M.P, |M.η (k + 1) ω| ≤ ηMax) :
    ∀ᵐ ω ∂M.P, ∀ k : ℕ,
      M.lyapProcess k ω ≤
        max (M.lyapProcess 0 ω)
          (driftThresholdK (driftC1 M.params) (driftC2 ηMax)
            (bddNoiseCHat M.params ηMax M.θStar M.θ₀)) := by
  obtain ⟨hc1, hc1_lt, hc2, hcH⟩ := bddNoise_consts_props M hη_nonneg
  refine (ae_all_lyapProcess_sub_le_of_bdd_noise M hη_nonneg hη).mono fun ω hω k ↦ ?_
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have hstep :
        M.lyapProcess (k + 1) ω ≤
          (1 - driftC1 M.params) * M.lyapProcess k ω +
            driftC2 ηMax * Real.sqrt (M.lyapProcess k ω) +
            bddNoiseCHat M.params ηMax M.θStar M.θ₀ := by
      linarith only [hω k]
    have hle := quadSqrt_step_le_max hc1 hc1_lt hc2 hcH (M.lyapProcess_nonneg k ω) hstep
    exact hle.trans (max_le ih (le_max_right _ _))

/-- Almost-sure `ℓ_∞` boundedness `ϑ - θ^* ∈ ℓ_∞` (`Theorem 4.1`) under uniformly bounded
additive noise `|η_{k+1}| ≤ ηMax` a.s. -/
theorem ae_bddAbove_vartheta_sub_thetaStar_of_bdd_noise (M : HotStochasticModel N Ω) {ηMax : ℝ}
    (hη_nonneg : 0 ≤ ηMax) (hη : ∀ k, ∀ᵐ ω ∂M.P, |M.η (k + 1) ω| ≤ ηMax) :
    ∀ᵐ ω ∂M.P, BddAbove (Set.range fun k ↦ ‖M.ϑ k ω - M.θStar‖) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  set K := driftThresholdK (driftC1 M.params) (driftC2 ηMax)
    (bddNoiseCHat M.params ηMax M.θStar M.θ₀)
  refine (ae_lyapProcess_le_max_of_bdd_noise M hη_nonneg hη).mono fun ω hω ↦ ?_
  refine ⟨Real.sqrt (M.params.γ * max (M.lyapProcess 0 ω) K), ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 := norm_vartheta_sub_thetaStar_le M.params_admissible.γ_pos M.θStar (M.θ k ω) (M.ϑ k ω)
  rw [← M.lyapProcess_def] at h1
  exact h1.trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (hω k) M.params_admissible.γ_pos.le))

/-- Almost-sure `ℓ_∞` boundedness `θ - ϑ ∈ ℓ_∞` (`Theorem 4.1`) under uniformly bounded
additive noise `|η_{k+1}| ≤ ηMax` a.s. -/
theorem ae_bddAbove_theta_sub_vartheta_of_bdd_noise (M : HotStochasticModel N Ω) {ηMax : ℝ}
    (hη_nonneg : 0 ≤ ηMax) (hη : ∀ k, ∀ᵐ ω ∂M.P, |M.η (k + 1) ω| ≤ ηMax) :
    ∀ᵐ ω ∂M.P, BddAbove (Set.range fun k ↦ ‖M.θ k ω - M.ϑ k ω‖) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  set K := driftThresholdK (driftC1 M.params) (driftC2 ηMax)
    (bddNoiseCHat M.params ηMax M.θStar M.θ₀)
  refine (ae_lyapProcess_le_max_of_bdd_noise M hη_nonneg hη).mono fun ω hω ↦ ?_
  refine ⟨Real.sqrt (M.params.γ * max (M.lyapProcess 0 ω) K), ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 := norm_theta_sub_vartheta_le M.params_admissible.γ_pos M.θStar (M.θ k ω) (M.ϑ k ω)
  rw [← M.lyapProcess_def] at h1
  exact h1.trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (hω k) M.params_admissible.γ_pos.le))

/-- Almost-sure exponential convergence of the Lyapunov excess above `[0, K]` (`Theorem 4.2`)
under uniformly bounded additive noise `|η_{k+1}| ≤ ηMax` a.s. -/
theorem ae_lyapProcess_excess_le_of_bdd_noise (M : HotStochasticModel N Ω) {ηMax α : ℝ}
    (hη_nonneg : 0 ≤ ηMax) (hη : ∀ k, ∀ᵐ ω ∂M.P, |M.η (k + 1) ω| ≤ ηMax)
    (hα : 0 < α) (hα_lt : α < driftC1 M.params) :
    let K := expSetBoundK (driftC1 M.params) (driftC2 ηMax)
      (bddNoiseCHat M.params ηMax M.θStar M.θ₀) α
    ∀ᵐ ω ∂M.P, ∀ k : ℕ,
      max (M.lyapProcess k ω - K) 0 ≤ (1 - α) ^ k * max (M.lyapProcess 0 ω - K) 0 := by
  obtain ⟨_, hc1_lt, hc2, _⟩ := bddNoise_consts_props M hη_nonneg
  set K := expSetBoundK (driftC1 M.params) (driftC2 ηMax)
    (bddNoiseCHat M.params ηMax M.θStar M.θ₀) α
  have h1α_nn : 0 ≤ 1 - α := by linarith only [hc1_lt, hα_lt]
  refine (ae_all_lyapProcess_sub_le_of_bdd_noise M hη_nonneg hη).mono fun ω hω k ↦ ?_
  induction k with
  | zero => simp [K]
  | succ k ih =>
    have hstep :
        M.lyapProcess (k + 1) ω ≤
          (1 - driftC1 M.params) * M.lyapProcess k ω +
            driftC2 ηMax * Real.sqrt (M.lyapProcess k ω) +
            bddNoiseCHat M.params ηMax M.θStar M.θ₀ := by
      linarith only [hω k]
    have h1 := quadSqrt_excess_step_le hc1_lt hc2 hα hα_lt hstep
    calc max (M.lyapProcess (k + 1) ω - K) 0
        ≤ (1 - α) * max (M.lyapProcess k ω - K) 0 := h1
      _ ≤ (1 - α) * ((1 - α) ^ k * max (M.lyapProcess 0 ω - K) 0) :=
          mul_le_mul_of_nonneg_left ih h1α_nn
      _ = (1 - α) ^ (k + 1) * max (M.lyapProcess 0 ω - K) 0 := by rw [pow_succ']; ring

/-- Almost-sure geometric convergence of `M.lyapProcess k ω` to the compact sublevel interval
`Set.Icc 0 K` (`Theorem 4.2`) at rate `1 - α` under uniformly bounded noise. -/
theorem ae_infDist_lyapProcess_Icc_le_of_bdd_noise (M : HotStochasticModel N Ω) {ηMax α : ℝ}
    (hη_nonneg : 0 ≤ ηMax) (hη : ∀ k, ∀ᵐ ω ∂M.P, |M.η (k + 1) ω| ≤ ηMax)
    (hα : 0 < α) (hα_lt : α < driftC1 M.params) :
    let K := expSetBoundK (driftC1 M.params) (driftC2 ηMax)
      (bddNoiseCHat M.params ηMax M.θStar M.θ₀) α
    ∀ᵐ ω ∂M.P,
      (∀ k : ℕ,
        Metric.infDist (M.lyapProcess k ω) (Set.Icc 0 K) ≤
          (1 - α) ^ k * max (M.lyapProcess 0 ω - K) 0) ∧
      Tendsto (fun k ↦ Metric.infDist (M.lyapProcess k ω) (Set.Icc 0 K)) atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  set K := expSetBoundK (driftC1 M.params) (driftC2 ηMax)
    (bddNoiseCHat M.params ηMax M.θStar M.θ₀) α
  have hK_nn : 0 ≤ K := expSetBoundK_nonneg _ _ _ _
  have h1α_nn : 0 ≤ 1 - α := by linarith only [driftC1_lt_one M.params_admissible, hα_lt]
  have h1α_lt : 1 - α < 1 := sub_lt_self 1 hα
  refine (ae_lyapProcess_excess_le_of_bdd_noise M hη_nonneg hη hα hα_lt).mono fun ω hω ↦ ?_
  have hdist : ∀ k : ℕ,
      Metric.infDist (M.lyapProcess k ω) (Set.Icc 0 K) ≤
        (1 - α) ^ k * max (M.lyapProcess 0 ω - K) 0 := fun k ↦ by
    have hV_nn := M.lyapProcess_nonneg k ω
    by_cases hle : M.lyapProcess k ω ≤ K
    · have hmem : M.lyapProcess k ω ∈ Set.Icc 0 K := ⟨hV_nn, hle⟩
      rw [Metric.infDist_zero_of_mem hmem]
      exact mul_nonneg (pow_nonneg h1α_nn k) (le_max_right _ _)
    · have hgt : K < M.lyapProcess k ω := not_le.mp hle
      have hK_mem : K ∈ Set.Icc 0 K := ⟨hK_nn, le_rfl⟩
      have hle_dist :
          Metric.infDist (M.lyapProcess k ω) (Set.Icc 0 K) ≤ M.lyapProcess k ω - K := by
        calc Metric.infDist (M.lyapProcess k ω) (Set.Icc 0 K)
            ≤ dist (M.lyapProcess k ω) K := Metric.infDist_le_dist_of_mem hK_mem
          _ = M.lyapProcess k ω - K := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      have hmax : M.lyapProcess k ω - K = max (M.lyapProcess k ω - K) 0 :=
        (max_eq_left (sub_nonneg.mpr hgt.le)).symm
      exact hle_dist.trans (hmax ▸ hω k)
  refine ⟨hdist, squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hdist ?_⟩
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1α_nn h1α_lt).mul_const
      (max (M.lyapProcess 0 ω - K) 0)

end BoundedNoiseStability

/-! ## 5. Noise-Free Exponential Decay and Truncated-Lyapunov LaSalle Bridge -/

section NoiseFreeAndTruncated

variable {N : ℕ} {Ω : Type*}

/-- Noise-free and exact-initialization specialization (`dMax = 0`, `σMaxSq = 0`, `θStar = θ₀`):
the Lyapunov process `M.lyapProcess k` converges to `0` exponentially fast in expectation and
almost surely at rate `1 - driftC1 M.params`. -/
theorem noisefree_lyapProcess_exp_decay (M : HotStochasticModel N Ω)
    (hd : M.dMax = 0) (hσ : M.σMaxSq = 0) (hθ : M.θStar = M.θ₀) :
    (∀ k, ∫ ω, M.lyapProcess k ω ∂M.P ≤ (1 - driftC1 M.params) ^ k * ∫ ω, M.lyapProcess 0 ω ∂M.P) ∧
      (∀ᵐ ω ∂M.P, ∃ C ≥ (0 : ℝ), ∀ k, M.lyapProcess k ω ≤ C * (1 - driftC1 M.params) ^ k) ∧
      (∀ᵐ ω ∂M.P, Tendsto (fun k ↦ M.lyapProcess k ω) atTop (𝓝 0)) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  let V : ℝ → ℝ := fun x ↦ max x 0
  have hV_cont : Continuous V := continuous_id.max continuous_const
  have hV_nn : ∀ x : ℝ, 0 ≤ V x := fun x ↦ le_max_right x 0
  have hV_eq : ∀ k ω, V (M.lyapProcess k ω) = M.lyapProcess k ω := fun k ω ↦
    max_eq_left (M.lyapProcess_nonneg k ω)
  have hV_int : ∀ k, Integrable (fun ω ↦ V (M.lyapProcess k ω)) M.P := fun k ↦ by
    simpa only [hV_eq k] using M.integrable_lyapProcess k
  have hdrift : ∀ k,
      M.P[fun ω ↦ V (M.lyapProcess (k + 1) ω) | M.ℱ k] - (fun ω ↦ V (M.lyapProcess k ω)) ≤ᵐ[M.P]
        fun ω ↦ -driftC1 M.params * V (M.lyapProcess k ω) := fun k ↦ by
    have heq1 : (fun ω ↦ V (M.lyapProcess (k + 1) ω)) = fun ω ↦ M.lyapProcess (k + 1) ω :=
      funext (hV_eq (k + 1))
    have heq2 : (fun ω ↦ V (M.lyapProcess k ω)) = fun ω ↦ M.lyapProcess k ω :=
      funext (hV_eq k)
    have heq3 : (fun ω ↦ -driftC1 M.params * V (M.lyapProcess k ω)) =
        fun ω ↦ -driftC1 M.params * M.lyapProcess k ω :=
      funext fun ω ↦ by rw [hV_eq k ω]
    rw [heq1, heq2, heq3]
    exact M.condExp_lyapProcess_sub_le_of_noisefree hd hσ hθ k
  have hres := stochasticLyapunov_exp_decay_rate hV_cont hV_nn
    (driftC1_pos M.params_admissible) (driftC1_lt_one M.params_admissible)
    M.stronglyAdapted_lyapProcess hV_int hdrift
  simpa only [hV_eq] using hres

/-- Truncated Lyapunov excess `max (v - K) 0` (`Eq. (20)`, `main.tex:236–244`). -/
@[nolint defsWithUnderscore]
def truncatedLyap (K v : ℝ) : ℝ := max (v - K) 0

theorem truncatedLyap_def (K v : ℝ) : truncatedLyap K v = max (v - K) 0 := by
  unfold truncatedLyap; rfl

/-- Truncated Lyapunov dissipation `if T < v then c₁ * v - c₂ * Real.sqrt v - cHat - K else 0`
(`Eq. (22)`, `main.tex:253–261`). -/
@[nolint defsWithUnderscore]
def truncatedDissipation (c₁ c₂ cHat K v : ℝ) : ℝ :=
  if driftThresholdK c₁ c₂ (cHat + K) < v then c₁ * v - c₂ * Real.sqrt v - cHat - K else 0

theorem truncatedDissipation_def (c₁ c₂ cHat K v : ℝ) :
    truncatedDissipation c₁ c₂ cHat K v =
      if driftThresholdK c₁ c₂ (cHat + K) < v then c₁ * v - c₂ * Real.sqrt v - cHat - K else 0 := by
  unfold truncatedDissipation; rfl

/-- Continuity of the truncated Lyapunov dissipation `truncatedDissipation c₁ c₂ cHat K` on `ℝ`
when `0 < c₁`, `0 ≤ c₂`, and `0 ≤ cHat + K`. -/
theorem continuous_truncatedDissipation {c₁ c₂ cHat K : ℝ}
    (hc1 : 0 < c₁) (hc2 : 0 ≤ c₂) (hcH : 0 ≤ cHat + K) :
    Continuous (truncatedDissipation c₁ c₂ cHat K) := by
  set T := driftThresholdK c₁ c₂ (cHat + K)
  have heq :
      truncatedDissipation c₁ c₂ cHat K =
        fun v ↦ if v ≤ T then 0 else c₁ * v - c₂ * Real.sqrt v - cHat - K := by
    funext v
    rw [truncatedDissipation_def]
    split_ifs with h1 h2 h2
    · linarith
    · rfl
    · rfl
    · linarith
  rw [heq]
  have hcont_rhs : Continuous fun v : ℝ ↦ c₁ * v - c₂ * Real.sqrt v - cHat - K := by
    fun_prop
  refine Continuous.if_le continuous_const hcont_rhs continuous_id continuous_const fun v hv ↦ ?_
  have hspec := driftThresholdK_spec hc1 hc2 hcH
  change (0 : ℝ) = c₁ * v - c₂ * Real.sqrt v - cHat - K
  rw [hv]
  linarith only [hspec]

/-- Nonnegativity of `truncatedDissipation c₁ c₂ cHat K v` for all `v : ℝ` when `0 < c₁`,
`0 ≤ c₂`, and `0 ≤ cHat + K`. -/
theorem truncatedDissipation_nonneg {c₁ c₂ cHat K : ℝ}
    (hc1 : 0 < c₁) (hc2 : 0 ≤ c₂) (hcH : 0 ≤ cHat + K) (v : ℝ) :
    0 ≤ truncatedDissipation c₁ c₂ cHat K v := by
  rw [truncatedDissipation_def]
  split_ifs with hgt
  · have hle := quadSqrt_drift_le_zero_of_ge_threshold hc1 hc2 hcH hgt.le
    linarith only [hle]
  · exact le_rfl

/-- Truncated-Lyapunov LaSalle bridge (`Eq. (20)`–`Eq. (22)`, `main.tex:236–274`): if the
truncated Lyapunov process `k ↦ truncatedLyap K (M.lyapProcess k ω)` satisfies the conditional
supermartingale drift bound with dissipation `truncatedDissipation c₁ c₂ cHat K`, then
`ProbabilityTheory.stochasticLyapunov_ae_tendsto_infDist_zero` (`Theorem 2.1`)
implies almost-sure convergence of `M.lyapProcess k` to `{v | truncatedDissipation ... v = 0}`
and almost-sure boundedness of `‖M.ϑ k - M.θStar‖` and `‖M.θ k - M.ϑ k‖`. -/
theorem ae_bddAbove_of_truncatedLyap_drift (M : HotStochasticModel N Ω) {K : ℝ} (hK : 0 ≤ K)
    (hdrift : ∀ k,
      M.P[fun ω ↦ truncatedLyap K (M.lyapProcess (k + 1) ω) | M.ℱ k] -
        (fun ω ↦ truncatedLyap K (M.lyapProcess k ω)) ≤ᵐ[M.P]
        fun ω ↦ -truncatedDissipation (driftC1 M.params) (driftC2 M.dMax)
          (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀) K (M.lyapProcess k ω)) :
    ∀ᵐ ω ∂M.P,
      Tendsto
        (fun k ↦ Metric.infDist (M.lyapProcess k ω)
          {v : ℝ | truncatedDissipation (driftC1 M.params) (driftC2 M.dMax)
            (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀) K v = 0})
        atTop (𝓝 0) ∧
      BddAbove (Set.range fun k ↦ ‖M.ϑ k ω - M.θStar‖) ∧
      BddAbove (Set.range fun k ↦ ‖M.θ k ω - M.ϑ k ω‖) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  obtain ⟨hc1, _, hc2, hcH0⟩ := model_drift_consts_props M
  set c₁ := driftC1 M.params
  set c₂ := driftC2 M.dMax
  set cHat := driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀
  set T := driftThresholdK c₁ c₂ (cHat + K)
  have hcH : 0 ≤ cHat + K := add_nonneg hcH0 hK
  have hT_nn : 0 ≤ T := driftThresholdK_nonneg hc1 hcH
  let Vhat : ℝ → ℝ := fun v ↦ truncatedLyap K |v|
  let ψhat : ℝ → ℝ := fun v ↦ truncatedDissipation c₁ c₂ cHat K |v|
  have hVhat_cont : Continuous Vhat :=
    ((continuous_abs.sub continuous_const).max continuous_const)
  have hVhat_nn : ∀ v : ℝ, 0 ≤ Vhat v := fun _ ↦ le_max_right _ _
  have hVhat_rad : ODE.IsRadiallyUnbounded Vhat := fun R ↦ by
    refine ⟨max R 0 + K + 1, by positivity, fun v hv ↦ ?_⟩
    rw [Real.norm_eq_abs] at hv
    dsimp only [Vhat]
    rw [truncatedLyap_def]
    have h1 : R ≤ |v| - K := by linarith [le_max_left R 0]
    exact h1.trans (le_max_left _ _)
  have hψhat_cont : Continuous ψhat :=
    (continuous_truncatedDissipation hc1 hc2 hcH).comp continuous_abs
  have hψhat_nn : ∀ v : ℝ, 0 ≤ ψhat v := fun v ↦ truncatedDissipation_nonneg hc1 hc2 hcH |v|
  have hV_abs_eq : ∀ k ω, Vhat (M.lyapProcess k ω) = truncatedLyap K (M.lyapProcess k ω) :=
    fun k ω ↦ by dsimp only [Vhat]; rw [abs_of_nonneg (M.lyapProcess_nonneg k ω)]
  have hψ_abs_eq :
      ∀ k ω, ψhat (M.lyapProcess k ω) = truncatedDissipation c₁ c₂ cHat K (M.lyapProcess k ω) :=
    fun k ω ↦ by dsimp only [ψhat]; rw [abs_of_nonneg (M.lyapProcess_nonneg k ω)]
  have hVhat_int : ∀ k, Integrable (fun ω ↦ Vhat (M.lyapProcess k ω)) M.P := fun k ↦ by
    have hdom : Integrable (fun ω ↦ M.lyapProcess k ω + K) M.P :=
      (M.integrable_lyapProcess k).add (integrable_const K)
    have hsm : StronglyMeasurable (fun ω ↦ Vhat (M.lyapProcess k ω)) :=
      (hVhat_cont.comp_stronglyMeasurable (M.stronglyAdapted_lyapProcess k)).mono (M.ℱ.le k)
    refine hdom.mono' hsm.aestronglyMeasurable (ae_of_all M.P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hVhat_nn _), hV_abs_eq, truncatedLyap_def]
    have hV := M.lyapProcess_nonneg k ω
    exact max_le (by linarith only [hV, hK]) (by linarith only [hV, hK])
  have hdrift' : ∀ k,
      M.P[fun ω ↦ Vhat (M.lyapProcess (k + 1) ω) | M.ℱ k] -
        (fun ω ↦ Vhat (M.lyapProcess k ω)) ≤ᵐ[M.P]
        fun ω ↦ -ψhat (M.lyapProcess k ω) := fun k ↦ by
    have heq1 : (fun ω ↦ Vhat (M.lyapProcess (k + 1) ω)) =
        fun ω ↦ truncatedLyap K (M.lyapProcess (k + 1) ω) :=
      funext (hV_abs_eq (k + 1))
    have heq2 : (fun ω ↦ Vhat (M.lyapProcess k ω)) =
        fun ω ↦ truncatedLyap K (M.lyapProcess k ω) :=
      funext (hV_abs_eq k)
    have heq3 : (fun ω ↦ -ψhat (M.lyapProcess k ω)) =
        fun ω ↦ -truncatedDissipation c₁ c₂ cHat K (M.lyapProcess k ω) :=
      funext fun ω ↦ congrArg Neg.neg (hψ_abs_eq k ω)
    rw [heq1, heq2, heq3]
    exact hdrift k
  obtain ⟨hZ_ne, htend⟩ :=
    stochasticLyapunov_ae_tendsto_infDist_zero hVhat_cont hVhat_nn hVhat_rad hψhat_cont hψhat_nn
      M.stronglyAdapted_lyapProcess hVhat_int hdrift'
  have hZ_sub : {v : ℝ | ψhat v = 0} ⊆ {v : ℝ | truncatedDissipation c₁ c₂ cHat K v = 0} := by
    intro v hv
    dsimp only [ψhat, Set.mem_ofPred_eq] at hv ⊢
    by_cases hv_nn : 0 ≤ v
    · rwa [abs_of_nonneg hv_nn] at hv
    · have hv_neg : v < 0 := not_le.mp hv_nn
      rw [truncatedDissipation_def, ite_eq_right_iff.mpr]
      intro hlt; linarith only [hv_neg, hT_nn, hlt]
  have hZ_bdd : ∀ v ∈ {v : ℝ | ψhat v = 0}, v ≤ T := by
    intro v hv
    dsimp only [ψhat, Set.mem_ofPred_eq] at hv
    by_contra hgt
    have habs_gt : T < |v| := (not_le.mp hgt).trans_le (le_abs_self v)
    rw [truncatedDissipation_def, ite_eq_left_iff.mpr (fun h ↦ absurd habs_gt h)] at hv
    have hlt_zero : c₁ * |v| - c₂ * Real.sqrt |v| - (cHat + K) > 0 := by
      set r := Real.sqrt (c₂ ^ 2 + 4 * c₁ * (cHat + K))
      set s := (c₂ + r) / (2 * c₁)
      have hr_sq : r ^ 2 = c₂ ^ 2 + 4 * c₁ * (cHat + K) := Real.sq_sqrt (by positivity)
      have hs_nonneg : 0 ≤ s := by positivity
      have hc2r : c₂ * r = Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * (cHat + K)) := by
        calc c₂ * r = Real.sqrt (c₂ ^ 2) * Real.sqrt (c₂ ^ 2 + 4 * c₁ * (cHat + K)) := by
              rw [Real.sqrt_sq hc2]
          _ = Real.sqrt (c₂ ^ 2 * (c₂ ^ 2 + 4 * c₁ * (cHat + K))) :=
              (Real.sqrt_mul (sq_nonneg c₂) _).symm
          _ = Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * (cHat + K)) := by ring_nf
      have hs_sq : s ^ 2 = T := by
        dsimp only [T]
        rw [driftThresholdK_def]
        calc s ^ 2 = (c₂ ^ 2 + 2 * (c₂ * r) + r ^ 2) / (4 * c₁ ^ 2) := by dsimp [s]; ring
          _ = (c₂ ^ 2 + 2 * Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * (cHat + K)) +
                (c₂ ^ 2 + 4 * c₁ * (cHat + K))) / (4 * c₁ ^ 2) := by rw [hc2r, hr_sq]
          _ = (c₂ ^ 2 + 2 * c₁ * (cHat + K) +
                Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * (cHat + K))) / (2 * c₁ ^ 2) := by ring
      have hsqrt_T : Real.sqrt T = s := by rw [← hs_sq, Real.sqrt_sq hs_nonneg]
      have hsqrt_lt : Real.sqrt T < Real.sqrt |v| := Real.sqrt_lt_sqrt hT_nn habs_gt
      have hspec := driftThresholdK_spec hc1 hc2 hcH
      have hslope_pos : 0 < c₁ * (Real.sqrt |v| + Real.sqrt T) - c₂ := by
        have h1 : c₂ ≤ 2 * c₁ * s := by
          have : 2 * c₁ * s = c₂ + r := by dsimp [s]; field_simp [hc1.ne']
          linarith only [this, Real.sqrt_nonneg (c₂ ^ 2 + 4 * c₁ * (cHat + K))]
        have h2 : 2 * c₁ * Real.sqrt T < c₁ * (Real.sqrt |v| + Real.sqrt T) := by
          nlinarith only [hc1, hsqrt_lt]
        have h1' : c₂ ≤ 2 * c₁ * Real.sqrt T := hsqrt_T.symm ▸ h1
        linarith only [h1', h2]
      have hid :
          c₁ * |v| - c₂ * Real.sqrt |v| - (cHat + K) =
            (Real.sqrt |v| - Real.sqrt T) * (c₁ * (Real.sqrt |v| + Real.sqrt T) - c₂) -
              (-c₁ * T + c₂ * Real.sqrt T + (cHat + K)) := by
        have hsq1 : Real.sqrt |v| ^ 2 = |v| := Real.sq_sqrt (abs_nonneg v)
        have hsq2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_nn
        calc c₁ * |v| - c₂ * Real.sqrt |v| - (cHat + K)
            = c₁ * Real.sqrt |v| ^ 2 - c₂ * Real.sqrt |v| - (cHat + K) := by rw [hsq1]
          _ = (Real.sqrt |v| - Real.sqrt T) * (c₁ * (Real.sqrt |v| + Real.sqrt T) - c₂) -
                (-c₁ * Real.sqrt T ^ 2 + c₂ * Real.sqrt T + (cHat + K)) := by ring
          _ = (Real.sqrt |v| - Real.sqrt T) * (c₁ * (Real.sqrt |v| + Real.sqrt T) - c₂) -
                (-c₁ * T + c₂ * Real.sqrt T + (cHat + K)) := by rw [hsq2]
      have hprod_pos :
          0 < (Real.sqrt |v| - Real.sqrt T) * (c₁ * (Real.sqrt |v| + Real.sqrt T) - c₂) :=
        mul_pos (sub_pos.mpr hsqrt_lt) hslope_pos
      linarith only [hid, hspec, hprod_pos]
    linarith only [hv, hlt_zero]
  refine htend.mono fun ω hω ↦ ?_
  have htend_orig :
      Tendsto
        (fun k ↦ Metric.infDist (M.lyapProcess k ω)
          {v : ℝ | truncatedDissipation c₁ c₂ cHat K v = 0})
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ Metric.infDist_le_infDist_of_subset hZ_sub hZ_ne) hω
  have hev : ∀ᶠ k in atTop, Metric.infDist (M.lyapProcess k ω) {v : ℝ | ψhat v = 0} < 1 := by
    refine eventually_atTop.mpr ?_
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hω 1 zero_lt_one
    refine ⟨N₀, fun k hk ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hN₀ k hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have hV_bdd : BddAbove (Set.range fun k ↦ M.lyapProcess k ω) := by
    let B₀ := Finset.sup' (Finset.range (N₀ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
      fun k ↦ M.lyapProcess k ω
    refine ⟨max B₀ (T + 1), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ N₀
    · exact (Finset.le_sup' (fun j ↦ M.lyapProcess j ω)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hk_ge : N₀ ≤ k := by omega
      obtain ⟨y, hy_mem, hy_dist⟩ :=
        (Metric.infDist_lt_iff hZ_ne).mp (hN₀ k hk_ge)
      have hy_le : y ≤ T := hZ_bdd y hy_mem
      have hVy : M.lyapProcess k ω - y ≤ 1 := by
        rw [Real.dist_eq] at hy_dist
        exact (le_abs_self _).trans hy_dist.le
      exact (show M.lyapProcess k ω ≤ T + 1 by linarith only [hy_le, hVy]).trans (le_max_right _ _)
  obtain ⟨BV, hBV⟩ := hV_bdd
  set B := max BV 0
  have hB : 0 ≤ B := le_max_right BV 0
  refine ⟨htend_orig, ⟨Real.sqrt (M.params.γ * B), ?_⟩, ⟨Real.sqrt (M.params.γ * B), ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    have h1 := norm_vartheta_sub_thetaStar_le M.params_admissible.γ_pos M.θStar (M.θ k ω) (M.ϑ k ω)
    rw [← M.lyapProcess_def] at h1
    exact h1.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left ((hBV ⟨k, rfl⟩).trans (le_max_left BV 0))
        M.params_admissible.γ_pos.le))
  · rintro _ ⟨k, rfl⟩
    have h1 := norm_theta_sub_vartheta_le M.params_admissible.γ_pos M.θStar (M.θ k ω) (M.ϑ k ω)
    rw [← M.lyapProcess_def] at h1
    exact h1.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left ((hBV ⟨k, rfl⟩).trans (le_max_left BV 0))
        M.params_admissible.γ_pos.le))

private lemma driftThresholdK_mono_cHat {c₁ c₂ a b : ℝ} (hc1 : 0 < c₁) (hab : a ≤ b) :
    driftThresholdK c₁ c₂ a ≤ driftThresholdK c₁ c₂ b := by
  rw [driftThresholdK_def, driftThresholdK_def]
  have h1 : 2 * c₁ * a ≤ 2 * c₁ * b := by nlinarith
  have h2 :
      Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * a) ≤
        Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * b) := by
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg c₂]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Under uniformly bounded additive noise `|η_{k+1}| ≤ ηMax` a.s., the truncated Lyapunov excess
`truncatedLyap K (M.lyapProcess k)` with `K = driftThresholdK (driftC1 M.params) (driftC2 ηMax)
(bddNoiseCHat M.params ηMax M.θStar M.θ₀)` satisfies the truncated supermartingale drift
inequality unconditionally. -/
theorem condExp_truncatedLyap_sub_le_of_bdd_noise (M : HotStochasticModel N Ω) {ηMax : ℝ}
    (hη_nonneg : 0 ≤ ηMax) (hη : ∀ k, ∀ᵐ ω ∂M.P, |M.η (k + 1) ω| ≤ ηMax) (k : ℕ) :
    let c₁ := driftC1 M.params
    let c₂ := driftC2 ηMax
    let cHat := bddNoiseCHat M.params ηMax M.θStar M.θ₀
    let K := driftThresholdK c₁ c₂ cHat
    M.P[fun ω ↦ truncatedLyap K (M.lyapProcess (k + 1) ω) | M.ℱ k] -
        (fun ω ↦ truncatedLyap K (M.lyapProcess k ω)) ≤ᵐ[M.P]
      fun ω ↦ -truncatedDissipation c₁ c₂ cHat K (M.lyapProcess k ω) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  set c₁ := driftC1 M.params
  set c₂ := driftC2 ηMax
  set cHat := bddNoiseCHat M.params ηMax M.θStar M.θ₀
  set K := driftThresholdK c₁ c₂ cHat
  set T := driftThresholdK c₁ c₂ (cHat + K)
  obtain ⟨hc1, hc1_lt, hc2, hcH⟩ := bddNoise_consts_props M hη_nonneg
  have hK_nn : 0 ≤ K := driftThresholdK_nonneg hc1 hcH
  have hK_le_T : K ≤ T := driftThresholdK_mono_cHat hc1 (le_add_of_nonneg_right hK_nn)
  have hpt :
      (fun ω ↦ truncatedLyap K (M.lyapProcess (k + 1) ω)) ≤ᵐ[M.P]
        fun ω ↦ truncatedLyap K (M.lyapProcess k ω) -
          truncatedDissipation c₁ c₂ cHat K (M.lyapProcess k ω) := by
    filter_upwards [M.ae_lyapProcess_sub_le_of_bdd_noise hη_nonneg hη k] with ω hω
    have hcHat_eq :
        driftC3 M.params M.θStar M.θ₀ + driftC4 ηMax M.θStar M.θ₀ +
          noiseQuadCoeff M.params * ηMax ^ 2 = cHat := by
      simp [cHat, bddNoiseCHat_def]
    rw [hcHat_eq] at hω
    set v := M.lyapProcess k ω
    set v' := M.lyapProcess (k + 1) ω
    have hv_nn : 0 ≤ v := M.lyapProcess_nonneg k ω
    have hstep : v' ≤ (1 - c₁) * v + c₂ * Real.sqrt v + cHat := by linarith only [hω]
    by_cases hvK : v ≤ K
    · have hv'_le : v' ≤ K :=
        (quadSqrt_step_le_max hc1 hc1_lt hc2 hcH hv_nn hstep).trans_eq (max_eq_right hvK)
      have hvT : ¬ T < v := not_lt.mpr (hvK.trans hK_le_T)
      rw [truncatedLyap_def, truncatedLyap_def, truncatedDissipation_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hvT),
        max_eq_right (sub_nonpos.mpr hv'_le), max_eq_right (sub_nonpos.mpr hvK), sub_zero]
    · have hKv : K < v := not_le.mp hvK
      by_cases hvT : T < v
      · have hdis : truncatedDissipation c₁ c₂ cHat K v = c₁ * v - c₂ * Real.sqrt v - cHat - K := by
          rw [truncatedDissipation_def, ite_eq_left_iff.mpr (fun h ↦ absurd hvT h)]
        have hL_v : truncatedLyap K v = v - K := by
          rw [truncatedLyap_def, max_eq_left (sub_nonneg.mpr hKv.le)]
        rw [hdis, hL_v, truncatedLyap_def]
        by_cases hv'K : v' ≤ K
        · rw [max_eq_right (sub_nonpos.mpr hv'K)]
          have hrem : 0 ≤ (1 - c₁) * v + c₂ * Real.sqrt v + cHat := by
            have h1c : 0 < 1 - c₁ := sub_pos.mpr hc1_lt
            positivity
          linarith only [hrem]
        · have hKv' : K < v' := not_le.mp hv'K
          rw [max_eq_left (sub_nonneg.mpr hKv'.le)]
          linarith only [hω, hK_nn]
      · have hdis : truncatedDissipation c₁ c₂ cHat K v = 0 := by
          rw [truncatedDissipation_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hvT)]
        have hdrift_le : -c₁ * v + c₂ * Real.sqrt v + cHat ≤ 0 :=
          quadSqrt_drift_le_zero_of_ge_threshold hc1 hc2 hcH hKv.le
        have hv'_le : v' ≤ v := by linarith only [hω, hdrift_le]
        rw [hdis, sub_zero, truncatedLyap_def, truncatedLyap_def]
        exact max_le_max_right 0 (sub_le_sub_right hv'_le K)
  have hcont_L : Continuous fun x : ℝ ↦ truncatedLyap K x :=
    (continuous_id.sub continuous_const).max continuous_const
  have hcont_D : Continuous fun x : ℝ ↦ truncatedDissipation c₁ c₂ cHat K x :=
    continuous_truncatedDissipation hc1 hc2 (add_nonneg hcH hK_nn)
  have hsm_L : StronglyMeasurable[M.ℱ k] (fun ω ↦ truncatedLyap K (M.lyapProcess k ω)) :=
    hcont_L.comp_stronglyMeasurable (M.stronglyAdapted_lyapProcess k)
  have hsm_D :
      StronglyMeasurable[M.ℱ k] (fun ω ↦ truncatedDissipation c₁ c₂ cHat K (M.lyapProcess k ω)) :=
    hcont_D.comp_stronglyMeasurable (M.stronglyAdapted_lyapProcess k)
  have hint_L : ∀ j, Integrable (fun ω ↦ truncatedLyap K (M.lyapProcess j ω)) M.P := fun j ↦ by
    have hsm : StronglyMeasurable (fun ω ↦ truncatedLyap K (M.lyapProcess j ω)) :=
      (hcont_L.comp_stronglyMeasurable (M.stronglyAdapted_lyapProcess j)).mono (M.ℱ.le j)
    refine ((M.integrable_lyapProcess j).add (integrable_const K)).mono' hsm.aestronglyMeasurable
      (ae_of_all M.P fun ω ↦ ?_)
    have hV := M.lyapProcess_nonneg j ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [truncatedLyap_def]; exact le_max_right _ _),
      truncatedLyap_def]
    change max (M.lyapProcess j ω - K) 0 ≤ M.lyapProcess j ω + K
    exact max_le (by linarith only [hV, hK_nn]) (by linarith only [hV, hK_nn])
  have hint_D :
      Integrable (fun ω ↦ truncatedDissipation c₁ c₂ cHat K (M.lyapProcess k ω)) M.P := by
    have hsm : StronglyMeasurable (fun ω ↦ truncatedDissipation c₁ c₂ cHat K (M.lyapProcess k ω)) :=
      hsm_D.mono (M.ℱ.le k)
    refine ((M.integrable_lyapProcess k).const_mul c₁).mono' hsm.aestronglyMeasurable
      (ae_of_all M.P fun ω ↦ ?_)
    have hD_nn := truncatedDissipation_nonneg hc1 hc2 (add_nonneg hcH hK_nn) (M.lyapProcess k ω)
    rw [Real.norm_eq_abs, abs_of_nonneg hD_nn, truncatedDissipation_def]
    change (if T < M.lyapProcess k ω then
        c₁ * M.lyapProcess k ω - c₂ * Real.sqrt (M.lyapProcess k ω) - cHat - K else 0) ≤
      c₁ * M.lyapProcess k ω
    split_ifs
    · have hsqrt : 0 ≤ c₂ * Real.sqrt (M.lyapProcess k ω) := mul_nonneg hc2 (Real.sqrt_nonneg _)
      linarith only [hsqrt, hcH, hK_nn]
    · exact mul_nonneg hc1.le (M.lyapProcess_nonneg k ω)
  have hmono := condExp_mono (m := M.ℱ k) (hint_L (k + 1)) ((hint_L k).sub hint_D) hpt
  have hce := ae_of_all M.P (congrFun (condExp_of_stronglyMeasurable (M.ℱ.le k)
    (hsm_L.sub hsm_D) ((hint_L k).sub hint_D)))
  filter_upwards [hmono, hce] with ω h1 h2
  simp only [Pi.sub_apply] at h1 h2 ⊢
  linarith only [h1, h2]

/-- Unconditional non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` and `Bool` satisfying all
hypotheses of `noisefree_lyapProcess_exp_decay` with time-varying regressors `φ 0 ≠ φ 1` and
nonzero initial Lyapunov energy `0 < M.lyapProcess 0 ω`. -/
theorem exists_nondegenerate_noisefree_hotModel :
    ∃ M : HotStochasticModel 2 Bool,
      M.dMax = 0 ∧ M.σMaxSq = 0 ∧ M.θStar = M.θ₀ ∧
      M.φ 0 ≠ M.φ 1 ∧ (∀ ω, 0 < M.lyapProcess 0 ω) ∧
      (∀ k, ∫ ω, M.lyapProcess k ω ∂M.P ≤
        (1 - driftC1 M.params) ^ k * ∫ ω, M.lyapProcess 0 ω ∂M.P) := by
  let p : HotParams := ⟨1 / 2, 1 / 2, 1 / 32⟩
  have hp : p.IsAdmissible := by rw [HotParams.isAdmissible_iff]; norm_num [p]
  let φ : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k _ ↦
    if Even k then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 1 (1 : ℝ)
  let st : ℕ → Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.rec (fun _ ↦ (EuclideanSpace.single 0 (1 : ℝ), 0))
      (fun j rec ω ↦ (thetaNext p (φ j ω) 0 0 (rec ω).1 (rec ω).2 0,
        varthetaNext p (φ j ω) 0 0 (rec ω).1 (rec ω).2 0)) k
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  let M : HotStochasticModel 2 Bool :=
    { mΩ := ⊤
      P := μ
      prob := hμ
      ℱ := ℱ
      params := p
      params_admissible := hp
      θStar := 0
      θ₀ := 0
      φ := φ
      φ_adapted := fun _ ↦ stronglyMeasurable_const
      η := fun _ _ ↦ 0
      d := fun _ _ ↦ 0
      σSq := fun _ _ ↦ 0
      dMax := 0
      σMaxSq := 0
      η_memLp := fun _ ↦ MemLp.zero
      condExp_η := fun _ ↦ by simp
      condExp_η_sq := fun _ ↦ by
        have hzero : (fun _ : Bool ↦ ((0 : ℝ) ^ 2)) = 0 := by ext; norm_num
        rw [hzero]
        simp
        rfl
      abs_d_le := fun _ ↦ ae_of_all _ fun _ ↦ by norm_num
      σSq_le := fun _ ↦ ae_of_all _ fun _ ↦ le_rfl
      θ := fun k ω ↦ (st k ω).1
      ϑ := fun k ω ↦ (st k ω).2
      θ_init_L2 := MemLp.of_discrete
      ϑ_init_L2 := MemLp.of_discrete
      θ_adapted := fun k ↦ by
        let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
        have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
        exact (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
      ϑ_adapted := fun k ↦ by
        let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
        have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
        exact (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
      θ_succ := fun _ _ ↦ rfl
      ϑ_succ := fun _ _ ↦ rfl }
  refine ⟨M, rfl, rfl, rfl, ?_, ?_, (noisefree_lyapProcess_exp_decay M rfl rfl rfl).1⟩
  · intro h
    have h0 := congrArg (fun f ↦ (f true) 0) h
    simp [M, φ] at h0
  · intro ω
    rw [HotStochasticModel.lyapProcess_def, lyapV_def]
    have hθ0 : M.θ 0 ω = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl
    have hϑ0 : M.ϑ 0 ω = 0 := rfl
    have hθStar : M.θStar = 0 := rfl
    have hpγ : M.params.γ = 1 / 32 := rfl
    have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro h
      have h0 := congrArg (fun v ↦ v 0) h
      simp at h0
    have hnorm : 0 < ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := norm_pos_iff.mpr hne
    rw [hθ0, hϑ0, hθStar, hpγ]
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity

end NoiseFreeAndTruncated

end

end Papers.arxiv_2103_12868
