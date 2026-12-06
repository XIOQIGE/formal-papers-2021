module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Clairon, Adeline Samson, "Optimal
   control for parameter estimation in partially observed hypoelliptic stochastic differential
   equations", arXiv:2108.05775 (v1), https://arxiv.org/abs/2108.05775. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05775.LaggedContrast
public import Papers.arxiv_2108_05775.NeuronalDynamics

/-!
# Simulation Study: Uniform Grids, Monte Carlo Metrics, and Neuronal Benchmark Estimation

This module formalizes under standard Lean axioms Section 5 (`sec:Simulation`) of Quentin Clairon
and Adeline Samson, *Optimal control for parameter estimation in partially observed hypoelliptic
stochastic differential equations* (`arXiv:2108.05775v1`):
- the uniform simulation time grid $\Delta = T / (n - 1)$, $t_i = i \Delta$, and empirical Monte
  Carlo sample mean, bias, variance, and bias--variance MSE decomposition (`Section 5.1`);
- the $2$-step lagged noise gains ($G_{i+2:i+2} = 0$, $G_{i+1:i+2} = 0$,
  $G_{i:i+2} = \Delta^2 \sqrt{\Delta} c$), Assumption (H1) verification, moving-average collapse
  $X_{i:i+3} = \Delta^2 \sqrt{\Delta} c (u_i)_0$, covariance $\Sigma_{i:i+2} = \Delta^5 c^2 I_1$,
  Gaussian law, mutual independence, discrepancy witness against $\sqrt{\Delta} c$, and joint
  intended-domain verification on $(\nu, c) = (0.2, 0.15)$ of the monotone cyclic feedback model
  (`Section 5.2.1`);
- the $1$-step lagged observability
  $C A_{\varepsilon, \gamma} \Gamma_\sigma = (-\sigma / \varepsilon)$, covariance
  $\Sigma_{i:i+1} = (\Delta^3 \sigma^2 / \varepsilon^2) I_1$, Gaussian law, mutual
  independence, and joint intended-domain verification on $(\varepsilon, \gamma, \beta, \sigma) =
  (0.1, 1.5, 0.8, 0.3)$ of the hypoelliptic FitzHugh--Nagumo model (`Section 5.2.2`); and
- the $1$-step lagged observability, covariance
  $\Sigma_{i:i+1} = \frac{\Delta^3}{C_c^2} ((V_{i+1} - V_E)^2 \sigma_E^2 G_{E,i} +
  (V_{i+1} - V_I)^2 \sigma_I^2 G_{I,i}) I_1$ on $\{G_E > 0, G_I > 0\}$, Gaussian law, mutual
  independence, and joint intended-domain verification on the true parameters of the
  synaptic-conductance model (`Section 5.2.3`).

## Main declarations

- **Simulation grid and Monte Carlo metrics (`Section 5.1`)**:
  `uniformTimeStep`, `uniformTimeGrid`, `uniformTimeStep_pos`, `uniformTimeGrid_zero`,
  `uniformTimeGrid_last`, `uniformTimeGrid_succ_sub`, `mcSampleMean`, `mcEmpiricalBias`,
  `mcSampleVariance`, `mcMeanSquaredError`, `mcSampleVariance_nonneg`,
  `mcMeanSquaredError_eq_mcSampleVariance_add_mcEmpiricalBias_sq`.
- **Monotone cyclic feedback estimation (`Section 5.2.1`)**:
  `laggedNoiseGain_cyclic_two_two`, `laggedNoiseGain_cyclic_two_one`,
  `laggedNoiseGain_cyclic_two_zero`, `laggedNoiseGain_cyclic_two_zero_ne_sqrt_mul`,
  `laggedObsDiffMat_cyclic_two`, `satisfiesAssumptionH1Step_cyclic`,
  `satisfiesAssumptionH1OnHorizon_cyclic`, `laggedInnovation_cyclic_two_eq_noise`,
  `laggedCovMat_cyclic_two`, `posDef_laggedCovMat_cyclic_two`,
  `hasLaw_laggedInnovation_cyclic_two`, `iIndepFun_laggedInnovation_cyclic_two`,
  `cyclicWeightGrid`, `cyclicTrueNu`, `cyclicTrueC`, `cyclicInitState`,
  `cyclic_intendedDomain_joint_satisfaction`.
- **FitzHugh--Nagumo estimation (`Section 5.2.2`)**:
  `laggedObsDiffMat_fhn_one`, `satisfiesAssumptionH1Step_fhn`,
  `satisfiesAssumptionH1OnHorizon_fhn`, `laggedCovMat_fhn_one`, `posDef_laggedCovMat_fhn_one`,
  `hasLaw_laggedInnovation_fhn_one`, `iIndepFun_laggedInnovation_fhn_one`,
  `hasLaw_laggedInnovation_fhn_eulerMaruyama`, `iIndepFun_laggedInnovation_fhn_eulerMaruyama`,
  `fhnWeightGrid`, `fhnTrueEps`, `fhnTrueGamma`, `fhnTrueBeta`, `fhnTrueSigma`, `fhnInitState`,
  `fhn_intendedDomain_joint_satisfaction`.
- **Synaptic-conductance estimation (`Section 5.2.3`)**:
  `laggedObsDiffMat_synaptic_one`, `satisfiesAssumptionH1Step_synaptic`,
  `satisfiesAssumptionH1OnHorizon_synaptic`, `laggedCovMat_synaptic_one`,
  `posDef_laggedCovMat_synaptic_one`, `hasLaw_laggedInnovation_synaptic_one`,
  `iIndepFun_laggedInnovation_synaptic_one`, `synapticBenchmarkParams`, `synapticInitState`,
  `synapticInitState_mem_positiveConductanceSet`, `synapticWeightGrid`,
  `synaptic_intendedDomain_joint_satisfaction`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 5, lines 643–877):
- Section 5.1 (`Manuscript.tex`, lines 646–659): `uniformTimeStep`, `uniformTimeGrid`,
  `mcSampleMean`, `mcEmpiricalBias`, `mcSampleVariance`, `mcMeanSquaredError`,
  `mcMeanSquaredError_eq_mcSampleVariance_add_mcEmpiricalBias_sq`.
- Section 5.2.1 (`Manuscript.tex`, lines 665–734):
  `laggedNoiseGain_cyclic_two_two`, `laggedNoiseGain_cyclic_two_one`,
  `laggedNoiseGain_cyclic_two_zero`, `satisfiesAssumptionH1OnHorizon_cyclic`,
  `laggedInnovation_cyclic_two_eq_noise`, `laggedCovMat_cyclic_two`,
  `hasLaw_laggedInnovation_cyclic_two`, `iIndepFun_laggedInnovation_cyclic_two`,
  `cyclicWeightGrid`, `cyclic_intendedDomain_joint_satisfaction`.
- Section 5.2.2 (`Manuscript.tex`, lines 736–816):
  `laggedObsDiffMat_fhn_one`, `satisfiesAssumptionH1OnHorizon_fhn`, `laggedCovMat_fhn_one`,
  `hasLaw_laggedInnovation_fhn_one`, `iIndepFun_laggedInnovation_fhn_one`,
  `hasLaw_laggedInnovation_fhn_eulerMaruyama`, `iIndepFun_laggedInnovation_fhn_eulerMaruyama`,
  `fhnWeightGrid`, `fhn_intendedDomain_joint_satisfaction`.
- Section 5.2.3 (`Manuscript.tex`, lines 817–877):
  `laggedObsDiffMat_synaptic_one`, `satisfiesAssumptionH1OnHorizon_synaptic`,
  `laggedCovMat_synaptic_one`, `hasLaw_laggedInnovation_synaptic_one`,
  `iIndepFun_laggedInnovation_synaptic_one`, `synapticBenchmarkParams`, `synapticInitState`,
  `synapticWeightGrid`, `synaptic_intendedDomain_joint_satisfaction`.
- Note on lag index convention: under $C \Gamma_\sigma = 0$, Sections 2.3, 3.2.2, and 5.2 use the
  estimation lag $m_B = 1 + \max_l m_l$ ($m_B = 2$ for cyclic with $(m_0, m_1) = (1, 0)$, and
  $m_B = 1$ for FitzHugh--Nagumo and synaptic conductance with $m_0 = 0$), shifted by $+1$ relative
  to `maxConnexityDelay` ($\max_l m_l$) in Section 2.3 (`Manuscript.tex`, line 297).

## Formalization Notes

In `arXiv:2108.05775v1`, Section 5.2.1 (`Manuscript.tex`, lines 694–697) writes
$G_{i:i+m_B} = \sqrt{\Delta} c$ for $m_B = 2$ and states that $X_{i:i+m_B}$ depends only on
$u_i$. Because $\mathbf{A} = I_3 + \Delta A_\nu$, the actual leading noise gain is
$G_{i:i+2} = \Delta^2 \sqrt{\Delta} c$ (`laggedNoiseGain_cyclic_two_zero`), giving innovation
$X_{i:i+3} = \Delta^2 \sqrt{\Delta} c (u_i)_0$ (`laggedInnovation_cyclic_two_eq_noise`) and
variance $\Sigma_{i:i+2} = \Delta^5 c^2 I_1$ (`laggedCovMat_cyclic_two`).
`laggedNoiseGain_cyclic_two_zero_ne_sqrt_mul` and
`laggedNoiseGain_cyclic_two_zero_ne_sqrt_mul_benchmark` witness that
$G_{i:i+2} \neq \sqrt{\Delta} c$ whenever $\Delta > 0$, $\Delta \neq 1$, and $c \neq 0$,
including every Table 1 cyclic benchmark horizon $(T, n)$. The line 687 Lie bracket display
$L_2 = (c, 0, \nu c^2)^T$ is documented in `Papers.arxiv_2108_05775.NeuronalDynamics`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_05775

section PrivateHelpers

private lemma surjective_fin_one_toEuclideanLin_of_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin 1) κ ℝ) (j : κ) (h : M 0 j ≠ 0) :
    Function.Surjective M.toEuclideanLin := by
  intro y
  refine ⟨(y.ofLp 0 / M 0 j) • EuclideanSpace.single j 1, ?_⟩
  ext i; fin_cases i
  simp [Matrix.toLpLin_apply, div_mul_cancel₀ _ h]

end PrivateHelpers

/-! ### Section 5.1: Uniform Simulation Grid and Monte Carlo Summary Statistics -/

section SimulationDesign

/-- Uniform step size $\Delta = T / (n - 1)$ for $n$ observation points on $[0, T]$. -/
@[expose] noncomputable def uniformTimeStep (T : ℝ) (n : ℕ) : ℝ := T / ((n : ℝ) - 1)

/-- Definitional formula for `uniformTimeStep`. -/
theorem uniformTimeStep_def (T : ℝ) (n : ℕ) :
    uniformTimeStep T n = T / ((n : ℝ) - 1) := rfl

/-- Uniform simulation grid $t_i = i \cdot \frac{T}{n - 1}$. -/
@[expose] noncomputable def uniformTimeGrid (T : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) * uniformTimeStep T n

/-- Definitional formula for `uniformTimeGrid`. -/
theorem uniformTimeGrid_def (T : ℝ) (n : ℕ) (i : ℕ) :
    uniformTimeGrid T n i = (i : ℝ) * uniformTimeStep T n := rfl

/-- Initial grid time $t_0 = 0$. -/
@[simp, grind =] theorem uniformTimeGrid_zero (T : ℝ) (n : ℕ) :
    uniformTimeGrid T n 0 = 0 := by simp [uniformTimeGrid]

/-- Strict positivity of `uniformTimeStep T n` whenever $0 < T$ and $2 \le n$. -/
theorem uniformTimeStep_pos {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) :
    0 < uniformTimeStep T n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [uniformTimeStep_def]; exact div_pos hT (by linarith)

/-- Terminal grid time $t_{n - 1} = T$ whenever $2 \le n$. -/
theorem uniformTimeGrid_last (T : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    uniformTimeGrid T n (n - 1) = T := by
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub : ((n : ℝ) - 1) ≠ 0 := by linarith
  rw [uniformTimeGrid_def, uniformTimeStep_def, Nat.cast_sub hn1, Nat.cast_one]
  exact mul_div_cancel₀ T hsub

/-- Constant grid increment $t_{i+1} - t_i = \Delta$. -/
theorem uniformTimeGrid_succ_sub (T : ℝ) (n i : ℕ) :
    uniformTimeGrid T n (i + 1) - uniformTimeGrid T n i = uniformTimeStep T n := by
  simp only [uniformTimeGrid_def, Nat.cast_add, Nat.cast_one]; ring

/-- Empirical Monte Carlo sample mean $\frac{1}{N_{\mathrm{MC}}} \sum_{k=1}^{N_{\mathrm{MC}}}
\hat{\theta}^{(k)}$ across $N$ trials. -/
@[expose] noncomputable def mcSampleMean (N : ℕ) (est : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, est k) / (N : ℝ)

/-- Definitional formula for `mcSampleMean`. -/
theorem mcSampleMean_def (N : ℕ) (est : Fin N → ℝ) :
    mcSampleMean N est = (∑ k : Fin N, est k) / (N : ℝ) := rfl

/-- Empirical Monte Carlo bias $\bar{\theta}_{N} - \theta^{\star}$. -/
@[expose] noncomputable def mcEmpiricalBias (N : ℕ) (est : Fin N → ℝ) (θ_true : ℝ) : ℝ :=
  mcSampleMean N est - θ_true

/-- Definitional formula for `mcEmpiricalBias`. -/
theorem mcEmpiricalBias_def (N : ℕ) (est : Fin N → ℝ) (θ_true : ℝ) :
    mcEmpiricalBias N est θ_true = mcSampleMean N est - θ_true := rfl

/-- Empirical Monte Carlo variance
$\frac{1}{N_{\mathrm{MC}}} \sum_{k=1}^{N_{\mathrm{MC}}} (\hat{\theta}^{(k)} - \bar{\theta}_N)^2$. -/
@[expose] noncomputable def mcSampleVariance (N : ℕ) (est : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, (est k - mcSampleMean N est) ^ 2) / (N : ℝ)

/-- Definitional formula for `mcSampleVariance`. -/
theorem mcSampleVariance_def (N : ℕ) (est : Fin N → ℝ) :
    mcSampleVariance N est = (∑ k : Fin N, (est k - mcSampleMean N est) ^ 2) / (N : ℝ) := rfl

/-- Empirical Monte Carlo mean squared error
$\frac{1}{N_{\mathrm{MC}}} \sum_{k=1}^{N_{\mathrm{MC}}} (\hat{\theta}^{(k)} - \theta^{\star})^2$. -/
@[expose] noncomputable def mcMeanSquaredError (N : ℕ) (est : Fin N → ℝ) (θ_true : ℝ) : ℝ :=
  (∑ k : Fin N, (est k - θ_true) ^ 2) / (N : ℝ)

/-- Definitional formula for `mcMeanSquaredError`. -/
theorem mcMeanSquaredError_def (N : ℕ) (est : Fin N → ℝ) (θ_true : ℝ) :
    mcMeanSquaredError N est θ_true = (∑ k : Fin N, (est k - θ_true) ^ 2) / (N : ℝ) := rfl

/-- Nonnegativity of `mcSampleVariance`. -/
theorem mcSampleVariance_nonneg (N : ℕ) (est : Fin N → ℝ) :
    0 ≤ mcSampleVariance N est :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- Nonnegativity of `mcMeanSquaredError`. -/
theorem mcMeanSquaredError_nonneg (N : ℕ) (est : Fin N → ℝ) (θ_true : ℝ) :
    0 ≤ mcMeanSquaredError N est θ_true :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- Constant Monte Carlo estimates have zero empirical bias when $0 < N$. -/
theorem mcEmpiricalBias_const {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    mcEmpiricalBias N (fun _ ↦ θ) θ = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [mcEmpiricalBias_def, mcSampleMean_def, mul_div_cancel_left₀ _ hN']

/-- Constant Monte Carlo estimates have zero empirical variance when $0 < N$. -/
theorem mcSampleVariance_const {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    mcSampleVariance N (fun _ ↦ θ) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [mcSampleVariance_def, mcSampleMean_def, mul_div_cancel_left₀ _ hN']

/-- Exact Monte Carlo bias--variance decomposition
$\mathrm{MSE} = \mathrm{Var} + \mathrm{Bias}^2$ for any $N > 0$. -/
theorem mcMeanSquaredError_eq_mcSampleVariance_add_mcEmpiricalBias_sq {N : ℕ} (hN : 0 < N)
    (est : Fin N → ℝ) (θ_true : ℝ) :
    mcMeanSquaredError N est θ_true =
      mcSampleVariance N est + (mcEmpiricalBias N est θ_true) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let μ := mcSampleMean N est
  have hsum_zero : ∑ k : Fin N, (est k - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hμ : (N : ℝ) * μ = ∑ k : Fin N, est k := mul_div_cancel₀ _ hN'
    linarith
  have hsum_sq :
      ∑ k : Fin N, (est k - θ_true) ^ 2 =
        (∑ k : Fin N, (est k - μ) ^ 2) + (N : ℝ) * (μ - θ_true) ^ 2 := by
    have hpt : ∀ k : Fin N,
        (est k - θ_true) ^ 2 =
          (est k - μ) ^ 2 + 2 * (μ - θ_true) * (est k - μ) + (μ - θ_true) ^ 2 := fun k ↦ by
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mcMeanSquaredError_def, mcSampleVariance_def, mcEmpiricalBias_def, hsum_sq, add_div,
    mul_div_cancel_left₀ _ hN']

end SimulationDesign

/-! ### Section 5.2.1: Monotone Cyclic Feedback Estimation -/

section CyclicBenchmarkEstimation

/-- Candidate regularization weights $W = \{10^{15}, 10^{20}, 10^{25}, 10^{30}\}$ for the monotone
cyclic feedback benchmark (`Section 5.2.1`). -/
noncomputable def cyclicWeightGrid : Finset ℝ :=
  {(10 : ℝ) ^ (15 : ℕ), (10 : ℝ) ^ (20 : ℕ), (10 : ℝ) ^ (25 : ℕ), (10 : ℝ) ^ (30 : ℕ)}

/-- True drift parameter $\nu = 0.2$ in the monotone cyclic feedback simulation study. -/
noncomputable def cyclicTrueNu : ℝ := 0.2

/-- True diffusion parameter $c = 0.15$ in the monotone cyclic feedback simulation study. -/
noncomputable def cyclicTrueC : ℝ := 0.15

/-- Known initial state $(X_1(0), X_2(0), X_3(0)) = (0, 0, 0)$ in the cyclic benchmark. -/
noncomputable def cyclicInitState : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := 0

/-- Every candidate weight in `cyclicWeightGrid` is strictly positive. -/
theorem cyclicWeightGrid_pos {w : ℝ} (hw : w ∈ cyclicWeightGrid) : 0 < w := by
  simp only [cyclicWeightGrid, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> positivity

/-- Vanishing lag-$2$ noise gain $G_{i+2:i+2} = 0$ for the monotone cyclic feedback model. -/
theorem laggedNoiseGain_cyclic_two_two (Δ ν c : ℝ) (i : ℕ) :
    laggedNoiseGain Δ cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (fun _ ↦ splitDiffusionMat (cyclicDiffB c) 0 0) i 2 2 = 0 := by
  rw [laggedNoiseGain_self, cyclicObsMat_mul_splitDiffusionMat, smul_zero]

/-- Vanishing lag-$1$ noise gain $G_{i+1:i+2} = 0$ for the monotone cyclic feedback model. -/
theorem laggedNoiseGain_cyclic_two_one (Δ ν c : ℝ) (i : ℕ) :
    laggedNoiseGain Δ cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (fun _ ↦ splitDiffusionMat (cyclicDiffB c) 0 0) i 2 1 = 0 := by
  ext a b; fin_cases a; fin_cases b
  rw [laggedNoiseGain_def, show 2 - 1 = 1 by rfl, show i + 1 + 1 = i + 2 by omega,
    seqLeftProd_one, discreteTransMat_apply]
  simp [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Explicit $1 \times 1$ observability matrix
`laggedObsDiffMat ... i 2 = (Δ ^ 2 * c)` at lag $m_B = 2$ for the cyclic feedback model. -/
theorem laggedObsDiffMat_cyclic_two (Δ ν c : ℝ) (i : ℕ) :
    laggedObsDiffMat cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (splitDiffusionMat (cyclicDiffB c) 0 0) i 2 =
      Matrix.of fun _ _ ↦ Δ ^ 2 * c := by
  ext a b; fin_cases a; fin_cases b
  rw [laggedObsDiffMat_def, seqLeftProd_succ, seqLeftProd_one, discreteTransMat_apply]
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.sum_univ_one, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    cyclicObsMat_inl, cyclicObsMat_inr, cyclicLinearA_inl_inl, cyclicLinearA_inl_inr,
    cyclicLinearA_inr_inl, cyclicLinearA_inr_inr, splitDiffusionMat_inl, splitDiffusionMat_inr,
    cyclicDiffB_apply, Fin.zero_eta, Fin.isValue, Sum.inl.injEq, one_ne_zero, zero_ne_one,
    reduceCtorEq, ↓reduceIte]
  ring

/-- Leading lag-$0$ noise gain $G_{i:i+2} = \Delta^2 \sqrt{\Delta} \, c \cdot I_1$ for the monotone
cyclic feedback model (`mB = 2`). -/
theorem laggedNoiseGain_cyclic_two_zero (Δ ν c : ℝ) (i : ℕ) :
    laggedNoiseGain Δ cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (fun _ ↦ splitDiffusionMat (cyclicDiffB c) 0 0) i 2 0 =
      Matrix.of fun _ _ ↦ Δ ^ 2 * Real.sqrt Δ * c := by
  rw [laggedNoiseGain_zero, laggedObsDiffMat_cyclic_two]
  ext a b; fin_cases a; fin_cases b; simp; ring

/-- Discrepancy witness for Section 5.2.1 (`Manuscript.tex`, line 695): whenever $\Delta > 0$,
$\Delta \neq 1$, and $c \neq 0$, the exact $2$-step cyclic leading noise gain
`laggedNoiseGain ... i 2 0` ($\Delta^2 \sqrt{\Delta} c \cdot I_1$) differs from the displayed
value $\sqrt{\Delta} c \cdot I_1$. -/
theorem laggedNoiseGain_cyclic_two_zero_ne_sqrt_mul {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≠ 1) (ν : ℝ)
    {c : ℝ} (hc : c ≠ 0) (i : ℕ) :
    laggedNoiseGain Δ cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (fun _ ↦ splitDiffusionMat (cyclicDiffB c) 0 0) i 2 0 ≠
      Matrix.of fun _ _ ↦ Real.sqrt Δ * c := by
  rw [laggedNoiseGain_cyclic_two_zero]
  intro heq
  have hval := congr_fun (congr_fun heq 0) 0
  simp only [Matrix.of_apply] at hval
  have hsq : Δ ^ 2 = 1 := by
    have hpos : Real.sqrt Δ * c ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hΔ).ne' hc
    exact mul_right_cancel₀ hpos (by linear_combination hval)
  have : Δ = 1 := by nlinarith
  exact hΔ1 this

/-- Concrete Table 1 benchmark discrepancy witness: on every cyclic benchmark horizon
$(T, n) \in \{(10, 10^3), (100, 10^3), (10, 10^4)\}$ and true diffusion parameter $c = 0.15$,
`laggedNoiseGain ... i 2 0` differs from $\sqrt{\Delta} c \cdot I_1$. -/
theorem laggedNoiseGain_cyclic_two_zero_ne_sqrt_mul_benchmark {T : ℝ} {n : ℕ}
    (hGrid : (T, n) ∈ ({(10, 10 ^ 3), (100, 10 ^ 3), (10, 10 ^ 4)} : Finset (ℝ × ℕ)))
    (i : ℕ) :
    let Δ := uniformTimeStep T n
    laggedNoiseGain Δ cyclicObsMat
        (fun _ ↦ discreteTransMat Δ (cyclicLinearA cyclicTrueNu))
        (fun _ ↦ splitDiffusionMat (cyclicDiffB cyclicTrueC) 0 0) i 2 0 ≠
      Matrix.of fun _ _ ↦ Real.sqrt Δ * cyclicTrueC := by
  have hΔ : 0 < uniformTimeStep T n ∧ uniformTimeStep T n ≠ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hGrid
    rcases hGrid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [uniformTimeStep_def]
  exact laggedNoiseGain_cyclic_two_zero_ne_sqrt_mul hΔ.1 hΔ.2 cyclicTrueNu
    (by norm_num [cyclicTrueC]) i

/-- Stepwise Assumption (H1) at lag $m_B = 2$ for the monotone cyclic feedback model whenever
$\Delta \neq 0$ and $c \neq 0$. -/
theorem satisfiesAssumptionH1Step_cyclic {Δ : ℝ} (hΔ : Δ ≠ 0) (ν : ℝ) {c : ℝ} (hc : c ≠ 0)
    (i : ℕ) :
    SatisfiesAssumptionH1Step cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (splitDiffusionMat (cyclicDiffB c) 0 0) i 2 := by
  rw [satisfiesAssumptionH1Step_iff, laggedObsDiffMat_cyclic_two]
  exact surjective_fin_one_toEuclideanLin_of_ne_zero _ 0 (mul_ne_zero (pow_ne_zero 2 hΔ) hc)

/-- Horizon-wide Assumption (H1) at lag $m_B = 2$ for the monotone cyclic feedback model whenever
$\Delta \neq 0$ and $c \neq 0$. -/
theorem satisfiesAssumptionH1OnHorizon_cyclic {Δ : ℝ} (hΔ : Δ ≠ 0) (ν : ℝ) {c : ℝ} (hc : c ≠ 0)
    (t : ℕ → ℝ) (n : ℕ) :
    SatisfiesAssumptionH1OnHorizon Δ cyclicObsMat (fun _ _ ↦ cyclicLinearA ν)
      (fun z τ ↦ splitDiffusionMat (cyclicDiffB c) z τ) t n 2 := by
  intro z i _ _
  have hΓ : (fun z τ ↦ splitDiffusionMat (cyclicDiffB c) z τ) (z i) (t i) =
      splitDiffusionMat (cyclicDiffB c) 0 0 := by ext a b; rfl
  rw [hΓ]
  exact satisfiesAssumptionH1Step_cyclic hΔ ν hc i

/-- Single-shock collapse of the $2$-step cyclic innovation: $X_{i:i+3}$ depends solely on $u_i$
via $(X_{i:i+3})_0 = \Delta^2 \sqrt{\Delta} c \, (u_i)_0$. -/
theorem laggedInnovation_cyclic_two_eq_noise (Δ ν c : ℝ)
    {Y : ℕ → EuclideanSpace ℝ (Fin 1)} {Z : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)}
    {u : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hStep : ∀ k, Z (k + 1) =
      (discreteTransMat Δ (cyclicLinearA ν)).toEuclideanLin (Z k) + Δ • (0 : _) +
        Real.sqrt Δ • (splitDiffusionMat (cyclicDiffB c) 0 0).toEuclideanLin (u k))
    {i : ℕ} (hY : Y (i + 3) = cyclicObsMat.toEuclideanLin (Z (i + 3))) :
    laggedInnovation Δ cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (fun _ ↦ 0) Y Z i 2 =
      WithLp.toLp 2 ![Δ ^ 2 * Real.sqrt Δ * c * (u i).ofLp 0] := by
  rw [laggedInnovation_eq_sum_noise hStep hY, sum_laggedNoiseGain_eq_zero_term_of_Ico_eq_zero u]
  · ext a; fin_cases a
    rw [laggedNoiseGain_cyclic_two_zero]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  · intro r hr; rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
    interval_cases r
    · exact laggedNoiseGain_cyclic_two_one Δ ν c i
    · exact laggedNoiseGain_cyclic_two_two Δ ν c i

/-- Exact $1 \times 1$ lagged covariance $\Sigma_{i:i+2} = (\Delta^5 c^2) \cdot I_1$ at $m_B = 2$
for the monotone cyclic feedback model when $0 \le \Delta$. -/
theorem laggedCovMat_cyclic_two {Δ : ℝ} (hΔ : 0 ≤ Δ) (ν c : ℝ) (i : ℕ) :
    laggedCovMat Δ cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (fun _ ↦ splitDiffusionMat (cyclicDiffB c) 0 0) i 2 =
      Matrix.of fun _ _ ↦ Δ ^ 5 * c ^ 2 := by
  ext a b; fin_cases a; fin_cases b
  rw [laggedCovMat_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    laggedNoiseGain_cyclic_two_zero, laggedNoiseGain_cyclic_two_one,
    laggedNoiseGain_cyclic_two_two]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, add_zero, Matrix.add_apply,
    Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply]
  calc
    (Δ ^ 2 * Real.sqrt Δ * c) * (Δ ^ 2 * Real.sqrt Δ * c)
        = Δ ^ 4 * c ^ 2 * (Real.sqrt Δ * Real.sqrt Δ) := by ring
    _ = Δ ^ 4 * c ^ 2 * Δ := by rw [Real.mul_self_sqrt hΔ]
    _ = Δ ^ 5 * c ^ 2 := by ring

/-- Strict positive definiteness of $\Sigma_{i:i+2}$ for the cyclic model when $\Delta > 0$ and
$c \neq 0$. -/
theorem posDef_laggedCovMat_cyclic_two {Δ : ℝ} (hΔ : 0 < Δ) (ν : ℝ) {c : ℝ} (hc : c ≠ 0) (i : ℕ) :
    (laggedCovMat Δ cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (fun _ ↦ splitDiffusionMat (cyclicDiffB c) 0 0) i 2).PosDef :=
  posDef_laggedCovMat hΔ (satisfiesAssumptionH1Step_cyclic hΔ.ne' ν hc i)

/-- Marginal Gaussian law $X_{i:i+3} \sim \mathcal{N}(0, (\Delta^5 c^2) I_1)$ for the cyclic
feedback model when $0 \le \Delta$. -/
theorem hasLaw_laggedInnovation_cyclic_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (ν c : ℝ)
    {Y : Ω → ℕ → EuclideanSpace ℝ (Fin 1)} {Z : Ω → ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)}
    {i : ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (discreteTransMat Δ (cyclicLinearA ν)).toEuclideanLin (Z ω k) + Δ • (0 : _) +
        Real.sqrt Δ • (splitDiffusionMat (cyclicDiffB c) 0 0).toEuclideanLin (u k ω))
    (hY : ∀ ω, Y ω (i + 3) = cyclicObsMat.toEuclideanLin (Z ω (i + 3))) :
    HasLaw (fun ω ↦ laggedInnovation Δ cyclicObsMat
        (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν)) (fun _ ↦ 0) (Y ω) (Z ω) i 2)
      (multivariateGaussian 0 (Matrix.of fun _ _ ↦ Δ ^ 5 * c ^ 2)) P := by
  have hlaw := hasLaw_laggedInnovation hu_indep hu_law hStep
    (by simpa only [show i + 2 + 1 = i + 3 by omega] using hY)
  rwa [laggedCovMat_cyclic_two hΔ ν c i] at hlaw

/-- Mutual independence (`ProbabilityTheory.iIndepFun`) of the $2$-step lagged innovations
$(X_{i:i+3})_{i \in s}$ across any finite index set $s \subseteq \mathbb{N}$ for the monotone
cyclic feedback model. -/
theorem iIndepFun_laggedInnovation_cyclic_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} (hu_indep : iIndepFun u P)
    (Δ ν c : ℝ)
    {Y : Ω → ℕ → EuclideanSpace ℝ (Fin 1)} {Z : Ω → ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)}
    {s : Finset ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (discreteTransMat Δ (cyclicLinearA ν)).toEuclideanLin (Z ω k) + Δ • (0 : _) +
        Real.sqrt Δ • (splitDiffusionMat (cyclicDiffB c) 0 0).toEuclideanLin (u k ω))
    (hY : ∀ i ∈ s, ∀ ω, Y ω (i + 3) = cyclicObsMat.toEuclideanLin (Z ω (i + 3))) :
    iIndepFun (fun (i : s) ω ↦ laggedInnovation Δ cyclicObsMat
      (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν)) (fun _ ↦ 0) (Y ω) (Z ω) i.1 2) P := by
  refine iIndepFun_laggedInnovation_of_singleStepSupport hu_indep hStep
    (fun i hi ω ↦ by simpa only [show i + 2 + 1 = i + 3 by omega] using hY i hi ω) ?_
  intro i _ r hr; rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
  interval_cases r
  · exact laggedNoiseGain_cyclic_two_one Δ ν c i
  · exact laggedNoiseGain_cyclic_two_two Δ ν c i

/-- **Joint intended-domain satisfaction for the monotone cyclic feedback benchmark**
(`Section 5.2.1`): on the paper's true parameters $(\nu, c) = (0.2, 0.15)$, initial state
$(0, 0, 0)$, candidate weight grid $W = \{10^{15}, 10^{20}, 10^{25}, 10^{30}\}$, and every
tested horizon $(T, n) \in \{(10, 10^3), (100, 10^3), (10, 10^4)\}$, the uniform step
$\Delta = T / (n - 1)$ is strictly positive, the continuous SDE is weak-Hörmander hypoelliptic
with Jacobian dichotomy and unique minimal connexity delays $(m_0, m_1) = (1, 0)$ (so
$\max_l m_l = 1$ and the $C\Gamma_\sigma = 0$ estimation lag is $m_B = 1 + \max_l m_l = 2$),
Assumption (H1) holds across the horizon with positive-definite lagged covariance $\Sigma_{i:i+2}$,
and the initial Riccati matrix $E_0(w)$ is positive definite for every $w \in W$. -/
theorem cyclic_intendedDomain_joint_satisfaction {T : ℝ} {n : ℕ}
    (hGrid : (T, n) ∈ ({(10, 10 ^ 3), (100, 10 ^ 3), (10, 10 ^ 4)} : Finset (ℝ × ℕ)))
    (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) (i : ℕ) :
    let Δ := uniformTimeStep T n
    0 < Δ ∧
    IsHypoellipticSplitSDE (cyclicDrift cyclicTrueNu) (cyclicDiffB cyclicTrueC) z t ∧
    HasJacobianDichotomyOn (cyclicSmoothDrift cyclicTrueNu) t univ ∧
    IsUniqueMinimalConnexitySeq (cyclicSmoothDrift cyclicTrueNu) z t 0 [1] ∧
    IsUniqueMinimalConnexitySeq (cyclicSmoothDrift cyclicTrueNu) z t 1 [] ∧
    SatisfiesAssumptionH1OnHorizon Δ cyclicObsMat (fun _ _ ↦ cyclicLinearA cyclicTrueNu)
      (fun x τ ↦ splitDiffusionMat (cyclicDiffB cyclicTrueC) x τ)
      (uniformTimeGrid T n) n 2 ∧
    (laggedCovMat Δ cyclicObsMat (fun _ ↦ discreteTransMat Δ (cyclicLinearA cyclicTrueNu))
      (fun _ ↦ splitDiffusionMat (cyclicDiffB cyclicTrueC) 0 0) i 2).PosDef ∧
    ∀ w ∈ (cyclicWeightGrid : Set ℝ),
      (riccatiMatE w Δ (fun _ ↦ discreteTransMat Δ (cyclicLinearA cyclicTrueNu))
        (fun _ ↦ splitDiffusionMat (cyclicDiffB cyclicTrueC) 0 0) cyclicObsMat n 0).PosDef := by
  have hTn : 0 < T ∧ 2 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hGrid
    rcases hGrid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hΔ : 0 < uniformTimeStep T n := uniformTimeStep_pos hTn.1 hTn.2
  have hc : cyclicTrueC ≠ 0 := by norm_num [cyclicTrueC]
  exact ⟨hΔ,
    isHypoellipticSplitSDE_cyclic cyclicTrueNu hc z t,
    hasJacobianDichotomyOn_cyclic cyclicTrueNu t,
    isUniqueMinimalConnexitySeq_cyclic_zero cyclicTrueNu z t,
    isUniqueMinimalConnexitySeq_cyclic_one cyclicTrueNu z t,
    satisfiesAssumptionH1OnHorizon_cyclic hΔ.ne' cyclicTrueNu hc (uniformTimeGrid T n) n,
    posDef_laggedCovMat_cyclic_two hΔ cyclicTrueNu hc i,
    fun w hw ↦ posDef_riccatiMatE_zero_cyclic (cyclicWeightGrid_pos hw) hΔ cyclicTrueNu cyclicTrueC
      hTn.2⟩

end CyclicBenchmarkEstimation

/-! ### Section 5.2.2: Hypoelliptic FitzHugh--Nagumo Estimation -/

section FitzHughNagumoBenchmarkEstimation

/-- Candidate regularization weights $W = \{10^{16}, 10^{18}, 10^{20}, 10^{25}\}$ for the
hypoelliptic FitzHugh--Nagumo benchmark (`Section 5.2.2`). -/
noncomputable def fhnWeightGrid : Finset ℝ :=
  {(10 : ℝ) ^ (16 : ℕ), (10 : ℝ) ^ (18 : ℕ), (10 : ℝ) ^ (20 : ℕ), (10 : ℝ) ^ (25 : ℕ)}

/-- True timescale parameter $\varepsilon = 0.1$ in the FitzHugh--Nagumo simulation study. -/
noncomputable def fhnTrueEps : ℝ := 0.1

/-- True recovery coupling $\gamma = 1.5$ in the FitzHugh--Nagumo simulation study. -/
noncomputable def fhnTrueGamma : ℝ := 1.5

/-- True recovery offset $\beta = 0.8$ in the FitzHugh--Nagumo simulation study. -/
noncomputable def fhnTrueBeta : ℝ := 0.8

/-- True diffusion amplitude $\sigma = 0.3$ in the FitzHugh--Nagumo simulation study. -/
noncomputable def fhnTrueSigma : ℝ := 0.3

/-- True initial state $(V_0, U_0) = (0, 0)$ in the FitzHugh--Nagumo simulation study. -/
noncomputable def fhnInitState : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0

/-- Every candidate weight in `fhnWeightGrid` is strictly positive. -/
theorem fhnWeightGrid_pos {w : ℝ} (hw : w ∈ fhnWeightGrid) : 0 < w := by
  simp only [fhnWeightGrid, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> positivity

/-- Explicit $1 \times 1$ lagged observability matrix
`laggedObsDiffMat ... i 1 = (-Δ * σ / ε)` for the FitzHugh--Nagumo model at $m_B = 1$. -/
theorem laggedObsDiffMat_fhn_one (Δ ε γ σ : ℝ) (t : ℕ → ℝ)
    (Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (i : ℕ) :
    laggedObsDiffMat fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
      (splitDiffusionMat (fhnDiffB σ) (Z i) (t i)) i 1 =
      Matrix.of fun _ _ ↦ -Δ * σ / ε := by
  rw [laggedObsDiffMat_one_of_mul_eq_zero (pseudoLinearTransMat_def Δ (fhnPseudoLinearA ε γ) t Z _)
    (fhnObsMat_mul_splitDiffusionMat σ (Z i) (t i)),
    fhnObsMat_mul_pseudoLinearA_mul_splitDiffusionMat]
  ext a b; fin_cases a; fin_cases b; simp; ring

/-- Stepwise Assumption (H1) at lag $m_B = 1$ for FitzHugh--Nagumo whenever $\Delta \neq 0$,
$\varepsilon \neq 0$, and $\sigma \neq 0$. -/
theorem satisfiesAssumptionH1Step_fhn {Δ : ℝ} (hΔ : Δ ≠ 0) {ε : ℝ} (hε : ε ≠ 0) (γ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (t : ℕ → ℝ) (Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (i : ℕ) :
    SatisfiesAssumptionH1Step fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
      (splitDiffusionMat (fhnDiffB σ) (Z i) (t i)) i 1 := by
  rw [satisfiesAssumptionH1Step_iff, laggedObsDiffMat_fhn_one]
  exact surjective_fin_one_toEuclideanLin_of_ne_zero _ 0
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hΔ) hσ) hε)

/-- Horizon-wide Assumption (H1) at lag $m_B = 1$ for FitzHugh--Nagumo whenever $\Delta \neq 0$,
$\varepsilon \neq 0$, and $\sigma \neq 0$. -/
theorem satisfiesAssumptionH1OnHorizon_fhn {Δ : ℝ} (hΔ : Δ ≠ 0) {ε : ℝ} (hε : ε ≠ 0) (γ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (t : ℕ → ℝ) (n : ℕ) :
    SatisfiesAssumptionH1OnHorizon Δ fhnObsMat (fhnPseudoLinearA ε γ)
      (fun z τ ↦ splitDiffusionMat (fhnDiffB σ) z τ) t n 1 :=
  fun Z i _ _ ↦ satisfiesAssumptionH1Step_fhn hΔ hε γ hσ t Z i

/-- Exact $1 \times 1$ lagged covariance $\Sigma_{i:i+1} = (\Delta^3 \sigma^2 / \varepsilon^2)
\cdot I_1$ at $m_B = 1$ for FitzHugh--Nagumo when $0 \le \Delta$. -/
theorem laggedCovMat_fhn_one {Δ : ℝ} (hΔ : 0 ≤ Δ) (ε γ σ : ℝ) (t : ℕ → ℝ)
    (Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (i : ℕ) :
    laggedCovMat Δ fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
      (fun k ↦ splitDiffusionMat (fhnDiffB σ) (Z k) (t k)) i 1 =
      Matrix.of fun _ _ ↦ Δ ^ 3 * σ ^ 2 / ε ^ 2 := by
  rw [laggedCovMat_one hΔ (pseudoLinearTransMat_def Δ (fhnPseudoLinearA ε γ) t Z _)
    (fhnObsMat_mul_splitDiffusionMat σ (Z i) (t i))
    (fhnObsMat_mul_splitDiffusionMat σ (Z (i + 1)) (t (i + 1))),
    fhnObsMat_mul_pseudoLinearA_mul_splitDiffusionMat]
  ext a b; fin_cases a; fin_cases b
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.transpose_apply, fhnObsMat_inl, fhnObsMat_inr, splitDiffusionMat_inl,
    splitDiffusionMat_inr, fhnDiffB_apply, fhnPseudoLinearA_inl_inr, Matrix.of_apply,
    smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- Strict positive definiteness of $\Sigma_{i:i+1}$ for FitzHugh--Nagumo when $\Delta > 0$,
$\varepsilon \neq 0$, and $\sigma \neq 0$. -/
theorem posDef_laggedCovMat_fhn_one {Δ : ℝ} (hΔ : 0 < Δ) {ε : ℝ} (hε : ε ≠ 0) (γ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (t : ℕ → ℝ) (Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (i : ℕ) :
    (laggedCovMat Δ fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
      (fun k ↦ splitDiffusionMat (fhnDiffB σ) (Z k) (t k)) i 1).PosDef :=
  posDef_laggedCovMat hΔ (satisfiesAssumptionH1Step_fhn hΔ.ne' hε γ hσ t Z i)

/-- Marginal Gaussian law $X_{i:i+2} \sim \mathcal{N}(0, (\Delta^3 \sigma^2 / \varepsilon^2) I_1)$
for FitzHugh--Nagumo along any frozen pseudo-linear trajectory `Z_frozen` with affine drift
residual $r_{\varepsilon, \beta, s}(t) = (s / \varepsilon, \beta)^T$ when $0 \le \Delta$. -/
theorem hasLaw_laggedInnovation_fhn_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (ε γ β s σ : ℝ) (t : ℕ → ℝ)
    (Z_frozen : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {Y : Ω → ℕ → EuclideanSpace ℝ (Fin 1)} {Z : Ω → ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    {i : ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z_frozen k).toEuclideanLin (Z ω k) +
        Δ • fhnResidual ε β s (t k) +
        Real.sqrt Δ • (splitDiffusionMat (fhnDiffB σ) (Z_frozen k) (t k)).toEuclideanLin (u k ω))
    (hY : ∀ ω, Y ω (i + 2) = fhnObsMat.toEuclideanLin (Z ω (i + 2))) :
    HasLaw (fun ω ↦ laggedInnovation Δ fhnObsMat
        (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z_frozen)
        (fun k ↦ fhnResidual ε β s (t k)) (Y ω) (Z ω) i 1)
      (multivariateGaussian 0 (Matrix.of fun _ _ ↦ Δ ^ 3 * σ ^ 2 / ε ^ 2)) P := by
  have hlaw := hasLaw_laggedInnovation hu_indep hu_law hStep
    (by simpa only [show i + 1 + 1 = i + 2 by omega] using hY)
  rwa [laggedCovMat_fhn_one hΔ ε γ σ t Z_frozen i] at hlaw

/-- Mutual independence (`ProbabilityTheory.iIndepFun`) of $1$-step lagged innovations for
FitzHugh--Nagumo across any finite index set $S \subseteq \mathbb{N}$ with affine drift residual
`fhnResidual ε β s`. -/
theorem iIndepFun_laggedInnovation_fhn_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} (hu_indep : iIndepFun u P)
    (Δ ε γ β s σ : ℝ) (t : ℕ → ℝ) (Z_frozen : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {Y : Ω → ℕ → EuclideanSpace ℝ (Fin 1)} {Z : Ω → ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    {S : Finset ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z_frozen k).toEuclideanLin (Z ω k) +
        Δ • fhnResidual ε β s (t k) +
        Real.sqrt Δ • (splitDiffusionMat (fhnDiffB σ) (Z_frozen k) (t k)).toEuclideanLin (u k ω))
    (hY : ∀ i ∈ S, ∀ ω, Y ω (i + 2) = fhnObsMat.toEuclideanLin (Z ω (i + 2))) :
    iIndepFun (fun (i : S) ω ↦ laggedInnovation Δ fhnObsMat
      (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z_frozen)
      (fun k ↦ fhnResidual ε β s (t k)) (Y ω) (Z ω) i.1 1)
      P := by
  refine iIndepFun_laggedInnovation_of_singleStepSupport hu_indep hStep
    (fun i hi ω ↦ by simpa only [show i + 1 + 1 = i + 2 by omega] using hY i hi ω) ?_
  intro i _ r hr; rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
  have hr1' : r = 1 := by omega
  subst hr1'
  exact laggedNoiseGain_one_one_of_mul_eq_zero Δ _
    (fhnObsMat_mul_splitDiffusionMat σ (Z_frozen (i + 1)) (t (i + 1)))

private lemma laggedInnovation_fhn_eulerMaruyama_eq (Δ ε γ β s σ : ℝ) (t : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {Y : ℕ → EuclideanSpace ℝ (Fin 1)} {i : ℕ}
    (hY : Y (i + 2) = fhnObsMat.toEuclideanLin
      (eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t u z₀ (i + 2))) :
    let Z := eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t u z₀
    let G : Matrix (Fin 1) (Fin 1) ℝ := (Δ * Real.sqrt Δ) • Matrix.of fun _ _ ↦ -σ / ε
    laggedInnovation Δ fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
        (fun k ↦ fhnResidual ε β s (t k)) Y Z i 1 =
      G.toEuclideanLin (u i) := by
  dsimp only
  have hma := eulerMaruyamaRollout_laggedInnovation_eq_sum_noise Δ
    (isPseudoLinearDecomp_fhn ε γ β s) (fhnDiffB σ) fhnObsMat t u z₀
    (i := i) (mB := 1) (by simpa only [show i + 1 + 1 = i + 2 by omega] using hY)
  dsimp only at hma
  change laggedInnovation Δ fhnObsMat
      (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t
        (eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t u z₀))
      (fun k ↦ fhnResidual ε β s (t k)) Y
      (eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t u z₀) i 1 = _ at hma
  rw [hma, Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero]
  rw [laggedNoiseGain_one_one_of_mul_eq_zero Δ _
    (fhnObsMat_mul_splitDiffusionMat σ _ (t (i + 1))), map_zero, LinearMap.zero_apply, add_zero]
  rw [laggedNoiseGain_one_zero
    (A_next := fhnPseudoLinearA ε γ
      (eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t u z₀ (i + 1)) (t (i + 1)))
    rfl (fhnObsMat_mul_splitDiffusionMat σ _ (t i)),
    fhnObsMat_mul_pseudoLinearA_mul_splitDiffusionMat]

/-- Unconditional marginal Gaussian law
$X_{i:i+2} \sim \mathcal{N}(0, (\Delta^3 \sigma^2 / \varepsilon^2) I_1)$ on the **actual
nonlinear** FitzHugh--Nagumo Euler--Maruyama rollout (without freezing `A_disc`), because
$C A_{\varepsilon,\gamma}(Z, t) \Gamma_\sigma = (-\sigma/\varepsilon)$ is state-independent. -/
theorem hasLaw_laggedInnovation_fhn_eulerMaruyama {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (ε γ β s σ : ℝ) (t : ℕ → ℝ)
    (z₀ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {Y : Ω → ℕ → EuclideanSpace ℝ (Fin 1)} {i : ℕ}
    (hY : ∀ ω, Y ω (i + 2) = fhnObsMat.toEuclideanLin
      (eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t (fun k ↦ u k ω) (z₀ ω) (i + 2))) :
    HasLaw (fun ω ↦
        let Z := eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t (fun k ↦ u k ω) (z₀ ω)
        laggedInnovation Δ fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
          (fun k ↦ fhnResidual ε β s (t k)) (Y ω) Z i 1)
      (multivariateGaussian 0 (Matrix.of fun _ _ ↦ Δ ^ 3 * σ ^ 2 / ε ^ 2)) P := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := (Δ * Real.sqrt Δ) • Matrix.of fun _ _ ↦ -σ / ε
  have hcov : G * Gᵀ = Matrix.of fun _ _ ↦ Δ ^ 3 * σ ^ 2 / ε ^ 2 := by
    ext a b; fin_cases a; fin_cases b
    simp only [G, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    calc
      (Δ * Real.sqrt Δ * (-σ / ε)) * (Δ * Real.sqrt Δ * (-σ / ε))
          = Δ ^ 2 * (Real.sqrt Δ * Real.sqrt Δ) * σ ^ 2 / ε ^ 2 := by ring
      _ = Δ ^ 2 * Δ * σ ^ 2 / ε ^ 2 := by rw [Real.mul_self_sqrt hΔ]
      _ = Δ ^ 3 * σ ^ 2 / ε ^ 2 := by ring
  have heq : (fun ω ↦
      let Z := eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t (fun k ↦ u k ω) (z₀ ω)
      laggedInnovation Δ fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
        (fun k ↦ fhnResidual ε β s (t k)) (Y ω) Z i 1) =
      fun ω ↦ G.toEuclideanLin (u i ω) := by
    ext ω k
    exact congrArg (fun v ↦ v.ofLp k)
      (laggedInnovation_fhn_eulerMaruyama_eq Δ ε γ β s σ t (fun k ↦ u k ω) (z₀ ω) (hY ω))
  rw [heq, ← hcov]
  exact hasLaw_toEuclideanLin_multivariateGaussian_one (hu_law i) G

/-- Unconditional mutual independence (`ProbabilityTheory.iIndepFun`) of $1$-step lagged innovations
on the **actual nonlinear** FitzHugh--Nagumo Euler--Maruyama rollout across any `S : Finset ℕ`. -/
theorem iIndepFun_laggedInnovation_fhn_eulerMaruyama {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} (hu_indep : iIndepFun u P)
    (Δ ε γ β s σ : ℝ) (t : ℕ → ℝ) (z₀ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {Y : Ω → ℕ → EuclideanSpace ℝ (Fin 1)} {S : Finset ℕ}
    (hY : ∀ i ∈ S, ∀ ω, Y ω (i + 2) = fhnObsMat.toEuclideanLin
      (eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t (fun k ↦ u k ω) (z₀ ω) (i + 2))) :
    iIndepFun (fun (i : S) ω ↦
      let Z := eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t (fun k ↦ u k ω) (z₀ ω)
      laggedInnovation Δ fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
        (fun k ↦ fhnResidual ε β s (t k)) (Y ω) Z i.1 1)
      P := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := (Δ * Real.sqrt Δ) • Matrix.of fun _ _ ↦ -σ / ε
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    G.toEuclideanLin.toContinuousLinearMap
  have hg_meas : Measurable g := by fun_prop
  have hind : iIndepFun (fun (i : S) ↦ g ∘ u i.1) P :=
    (hu_indep.precomp Subtype.val_injective).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have heq : (fun (i : S) ↦ g ∘ u i.1) = fun (i : S) ω ↦
      let Z := eulerMaruyamaRollout Δ (fhnDrift ε γ β s) (fhnDiffB σ) t (fun k ↦ u k ω) (z₀ ω)
      laggedInnovation Δ fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z)
        (fun k ↦ fhnResidual ε β s (t k)) (Y ω) Z i.1 1 := by
    ext i ω k
    exact (congrArg (fun v ↦ v.ofLp k)
      (laggedInnovation_fhn_eulerMaruyama_eq Δ ε γ β s σ t (fun k ↦ u k ω) (z₀ ω)
        (hY i.1 i.2 ω))).symm
  rwa [← heq]

/-- **Joint intended-domain satisfaction for the hypoelliptic FitzHugh--Nagumo benchmark**
(`Section 5.2.2`): on the paper's true parameters $(\varepsilon, \gamma, \beta, \sigma) =
(0.1, 1.5, 0.8, 0.3)$ ($s = 0$), candidate weight grid $W = \{10^{16}, 10^{18}, 10^{20}, 10^{25}\}$,
and every tested horizon $(T, n) \in \{(1, 10^3), (10, 10^3), (1, 10^4)\}$, the uniform step
$\Delta = T / (n - 1)$ is strictly positive, the continuous SDE satisfies the weak Hörmander
condition and global drift dissipativity ($\delta = 1/4$), $m_0 = 0$ is the unique minimal
connexity delay (giving estimation lag $m_B = 1 + m_0 = 1$ under $C \Gamma_\sigma = 0$),
Assumption (H1) holds across the horizon with positive-definite covariance $\Sigma_{i:i+1}$, and
the initial-state Riccati matrix $E_0(w)$ is positive definite along every SDRE iterate
$l \in \mathbb{N}$ for every $w \in W$. -/
theorem fhn_intendedDomain_joint_satisfaction {T : ℝ} {n : ℕ}
    (hGrid : (T, n) ∈ ({(1, 10 ^ 3), (10, 10 ^ 3), (1, 10 ^ 4)} : Finset (ℝ × ℕ)))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ)
    (Z_traj : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (i : ℕ) :
    let Δ := uniformTimeStep T n
    0 < Δ ∧
    IsHypoellipticSplitSDE (fhnDrift fhnTrueEps fhnTrueGamma fhnTrueBeta 0)
      (fhnDiffB fhnTrueSigma) z t ∧
    IsDissipativeDrift (fun x ↦ fhnDrift fhnTrueEps fhnTrueGamma fhnTrueBeta 0 x t)
      (fhnDissipativeAlpha fhnTrueEps fhnTrueGamma fhnTrueBeta 0) (1 / 4) ∧
    IsUniqueMinimalConnexitySeq (fhnSmoothDrift fhnTrueEps 0) z t 0 [] ∧
    SatisfiesAssumptionH1OnHorizon Δ fhnObsMat (fhnPseudoLinearA fhnTrueEps fhnTrueGamma)
      (fun x τ ↦ splitDiffusionMat (fhnDiffB fhnTrueSigma) x τ)
      (uniformTimeGrid T n) n 1 ∧
    (laggedCovMat Δ fhnObsMat (pseudoLinearTransMat Δ (fhnPseudoLinearA fhnTrueEps fhnTrueGamma)
      (uniformTimeGrid T n) Z_traj)
      (fun k ↦ splitDiffusionMat (fhnDiffB fhnTrueSigma) (Z_traj k) (uniformTimeGrid T n k))
      i 1).PosDef ∧
    ∀ w ∈ (fhnWeightGrid : Set ℝ), ∀ (Y : ℕ → EuclideanSpace ℝ (Fin 1))
      (zInit : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (l : ℕ),
      let Z_prev := nonlinearPredictorProfiledIter w Δ (fhnPseudoLinearA fhnTrueEps fhnTrueGamma)
        (fun τ ↦ fhnResidual fhnTrueEps fhnTrueBeta 0 τ)
        (fun x τ ↦ splitDiffusionMat (fhnDiffB fhnTrueSigma) x τ) fhnObsMat
        Y (uniformTimeGrid T n) n zInit l
      (riccatiMatE w Δ (pseudoLinearTransMat Δ (fhnPseudoLinearA fhnTrueEps fhnTrueGamma)
          (uniformTimeGrid T n) Z_prev)
        (pseudoLinearDiffMat (fun x τ ↦ splitDiffusionMat (fhnDiffB fhnTrueSigma) x τ)
          (uniformTimeGrid T n) Z_prev)
        fhnObsMat n 0).PosDef := by
  have hTn : 0 < T ∧ 2 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hGrid
    rcases hGrid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hΔ : 0 < uniformTimeStep T n := uniformTimeStep_pos hTn.1 hTn.2
  have hεpos : 0 < fhnTrueEps := by norm_num [fhnTrueEps]
  have hσ : fhnTrueSigma ≠ 0 := by norm_num [fhnTrueSigma]
  exact ⟨hΔ,
    isHypoellipticSplitSDE_fhn hεpos.ne' fhnTrueGamma fhnTrueBeta 0 hσ z t,
    isDissipativeDrift_fhn hεpos fhnTrueGamma fhnTrueBeta 0 t,
    isUniqueMinimalConnexitySeq_fhn hεpos.ne' 0 z t,
    satisfiesAssumptionH1OnHorizon_fhn hΔ.ne' hεpos.ne' fhnTrueGamma hσ (uniformTimeGrid T n) n,
    posDef_laggedCovMat_fhn_one hΔ hεpos.ne' fhnTrueGamma hσ (uniformTimeGrid T n) Z_traj i,
    fun w hw Y zInit l ↦
      posDef_riccatiMatE_zero_fhn_profiledIter (fhnWeightGrid_pos hw) hΔ hεpos.ne' fhnTrueGamma
        fhnTrueSigma (fun τ ↦ fhnResidual fhnTrueEps fhnTrueBeta 0 τ) Y (uniformTimeGrid T n)
        (by omega) zInit l⟩

end FitzHughNagumoBenchmarkEstimation

/-! ### Section 5.2.3: Synaptic-Conductance Estimation -/

section SynapticConductanceBenchmarkEstimation

/-- True benchmark parameter assignment for the synaptic-conductance model (`Section 5.2.3`)
parameterized by the known positive membrane capacitance $C_c > 0$:
$(G_L, V_L, V_E, V_I, I_{\mathrm{inj}}, g_E) = (50, -70, 0, -80, -60, 17.8)$,
$(\tau_E, \tau_I, g_I) = (0.5, 1, 9.4)$, and $(\sigma_E, \sigma_I) = (0.1, 0.1)$. -/
noncomputable def synapticBenchmarkParams (Cc : ℝ) : SynapticParams where
  Cc := Cc
  «GL» := 50
  VL := -70
  VE := 0
  VI := -80
  Iinj := -60
  τE := 0.5
  τI := 1
  gE := 17.8
  gI := 9.4
  σE := 0.1
  σI := 0.1

/-- Known initial state $(V_0, G_{E,0}, G_{I,0}) = (-60, 10, 1)$ in the synaptic-conductance
simulation study (`Section 5.2.3`). -/
noncomputable def synapticInitState : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) :=
  joinState (WithLp.toLp 2 ![-60]) (WithLp.toLp 2 ![10, 1])

/-- The benchmark initial state `synapticInitState` lies strictly inside
`positiveConductanceSet`. -/
theorem synapticInitState_mem_positiveConductanceSet :
    synapticInitState ∈ positiveConductanceSet := by
  rw [mem_positiveConductanceSet_iff]
  constructor <;> norm_num [synapticInitState, joinState_def]

/-- Candidate regularization weights
$W = \{10^8, 5 \cdot 10^8, 10^9, 5 \cdot 10^9\}$ for the synaptic-conductance benchmark
(`Section 5.2.3`). -/
noncomputable def synapticWeightGrid : Finset ℝ :=
  {(10 : ℝ) ^ (8 : ℕ), 5 * (10 : ℝ) ^ (8 : ℕ), (10 : ℝ) ^ (9 : ℕ), 5 * (10 : ℝ) ^ (9 : ℕ)}

/-- Every candidate weight in `synapticWeightGrid` is strictly positive. -/
theorem synapticWeightGrid_pos {w : ℝ} (hw : w ∈ synapticWeightGrid) : 0 < w := by
  simp only [synapticWeightGrid, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> positivity

/-- Explicit $1 \times 2$ lagged observability matrix at $m_B = 1$ for the synaptic-conductance
model: entries $-\Delta (V_{i+1} - V_E) \sigma_E \sqrt{G_{E,i}} / C_c$ and
$-\Delta (V_{i+1} - V_I) \sigma_I \sqrt{G_{I,i}} / C_c$. -/
theorem laggedObsDiffMat_synaptic_one (Δ : ℝ) (p : SynapticParams) (t : ℕ → ℝ)
    (Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (i : ℕ) :
    laggedObsDiffMat synapticObsMat (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z)
      (splitDiffusionMat (synapticDiffB p) (Z i) (t i)) i 1 =
      Matrix.of fun _ (j : Fin 2) ↦
        if j = 0 then
          -Δ * ((Z (i + 1)).ofLp (Sum.inl 0) - p.VE) * p.σE *
            Real.sqrt ((Z i).ofLp (Sum.inr 0)) / p.Cc
        else
          -Δ * ((Z (i + 1)).ofLp (Sum.inl 0) - p.VI) * p.σI *
            Real.sqrt ((Z i).ofLp (Sum.inr 1)) / p.Cc := by
  have hCΓ : synapticObsMat * splitDiffusionMat (synapticDiffB p) (Z i) (t i) = 0 := by
    ext a b; fin_cases a; fin_cases b <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [laggedObsDiffMat_one_of_mul_eq_zero
    (pseudoLinearTransMat_def Δ (synapticPseudoLinearA p) t Z _) hCΓ]
  ext a b; fin_cases a; fin_cases b <;>
    · simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two, synapticObsMat_inl, synapticObsMat_inr, one_mul, zero_mul, add_zero,
        synapticPseudoLinearA_inl_inr, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero,
        zero_ne_one, ↓reduceIte, splitDiffusionMat_inl, splitDiffusionMat_inr, synapticDiffB_apply,
        mul_zero, zero_add, smul_eq_mul, Matrix.of_apply]
      ring

/-- Stepwise Assumption (H1) at lag $m_B = 1$ on `positiveConductanceSet` for the
synaptic-conductance model whenever $\Delta \neq 0$, $C_c \neq 0$, $V_E \neq V_I$,
$\sigma_E \neq 0$, and $\sigma_I \neq 0$. -/
theorem satisfiesAssumptionH1Step_synaptic {Δ : ℝ} (hΔ : Δ ≠ 0) {p : SynapticParams}
    (hCc : p.Cc ≠ 0) (hVEI : p.VE ≠ p.VI) (hσE : p.σE ≠ 0) (hσI : p.σI ≠ 0)
    (t : ℕ → ℝ) {Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} {i : ℕ}
    (hz : Z i ∈ positiveConductanceSet) :
    SatisfiesAssumptionH1Step synapticObsMat (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z)
      (splitDiffusionMat (synapticDiffB p) (Z i) (t i)) i 1 := by
  rw [mem_positiveConductanceSet_iff] at hz
  rw [satisfiesAssumptionH1Step_iff, laggedObsDiffMat_synaptic_one]
  by_cases hVE : (Z (i + 1)).ofLp (Sum.inl 0) - p.VE = 0
  · have hVI : (Z (i + 1)).ofLp (Sum.inl 0) - p.VI ≠ 0 := fun h0 ↦ hVEI (by linarith)
    refine surjective_fin_one_toEuclideanLin_of_ne_zero _ 1 ?_
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hΔ) hVI) hσI)
      (Real.sqrt_pos.mpr hz.2).ne') hCc
  · refine surjective_fin_one_toEuclideanLin_of_ne_zero _ 0 ?_
    simp only [Matrix.of_apply, ↓reduceIte]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hΔ) hVE) hσE)
      (Real.sqrt_pos.mpr hz.1).ne') hCc

/-- Horizon-wide Assumption (H1) at lag $m_B = 1$ across all trajectories in
`positiveConductanceSet` for the synaptic-conductance model. -/
theorem satisfiesAssumptionH1OnHorizon_synaptic {Δ : ℝ} (hΔ : Δ ≠ 0) {p : SynapticParams}
    (hCc : p.Cc ≠ 0) (hVEI : p.VE ≠ p.VI) (hσE : p.σE ≠ 0) (hσI : p.σI ≠ 0)
    (t : ℕ → ℝ) (n : ℕ) (Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
    (hZ : ∀ k, Z k ∈ positiveConductanceSet) :
    ∀ i, 1 ≤ i → i ≤ n - 1 →
      SatisfiesAssumptionH1Step synapticObsMat
        (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z)
        (splitDiffusionMat (synapticDiffB p) (Z i) (t i)) i 1 :=
  fun i _ _ ↦ satisfiesAssumptionH1Step_synaptic hΔ hCc hVEI hσE hσI t (hZ i)

/-- Exact $1 \times 1$ lagged covariance
$\Sigma_{i:i+1} = \frac{\Delta^3}{C_c^2} \left((V_{i+1} - V_E)^2 \sigma_E^2 G_{E,i} +
(V_{i+1} - V_I)^2 \sigma_I^2 G_{I,i}\right) \cdot I_1$ at $m_B = 1$ on `positiveConductanceSet`
when $0 \le \Delta$. -/
theorem laggedCovMat_synaptic_one {Δ : ℝ} (hΔ : 0 ≤ Δ) (p : SynapticParams) (t : ℕ → ℝ)
    {Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} {i : ℕ} (hz : Z i ∈ positiveConductanceSet) :
    laggedCovMat Δ synapticObsMat (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z)
      (fun k ↦ splitDiffusionMat (synapticDiffB p) (Z k) (t k)) i 1 =
      Matrix.of fun _ _ ↦
        (Δ ^ 3 / p.Cc ^ 2) *
          (((Z (i + 1)).ofLp (Sum.inl 0) - p.VE) ^ 2 * p.σE ^ 2 * (Z i).ofLp (Sum.inr 0) +
           ((Z (i + 1)).ofLp (Sum.inl 0) - p.VI) ^ 2 * p.σI ^ 2 * (Z i).ofLp (Sum.inr 1)) := by
  rw [mem_positiveConductanceSet_iff] at hz
  have hCΓ_curr : synapticObsMat * splitDiffusionMat (synapticDiffB p) (Z i) (t i) = 0 := by
    ext a b; fin_cases a; fin_cases b <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hCΓ_next :
      synapticObsMat * splitDiffusionMat (synapticDiffB p) (Z (i + 1)) (t (i + 1)) = 0 := by
    ext a b; fin_cases a; fin_cases b <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [laggedCovMat_one hΔ (pseudoLinearTransMat_def Δ (synapticPseudoLinearA p) t Z _)
    hCΓ_curr hCΓ_next]
  ext a b; fin_cases a; fin_cases b
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.transpose_apply, synapticObsMat_inl, synapticObsMat_inr, one_mul,
    mul_one, zero_mul, add_zero, synapticPseudoLinearA_inl_inr, Fin.zero_eta, Fin.isValue,
    one_ne_zero, zero_ne_one, ↓reduceIte, splitDiffusionMat_inl, splitDiffusionMat_inr,
    synapticDiffB_apply, mul_zero, zero_add, smul_eq_mul, Matrix.of_apply]
  have hsqE : Real.sqrt ((Z i).ofLp (Sum.inr 0)) * Real.sqrt ((Z i).ofLp (Sum.inr 0)) =
      (Z i).ofLp (Sum.inr 0) := Real.mul_self_sqrt hz.1.le
  have hsqI : Real.sqrt ((Z i).ofLp (Sum.inr 1)) * Real.sqrt ((Z i).ofLp (Sum.inr 1)) =
      (Z i).ofLp (Sum.inr 1) := Real.mul_self_sqrt hz.2.le
  calc
    Δ ^ 3 *
        (((-((Z (i + 1)).ofLp (Sum.inl 0) - p.VE) / p.Cc) *
            (p.σE * Real.sqrt ((Z i).ofLp (Sum.inr 0))) *
            (p.σE * Real.sqrt ((Z i).ofLp (Sum.inr 0)))) *
          (-((Z (i + 1)).ofLp (Sum.inl 0) - p.VE) / p.Cc) +
        ((-((Z (i + 1)).ofLp (Sum.inl 0) - p.VI) / p.Cc) *
            (p.σI * Real.sqrt ((Z i).ofLp (Sum.inr 1))) *
            (p.σI * Real.sqrt ((Z i).ofLp (Sum.inr 1)))) *
          (-((Z (i + 1)).ofLp (Sum.inl 0) - p.VI) / p.Cc))
      = (Δ ^ 3 / p.Cc ^ 2) *
          (((Z (i + 1)).ofLp (Sum.inl 0) - p.VE) ^ 2 * p.σE ^ 2 *
              (Real.sqrt ((Z i).ofLp (Sum.inr 0)) * Real.sqrt ((Z i).ofLp (Sum.inr 0))) +
            ((Z (i + 1)).ofLp (Sum.inl 0) - p.VI) ^ 2 * p.σI ^ 2 *
              (Real.sqrt ((Z i).ofLp (Sum.inr 1)) * Real.sqrt ((Z i).ofLp (Sum.inr 1)))) := by
        ring
    _ = (Δ ^ 3 / p.Cc ^ 2) *
          (((Z (i + 1)).ofLp (Sum.inl 0) - p.VE) ^ 2 * p.σE ^ 2 * (Z i).ofLp (Sum.inr 0) +
           ((Z (i + 1)).ofLp (Sum.inl 0) - p.VI) ^ 2 * p.σI ^ 2 * (Z i).ofLp (Sum.inr 1)) := by
        rw [hsqE, hsqI]

/-- Strict positive definiteness of $\Sigma_{i:i+1}$ on `positiveConductanceSet` for the
synaptic-conductance model whenever $\Delta > 0$, $C_c \neq 0$, $V_E \neq V_I$,
$\sigma_E \neq 0$, and $\sigma_I \neq 0$. -/
theorem posDef_laggedCovMat_synaptic_one {Δ : ℝ} (hΔ : 0 < Δ) {p : SynapticParams}
    (hCc : p.Cc ≠ 0) (hVEI : p.VE ≠ p.VI) (hσE : p.σE ≠ 0) (hσI : p.σI ≠ 0)
    (t : ℕ → ℝ) {Z : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} {i : ℕ}
    (hz : Z i ∈ positiveConductanceSet) :
    (laggedCovMat Δ synapticObsMat (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z)
      (fun k ↦ splitDiffusionMat (synapticDiffB p) (Z k) (t k)) i 1).PosDef :=
  posDef_laggedCovMat hΔ (satisfiesAssumptionH1Step_synaptic hΔ.ne' hCc hVEI hσE hσI t hz)

/-- Marginal Gaussian law of $X_{i:i+2}$ on `positiveConductanceSet` for the synaptic-conductance
model along any frozen pseudo-linear trajectory `Z_frozen` with affine drift residual
$r_p(t) = ((G_L V_L + I_{\mathrm{inj}})/C_c,\, g_E/\tau_E,\, g_I/\tau_I)^T$ when $0 \le \Delta$. -/
theorem hasLaw_laggedInnovation_synaptic_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (p : SynapticParams) (t : ℕ → ℝ)
    (Z_frozen : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
    {Y : Ω → ℕ → EuclideanSpace ℝ (Fin 1)} {Z : Ω → ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)}
    {i : ℕ} (hz : Z_frozen i ∈ positiveConductanceSet)
    (hStep : ∀ ω k, Z ω (k + 1) =
      (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z_frozen k).toEuclideanLin (Z ω k) +
        Δ • synapticResidual p (t k) +
        Real.sqrt Δ •
          (splitDiffusionMat (synapticDiffB p) (Z_frozen k) (t k)).toEuclideanLin (u k ω))
    (hY : ∀ ω, Y ω (i + 2) = synapticObsMat.toEuclideanLin (Z ω (i + 2))) :
    HasLaw (fun ω ↦ laggedInnovation Δ synapticObsMat
        (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z_frozen)
        (fun k ↦ synapticResidual p (t k)) (Y ω) (Z ω) i 1)
      (multivariateGaussian 0 (Matrix.of fun _ _ ↦
        (Δ ^ 3 / p.Cc ^ 2) *
          (((Z_frozen (i + 1)).ofLp (Sum.inl 0) - p.VE) ^ 2 * p.σE ^ 2 *
              (Z_frozen i).ofLp (Sum.inr 0) +
           ((Z_frozen (i + 1)).ofLp (Sum.inl 0) - p.VI) ^ 2 * p.σI ^ 2 *
              (Z_frozen i).ofLp (Sum.inr 1)))) P := by
  have hlaw := hasLaw_laggedInnovation hu_indep hu_law hStep
    (by simpa only [show i + 1 + 1 = i + 2 by omega] using hY)
  rwa [laggedCovMat_synaptic_one hΔ p t hz] at hlaw

/-- Mutual independence (`ProbabilityTheory.iIndepFun`) of $1$-step lagged innovations for the
synaptic-conductance model across any finite index set $s \subseteq \mathbb{N}$ with affine drift
residual `synapticResidual p`. -/
theorem iIndepFun_laggedInnovation_synaptic_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hu_indep : iIndepFun u P)
    (Δ : ℝ) (p : SynapticParams) (t : ℕ → ℝ)
    (Z_frozen : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
    {Y : Ω → ℕ → EuclideanSpace ℝ (Fin 1)} {Z : Ω → ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)}
    {s : Finset ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z_frozen k).toEuclideanLin (Z ω k) +
        Δ • synapticResidual p (t k) +
        Real.sqrt Δ •
          (splitDiffusionMat (synapticDiffB p) (Z_frozen k) (t k)).toEuclideanLin (u k ω))
    (hY : ∀ i ∈ s, ∀ ω, Y ω (i + 2) = synapticObsMat.toEuclideanLin (Z ω (i + 2))) :
    iIndepFun (fun (i : s) ω ↦ laggedInnovation Δ synapticObsMat
      (pseudoLinearTransMat Δ (synapticPseudoLinearA p) t Z_frozen)
      (fun k ↦ synapticResidual p (t k)) (Y ω) (Z ω) i.1 1)
      P := by
  refine iIndepFun_laggedInnovation_of_singleStepSupport hu_indep hStep
    (fun i hi ω ↦ by simpa only [show i + 1 + 1 = i + 2 by omega] using hY i hi ω) ?_
  intro i _ r hr; rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
  have hr1' : r = 1 := by omega
  subst hr1'
  have hCΓ_next :
      synapticObsMat * splitDiffusionMat (synapticDiffB p) (Z_frozen (i + 1)) (t (i + 1)) = 0 := by
    ext a b; fin_cases a; fin_cases b <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  exact laggedNoiseGain_one_one_of_mul_eq_zero Δ _ hCΓ_next

/-- **Joint intended-domain satisfaction for the synaptic-conductance benchmark** (`Section 5.2.3`):
for every positive capacitance $C_c > 0$ (including the standard unit capacitance $C_c = 1$), on the
paper's true parameter assignment `synapticBenchmarkParams Cc`, initial state
$(V_0, G_{E,0}, G_{I,0}) = (-60, 10, 1)$, candidate weight grid
$W = \{10^8, 5 \cdot 10^8, 10^9, 5 \cdot 10^9\}$, and every tested horizon
$(T, n) \in \{(20, 10^3), (200, 10^3), (20, 10^4)\}$, the uniform step $\Delta = T / (n - 1)$ is
strictly positive, `synapticInitState` lies in the open domain `positiveConductanceSet`, the
continuous SDE is weak-Hörmander hypoelliptic on `positiveConductanceSet`, $m_0 = 0$ is the unique
minimal connexity delay everywhere (giving estimation lag $m_B = 1 + m_0 = 1$ under
$C \Gamma_\sigma = 0$), and Assumption (H1) holds with positive-definite $1$-step lagged covariance
$\Sigma_{i:i+1}$ along every positive-conductance trajectory. -/
theorem synaptic_intendedDomain_joint_satisfaction {Cc : ℝ} (hCc : 0 < Cc) {T : ℝ} {n : ℕ}
    (hGrid : (T, n) ∈ ({(20, 10 ^ 3), (200, 10 ^ 3), (20, 10 ^ 4)} : Finset (ℝ × ℕ)))
    {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} (hz : z ∈ positiveConductanceSet) (t : ℝ)
    (Z_traj : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
    (hZ : ∀ k, Z_traj k ∈ positiveConductanceSet) (i : ℕ) :
    let p := synapticBenchmarkParams Cc
    let Δ := uniformTimeStep T n
    0 < Δ ∧
    synapticInitState ∈ positiveConductanceSet ∧
    IsHypoellipticSplitSDE (synapticDrift p) (synapticDiffB p) z t ∧
    IsUniqueMinimalConnexitySeq (synapticSmoothDrift p) z t 0 [] ∧
    (∀ k, 1 ≤ k → k ≤ n - 1 →
      SatisfiesAssumptionH1Step synapticObsMat (pseudoLinearTransMat Δ (synapticPseudoLinearA p)
        (uniformTimeGrid T n) Z_traj)
        (splitDiffusionMat (synapticDiffB p) (Z_traj k) (uniformTimeGrid T n k)) k 1) ∧
    (laggedCovMat Δ synapticObsMat (pseudoLinearTransMat Δ (synapticPseudoLinearA p)
      (uniformTimeGrid T n) Z_traj)
      (fun k ↦ splitDiffusionMat (synapticDiffB p) (Z_traj k) (uniformTimeGrid T n k))
      i 1).PosDef := by
  have hTn : 0 < T ∧ 2 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hGrid
    rcases hGrid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hΔ : 0 < uniformTimeStep T n := uniformTimeStep_pos hTn.1 hTn.2
  have hVEI : (synapticBenchmarkParams Cc).VE ≠ (synapticBenchmarkParams Cc).VI := by
    norm_num [synapticBenchmarkParams]
  have hσE : (synapticBenchmarkParams Cc).σE ≠ 0 := by norm_num [synapticBenchmarkParams]
  have hσI : (synapticBenchmarkParams Cc).σI ≠ 0 := by norm_num [synapticBenchmarkParams]
  exact ⟨hΔ,
    synapticInitState_mem_positiveConductanceSet,
    isHypoellipticSplitSDE_synaptic hCc.ne' hVEI hσE hσI hz t,
    isUniqueMinimalConnexitySeq_synaptic hCc.ne' hVEI z t,
    satisfiesAssumptionH1OnHorizon_synaptic hΔ.ne' hCc.ne' hVEI hσE hσI
      (uniformTimeGrid T n) n Z_traj hZ,
    posDef_laggedCovMat_synaptic_one hΔ hCc.ne' hVEI hσE hσI (uniformTimeGrid T n) (hZ i)⟩

end SynapticConductanceBenchmarkEstimation

end Papers.arxiv_2108_05775
