module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yogita Mahatekar, Pallavi S. Scindia, "A New family of methods for solving delay differential
equations", arXiv:2102.06925 (2021-02-13), https://arxiv.org/abs/2102.06925. Original paper
copyright (c) 2021 Yogita Mahatekar, Pallavi S. Scindia, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2102_06925.DelayIVP
public import Papers.arxiv_2102_06925.NewIterativeMethod

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Zero-Stability Analysis for the NIM Theta-Method Family

This module formalizes (under standard Lean axioms) the zero-stability definitions, stepwise
perturbation bounds, discrete delay Grönwall stability estimates, concrete nonlinear DDE witnesses,
and sharpness counterexamples for the three-stage New Iterative Method (NIM) $\theta$-method family
for constant-delay differential equations
$$y'(t) = f(t, y(t), y(t - \tau)), \quad t \in [0, T], \qquad
  y(t) = \varphi(t), \quad t \in [-\tau, 0],$$
corresponding to Section 5 of Yogita Mahatekar and Pallavi S. Scindia, *A New family of methods for
solving delay differential equations* (`arXiv:2102.06925v1`).

Working over an arbitrary real normed space `E`, we define finite-horizon zero-stability under full
history perturbations (`IsZeroStableOn`) and under point perturbations of the initial state at
$t = 0$ (`IsZeroStablePerturbInit`), prove one-step Lipschitz perturbation bounds for both the
improved implicit Euler case $\theta = 1$ and general $\theta \in \mathbb{R}$, establish explicit
exponential perturbation bounds across uniform grids $\tau = m h$ and $n h \le T$ for $\theta = 1$
and arbitrary $\theta \in \mathbb{R}$, instantiate zero-stability on scalar and multi-dimensional
bounded nonlinear DDEs, and prove sharpness of both the Lipschitz hypothesis and the delayed-state
coupling in the exponential stability constant.

## Main declarations

- **Zero-stability predicates and error-transfer APIs**:
  `Papers.arxiv_2102_06925.IsZeroStableOn`,
  `Papers.arxiv_2102_06925.isZeroStableOn_def`,
  `Papers.arxiv_2102_06925.isZeroStableOn_iff`,
  `Papers.arxiv_2102_06925.IsZeroStableOn.mono`,
  `Papers.arxiv_2102_06925.IsZeroStableOn.exists_norm_exact_sub_le`,
  `Papers.arxiv_2102_06925.IsZeroStablePerturbInit`,
  `Papers.arxiv_2102_06925.isZeroStablePerturbInit_def`,
  `Papers.arxiv_2102_06925.isZeroStablePerturbInit_iff`,
  `Papers.arxiv_2102_06925.IsZeroStablePerturbInit.of_history_bound`,
  `Papers.arxiv_2102_06925.IsZeroStablePerturbInit.mono`.
- **Stepwise perturbation and uniform boundedness estimates**:
  `Papers.arxiv_2102_06925.norm_delayThetaStep_one_sub_le`,
  `Papers.arxiv_2102_06925.norm_delayThetaStep_one_sub_fixedDelay_le`,
  `Papers.arxiv_2102_06925.norm_delayThetaStep_sub_le`,
  `Papers.arxiv_2102_06925.norm_delayThetaStep_zero_sub_le`,
  `Papers.arxiv_2102_06925.norm_delayThetaSeq_le_of_bounded`.
- **Discrete delay Grönwall bounds and zero-stability theorems**:
  `Papers.arxiv_2102_06925.delayThetaStabilityRate`,
  `Papers.arxiv_2102_06925.delayThetaStabilityRate_def`,
  `Papers.arxiv_2102_06925.delayThetaStabilityRate_one`,
  `Papers.arxiv_2102_06925.delayThetaStabilityRate_zero`,
  `Papers.arxiv_2102_06925.delayThetaStabilityRate_of_mem_Icc`,
  `Papers.arxiv_2102_06925.delayThetaStabilityRate_nonneg`,
  `Papers.arxiv_2102_06925.delayThetaSeq_perturbation_le`,
  `Papers.arxiv_2102_06925.delayThetaSeq_one_perturbation_le`,
  `Papers.arxiv_2102_06925.thetaOne_zero_stable_history`,
  `Papers.arxiv_2102_06925.delayThetaSeq_zero_stable`,
  `Papers.arxiv_2102_06925.isZeroStablePerturbInit_delayThetaSeq`,
  `Papers.arxiv_2102_06925.isZeroStableOn_delayThetaSeq_one`,
  `Papers.arxiv_2102_06925.thetaOne_zero_stable`.
- **Concrete nonlinear DDE witnesses and sharpness counterexamples**:
  `Papers.arxiv_2102_06925.thetaOne_zero_stable_sin_cos`,
  `Papers.arxiv_2102_06925.delayThetaSeq_zero_stable_coupledVecSinCos`,
  `Papers.arxiv_2102_06925.not_thetaOne_perturbation_le_exp_left`,
  `Papers.arxiv_2102_06925.not_isZeroStablePerturbInit_without_lipschitz`.

## Source correspondence

- `p5familyddewithjpg.tex` (`arXiv:2102.06925v1`), Section 5
  (``, Stability Analysis, lines 297–317):
  - Definition 5.1 (zero-stability under initial perturbations, lines 298–302):
    `Papers.arxiv_2102_06925.IsZeroStableOn`,
    `Papers.arxiv_2102_06925.IsZeroStablePerturbInit`,
    `Papers.arxiv_2102_06925.IsZeroStablePerturbInit.of_history_bound`,
    `Papers.arxiv_2102_06925.IsZeroStableOn.exists_norm_exact_sub_le`,
    `Papers.arxiv_2102_06925.norm_delayThetaSeq_le_of_bounded`.
  - Stepwise perturbation estimate in the proof of Theorem 5.1 (lines 307–311):
    `Papers.arxiv_2102_06925.norm_delayThetaStep_one_sub_fixedDelay_le`,
    `Papers.arxiv_2102_06925.norm_delayThetaStep_one_sub_le`,
    `Papers.arxiv_2102_06925.norm_delayThetaStep_sub_le`.
  - Theorem 5.1 (zero-stability of the improved implicit Euler method $\theta = 1$, lines 303–317)
    and extension to general $\theta \in \mathbb{R}$:
    `Papers.arxiv_2102_06925.delayThetaSeq_one_perturbation_le`,
    `Papers.arxiv_2102_06925.thetaOne_zero_stable`,
    `Papers.arxiv_2102_06925.thetaOne_zero_stable_history`,
    `Papers.arxiv_2102_06925.isZeroStableOn_delayThetaSeq_one`,
    `Papers.arxiv_2102_06925.delayThetaSeq_perturbation_le`,
    `Papers.arxiv_2102_06925.delayThetaSeq_zero_stable`,
    `Papers.arxiv_2102_06925.thetaOne_zero_stable_sin_cos`,
    `Papers.arxiv_2102_06925.delayThetaSeq_zero_stable_coupledVecSinCos`.

## Formalization Notes

- **Section 5, Theorem 5.1 (perturbation sign and repaired exponential stability constant)**:
  1. Statement note: the prose writes $\epsilon_0 > 0$ alongside $|\epsilon_0| \le \epsilon$ for
     the perturbed initial state $\tilde y_0 = y_0 + \epsilon_0$. Over an arbitrary real normed
     space $E$, `thetaOne_zero_stable` and `IsZeroStablePerturbInit` allow any perturbation vector
     $\epsilon_0 \in E$ with $\|\epsilon_0\| \le \epsilon$.
  2. Proof constant note: in lines 307–315, the delayed approximation $\nu_n$ is held fixed across
     both trajectories and $(1 + h L_1 + h^2 L_1^2)^n$ is bounded by $e^{n h L_1}$, giving
     $k = e^{T L_1}$. Once $n \ge m$ ($\tau = m h$), $\nu_n = y_{n-m}$ carries earlier state
     perturbations into subsequent steps even when only $t = 0$ is perturbed (as shown by
     `Papers.arxiv_2102_06925.not_thetaOne_perturbation_le_exp_left` for $L_1 = 0$, $L_2 = 2$),
     and $1 + x + x^2 > e^x$ for small $x > 0$. Tracking both $L_1$ and $L_2$ for $h \in (0, 1)$
     yields the valid constant $k = e^{T (L_1 + L_2)(1 + L_1)} > 0$ in
     `Papers.arxiv_2102_06925.delayThetaSeq_one_perturbation_le`, preserving the
     zero-stability conclusion of Theorem 5.1.
-/

public section

namespace Papers.arxiv_2102_06925

open Set

/-! ### 1. Zero-Stability Definitions and Error-Transfer APIs -/

section ZeroStabilityDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A discrete DDE time-stepping method `(φ, h, m, n) ↦ y_n` is zero-stable on horizon $[0, T]$ at
initial history $\varphi \colon \mathbb{R} \to E$ if there exist constants $k > 0$ and
$\varepsilon_1 > 0$ such that for every perturbed history $\varphi'$ and tolerance
$\varepsilon \ge 0$ satisfying $\|\varphi'(t) - \varphi(t)\| \le \varepsilon$ for all
$t \le 0$, every step size $h \in (0, \varepsilon_1)$, positive grid delay multiple $m > 0$, and
grid index $n$ with $n h \le T$ satisfy
$\|\mathrm{method}(\varphi, h, m, n) - \mathrm{method}(\varphi', h, m, n)\|
\le k \varepsilon$. -/
@[expose]
def IsZeroStableOn (method : (ℝ → E) → ℝ → ℕ → ℕ → E) (T : ℝ) (φ : ℝ → E) : Prop :=
  ∃ k > 0, ∃ ε₁ > 0, ∀ (φ' : ℝ → E) (ε : ℝ),
    0 ≤ ε → (∀ t ≤ 0, ‖φ' t - φ t‖ ≤ ε) →
    ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
      ‖method φ h m n - method φ' h m n‖ ≤ k * ε

/-- Definitional unfolding of `IsZeroStableOn`. -/
theorem isZeroStableOn_def (method : (ℝ → E) → ℝ → ℕ → ℕ → E) (T : ℝ) (φ : ℝ → E) :
    IsZeroStableOn method T φ =
      (∃ k > 0, ∃ ε₁ > 0, ∀ (φ' : ℝ → E) (ε : ℝ),
        0 ≤ ε → (∀ t ≤ 0, ‖φ' t - φ t‖ ≤ ε) →
        ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
          ‖method φ h m n - method φ' h m n‖ ≤ k * ε) :=
  rfl

/-- Equivalent logical characterization of `IsZeroStableOn`. -/
@[simp, grind =]
theorem isZeroStableOn_iff {method : (ℝ → E) → ℝ → ℕ → ℕ → E} {T : ℝ} {φ : ℝ → E} :
    IsZeroStableOn method T φ ↔
      ∃ k > 0, ∃ ε₁ > 0, ∀ (φ' : ℝ → E) (ε : ℝ),
        0 ≤ ε → (∀ t ≤ 0, ‖φ' t - φ t‖ ≤ ε) →
        ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
          ‖method φ h m n - method φ' h m n‖ ≤ k * ε :=
  Iff.rfl

/-- Monotonicity of `IsZeroStableOn` under shrinking the time horizon $T' \le T$. -/
theorem IsZeroStableOn.mono {method : (ℝ → E) → ℝ → ℕ → ℕ → E} {T T' : ℝ} {φ : ℝ → E}
    (h : IsZeroStableOn method T φ) (hT : T' ≤ T) :
    IsZeroStableOn method T' φ := by
  rcases h with ⟨k, hk, ε₁, hε₁, hstab⟩
  exact ⟨k, hk, ε₁, hε₁, fun φ' ε hε hφ _ hh _ hm _ hn ↦
    hstab φ' ε hε hφ hh hm (hn.trans hT)⟩

/-- Error-transfer estimate relative to any reference trajectory $y \colon \mathbb{R} \to E$: if
`method` satisfies `IsZeroStableOn method T φ`, then perturbed approximations deviate from
$y(t_n)$ by at most the unperturbed discretization error plus $k \varepsilon$. -/
theorem IsZeroStableOn.exists_norm_exact_sub_le {method : (ℝ → E) → ℝ → ℕ → ℕ → E} {T : ℝ}
    {φ : ℝ → E} (h : IsZeroStableOn method T φ) :
    ∃ k > 0, ∃ ε₁ > 0, ∀ (y φ' : ℝ → E) (ε : ℝ),
      0 ≤ ε → (∀ t ≤ 0, ‖φ' t - φ t‖ ≤ ε) →
      ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
        ‖y (gridTime h n) - method φ' h m n‖ ≤
          ‖y (gridTime h n) - method φ h m n‖ + k * ε := by
  rcases h with ⟨k, hk, ε₁, hε₁, hstab⟩
  refine ⟨k, hk, ε₁, hε₁, fun y φ' ε hε hφ {h} hh {m} hm {n} hn ↦ ?_⟩
  rw [← sub_add_sub_cancel (y (gridTime h n)) (method φ h m n) (method φ' h m n)]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hstab φ' ε hε hφ hh hm hn))

/-- Point-initial-value zero-stability on horizon $[0, T]$ at history $\varphi$: there exist
constants $k > 0$ and $\varepsilon_1 > 0$ such that whenever $\varphi'(t) = \varphi(t)$ for
all $t < 0$ and $\varphi'(0) = \varphi(0) + \varepsilon_0$ with
$\|\varepsilon_0\| \le \varepsilon$, every $h \in (0, \varepsilon_1)$, $m > 0$, and $n$ with
$n h \le T$ satisfy
$\|\mathrm{method}(\varphi, h, m, n) - \mathrm{method}(\varphi', h, m, n)\|
\le k \varepsilon$. -/
@[expose]
def IsZeroStablePerturbInit (method : (ℝ → E) → ℝ → ℕ → ℕ → E) (T : ℝ) (φ : ℝ → E) : Prop :=
  ∃ k > 0, ∃ ε₁ > 0, ∀ (φ' : ℝ → E) (ε₀ : E) (ε : ℝ),
    (∀ t < 0, φ' t = φ t) → φ' 0 = φ 0 + ε₀ → ‖ε₀‖ ≤ ε →
    ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
      ‖method φ h m n - method φ' h m n‖ ≤ k * ε

/-- Definitional unfolding of `IsZeroStablePerturbInit`. -/
theorem isZeroStablePerturbInit_def (method : (ℝ → E) → ℝ → ℕ → ℕ → E) (T : ℝ) (φ : ℝ → E) :
    IsZeroStablePerturbInit method T φ =
      (∃ k > 0, ∃ ε₁ > 0, ∀ (φ' : ℝ → E) (ε₀ : E) (ε : ℝ),
        (∀ t < 0, φ' t = φ t) → φ' 0 = φ 0 + ε₀ → ‖ε₀‖ ≤ ε →
        ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
          ‖method φ h m n - method φ' h m n‖ ≤ k * ε) :=
  rfl

/-- Equivalent logical characterization of `IsZeroStablePerturbInit`. -/
@[simp, grind =]
theorem isZeroStablePerturbInit_iff {method : (ℝ → E) → ℝ → ℕ → ℕ → E} {T : ℝ} {φ : ℝ → E} :
    IsZeroStablePerturbInit method T φ ↔
      ∃ k > 0, ∃ ε₁ > 0, ∀ (φ' : ℝ → E) (ε₀ : E) (ε : ℝ),
        (∀ t < 0, φ' t = φ t) → φ' 0 = φ 0 + ε₀ → ‖ε₀‖ ≤ ε →
        ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
          ‖method φ h m n - method φ' h m n‖ ≤ k * ε :=
  Iff.rfl

/-- Full-history zero-stability (`IsZeroStableOn`) implies point-initial-value zero-stability
(`IsZeroStablePerturbInit`) with the same stability constants. -/
theorem IsZeroStablePerturbInit.of_history_bound {method : (ℝ → E) → ℝ → ℕ → ℕ → E}
    {T : ℝ} {φ : ℝ → E} (h : IsZeroStableOn method T φ) :
    IsZeroStablePerturbInit method T φ := by
  rcases h with ⟨k, hk, ε₁, hε₁, hstab⟩
  refine ⟨k, hk, ε₁, hε₁, fun φ' ε₀ ε hlt hzero hε₀ _ hh _ hm _ hn ↦ ?_⟩
  have hε : 0 ≤ ε := (norm_nonneg ε₀).trans hε₀
  refine hstab φ' ε hε (fun t ht ↦ ?_) hh hm hn
  rcases ht.lt_or_eq with ht_neg | rfl
  · rw [hlt t ht_neg, sub_self, norm_zero]
    exact hε
  · rw [hzero, add_sub_cancel_left]
    exact hε₀

/-- Monotonicity of `IsZeroStablePerturbInit` under shrinking the time horizon $T' \le T$. -/
theorem IsZeroStablePerturbInit.mono {method : (ℝ → E) → ℝ → ℕ → ℕ → E} {T T' : ℝ} {φ : ℝ → E}
    (h : IsZeroStablePerturbInit method T φ) (hT : T' ≤ T) :
    IsZeroStablePerturbInit method T' φ := by
  rcases h with ⟨k, hk, ε₁, hε₁, hstab⟩
  exact ⟨k, hk, ε₁, hε₁, fun φ' ε₀ ε hlt hzero hε₀ _ hh _ hm _ hn ↦
    hstab φ' ε₀ ε hlt hzero hε₀ hh hm (hn.trans hT)⟩

end ZeroStabilityDefs

/-! ### 2. Stepwise Lipschitz Perturbation and Uniform Boundedness Estimates -/

section StepPerturbationBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper Lipschitz perturbation estimate for the two-stage NIM implicit readout
$z + s \cdot f(t_1, z + s \cdot f(t_1, z, u), u)$ at $t_1 \in [0, T]$. -/
private lemma norm_twoStageUpdate_sub_le {f : ℝ → E → E → E} {T L₁ L₂ s t₁ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) (ht₁ : t₁ ∈ Icc 0 T) (z₁ z₂ u₁ u₂ : E) :
    ‖(z₁ + s • f t₁ (z₁ + s • f t₁ z₁ u₁) u₁) -
        (z₂ + s • f t₁ (z₂ + s • f t₁ z₂ u₂) u₂)‖ ≤
      (1 + |s| * L₁ + s ^ 2 * L₁ ^ 2) * ‖z₁ - z₂‖ +
        (|s| * L₂ + s ^ 2 * L₁ * L₂) * ‖u₁ - u₂‖ := by
  have hL₁ : 0 ≤ L₁ := hf.nonneg_left
  let w₁ : E := z₁ + s • f t₁ z₁ u₁
  let w₂ : E := z₂ + s • f t₁ z₂ u₂
  have hw_eq : w₁ - w₂ = (z₁ - z₂) + s • (f t₁ z₁ u₁ - f t₁ z₂ u₂) := by
    dsimp [w₁, w₂]; rw [smul_sub]; abel
  have hw : ‖w₁ - w₂‖ ≤ (1 + |s| * L₁) * ‖z₁ - z₂‖ + |s| * L₂ * ‖u₁ - u₂‖ := by
    calc ‖w₁ - w₂‖
      _ = ‖(z₁ - z₂) + s • (f t₁ z₁ u₁ - f t₁ z₂ u₂)‖ := congrArg norm hw_eq
      _ ≤ ‖z₁ - z₂‖ + |s| * ‖f t₁ z₁ u₁ - f t₁ z₂ u₂‖ := by
        simpa [norm_smul] using norm_add_le (z₁ - z₂) (s • (f t₁ z₁ u₁ - f t₁ z₂ u₂))
      _ ≤ ‖z₁ - z₂‖ + |s| * (L₁ * ‖z₁ - z₂‖ + L₂ * ‖u₁ - u₂‖) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hf.norm_sub_le ht₁ z₁ z₂ u₁ u₂) (abs_nonneg s))
      _ = (1 + |s| * L₁) * ‖z₁ - z₂‖ + |s| * L₂ * ‖u₁ - u₂‖ := by ring
  have hstep_eq :
      (z₁ + s • f t₁ w₁ u₁) - (z₂ + s • f t₁ w₂ u₂) =
        (z₁ - z₂) + s • (f t₁ w₁ u₁ - f t₁ w₂ u₂) := by
    rw [smul_sub]; abel
  calc ‖(z₁ + s • f t₁ w₁ u₁) - (z₂ + s • f t₁ w₂ u₂)‖
    _ = ‖(z₁ - z₂) + s • (f t₁ w₁ u₁ - f t₁ w₂ u₂)‖ := congrArg norm hstep_eq
    _ ≤ ‖z₁ - z₂‖ + |s| * ‖f t₁ w₁ u₁ - f t₁ w₂ u₂‖ := by
      simpa [norm_smul] using norm_add_le (z₁ - z₂) (s • (f t₁ w₁ u₁ - f t₁ w₂ u₂))
    _ ≤ ‖z₁ - z₂‖ + |s| * (L₁ * ‖w₁ - w₂‖ + L₂ * ‖u₁ - u₂‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf.norm_sub_le ht₁ w₁ w₂ u₁ u₂) (abs_nonneg s))
    _ ≤ ‖z₁ - z₂‖ +
        |s| * (L₁ * ((1 + |s| * L₁) * ‖z₁ - z₂‖ + |s| * L₂ * ‖u₁ - u₂‖) + L₂ * ‖u₁ - u₂‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hw hL₁) le_rfl) (abs_nonneg s))
    _ = (1 + |s| * L₁ + |s| ^ 2 * L₁ ^ 2) * ‖z₁ - z₂‖ +
          (|s| * L₂ + |s| ^ 2 * L₁ * L₂) * ‖u₁ - u₂‖ := by ring
    _ = (1 + |s| * L₁ + s ^ 2 * L₁ ^ 2) * ‖z₁ - z₂‖ +
          (|s| * L₂ + s ^ 2 * L₁ * L₂) * ‖u₁ - u₂‖ := by rw [sq_abs]

/-- **Delay-coupled one-step perturbation bound at $\theta = 1$**: for $h \ge 0$,
`IsDelayLipschitzOn f T L₁ L₂`, and $t_1 \in [0, T]$, the improved implicit Euler step satisfies
$$\|\Phi_1(y_1, u_0, u_1) - \Phi_1(y_2, u_0', u_1')\| \le
  (1 + h L_1 + h^2 L_1^2)\|y_1 - y_2\| + (h L_2 + h^2 L_1 L_2)\|u_1 - u_1'\|.$$ -/
theorem norm_delayThetaStep_one_sub_le {f : ℝ → E → E → E} {T L₁ L₂ h t₁ : ℝ}
    (hh : 0 ≤ h) (hf : IsDelayLipschitzOn f T L₁ L₂) (ht₁ : t₁ ∈ Icc 0 T) (t₀ : ℝ)
    (y₁ y₂ u₀ u₀' u₁ u₁' : E) :
    ‖delayThetaStep f h 1 t₀ t₁ y₁ u₀ u₁ - delayThetaStep f h 1 t₀ t₁ y₂ u₀' u₁'‖ ≤
      (1 + h * L₁ + h ^ 2 * L₁ ^ 2) * ‖y₁ - y₂‖ +
        (h * L₂ + h ^ 2 * L₁ * L₂) * ‖u₁ - u₁'‖ := by
  rw [delayThetaStep_one, delayThetaStep_one]
  simpa [abs_of_nonneg hh] using
    norm_twoStageUpdate_sub_le (s := h) hf ht₁ y₁ y₂ u₁ u₁'

/-- **Fixed-delay one-step perturbation bound at $\theta = 1$**: when the delayed state arguments
coincide ($u_1' = u_1$), $h \ge 0$, `IsDelayLipschitzOn f T L₁ L₂`, and $t_1 \in [0, T]$,
$$\|\Phi_1(y_1, u_0, u_1) - \Phi_1(y_2, u_0', u_1)\| \le
  (1 + h L_1 + h^2 L_1^2)\|y_1 - y_2\|.$$ -/
theorem norm_delayThetaStep_one_sub_fixedDelay_le {f : ℝ → E → E → E} {T L₁ L₂ h t₁ : ℝ}
    (hh : 0 ≤ h) (hf : IsDelayLipschitzOn f T L₁ L₂) (ht₁ : t₁ ∈ Icc 0 T) (t₀ : ℝ)
    (y₁ y₂ u₀ u₀' u₁ : E) :
    ‖delayThetaStep f h 1 t₀ t₁ y₁ u₀ u₁ - delayThetaStep f h 1 t₀ t₁ y₂ u₀' u₁‖ ≤
      (1 + h * L₁ + h ^ 2 * L₁ ^ 2) * ‖y₁ - y₂‖ := by
  have hbound := norm_delayThetaStep_one_sub_le hh hf ht₁ t₀ y₁ y₂ u₀ u₀' u₁ u₁
  simpa using hbound

/-- **General one-step perturbation bound for arbitrary $\theta \in \mathbb{R}$**: for $h \ge 0$,
`IsDelayLipschitzOn f T L₁ L₂`, and $t_0, t_1 \in [0, T]$, `delayThetaStep` satisfies the joint
Lipschitz perturbation bound in $(y_0, u_0, u_1)$. -/
theorem norm_delayThetaStep_sub_le {f : ℝ → E → E → E} {T L₁ L₂ h t₀ t₁ : ℝ}
    (hh : 0 ≤ h) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (ht₀ : t₀ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (θ : ℝ)
    (y₁ y₂ u₀ u₀' u₁ u₁' : E) :
    ‖delayThetaStep f h θ t₀ t₁ y₁ u₀ u₁ - delayThetaStep f h θ t₀ t₁ y₂ u₀' u₁'‖ ≤
      (1 + h * |θ| * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (1 + h * |1 - θ| * L₁) * ‖y₁ - y₂‖ +
        (1 + h * |θ| * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (h * |1 - θ| * L₂) * ‖u₀ - u₀'‖ +
        (h * |θ| + h ^ 2 * θ ^ 2 * L₁) * L₂ * ‖u₁ - u₁'‖ := by
  have hL₁ : 0 ≤ L₁ := hf.nonneg_left
  let z₁ : E := y₁ + (h * (1 - θ)) • f t₀ y₁ u₀
  let z₂ : E := y₂ + (h * (1 - θ)) • f t₀ y₂ u₀'
  have hz_eq : z₁ - z₂ = (y₁ - y₂) + (h * (1 - θ)) • (f t₀ y₁ u₀ - f t₀ y₂ u₀') := by
    dsimp [z₁, z₂]; rw [smul_sub]; abel
  have hz : ‖z₁ - z₂‖ ≤
      (1 + h * |1 - θ| * L₁) * ‖y₁ - y₂‖ + (h * |1 - θ| * L₂) * ‖u₀ - u₀'‖ := by
    calc ‖z₁ - z₂‖
      _ = ‖(y₁ - y₂) + (h * (1 - θ)) • (f t₀ y₁ u₀ - f t₀ y₂ u₀')‖ := congrArg norm hz_eq
      _ ≤ ‖y₁ - y₂‖ + (h * |1 - θ|) * ‖f t₀ y₁ u₀ - f t₀ y₂ u₀'‖ := by
        simpa [norm_smul, abs_mul, abs_of_nonneg hh] using
          norm_add_le (y₁ - y₂) ((h * (1 - θ)) • (f t₀ y₁ u₀ - f t₀ y₂ u₀'))
      _ ≤ ‖y₁ - y₂‖ + (h * |1 - θ|) * (L₁ * ‖y₁ - y₂‖ + L₂ * ‖u₀ - u₀'‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hf.norm_sub_le ht₀ y₁ y₂ u₀ u₀') (by positivity))
      _ = (1 + h * |1 - θ| * L₁) * ‖y₁ - y₂‖ + (h * |1 - θ| * L₂) * ‖u₀ - u₀'‖ := by ring
  have htwo := norm_twoStageUpdate_sub_le (s := h * θ) hf ht₁ z₁ z₂ u₁ u₁'
  rw [abs_mul, abs_of_nonneg hh, mul_pow] at htwo
  have hexp₁ : delayThetaStep f h θ t₀ t₁ y₁ u₀ u₁ =
      z₁ + (h * θ) • f t₁ (z₁ + (h * θ) • f t₁ z₁ u₁) u₁ := by
    rw [delayThetaStep_eq_expanded]
  have hexp₂ : delayThetaStep f h θ t₀ t₁ y₂ u₀' u₁' =
      z₂ + (h * θ) • f t₁ (z₂ + (h * θ) • f t₁ z₂ u₁') u₁' := by
    rw [delayThetaStep_eq_expanded]
  rw [hexp₁, hexp₂]
  have hcoeff_nonneg : 0 ≤ 1 + h * |θ| * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2 := by positivity
  calc ‖(z₁ + (h * θ) • f t₁ (z₁ + (h * θ) • f t₁ z₁ u₁) u₁) -
        (z₂ + (h * θ) • f t₁ (z₂ + (h * θ) • f t₁ z₂ u₁') u₁')‖
    _ ≤ (1 + h * |θ| * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * ‖z₁ - z₂‖ +
          (h * |θ| * L₂ + h ^ 2 * θ ^ 2 * L₁ * L₂) * ‖u₁ - u₁'‖ := htwo
    _ ≤ (1 + h * |θ| * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) *
          ((1 + h * |1 - θ| * L₁) * ‖y₁ - y₂‖ + (h * |1 - θ| * L₂) * ‖u₀ - u₀'‖) +
          (h * |θ| * L₂ + h ^ 2 * θ ^ 2 * L₁ * L₂) * ‖u₁ - u₁'‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hz hcoeff_nonneg) le_rfl
    _ = (1 + h * |θ| * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (1 + h * |1 - θ| * L₁) * ‖y₁ - y₂‖ +
          (1 + h * |θ| * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (h * |1 - θ| * L₂) * ‖u₀ - u₀'‖ +
          (h * |θ| + h ^ 2 * θ ^ 2 * L₁) * L₂ * ‖u₁ - u₁'‖ := by ring

/-- **Explicit Euler ($\theta = 0$) one-step perturbation bound**: for $h \ge 0$,
`IsDelayLipschitzOn f T L₁ L₂`, and $t_0 \in [0, T]$,
$$\|\Phi_0(y_1, u_0, u_1) - \Phi_0(y_2, u_0', u_1')\| \le
  (1 + h L_1)\|y_1 - y_2\| + h L_2 \|u_0 - u_0'\|.$$ -/
theorem norm_delayThetaStep_zero_sub_le {f : ℝ → E → E → E} {T L₁ L₂ h t₀ : ℝ}
    (hh : 0 ≤ h) (hf : IsDelayLipschitzOn f T L₁ L₂) (ht₀ : t₀ ∈ Icc 0 T) (t₁ : ℝ)
    (y₁ y₂ u₀ u₀' u₁ u₁' : E) :
    ‖delayThetaStep f h 0 t₀ t₁ y₁ u₀ u₁ - delayThetaStep f h 0 t₀ t₁ y₂ u₀' u₁'‖ ≤
      (1 + h * L₁) * ‖y₁ - y₂‖ + h * L₂ * ‖u₀ - u₀'‖ := by
  rw [delayThetaStep_zero, delayThetaStep_zero]
  have heq : (y₁ + h • f t₀ y₁ u₀) - (y₂ + h • f t₀ y₂ u₀') =
      (y₁ - y₂) + h • (f t₀ y₁ u₀ - f t₀ y₂ u₀') := by
    rw [smul_sub]; abel
  calc ‖(y₁ + h • f t₀ y₁ u₀) - (y₂ + h • f t₀ y₂ u₀')‖
    _ = ‖(y₁ - y₂) + h • (f t₀ y₁ u₀ - f t₀ y₂ u₀')‖ := congrArg norm heq
    _ ≤ ‖y₁ - y₂‖ + h * ‖f t₀ y₁ u₀ - f t₀ y₂ u₀'‖ := by
      simpa [norm_smul, abs_of_nonneg hh] using
        norm_add_le (y₁ - y₂) (h • (f t₀ y₁ u₀ - f t₀ y₂ u₀'))
    _ ≤ ‖y₁ - y₂‖ + h * (L₁ * ‖y₁ - y₂‖ + L₂ * ‖u₀ - u₀'‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf.norm_sub_le ht₀ y₁ y₂ u₀ u₀') hh)
    _ = (1 + h * L₁) * ‖y₁ - y₂‖ + h * L₂ * ‖u₀ - u₀'‖ := by ring

/-- **Uniform trajectory boundedness under bounded vector fields**: if $\|f(t, x, u)\| \le M$ on
$[0, T] \times E \times E$ with $M \ge 0$, then for every $h \ge 0$, $m > 0$,
$\theta \in \mathbb{R}$, and $n \in \mathbb{N}$ with $n h \le T$,
$$\|y_n\| \le \|\varphi(0)\| + (|1 - \theta| + |\theta|) T M.$$ -/
theorem norm_delayThetaSeq_le_of_bounded {f : ℝ → E → E → E} {T M h : ℝ} (φ : ℝ → E)
    {m : ℕ} (θ : ℝ) (hh : 0 ≤ h) (hm : 0 < m) (hM0 : 0 ≤ M)
    (hf_bdd : ∀ t ∈ Icc 0 T, ∀ x u : E, ‖f t x u‖ ≤ M) {n : ℕ} (hn : (n : ℝ) * h ≤ T) :
    ‖delayThetaSeq f φ h m θ n‖ ≤ ‖φ 0‖ + (|1 - θ| + |θ|) * T * M := by
  have hstep_bound : ∀ k : ℕ, k ≤ n →
      ‖delayThetaSeq f φ h m θ k‖ ≤ ‖φ 0‖ + (k : ℝ) * h * (|1 - θ| + |θ|) * M := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ n := Nat.le_of_succ_le hk
      have ht₁_le : ((j + 1 : ℕ) : ℝ) * h ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh).trans hn
      have ht₀_mem : gridTime h j ∈ Icc 0 T := by
        rw [gridTime_def]
        refine ⟨by positivity, ?_⟩
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hh).trans ht₁_le
      have ht₁_mem : gridTime h (j + 1) ∈ Icc 0 T := by
        rw [gridTime_def]
        exact ⟨by positivity, ht₁_le⟩
      let yj : E := delayThetaSeq f φ h m θ j
      let uj : E := delayApprox φ h m (delayThetaSeq f φ h m θ) j
      let uj1 : E := delayApprox φ h m (delayThetaSeq f φ h m θ) (j + 1)
      let k₁ : E := delayThetaK1 f (gridTime h j) yj uj
      let k₃ : E := delayThetaK3 f h θ (gridTime h j) (gridTime h (j + 1)) yj uj uj1
      have hk₁_le : ‖k₁‖ ≤ M := by
        dsimp [k₁]; rw [delayThetaK1_def]; exact hf_bdd _ ht₀_mem _ _
      have hk₃_le : ‖k₃‖ ≤ M := by
        dsimp [k₃]; rw [delayThetaK3_def]; exact hf_bdd _ ht₁_mem _ _
      rw [delayThetaSeq_succ f φ h hm θ j, delayThetaStep_def]
      change ‖yj + (h * (1 - θ)) • k₁ + (h * θ) • k₃‖ ≤ _
      calc ‖yj + (h * (1 - θ)) • k₁ + (h * θ) • k₃‖
        _ ≤ ‖yj‖ + (h * |1 - θ|) * ‖k₁‖ + (h * |θ|) * ‖k₃‖ := by
          have htri1 := norm_add_le (yj + (h * (1 - θ)) • k₁) ((h * θ) • k₃)
          have htri2 := norm_add_le yj ((h * (1 - θ)) • k₁)
          simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh] at htri1 htri2
          linarith
        _ ≤ (‖φ 0‖ + (j : ℝ) * h * (|1 - θ| + |θ|) * M) +
              (h * |1 - θ|) * M + (h * |θ|) * M :=
          add_le_add (add_le_add (ih hj_le)
            (mul_le_mul_of_nonneg_left hk₁_le (by positivity)))
            (mul_le_mul_of_nonneg_left hk₃_le (by positivity))
        _ = ‖φ 0‖ + ((j + 1 : ℕ) : ℝ) * h * (|1 - θ| + |θ|) * M := by push_cast; ring
  calc ‖delayThetaSeq f φ h m θ n‖
    _ ≤ ‖φ 0‖ + (n : ℝ) * h * (|1 - θ| + |θ|) * M := hstep_bound n le_rfl
    _ = ‖φ 0‖ + (|1 - θ| + |θ|) * ((n : ℝ) * h) * M := by ring
    _ ≤ ‖φ 0‖ + (|1 - θ| + |θ|) * T * M := by
      gcongr

end StepPerturbationBounds

/-! ### 3. Discrete Delay Grönwall Bounds and Zero-Stability Theorems -/

section StabilityRate

/-- Exponential perturbation growth rate of the NIM $\theta$-method family on step sizes
$h \in (0, 1)$ under current-state and delayed-state Lipschitz constants $L_1, L_2$:
$$C_\theta(L_1, L_2) = (L_1 + L_2)\bigl(|\theta| + \theta^2 L_1 +
  (1 + |\theta| L_1 + \theta^2 L_1^2)|1 - \theta|\bigr).$$ -/
def delayThetaStabilityRate (L₁ L₂ θ : ℝ) : ℝ :=
  (L₁ + L₂) * (|θ| + θ ^ 2 * L₁ + (1 + |θ| * L₁ + θ ^ 2 * L₁ ^ 2) * |1 - θ|)

/-- Definitional unfolding of `delayThetaStabilityRate`. -/
theorem delayThetaStabilityRate_def (L₁ L₂ θ : ℝ) :
    delayThetaStabilityRate L₁ L₂ θ =
      (L₁ + L₂) * (|θ| + θ ^ 2 * L₁ + (1 + |θ| * L₁ + θ ^ 2 * L₁ ^ 2) * |1 - θ|) := by
  rfl

/-- At $\theta = 1$, `delayThetaStabilityRate L₁ L₂ 1 = (L₁ + L₂) * (1 + L₁)`. -/
@[simp, grind =]
theorem delayThetaStabilityRate_one (L₁ L₂ : ℝ) :
    delayThetaStabilityRate L₁ L₂ 1 = (L₁ + L₂) * (1 + L₁) := by
  simp [delayThetaStabilityRate]

/-- At $\theta = 0$, `delayThetaStabilityRate L₁ L₂ 0 = L₁ + L₂`. -/
@[simp, grind =]
theorem delayThetaStabilityRate_zero (L₁ L₂ : ℝ) :
    delayThetaStabilityRate L₁ L₂ 0 = L₁ + L₂ := by
  simp [delayThetaStabilityRate]

/-- Simplified polynomial form of `delayThetaStabilityRate` when $\theta \in [0, 1]$:
`delayThetaStabilityRate L₁ L₂ θ = (L₁ + L₂) * (1 + θ * L₁ + θ ^ 2 * (1 - θ) * L₁ ^ 2)`. -/
theorem delayThetaStabilityRate_of_mem_Icc (L₁ L₂ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    delayThetaStabilityRate L₁ L₂ θ =
      (L₁ + L₂) * (1 + θ * L₁ + θ ^ 2 * (1 - θ) * L₁ ^ 2) := by
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  rw [delayThetaStabilityRate_def, abs_of_nonneg hθ.1, abs_of_nonneg h1]
  ring

/-- Nonnegativity of `delayThetaStabilityRate` whenever $L_1 \ge 0$ and $L_2 \ge 0$. -/
theorem delayThetaStabilityRate_nonneg {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (θ : ℝ) :
    0 ≤ delayThetaStabilityRate L₁ L₂ θ := by
  rw [delayThetaStabilityRate_def]
  positivity

end StabilityRate

section TrajectoryZeroStability

variable {E : Type*} [NormedAddCommGroup E]

/-- Helper bound for `delayApprox` perturbations against a nondecreasing discrete envelope $B$. -/
private lemma norm_delayApprox_sub_le_of_prefix {φ φ' : ℝ → E} {h ε : ℝ} {m k : ℕ}
    {y y' : ℕ → E} {B : ℕ → ℝ} (hh : 0 ≤ h)
    (hφ : ∀ t ∈ Icc (-(m : ℝ) * h) 0, ‖φ' t - φ t‖ ≤ ε)
    (hε_le : ε ≤ B k) {idx : ℕ} (hidx_sub : m ≤ idx → idx - m ≤ k)
    (hrec : ∀ j ≤ k, ‖y j - y' j‖ ≤ B j) (hB_mono : ∀ j ≤ k, B j ≤ B k) :
    ‖delayApprox φ h m y idx - delayApprox φ' h m y' idx‖ ≤ B k := by
  by_cases hge : m ≤ idx
  · rw [delayApprox_of_ge φ h y hge, delayApprox_of_ge φ' h y' hge]
    exact (hrec (idx - m) (hidx_sub hge)).trans (hB_mono (idx - m) (hidx_sub hge))
  · have hlt : idx < m := lt_of_not_ge hge
    rw [delayApprox_of_lt φ h y hlt, delayApprox_of_lt φ' h y' hlt, norm_sub_rev]
    exact (hφ _ (delayApprox_time_mem_Icc_of_lt hh hlt)).trans hε_le

variable [NormedSpace ℝ E]

/-- **Explicit finite-horizon perturbation bound for arbitrary $\theta \in \mathbb{R}$**: if
`IsDelayLipschitzOn f T L₁ L₂`, $\varepsilon \ge 0$, $h \in (0, 1)$, $m > 0$,
$\|\varphi'(t) - \varphi(t)\| \le \varepsilon$ on $[-m h, 0]$, and $n h \le T$, then
$$\|y_n - y'_n\| \le \exp\bigl(T \cdot C_\theta(L_1, L_2)\bigr) \, \varepsilon.$$ -/
theorem delayThetaSeq_perturbation_le {f : ℝ → E → E → E} {T L₁ L₂ : ℝ} (θ : ℝ)
    (hf : IsDelayLipschitzOn f T L₁ L₂) {φ φ' : ℝ → E} {ε : ℝ} (hε : 0 ≤ ε)
    {h : ℝ} (hh : h ∈ Ioo 0 1) {m : ℕ} (hm : 0 < m)
    (hφ : ∀ t ∈ Icc (-(m : ℝ) * h) 0, ‖φ' t - φ t‖ ≤ ε)
    {n : ℕ} (hn : (n : ℝ) * h ≤ T) :
    ‖delayThetaSeq f φ h m θ n - delayThetaSeq f φ' h m θ n‖ ≤
      Real.exp (T * delayThetaStabilityRate L₁ L₂ θ) * ε := by
  have hh0 : 0 ≤ h := hh.1.le
  have hh1 : 0 ≤ 1 - h := sub_nonneg.mpr hh.2.le
  have hL₁ : 0 ≤ L₁ := hf.nonneg_left
  have hL₂ : 0 ≤ L₂ := hf.nonneg_right
  let C : ℝ := delayThetaStabilityRate L₁ L₂ θ
  have hC : 0 ≤ C := delayThetaStabilityRate_nonneg hL₁ hL₂ θ
  let r : ℝ := 1 + h * C
  have hr1 : 1 ≤ r := le_add_of_nonneg_right (mul_nonneg hh0 hC)
  let B : ℕ → ℝ := fun k ↦ r ^ k * ε
  have hB_mono : ∀ {i j : ℕ}, i ≤ j → B i ≤ B j := fun hij ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr1 hij) hε
  have hrec : ∀ k : ℕ, k ≤ n → ∀ j ≤ k,
      ‖delayThetaSeq f φ h m θ j - delayThetaSeq f φ' h m θ j‖ ≤ B j := by
    intro k hk
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      rw [delayThetaSeq_zero, delayThetaSeq_zero, norm_sub_rev]
      have hm0 : -(m : ℝ) * h ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      simpa [B] using hφ 0 ⟨hm0, le_rfl⟩
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have ihk := ih hk_le
      intro j hj
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact ihk j hjk
      · have ht₁_le : ((k + 1 : ℕ) : ℝ) * h ≤ T :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh0).trans hn
        have ht₀_mem : gridTime h k ∈ Icc 0 T := by
          rw [gridTime_def]
          refine ⟨by positivity, ?_⟩
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hh0).trans ht₁_le
        have ht₁_mem : gridTime h (k + 1) ∈ Icc 0 T := by
          rw [gridTime_def]
          exact ⟨by positivity, ht₁_le⟩
        have hε_Bk : ε ≤ B k := by simpa [B] using hB_mono (Nat.zero_le k)
        have hu₀ :
            ‖delayApprox φ h m (delayThetaSeq f φ h m θ) k -
                delayApprox φ' h m (delayThetaSeq f φ' h m θ) k‖ ≤ B k :=
          norm_delayApprox_sub_le_of_prefix hh0 hφ hε_Bk (fun _ ↦ Nat.sub_le k m)
            ihk (fun i hi ↦ hB_mono hi)
        have hu₁ :
            ‖delayApprox φ h m (delayThetaSeq f φ h m θ) (k + 1) -
                delayApprox φ' h m (delayThetaSeq f φ' h m θ) (k + 1)‖ ≤ B k :=
          norm_delayApprox_sub_le_of_prefix hh0 hφ hε_Bk (fun _ ↦ by omega)
            ihk (fun i hi ↦ hB_mono hi)
        have hyk : ‖delayThetaSeq f φ h m θ k - delayThetaSeq f φ' h m θ k‖ ≤ B k :=
          ihk k le_rfl
        rw [delayThetaSeq_succ f φ h hm θ k, delayThetaSeq_succ f φ' h hm θ k]
        have hstep := norm_delayThetaStep_sub_le hh0 hf ht₀_mem ht₁_mem θ
          (delayThetaSeq f φ h m θ k) (delayThetaSeq f φ' h m θ k)
          (delayApprox φ h m (delayThetaSeq f φ h m θ) k)
          (delayApprox φ' h m (delayThetaSeq f φ' h m θ) k)
          (delayApprox φ h m (delayThetaSeq f φ h m θ) (k + 1))
          (delayApprox φ' h m (delayThetaSeq f φ' h m θ) (k + 1))
        let a : ℝ := |1 - θ|
        let b : ℝ := |θ|
        have ha : 0 ≤ a := abs_nonneg _
        have hb : 0 ≤ b := abs_nonneg _
        have hb_sq : b ^ 2 = θ ^ 2 := sq_abs θ
        have hfactor_le :
            (1 + h * b * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (1 + h * a * L₁) +
              (1 + h * b * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (h * a * L₂) +
              (h * b + h ^ 2 * θ ^ 2 * L₁) * L₂ ≤ r := by
          have hdiff :
              r - ((1 + h * b * L₁ + h ^ 2 * b ^ 2 * L₁ ^ 2) * (1 + h * a * L₁) +
                (1 + h * b * L₁ + h ^ 2 * b ^ 2 * L₁ ^ 2) * (h * a * L₂) +
                (h * b + h ^ 2 * b ^ 2 * L₁) * L₂) =
                h * (1 - h) * (L₁ + L₂) * L₁ * (b ^ 2 + a * b + (1 + h) * a * b ^ 2 * L₁) := by
            dsimp [r, C]
            rw [delayThetaStabilityRate_def, ← hb_sq]
            change (1 + h * ((L₁ + L₂) * (b + b ^ 2 * L₁ + (1 + b * L₁ + b ^ 2 * L₁ ^ 2) * a))) -
              ((1 + h * b * L₁ + h ^ 2 * b ^ 2 * L₁ ^ 2) * (1 + h * a * L₁) +
                (1 + h * b * L₁ + h ^ 2 * b ^ 2 * L₁ ^ 2) * (h * a * L₂) +
                (h * b + h ^ 2 * b ^ 2 * L₁) * L₂) = _
            ring
          have hnonneg :
              0 ≤ h * (1 - h) * (L₁ + L₂) * L₁ * (b ^ 2 + a * b + (1 + h) * a * b ^ 2 * L₁) := by
            positivity
          rw [← hb_sq]
          linarith
        have hB_nonneg : 0 ≤ B k := mul_nonneg (pow_nonneg (by positivity) k) hε
        calc ‖delayThetaStep f h θ (gridTime h k) (gridTime h (k + 1))
              (delayThetaSeq f φ h m θ k)
              (delayApprox φ h m (delayThetaSeq f φ h m θ) k)
              (delayApprox φ h m (delayThetaSeq f φ h m θ) (k + 1)) -
            delayThetaStep f h θ (gridTime h k) (gridTime h (k + 1))
              (delayThetaSeq f φ' h m θ k)
              (delayApprox φ' h m (delayThetaSeq f φ' h m θ) k)
              (delayApprox φ' h m (delayThetaSeq f φ' h m θ) (k + 1))‖
          _ ≤ (1 + h * b * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (1 + h * a * L₁) * B k +
                (1 + h * b * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (h * a * L₂) * B k +
                (h * b + h ^ 2 * θ ^ 2 * L₁) * L₂ * B k :=
            hstep.trans (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hyk (by positivity))
              (mul_le_mul_of_nonneg_left hu₀ (by positivity)))
              (mul_le_mul_of_nonneg_left hu₁ (by positivity)))
          _ = ((1 + h * b * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (1 + h * a * L₁) +
                (1 + h * b * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2) * (h * a * L₂) +
                (h * b + h ^ 2 * θ ^ 2 * L₁) * L₂) * B k := by ring
          _ ≤ r * B k := mul_le_mul_of_nonneg_right hfactor_le hB_nonneg
          _ = B (k + 1) := by dsimp [B]; rw [pow_succ', mul_assoc]
  have hn_bound : ‖delayThetaSeq f φ h m θ n - delayThetaSeq f φ' h m θ n‖ ≤ r ^ n * ε :=
    hrec n le_rfl n le_rfl
  have hr_exp : r ^ n ≤ Real.exp (T * C) := by
    calc r ^ n
      _ ≤ (Real.exp (h * C)) ^ n := by
        gcongr
        dsimp [r]
        linarith [Real.add_one_le_exp (h * C)]
      _ = Real.exp (((n : ℝ) * h) * C) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (T * C) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hC)
  exact hn_bound.trans (mul_le_mul_of_nonneg_right hr_exp hε)

/-- **Explicit finite-horizon perturbation bound at $\theta = 1$**: if
`IsDelayLipschitzOn f T L₁ L₂`, $\varepsilon \ge 0$, $h \in (0, 1)$, $m > 0$,
$\|\varphi'(t) - \varphi(t)\| \le \varepsilon$ on $[-m h, 0]$, and $n h \le T$, then
$$\|y_n - y'_n\| \le \exp\bigl(T (L_1 + L_2)(1 + L_1)\bigr) \, \varepsilon.$$ -/
theorem delayThetaSeq_one_perturbation_le {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) {φ φ' : ℝ → E} {ε : ℝ} (hε : 0 ≤ ε)
    {h : ℝ} (hh : h ∈ Ioo 0 1) {m : ℕ} (hm : 0 < m)
    (hφ : ∀ t ∈ Icc (-(m : ℝ) * h) 0, ‖φ' t - φ t‖ ≤ ε)
    {n : ℕ} (hn : (n : ℝ) * h ≤ T) :
    ‖delayThetaSeq f φ h m 1 n - delayThetaSeq f φ' h m 1 n‖ ≤
      Real.exp (T * (L₁ + L₂) * (1 + L₁)) * ε := by
  simpa [mul_assoc] using delayThetaSeq_perturbation_le 1 hf hε hh hm hφ hn

/-- **History-interval zero-stability of the improved implicit Euler method ($\theta = 1$)**: under
`IsDelayLipschitzOn f T L₁ L₂`, there exist $k > 0$ and $\varepsilon_1 > 0$ bounding trajectory
perturbations by $k \varepsilon$ whenever $\|\varphi'(t) - \varphi(t)\| \le \varepsilon$ on
the active delay interval $[-m h, 0]$. -/
theorem thetaOne_zero_stable_history {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) (φ : ℝ → E) :
    ∃ k > 0, ∃ ε₁ > 0, ∀ (φ' : ℝ → E) (ε : ℝ), 0 ≤ ε →
      ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m →
        (∀ t ∈ Icc (-(m : ℝ) * h) 0, ‖φ' t - φ t‖ ≤ ε) →
        ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
          ‖delayThetaSeq f φ h m 1 n - delayThetaSeq f φ' h m 1 n‖ ≤ k * ε :=
  ⟨Real.exp (T * (L₁ + L₂) * (1 + L₁)), Real.exp_pos _, 1, zero_lt_one,
    fun _ _ hε _ hh _ hm hφ _ hn ↦ delayThetaSeq_one_perturbation_le hf hε hh hm hφ hn⟩

/-- **Zero-stability of the NIM $\theta$-method family for every $\theta \in \mathbb{R}$**: if
`IsDelayLipschitzOn f T L₁ L₂`, then `delayThetaSeq f · · · θ` satisfies `IsZeroStableOn` on
$[0, T]$ at any initial history $\varphi \colon \mathbb{R} \to E$. -/
theorem delayThetaSeq_zero_stable {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) (θ : ℝ) (φ : ℝ → E) :
    IsZeroStableOn (fun ψ h m n ↦ delayThetaSeq f ψ h m θ n) T φ :=
  ⟨Real.exp (T * delayThetaStabilityRate L₁ L₂ θ), Real.exp_pos _, 1, zero_lt_one,
    fun _ _ hε hφ _ hh _ hm _ hn ↦
      delayThetaSeq_perturbation_le θ hf hε hh hm (fun t ht ↦ hφ t ht.2) hn⟩

/-- Point-initial-value zero-stability (`IsZeroStablePerturbInit`) of the NIM $\theta$-method
family for every $\theta \in \mathbb{R}$ under `IsDelayLipschitzOn f T L₁ L₂`. -/
theorem isZeroStablePerturbInit_delayThetaSeq {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) (θ : ℝ) (φ : ℝ → E) :
    IsZeroStablePerturbInit (fun ψ h m n ↦ delayThetaSeq f ψ h m θ n) T φ :=
  .of_history_bound (delayThetaSeq_zero_stable hf θ φ)

/-- Full-history zero-stability (`IsZeroStableOn`) of the improved implicit Euler method
($\theta = 1$) under `IsDelayLipschitzOn f T L₁ L₂`. -/
theorem isZeroStableOn_delayThetaSeq_one {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) (φ : ℝ → E) :
    IsZeroStableOn (fun ψ h m n ↦ delayThetaSeq f ψ h m 1 n) T φ :=
  delayThetaSeq_zero_stable hf 1 φ

/-- **Zero-stability of the improved implicit Euler method ($\theta = 1$) under point initial
perturbations**: if `IsDelayLipschitzOn f T L₁ L₂`, then for every initial history
$\varphi \colon \mathbb{R} \to E$ there exist constants $k > 0$ and $\varepsilon_1 > 0$ such that
whenever $\varphi'(t) = \varphi(t)$ for all $t < 0$ and
$\varphi'(0) = \varphi(0) + \varepsilon_0$ with $\|\varepsilon_0\| \le \varepsilon$, every
$h \in (0, \varepsilon_1)$, $m > 0$, and $n$ with $n h \le T$ satisfy
$\|y_n - y'_n\| \le k \varepsilon$. -/
theorem thetaOne_zero_stable {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) (φ : ℝ → E) :
    ∃ k > 0, ∃ ε₁ > 0, ∀ (φ' : ℝ → E) (ε₀ : E) (ε : ℝ),
      (∀ t < 0, φ' t = φ t) → φ' 0 = φ 0 + ε₀ → ‖ε₀‖ ≤ ε →
      ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
        ‖delayThetaSeq f φ h m 1 n - delayThetaSeq f φ' h m 1 n‖ ≤ k * ε :=
  isZeroStablePerturbInit_delayThetaSeq hf 1 φ

end TrajectoryZeroStability

/-! ### 4. Concrete Nonlinear DDE Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Scalar bounded nonlinear DDE stability witness**: for the nonautonomous bounded nonlinear DDE
$y'(t) = \sin(t + y(t)) + \cos(y(t - \tau))$ with $\tau > 0$, $T \ge 0$, and continuous history
$\varphi$ on $[-\tau, 0]$, the IVP admits a unique classical solution $y$ bounded on $[-\tau, T]$,
and the improved implicit Euler method ($\theta = 1$) satisfies both `IsZeroStableOn` and
`IsZeroStablePerturbInit` on $[0, T]$ with explicit perturbation constant $e^{4 T}$. -/
theorem thetaOne_zero_stable_sin_cos {τ T : ℝ} {φ : ℝ → ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    (∃ y : ℝ → ℝ,
      IsDelayODESolOn τ (fun t x u ↦ Real.sin (t + x) + Real.cos u) φ T y ∧
      (∃ B : ℝ, ∀ t ∈ Icc (-τ) T, ‖y t‖ ≤ B)) ∧
    IsZeroStableOn
      (fun ψ h m n ↦ delayThetaSeq (fun t x u ↦ Real.sin (t + x) + Real.cos u) ψ h m 1 n) T φ ∧
    IsZeroStablePerturbInit
      (fun ψ h m n ↦ delayThetaSeq (fun t x u ↦ Real.sin (t + x) + Real.cos u) ψ h m 1 n) T φ ∧
    (∀ (φ' : ℝ → ℝ) (ε : ℝ), 0 ≤ ε →
      ∀ {h : ℝ}, h ∈ Ioo 0 1 → ∀ {m : ℕ}, 0 < m →
        (∀ t ∈ Icc (-(m : ℝ) * h) 0, ‖φ' t - φ t‖ ≤ ε) →
        ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
          ‖delayThetaSeq (fun t x u ↦ Real.sin (t + x) + Real.cos u) φ h m 1 n -
              delayThetaSeq (fun t x u ↦ Real.sin (t + x) + Real.cos u) φ' h m 1 n‖ ≤
            Real.exp (4 * T) * ε) := by
  obtain ⟨_, y, hy, _⟩ := existsUnique_isDelayODESolOn_sin_cos hτ hT hφ
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
  have hf_lip := isDelayLipschitzOn_sin_cos T
  refine ⟨⟨y, hy, B, hB⟩, isZeroStableOn_delayThetaSeq_one hf_lip φ,
    isZeroStablePerturbInit_delayThetaSeq hf_lip 1 φ,
    fun φ' ε hε _ hh _ hm hφ_bdd _ hn ↦ ?_⟩
  have h4 : T * (1 + 1) * (1 + 1) = 4 * T := by ring
  simpa only [h4] using delayThetaSeq_one_perturbation_le hf_lip hε hh hm hφ_bdd hn

/-- **Multi-dimensional coupled DDE system stability witness**: for every dimension
$d \in \mathbb{N}$, horizon $T \in \mathbb{R}$, parameter $\theta \in \mathbb{R}$, and history
$\varphi \colon \mathbb{R} \to (\mathrm{Fin}\,d \to \mathbb{R})$, the coupled bounded nonlinear DDE
system $f_i(t, x, u) = \sin(t + x_i) + \cos(u_{\mathrm{rev}(i)})$ satisfies `IsZeroStableOn` on
$[0, T]$. -/
theorem delayThetaSeq_zero_stable_coupledVecSinCos (d : ℕ) (T θ : ℝ)
    (φ : ℝ → Fin d → ℝ) :
    IsZeroStableOn
      (fun ψ h m n ↦
        delayThetaSeq
          (fun t x u i ↦ Real.sin (t + x i) + Real.cos (u (Fin.rev i))) ψ h m θ n)
      T φ :=
  delayThetaSeq_zero_stable (isDelayLipschitzOn_coupledVecSinCos d T) θ φ

/-- **Sharpness of delayed-state coupling in the stability constant**: there exists a linear delay
field $f(t, x, u) = 2 u$ satisfying `IsDelayLipschitzOn f 1 0 2` ($L_1 = 0$, $L_2 = 2$) for which
no step-size threshold $\varepsilon_1 > 0$ bounds point initial perturbations at $t = 0$ by the
delay-free factor $e^{T L_1} \varepsilon = \varepsilon$ across $h \in (0, \varepsilon_1)$ and
$n h \le 1$. -/
theorem not_thetaOne_perturbation_le_exp_left :
    ∃ f : ℝ → ℝ → ℝ → ℝ,
      IsDelayLipschitzOn f 1 0 2 ∧
      ¬ ∃ ε₁ > 0, ∀ (φ' : ℝ → ℝ) (ε₀ ε : ℝ),
        (∀ t < 0, φ' t = 0) → φ' 0 = 0 + ε₀ → ‖ε₀‖ ≤ ε →
        ∀ {h : ℝ}, h ∈ Ioo 0 ε₁ → ∀ {m : ℕ}, 0 < m → ∀ {n : ℕ}, (n : ℝ) * h ≤ 1 →
          ‖delayThetaSeq f 0 h m 1 n - delayThetaSeq f φ' h m 1 n‖ ≤
            Real.exp (1 * 0) * ε := by
  let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ 2 * u
  have hf : IsDelayLipschitzOn f 1 0 2 := by
    refine ⟨le_rfl, by norm_num, fun _ _ _ _ _ ↦ by simp [f], fun _ _ _ u₁ u₂ ↦ ?_⟩
    change ‖2 * u₁ - 2 * u₂‖ ≤ 2 * ‖u₁ - u₂‖
    rw [← mul_sub, norm_mul]
    norm_num
  refine ⟨f, hf, ?_⟩
  rintro ⟨ε₁, hε₁, hbound⟩
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / (2 * ε₁))
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := (by positivity : 0 < 1 / (2 * ε₁)).trans hm_gt
  have hm : 0 < m := Nat.cast_pos.mp hm_pos_real
  let h : ℝ := 1 / (2 * (m : ℝ))
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < ε₁ := by
    have h1 : 1 < (m : ℝ) * (2 * ε₁) := (div_lt_iff₀ (by positivity)).mp hm_gt
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hh : h ∈ Ioo 0 ε₁ := ⟨hh_pos, hh_lt⟩
  let φ' : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
  have hy_zero : ∀ k : ℕ, delayThetaSeq f 0 h m 1 k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp
      | succ j =>
        rw [delayThetaSeq_succ f 0 h hm 1 j, delayThetaStep_one, ih j (Nat.lt_succ_self j)]
        have hdel : delayApprox (0 : ℝ → ℝ) h m (delayThetaSeq f 0 h m 1) (j + 1) = 0 := by
          by_cases hge : m ≤ j + 1
          · rw [delayApprox_of_ge _ _ _ hge]
            exact ih (j + 1 - m) (by omega)
          · rw [delayApprox_of_lt _ _ _ (lt_of_not_ge hge)]
            rfl
        simp [f, hdel]
  have hy_tilde_lt : ∀ k : ℕ, k < m → delayThetaSeq f φ' h m 1 k = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [φ']
    | succ j ih =>
      intro hj1
      rw [delayThetaSeq_succ f φ' h hm 1 j, delayThetaStep_one, ih (Nat.lt_of_succ_lt hj1),
        delayApprox_of_lt φ' h _ hj1]
      have ht_neg : ((j + 1 : ℕ) : ℝ) * h - (m : ℝ) * h < 0 := by
        have hlt_cast : ((j + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj1
        nlinarith
      have hφ_neg : φ' (((j + 1 : ℕ) : ℝ) * h - (m : ℝ) * h) = 0 := ite_eq_right ht_neg.ne
      rw [hφ_neg]
      simp [f]
  have hy_tilde_ramp :
      ∀ j : ℕ, j ≤ m → delayThetaSeq f φ' h m 1 (m - 1 + j) = 1 + (j : ℝ) * (2 * h) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using hy_tilde_lt (m - 1) (by omega)
    | succ j ih =>
      intro hj1
      have hj_lt : j < m := hj1
      have hidx : m - 1 + (j + 1) = (m - 1 + j) + 1 := by omega
      have hge : m ≤ (m - 1 + j) + 1 := by omega
      have hsub : (m - 1 + j) + 1 - m = j := by omega
      rw [hidx, delayThetaSeq_succ f φ' h hm 1 (m - 1 + j), delayThetaStep_one,
        ih (Nat.le_of_succ_le hj1), delayApprox_of_ge φ' h _ hge, hsub, hy_tilde_lt j hj_lt]
      dsimp [f]
      push_cast
      ring
  let n : ℕ := m - 1 + m
  have hn_le : (n : ℝ) * h ≤ 1 := by
    have hn_nat : n ≤ 2 * m := by omega
    calc (n : ℝ) * h
      _ ≤ ((2 * m : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_nat) hh_pos.le
      _ = 1 := by
        dsimp [h]
        push_cast
        field_simp [hm_pos_real.ne']
  have hval : delayThetaSeq f φ' h m 1 n = 2 := by
    rw [hy_tilde_ramp m le_rfl]
    dsimp [h]
    field_simp [hm_pos_real.ne']
    ring
  have hle := hbound φ' 1 1 (fun t ht ↦ by simp [φ', ht.ne]) (by simp [φ']) (by norm_num)
    hh hm hn_le
  rw [hy_zero n, hval] at hle
  norm_num at hle

/-- **Sharpness of the Lipschitz hypothesis for zero-stability**: there exists a continuous
vector field $f(t, x, u) = 2 \sqrt{|x|}$ whose zero-history DDE initial value problem admits the
bounded classical solution $y \equiv 0$ on $[0, 1]$, yet `delayThetaSeq f · · · 1` fails
`IsZeroStablePerturbInit` at $\varphi = 0$ on $[0, 1]$. -/
theorem not_isZeroStablePerturbInit_without_lipschitz :
    ∃ f : ℝ → ℝ → ℝ → ℝ,
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      IsDelayODESolOn 1 f 0 1 0 ∧
      ¬ IsZeroStablePerturbInit (fun ψ h m n ↦ delayThetaSeq f ψ h m 1 n) 1 0 := by
  let f : ℝ → ℝ → ℝ → ℝ := fun _ x _ ↦ 2 * Real.sqrt |x|
  have hf_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_abs.comp (continuous_fst.comp continuous_snd)))
  have hsol_zero : IsDelayODESolOn 1 f 0 1 0 := by
    refine ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_⟩
    have hd : HasDerivWithinAt (0 : ℝ → ℝ) 0 (Icc 0 1) t :=
      ((hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt).congr (fun _ _ ↦ rfl) rfl
    have hf0 : f t ((0 : ℝ → ℝ) t) ((0 : ℝ → ℝ) (t - 1)) = 0 := by simp [f]
    rwa [hf0]
  refine ⟨f, hf_cont, hsol_zero, ?_⟩
  rw [isZeroStablePerturbInit_iff]
  rintro ⟨k, hk, ε₁, hε₁, hstab⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (1 / ε₁) (Real.sqrt k + 1))
  have hN_gt_eps : 1 / ε₁ < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
  have hN_gt_sqrt : Real.sqrt k + 1 < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by linarith [Real.sqrt_nonneg k]
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < ε₁ := by
    have h1 : 1 < (N : ℝ) * ε₁ := (div_lt_iff₀ hε₁).mp hN_gt_eps
    exact (div_lt_iff₀ hN_pos_real).mpr (by linarith)
  have hh : h ∈ Ioo 0 ε₁ := ⟨hh_pos, hh_lt⟩
  let ε : ℝ := h ^ 2
  let φ' : ℝ → ℝ := fun t ↦ if t = 0 then ε else 0
  have hy_zero : ∀ j : ℕ, delayThetaSeq f 0 h 1 1 j = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => simp [delayThetaStep_one, f, ih]
  have hy_tilde_ge : ∀ j : ℕ, (((j : ℝ) + 1) * h) ^ 2 ≤ delayThetaSeq f φ' h 1 1 j := by
    intro j
    induction j with
    | zero => simp [φ', ε]
    | succ j ih =>
      rw [delayThetaSeq_succ f φ' h zero_lt_one 1 j, delayThetaStep_one]
      let yj : ℝ := delayThetaSeq f φ' h 1 1 j
      let a : ℝ := ((j : ℝ) + 1) * h
      have ha_ge_h : h ≤ a := by
        dsimp [a]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have ha_pos : 0 < a := hh_pos.trans_le ha_ge_h
      have hyj_nonneg : 0 ≤ yj := (sq_nonneg a).trans ih
      have hsqrt_yj : a ≤ Real.sqrt |yj| := by
        rw [abs_of_nonneg hyj_nonneg]
        exact Real.le_sqrt_of_sq_le ih
      let w : ℝ := yj + h • f (gridTime h (j + 1)) yj
        (delayApprox φ' h 1 (delayThetaSeq f φ' h 1 1) (j + 1))
      have hw_ge : a ^ 2 + 2 * h * a ≤ w := by
        dsimp [w, f]
        nlinarith
      have hw_nonneg : 0 ≤ w := (by positivity : 0 ≤ a ^ 2 + 2 * h * a).trans hw_ge
      have hsq_le : (a + h / 2) ^ 2 ≤ |w| := by
        rw [abs_of_nonneg hw_nonneg]
        nlinarith
      have hsqrt_w : 2 * a + h ≤ 2 * Real.sqrt |w| := by
        linarith [Real.le_sqrt_of_sq_le hsq_le]
      have hnext : (a + h) ^ 2 ≤ yj + h • f (gridTime h (j + 1)) w
          (delayApprox φ' h 1 (delayThetaSeq f φ' h 1 1) (j + 1)) := by
        dsimp [f]
        nlinarith
      have ha_succ : (((j + 1 : ℕ) : ℝ) + 1) * h = a + h := by
        dsimp [a]
        push_cast
        ring
      rwa [ha_succ]
  have hNh : (N : ℝ) * h ≤ 1 := by
    dsimp [h]
    rw [mul_one_div_cancel hN_pos_real.ne']
  have hN_val_ge : 1 ≤ delayThetaSeq f φ' h 1 1 N := by
    have h1 : 1 ≤ (((N : ℝ) + 1) * h) ^ 2 := by
      have hbase : 1 ≤ ((N : ℝ) + 1) * h := by
        dsimp [h]
        rw [mul_one_div, le_div_iff₀ hN_pos_real]
        linarith
      nlinarith
    exact h1.trans (hy_tilde_ge N)
  have hk_lt_N2 : k < (N : ℝ) ^ 2 := by
    have hlt : Real.sqrt k < (N : ℝ) := by linarith
    have hsq : (Real.sqrt k) ^ 2 < (N : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg k) (by decide)
    rwa [Real.sq_sqrt hk.le] at hsq
  have hkε_lt_one : k * ε < 1 := by
    dsimp [ε, h]
    rw [one_div_pow, mul_one_div]
    exact (div_lt_one (by positivity)).mpr hk_lt_N2
  have hle := hstab φ' ε ε (fun t ht ↦ by simp [φ', ht.ne]) (by simp [φ'])
    (by rw [Real.norm_of_nonneg (by positivity)]) hh zero_lt_one hNh
  rw [hy_zero N, zero_sub, norm_neg,
    Real.norm_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hN_val_ge)] at hle
  linarith

end WitnessesAndSharpness

end Papers.arxiv_2102_06925
