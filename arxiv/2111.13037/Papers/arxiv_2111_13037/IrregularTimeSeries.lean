module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Edward De Brouwer,
   Boumediene Hamzi, Houman Owhadi, "Learning dynamical systems from data: A simple
   cross-validation perspective, part III: Irregularly-Sampled Time Series", arXiv:2111.13037
   (v2), https://arxiv.org/abs/2111.13037, DOI: https://doi.org/10.1016/j.physd.2023.133853.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irregularly-Sampled Time-Series Delay Embeddings, Rollout, and Evaluation Metrics

This module formalizes the irregularly-sampled time-series framework, delay-embedding models,
multi-step chunked rollout, and forecast evaluation metrics from Lee, De Brouwer, Hamzi, and
Owhadi (`arXiv:2111.13037v2`, `submitted2.tex`):

1. **Irregular observation times and quantized sampling**:
   - Inter-observation time intervals $\Delta_k = t_{k+1} - t_k$, telescoping sums, and the
     quantized irregular sampling scheme $\Delta_k = \alpha_k \delta_t$ for integers
     $1 \le \alpha_k \le \alpha$.
2. **Regular, Euler, and time-aware irregular delay-embedding models**:
   - The regular delay-embedding model $x_{k+\tau} = f^\dagger(x_k, \ldots, x_{k+\tau-1})$ and
     windowed training pairs $X_k = (x_k, \ldots, x_{k+\tau-1})$.
   - The Euler discretization model $x_{k+1} = x_k + (t_{k+1} - t_k) f^\dagger(x_k)$ and exact
     divided-difference recovery of the vector field for nonzero time steps.
   - The time-aware irregular delay-embedding model
     $x_{k+\tau} = f^\dagger((x_k, \Delta_k), \ldots, (x_{k+\tau-1}, \Delta_{k+\tau-1}))$,
     its reduction to the regular delay model under constant step sizes, the irregular-sampling
     separation theorem for autonomous flows, and a concrete continuous periodic-flow witness.
3. **Multi-step chunked rollout**:
   - Autoregressive multi-step rollout over $d$ initial states and prediction horizon $h$,
     together with exact trajectory recovery under an exact irregular delay-embedding model.
4. **Forecast evaluation metrics**:
   - Test sample mean $\bar{x}$, sum of squared errors ($\mathrm{SSE}$), total sum of squares
     ($\mathrm{TSS}$), mean squared error ($\mathrm{MSE}$), and coefficient of determination
     ($R^2$), including the characterization of $R^2 \le 1$, $R^2 = 1 \leftrightarrow \hat{x} = x$,
     and $R^2 < 0$ in terms of the sample-mean predictor's $\mathrm{MSE}$.

## Main declarations

* `Papers.«arxiv-2111.13037».timeDiff`, `Papers.«arxiv-2111.13037».irregularTimeDiff`,
  `Papers.«arxiv-2111.13037».irregularObsTime`: inter-observation steps and quantized sampling.
* `Papers.«arxiv-2111.13037».regularDelayWindow`,
  `Papers.«arxiv-2111.13037».satisfiesRegularDelayModel`: regular delay-embedding model.
* `Papers.«arxiv-2111.13037».eulerStep`, `Papers.«arxiv-2111.13037».eulerDividedDiff`:
  forward Euler discretization and divided-difference recovery.
* `Papers.«arxiv-2111.13037».irregularDelayWindow`,
  `Papers.«arxiv-2111.13037».satisfiesIrregularDelayModel`: time-aware irregular delay model.
* `Papers.«arxiv-2111.13037».flow_satisfiesIrregularDelayModel_one`,
  `Papers.«arxiv-2111.13037».not_exists_regularDelayModel_of_irregular_flow`,
  `Papers.«arxiv-2111.13037».exists_continuous_periodic_flow_irregular_separation`:
  irregular-sampling separation theorem and continuous periodic-flow non-vacuity witness.
* `Papers.«arxiv-2111.13037».multistepRollout`, `Papers.«arxiv-2111.13037».chunkPredict`,
  `Papers.«arxiv-2111.13037».multistepRollout_exact_of_satisfiesIrregularDelayModel`:
  autoregressive chunked rollout and exact recovery.
* `Papers.«arxiv-2111.13037».forecastMSE`, `Papers.«arxiv-2111.13037».forecastR2`,
  `Papers.«arxiv-2111.13037».forecastR2_neg_iff_mse_gt_mean_mse`: forecast metrics.

## Source correspondence

* Section 2.1, Section 2.2, Section 2.4, Section 2.5: `timeDiff`, `regularDelayWindow`,
  `satisfiesRegularDelayModel`, `eulerStep`, `eulerDividedDiff`, `irregularDelayWindow`,
  `satisfiesIrregularDelayModel`, `flow_satisfiesIrregularDelayModel_one`,
  `not_exists_regularDelayModel_of_irregular_flow`,
  `exists_continuous_periodic_flow_irregular_separation`.
* Section 3 (irregular sampling scheme, forecast metrics, multi-step chunked predictions):
  `irregularTimeDiff`, `irregularObsTime`, `multistepRollout`, `chunkPredict`,
  `multistepRollout_exact_of_satisfiesIrregularDelayModel`, `testSampleMean`, `forecastSSE`,
  `forecastTSS`, `forecastMSE`, `forecastR2`, `forecastR2_neg_iff_mse_gt_mean_mse`.
-/

namespace Papers.arxiv_2111_13037

public noncomputable section

open Finset

/-! ### Irregular observation times and quantized sampling -/

/-- The inter-observation time interval $\Delta_k = t_{k+1} - t_k$ between consecutive observation
times $t_k$ and $t_{k+1}$. -/
def timeDiff (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  t (k + 1) - t k

@[simp, grind =]
theorem timeDiff_apply (t : ℕ → ℝ) (k : ℕ) : timeDiff t k = t (k + 1) - t k := by rfl

/-- Telescoping sum of inter-observation time differences over an interval $[m, n)$. -/
theorem sum_timeDiff_Ico {m n : ℕ} (hmn : m ≤ n) (t : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico m n, timeDiff t k = t n - t m :=
  Finset.sum_Ico_sub t hmn

/-- Telescoping sum of inter-observation time differences from $0$ to $n$. -/
@[grind =]
theorem sum_timeDiff_range (n : ℕ) (t : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, timeDiff t k = t n - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, timeDiff_apply]
    ring

/-- Strictly increasing observation times have strictly positive inter-observation intervals
$\Delta_k > 0$. -/
theorem timeDiff_pos_of_strictMono {t : ℕ → ℝ} (ht : StrictMono t) (k : ℕ) :
    0 < timeDiff t k :=
  sub_pos.mpr (ht (Nat.lt_succ_self k))

/-- If all inter-observation intervals are strictly positive, the observation time sequence is
strictly increasing. -/
theorem strictMono_of_timeDiff_pos {t : ℕ → ℝ} (h : ∀ k, 0 < timeDiff t k) :
    StrictMono t :=
  strictMono_nat_of_lt_succ (fun k ↦ sub_pos.mp (h k))

/-- The quantized irregular sampling interval $\Delta_k = \alpha_k \delta_t$, where $\delta_t > 0$
is the base integration step and $\alpha_k \in \{1, \ldots, \alpha\}$ is an integer multiplier. -/
def irregularTimeDiff (δt : ℝ) (αSeq : ℕ → ℕ) (k : ℕ) : ℝ :=
  (αSeq k : ℝ) * δt

@[simp, grind =]
theorem irregularTimeDiff_apply (δt : ℝ) (αSeq : ℕ → ℕ) (k : ℕ) :
    irregularTimeDiff δt αSeq k = (αSeq k : ℝ) * δt := by rfl

/-- When the integer multiplier satisfies $1 \le \alpha_k$ and $\delta_t \ge 0$, the irregular time
step is at least $\delta_t$. -/
theorem le_irregularTimeDiff {δt : ℝ} {αSeq : ℕ → ℕ} {k : ℕ}
    (hδ : 0 ≤ δt) (hα : 1 ≤ αSeq k) :
    δt ≤ irregularTimeDiff δt αSeq k := by
  rw [irregularTimeDiff_apply]
  have h1 : (1 : ℝ) ≤ (αSeq k : ℝ) := Nat.one_le_cast.mpr hα
  nlinarith

/-- When the integer multiplier satisfies $\alpha_k \le \alpha_{\max}$ and $\delta_t \ge 0$, the
irregular time step is at most $\alpha_{\max} \delta_t$. -/
theorem irregularTimeDiff_le {δt : ℝ} {αSeq : ℕ → ℕ} {αMax k : ℕ}
    (hδ : 0 ≤ δt) (hα : αSeq k ≤ αMax) :
    irregularTimeDiff δt αSeq k ≤ (αMax : ℝ) * δt := by
  rw [irregularTimeDiff_apply]
  have h1 : (αSeq k : ℝ) ≤ (αMax : ℝ) := Nat.cast_le.mpr hα
  exact mul_le_mul_of_nonneg_right h1 hδ

/-- Cumulative observation time $t_n = t_0 + \sum_{k=0}^{n-1} \alpha_k \delta_t$ under the
quantized irregular sampling scheme. -/
def irregularObsTime (t₀ δt : ℝ) (αSeq : ℕ → ℕ) (n : ℕ) : ℝ :=
  t₀ + ∑ k ∈ Finset.range n, irregularTimeDiff δt αSeq k

/-- Definitional unfolding of `irregularObsTime`. -/
theorem irregularObsTime_def (t₀ δt : ℝ) (αSeq : ℕ → ℕ) (n : ℕ) :
    irregularObsTime t₀ δt αSeq n =
      t₀ + ∑ k ∈ Finset.range n, irregularTimeDiff δt αSeq k := by rfl

@[simp, grind =]
theorem irregularObsTime_zero (t₀ δt : ℝ) (αSeq : ℕ → ℕ) :
    irregularObsTime t₀ δt αSeq 0 = t₀ := by
  simp [irregularObsTime_def]

@[grind =]
theorem timeDiff_irregularObsTime (t₀ δt : ℝ) (αSeq : ℕ → ℕ) (k : ℕ) :
    timeDiff (irregularObsTime t₀ δt αSeq) k = irregularTimeDiff δt αSeq k := by
  simp [timeDiff_apply, irregularObsTime_def, Finset.sum_range_succ]

/-- When $\delta_t > 0$ and every multiplier satisfies $1 \le \alpha_k$, the cumulative irregular
observation times are strictly increasing. -/
theorem strictMono_irregularObsTime {t₀ δt : ℝ} {αSeq : ℕ → ℕ}
    (hδ : 0 < δt) (hα : ∀ k, 1 ≤ αSeq k) :
    StrictMono (irregularObsTime t₀ δt αSeq) := by
  apply strictMono_of_timeDiff_pos
  intro k
  rw [timeDiff_irregularObsTime]
  exact lt_of_lt_of_le hδ (le_irregularTimeDiff (le_of_lt hδ) (hα k))

/-! ### Regular, Euler, and time-aware irregular delay-embedding models -/

/-- Regular delay-embedding window $X_k = (x_k, \ldots, x_{k+\tau-1})$ of length $\tau$ starting at
index $k$. -/
def regularDelayWindow {S : Type*} (τ : ℕ) (x : ℕ → S) (k : ℕ) : Fin τ → S :=
  fun j ↦ x (k + j.val)

/-- Definitional unfolding of `regularDelayWindow`. -/
theorem regularDelayWindow_def {S : Type*} (τ : ℕ) (x : ℕ → S) (k : ℕ) :
    regularDelayWindow τ x k = fun j ↦ x (k + j.val) := by rfl

@[simp, grind =]
theorem regularDelayWindow_apply {S : Type*} (τ : ℕ) (x : ℕ → S) (k : ℕ) (j : Fin τ) :
    regularDelayWindow τ x k j = x (k + j.val) := by rfl

/-- The target state $x_{k+\tau}$ immediately following the length-$\tau$ delay window
$X_k = (x_k, \ldots, x_{k+\tau-1})$. -/
def regularDelayTarget {S : Type*} (τ : ℕ) (x : ℕ → S) (k : ℕ) : S :=
  x (k + τ)

@[simp, grind =]
theorem regularDelayTarget_apply {S : Type*} (τ : ℕ) (x : ℕ → S) (k : ℕ) :
    regularDelayTarget τ x k = x (k + τ) := by rfl

/-- The one-step successor state $Y_k = x_{k+1}$. -/
def regularNextState {S : Type*} (x : ℕ → S) (k : ℕ) : S :=
  x (k + 1)

@[simp, grind =]
theorem regularNextState_apply {S : Type*} (x : ℕ → S) (k : ℕ) :
    regularNextState x k = x (k + 1) := by rfl

/-- A time series $x : \mathbb{N} \to S$ satisfies a regular delay-embedding dynamical model of
delay $\tau$ with map $f : (\mathrm{Fin}\,\tau \to S) \to S$ if $x_{k+\tau} = f(x_k, \ldots,
x_{k+\tau-1})$ for all $k \in \mathbb{N}$. -/
def satisfiesRegularDelayModel {S : Type*} (τ : ℕ) (f : (Fin τ → S) → S) (x : ℕ → S) : Prop :=
  ∀ k : ℕ, x (k + τ) = f (regularDelayWindow τ x k)

@[simp, grind =]
theorem satisfiesRegularDelayModel_iff {S : Type*} (τ : ℕ) (f : (Fin τ → S) → S) (x : ℕ → S) :
    satisfiesRegularDelayModel τ f x ↔
      ∀ k : ℕ, x (k + τ) = f (regularDelayWindow τ x k) := Iff.rfl

/-- Forward Euler discretization step $x_{k+1} = x_k + \Delta_k f^\dagger(x_k)$ for an irregularly
sampled continuous dynamical system. -/
def eulerStep {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → V) (xk : V) (Δk : ℝ) : V :=
  xk + Δk • f xk

@[simp, grind =]
theorem eulerStep_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → V) (xk : V) (Δk : ℝ) :
    eulerStep f xk Δk = xk + Δk • f xk := by rfl

/-- Divided-difference recovery of the vector field value $\Delta_k^{-1}(x_{k+1} - x_k)$ from an
Euler step. -/
def eulerDividedDiff {V : Type*} [AddCommGroup V] [Module ℝ V] (xk xk1 : V) (Δk : ℝ) : V :=
  Δk⁻¹ • (xk1 - xk)

@[simp, grind =]
theorem eulerDividedDiff_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (xk xk1 : V) (Δk : ℝ) :
    eulerDividedDiff xk xk1 Δk = Δk⁻¹ • (xk1 - xk) := by rfl

/-- For any nonzero time interval $\Delta_k \ne 0$, the divided difference of a forward Euler step
recovers the exact vector field evaluation $f(x_k)$. -/
@[grind =]
theorem eulerDividedDiff_eulerStep {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → V) (xk : V) {Δk : ℝ} (hΔ : Δk ≠ 0) :
    eulerDividedDiff xk (eulerStep f xk Δk) Δk = f xk := by
  simp [inv_smul_smul₀ hΔ]

/-- Proposed time-aware irregular delay-embedding window
$X_k = ((x_k, \Delta_k), \ldots, (x_{k+\tau-1}, \Delta_{k+\tau-1}))$ interleaving state
observations and inter-observation time differences. -/
def irregularDelayWindow {S : Type*} (τ : ℕ) (x : ℕ → S) (t : ℕ → ℝ) (k : ℕ) :
    Fin τ → S × ℝ :=
  fun j ↦ (x (k + j.val), timeDiff t (k + j.val))

/-- Definitional unfolding of `irregularDelayWindow`. -/
theorem irregularDelayWindow_def {S : Type*} (τ : ℕ) (x : ℕ → S) (t : ℕ → ℝ) (k : ℕ) :
    irregularDelayWindow τ x t k =
      fun j ↦ (x (k + j.val), timeDiff t (k + j.val)) := by rfl

@[simp, grind =]
theorem irregularDelayWindow_apply {S : Type*} (τ : ℕ) (x : ℕ → S) (t : ℕ → ℝ)
    (k : ℕ) (j : Fin τ) :
    irregularDelayWindow τ x t k j = (x (k + j.val), timeDiff t (k + j.val)) := by rfl

/-- Projection of the irregular delay window onto its first components recovers the regular state
delay window. -/
theorem fst_comp_irregularDelayWindow {S : Type*} (τ : ℕ) (x : ℕ → S) (t : ℕ → ℝ) (k : ℕ) :
    (fun j ↦ (irregularDelayWindow τ x t k j).1) = regularDelayWindow τ x k := by rfl

/-- Under constant inter-observation intervals $\Delta_k = \Delta_0$, the irregular delay window
pairs each entry of the regular delay window with the constant step $\Delta_0$. -/
theorem irregularDelayWindow_eq_of_const_timeDiff {S : Type*} (τ : ℕ) (x : ℕ → S) (t : ℕ → ℝ)
    (Δ₀ : ℝ) (hΔ : ∀ k, timeDiff t k = Δ₀) (k : ℕ) :
    irregularDelayWindow τ x t k = fun j ↦ (regularDelayWindow τ x k j, Δ₀) := by
  ext j
  · rfl
  · exact hΔ (k + j.val)

/-- A time series $(x_k, t_k)$ satisfies a time-aware irregular delay-embedding dynamical model of
delay $\tau$ with map $f : (\mathrm{Fin}\,\tau \to S \times \mathbb{R}) \to S$ if
$x_{k+\tau} = f((x_k, \Delta_k), \ldots, (x_{k+\tau-1}, \Delta_{k+\tau-1}))$ for all
$k \in \mathbb{N}$. -/
def satisfiesIrregularDelayModel {S : Type*} (τ : ℕ) (f : (Fin τ → S × ℝ) → S)
    (x : ℕ → S) (t : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, x (k + τ) = f (irregularDelayWindow τ x t k)

@[simp, grind =]
theorem satisfiesIrregularDelayModel_iff {S : Type*} (τ : ℕ) (f : (Fin τ → S × ℝ) → S)
    (x : ℕ → S) (t : ℕ → ℝ) :
    satisfiesIrregularDelayModel τ f x t ↔
      ∀ k : ℕ, x (k + τ) = f (irregularDelayWindow τ x t k) := Iff.rfl

/-- Every regular delay-embedding model induces a time-aware irregular delay-embedding model by
projecting onto the state coordinates. -/
theorem satisfiesIrregularDelayModel_of_regular {S : Type*} (τ : ℕ)
    (f : (Fin τ → S) → S) (x : ℕ → S) (t : ℕ → ℝ)
    (hf : satisfiesRegularDelayModel τ f x) :
    satisfiesIrregularDelayModel τ (fun w ↦ f (fun j ↦ (w j).1)) x t := by
  intro k
  exact hf k

/-- Any trajectory $x_k = \Phi(t_k, x_0)$ of an autonomous flow $\Phi : \mathbb{R} \to S \to S$
satisfying the semigroup law $\Phi(s + u, x) = \Phi(s, \Phi(u, x))$ satisfies the exact delay-$1$
time-aware irregular model $x_{k+1} = f^\dagger(x_k, \Delta_k)$ with
$f^\dagger(w) = \Phi((w(0)).2, (w(0)).1)$, regardless of the irregularity of the sampling times
$t_k$. -/
theorem flow_satisfiesIrregularDelayModel_one {S : Type*} (Φ : ℝ → S → S)
    (hFlow : ∀ (s u : ℝ) (x : S), Φ (s + u) x = Φ s (Φ u x))
    (x₀ : S) (t : ℕ → ℝ) :
    satisfiesIrregularDelayModel 1 (fun w ↦ Φ (w 0).2 (w 0).1) (fun k ↦ Φ (t k) x₀) t := by
  intro k
  change Φ (t (k + 1)) x₀ = Φ (t (k + 1) - t k) (Φ (t k) x₀)
  have hadd : t (k + 1) = (t (k + 1) - t k) + t k := by ring
  conv_lhs => rw [hadd]
  exact hFlow (t (k + 1) - t k) (t k) x₀

/-- Irregular-sampling separation theorem: if an autonomous flow $\Phi : \mathbb{R} \to S \to S$
revisits a state $\Phi(t_{k_1}, x_0) = \Phi(t_{k_2}, x_0)$ at two observation indices $k_1, k_2$
with distinct successor states $\Phi(\Delta_{k_1}, \Phi(t_{k_1}, x_0)) \ne
\Phi(\Delta_{k_2}, \Phi(t_{k_2}, x_0))$, then no time-unaware delay-$1$ model
$f : (\mathrm{Fin}\,1 \to S) \to S$ can represent the sampled trajectory. -/
theorem not_exists_regularDelayModel_of_irregular_flow {S : Type*} (Φ : ℝ → S → S)
    (hFlow : ∀ (s u : ℝ) (x : S), Φ (s + u) x = Φ s (Φ u x))
    (x₀ : S) (t : ℕ → ℝ) (k₁ k₂ : ℕ)
    (hSameState : Φ (t k₁) x₀ = Φ (t k₂) x₀)
    (hDiffStep : Φ (timeDiff t k₁) (Φ (t k₁) x₀) ≠ Φ (timeDiff t k₂) (Φ (t k₂) x₀)) :
    ¬ ∃ f : (Fin 1 → S) → S, satisfiesRegularDelayModel 1 f (fun k ↦ Φ (t k) x₀) := by
  rintro ⟨f, hf⟩
  have hk₁ : Φ (t (k₁ + 1)) x₀ = f (regularDelayWindow 1 (fun k ↦ Φ (t k) x₀) k₁) := hf k₁
  have hk₂ : Φ (t (k₂ + 1)) x₀ = f (regularDelayWindow 1 (fun k ↦ Φ (t k) x₀) k₂) := hf k₂
  have hwin : regularDelayWindow 1 (fun k ↦ Φ (t k) x₀) k₁ =
      regularDelayWindow 1 (fun k ↦ Φ (t k) x₀) k₂ := by
    ext j
    fin_cases j
    simpa using hSameState
  have heq : Φ (t (k₁ + 1)) x₀ = Φ (t (k₂ + 1)) x₀ := by
    rw [hk₁, hk₂, hwin]
  have h1 : Φ (t (k₁ + 1)) x₀ = Φ (timeDiff t k₁) (Φ (t k₁) x₀) := by
    have hadd : t (k₁ + 1) = timeDiff t k₁ + t k₁ := by
      rw [timeDiff_apply]
      ring
    conv_lhs => rw [hadd]
    exact hFlow (timeDiff t k₁) (t k₁) x₀
  have h2 : Φ (t (k₂ + 1)) x₀ = Φ (timeDiff t k₂) (Φ (t k₂) x₀) := by
    have hadd : t (k₂ + 1) = timeDiff t k₂ + t k₂ := by
      rw [timeDiff_apply]
      ring
    conv_lhs => rw [hadd]
    exact hFlow (timeDiff t k₂) (t k₂) x₀
  rw [h1, h2] at heq
  exact hDiffStep heq

/-- Concrete irregular-sampling separation on $S$: no time-unaware function $f : S \to S$ can
predict $x_{k+1}$ from $x_k$ on any trajectory that revisits a state $x_{k_1} = x_{k_2}$ with
distinct successor states $x_{k_1+1} \ne x_{k_2+1}$. -/
theorem not_exists_stateOnlyMap_of_distinct_timeDiff {S : Type*} (x : ℕ → S)
    {k₁ k₂ : ℕ} (hx : x k₁ = x k₂) (hx1 : x (k₁ + 1) ≠ x (k₂ + 1)) :
    ¬ ∃ f : S → S, ∀ k, x (k + 1) = f (x k) := by
  rintro ⟨f, hf⟩
  have h1 := hf k₁
  have h2 := hf k₂
  rw [hx, ← h2] at h1
  exact hx1 h1

/-- Concrete non-vacuity witness for the irregular-sampling separation theorem: the planar
rotation flow $\Phi(s, (u, v)) = (u \cos s - v \sin s, u \sin s + v \cos s)$ on
$\mathbb{R} \times \mathbb{R}$ is jointly continuous and $2\pi$-periodic, and under a strictly
increasing quantized irregular schedule revisiting $(1, 0)$ at $t_0 = 0$ and $t_2 = 2\pi$ with
distinct step sizes $\Delta_0 = \pi/2$ and $\Delta_2 = \pi$, it satisfies every hypothesis and
conclusion of `flow_satisfiesIrregularDelayModel_one` and
`not_exists_regularDelayModel_of_irregular_flow`. -/
theorem exists_continuous_periodic_flow_irregular_separation :
    ∃ (Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (T : ℝ) (x₀ : ℝ × ℝ) (t : ℕ → ℝ) (k₁ k₂ : ℕ),
      Continuous (Function.uncurry Φ) ∧
      0 < T ∧
      (∀ (s : ℝ) (p : ℝ × ℝ), Φ (s + T) p = Φ s p) ∧
      (∀ (s u : ℝ) (p : ℝ × ℝ), Φ (s + u) p = Φ s (Φ u p)) ∧
      StrictMono t ∧
      Φ (t k₁) x₀ = Φ (t k₂) x₀ ∧
      Φ (timeDiff t k₁) (Φ (t k₁) x₀) ≠ Φ (timeDiff t k₂) (Φ (t k₂) x₀) ∧
      satisfiesIrregularDelayModel 1 (fun w ↦ Φ (w 0).2 (w 0).1) (fun k ↦ Φ (t k) x₀) t ∧
      ¬ ∃ f : (Fin 1 → ℝ × ℝ) → ℝ × ℝ,
          satisfiesRegularDelayModel 1 f (fun k ↦ Φ (t k) x₀) := by
  let Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun s p ↦
    (p.1 * Real.cos s - p.2 * Real.sin s, p.1 * Real.sin s + p.2 * Real.cos s)
  let αSeq : ℕ → ℕ := fun k ↦ match k with
    | 0 => 1
    | 1 => 3
    | 2 => 2
    | _ => 1
  let t : ℕ → ℝ := irregularObsTime 0 (Real.pi / 2) αSeq
  have hCont : Continuous (Function.uncurry Φ) := by
    change Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      (q.2.1 * Real.cos q.1 - q.2.2 * Real.sin q.1,
       q.2.1 * Real.sin q.1 + q.2.2 * Real.cos q.1))
    fun_prop
  have hPer : ∀ (s : ℝ) (p : ℝ × ℝ), Φ (s + 2 * Real.pi) p = Φ s p := by
    intro s p
    simp [Φ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hFlow : ∀ (s u : ℝ) (p : ℝ × ℝ), Φ (s + u) p = Φ s (Φ u p) := by
    intro s u p
    ext <;> simp only [Φ, Real.cos_add, Real.sin_add] <;> ring
  have ht : StrictMono t := by
    apply strictMono_irregularObsTime (by positivity)
    intro k
    match k with
    | 0 | 1 | 2 | _ + 3 => simp [αSeq]
  have ht0 : t 0 = 0 := irregularObsTime_zero 0 (Real.pi / 2) αSeq
  have ht2 : t 2 = 2 * Real.pi := by
    simp only [t, irregularObsTime_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, irregularTimeDiff_apply, αSeq]
    ring
  have hSame : Φ (t 0) (1, 0) = Φ (t 2) (1, 0) := by
    rw [ht0, ht2]
    simp [Φ, Real.cos_two_pi, Real.sin_two_pi]
  have hΔ0 : timeDiff t 0 = Real.pi / 2 := by
    rw [timeDiff_irregularObsTime, irregularTimeDiff_apply]
    simp [αSeq]
  have hΔ2 : timeDiff t 2 = Real.pi := by
    rw [timeDiff_irregularObsTime, irregularTimeDiff_apply]
    simp [αSeq]
    ring
  have hDiff : Φ (timeDiff t 0) (Φ (t 0) (1, 0)) ≠ Φ (timeDiff t 2) (Φ (t 2) (1, 0)) := by
    rw [hΔ0, hΔ2, ht0, ht2]
    simp [Φ, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi, Real.sin_pi]
  refine ⟨Φ, 2 * Real.pi, (1, 0), t, 0, 2, hCont, by positivity, hPer, hFlow, ht, hSame, hDiff,
    flow_satisfiesIrregularDelayModel_one Φ hFlow (1, 0) t,
    not_exists_regularDelayModel_of_irregular_flow Φ hFlow (1, 0) t 0 2 hSame hDiff⟩

/-! ### Multi-step chunked rollout -/

/-- Iterative multi-step rollout over a chunk starting from an initial context `init : ℕ → S` of
delay length `d`: step `0` is `init`, and step `m + 1` updates index `d + m` using the one-step
predictor `step` applied to the previous rollout trajectory. -/
def multistepRollout {S : Type*} (d : ℕ) (step : (ℕ → S) → ℕ → S) (init : ℕ → S) :
    ℕ → ℕ → S
  | 0 => init
  | m + 1 =>
    let prev := multistepRollout d step init m
    fun idx ↦ if idx = d + m then step prev (d + m) else prev idx

@[simp, grind =]
theorem multistepRollout_zero {S : Type*} (d : ℕ) (step : (ℕ → S) → ℕ → S) (init : ℕ → S) :
    multistepRollout d step init 0 = init := by rfl

/-- Definitional unfolding of `multistepRollout` at step `m + 1`. -/
theorem multistepRollout_succ {S : Type*} (d : ℕ) (step : (ℕ → S) → ℕ → S)
    (init : ℕ → S) (m idx : ℕ) :
    multistepRollout d step init (m + 1) idx =
      if idx = d + m then step (multistepRollout d step init m) (d + m)
      else multistepRollout d step init m idx := by rfl

/-- `multistepRollout` preserves all indices strictly before `d` across all rollout steps `m`. -/
theorem multistepRollout_eq_of_lt {S : Type*} (d : ℕ) (step : (ℕ → S) → ℕ → S)
    (init : ℕ → S) (m idx : ℕ) (h : idx < d) :
    multistepRollout d step init m idx = init idx := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [multistepRollout_succ]
    split_ifs with hEq
    · omega
    · exact ih

@[simp, grind =]
theorem multistepRollout_at_horizon {S : Type*} (d : ℕ) (step : (ℕ → S) → ℕ → S)
    (init : ℕ → S) (m : ℕ) :
    multistepRollout d step init (m + 1) (d + m) =
      step (multistepRollout d step init m) (d + m) := by
  rw [multistepRollout_succ]
  split_ifs with hEq
  · rfl
  · contradiction

/-- Chunk prediction over a chunk of total length `d + h`, returning the trajectory after `h`
autoregressive prediction steps from the `d` initial observations in `init`. -/
def chunkPredict {S : Type*} (d h : ℕ) (step : (ℕ → S) → ℕ → S) (init : ℕ → S) : ℕ → S :=
  multistepRollout d step init h

/-- Definitional unfolding of `chunkPredict`. -/
theorem chunkPredict_def {S : Type*} (d h : ℕ) (step : (ℕ → S) → ℕ → S) (init : ℕ → S) :
    chunkPredict d h step init = multistepRollout d step init h := by rfl

@[simp, grind =]
theorem chunkPredict_eq_init_of_lt {S : Type*} (d h : ℕ) (step : (ℕ → S) → ℕ → S)
    (init : ℕ → S) {idx : ℕ} (hidx : idx < d) :
    chunkPredict d h step init idx = init idx :=
  multistepRollout_eq_of_lt d step init h idx hidx

/-- Exact multi-step recovery: if a trajectory `x` satisfies an irregular delay-embedding model
`satisfiesIrregularDelayModel d f x t`, then autoregressive `multistepRollout` driven by
`fun prev idx ↦ f (irregularDelayWindow d prev t (idx - d))` from any initial context `init`
matching `x` on `idx < d` recovers `x idx` exactly for every `idx < d + h`. -/
theorem multistepRollout_exact_of_satisfiesIrregularDelayModel {S : Type*} (d : ℕ)
    (f : (Fin d → S × ℝ) → S) (x : ℕ → S) (t : ℕ → ℝ) (init : ℕ → S)
    (hx : satisfiesIrregularDelayModel d f x t)
    (hinit : ∀ idx < d, init idx = x idx) (h : ℕ) :
    ∀ idx < d + h,
      multistepRollout d (fun prev idx ↦ f (irregularDelayWindow d prev t (idx - d)))
        init h idx = x idx := by
  induction h with
  | zero =>
    intro idx hidx
    rw [multistepRollout_zero]
    exact hinit idx (by omega)
  | succ m ih =>
    intro idx hidx
    rw [multistepRollout_succ]
    split_ifs with hEq
    · subst hEq
      have hwin :
          irregularDelayWindow d
            (multistepRollout d (fun prev idx ↦ f (irregularDelayWindow d prev t (idx - d)))
              init m) t ((d + m) - d) =
          irregularDelayWindow d x t m := by
        ext j
        · simp only [irregularDelayWindow_apply, Nat.add_sub_cancel_left]
          exact ih (m + j.val) (by omega)
        · simp [irregularDelayWindow_apply]
      rw [hwin, ← hx m, Nat.add_comm]
    · exact ih idx (by omega)

/-- Exact chunked prediction recovery under an exact irregular delay-embedding model. -/
theorem chunkPredict_exact_of_satisfiesIrregularDelayModel {S : Type*} (d h : ℕ)
    (f : (Fin d → S × ℝ) → S) (x : ℕ → S) (t : ℕ → ℝ) (init : ℕ → S)
    (hx : satisfiesIrregularDelayModel d f x t)
    (hinit : ∀ idx < d, init idx = x idx) :
    ∀ idx < d + h,
      chunkPredict d h (fun prev idx ↦ f (irregularDelayWindow d prev t (idx - d)))
        init idx = x idx :=
  multistepRollout_exact_of_satisfiesIrregularDelayModel d f x t init hx hinit h

/-! ### Forecast evaluation metrics: Mean Squared Error (`MSE`) and $R^2$ -/

section ForecastMetrics

variable {E : Type*} [NormedAddCommGroup E]

/-- Sum of squared forecast errors $\mathrm{SSE} = \sum_{i=1}^M \|x_i - \hat{x}_i\|^2$. -/
def forecastSSE {M : ℕ} (x xHat : Fin M → E) : ℝ :=
  ∑ i : Fin M, ‖x i - xHat i‖ ^ 2

/-- Definitional unfolding of `forecastSSE`. -/
theorem forecastSSE_def {M : ℕ} (x xHat : Fin M → E) :
    forecastSSE x xHat = ∑ i : Fin M, ‖x i - xHat i‖ ^ 2 := by rfl

/-- Mean squared forecast error $\mathrm{MSE} = \frac{1}{M} \sum_{i=1}^M \|x_i - \hat{x}_i\|^2$. -/
def forecastMSE {M : ℕ} (x xHat : Fin M → E) : ℝ :=
  (M : ℝ)⁻¹ * forecastSSE x xHat

/-- Definitional unfolding of `forecastMSE`. -/
theorem forecastMSE_def {M : ℕ} (x xHat : Fin M → E) :
    forecastMSE x xHat = (M : ℝ)⁻¹ * forecastSSE x xHat := by rfl

/-- The sum of squared forecast errors is always nonnegative. -/
theorem forecastSSE_nonneg {M : ℕ} (x xHat : Fin M → E) : 0 ≤ forecastSSE x xHat :=
  Finset.sum_nonneg (fun i _ ↦ sq_nonneg ‖x i - xHat i‖)

/-- The mean squared forecast error is always nonnegative. -/
theorem forecastMSE_nonneg {M : ℕ} (x xHat : Fin M → E) : 0 ≤ forecastMSE x xHat :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (forecastSSE_nonneg x xHat)

@[simp, grind =]
theorem forecastSSE_self {M : ℕ} (x : Fin M → E) : forecastSSE x x = 0 := by
  simp [forecastSSE_def]

@[simp, grind =]
theorem forecastMSE_self {M : ℕ} (x : Fin M → E) : forecastMSE x x = 0 := by
  simp [forecastMSE_def]

/-- Symmetry of the sum of squared forecast errors. -/
theorem forecastSSE_symm {M : ℕ} (x xHat : Fin M → E) :
    forecastSSE x xHat = forecastSSE xHat x := by
  rw [forecastSSE_def, forecastSSE_def]
  congr 1
  ext i
  rw [norm_sub_rev]

/-- Symmetry of the mean squared forecast error. -/
theorem forecastMSE_symm {M : ℕ} (x xHat : Fin M → E) :
    forecastMSE x xHat = forecastMSE xHat x := by
  rw [forecastMSE_def, forecastSSE_symm, ← forecastMSE_def]

/-- The sum of squared forecast errors vanishes if and only if the prediction equals the ground
truth at every test sample. -/
theorem forecastSSE_eq_zero_iff {M : ℕ} (x xHat : Fin M → E) :
    forecastSSE x xHat = 0 ↔ x = xHat := by
  constructor
  · intro h
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin M)), ‖x i - xHat i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖x i - xHat i‖)).mp h
    ext i
    have hi := sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i))
    exact sub_eq_zero.mp (norm_eq_zero.mp hi)
  · rintro rfl
    exact forecastSSE_self x

/-- For a nonempty test set ($M > 0$), the mean squared forecast error vanishes if and only if the
prediction equals the ground truth at every test sample. -/
theorem forecastMSE_eq_zero_iff {M : ℕ} (hM : 0 < M) (x xHat : Fin M → E) :
    forecastMSE x xHat = 0 ↔ x = xHat := by
  rw [forecastMSE_def, mul_eq_zero]
  have hM0 : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))
  simp [hM0, forecastSSE_eq_zero_iff]

variable [NormedSpace ℝ E]

/-- Empirical mean $\bar{x} = \frac{1}{M} \sum_{i=1}^M x_i$ of $M$ test observations in a normed
space $E$. -/
def testSampleMean {M : ℕ} (x : Fin M → E) : E :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, x i

/-- Definitional unfolding of `testSampleMean`. -/
theorem testSampleMean_def {M : ℕ} (x : Fin M → E) :
    testSampleMean x = (M : ℝ)⁻¹ • ∑ i : Fin M, x i := by rfl

/-- Total sum of squares $\mathrm{TSS} = \sum_{i=1}^M \|x_i - \bar{x}\|^2$ around the test sample
mean $\bar{x}$. -/
def forecastTSS {M : ℕ} (x : Fin M → E) : ℝ :=
  ∑ i : Fin M, ‖x i - testSampleMean x‖ ^ 2

/-- Definitional unfolding of `forecastTSS`. -/
theorem forecastTSS_def {M : ℕ} (x : Fin M → E) :
    forecastTSS x = ∑ i : Fin M, ‖x i - testSampleMean x‖ ^ 2 := by rfl

/-- The total sum of squares is the sum of squared errors of the constant sample-mean predictor. -/
theorem forecastTSS_eq_forecastSSE_mean {M : ℕ} (x : Fin M → E) :
    forecastTSS x = forecastSSE x (fun _ ↦ testSampleMean x) := by rfl

/-- Coefficient of determination
$R^2 = 1 - \frac{\sum_{i=1}^M \|x_i - \hat{x}_i\|^2}{\sum_{i=1}^M \|x_i - \bar{x}\|^2}$. -/
def forecastR2 {M : ℕ} (x xHat : Fin M → E) : ℝ :=
  1 - forecastSSE x xHat / forecastTSS x

/-- Definitional unfolding of `forecastR2`. -/
theorem forecastR2_def {M : ℕ} (x xHat : Fin M → E) :
    forecastR2 x xHat = 1 - forecastSSE x xHat / forecastTSS x := by rfl

/-- The total sum of squares is always nonnegative. -/
theorem forecastTSS_nonneg {M : ℕ} (x : Fin M → E) : 0 ≤ forecastTSS x :=
  forecastSSE_nonneg x (fun _ ↦ testSampleMean x)

/-- For $M > 0$, the total sum of squares equals $M$ times the mean squared error of the constant
sample-mean predictor. -/
theorem forecastTSS_eq_mul_forecastMSE_mean {M : ℕ} (hM : 0 < M) (x : Fin M → E) :
    forecastTSS x = (M : ℝ) * forecastMSE x (fun _ ↦ testSampleMean x) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [forecastMSE_def, ← forecastTSS_eq_forecastSSE_mean, ← mul_assoc, mul_inv_cancel₀ hM0,
    one_mul]

/-- When the test samples have strictly positive total sum of squares ($\mathrm{TSS} > 0$), the
coefficient of determination satisfies $R^2 \le 1$. -/
theorem forecastR2_le_one {M : ℕ} {x : Fin M → E} (hTSS : 0 < forecastTSS x)
    (xHat : Fin M → E) :
    forecastR2 x xHat ≤ 1 := by
  rw [forecastR2_def]
  have hdiv : 0 ≤ forecastSSE x xHat / forecastTSS x :=
    div_nonneg (forecastSSE_nonneg x xHat) (le_of_lt hTSS)
  linarith

@[simp, grind =]
theorem forecastR2_self {M : ℕ} (x : Fin M → E) :
    forecastR2 x x = 1 := by
  simp [forecastR2_def]

/-- When $\mathrm{TSS} > 0$, the coefficient of determination equals $1$ if and only if the
predictions match the test samples identically. -/
theorem forecastR2_eq_one_iff {M : ℕ} {x : Fin M → E} (hTSS : 0 < forecastTSS x)
    (xHat : Fin M → E) :
    forecastR2 x xHat = 1 ↔ x = xHat := by
  rw [forecastR2_def, sub_eq_self, div_eq_zero_iff]
  have hne : forecastTSS x ≠ 0 := ne_of_gt hTSS
  simp [hne, forecastSSE_eq_zero_iff]

@[simp, grind =]
theorem forecastR2_mean_predictor {M : ℕ} {x : Fin M → E} (hTSS : 0 < forecastTSS x) :
    forecastR2 x (fun _ ↦ testSampleMean x) = 0 := by
  rw [forecastR2_def, ← forecastTSS_eq_forecastSSE_mean, div_self (ne_of_gt hTSS), sub_self]

/-- Characterization of negative $R^2$: when $M > 0$ and $\mathrm{TSS} > 0$, a predictor has
$R^2 < 0$ if and only if its mean squared error exceeds the mean squared error of the constant
sample-mean predictor $\bar{x}$. -/
theorem forecastR2_neg_iff_mse_gt_mean_mse {M : ℕ} (hM : 0 < M) {x : Fin M → E}
    (hTSS : 0 < forecastTSS x) (xHat : Fin M → E) :
    forecastR2 x xHat < 0 ↔
      forecastMSE x (fun _ ↦ testSampleMean x) < forecastMSE x xHat := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMinv : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr hMpos
  rw [forecastR2_def, sub_lt_zero, one_lt_div hTSS, forecastMSE_def, forecastMSE_def,
    ← forecastTSS_eq_forecastSSE_mean, mul_lt_mul_iff_right₀ hMinv]

/-- Concrete witness of a test sample and predictor on $\mathrm{Fin}\,2 \to \mathbb{R}$ for which
$\mathrm{TSS} > 0$ and $R^2 < 0$. -/
theorem exists_negative_forecastR2 :
    ∃ (x xHat : Fin 2 → ℝ), 0 < forecastTSS x ∧ forecastR2 x xHat < 0 := by
  have hmean : testSampleMean (![0, 2] : Fin 2 → ℝ) = 1 := by
    simp [testSampleMean_def, Fin.sum_univ_two]
  refine ⟨![0, 2], ![3, -1], ?_, ?_⟩
  · simp [forecastTSS_def, hmean, Fin.sum_univ_two]
    norm_num
  · simp [forecastR2_def, forecastSSE_def, forecastTSS_def, hmean, Fin.sum_univ_two]
    norm_num

end ForecastMetrics

end

end Papers.arxiv_2111_13037
