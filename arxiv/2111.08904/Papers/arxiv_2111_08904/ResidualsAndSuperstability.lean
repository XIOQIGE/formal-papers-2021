module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Ayers, Dmitry Dmitrishin, Ami
   Radunskaya, Alexander Stokolos, Constantine Stokolos, "Search for Invariant Sets of the
   Generalized Tent Map", arXiv:2111.08904, https://arxiv.org/abs/2111.08904. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2111_08904.PredictiveControl
public import Papers.arxiv_2111_08904.TentControl

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Control Residuals, Unimodal Geometry, and Super-Stable Cycles

This module formalizes the numerical checkpoint residuals, parameter interval width decay,
unimodal geometry at the negative-multiplier midpoint control parameter
$\vartheta = H^T / (H^T + 1)$, super-stable $T$-cycles, and explicit $H = 3$ analytical examples
from `arXiv:2111.08904`:

1. **Control and periodicity residuals (`Papers.arxiv_2111_08904.tentControlResidual`,
   `Papers.arxiv_2111_08904.tentPeriodResidual`)**: vanishing on periodic points, convergence to
   zero along orbits converging to a $T$-cycle of `Papers.arxiv_2111_08904.genTentMap`, and
   exponential $O(H^{-T})$ decay of the positive- and negative-multiplier stabilization parameter
   interval lengths.
2. **Global monotonicity, unimodal peak, plateau, and super-stable $T$-cycle at
   $\vartheta = \mathrm{negParamMid}\ H\ T$**: global monotonicity of
   `Papers.arxiv_2111_08904.tentControlArg`, exact $T$-step branch formula on
   $(1/2, 1 - 1/H + 1/(2 H^{T-1}))$, unique turning point
   `Papers.arxiv_2111_08904.tentControlArgPeak`, unimodality of
   `Papers.arxiv_2111_08904.tentControlMap` (monotone on $(-\infty, \hat{x}]$ and antitone on
   $[\hat{x}, \infty)$), constant plateau $H / (H^T + 1)$ on $[1 - 1/(2 H^{T-1}), \infty)$, and
   super-stability and finite-time entry into
   `Papers.arxiv_2111_08904.superstableNegCycle`.
3. **Explicit $H = 3, T = 1$ and $H = 3, T = 2$ analytical formulas**: exact multipliers at the
   fixed points $0$ and $3/4$, and super-stability of the period-$2$ cycle $\{3/10, 9/10\}$ at
   $\vartheta = 9/10$.

## Main declarations

* `Papers.arxiv_2111_08904.tentControlResidual`,
  `Papers.arxiv_2111_08904.tentControlResidual_def`,
  `Papers.arxiv_2111_08904.tentControlResidual_apply`,
  `Papers.arxiv_2111_08904.tentControlResidual_nonneg`,
  `Papers.arxiv_2111_08904.tentControlResidual_eq_zero_of_isPeriodicPt`,
  `Papers.arxiv_2111_08904.tendsto_tentControlResidual_zero_of_tendsto_cycle`.
* `Papers.arxiv_2111_08904.tentPeriodResidual`,
  `Papers.arxiv_2111_08904.tentPeriodResidual_def`,
  `Papers.arxiv_2111_08904.tentPeriodResidual_apply`,
  `Papers.arxiv_2111_08904.tentPeriodResidual_nonneg`,
  `Papers.arxiv_2111_08904.tentPeriodResidual_eq_zero_of_isPeriodicPt`,
  `Papers.arxiv_2111_08904.tendsto_tentPeriodResidual_zero_of_tendsto_cycle`.
* `Papers.arxiv_2111_08904.posParamInterval_length`,
  `Papers.arxiv_2111_08904.negParamInterval_length`,
  `Papers.arxiv_2111_08904.tendsto_posParamInterval_length_zero`,
  `Papers.arxiv_2111_08904.tendsto_negParamInterval_length_zero`.
* `Papers.arxiv_2111_08904.monotone_tentControlArg_negParamMid`,
  `Papers.arxiv_2111_08904.iterate_genTentMap_peak_branch`,
  `Papers.arxiv_2111_08904.tentControlArgPeak`,
  `Papers.arxiv_2111_08904.tentControlArgPeak_def`,
  `Papers.arxiv_2111_08904.tentControlArgPeak_apply`,
  `Papers.arxiv_2111_08904.half_lt_tentControlArgPeak`,
  `Papers.arxiv_2111_08904.tentControlArgPeak_lt_plateauThreshold`,
  `Papers.arxiv_2111_08904.tentControlArg_negParamMid_peak`,
  `Papers.arxiv_2111_08904.existsUnique_tentControlArg_negParamMid_eq_half`,
  `Papers.arxiv_2111_08904.tentControlMap_negParamMid_peak`,
  `Papers.arxiv_2111_08904.monotoneOn_tentControlMap_negParamMid_left`,
  `Papers.arxiv_2111_08904.antitoneOn_tentControlMap_negParamMid_right`,
  `Papers.arxiv_2111_08904.tentControlArg_negParamMid_plateau`,
  `Papers.arxiv_2111_08904.tentControlMap_negParamMid_plateau`,
  `Papers.arxiv_2111_08904.tentControl_plateau_value_counterexample`.
* `Papers.arxiv_2111_08904.superstableNegCycle`,
  `Papers.arxiv_2111_08904.superstableNegCycle_def`,
  `Papers.arxiv_2111_08904.superstableNegCycle_apply`,
  `Papers.arxiv_2111_08904.isCycle_superstableNegCycle`,
  `Papers.arxiv_2111_08904.tentCycleMultiplier_superstableNegCycle`,
  `Papers.arxiv_2111_08904.hasDerivAt_iterate_superstableNegCycle_eq_zero`,
  `Papers.arxiv_2111_08904.isLocallyAsymptoticallyStableCycle_superstableNegCycle`,
  `Papers.arxiv_2111_08904.tentControlMap_negParamMid_enters_superstableNegCycle`.
* `Papers.arxiv_2111_08904.tentControlMap_three_one_zero_deriv`,
  `Papers.arxiv_2111_08904.tentControlMap_three_one_three_fourths_deriv`,
  `Papers.arxiv_2111_08904.tentControlMap_three_two_superstable_periodTwo`.

## Source correspondence

Corresponds to `Tent.tex` (`arXiv:2111.08904`):
* Section `\label{sec:ComputationalParticularities}`:
  `Papers.arxiv_2111_08904.tentControlResidual`, `Papers.arxiv_2111_08904.tentPeriodResidual`,
  `Papers.arxiv_2111_08904.tendsto_tentControlResidual_zero_of_tendsto_cycle`,
  `Papers.arxiv_2111_08904.tendsto_tentPeriodResidual_zero_of_tendsto_cycle`,
  `Papers.arxiv_2111_08904.posParamInterval_length`,
  `Papers.arxiv_2111_08904.negParamInterval_length`,
  `Papers.arxiv_2111_08904.tendsto_posParamInterval_length_zero`,
  `Papers.arxiv_2111_08904.tendsto_negParamInterval_length_zero`.
* Section `\label{sec:GraphicalStudy}`:
  `Papers.arxiv_2111_08904.tentControlMap_three_one_zero_deriv`,
  `Papers.arxiv_2111_08904.tentControlMap_three_one_three_fourths_deriv`,
  `Papers.arxiv_2111_08904.tentControlMap_three_two_superstable_periodTwo`,
  `Papers.arxiv_2111_08904.monotone_tentControlArg_negParamMid`,
  `Papers.arxiv_2111_08904.iterate_genTentMap_peak_branch`,
  `Papers.arxiv_2111_08904.tentControlArgPeak`,
  `Papers.arxiv_2111_08904.tentControlArg_negParamMid_peak`,
  `Papers.arxiv_2111_08904.existsUnique_tentControlArg_negParamMid_eq_half`,
  `Papers.arxiv_2111_08904.tentControlMap_negParamMid_peak`,
  `Papers.arxiv_2111_08904.monotoneOn_tentControlMap_negParamMid_left`,
  `Papers.arxiv_2111_08904.antitoneOn_tentControlMap_negParamMid_right`,
  `Papers.arxiv_2111_08904.tentControlArg_negParamMid_plateau`,
  `Papers.arxiv_2111_08904.tentControlMap_negParamMid_plateau`,
  `Papers.arxiv_2111_08904.superstableNegCycle`,
  `Papers.arxiv_2111_08904.isCycle_superstableNegCycle`,
  `Papers.arxiv_2111_08904.tentCycleMultiplier_superstableNegCycle`,
  `Papers.arxiv_2111_08904.hasDerivAt_iterate_superstableNegCycle_eq_zero`,
  `Papers.arxiv_2111_08904.isLocallyAsymptoticallyStableCycle_superstableNegCycle`,
  `Papers.arxiv_2111_08904.tentControlMap_negParamMid_enters_superstableNegCycle`.

## Formalization Notes

* In Section `\label{sec:GraphicalStudy}` (`Tent.tex`), the plateau value of $F(x)$ for
  $\vartheta = H^T / (H^T + 1)$ and $x \ge 1 - 1 / (2 H^{T-1})$ is written as
  $H^T / (H^T + 1)$ (and the plateau region is stated as $x_0 \ge \hat{x}$ with
  $x_1 = H^T / (H^T + 1)$). Because $\zeta(x) = H^T / (H^T + 1) > 1/2$ on the plateau,
  $F(x) = f(\zeta(x)) = H / (H^T + 1)$, and at $x_0 = \hat{x} < 1 - 1 / (2 H^{T-1})$ one has
  $F(\hat{x}) = H / 2$; see `Papers.arxiv_2111_08904.tentControlMap_negParamMid_plateau` and
  `Papers.arxiv_2111_08904.tentControl_plateau_value_counterexample`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2111_08904

/-! ### Section 1: Control residuals and parameter interval widths -/

section ResidualsAndIntervalWidths

/-- Control discrepancy residual $U(x) = |F(x) - f(x)|$ comparing the controlled tent map
`tentControlMap H T ϑ` with the uncontrolled generalized tent map `genTentMap H`. -/
noncomputable def tentControlResidual (H : ℝ) (T : ℕ) (ϑ x : ℝ) : ℝ :=
  |tentControlMap H T ϑ x - genTentMap H x|

/-- Definitional equality for `tentControlResidual`. -/
theorem tentControlResidual_def (H : ℝ) (T : ℕ) (ϑ x : ℝ) :
    tentControlResidual H T ϑ x = |tentControlMap H T ϑ x - genTentMap H x| := rfl

/-- Pointwise evaluation of `tentControlResidual`. -/
@[simp, grind =]
theorem tentControlResidual_apply (H : ℝ) (T : ℕ) (ϑ x : ℝ) :
    tentControlResidual H T ϑ x = |tentControlMap H T ϑ x - genTentMap H x| := rfl

/-- Nonnegativity of `tentControlResidual`. -/
theorem tentControlResidual_nonneg (H : ℝ) (T : ℕ) (ϑ x : ℝ) :
    0 ≤ tentControlResidual H T ϑ x :=
  abs_nonneg _

/-- Vanishing of `tentControlResidual` at any $T$-periodic point of `genTentMap H`. -/
theorem tentControlResidual_eq_zero_of_isPeriodicPt {H : ℝ} {T : ℕ} {ϑ x : ℝ}
    (hx : Function.IsPeriodicPt (genTentMap H) T x) :
    tentControlResidual H T ϑ x = 0 := by
  have hper : (genTentMap H)^[T] x = x := hx
  have harg : tentControlArg H T ϑ x = x := by
    rw [tentControlArg_apply, hper]
    ring
  rw [tentControlResidual_apply, tentControlMap_apply, harg, sub_self, abs_zero]

/-- Periodicity residual $\hat{U}(x) = |F^T(x) - x|$ measuring $T$-periodicity of an iterate. -/
noncomputable def tentPeriodResidual (F : ℝ → ℝ) (T : ℕ) (x : ℝ) : ℝ :=
  |F^[T] x - x|

/-- Definitional equality for `tentPeriodResidual`. -/
theorem tentPeriodResidual_def (F : ℝ → ℝ) (T : ℕ) (x : ℝ) :
    tentPeriodResidual F T x = |F^[T] x - x| := rfl

/-- Pointwise evaluation of `tentPeriodResidual`. -/
@[simp, grind =]
theorem tentPeriodResidual_apply (F : ℝ → ℝ) (T : ℕ) (x : ℝ) :
    tentPeriodResidual F T x = |F^[T] x - x| := rfl

/-- Nonnegativity of `tentPeriodResidual`. -/
theorem tentPeriodResidual_nonneg (F : ℝ → ℝ) (T : ℕ) (x : ℝ) :
    0 ≤ tentPeriodResidual F T x :=
  abs_nonneg _

/-- Vanishing of `tentPeriodResidual` at any $T$-periodic point of `F`. -/
theorem tentPeriodResidual_eq_zero_of_isPeriodicPt {F : ℝ → ℝ} {T : ℕ} {x : ℝ}
    (hx : Function.IsPeriodicPt F T x) :
    tentPeriodResidual F T x = 0 := by
  rw [tentPeriodResidual_apply, hx.eq, sub_self, abs_zero]

private lemma tendsto_comp_zero_of_tendsto_cycle {g : ℝ → ℝ} (hg_cont : Continuous g)
    {T : ℕ} (hT : 0 < T) {η : Fin T → ℝ} (hg_zero : ∀ j : Fin T, g (η j) = 0)
    {u : ℕ → ℝ} {idx : ℕ → Fin T}
    (hu : Tendsto (fun n : ℕ ↦ |u n - η (idx n)|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ g (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  have hcont_j : ∀ j : Fin T, ∃ δ > 0, ∀ x : ℝ, |x - η j| < δ → |g x| < ε := by
    intro j
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hdist : dist (g x) (g (η j)) < ε := hball (by simpa [Real.dist_eq] using hx)
    simpa [Real.dist_eq, hg_zero j] using hdist
  choose δ_fn hδ_pos hδ_prop using hcont_j
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne δ_fn
  have hδ_pos' : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδ_pos j
  obtain ⟨N, hN⟩ := hu δ hδ_pos'
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff : |u n - η (idx n)| < δ := by
    simpa [Real.dist_eq] using hN n hn
  have hlt : |g (u n)| < ε :=
    hδ_prop (idx n) (u n) (hdiff.trans_le (Finset.inf'_le δ_fn (Finset.mem_univ (idx n))))
  simpa [Real.dist_eq] using hlt

/-- If an orbit of `tentControlMap H T ϑ` converges to a $T$-cycle `η` of `genTentMap H`,
then the control residual `tentControlResidual H T ϑ` along the orbit converges to $0$. -/
theorem tendsto_tentControlResidual_zero_of_tendsto_cycle
    {H : ℝ} {T : ℕ} {η : Fin T → ℝ} (hcyc : IsCycle (genTentMap H) T η)
    {ϑ x₀ : ℝ} {k : Fin T}
    (htend : Tendsto
      (fun n : ℕ ↦ |(tentControlMap H T ϑ)^[n] x₀ - η ⟨(k.1 + n) % T, Nat.mod_lt _ hcyc.pos⟩|)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ tentControlResidual H T ϑ ((tentControlMap H T ϑ)^[n] x₀))
      atTop (𝓝 0) := by
  have hcont : Continuous (tentControlResidual H T ϑ) := by
    change Continuous (fun x ↦ |tentControlMap H T ϑ x - genTentMap H x|)
    exact ((continuous_tentControlMap H T ϑ).sub (continuous_genTentMap H)).abs
  have hzero : ∀ j : Fin T, tentControlResidual H T ϑ (η j) = 0 :=
    fun j ↦ tentControlResidual_eq_zero_of_isPeriodicPt (hcyc.isPeriodicPt j)
  exact tendsto_comp_zero_of_tendsto_cycle hcont hcyc.pos hzero htend

/-- If an orbit of `tentControlMap H T ϑ` converges to a $T$-cycle `η` of `genTentMap H`,
then the period-$T$ residual `tentPeriodResidual` along the orbit converges to $0$. -/
theorem tendsto_tentPeriodResidual_zero_of_tendsto_cycle
    {H : ℝ} {T : ℕ} {η : Fin T → ℝ} (hcyc : IsCycle (genTentMap H) T η)
    {ϑ x₀ : ℝ} {k : Fin T}
    (htend : Tendsto
      (fun n : ℕ ↦ |(tentControlMap H T ϑ)^[n] x₀ - η ⟨(k.1 + n) % T, Nat.mod_lt _ hcyc.pos⟩|)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      tentPeriodResidual (tentControlMap H T ϑ) T ((tentControlMap H T ϑ)^[n] x₀))
      atTop (𝓝 0) := by
  let F := tentControlMap H T ϑ
  have hcycF : IsCycle F T η := isCycle_tentControlMap hcyc ϑ
  have hcont : Continuous (tentPeriodResidual F T) := by
    change Continuous (fun x ↦ |F^[T] x - x|)
    exact (((continuous_tentControlMap H T ϑ).iterate T).sub continuous_id).abs
  have hzero : ∀ j : Fin T, tentPeriodResidual F T (η j) = 0 :=
    fun j ↦ tentPeriodResidual_eq_zero_of_isPeriodicPt (hcycF.isPeriodicPt j)
  exact tendsto_comp_zero_of_tendsto_cycle hcont hcyc.pos hzero htend

private lemma two_le_pow_of_two_le {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    2 ≤ H ^ T := by
  calc (2 : ℝ) ≤ H := hH
    _ = H ^ 1 := (pow_one H).symm
    _ ≤ H ^ T := pow_le_pow_right₀ (by linarith) hT

/-- Exact length of the positive-multiplier stabilization parameter interval
$(\mathrm{posParamLower}\ H\ T, \mathrm{posParamUpper}\ H\ T)$ for $H \ge 2$ and $T \ge 1$. -/
theorem posParamInterval_length {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    posParamUpper H T - posParamLower H T = 2 / (H * (H ^ T - 1)) := by
  have hHT := two_le_pow_of_two_le hH hT
  have hH_ne : H ≠ 0 := by linarith
  have hsub_ne : H ^ T - 1 ≠ 0 := by linarith
  rw [posParamUpper_apply, posParamLower_apply]
  field_simp [hH_ne, hsub_ne]
  ring

/-- Exact length of the negative-multiplier stabilization parameter interval
$(\mathrm{negParamLower}\ H\ T, \mathrm{negParamUpper}\ H\ T)$ for $H \ge 2$ and $T \ge 1$. -/
theorem negParamInterval_length {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    negParamUpper H T - negParamLower H T = 2 / (H * (H ^ T + 1)) := by
  have hHT := two_le_pow_of_two_le hH hT
  have hH_ne : H ≠ 0 := by linarith
  have hadd_ne : H ^ T + 1 ≠ 0 := by linarith
  rw [negParamUpper_apply, negParamLower_apply]
  field_simp [hH_ne, hadd_ne]
  ring

/-- Exponential decay to $0$ of the positive-multiplier parameter interval length as
$T \to \infty$ when $H \ge 2$. -/
theorem tendsto_posParamInterval_length_zero {H : ℝ} (hH : 2 ≤ H) :
    Tendsto (fun T : ℕ ↦ posParamUpper H T - posParamLower H T) atTop (𝓝 0) := by
  have hpow : Tendsto (fun T : ℕ ↦ H ^ T) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have hsub : Tendsto (fun T : ℕ ↦ H ^ T - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) hpow
  have hden : Tendsto (fun T : ℕ ↦ H * (H ^ T - 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) hsub
  have hdiv : Tendsto (fun T : ℕ ↦ (2 : ℝ) / (H * (H ^ T - 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (posParamInterval_length hH hT).symm

/-- Exponential decay to $0$ of the negative-multiplier parameter interval length as
$T \to \infty$ when $H \ge 2$. -/
theorem tendsto_negParamInterval_length_zero {H : ℝ} (hH : 2 ≤ H) :
    Tendsto (fun T : ℕ ↦ negParamUpper H T - negParamLower H T) atTop (𝓝 0) := by
  have hpow : Tendsto (fun T : ℕ ↦ H ^ T) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have hadd : Tendsto (fun T : ℕ ↦ H ^ T + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) hpow
  have hden : Tendsto (fun T : ℕ ↦ H * (H ^ T + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) hadd
  have hdiv : Tendsto (fun T : ℕ ↦ (2 : ℝ) / (H * (H ^ T + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (negParamInterval_length hH hT).symm

end ResidualsAndIntervalWidths

/-! ### Section 2: Unimodal geometry and super-stable cycles at the midpoint parameter -/

section UnimodalAndSuperstability

/-- Global monotonicity of `tentControlArg H T (negParamMid H T)` on $\mathbb{R}$ for all
$H \ge 0$ and $T \in \mathbb{N}$. -/
theorem monotone_tentControlArg_negParamMid {H : ℝ} (hH : 0 ≤ H) (T : ℕ) :
    Monotone (tentControlArg H T (negParamMid H T)) := by
  intro x y hxy
  have hden : 0 < H ^ T + 1 := by positivity
  have hlip := abs_iterate_genTentMap_sub_le hH x y T
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_le] at hlip
  have hdiff :
      tentControlArg H T (negParamMid H T) y - tentControlArg H T (negParamMid H T) x =
        (H ^ T * (y - x) + ((genTentMap H)^[T] y - (genTentMap H)^[T] x)) / (H ^ T + 1) := by
    rw [tentControlArg_apply, tentControlArg_apply, negParamMid_apply]
    field_simp [hden.ne']
    ring
  have hnum : 0 ≤ H ^ T * (y - x) + ((genTentMap H)^[T] y - (genTentMap H)^[T] x) := by
    linarith [hlip.1]
  linarith [div_nonneg hnum hden.le]

/-- Exact $T$-step branch calculation on the monotone interval
$(1/2, 1 - 1/H + 1/(2 H^{T-1}))$ for $H \ge 2$ and $T \ge 2$. -/
theorem iterate_genTentMap_peak_branch {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T)
    {α : ℝ} (hα : α ∈ Set.Ioo (-1 / 2 * H ^ (T - 1) * (H - 2)) (H / 2)) :
    let x : ℝ := 1 - 1 / H + α / H ^ T
    1 / 2 < x ∧ x < 1 - 1 / H + 1 / (2 * H ^ (T - 1)) ∧
      genTentMap H x = 1 - α / H ^ (T - 1) ∧ 1 / 2 < genTentMap H x ∧
      (genTentMap H)^[T] x = α := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 2 := ⟨T - 2, by omega⟩
  have hksub : k + 2 - 1 = k + 1 := by omega
  rw [hksub] at hα ⊢
  rcases hα with ⟨hα_lo, hα_hi⟩
  have hH_pos : 0 < H := by linarith
  have hHk1_pos : 0 < H ^ (k + 1) := pow_pos hH_pos (k + 1)
  have hHk2_pos : 0 < H ^ (k + 2) := pow_pos hH_pos (k + 2)
  have h1Hk : (1 : ℝ) ≤ H ^ k := one_le_pow₀ (by linarith)
  let x : ℝ := 1 - 1 / H + α / H ^ (k + 2)
  have hx_gt : 1 / 2 < x := by
    have hnum : 0 < α - (-1 / 2 * H ^ (k + 1) * (H - 2)) := by linarith
    have hdiff : x - 1 / 2 = (α - (-1 / 2 * H ^ (k + 1) * (H - 2))) / H ^ (k + 2) := by
      dsimp only [x]
      field_simp [hH_pos.ne']
      ring
    linarith [div_pos hnum hHk2_pos]
  have hx_lt : x < 1 - 1 / H + 1 / (2 * H ^ (k + 1)) := by
    have hdiv : α / H ^ (k + 2) < (H / 2) / H ^ (k + 2) :=
      div_lt_div_of_pos_right hα_hi hHk2_pos
    have heq : (H / 2) / H ^ (k + 2) = 1 / (2 * H ^ (k + 1)) := by
      field_simp [hH_pos.ne']
      ring
    dsimp only [x]
    linarith
  have hfx_eq : genTentMap H x = 1 - α / H ^ (k + 1) := by
    rw [genTentMap_of_gt_half hx_gt]
    dsimp only [x]
    field_simp [hH_pos.ne']
    ring
  have hfx_gt : 1 / 2 < genTentMap H x := by
    have hdiv : α / H ^ (k + 1) < (H / 2) / H ^ (k + 1) :=
      div_lt_div_of_pos_right hα_hi hHk1_pos
    have heq : (H / 2) / H ^ (k + 1) = 1 / (2 * H ^ k) := by
      field_simp [hH_pos.ne']
      ring
    have hle : 1 / (2 * H ^ k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [hfx_eq]
    linarith
  have hiter : ∀ j : ℕ, j ≤ k → (genTentMap H)^[j + 2] x = α / H ^ (k - j) := by
    intro j hj
    induction j with
    | zero =>
      rw [Function.iterate_succ_apply', Function.iterate_one, genTentMap_of_gt_half hfx_gt,
        hfx_eq, Nat.sub_zero]
      field_simp [hH_pos.ne']
      ring
    | succ j ih =>
      have hj_lt : j < k := hj
      have hj_le : j ≤ k := Nat.le_of_lt hj_lt
      have hkj_pos : 0 < H ^ (k - j) := pow_pos hH_pos (k - j)
      have h1Hk1 : (1 : ℝ) ≤ H ^ (k - j - 1) := one_le_pow₀ (by linarith)
      have hpow_split : H ^ (k - j) = H ^ (k - j - 1) * H := by
        rw [← pow_succ]
        congr 1
        omega
      have hprev_le : (genTentMap H)^[j + 2] x ≤ 1 / 2 := by
        rw [ih hj_le]
        have hdiv : α / H ^ (k - j) < (H / 2) / H ^ (k - j) :=
          div_lt_div_of_pos_right hα_hi hkj_pos
        have heq : (H / 2) / H ^ (k - j) = 1 / (2 * H ^ (k - j - 1)) := by
          rw [hpow_split]
          field_simp [hH_pos.ne']
        have hle : 1 / (2 * H ^ (k - j - 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      rw [Function.iterate_succ_apply', genTentMap_of_le_half hprev_le, ih hj_le, hpow_split]
      have hsub2 : k - (j + 1) = k - j - 1 := by omega
      rw [hsub2]
      field_simp [hH_pos.ne']
  have hfT : (genTentMap H)^[k + 2] x = α := by
    have hk_eq := hiter k le_rfl
    simpa only [Nat.sub_self, pow_zero, div_one] using hk_eq
  exact ⟨hx_gt, hx_lt, hfx_eq, hfx_gt, hfT⟩

/-- Turning point $\hat{x} = \frac{3}{4} - \frac{1}{2H} + \frac{1}{4 H^T}$ where
`tentControlArg H T (negParamMid H T)` crosses $1/2$ and `tentControlMap H T (negParamMid H T)`
attains its global maximum $H/2$. -/
noncomputable def tentControlArgPeak (H : ℝ) (T : ℕ) : ℝ :=
  3 / 4 - 1 / (2 * H) + 1 / (4 * H ^ T)

/-- Definitional equality for `tentControlArgPeak`. -/
theorem tentControlArgPeak_def (H : ℝ) (T : ℕ) :
    tentControlArgPeak H T = 3 / 4 - 1 / (2 * H) + 1 / (4 * H ^ T) := rfl

/-- Pointwise evaluation of `tentControlArgPeak`. -/
@[simp, grind =]
theorem tentControlArgPeak_apply (H : ℝ) (T : ℕ) :
    tentControlArgPeak H T = 3 / 4 - 1 / (2 * H) + 1 / (4 * H ^ T) := rfl

/-- Lower bound $1/2 < \mathrm{tentControlArgPeak}\ H\ T$ for $H \ge 2$. -/
theorem half_lt_tentControlArgPeak {H : ℝ} (hH : 2 ≤ H) (T : ℕ) :
    1 / 2 < tentControlArgPeak H T := by
  have h2H : 1 / (2 * H) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hHT : 0 < 1 / (4 * H ^ T) := by positivity
  rw [tentControlArgPeak_apply]
  linarith

/-- Upper bound $\mathrm{tentControlArgPeak}\ H\ T < 1 - 1 / (2 H^{T-1})$ placing the peak
strictly to the left of the plateau threshold when $H \ge 2$ and $T \ge 2$. -/
theorem tentControlArgPeak_lt_plateauThreshold {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    tentControlArgPeak H T < 1 - 1 / (2 * H ^ (T - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 2 := ⟨T - 2, by omega⟩
  have hksub : k + 2 - 1 = k + 1 := by omega
  rw [hksub]
  have hH_pos : 0 < H := by linarith
  have hHk2_pos : 0 < H ^ (k + 2) := pow_pos hH_pos (k + 2)
  have hH2_le : H ^ 2 ≤ H ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hfrac : (2 * H + 1) / (4 * H ^ (k + 2)) ≤ (2 * H + 1) / (4 * H ^ 2) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have hle_quarter : (2 * H + 1) / (4 * H ^ 2) < 1 / 4 + 1 / (2 * H) := by
    rw [← sub_pos]
    have hdiff : 1 / 4 + 1 / (2 * H) - (2 * H + 1) / (4 * H ^ 2) =
        (H ^ 2 - 1) / (4 * H ^ 2) := by
      field_simp [hH_pos.ne']
      ring
    have hH2_gt : 1 < H ^ 2 := by nlinarith
    rw [hdiff]
    exact div_pos (by linarith) (by positivity)
  have hsub : (1 - 1 / (2 * H ^ (k + 1))) - tentControlArgPeak H (k + 2) =
      (1 / 4 + 1 / (2 * H)) - (2 * H + 1) / (4 * H ^ (k + 2)) := by
    rw [tentControlArgPeak_apply]
    field_simp [hH_pos.ne']
    ring
  linarith

private lemma tentControlArgPeak_mem_peakBranch {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    tentControlArgPeak H T ∈ Set.Ioo (1 / 2) (1 - 1 / H + 1 / (2 * H ^ (T - 1))) := by
  refine ⟨half_lt_tentControlArgPeak hH T, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 2 := ⟨T - 2, by omega⟩
  have hksub : k + 2 - 1 = k + 1 := by omega
  rw [hksub]
  have hH_pos : 0 < H := by linarith
  have h2H : 1 / (2 * H) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpos : 0 < (2 * H - 1) / (4 * H ^ (k + 2)) := div_pos (by linarith) (by positivity)
  have hdiff : (1 - 1 / H + 1 / (2 * H ^ (k + 1))) - tentControlArgPeak H (k + 2) =
      (1 / 4 - 1 / (2 * H)) + (2 * H - 1) / (4 * H ^ (k + 2)) := by
    rw [tentControlArgPeak_apply]
    field_simp [hH_pos.ne']
    ring
  linarith

private lemma iterate_genTentMap_tentControlArgPeak {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    (genTentMap H)^[T] (tentControlArgPeak H T) =
      1 / 4 - 1 / 4 * H ^ T + 1 / 2 * H ^ (T - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 2 := ⟨T - 2, by omega⟩
  have hksub : k + 2 - 1 = k + 1 := by omega
  rw [hksub]
  have hH_pos : 0 < H := by linarith
  let α : ℝ := 1 / 4 - 1 / 4 * H ^ (k + 2) + 1 / 2 * H ^ (k + 1)
  have hα_lo : -1 / 2 * H ^ (k + 1) * (H - 2) < α := by
    have hdiff : α - (-1 / 2 * H ^ (k + 1) * (H - 2)) =
        1 / 4 * H ^ (k + 1) * (H - 2) + 1 / 4 := by
      dsimp only [α]
      ring
    have hnn : 0 ≤ 1 / 4 * H ^ (k + 1) * (H - 2) := by positivity
    linarith
  have hα_hi : α < H / 2 := by
    have hdiff : H / 2 - α = 1 / 4 * H ^ (k + 1) * (H - 2) + (2 * H - 1) / 4 := by
      dsimp only [α]
      ring
    have hnn : 0 ≤ 1 / 4 * H ^ (k + 1) * (H - 2) := by positivity
    linarith
  have hbranch := iterate_genTentMap_peak_branch hH (by omega : 2 ≤ k + 2) ⟨hα_lo, hα_hi⟩
  have hx_eq : 1 - 1 / H + α / H ^ (k + 2) = tentControlArgPeak H (k + 2) := by
    rw [tentControlArgPeak_apply]
    dsimp only [α]
    field_simp [hH_pos.ne']
    ring
  have hfT := hbranch.2.2.2.2
  simpa only [hx_eq] using hfT

/-- Evaluation of `tentControlArg H T (negParamMid H T)` at `tentControlArgPeak H T`:
$\zeta(\hat{x}) = 1/2$ for $H \ge 2$ and $T \ge 2$. -/
theorem tentControlArg_negParamMid_peak {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    tentControlArg H T (negParamMid H T) (tentControlArgPeak H T) = 1 / 2 := by
  have hH_pos : 0 < H := by linarith
  have hden : H ^ T + 1 ≠ 0 := by positivity
  have hT1 : H ^ T = H ^ (T - 1) * H := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 2 := ⟨T - 2, by omega⟩
    have hksub : k + 2 - 1 = k + 1 := by omega
    rw [hksub]
    ring
  rw [tentControlArg_apply, negParamMid_apply, iterate_genTentMap_tentControlArgPeak hH hT,
    tentControlArgPeak_apply]
  field_simp [hH_pos.ne', hden]
  rw [hT1]
  ring

/-- Existence and uniqueness of the solution to $\zeta(x) = 1/2$ in the open interval
$(1/2, 1 - 1/H + 1/(2 H^{T-1}))$ for $H \ge 2$ and $T \ge 2$. -/
theorem existsUnique_tentControlArg_negParamMid_eq_half
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    ∃! x ∈ Set.Ioo (1 / 2) (1 - 1 / H + 1 / (2 * H ^ (T - 1))),
      tentControlArg H T (negParamMid H T) x = 1 / 2 := by
  refine ⟨tentControlArgPeak H T,
    ⟨tentControlArgPeak_mem_peakBranch hH hT, tentControlArg_negParamMid_peak hH hT⟩, ?_⟩
  rintro y ⟨⟨hy_lo, hy_hi⟩, hy_eq⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 2 := ⟨T - 2, by omega⟩
  have hksub : k + 2 - 1 = k + 1 := by omega
  rw [hksub] at hy_hi
  have hH_pos : 0 < H := by linarith
  have hHk1_pos : 0 < H ^ (k + 1) := pow_pos hH_pos (k + 1)
  have hHk2_pos : 0 < H ^ (k + 2) := pow_pos hH_pos (k + 2)
  have hden : H ^ (k + 2) + 1 ≠ 0 := by positivity
  let β : ℝ := H ^ (k + 2) * (y - (1 - 1 / H))
  have hβ_lo : -1 / 2 * H ^ (k + 1) * (H - 2) < β := by
    have hmul : H ^ (k + 2) * (1 / 2 - (1 - 1 / H)) < H ^ (k + 2) * (y - (1 - 1 / H)) :=
      mul_lt_mul_of_pos_left (by linarith) hHk2_pos
    have heq : H ^ (k + 2) * (1 / 2 - (1 - 1 / H)) = -1 / 2 * H ^ (k + 1) * (H - 2) := by
      field_simp [hH_pos.ne']
      ring
    dsimp only [β]
    linarith
  have hβ_hi : β < H / 2 := by
    have hmul : H ^ (k + 2) * (y - (1 - 1 / H)) <
        H ^ (k + 2) * (1 / (2 * H ^ (k + 1))) :=
      mul_lt_mul_of_pos_left (by linarith) hHk2_pos
    have heq : H ^ (k + 2) * (1 / (2 * H ^ (k + 1))) = H / 2 := by
      field_simp [hH_pos.ne']
      ring
    dsimp only [β]
    linarith
  have hbranch := iterate_genTentMap_peak_branch hH (by omega : 2 ≤ k + 2) ⟨hβ_lo, hβ_hi⟩
  have hy_rep : 1 - 1 / H + β / H ^ (k + 2) = y := by
    dsimp only [β]
    field_simp [hH_pos.ne']
    ring
  have hfTy : (genTentMap H)^[k + 2] y = β := by
    have hfT := hbranch.2.2.2.2
    simpa only [hy_rep] using hfT
  rw [tentControlArg_apply, negParamMid_apply, hfTy] at hy_eq
  have hy_rep' : y = 1 - 1 / H + β / H ^ (k + 2) := hy_rep.symm
  have hlin : (H ^ (k + 2) / (H ^ (k + 2) + 1)) * (1 - 1 / H + β / H ^ (k + 2)) +
      (1 - H ^ (k + 2) / (H ^ (k + 2) + 1)) * β =
      (H ^ (k + 2) - H ^ (k + 1) + 2 * β) / (H ^ (k + 2) + 1) := by
    field_simp [hH_pos.ne', hden]
    ring
  rw [hy_rep', hlin] at hy_eq
  have hβ_val : β = 1 / 4 - 1 / 4 * H ^ (k + 2) + 1 / 2 * H ^ (k + 1) := by
    have hmul : (H ^ (k + 2) - H ^ (k + 1) + 2 * β) * 2 = 1 * (H ^ (k + 2) + 1) :=
      (div_eq_div_iff hden (by norm_num)).mp hy_eq
    linarith
  rw [hy_rep', hβ_val, tentControlArgPeak_apply]
  field_simp [hH_pos.ne']
  ring

/-- Global peak value $F(\hat{x}) = H/2$ of `tentControlMap H T (negParamMid H T)` for
$H \ge 2$ and $T \ge 2$. -/
theorem tentControlMap_negParamMid_peak {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    tentControlMap H T (negParamMid H T) (tentControlArgPeak H T) = H / 2 := by
  rw [tentControlMap_apply, tentControlArg_negParamMid_peak hH hT, genTentMap_half]

/-- Monotonicity of `tentControlMap H T (negParamMid H T)` on $(-\infty, \hat{x}]$ for
$H \ge 2$ and $T \ge 2$. -/
theorem monotoneOn_tentControlMap_negParamMid_left
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    MonotoneOn (tentControlMap H T (negParamMid H T)) (Set.Iic (tentControlArgPeak H T)) := by
  intro x hx y hy hxy
  have hH_nn : 0 ≤ H := by linarith
  have hmono := monotone_tentControlArg_negParamMid hH_nn T
  have hpeak := tentControlArg_negParamMid_peak hH hT
  have hzx : tentControlArg H T (negParamMid H T) x ≤ 1 / 2 :=
    (hmono hx).trans_eq hpeak
  have hzy : tentControlArg H T (negParamMid H T) y ≤ 1 / 2 :=
    (hmono hy).trans_eq hpeak
  rw [tentControlMap_apply, tentControlMap_apply,
    genTentMap_of_le_half hzx, genTentMap_of_le_half hzy]
  exact mul_le_mul_of_nonneg_left (hmono hxy) hH_nn

/-- Antitonicity of `tentControlMap H T (negParamMid H T)` on $[\hat{x}, \infty)$ for
$H \ge 2$ and $T \ge 2$. -/
theorem antitoneOn_tentControlMap_negParamMid_right
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    AntitoneOn (tentControlMap H T (negParamMid H T)) (Set.Ici (tentControlArgPeak H T)) := by
  intro x hx y hy hxy
  have hH_nn : 0 ≤ H := by linarith
  have hmono := monotone_tentControlArg_negParamMid hH_nn T
  have hpeak := tentControlArg_negParamMid_peak hH hT
  have hzx : 1 / 2 ≤ tentControlArg H T (negParamMid H T) x :=
    hpeak.symm.trans_le (hmono hx)
  have hzy : 1 / 2 ≤ tentControlArg H T (negParamMid H T) y :=
    hpeak.symm.trans_le (hmono hy)
  rw [tentControlMap_apply, tentControlMap_apply,
    genTentMap_of_half_le hzx, genTentMap_of_half_le hzy]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hmono hxy) 1) hH_nn

/-- Constant value of `tentControlArg H T (negParamMid H T)` on the plateau
$[1 - 1 / (2 H^{T-1}), \infty)$ for $H \ge 2$ and $T \ge 2$. -/
theorem tentControlArg_negParamMid_plateau {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T)
    {x : ℝ} (hx : 1 - 1 / (2 * H ^ (T - 1)) ≤ x) :
    tentControlArg H T (negParamMid H T) x = negParamMid H T := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 2 := ⟨T - 2, by omega⟩
  have hksub : k + 2 - 1 = k + 1 := by omega
  rw [hksub] at hx
  have hH_pos : 0 < H := by linarith
  have hden : H ^ (k + 2) + 1 ≠ 0 := by positivity
  have hfT : (genTentMap H)^[k + 2] x = H ^ (k + 2) * (1 - x) := by
    rcases le_total 1 x with hx1 | hx1
    · exact iterate_genTentMap_of_ge_one (by linarith) hx1 (by omega)
    · have h1Hk1 : (1 : ℝ) ≤ H ^ (k + 1) := one_le_pow₀ (by linarith)
      have hx_half : 1 / 2 ≤ x := by
        have hle : 1 / (2 * H ^ (k + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have hiter : ∀ j : ℕ, j ≤ k + 1 → (genTentMap H)^[j + 1] x = H ^ (j + 1) * (1 - x) := by
        intro j hj
        induction j with
        | zero =>
          rw [Function.iterate_one, genTentMap_of_half_le hx_half]
          ring
        | succ j ih =>
          have hj_le : j ≤ k + 1 := Nat.le_of_lt hj
          have hpow_le : H ^ (j + 1) ≤ H ^ (k + 1) :=
            pow_le_pow_right₀ (by linarith) hj
          have hprev_le : (genTentMap H)^[j + 1] x ≤ 1 / 2 := by
            rw [ih hj_le]
            calc H ^ (j + 1) * (1 - x)
                ≤ H ^ (j + 1) * (1 / (2 * H ^ (k + 1))) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ ≤ H ^ (k + 1) * (1 / (2 * H ^ (k + 1))) :=
                  mul_le_mul_of_nonneg_right hpow_le (by positivity)
              _ = 1 / 2 := by
                  field_simp [hH_pos.ne']
          rw [Function.iterate_succ_apply', genTentMap_of_le_half hprev_le, ih hj_le]
          ring
      exact hiter (k + 1) le_rfl
  rw [tentControlArg_apply, negParamMid_apply, hfT]
  field_simp [hden]
  ring

/-- Constant value $H / (H^T + 1)$ of `tentControlMap H T (negParamMid H T)` on the plateau
$[1 - 1 / (2 H^{T-1}), \infty)$ for $H \ge 2$ and $T \ge 2$. -/
theorem tentControlMap_negParamMid_plateau {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T)
    {x : ℝ} (hx : 1 - 1 / (2 * H ^ (T - 1)) ≤ x) :
    tentControlMap H T (negParamMid H T) x = H / (H ^ T + 1) := by
  have hHT := two_le_pow_of_two_le hH (by omega : 0 < T)
  have hadd : 0 < H ^ T + 1 := by linarith
  have hmid_gt : 1 / 2 < negParamMid H T := by
    rw [negParamMid_apply, div_lt_div_iff₀ (by norm_num) hadd]
    linarith
  rw [tentControlMap_apply, tentControlArg_negParamMid_plateau hH hT hx,
    genTentMap_of_gt_half hmid_gt, negParamMid_apply]
  field_simp [hadd.ne']
  ring

/-- Explicit counterexample showing that on the plateau $x \ge 1 - 1 / (2 H^{T-1})$ (here
$H = 3, T = 4, x = 1$), `tentControlMap` equals $H / (H^T + 1) = 3 / 82$ rather than
$H^T / (H^T + 1) = 81 / 82$, and at $H = 3, T = 2$ the peak $x_0 = \hat{x}$ gives
$F(\hat{x}) = 3 / 2 \neq 3 / 10$. -/
theorem tentControl_plateau_value_counterexample :
    tentControlMap 3 4 (negParamMid 3 4) 1 = 3 / 82 ∧ (3 / 82 : ℝ) ≠ 81 / 82 ∧
      tentControlMap 3 2 (negParamMid 3 2) (tentControlArgPeak 3 2) = 3 / 2 ∧
      (3 / 2 : ℝ) ≠ 3 / 10 := by
  have hplat : tentControlMap 3 4 (negParamMid 3 4) 1 = 3 / 82 := by
    have hx : (1 : ℝ) - 1 / (2 * (3 : ℝ) ^ (4 - 1)) ≤ 1 := by norm_num
    rw [tentControlMap_negParamMid_plateau (by norm_num) (by norm_num) hx]
    norm_num
  have hpeak : tentControlMap 3 2 (negParamMid 3 2) (tentControlArgPeak 3 2) = 3 / 2 := by
    rw [tentControlMap_negParamMid_peak (by norm_num) (by norm_num)]
  exact ⟨hplat, by norm_num, hpeak, by norm_num⟩

/-- Super-stable negative-multiplier $T$-cycle $\eta_k = H^{k+1} / (H^T + 1)$ for
$k = 0, \dots, T - 1$, stabilized with zero multiplier at
$\vartheta = \mathrm{negParamMid}\ H\ T$. -/
noncomputable def superstableNegCycle (H : ℝ) (T : ℕ) : Fin T → ℝ :=
  fun k ↦ H ^ (k.1 + 1) / (H ^ T + 1)

/-- Definitional equality for `superstableNegCycle`. -/
theorem superstableNegCycle_def (H : ℝ) (T : ℕ) :
    superstableNegCycle H T = fun k ↦ H ^ (k.1 + 1) / (H ^ T + 1) := rfl

/-- Pointwise evaluation of `superstableNegCycle`. -/
@[simp, grind =]
theorem superstableNegCycle_apply (H : ℝ) (T : ℕ) (k : Fin T) :
    superstableNegCycle H T k = H ^ (k.1 + 1) / (H ^ T + 1) := rfl

/-- Verification that `superstableNegCycle H T` is a $T$-cycle of `genTentMap H` for
$H \ge 2$ and $T \ge 2$. -/
theorem isCycle_superstableNegCycle {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    IsCycle (genTentMap H) T (superstableNegCycle H T) := by
  have hHT := two_le_pow_of_two_le hH (by omega : 0 < T)
  have hadd : 0 < H ^ T + 1 := by linarith
  refine ⟨by omega, fun j k hjk ↦ ?_, fun k ↦ ?_⟩
  · simp only [superstableNegCycle_apply] at hjk
    have hpow_eq : H ^ (j.1 + 1) = H ^ (k.1 + 1) :=
      (div_eq_div_iff hadd.ne' hadd.ne').mp hjk |> fun h ↦
        mul_right_cancel₀ hadd.ne' h
    have hstrict : StrictMono (fun n : ℕ ↦ H ^ n) := pow_right_strictMono₀ (by linarith)
    exact Fin.ext (Nat.succ.inj (hstrict.injective hpow_eq))
  · simp only [superstableNegCycle_apply]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt k.isLt) with hlt | heq
    · have hmod : (k.1 + 1) % T = k.1 + 1 := Nat.mod_eq_of_lt hlt
      have hk_le : k.1 + 1 ≤ T - 1 := Nat.le_pred_of_lt hlt
      have hpow1 : H ^ (k.1 + 1) ≤ H ^ (T - 1) :=
        pow_le_pow_right₀ (by linarith) hk_le
      have hT1 : H ^ T = H * H ^ (T - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = m + 2 := ⟨T - 2, by omega⟩
        have hmsub : m + 2 - 1 = m + 1 := by omega
        rw [hmsub]
        ring
      have h2pow : 2 * H ^ (k.1 + 1) ≤ H ^ T + 1 := by
        have h1 : 2 * H ^ (k.1 + 1) ≤ 2 * H ^ (T - 1) := by linarith
        have h2 : 2 * H ^ (T - 1) ≤ H * H ^ (T - 1) :=
          mul_le_mul_of_nonneg_right hH (by positivity)
        linarith
      have hle_half : H ^ (k.1 + 1) / (H ^ T + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hadd (by norm_num)]
        linarith
      rw [genTentMap_of_le_half hle_half, hmod]
      ring
    · have heq' : k.1 + 1 = T := heq
      have hgt_half : 1 / 2 < H ^ (k.1 + 1) / (H ^ T + 1) := by
        rw [heq', div_lt_div_iff₀ (by norm_num) hadd]
        linarith
      rw [genTentMap_of_gt_half hgt_half, heq', Nat.mod_self, zero_add, pow_one]
      field_simp [hadd.ne']
      ring

/-- Open-loop cycle multiplier of `superstableNegCycle H T`: $\mu = -H^T$ for $H \ge 2$ and
$T \ge 2$. -/
theorem tentCycleMultiplier_superstableNegCycle
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    tentCycleMultiplier H (superstableNegCycle H T) = -(H ^ T) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = m + 2 := ⟨T - 2, by omega⟩
  have hHT := two_le_pow_of_two_le hH (by omega : 0 < m + 2)
  have hadd : 0 < H ^ (m + 2) + 1 := by linarith
  rw [tentCycleMultiplier_apply, Fin.prod_univ_castSucc]
  have hleft : ∀ j : Fin (m + 1),
      tentBranchSlope H (superstableNegCycle H (m + 2) j.castSucc) = H := by
    intro j
    rw [superstableNegCycle_apply, Fin.val_castSucc]
    have hpow1 : H ^ (j.1 + 1) ≤ H ^ (m + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt j.isLt)
    have h2pow : 2 * H ^ (j.1 + 1) < H ^ (m + 2) + 1 := by
      have h1 : 2 * H ^ (j.1 + 1) ≤ 2 * H ^ (m + 1) := by linarith
      have h2 : 2 * H ^ (m + 1) ≤ H * H ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hH (by positivity)
      have h3 : H ^ (m + 2) = H * H ^ (m + 1) := by ring
      linarith
    have hlt_half : H ^ (j.1 + 1) / (H ^ (m + 2) + 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ hadd (by norm_num)]
      linarith
    exact tentBranchSlope_of_lt_half hlt_half
  have hright : tentBranchSlope H (superstableNegCycle H (m + 2) (Fin.last (m + 1))) = -H := by
    rw [superstableNegCycle_apply, Fin.val_last]
    have hgt_half : 1 / 2 < H ^ (m + 2) / (H ^ (m + 2) + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) hadd]
      linarith
    exact tentBranchSlope_of_half_lt hgt_half
  simp_rw [hleft, hright, Finset.prod_const, Finset.card_fin]
  ring

/-- Super-stability of `superstableNegCycle H T` at $\vartheta = \mathrm{negParamMid}\ H\ T$: the
period-$T$ iterate derivative of `tentControlMap H T (negParamMid H T)` vanishes at every point
of the cycle. -/
theorem hasDerivAt_iterate_superstableNegCycle_eq_zero
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) (k : Fin T) :
    HasDerivAt ((tentControlMap H T (negParamMid H T))^[T]) 0 (superstableNegCycle H T k) := by
  have hcyc := isCycle_superstableNegCycle hH hT
  have hμ := tentCycleMultiplier_superstableNegCycle hH hT
  have hderiv := hasDerivAt_iterate_tentControlMap_of_isCycle hH hcyc (negParamMid H T) k
  have hadd : H ^ T + 1 ≠ 0 := by positivity
  have hzero : tentCycleMultiplier H (superstableNegCycle H T) *
      (negParamMid H T + (1 - negParamMid H T) *
        tentCycleMultiplier H (superstableNegCycle H T)) ^ T = 0 := by
    rw [hμ, negParamMid_apply]
    have hbase : H ^ T / (H ^ T + 1) + (1 - H ^ T / (H ^ T + 1)) * -(H ^ T) = 0 := by
      field_simp [hadd]
      ring
    rw [hbase, zero_pow (by omega), mul_zero]
  rwa [hzero] at hderiv

/-- Local asymptotic stability of `superstableNegCycle H T` under
`tentControlMap H T (negParamMid H T)` for $H \ge 2$ and $T \ge 2$. -/
theorem isLocallyAsymptoticallyStableCycle_superstableNegCycle
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T) :
    IsLocallyAsymptoticallyStableCycle
      (tentControlMap H T (negParamMid H T)) T (superstableNegCycle H T) := by
  have hcyc := isCycle_superstableNegCycle hH hT
  have hneg : tentCycleMultiplier H (superstableNegCycle H T) < 0 := by
    rw [tentCycleMultiplier_superstableNegCycle hH hT]
    have hpow : 0 < H ^ T := pow_pos (by linarith) T
    linarith
  exact tentCycle_locallyAsymptoticallyStable_of_negParam hH hcyc hneg
    (negParamLower_lt_negParamMid hH (by omega))
    (negParamMid_lt_negParamUpper hH (by omega))

/-- Finite-time entry into `superstableNegCycle H T`: every initial point $x_0$ on the plateau
$[1 - 1 / (2 H^{T-1}), \infty)$ lands on `superstableNegCycle H T` after one step of
`tentControlMap H T (negParamMid H T)` and cycles along it for all $n \ge 1$. -/
theorem tentControlMap_negParamMid_enters_superstableNegCycle
    {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 2 ≤ T)
    {x₀ : ℝ} (hx₀ : 1 - 1 / (2 * H ^ (T - 1)) ≤ x₀) :
    ∀ n : ℕ, 1 ≤ n →
      (tentControlMap H T (negParamMid H T))^[n] x₀ =
        superstableNegCycle H T ⟨(n - 1) % T, Nat.mod_lt _ (by omega)⟩ := by
  let F := tentControlMap H T (negParamMid H T)
  have hcycF : IsCycle F T (superstableNegCycle H T) :=
    isCycle_tentControlMap (isCycle_superstableNegCycle hH hT) (negParamMid H T)
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change F^[m + 1] x₀ = superstableNegCycle H T ⟨m % T, Nat.mod_lt _ (by omega)⟩
  induction m with
  | zero =>
    rw [Function.iterate_one]
    change tentControlMap H T (negParamMid H T) x₀ = _
    rw [tentControlMap_negParamMid_plateau hH hT hx₀, superstableNegCycle_apply]
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), hcycF.map_eq]
    exact congrArg (superstableNegCycle H T) (Fin.ext (by simp [Nat.mod_add_mod]))

end UnimodalAndSuperstability

/-! ### Section 3: Explicit H = 3 analytical formulas -/

section ExplicitExamples

/-- Multiplier formula $F'(0) = 9 - 6\vartheta$ and stability window $\vartheta \in (4/3, 5/3)$
for the fixed point $0$ of `tentControlMap 3 1 ϑ`. -/
theorem tentControlMap_three_one_zero_deriv (ϑ : ℝ) :
    HasDerivAt (tentControlMap 3 1 ϑ) (9 - 6 * ϑ) 0 ∧
      (4 / 3 < ϑ → ϑ < 5 / 3 → |9 - 6 * ϑ| < 1) := by
  let η : Fin 1 → ℝ := ![0]
  have hcyc : IsCycle (genTentMap 3) 1 η := by
    refine ⟨by omega, fun a b _ ↦ Subsingleton.elim a b, Fin.forall_fin_one.mpr ?_⟩
    simp [η]
  have hμ : tentCycleMultiplier 3 η = 3 := by
    rw [tentCycleMultiplier_apply, Fin.prod_univ_one]
    exact tentBranchSlope_of_lt_half (by norm_num [η])
  have hderiv := hasDerivAt_tentControlMap_of_isCycle (by norm_num : (2 : ℝ) ≤ 3) hcyc ϑ 0
  have hslope : tentBranchSlope 3 (η 0) = 3 := tentBranchSlope_of_lt_half (by norm_num [η])
  have hval : tentBranchSlope 3 (η 0) * (ϑ + (1 - ϑ) * tentCycleMultiplier 3 η) = 9 - 6 * ϑ := by
    rw [hslope, hμ]
    ring
  rw [hval] at hderiv
  refine ⟨hderiv, fun hlo hhi ↦ ?_⟩
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Multiplier formula $F'(3/4) = 3(3 - 4\vartheta)$ and stability window
$\vartheta \in (2/3, 5/6)$ for the positive fixed point $3/4$ of `tentControlMap 3 1 ϑ`. -/
theorem tentControlMap_three_one_three_fourths_deriv (ϑ : ℝ) :
    HasDerivAt (tentControlMap 3 1 ϑ) (3 * (3 - 4 * ϑ)) (3 / 4) ∧
      (2 / 3 < ϑ → ϑ < 5 / 6 → |3 * (3 - 4 * ϑ)| < 1) := by
  let η : Fin 1 → ℝ := ![3 / 4]
  have hcyc : IsCycle (genTentMap 3) 1 η := by
    refine ⟨by omega, fun a b _ ↦ Subsingleton.elim a b, Fin.forall_fin_one.mpr ?_⟩
    simp only [Fin.val_zero, zero_add, Nat.mod_self, η, Matrix.cons_val_zero]
    rw [genTentMap_of_half_le (by norm_num)]
    norm_num
  have hslope : tentBranchSlope 3 (η 0) = -3 := tentBranchSlope_of_half_lt (by norm_num [η])
  have hμ : tentCycleMultiplier 3 η = -3 := by
    rw [tentCycleMultiplier_apply, Fin.prod_univ_one, hslope]
  have hderiv := hasDerivAt_tentControlMap_of_isCycle (by norm_num : (2 : ℝ) ≤ 3) hcyc ϑ 0
  have hval : tentBranchSlope 3 (η 0) * (ϑ + (1 - ϑ) * tentCycleMultiplier 3 η) =
      3 * (3 - 4 * ϑ) := by
    rw [hslope, hμ]
    ring
  rw [hval] at hderiv
  refine ⟨hderiv, fun hlo hhi ↦ ?_⟩
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Super-stable period-$2$ cycle $\{3/10, 9/10\}$ of `tentControlMap 3 2 (9 / 10)`. -/
theorem tentControlMap_three_two_superstable_periodTwo :
    superstableNegCycle 3 2 = ![3 / 10, 9 / 10] ∧
      IsLocallyAsymptoticallyStableCycle (tentControlMap 3 2 (9 / 10)) 2 ![3 / 10, 9 / 10] := by
  have hcyc_eq : superstableNegCycle 3 2 = ![3 / 10, 9 / 10] := by
    ext k
    fin_cases k <;> simp [superstableNegCycle_apply] <;> norm_num
  have hmid : negParamMid 3 2 = 9 / 10 := by
    rw [negParamMid_apply]
    norm_num
  have hstab := isLocallyAsymptoticallyStableCycle_superstableNegCycle
    (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : 2 ≤ 2)
  rw [hmid, hcyc_eq] at hstab
  exact ⟨hcyc_eq, hstab⟩

end ExplicitExamples

end Papers.arxiv_2111_08904
