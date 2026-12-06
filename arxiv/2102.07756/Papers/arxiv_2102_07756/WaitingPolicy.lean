module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Arafa, Richard D. Wesel, "Timely
   Transmissions Using Optimized Variable Length Coding", arXiv:2102.07756 (v1),
   https://arxiv.org/abs/2102.07756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.Dinkelbach
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2102_07756.EpochAoI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Waiting Policy Optimization via Dinkelbach Fractional Programming (`arXiv:2102.07756v1`)

This module formalizes Section IV ("Waiting Policy", `\label{sec_wait}`, eqs. (28)–(31)) of
Ahmed Arafa and Richard D. Wesel, *"Timely Transmissions Using Optimized Variable Length Coding"*
(`arXiv:2102.07756v1`), reusing `Optimization.dinkelbachObj` and `Optimization.dinkelbachVal`
from `PaperLib.Optimization.NonlinearProgramming.Dinkelbach` together with `PosPart.posPart`
and `harqServiceCDF` from `EpochAoI.lean`:

1. **Derivatives of $\mathbb{E}[L](\gamma)$ and $\mathbb{E}[Q](\gamma)$ (eq. (29))**:
   Right-hand derivatives on $[\gamma, \infty)$ at every $\gamma \in \mathbb{R}$, and classical
   two-sided derivatives away from the stage-duration breakpoints $\gamma \ne T_f$, showing
   $\frac{d\mathbb{E}[L]}{d\gamma} = \mathbb{P}(\tau \le \gamma)$ and
   $\frac{d\mathbb{E}[Q]}{d\gamma} = (\gamma + \mathbb{E}[\tau])\mathbb{P}(\tau \le \gamma)$.
2. **Dinkelbach waiting objective and value function (eqs. (28), (30))**:
   $J(\eta, \gamma) = \text{dinkelbachObj}\;(\mathbb{E}[Q])\;(\mathbb{E}[L])\;\eta\;\gamma$ and
   $q(\eta) = \text{dinkelbachVal}\;(\mathbb{E}[Q])\;(\mathbb{E}[L])\;[0, \infty)\;\eta$, proved
   to be attained globally at $\gamma = (\eta - \mathbb{E}[\tau])^+ \in [0, \infty)$ for all
   $\eta \in \mathbb{R}$.
3. **Unconditional existence, uniqueness, and positivity of $\gamma^*$ (eq. (31))**:
   Evaluation $q(\mathbb{E}[\tau]) = \frac{1}{2}\mathbb{E}[\tau^2] > 0$, nonpositivity
   $q(\rho_0) \le 0$, strict decrease and continuity of $q$ on $\mathbb{R}$, intermediate-value
   existence and uniqueness of $\eta^*$ (`harqOptimalWaitAoI`) solving $q(\eta^*) = 0$, strict
   positivity $\gamma^* = \eta^* - \mathbb{E}[\tau] > 0$, and global `IsMinOn` optimality of
   $\gamma^*$ for `harqThresholdAoI` over $[0, \infty)$ (and all $\gamma \in \mathbb{R}$).

## Main declarations

* `Papers.«arxiv-2102.07756».hasDerivWithinAt_harqExpectedEpochLength_Ici`,
  `Papers.«arxiv-2102.07756».hasDerivAt_harqExpectedEpochLength`,
  `Papers.«arxiv-2102.07756».hasDerivWithinAt_harqExpectedEpochArea_Ici`,
  `Papers.«arxiv-2102.07756».hasDerivAt_harqExpectedEpochArea`: right-hand and classical
  derivatives of $\mathbb{E}[L](\gamma)$ and $\mathbb{E}[Q](\gamma)$ (eq. (29)).
* `Papers.«arxiv-2102.07756».harqWaitDinkelbachObj`,
  `Papers.«arxiv-2102.07756».harqWaitDinkelbachValue`,
  `Papers.«arxiv-2102.07756».harqOptimalWaitThreshold`,
  `Papers.«arxiv-2102.07756».isMinOn_harqWaitDinkelbachObj_Ici`,
  `Papers.«arxiv-2102.07756».harqWaitDinkelbachValue_eq`: `Optimization.dinkelbachVal` definition
  and global attainment over $[0, \infty)$.
* `Papers.«arxiv-2102.07756».strictAnti_harqWaitDinkelbachValue`,
  `Papers.«arxiv-2102.07756».continuous_harqWaitDinkelbachValue`,
  `Papers.«arxiv-2102.07756».existsUnique_harqWaitDinkelbachValue_eq_zero`,
  `Papers.«arxiv-2102.07756».harqOptimalWaitAoI`,
  `Papers.«arxiv-2102.07756».harqOptimalWaitThreshold_harqOptimalWaitAoI_pos`,
  `Papers.«arxiv-2102.07756».isMinOn_harqThresholdAoI_Ici`: existence, uniqueness, positivity, and
  global waiting-threshold optimality (eqs. (30)–(31)).

## Source correspondence

* Section IV (`\label{sec_wait}`), eq. (28): `harqWaitDinkelbachObj`, `harqWaitDinkelbachValue`,
  `harqWaitDinkelbachValue_le`, `harqWaitDinkelbachValue_eq`.
* Section IV, eq. (29): `hasDerivAt_posPart_sub`, `hasDerivWithinAt_posPart_sub_Ici`,
  `hasDerivAt_stageAreaTerm`, `hasDerivWithinAt_stageAreaTerm_Ici`,
  `hasDerivAt_harqExpectedEpochLength`, `hasDerivWithinAt_harqExpectedEpochLength_Ici`,
  `hasDerivAt_harqExpectedEpochArea`, `hasDerivWithinAt_harqExpectedEpochArea_Ici`.
* Section IV, eq. (30) (`\label{eq_wait_threshold}`): `harqOptimalWaitThreshold`,
  `hasDerivAt_harqWaitDinkelbachObj`, `hasDerivWithinAt_harqWaitDinkelbachObj_Ici`,
  `hasDerivWithinAt_harqWaitDinkelbachObj_optimalWaitThreshold`,
  `harqWaitDinkelbachObj_optimalWaitThreshold_le`,
  `isMinOn_harqWaitDinkelbachObj_Ici`,
  `harqThresholdAoI_optimalWaitThreshold`,
  `le_harqThresholdAoI_of_harqWaitDinkelbachValue_eq_zero`.
* Section IV, eq. (31): `harqWaitDinkelbachObj_meanService`, `harqWaitDinkelbachValue_meanService`,
  `harqWaitDinkelbachValue_meanService_pos`, `strictAnti_harqWaitDinkelbachValue`,
  `continuous_harqWaitDinkelbachValue`, `harqWaitDinkelbachValue_harqZeroWaitAoI_nonpos`,
  `existsUnique_harqWaitDinkelbachValue_eq_zero`, `harqOptimalWaitAoI`,
  `harqOptimalWaitThreshold_harqOptimalWaitAoI_pos`, `isMinOn_harqThresholdAoI_Ici`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_07756

open scoped BigOperators
open Optimization

/-! ### 1. Derivatives of expected epoch length and area with respect to threshold $\gamma$ -/

/-- Right-hand derivative of $u \mapsto (u - t)^+$ on $[\gamma, \infty)$ at any $\gamma \in
\mathbb{R}$, equal to $\mathbf{1}_{\{t \le \gamma\}}$. -/
theorem hasDerivWithinAt_posPart_sub_Ici (t γ : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ (u - t)⁺) (if t ≤ γ then 1 else 0) (Set.Ici γ) γ := by
  by_cases ht : t ≤ γ
  · simp only [ht, ↓reduceIte]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ u - t) 1 (Set.Ici γ) γ := by
      simpa using ((hasDerivAt_id γ).sub_const t).hasDerivWithinAt
    refine hd.congr (fun u hu ↦ ?_) (posPart_eq_self.mpr (sub_nonneg.mpr ht))
    exact posPart_eq_self.mpr (sub_nonneg.mpr (ht.trans hu))
  · simp only [ht, ↓reduceIte]
    have hev : (fun u : ℝ ↦ (u - t)⁺) =ᶠ[nhds γ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge ht)] with u hu
      exact posPart_eq_zero.mpr (sub_nonpos.mpr (le_of_lt hu))
    exact ((hasDerivAt_const γ (0 : ℝ)).congr_of_eventuallyEq hev).hasDerivWithinAt

/-- Derivative of $u \mapsto (u - t)^+$ at any non-breakpoint $\gamma \ne t$, equal to
$\mathbf{1}_{\{t \le \gamma\}}$. -/
theorem hasDerivAt_posPart_sub {t γ : ℝ} (hγ : γ ≠ t) :
    HasDerivAt (fun u : ℝ ↦ (u - t)⁺) (if t ≤ γ then 1 else 0) γ := by
  by_cases ht : t ≤ γ
  · simp only [ht, ↓reduceIte]
    have hev : (fun u : ℝ ↦ (u - t)⁺) =ᶠ[nhds γ] (fun u ↦ u - t) := by
      filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne ht (Ne.symm hγ))] with u hu
      exact posPart_eq_self.mpr (sub_nonneg.mpr (le_of_lt hu))
    have hd : HasDerivAt (fun u : ℝ ↦ u - t) 1 γ := by simpa using (hasDerivAt_id γ).sub_const t
    exact hd.congr_of_eventuallyEq hev
  · simp only [ht, ↓reduceIte]
    have hev : (fun u : ℝ ↦ (u - t)⁺) =ᶠ[nhds γ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge ht)] with u hu
      exact posPart_eq_zero.mpr (sub_nonpos.mpr (le_of_lt hu))
    exact (hasDerivAt_const γ (0 : ℝ)).congr_of_eventuallyEq hev

private lemma stageAreaDeriv_eq (t γ : ℝ) :
    t * (if t ≤ γ then 1 else 0) +
      (1 / 2 : ℝ) * ((2 : ℕ) * (γ - t)⁺ ^ (2 - 1) * (if t ≤ γ then 1 else 0)) =
      γ * (if t ≤ γ then 1 else 0) := by
  by_cases ht : t ≤ γ
  · simp only [ht, ↓reduceIte, posPart_eq_self.mpr (sub_nonneg.mpr ht)]
    ring
  · simp only [ht, ↓reduceIte]
    ring

/-- Right-hand derivative of the single-stage AoI area contribution
$u \mapsto t (u - t)^+ + \frac{1}{2}((u - t)^+)^2$ on $[\gamma, \infty)$, equal to
$\gamma\,\mathbf{1}_{\{t \le \gamma\}}$. -/
theorem hasDerivWithinAt_stageAreaTerm_Ici (t γ : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ t * (u - t)⁺ + (1 / 2) * ((u - t)⁺) ^ 2)
      (γ * (if t ≤ γ then 1 else 0)) (Set.Ici γ) γ := by
  have h1 := hasDerivWithinAt_posPart_sub_Ici t γ
  have hpow : HasDerivWithinAt (fun u : ℝ ↦ ((u - t)⁺) ^ 2)
      ((2 : ℕ) * (γ - t)⁺ ^ (2 - 1) * (if t ≤ γ then 1 else 0)) (Set.Ici γ) γ := h1.pow 2
  have h2 := (h1.const_mul t).add (hpow.const_mul (1 / 2 : ℝ))
  rw [stageAreaDeriv_eq] at h2
  exact h2

/-- Derivative of the single-stage AoI area contribution at any $\gamma \ne t$, equal to
$\gamma\,\mathbf{1}_{\{t \le \gamma\}}$. -/
theorem hasDerivAt_stageAreaTerm {t γ : ℝ} (hγ : γ ≠ t) :
    HasDerivAt (fun u : ℝ ↦ t * (u - t)⁺ + (1 / 2) * ((u - t)⁺) ^ 2)
      (γ * (if t ≤ γ then 1 else 0)) γ := by
  have h1 := hasDerivAt_posPart_sub hγ
  have hpow : HasDerivAt (fun u : ℝ ↦ ((u - t)⁺) ^ 2)
      ((2 : ℕ) * (γ - t)⁺ ^ (2 - 1) * (if t ≤ γ then 1 else 0)) γ := h1.pow 2
  have h2 := (h1.const_mul t).add (hpow.const_mul (1 / 2 : ℝ))
  rw [stageAreaDeriv_eq] at h2
  exact h2

/-- Right-hand derivative of $\mathbb{E}[L](\gamma)$ on $[\gamma, \infty)$:
$\frac{d^+\mathbb{E}[L]}{d\gamma}(\gamma) = \mathbb{P}(\tau \le \gamma)$ (eq. (29)). -/
theorem hasDerivWithinAt_harqExpectedEpochLength_Ici {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β γ : ℝ) :
    HasDerivWithinAt (harqExpectedEpochLength P N β) (harqServiceCDF P N β γ) (Set.Ici γ) γ := by
  have hfun : harqExpectedEpochLength P N β =
      fun u ↦ (∑ f : Fin (m + 1), (u - harqStageTime N β f)⁺ * harqStageProb P N f) +
        harqMeanService P N β := by
    ext u
    exact harqExpectedEpochLength_def P N β u
  rw [hfun, harqServiceCDF_def]
  have hsum : HasDerivWithinAt
      (fun u ↦ ∑ f : Fin (m + 1), (u - harqStageTime N β f)⁺ * harqStageProb P N f)
      (∑ f : Fin (m + 1), (if harqStageTime N β f ≤ γ then 1 else 0) * harqStageProb P N f)
      (Set.Ici γ) γ :=
    HasDerivWithinAt.fun_sum fun f _ ↦
      (hasDerivWithinAt_posPart_sub_Ici (harqStageTime N β f) γ).mul_const (harqStageProb P N f)
  convert hsum.add_const (harqMeanService P N β) using 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs <;> ring

/-- Derivative of $\mathbb{E}[L](\gamma)$ at any non-breakpoint $\gamma \ne T_f$:
$\frac{d\mathbb{E}[L]}{d\gamma}(\gamma) = \mathbb{P}(\tau \le \gamma)$ (eq. (29)). -/
theorem hasDerivAt_harqExpectedEpochLength {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β : ℝ) {γ : ℝ} (hγ : ∀ f, γ ≠ harqStageTime N β f) :
    HasDerivAt (harqExpectedEpochLength P N β) (harqServiceCDF P N β γ) γ := by
  have hfun : harqExpectedEpochLength P N β =
      fun u ↦ (∑ f : Fin (m + 1), (u - harqStageTime N β f)⁺ * harqStageProb P N f) +
        harqMeanService P N β := by
    ext u
    exact harqExpectedEpochLength_def P N β u
  rw [hfun, harqServiceCDF_def]
  have hsum : HasDerivAt
      (fun u ↦ ∑ f : Fin (m + 1), (u - harqStageTime N β f)⁺ * harqStageProb P N f)
      (∑ f : Fin (m + 1), (if harqStageTime N β f ≤ γ then 1 else 0) * harqStageProb P N f) γ :=
    HasDerivAt.fun_sum fun f _ ↦
      (hasDerivAt_posPart_sub (hγ f)).mul_const (harqStageProb P N f)
  convert hsum.add_const (harqMeanService P N β) using 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs <;> ring

/-- Decomposition of `harqExpectedEpochArea` into single-stage piecewise area terms,
$\mathbb{E}[L](\gamma)\mathbb{E}[\tau]$, and $\frac{1}{2}\mathbb{E}[\tau^2]$. -/
theorem harqExpectedEpochArea_eq_stageArea_add_length {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β γ : ℝ) :
    harqExpectedEpochArea P N β γ =
      (∑ f : Fin (m + 1),
        (harqStageTime N β f * (γ - harqStageTime N β f)⁺ +
          (1 / 2) * ((γ - harqStageTime N β f)⁺) ^ 2) * harqStageProb P N f) +
      harqExpectedEpochLength P N β γ * harqMeanService P N β +
      (1 / 2) * harqSecondMomentService P N β := by
  rw [harqExpectedEpochArea_eq_single_sums, harqExpectedEpochLength_def]
  have hsum :
      (∑ f : Fin (m + 1),
        (harqStageTime N β f * (γ - harqStageTime N β f)⁺ +
          (1 / 2) * ((γ - harqStageTime N β f)⁺) ^ 2) * harqStageProb P N f) =
      (∑ f : Fin (m + 1),
        harqStageTime N β f * (γ - harqStageTime N β f)⁺ * harqStageProb P N f) +
      (1 / 2) * (∑ f : Fin (m + 1),
        ((γ - harqStageTime N β f)⁺) ^ 2 * harqStageProb P N f) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [hsum]
  ring

private lemma harqExpectedEpochArea_fun_eq {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β : ℝ) :
    harqExpectedEpochArea P N β =
      fun u ↦ (∑ f : Fin (m + 1),
        (harqStageTime N β f * (u - harqStageTime N β f)⁺ +
          (1 / 2) * ((u - harqStageTime N β f)⁺) ^ 2) * harqStageProb P N f) +
        harqExpectedEpochLength P N β u * harqMeanService P N β +
        (1 / 2) * harqSecondMomentService P N β :=
  funext (harqExpectedEpochArea_eq_stageArea_add_length P N β)

/-- Right-hand derivative of $\mathbb{E}[Q](\gamma)$ on $[\gamma, \infty)$, equal to
$(\gamma + \mathbb{E}[\tau])\mathbb{P}(\tau \le \gamma)$ (eq. (29)). -/
theorem hasDerivWithinAt_harqExpectedEpochArea_Ici {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β γ : ℝ) :
    HasDerivWithinAt (harqExpectedEpochArea P N β)
      ((γ + harqMeanService P N β) * harqServiceCDF P N β γ) (Set.Ici γ) γ := by
  rw [harqExpectedEpochArea_fun_eq]
  have hsum : HasDerivWithinAt
      (fun u ↦ ∑ f : Fin (m + 1),
        (harqStageTime N β f * (u - harqStageTime N β f)⁺ +
          (1 / 2) * ((u - harqStageTime N β f)⁺) ^ 2) * harqStageProb P N f)
      (∑ f : Fin (m + 1), (γ * (if harqStageTime N β f ≤ γ then 1 else 0)) * harqStageProb P N f)
      (Set.Ici γ) γ :=
    HasDerivWithinAt.fun_sum fun f _ ↦
      (hasDerivWithinAt_stageAreaTerm_Ici (harqStageTime N β f) γ).mul_const (harqStageProb P N f)
  have hlen := (hasDerivWithinAt_harqExpectedEpochLength_Ici P N β γ).mul_const
    (harqMeanService P N β)
  convert (hsum.add hlen).add_const ((1 / 2) * harqSecondMomentService P N β) using 1
  rw [harqServiceCDF_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs <;> ring

/-- Derivative of $\mathbb{E}[Q](\gamma)$ at any non-breakpoint $\gamma \ne T_f$, equal to
$(\gamma + \mathbb{E}[\tau])\mathbb{P}(\tau \le \gamma)$ (eq. (29)). -/
theorem hasDerivAt_harqExpectedEpochArea {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β : ℝ) {γ : ℝ} (hγ : ∀ f, γ ≠ harqStageTime N β f) :
    HasDerivAt (harqExpectedEpochArea P N β)
      ((γ + harqMeanService P N β) * harqServiceCDF P N β γ) γ := by
  rw [harqExpectedEpochArea_fun_eq]
  have hsum : HasDerivAt
      (fun u ↦ ∑ f : Fin (m + 1),
        (harqStageTime N β f * (u - harqStageTime N β f)⁺ +
          (1 / 2) * ((u - harqStageTime N β f)⁺) ^ 2) * harqStageProb P N f)
      (∑ f : Fin (m + 1), (γ * (if harqStageTime N β f ≤ γ then 1 else 0)) * harqStageProb P N f)
      γ :=
    HasDerivAt.fun_sum fun f _ ↦
      (hasDerivAt_stageAreaTerm (hγ f)).mul_const (harqStageProb P N f)
  have hlen := (hasDerivAt_harqExpectedEpochLength P N β hγ).mul_const (harqMeanService P N β)
  convert (hsum.add hlen).add_const ((1 / 2) * harqSecondMomentService P N β) using 1
  rw [harqServiceCDF_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs <;> ring

/-- Continuity of $\gamma \mapsto \mathbb{E}[L](\gamma)$ on $\mathbb{R}$. -/
theorem continuous_harqExpectedEpochLength {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) :
    Continuous (harqExpectedEpochLength P N β) := by
  have hfun : harqExpectedEpochLength P N β =
      fun u ↦ (∑ f : Fin (m + 1), (u - harqStageTime N β f)⁺ * harqStageProb P N f) +
        harqMeanService P N β := by
    ext u
    exact harqExpectedEpochLength_def P N β u
  rw [hfun]
  have hsum : Continuous fun u : ℝ ↦
      ∑ f : Fin (m + 1), (u - harqStageTime N β f)⁺ * harqStageProb P N f := by
    refine Finset.univ.induction_on (by simp [continuous_const]) fun f s _ ih ↦ ?_
    simp_rw [Finset.sum_insert ‹f ∉ s›]
    have hf : Continuous fun u : ℝ ↦ (u - harqStageTime N β f)⁺ * harqStageProb P N f :=
      ((continuous_id.max continuous_const).comp
        (continuous_id.sub continuous_const)).mul continuous_const
    exact hf.add ih
  exact hsum.add continuous_const

/-- Continuity of $\gamma \mapsto \mathbb{E}[Q](\gamma)$ on $\mathbb{R}$. -/
theorem continuous_harqExpectedEpochArea {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) :
    Continuous (harqExpectedEpochArea P N β) := by
  rw [harqExpectedEpochArea_fun_eq]
  have hsum : Continuous fun u : ℝ ↦ ∑ f : Fin (m + 1),
      (harqStageTime N β f * (u - harqStageTime N β f)⁺ +
        (1 / 2) * ((u - harqStageTime N β f)⁺) ^ 2) * harqStageProb P N f := by
    refine Finset.univ.induction_on (by simp [continuous_const]) fun f s _ ih ↦ ?_
    simp_rw [Finset.sum_insert ‹f ∉ s›]
    have hpos : Continuous fun u : ℝ ↦ (u - harqStageTime N β f)⁺ :=
      (continuous_id.max continuous_const).comp (continuous_id.sub continuous_const)
    have hf : Continuous fun u : ℝ ↦
        (harqStageTime N β f * (u - harqStageTime N β f)⁺ +
          (1 / 2) * ((u - harqStageTime N β f)⁺) ^ 2) * harqStageProb P N f :=
      ((continuous_const.mul hpos).add (continuous_const.mul (hpos.pow 2))).mul continuous_const
    exact hf.add ih
  exact (hsum.add ((continuous_harqExpectedEpochLength P N β).mul continuous_const)).add
    continuous_const

/-! ### 2. Dinkelbach waiting objective, value function $q(\eta)$, and global optimality -/

/-- Dinkelbach parametric waiting objective
$J(\eta, \gamma) = \text{dinkelbachObj}\;(\mathbb{E}[Q])\;(\mathbb{E}[L])\;\eta\;\gamma =
\mathbb{E}[Q](\gamma) - \eta \mathbb{E}[L](\gamma)$ (eq. (28)). -/
def harqWaitDinkelbachObj {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β η γ : ℝ) : ℝ :=
  dinkelbachObj (harqExpectedEpochArea P N β) (harqExpectedEpochLength P N β) η γ

/-- Definitional expansion of `harqWaitDinkelbachObj`. -/
theorem harqWaitDinkelbachObj_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β η γ : ℝ) :
    harqWaitDinkelbachObj P N β η γ =
      harqExpectedEpochArea P N β γ - η * harqExpectedEpochLength P N β γ :=
  dinkelbachObj_apply _ _ η γ

/-- Dinkelbach value function $q(\eta) = \inf_{\gamma \ge 0} (\mathbb{E}[Q](\gamma) -
\eta\,\mathbb{E}[L](\gamma))$ defined directly via `Optimization.dinkelbachVal` on
`Set.Ici (0 : ℝ)` (eq. (28)). -/
def harqWaitDinkelbachValue {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β η : ℝ) : ℝ :=
  dinkelbachVal (harqExpectedEpochArea P N β) (harqExpectedEpochLength P N β) (Set.Ici 0) η

/-- Definitional expansion of `harqWaitDinkelbachValue`. -/
theorem harqWaitDinkelbachValue_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β η : ℝ) :
    harqWaitDinkelbachValue P N β η =
      dinkelbachVal (harqExpectedEpochArea P N β) (harqExpectedEpochLength P N β)
        (Set.Ici 0) η := by rfl

/-- Stationary waiting threshold $\gamma^*(\eta) = \eta - \mathbb{E}[\tau]$ (eq. (30)). -/
def harqOptimalWaitThreshold {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β η : ℝ) : ℝ :=
  η - harqMeanService P N β

/-- Definitional expansion of `harqOptimalWaitThreshold`. -/
theorem harqOptimalWaitThreshold_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β η : ℝ) :
    harqOptimalWaitThreshold P N β η = η - harqMeanService P N β := by rfl

/-- For $\eta \ge \mathbb{E}[\tau]$, $\gamma^*(\eta) = \eta - \mathbb{E}[\tau] \ge 0$. -/
theorem harqOptimalWaitThreshold_nonneg {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β η : ℝ}
    (hη : harqMeanService P N β ≤ η) : 0 ≤ harqOptimalWaitThreshold P N β η := sub_nonneg.mpr hη

/-- Right-hand derivative of $J(\eta, \gamma)$ on $[\gamma, \infty)$:
$(\gamma + \mathbb{E}[\tau] - \eta)\mathbb{P}(\tau \le \gamma)$. -/
theorem hasDerivWithinAt_harqWaitDinkelbachObj_Ici {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β η γ : ℝ) :
    HasDerivWithinAt (harqWaitDinkelbachObj P N β η)
      ((γ + harqMeanService P N β - η) * harqServiceCDF P N β γ) (Set.Ici γ) γ := by
  have hfun : harqWaitDinkelbachObj P N β η =
      fun u ↦ harqExpectedEpochArea P N β u - η * harqExpectedEpochLength P N β u := by
    ext u
    exact harqWaitDinkelbachObj_def P N β η u
  rw [hfun]
  have hQ := hasDerivWithinAt_harqExpectedEpochArea_Ici P N β γ
  have hL := (hasDerivWithinAt_harqExpectedEpochLength_Ici P N β γ).const_mul η
  convert hQ.sub hL using 1
  ring

/-- Derivative of $J(\eta, \gamma)$ at any non-breakpoint $\gamma \ne T_f$:
$(\gamma + \mathbb{E}[\tau] - \eta)\mathbb{P}(\tau \le \gamma)$. -/
theorem hasDerivAt_harqWaitDinkelbachObj {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β η : ℝ) {γ : ℝ} (hγ : ∀ f, γ ≠ harqStageTime N β f) :
    HasDerivAt (harqWaitDinkelbachObj P N β η)
      ((γ + harqMeanService P N β - η) * harqServiceCDF P N β γ) γ := by
  have hfun : harqWaitDinkelbachObj P N β η =
      fun u ↦ harqExpectedEpochArea P N β u - η * harqExpectedEpochLength P N β u := by
    ext u
    exact harqWaitDinkelbachObj_def P N β η u
  rw [hfun]
  have hQ := hasDerivAt_harqExpectedEpochArea P N β hγ
  have hL := (hasDerivAt_harqExpectedEpochLength P N β hγ).const_mul η
  convert hQ.sub hL using 1
  ring

/-- At $\gamma^*(\eta) = \eta - \mathbb{E}[\tau]$, the right-hand derivative of $J(\eta, \cdot)$
vanishes. -/
theorem hasDerivWithinAt_harqWaitDinkelbachObj_optimalWaitThreshold {m : ℕ} (P : ℝ → ℝ)
    (N : Fin (m + 1) → ℝ) (β η : ℝ) :
    HasDerivWithinAt (harqWaitDinkelbachObj P N β η) 0
      (Set.Ici (harqOptimalWaitThreshold P N β η)) (harqOptimalWaitThreshold P N β η) := by
  have h := hasDerivWithinAt_harqWaitDinkelbachObj_Ici P N β η (harqOptimalWaitThreshold P N β η)
  rw [harqOptimalWaitThreshold_def] at h ⊢
  convert h using 1
  ring

/-- Single-stage expansion of $J(\eta, \gamma)$ centered at $\gamma^*(\eta)$. -/
theorem harqWaitDinkelbachObj_eq_sum {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β η γ : ℝ) :
    harqWaitDinkelbachObj P N β η γ =
      (∑ f : Fin (m + 1),
        (harqStageTime N β f * (γ - harqStageTime N β f)⁺ +
          (1 / 2) * ((γ - harqStageTime N β f)⁺) ^ 2 -
          harqOptimalWaitThreshold P N β η * (γ - harqStageTime N β f)⁺) *
        harqStageProb P N f) + (1 / 2) * harqSecondMomentService P N β -
      harqOptimalWaitThreshold P N β η * harqMeanService P N β := by
  rw [harqWaitDinkelbachObj_def, harqExpectedEpochArea_eq_stageArea_add_length,
    harqExpectedEpochLength_def, harqOptimalWaitThreshold_def]
  have hsum :
      (∑ f : Fin (m + 1),
        (harqStageTime N β f * (γ - harqStageTime N β f)⁺ +
          (1 / 2) * ((γ - harqStageTime N β f)⁺) ^ 2 -
          (η - harqMeanService P N β) * (γ - harqStageTime N β f)⁺) *
        harqStageProb P N f) =
      (∑ f : Fin (m + 1),
        (harqStageTime N β f * (γ - harqStageTime N β f)⁺ +
          (1 / 2) * ((γ - harqStageTime N β f)⁺) ^ 2) * harqStageProb P N f) -
      (η - harqMeanService P N β) *
        (∑ f : Fin (m + 1), (γ - harqStageTime N β f)⁺ * harqStageProb P N f) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [hsum]
  ring

private lemma stageDinkelbachTerm_min (t γ_star γ : ℝ) :
    t * (γ_star - t)⁺ + (1 / 2) * ((γ_star - t)⁺) ^ 2 - γ_star * (γ_star - t)⁺ ≤
      t * (γ - t)⁺ + (1 / 2) * ((γ - t)⁺) ^ 2 - γ_star * (γ - t)⁺ := by
  set u := (γ - t)⁺
  set u_star := (γ_star - t)⁺
  have hu : 0 ≤ u := posPart_nonneg (γ - t)
  have hsq : 0 ≤ (1 / 2 : ℝ) * (u - u_star) ^ 2 := by positivity
  by_cases h : t ≤ γ_star
  · have hustar : u_star = γ_star - t := posPart_eq_self.mpr (sub_nonneg.mpr h)
    have hid : (t * u + (1 / 2) * u ^ 2 - γ_star * u) -
        (t * u_star + (1 / 2) * u_star ^ 2 - γ_star * u_star) =
        (1 / 2) * (u - u_star) ^ 2 := by
      rw [hustar]
      ring
    linarith
  · have hustar : u_star = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge h))
    have hprod : 0 ≤ u * (t - γ_star) :=
      mul_nonneg hu (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
    have hid : (t * u + (1 / 2) * u ^ 2 - γ_star * u) -
        (t * u_star + (1 / 2) * u_star ^ 2 - γ_star * u_star) =
        (1 / 2) * (u - u_star) ^ 2 + u * (t - γ_star) := by
      rw [hustar]
      ring
    linarith

/-- Global minimization of $J(\eta, \cdot)$ over all $\gamma \in \mathbb{R}$ at
$\gamma^*(\eta) = \eta - \mathbb{E}[\tau]$. -/
theorem harqWaitDinkelbachObj_optimalWaitThreshold_le {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N))
    (hP1 : ∀ f, P (N f) ≤ 1) (β η γ : ℝ) :
    harqWaitDinkelbachObj P N β η (harqOptimalWaitThreshold P N β η) ≤
      harqWaitDinkelbachObj P N β η γ := by
  rw [harqWaitDinkelbachObj_eq_sum P N β η (harqOptimalWaitThreshold P N β η),
    harqWaitDinkelbachObj_eq_sum P N β η γ]
  have hsum :
      (∑ f : Fin (m + 1),
        (harqStageTime N β f * (harqOptimalWaitThreshold P N β η - harqStageTime N β f)⁺ +
          (1 / 2) * ((harqOptimalWaitThreshold P N β η - harqStageTime N β f)⁺) ^ 2 -
          harqOptimalWaitThreshold P N β η *
            (harqOptimalWaitThreshold P N β η - harqStageTime N β f)⁺) *
        harqStageProb P N f) ≤
      (∑ f : Fin (m + 1),
        (harqStageTime N β f * (γ - harqStageTime N β f)⁺ +
          (1 / 2) * ((γ - harqStageTime N β f)⁺) ^ 2 -
          harqOptimalWaitThreshold P N β η * (γ - harqStageTime N β f)⁺) *
        harqStageProb P N f) :=
    Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_right
      (stageDinkelbachTerm_min (harqStageTime N β f) (harqOptimalWaitThreshold P N β η) γ)
      (harqStageProb_nonneg hP0 hPmono hP1 f)
  linarith

private theorem harqWaitDinkelbachObj_zero_le_of_nonpos {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N))
    (hP1 : ∀ f, P (N f) ≤ 1) {β η : ℝ} (hpos : ∀ f, 0 ≤ harqStageTime N β f)
    (hη : η ≤ harqMeanService P N β) (γ : ℝ) :
    harqWaitDinkelbachObj P N β η 0 ≤ harqWaitDinkelbachObj P N β η γ := by
  have hstar_le : harqOptimalWaitThreshold P N β η ≤ 0 := by
    rw [harqOptimalWaitThreshold_def]
    linarith
  rw [harqWaitDinkelbachObj_eq_sum P N β η 0, harqWaitDinkelbachObj_eq_sum P N β η γ]
  have h0 : ∀ f : Fin (m + 1), (0 - harqStageTime N β f)⁺ = 0 := fun f ↦
    posPart_eq_zero.mpr (by linarith [hpos f])
  have hsum_zero : (∑ f : Fin (m + 1),
      (harqStageTime N β f * (0 - harqStageTime N β f)⁺ +
        (1 / 2) * ((0 - harqStageTime N β f)⁺) ^ 2 -
        harqOptimalWaitThreshold P N β η * (0 - harqStageTime N β f)⁺) *
      harqStageProb P N f) = 0 := by
    simp_rw [h0]
    simp
  have hsum_nonneg : 0 ≤ ∑ f : Fin (m + 1),
      (harqStageTime N β f * (γ - harqStageTime N β f)⁺ +
        (1 / 2) * ((γ - harqStageTime N β f)⁺) ^ 2 -
        harqOptimalWaitThreshold P N β η * (γ - harqStageTime N β f)⁺) *
      harqStageProb P N f := by
    refine Finset.sum_nonneg fun f _ ↦ mul_nonneg ?_ (harqStageProb_nonneg hP0 hPmono hP1 f)
    have hu : 0 ≤ (γ - harqStageTime N β f)⁺ := posPart_nonneg _
    have h1 : 0 ≤ (harqStageTime N β f - harqOptimalWaitThreshold P N β η) *
        (γ - harqStageTime N β f)⁺ := mul_nonneg (by linarith [hpos f]) hu
    have h2 : 0 ≤ (1 / 2 : ℝ) * ((γ - harqStageTime N β f)⁺) ^ 2 := by positivity
    linarith
  linarith

/-- For every $\eta \in \mathbb{R}$, the projected threshold $(\eta - \mathbb{E}[\tau])^+$
attains the constrained minimum of $J(\eta, \cdot)$ on $[0, \infty)$. -/
theorem isMinOn_harqWaitDinkelbachObj_Ici {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    {β : ℝ} (hpos : ∀ f, 0 ≤ harqStageTime N β f) (η : ℝ) :
    IsMinOn (harqWaitDinkelbachObj P N β η) (Set.Ici 0)
      (harqOptimalWaitThreshold P N β η)⁺ := by
  intro γ _
  by_cases hη : harqMeanService P N β ≤ η
  · rw [posPart_eq_self.mpr (harqOptimalWaitThreshold_nonneg hη)]
    exact harqWaitDinkelbachObj_optimalWaitThreshold_le hP0 hPmono hP1 β η γ
  · have hstar_le : harqOptimalWaitThreshold P N β η ≤ 0 := by
      rw [harqOptimalWaitThreshold_def]
      linarith [lt_of_not_ge hη]
    rw [posPart_eq_zero.mpr hstar_le]
    exact harqWaitDinkelbachObj_zero_le_of_nonpos hP0 hPmono hP1 hpos (le_of_not_ge hη) γ

/-- Explicit evaluation of `harqWaitDinkelbachValue` (from `Optimization.dinkelbachVal` on
`Set.Ici 0`) for every $\eta \in \mathbb{R}$. -/
theorem harqWaitDinkelbachValue_eq {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    {β : ℝ} (hpos : ∀ f, 0 ≤ harqStageTime N β f) (η : ℝ) :
    harqWaitDinkelbachValue P N β η =
      harqWaitDinkelbachObj P N β η (harqOptimalWaitThreshold P N β η)⁺ := by
  rw [harqWaitDinkelbachValue_def]
  exact (isMinOn_harqWaitDinkelbachObj_Ici hP0 hPmono hP1 hpos η).dinkelbachVal_eq
    (Set.mem_Ici.mpr (posPart_nonneg _))

/-- For $\eta \ge \mathbb{E}[\tau]$, $q(\eta) = J(\eta, \eta - \mathbb{E}[\tau])$. -/
theorem harqWaitDinkelbachValue_of_meanService_le {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N))
    (hP1 : ∀ f, P (N f) ≤ 1) {β : ℝ} (hpos : ∀ f, 0 ≤ harqStageTime N β f)
    {η : ℝ} (hη : harqMeanService P N β ≤ η) :
    harqWaitDinkelbachValue P N β η =
      harqWaitDinkelbachObj P N β η (harqOptimalWaitThreshold P N β η) := by
  rw [harqWaitDinkelbachValue_eq hP0 hPmono hP1 hpos η,
    posPart_eq_self.mpr (harqOptimalWaitThreshold_nonneg hη)]

/-- For all $\eta \in \mathbb{R}$ and $\gamma \ge 0$, $q(\eta) \le J(\eta, \gamma)$ (and for
$\eta \ge \mathbb{E}[\tau]$, for all $\gamma \in \mathbb{R}$). -/
theorem harqWaitDinkelbachValue_le {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    {β : ℝ} (hpos : ∀ f, 0 ≤ harqStageTime N β f) (η : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    harqWaitDinkelbachValue P N β η ≤ harqWaitDinkelbachObj P N β η γ := by
  rw [harqWaitDinkelbachValue_eq hP0 hPmono hP1 hpos η]
  exact isMinOn_harqWaitDinkelbachObj_Ici hP0 hPmono hP1 hpos η (Set.mem_Ici.mpr hγ)

/-! ### 3. Existence, uniqueness, positivity, and global waiting-threshold optimality -/

/-- Explicit expression for $J(\mathbb{E}[\tau], \gamma)$ (eq. (31)). -/
theorem harqWaitDinkelbachObj_meanService {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) :
    harqWaitDinkelbachObj P N β (harqMeanService P N β) γ =
      (∑ f : Fin (m + 1), harqStageTime N β f * (γ - harqStageTime N β f)⁺ * harqStageProb P N f) +
        (1 / 2) * (∑ f : Fin (m + 1), ((γ - harqStageTime N β f)⁺) ^ 2 * harqStageProb P N f) +
        (1 / 2) * harqSecondMomentService P N β := by
  rw [harqWaitDinkelbachObj_def, harqExpectedEpochArea_eq_single_sums,
    harqExpectedEpochLength_def]
  ring

/-- At $\eta = \mathbb{E}[\tau]$, $q(\mathbb{E}[\tau]) = \frac{1}{2}\mathbb{E}[\tau^2]$
(eq. (31)). -/
theorem harqWaitDinkelbachValue_meanService {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    {β : ℝ} (hpos : ∀ f, 0 ≤ harqStageTime N β f) :
    harqWaitDinkelbachValue P N β (harqMeanService P N β) =
      (1 / 2) * harqSecondMomentService P N β := by
  rw [harqWaitDinkelbachValue_eq hP0 hPmono hP1 hpos, harqOptimalWaitThreshold_def, sub_self,
    posPart_eq_zero.mpr le_rfl, harqWaitDinkelbachObj_meanService]
  have h0 : ∀ f : Fin (m + 1), (0 - harqStageTime N β f)⁺ = 0 := fun f ↦
    posPart_eq_zero.mpr (by linarith [hpos f])
  simp_rw [h0]
  simp

/-- Under $N_0 > 0$, strictly increasing $N$, $\beta \ge 0$, and valid stage probabilities,
$q(\mathbb{E}[\tau]) = \frac{1}{2}\mathbb{E}[\tau^2] > 0$. -/
theorem harqWaitDinkelbachValue_meanService_pos {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    {β : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    0 < harqWaitDinkelbachValue P N β (harqMeanService P N β) := by
  have hpos : ∀ f, 0 ≤ harqStageTime N β f := fun f ↦
    le_of_lt (harqStageTime_pos (fun g ↦ lt_of_lt_of_le hN0 (hN.monotone (Fin.zero_le g))) hβ f)
  rw [harqWaitDinkelbachValue_meanService hP0 hPmono hP1 hpos]
  linarith [harqSecondMomentService_pos hN0 hN hβ hP0 hPmono hP1]

/-- $\mathbb{E}[\tau] \le \mathbb{E}[L](\gamma)$ for all $\gamma \in \mathbb{R}$. -/
theorem harqMeanService_le_harqExpectedEpochLength {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N))
    (hP1 : ∀ f, P (N f) ≤ 1) (β γ : ℝ) :
    harqMeanService P N β ≤ harqExpectedEpochLength P N β γ := by
  rw [harqExpectedEpochLength_def]
  have hsum : 0 ≤ ∑ f : Fin (m + 1), (γ - harqStageTime N β f)⁺ * harqStageProb P N f :=
    Finset.sum_nonneg fun f _ ↦
      mul_nonneg (posPart_nonneg _) (harqStageProb_nonneg hP0 hPmono hP1 f)
  linarith

/-- Under $N_0 > 0$, strictly increasing $N$, $\beta \ge 0$, and valid stage probabilities,
$\mathbb{E}[L](\gamma) > 0$ for every $\gamma \in \mathbb{R}$. -/
theorem harqExpectedEpochLength_pos {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) (γ : ℝ) :
    0 < harqExpectedEpochLength P N β γ :=
  lt_of_lt_of_le (harqMeanService_pos hN0 hN hβ hP0 hPmono hP1)
    (harqMeanService_le_harqExpectedEpochLength hP0 hPmono hP1 β γ)

/-- The Dinkelbach value function $q(\eta)$ is strictly decreasing on all $\mathbb{R}$. -/
theorem strictAnti_harqWaitDinkelbachValue {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    {β : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    StrictAnti (harqWaitDinkelbachValue P N β) := by
  have hpos : ∀ f, 0 ≤ harqStageTime N β f := fun f ↦
    le_of_lt (harqStageTime_pos (fun g ↦ lt_of_lt_of_le hN0 (hN.monotone (Fin.zero_le g))) hβ f)
  intro η₁ η₂ hlt
  let γ₁ : ℝ := (harqOptimalWaitThreshold P N β η₁)⁺
  have hle : harqWaitDinkelbachValue P N β η₂ ≤ harqWaitDinkelbachObj P N β η₂ γ₁ :=
    harqWaitDinkelbachValue_le hP0 hPmono hP1 hpos η₂ (posPart_nonneg _)
  have hL : 0 < harqExpectedEpochLength P N β γ₁ :=
    harqExpectedEpochLength_pos hN0 hN hβ hP0 hPmono hP1 γ₁
  have hdiff : harqWaitDinkelbachObj P N β η₂ γ₁ < harqWaitDinkelbachObj P N β η₁ γ₁ := by
    rw [harqWaitDinkelbachObj_def, harqWaitDinkelbachObj_def]
    nlinarith
  rw [← harqWaitDinkelbachValue_eq hP0 hPmono hP1 hpos η₁] at hdiff
  exact lt_of_le_of_lt hle hdiff

/-- Continuity of the Dinkelbach value function $\eta \mapsto q(\eta)$ on $\mathbb{R}$. -/
theorem continuous_harqWaitDinkelbachValue {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    {β : ℝ} (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    (hpos : ∀ f, 0 ≤ harqStageTime N β f) :
    Continuous (harqWaitDinkelbachValue P N β) := by
  have hfun : harqWaitDinkelbachValue P N β =
      fun η ↦ harqExpectedEpochArea P N β (harqOptimalWaitThreshold P N β η)⁺ -
        η * harqExpectedEpochLength P N β (harqOptimalWaitThreshold P N β η)⁺ := by
    ext η
    rw [harqWaitDinkelbachValue_eq hP0 hPmono hP1 hpos η, harqWaitDinkelbachObj_def]
  rw [hfun]
  have hγ : Continuous fun η : ℝ ↦ (harqOptimalWaitThreshold P N β η)⁺ := by
    simp_rw [harqOptimalWaitThreshold_def]
    exact (continuous_id.max continuous_const).comp (continuous_id.sub continuous_const)
  exact ((continuous_harqExpectedEpochArea P N β).comp hγ).sub
    (continuous_id.mul ((continuous_harqExpectedEpochLength P N β).comp hγ))

/-- At the zero-wait AoI $\rho_0$, $q(\rho_0) \le 0$. -/
theorem harqWaitDinkelbachValue_harqZeroWaitAoI_nonpos {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    harqWaitDinkelbachValue P N β (harqZeroWaitAoI P N β) ≤ 0 := by
  have hm1 : 0 < harqMeanService P N β := harqMeanService_pos hN0 hN hβ hP0 hPmono hP1
  have hpos : ∀ f, 0 ≤ harqStageTime N β f := fun f ↦
    le_of_lt (harqStageTime_pos (fun g ↦ lt_of_lt_of_le hN0 (hN.monotone (Fin.zero_le g))) hβ f)
  have hle := harqWaitDinkelbachValue_le hP0 hPmono hP1 hpos (harqZeroWaitAoI P N β) le_rfl
  have hzero : harqWaitDinkelbachObj P N β (harqZeroWaitAoI P N β) 0 = 0 := by
    rw [harqWaitDinkelbachObj_def, harqExpectedEpochArea_zero P N β hpos,
      harqExpectedEpochLength_zero P N β hpos, harqZeroWaitAoI_def, zeroWaitAoIFromMoments_def]
    have hne : harqMeanService P N β ≠ 0 := ne_of_gt hm1
    field_simp [hne]
    ring
  linarith

/-- Unconditional existence and uniqueness of a root $\eta^* \in \mathbb{R}$ solving $q(\eta^*) =
0$, lying strictly between $\mathbb{E}[\tau]$ and $\rho_0$ (or at $\rho_0$). -/
theorem existsUnique_harqWaitDinkelbachValue_eq_zero {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    ∃! η_star : ℝ, harqWaitDinkelbachValue P N β η_star = 0 := by
  have hm1 : 0 < harqMeanService P N β := harqMeanService_pos hN0 hN hβ hP0 hPmono hP1
  have hm2 : 0 < harqSecondMomentService P N β :=
    harqSecondMomentService_pos hN0 hN hβ hP0 hPmono hP1
  have hρ0 : harqMeanService P N β ≤ harqZeroWaitAoI P N β := by
    rw [harqZeroWaitAoI_def, zeroWaitAoIFromMoments_def]
    have hdiv : 0 ≤ harqSecondMomentService P N β / (2 * harqMeanService P N β) := by positivity
    linarith
  have hpos : ∀ f, 0 ≤ harqStageTime N β f := fun f ↦
    le_of_lt (harqStageTime_pos (fun g ↦ lt_of_lt_of_le hN0 (hN.monotone (Fin.zero_le g))) hβ f)
  have hq_pos : 0 < harqWaitDinkelbachValue P N β (harqMeanService P N β) :=
    harqWaitDinkelbachValue_meanService_pos hN0 hN hβ hP0 hPmono hP1
  have hq_nonpos : harqWaitDinkelbachValue P N β (harqZeroWaitAoI P N β) ≤ 0 :=
    harqWaitDinkelbachValue_harqZeroWaitAoI_nonpos hN0 hN hβ hP0 hPmono hP1
  have hcont : ContinuousOn (harqWaitDinkelbachValue P N β)
      (Set.Icc (harqMeanService P N β) (harqZeroWaitAoI P N β)) :=
    (continuous_harqWaitDinkelbachValue hP0 hPmono hP1 hpos).continuousOn
  have hivt := intermediate_value_Icc' hρ0 hcont ⟨hq_nonpos, le_of_lt hq_pos⟩
  rcases hivt with ⟨η_star, _, hroot⟩
  refine ⟨η_star, hroot, fun η hη ↦ ?_⟩
  exact (strictAnti_harqWaitDinkelbachValue hN0 hN hβ hP0 hPmono hP1).injective
    (hη.trans hroot.symm)

/-- Canonical optimal waiting AoI $\eta^* = \inf \{\eta : q(\eta) \le 0\}$ solving $q(\eta^*) =
0$. -/
def harqOptimalWaitAoI {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) : ℝ :=
  sInf { η : ℝ | harqWaitDinkelbachValue P N β η ≤ 0 }

/-- Definitional expansion of `harqOptimalWaitAoI`. -/
theorem harqOptimalWaitAoI_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) :
    harqOptimalWaitAoI P N β = sInf { η : ℝ | harqWaitDinkelbachValue P N β η ≤ 0 } := by rfl

/-- `harqOptimalWaitAoI` solves $q(\eta^*) = 0$. -/
theorem harqWaitDinkelbachValue_harqOptimalWaitAoI {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    harqWaitDinkelbachValue P N β (harqOptimalWaitAoI P N β) = 0 := by
  obtain ⟨η_star, hroot, _⟩ :=
    existsUnique_harqWaitDinkelbachValue_eq_zero hN0 hN hβ hP0 hPmono hP1
  have hanti := strictAnti_harqWaitDinkelbachValue hN0 hN hβ hP0 hPmono hP1
  have hleast : IsLeast { η : ℝ | harqWaitDinkelbachValue P N β η ≤ 0 } η_star := by
    refine ⟨le_of_eq hroot, fun η hη ↦ ?_⟩
    have hη' : harqWaitDinkelbachValue P N β η ≤ 0 := hη
    by_contra hlt
    have hgt := hanti (lt_of_not_ge hlt)
    linarith [hη', hroot]
  rw [harqOptimalWaitAoI_def, hleast.csInf_eq]
  exact hroot

private lemma meanService_le_of_harqWaitDinkelbachValue_eq_zero {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β η_star : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    (hroot : harqWaitDinkelbachValue P N β η_star = 0) :
    harqMeanService P N β ≤ η_star := by
  have hanti := strictAnti_harqWaitDinkelbachValue hN0 hN hβ hP0 hPmono hP1
  have hpos := harqWaitDinkelbachValue_meanService_pos hN0 hN hβ hP0 hPmono hP1
  by_contra hlt
  have hgt := hanti (lt_of_not_ge hlt)
  linarith [hroot, hpos]

/-- Strict positivity $\gamma^*(\eta^*) = \eta^* - \mathbb{E}[\tau] > 0$ at any root
$q(\eta^*) = 0$ (eq. (31)). -/
theorem harqOptimalWaitThreshold_pos_of_harqWaitDinkelbachValue_eq_zero {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β η_star : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    (hroot : harqWaitDinkelbachValue P N β η_star = 0) :
    0 < harqOptimalWaitThreshold P N β η_star := by
  have hη := meanService_le_of_harqWaitDinkelbachValue_eq_zero hN0 hN hβ hP0 hPmono hP1 hroot
  rw [harqOptimalWaitThreshold_def, sub_pos]
  refine lt_of_le_of_ne hη fun heq ↦ ?_
  have hpos := harqWaitDinkelbachValue_meanService_pos hN0 hN hβ hP0 hPmono hP1
  rw [heq, hroot] at hpos
  exact lt_irrefl 0 hpos

/-- Unconditional strict positivity $\gamma^*(\eta^*) > 0$ for `harqOptimalWaitAoI`. -/
theorem harqOptimalWaitThreshold_harqOptimalWaitAoI_pos {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    0 < harqOptimalWaitThreshold P N β (harqOptimalWaitAoI P N β) :=
  harqOptimalWaitThreshold_pos_of_harqWaitDinkelbachValue_eq_zero hN0 hN hβ hP0 hPmono hP1
    (harqWaitDinkelbachValue_harqOptimalWaitAoI hN0 hN hβ hP0 hPmono hP1)

/-- At a root $q(\eta^*) = 0$, `harqThresholdAoI` at $\gamma^*(\eta^*)$ equals $\eta^*$. -/
theorem harqThresholdAoI_optimalWaitThreshold {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β η_star : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    (hroot : harqWaitDinkelbachValue P N β η_star = 0) :
    harqThresholdAoI P N β (harqOptimalWaitThreshold P N β η_star) = η_star := by
  have hη := meanService_le_of_harqWaitDinkelbachValue_eq_zero hN0 hN hβ hP0 hPmono hP1 hroot
  have hpos : ∀ f, 0 ≤ harqStageTime N β f := fun f ↦
    le_of_lt (harqStageTime_pos (fun g ↦ lt_of_lt_of_le hN0 (hN.monotone (Fin.zero_le g))) hβ f)
  have hL : 0 < harqExpectedEpochLength P N β (harqOptimalWaitThreshold P N β η_star) :=
    harqExpectedEpochLength_pos hN0 hN hβ hP0 hPmono hP1 (harqOptimalWaitThreshold P N β η_star)
  rw [harqWaitDinkelbachValue_of_meanService_le hP0 hPmono hP1 hpos hη,
    harqWaitDinkelbachObj_def, sub_eq_zero] at hroot
  rw [harqThresholdAoI_def, hroot, mul_div_cancel_right₀ _ (ne_of_gt hL)]

/-- Global AoI optimality of $\gamma^*(\eta^*)$ over all thresholds $\gamma \in \mathbb{R}$. -/
theorem le_harqThresholdAoI_of_harqWaitDinkelbachValue_eq_zero {m : ℕ}
    {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β η_star : ℝ}
    (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    (hroot : harqWaitDinkelbachValue P N β η_star = 0) (γ : ℝ) :
    η_star ≤ harqThresholdAoI P N β γ := by
  have hη := meanService_le_of_harqWaitDinkelbachValue_eq_zero hN0 hN hβ hP0 hPmono hP1 hroot
  have hpos : ∀ f, 0 ≤ harqStageTime N β f := fun f ↦
    le_of_lt (harqStageTime_pos (fun g ↦ lt_of_lt_of_le hN0 (hN.monotone (Fin.zero_le g))) hβ f)
  have hL : 0 < harqExpectedEpochLength P N β γ :=
    harqExpectedEpochLength_pos hN0 hN hβ hP0 hPmono hP1 γ
  have hle : harqWaitDinkelbachValue P N β η_star ≤ harqWaitDinkelbachObj P N β η_star γ := by
    rw [harqWaitDinkelbachValue_of_meanService_le hP0 hPmono hP1 hpos hη]
    exact harqWaitDinkelbachObj_optimalWaitThreshold_le hP0 hPmono hP1 β η_star γ
  rw [hroot, harqWaitDinkelbachObj_def, sub_nonneg] at hle
  rw [harqThresholdAoI_def]
  exact (le_div_iff₀ hL).mpr hle

/-- Global constrained AoI optimality `IsMinOn` of `harqOptimalWaitThreshold P N β η*` over
`Set.Ici 0`, with attained value `harqOptimalWaitAoI P N β` and $\gamma^* > 0$. -/
theorem isMinOn_harqThresholdAoI_Ici {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    {β : ℝ} (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    IsMinOn (harqThresholdAoI P N β) (Set.Ici 0)
        (harqOptimalWaitThreshold P N β (harqOptimalWaitAoI P N β)) ∧
      harqThresholdAoI P N β (harqOptimalWaitThreshold P N β (harqOptimalWaitAoI P N β)) =
        harqOptimalWaitAoI P N β ∧
      0 < harqOptimalWaitThreshold P N β (harqOptimalWaitAoI P N β) := by
  have hroot := harqWaitDinkelbachValue_harqOptimalWaitAoI hN0 hN hβ hP0 hPmono hP1
  have hpos_th := harqOptimalWaitThreshold_harqOptimalWaitAoI_pos hN0 hN hβ hP0 hPmono hP1
  have hval := harqThresholdAoI_optimalWaitThreshold hN0 hN hβ hP0 hPmono hP1 hroot
  refine ⟨fun γ _ ↦ ?_, hval, hpos_th⟩
  rw [hval]
  exact le_harqThresholdAoI_of_harqWaitDinkelbachValue_eq_zero hN0 hN hβ hP0 hPmono hP1 hroot γ

end Papers.arxiv_2102_07756

end

end
