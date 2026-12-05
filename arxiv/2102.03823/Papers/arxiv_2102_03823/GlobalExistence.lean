module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Miȩkisz and Marek Bodnar,
"Evolution of populations with strategy-dependent time delays", arXiv:2102.03823 (v1),
https://arxiv.org/abs/2102.03823, published in Phys. Rev. E 103, 012414 (2021),
https://doi.org/10.1103/PhysRevE.103.012414. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2102_03823.Defs
public import PaperLib.Analysis.DelayDifferential.MethodOfSteps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Existence, Positivity, and Uniqueness via the Method of Steps

This module formalizes Proposition 1 from Section II.A of Jacek Miȩkisz and Marek Bodnar,
*"Evolution of populations with strategy-dependent time delays"* (`arXiv:2102.03823v1`), proving
global existence, nonnegativity, positivity of the total population size, invariance of the
strategy frequency interval $[0, 1]$, and uniqueness of solutions to the coupled delayed
replicator system on $[0, \infty)$ via the method of steps and the variation-of-constants
integral formula, together with a bidirectional bridge to the canonical constant-delay predicate
`ODE.IsDelayDiffSolOn` in `PaperLib.Analysis.DelayDifferential.MethodOfSteps` for equal
delays $\tau_C = \tau_D = \tau$.

## Main declarations

* `Papers.arxiv_2102_03823.minDelay`: minimum time delay $\delta = \min\{\tau_C, \tau_D\}$
  determining the step size in the method of steps.
* `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.exp_mul_p_eq`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.exp_mul_C_eq`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.exp_mul_D_eq`: variation-of-constants
  integral equations on $[0, \infty)$ for $p(t)$, $p_C(t) = x(t) p(t)$, and
  $p_D(t) = (1 - x(t)) p(t)$.
* `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.eqOn_Icc_step_global`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.eq_globalFreq_globalPop`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.unique_on_Ici`: stepwise and global
  identification with `(globalFreq, globalPop)` and global uniqueness of solutions to
  `IsDelayedReplicatorSol` on $[-\tau_M, \infty)$.
* `Papers.arxiv_2102_03823.stepPopC`, `Papers.arxiv_2102_03823.stepPopD`,
  `Papers.arxiv_2102_03823.stepPop`, `Papers.arxiv_2102_03823.stepFreq`,
  `Papers.arxiv_2102_03823.iterStepPair`, `Papers.arxiv_2102_03823.iterStepFreq`,
  `Papers.arxiv_2102_03823.iterStepPop`, `Papers.arxiv_2102_03823.stepIndex`,
  `Papers.arxiv_2102_03823.globalFreq`, `Papers.arxiv_2102_03823.globalPop`:
  variation-of-constants step operators, inductive method-of-steps iterates, and global
  trajectories $(x(t), p(t))$.
* `Papers.arxiv_2102_03823.isDelayedReplicatorSol_globalFreq_globalPop`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.mem_Icc_and_pos`,
  `Papers.arxiv_2102_03823.exists_unique_isDelayedReplicatorSol`: global existence,
  $[0, 1]$-invariance, exponential lower bound $p(t) \ge e^{-t} \varphi_p(0) > 0$, and
  uniqueness on $[-\tau_M, \infty)$.
* `Papers.arxiv_2102_03823.componentDelayRHS`,
  `Papers.arxiv_2102_03823.isComponentPopSol_iff_isDelayDiffSolOn`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.isDelayDiffSolOn`,
  `Papers.arxiv_2102_03823.isDelayedReplicatorSol_of_isDelayDiffSolOn`: canonical equal-delay
  DDE vector field on `Fin 2 → ℝ` and bidirectional equivalence with `ODE.IsDelayDiffSolOn`.
* `Papers.arxiv_2102_03823.exists_unique_isDelayedReplicatorSol_witness`,
  `Papers.arxiv_2102_03823.exists_isDelayDiffSolOn_componentDelayRHS_witness`: joint
  non-vacuity witnesses for the standing hypotheses.

## Source correspondence

* Proposition 1 (Section II.A, lines 211–220, global existence, nonnegativity, and uniqueness for
  system `(\ref{bxeqb}, \ref{bcont2})` with initial conditions `\ref{bdic}`):
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.exp_mul_p_eq`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.exp_mul_C_eq`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.exp_mul_D_eq`,
  `Papers.arxiv_2102_03823.isDelayedReplicatorSol_globalFreq_globalPop`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.eqOn_Icc_step_global`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.eq_globalFreq_globalPop`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.unique_on_Ici`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.mem_Icc_and_pos`,
  `Papers.arxiv_2102_03823.exists_unique_isDelayedReplicatorSol`.

## Formalization Notes

* In Section II.A, Proposition 1 (line 212), the continuity domain of the initial functions
  $\varphi_x, \varphi_p$ is printed as $[-\tau_M, 0)$ rather than the closed history interval
  $[-\tau_M, 0]$ of `\eqref{bdic}` (line 206).
* In Section II.A, the method-of-steps reduction to a linear non-autonomous system holds on
  steps of length $\min\{\tau_C, \tau_D\}$ rather than $\tau_M = \max\{\tau_C, \tau_D\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03823

/-! ### 1. Minimum delay, FTC helpers, and regularity of delayed birth terms -/

/-- Minimum time delay $\delta = \min\{\tau_C, \tau_D\}$ determining the step length in the
method of steps. -/
def minDelay (τC τD : ℝ) : ℝ := min τC τD

/-- Definitional unfolding of `minDelay`. -/
theorem minDelay_def (τC τD : ℝ) : minDelay τC τD = min τC τD := by rfl

/-- The minimum delay `minDelay τC τD` is at most `τC`. -/
@[simp] theorem minDelay_le_left (τC τD : ℝ) : minDelay τC τD ≤ τC := min_le_left τC τD

/-- The minimum delay `minDelay τC τD` is at most `τD`. -/
@[simp] theorem minDelay_le_right (τC τD : ℝ) : minDelay τC τD ≤ τD := min_le_right τC τD

/-- If $\tau_C > 0$ and $\tau_D > 0$, then the step size `minDelay τC τD` is strictly
positive. -/
theorem minDelay_pos {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD) : 0 < minDelay τC τD :=
  lt_min hτC hτD

/-- If $\tau_C \ge 0$ and $\tau_D \ge 0$, then `minDelay τC τD ≥ 0`. -/
theorem minDelay_nonneg {τC τD : ℝ} (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) : 0 ≤ minDelay τC τD :=
  le_min hτC hτD

/-- The minimum delay is at most the maximum delay. -/
theorem minDelay_le_maxDelay (τC τD : ℝ) : minDelay τC τD ≤ maxDelay τC τD :=
  le_trans (minDelay_le_left τC τD) (le_maxDelay_left τC τD)

private lemma neg_maxDelay_nonpos {τC τD : ℝ} (hτC : 0 ≤ τC) : -maxDelay τC τD ≤ 0 := by
  linarith [maxDelay_nonneg_of_left (τD := τD) hτC]

private lemma zero_mem_Icc_neg_maxDelay {τC τD : ℝ} (hτC : 0 ≤ τC) :
    (0 : ℝ) ∈ Set.Icc (-maxDelay τC τD) 0 := ⟨neg_maxDelay_nonpos hτC, le_rfl⟩

private lemma sub_mem_Ici_neg_maxDelay_left {τC τD t : ℝ} (ht : 0 ≤ t) :
    t - τC ∈ Set.Ici (-maxDelay τC τD) := by
  change -maxDelay τC τD ≤ t - τC; linarith [le_maxDelay_left τC τD]

private lemma sub_mem_Ici_neg_maxDelay_right {τC τD t : ℝ} (ht : 0 ≤ t) :
    t - τD ∈ Set.Ici (-maxDelay τC τD) := by
  change -maxDelay τC τD ≤ t - τD; linarith [le_maxDelay_right τC τD]

private lemma hasDerivWithinAt_integral_Ici_zero
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) (Set.Ici 0) t := by
  have hInt : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (hf.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact intervalIntegral.integral_hasDerivWithinAt_right hInt
      ((hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0)
      ((hf 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · have hMeas : StronglyMeasurableAtFilter f (nhds t) MeasureTheory.volume := by
      rw [← nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht_pos)]
      exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t
    exact (intervalIntegral.integral_hasDerivAt_right hInt hMeas
      ((hf t ht).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici_zero
    {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Ici 0) s)
    (hf' : ContinuousOn f' (Set.Ici 0)) :
    ∫ s in (0 : ℝ)..t, f' s = f t - f 0 := by
  have hCont : ContinuousOn f (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    exact fun s hs ↦ (hf s hs).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hDeriv : ∀ s ∈ Set.Ioo (min 0 t) (max 0 t),
      HasDerivWithinAt f (f' s) (Set.Ioi s) s := by
    intro s hs; rw [min_eq_left ht, max_eq_right ht] at hs
    exact (hf s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).mono
      (fun u hu ↦ le_trans (le_of_lt hs.1) (le_of_lt hu))
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hCont hDeriv
    ((hf'.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable)

private lemma continuousOn_Ici_of_Icc_of_Ici {a : ℝ} (ha : a ≤ 0) {f : ℝ → ℝ}
    (h1 : ContinuousOn f (Set.Icc a 0)) (h2 : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn f (Set.Ici a) := by
  rw [← Set.Icc_union_Ici_eq_Ici ha]; intro t ht
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · exact (h1 t (ht.resolve_right (not_le.mpr ht_neg))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio 0, isOpen_Iio, ht_neg,
        fun _ ⟨hs_lt, hs_u⟩ ↦ hs_u.resolve_right (not_le.mpr hs_lt)⟩)
  · exact ContinuousWithinAt.union (h1 0 ⟨ha, le_rfl⟩) (h2 0 le_rfl)
  · exact (h2 t (le_of_lt ht_pos)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Ici_mem_nhds ht_pos))

/-- If $x$ and $p$ are continuous on $[-\tau_M, \infty)$, then the delayed $C$-subpopulation birth
term `birthC U τC x p` is continuous on $[0, \infty)$. -/
theorem continuousOn_birthC (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) {x p : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Ici (-maxDelay τC τD)))
    (hp : ContinuousOn p (Set.Ici (-maxDelay τC τD))) :
    ContinuousOn (birthC U τC x p) (Set.Ici 0) := by
  have hshift : ContinuousOn (fun t ↦ t - τC) (Set.Ici 0) :=
    continuousOn_id.sub continuousOn_const
  have hmaps : Set.MapsTo (fun t ↦ t - τC) (Set.Ici 0) (Set.Ici (-maxDelay τC τD)) :=
    fun _ ht ↦ sub_mem_Ici_neg_maxDelay_left ht
  have hxC : ContinuousOn (fun t ↦ x (t - τC)) (Set.Ici 0) := hx.comp hshift hmaps
  have hpC : ContinuousOn (fun t ↦ p (t - τC)) (Set.Ici 0) := hp.comp hshift hmaps
  have hEq :
      birthC U τC x p = fun t ↦ x (t - τC) * p (t - τC) * payoffC U (x (t - τC)) := by
    ext t; exact birthC_def U τC x p t
  rw [hEq]; exact (hxC.mul hpC).mul ((continuous_payoffC U).comp_continuousOn hxC)

/-- If $x$ and $p$ are continuous on $[-\tau_M, \infty)$, then the delayed $D$-subpopulation birth
term `birthD U τD x p` is continuous on $[0, \infty)$. -/
theorem continuousOn_birthD (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) {x p : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Ici (-maxDelay τC τD)))
    (hp : ContinuousOn p (Set.Ici (-maxDelay τC τD))) :
    ContinuousOn (birthD U τD x p) (Set.Ici 0) := by
  have hshift : ContinuousOn (fun t ↦ t - τD) (Set.Ici 0) :=
    continuousOn_id.sub continuousOn_const
  have hmaps : Set.MapsTo (fun t ↦ t - τD) (Set.Ici 0) (Set.Ici (-maxDelay τC τD)) :=
    fun _ ht ↦ sub_mem_Ici_neg_maxDelay_right ht
  have hxD : ContinuousOn (fun t ↦ x (t - τD)) (Set.Ici 0) := hx.comp hshift hmaps
  have hpD : ContinuousOn (fun t ↦ p (t - τD)) (Set.Ici 0) := hp.comp hshift hmaps
  have hEq :
      birthD U τD x p = fun t ↦ (1 - x (t - τD)) * p (t - τD) * payoffD U (x (t - τD)) := by
    ext t; exact birthD_def U τD x p t
  rw [hEq]
  exact ((continuousOn_const.sub hxD).mul hpD).mul ((continuous_payoffD U).comp_continuousOn hxD)

/-- Nonnegativity of `birthC U τC x p t` when $U$ is nonnegative, $x(t - \tau_C) \in [0, 1]$,
and $p(t - \tau_C) \ge 0$. -/
theorem birthC_nonneg {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC : ℝ} {x p : ℝ → ℝ} {t : ℝ}
    (hx : x (t - τC) ∈ Set.Icc 0 1) (hp : 0 ≤ p (t - τC)) : 0 ≤ birthC U τC x p t := by
  rw [birthC_def]; exact mul_nonneg (mul_nonneg hx.1 hp) (payoffC_nonneg hU hx)

/-- Nonnegativity of `birthD U τD x p t` when $U$ is nonnegative, $x(t - \tau_D) \in [0, 1]$,
and $p(t - \tau_D) \ge 0$. -/
theorem birthD_nonneg {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τD : ℝ} {x p : ℝ → ℝ} {t : ℝ}
    (hx : x (t - τD) ∈ Set.Icc 0 1) (hp : 0 ≤ p (t - τD)) : 0 ≤ birthD U τD x p t := by
  rw [birthD_def]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hp) (payoffD_nonneg hU hx)

/-! ### 2. Variation-of-constants integral equations -/

/-- For any solution $(x, p)$ of `IsDelayedReplicatorSol`, the exponentially weighted total
population $s \mapsto e^s p(s)$ has right derivative
$e^t (\mathrm{birth}_C(t) + \mathrm{birth}_D(t))$ within $[0, \infty)$ at every $t \ge 0$. -/
theorem IsDelayedReplicatorSol.hasDerivWithinAt_exp_mul_p
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ Real.exp s * p s)
      (Real.exp t * (birthC U τC x p t + birthD U τD x p t)) (Set.Ici 0) t := by
  rw [isDelayedReplicatorSol_iff] at h
  convert ((Real.hasDerivAt_exp t).hasDerivWithinAt).mul (h.2.2.2.2.2 t ht) using 1
  rw [popRHS_def]; ring

private lemma hasDerivWithinAt_exp_mul_C_at
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p)
    {t : ℝ} (ht : 0 ≤ t) (hp_t : p t ≠ 0) :
    HasDerivWithinAt (fun s ↦ Real.exp s * (x s * p s))
      (Real.exp t * birthC U τC x p t) (Set.Ici 0) t := by
  rw [isDelayedReplicatorSol_iff] at h
  have hmul : HasDerivWithinAt (fun s ↦ x s * p s)
      (-(x t * p t) + birthC U τC x p t) (Set.Ici 0) t := by
    convert (h.2.2.2.2.1 t ht).mul (h.2.2.2.2.2 t ht) using 1
    rw [freqRHS_def, popRHS_def]
    field_simp [hp_t]
    ring
  convert ((Real.hasDerivAt_exp t).hasDerivWithinAt).mul hmul using 1
  ring

/-- For any solution $(x, p)$ of `IsDelayedReplicatorSol` with nonvanishing population on
$[0, \infty)$, the exponentially weighted $C$-subpopulation $s \mapsto e^s x(s) p(s)$ has
derivative $e^t \mathrm{birth}_C(t)$ within $[0, \infty)$ at every $t \ge 0$. -/
theorem IsDelayedReplicatorSol.hasDerivWithinAt_exp_mul_C
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p) (hp : ∀ s ≥ 0, p s ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ Real.exp s * (x s * p s))
      (Real.exp t * birthC U τC x p t) (Set.Ici 0) t :=
  hasDerivWithinAt_exp_mul_C_at h ht (hp t ht)

/-- For any solution $(x, p)$ of `IsDelayedReplicatorSol` with nonvanishing population on
$[0, \infty)$, the exponentially weighted $D$-subpopulation $s \mapsto e^s (1 - x(s)) p(s)$ has
derivative $e^t \mathrm{birth}_D(t)$ within $[0, \infty)$ at every $t \ge 0$. -/
theorem IsDelayedReplicatorSol.hasDerivWithinAt_exp_mul_D
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p) (hp : ∀ s ≥ 0, p s ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ Real.exp s * ((1 - x s) * p s))
      (Real.exp t * birthD U τD x p t) (Set.Ici 0) t := by
  convert ((Real.hasDerivAt_exp t).hasDerivWithinAt).mul (h.hasDerivWithinAt_mul_D hp ht)
    using 1
  ring

/-- Variation-of-constants integral equation for the total population $p(t)$ of any solution
$(x, p)$ of `IsDelayedReplicatorSol` on $[0, \infty)$. -/
theorem IsDelayedReplicatorSol.exp_mul_p_eq
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p) (hτC : 0 ≤ τC) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t * p t =
      φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * (birthC U τC x p s + birthD U τD x p s) := by
  have hDeriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun u ↦ Real.exp u * p u)
        (Real.exp s * (birthC U τC x p s + birthD U τD x p s)) (Set.Ici 0) s :=
    fun s hs ↦ h.hasDerivWithinAt_exp_mul_p hs.1
  rw [isDelayedReplicatorSol_iff] at h
  have hCont := Real.continuous_exp.continuousOn.mul
    ((continuousOn_birthC U τC τD h.2.2.1 h.2.2.2.1).add
      (continuousOn_birthD U τC τD h.2.2.1 h.2.2.2.1))
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici_zero ht hDeriv hCont
  rw [Real.exp_zero, one_mul, h.2.1 (zero_mem_Icc_neg_maxDelay hτC)] at hint; linarith

private lemma exp_mul_C_eq_on
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p)
    (hτC : 0 ≤ τC) {t : ℝ} (ht : 0 ≤ t) (hp : ∀ s ∈ Set.Icc 0 t, p s ≠ 0) :
    Real.exp t * (x t * p t) =
      φx 0 * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthC U τC x p s := by
  have hDeriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun u ↦ Real.exp u * (x u * p u))
        (Real.exp s * birthC U τC x p s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_exp_mul_C_at h hs.1 (hp s hs)
  rw [isDelayedReplicatorSol_iff] at h
  have hCont :=
    Real.continuous_exp.continuousOn.mul (continuousOn_birthC U τC τD h.2.2.1 h.2.2.2.1)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici_zero ht hDeriv hCont
  have h0 := zero_mem_Icc_neg_maxDelay (τD := τD) hτC
  rw [Real.exp_zero, one_mul, h.1 h0, h.2.1 h0] at hint; linarith

/-- Variation-of-constants integral equation for the $C$-subpopulation $p_C(t) = x(t) p(t)$ of
any solution $(x, p)$ of `IsDelayedReplicatorSol` with nonvanishing population on
$[0, \infty)$. -/
theorem IsDelayedReplicatorSol.exp_mul_C_eq
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p)
    (hτC : 0 ≤ τC) (hp : ∀ s ≥ 0, p s ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t * (x t * p t) =
      φx 0 * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthC U τC x p s :=
  exp_mul_C_eq_on h hτC ht fun s hs ↦ hp s hs.1

/-- Variation-of-constants integral equation for the $D$-subpopulation
$p_D(t) = (1 - x(t)) p(t)$ of any solution $(x, p)$ of `IsDelayedReplicatorSol` with nonvanishing
population on $[0, \infty)$. -/
theorem IsDelayedReplicatorSol.exp_mul_D_eq
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p)
    (hτC : 0 ≤ τC) (hp : ∀ s ≥ 0, p s ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t * ((1 - x t) * p t) =
      (1 - φx 0) * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthD U τD x p s := by
  have hDeriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun u ↦ Real.exp u * ((1 - x u) * p u))
        (Real.exp s * birthD U τD x p s) (Set.Ici 0) s :=
    fun s hs ↦ h.hasDerivWithinAt_exp_mul_D hp hs.1
  rw [isDelayedReplicatorSol_iff] at h
  have hCont :=
    Real.continuous_exp.continuousOn.mul (continuousOn_birthD U τC τD h.2.2.1 h.2.2.2.1)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici_zero ht hDeriv hCont
  have h0 := zero_mem_Icc_neg_maxDelay (τD := τD) hτC
  rw [Real.exp_zero, one_mul, h.1 h0, h.2.1 h0] at hint; linarith

/-! ### 3. Method-of-steps variation-of-constants operators -/

private lemma hasDerivWithinAt_exp_neg_mul_integral
    (c₀ : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ Real.exp (-u) * (c₀ + ∫ s in (0 : ℝ)..u, Real.exp s * g s))
      (-(Real.exp (-t) * (c₀ + ∫ s in (0 : ℝ)..t, Real.exp s * g s)) + g t) (Set.Ici 0) t := by
  have h1 : HasDerivWithinAt (fun u ↦ Real.exp (-u)) (-Real.exp (-t)) (Set.Ici 0) t := by
    convert ((hasDerivAt_neg t).exp).hasDerivWithinAt using 1; ring
  have h2 : HasDerivWithinAt (fun u ↦ c₀ + ∫ s in (0 : ℝ)..u, Real.exp s * g s)
      (Real.exp t * g t) (Set.Ici 0) t := by
    simpa using (hasDerivWithinAt_integral_Ici_zero
      (Real.continuous_exp.continuousOn.mul hg) ht).const_add c₀
  convert h1.mul h2 using 1
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    -(Real.exp (-t) * (c₀ + ∫ s in (0 : ℝ)..t, Real.exp s * g s)) + g t
      = -Real.exp (-t) * (c₀ + ∫ s in (0 : ℝ)..t, Real.exp s * g s) +
          (Real.exp (-t) * Real.exp t) * g t := by rw [hexp]; ring
    _ = -Real.exp (-t) * (c₀ + ∫ s in (0 : ℝ)..t, Real.exp s * g s) +
          Real.exp (-t) * (Real.exp t * g t) := by ring

/-- Variation-of-constants step operator for the $C$-subpopulation: coincides with the initial
history product $\varphi_x(t) \varphi_p(t)$ for $t \le 0$ and is given by
$e^{-t} \left(\varphi_x(0) \varphi_p(0) + \int_0^t e^s \mathrm{birth}_C(s)\,\mathrm{d}s\right)$
for $t > 0$. -/
def stepPopC (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (φx φp x p : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then φx t * φp t
  else Real.exp (-t) * (φx 0 * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthC U τC x p s)

/-- Definitional unfolding of `stepPopC`. -/
theorem stepPopC_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (φx φp x p : ℝ → ℝ) (t : ℝ) :
    stepPopC U τC φx φp x p t = if t ≤ 0 then φx t * φp t else
      Real.exp (-t) * (φx 0 * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthC U τC x p s) := by
  rfl

/-- Evaluation of `stepPopC` for $t \le 0$. -/
theorem stepPopC_of_nonpos
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (φx φp x p : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    stepPopC U τC φx φp x p t = φx t * φp t := by
  rw [stepPopC_def]; simp [ht]

/-- Evaluation of `stepPopC` by the variation-of-constants integral formula for all $t \ge 0$. -/
theorem stepPopC_of_nonneg
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (φx φp x p : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stepPopC U τC φx φp x p t =
      Real.exp (-t) * (φx 0 * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthC U τC x p s) := by
  rw [stepPopC_def]
  rcases eq_or_lt_of_le ht with rfl | ht_pos <;> simp [not_le.mpr, *]

/-- Evaluation of `stepPopC` at $t = 0$. -/
@[simp, grind =]
theorem stepPopC_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (φx φp x p : ℝ → ℝ) :
    stepPopC U τC φx φp x p 0 = φx 0 * φp 0 := by
  rw [stepPopC_def]; simp

/-- Variation-of-constants step operator for the $D$-subpopulation: coincides with the initial
history product $(1 - \varphi_x(t)) \varphi_p(t)$ for $t \le 0$ and is given by
$e^{-t} ((1 - \varphi_x(0)) \varphi_p(0) + \int_0^t e^s \mathrm{birth}_D(s)\,\mathrm{d}s)$
for $t > 0$. -/
def stepPopD (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (φx φp x p : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then (1 - φx t) * φp t
  else Real.exp (-t) * ((1 - φx 0) * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthD U τD x p s)

/-- Definitional unfolding of `stepPopD`. -/
theorem stepPopD_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (φx φp x p : ℝ → ℝ) (t : ℝ) :
    stepPopD U τD φx φp x p t = if t ≤ 0 then (1 - φx t) * φp t else
      Real.exp (-t) *
        ((1 - φx 0) * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthD U τD x p s) := by
  rfl

/-- Evaluation of `stepPopD` for $t \le 0$. -/
theorem stepPopD_of_nonpos
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (φx φp x p : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    stepPopD U τD φx φp x p t = (1 - φx t) * φp t := by
  rw [stepPopD_def]; simp [ht]

/-- Evaluation of `stepPopD` by the variation-of-constants integral formula for all $t \ge 0$. -/
theorem stepPopD_of_nonneg
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (φx φp x p : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stepPopD U τD φx φp x p t =
      Real.exp (-t) *
        ((1 - φx 0) * φp 0 + ∫ s in (0 : ℝ)..t, Real.exp s * birthD U τD x p s) := by
  rw [stepPopD_def]
  rcases eq_or_lt_of_le ht with rfl | ht_pos <;> simp [not_le.mpr, *]

/-- Evaluation of `stepPopD` at $t = 0$. -/
@[simp, grind =]
theorem stepPopD_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (φx φp x p : ℝ → ℝ) :
    stepPopD U τD φx φp x p 0 = (1 - φx 0) * φp 0 := by
  rw [stepPopD_def]; simp

/-- Variation-of-constants step operator for the total population size
$p_{\mathrm{next}}(t) = p_{C,\mathrm{next}}(t) + p_{D,\mathrm{next}}(t)$. -/
def stepPop (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) (t : ℝ) : ℝ :=
  stepPopC U τC φx φp x p t + stepPopD U τD φx φp x p t

/-- Definitional unfolding of `stepPop`. -/
theorem stepPop_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) (t : ℝ) :
    stepPop U τC τD φx φp x p t =
      stepPopC U τC φx φp x p t + stepPopD U τD φx φp x p t := by rfl

/-- For $t \le 0$, `stepPop` coincides with the initial population history $\varphi_p(t)$. -/
theorem stepPop_of_nonpos
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    stepPop U τC τD φx φp x p t = φp t := by
  rw [stepPop_def, stepPopC_of_nonpos U τC φx φp x p ht, stepPopD_of_nonpos U τD φx φp x p ht]
  ring

/-- Evaluation of `stepPop` at $t = 0$. -/
@[simp, grind =]
theorem stepPop_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) :
    stepPop U τC τD φx φp x p 0 = φp 0 :=
  stepPop_of_nonpos U τC τD φx φp x p le_rfl

/-- Variation-of-constants step operator for the $C$-strategy frequency: coincides with
$\varphi_x(t)$ for $t \le 0$ and equals the ratio `stepPopC / stepPop` for $t > 0$. -/
def stepFreq (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then φx t else stepPopC U τC φx φp x p t / stepPop U τC τD φx φp x p t

/-- Definitional unfolding of `stepFreq`. -/
theorem stepFreq_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) (t : ℝ) :
    stepFreq U τC τD φx φp x p t =
      if t ≤ 0 then φx t else stepPopC U τC φx φp x p t / stepPop U τC τD φx φp x p t := by
  rfl

/-- Evaluation of `stepFreq` for $t \le 0$. -/
theorem stepFreq_of_nonpos
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    stepFreq U τC τD φx φp x p t = φx t := by
  rw [stepFreq_def]; simp [ht]

/-- When $\varphi_p(0) \neq 0$, `stepFreq` equals `stepPopC / stepPop` for all $t \ge 0$. -/
theorem stepFreq_of_nonneg (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) {φx φp : ℝ → ℝ}
    (hφp0 : φp 0 ≠ 0) (x p : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stepFreq U τC τD φx φp x p t =
      stepPopC U τC φx φp x p t / stepPop U τC τD φx φp x p t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [stepFreq_of_nonpos U τC τD φx φp x p le_rfl, stepPopC_zero, stepPop_zero,
      mul_div_cancel_right₀ (φx 0) hφp0]
  · rw [stepFreq_def]; simp [not_le.mpr ht_pos]

/-- Evaluation of `stepFreq` at $t = 0$. -/
@[simp, grind =]
theorem stepFreq_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) :
    stepFreq U τC τD φx φp x p 0 = φx 0 :=
  stepFreq_of_nonpos U τC τD φx φp x p le_rfl

/-- Right derivative of `stepPopC` on $[0, \infty)$ when $x$ and $p$ are continuous on
$[-\tau_M, \infty)$. -/
theorem hasDerivWithinAt_stepPopC
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) {x p : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Ici (-maxDelay τC τD)))
    (hp : ContinuousOn p (Set.Ici (-maxDelay τC τD))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (stepPopC U τC φx φp x p)
      (-stepPopC U τC φx φp x p t + birthC U τC x p t) (Set.Ici 0) t := by
  have hbase := hasDerivWithinAt_exp_neg_mul_integral (φx 0 * φp 0)
    (continuousOn_birthC U τC τD hx hp) ht
  rw [← stepPopC_of_nonneg U τC φx φp x p ht] at hbase
  exact hbase.congr (fun s hs ↦ stepPopC_of_nonneg U τC φx φp x p hs)
    (stepPopC_of_nonneg U τC φx φp x p ht)

/-- Right derivative of `stepPopD` on $[0, \infty)$ when $x$ and $p$ are continuous on
$[-\tau_M, \infty)$. -/
theorem hasDerivWithinAt_stepPopD
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) {x p : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Ici (-maxDelay τC τD)))
    (hp : ContinuousOn p (Set.Ici (-maxDelay τC τD))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (stepPopD U τD φx φp x p)
      (-stepPopD U τD φx φp x p t + birthD U τD x p t) (Set.Ici 0) t := by
  have hbase := hasDerivWithinAt_exp_neg_mul_integral ((1 - φx 0) * φp 0)
    (continuousOn_birthD U τC τD hx hp) ht
  rw [← stepPopD_of_nonneg U τD φx φp x p ht] at hbase
  exact hbase.congr (fun s hs ↦ stepPopD_of_nonneg U τD φx φp x p hs)
    (stepPopD_of_nonneg U τD φx φp x p ht)

/-- Right derivative of `stepPop` on $[0, \infty)$ when $x$ and $p$ are continuous on
$[-\tau_M, \infty)$. -/
theorem hasDerivWithinAt_stepPop
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) {x p : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Ici (-maxDelay τC τD)))
    (hp : ContinuousOn p (Set.Ici (-maxDelay τC τD))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (stepPop U τC τD φx φp x p)
      (-stepPop U τC τD φx φp x p t + (birthC U τC x p t + birthD U τD x p t))
      (Set.Ici 0) t := by
  have hC := hasDerivWithinAt_stepPopC U τC τD φx φp hx hp ht
  have hD := hasDerivWithinAt_stepPopD U τC τD φx φp hx hp ht
  have hadd : HasDerivWithinAt (stepPop U τC τD φx φp x p) _ (Set.Ici 0) t := hC.add hD
  convert hadd using 1; rw [stepPop_def]; ring

/-- Lower bound $p_{C,\mathrm{next}}(t) \ge e^{-t} \varphi_x(0) \varphi_p(0)$ for $t \ge 0$ when
$U$ is nonnegative and $(x, p)$ takes values in $[0, 1] \times [0, \infty)$ on
$[-\tau_M, \infty)$. -/
theorem exp_neg_mul_le_stepPopC
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    (τC τD : ℝ) (φx φp : ℝ → ℝ) {x p : ℝ → ℝ}
    (hx : ∀ s ≥ -maxDelay τC τD, x s ∈ Set.Icc 0 1)
    (hp : ∀ s ≥ -maxDelay τC τD, 0 ≤ p s) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) * (φx 0 * φp 0) ≤ stepPopC U τC φx φp x p t := by
  rw [stepPopC_of_nonneg U τC φx φp x p ht]
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp s * birthC U τC x p s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (Real.exp_nonneg s) (birthC_nonneg hU
        (hx (s - τC) (sub_mem_Ici_neg_maxDelay_left hs.1))
        (hp (s - τC) (sub_mem_Ici_neg_maxDelay_left hs.1)))
  have hexp_pos : 0 ≤ Real.exp (-t) := Real.exp_nonneg (-t)
  nlinarith

/-- Lower bound $p_{D,\mathrm{next}}(t) \ge e^{-t} (1 - \varphi_x(0)) \varphi_p(0)$ for $t \ge 0$
when $U$ is nonnegative and $(x, p)$ takes values in $[0, 1] \times [0, \infty)$ on
$[-\tau_M, \infty)$. -/
theorem exp_neg_mul_le_stepPopD
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    (τC τD : ℝ) (φx φp : ℝ → ℝ) {x p : ℝ → ℝ}
    (hx : ∀ s ≥ -maxDelay τC τD, x s ∈ Set.Icc 0 1)
    (hp : ∀ s ≥ -maxDelay τC τD, 0 ≤ p s) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) * ((1 - φx 0) * φp 0) ≤ stepPopD U τD φx φp x p t := by
  rw [stepPopD_of_nonneg U τD φx φp x p ht]
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp s * birthD U τD x p s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (Real.exp_nonneg s) (birthD_nonneg hU
        (hx (s - τD) (sub_mem_Ici_neg_maxDelay_right hs.1))
        (hp (s - τD) (sub_mem_Ici_neg_maxDelay_right hs.1)))
  have hexp_pos : 0 ≤ Real.exp (-t) := Real.exp_nonneg (-t)
  nlinarith

/-- Exponential lower bound $p_{\mathrm{next}}(t) \ge e^{-t} \varphi_p(0)$ for $t \ge 0$ when $U$
is nonnegative and $(x, p)$ takes values in $[0, 1] \times [0, \infty)$ on
$[-\tau_M, \infty)$. -/
theorem exp_neg_mul_le_stepPop
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    (τC τD : ℝ) (φx φp : ℝ → ℝ) {x p : ℝ → ℝ}
    (hx : ∀ s ≥ -maxDelay τC τD, x s ∈ Set.Icc 0 1)
    (hp : ∀ s ≥ -maxDelay τC τD, 0 ≤ p s) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) * φp 0 ≤ stepPop U τC τD φx φp x p t := by
  have hC := exp_neg_mul_le_stepPopC hU τC τD φx φp hx hp ht
  have hD := exp_neg_mul_le_stepPopD hU τC τD φx φp hx hp ht
  rw [stepPop_def]; linarith

/-- Right derivative of `stepFreq` on $[0, \infty)$ when $x$ and $p$ are continuous on
$[-\tau_M, \infty)$, $\varphi_p(0) \neq 0$, and `stepPop` is nonvanishing at $t$. -/
theorem hasDerivWithinAt_stepFreq
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) {φx φp x p : ℝ → ℝ}
    (hφp0 : φp 0 ≠ 0) (hx : ContinuousOn x (Set.Ici (-maxDelay τC τD)))
    (hp : ContinuousOn p (Set.Ici (-maxDelay τC τD)))
    {t : ℝ} (ht : 0 ≤ t) (hpop : stepPop U τC τD φx φp x p t ≠ 0) :
    HasDerivWithinAt (stepFreq U τC τD φx φp x p)
      ((birthC U τC x p t * (1 - stepFreq U τC τD φx φp x p t) -
        birthD U τD x p t * stepFreq U τC τD φx φp x p t) /
        stepPop U τC τD φx φp x p t) (Set.Ici 0) t := by
  have hC := hasDerivWithinAt_stepPopC U τC τD φx φp hx hp ht
  have hP := hasDerivWithinAt_stepPop U τC τD φx φp hx hp ht
  have hcongr : HasDerivWithinAt (stepFreq U τC τD φx φp x p) _ (Set.Ici 0) t :=
    (hC.div hP hpop).congr (fun s hs ↦ stepFreq_of_nonneg U τC τD hφp0 x p hs)
      (stepFreq_of_nonneg U τC τD hφp0 x p ht)
  convert hcongr using 1
  rw [stepFreq_of_nonneg U τC τD hφp0 x p ht]; field_simp [hpop]; ring

/-- Continuity of `stepPop` on $[-\tau_M, \infty)$ when $\tau_C \ge 0$, $\varphi_p$ is continuous
on $[-\tau_M, 0]$, and $x, p$ are continuous on $[-\tau_M, \infty)$. -/
theorem continuousOn_stepPop
    (U : Matrix (Fin 2) (Fin 2) ℝ) {τC τD : ℝ} (hτC : 0 ≤ τC) (φx : ℝ → ℝ) {φp x p : ℝ → ℝ}
    (hφp : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hx : ContinuousOn x (Set.Ici (-maxDelay τC τD)))
    (hp : ContinuousOn p (Set.Ici (-maxDelay τC τD))) :
    ContinuousOn (stepPop U τC τD φx φp x p) (Set.Ici (-maxDelay τC τD)) :=
  continuousOn_Ici_of_Icc_of_Ici (neg_maxDelay_nonpos hτC)
    (hφp.congr fun _ ht ↦ stepPop_of_nonpos U τC τD φx φp x p ht.2)
    (fun _ ht ↦ (hasDerivWithinAt_stepPop U τC τD φx φp hx hp ht).continuousWithinAt)

/-- Positivity of `stepPop` on $[0, \infty)$ and $[0, 1] \times [0, \infty)$-invariance of
`(stepFreq, stepPop)` on $[-\tau_M, \infty)$ when $U$ has nonnegative entries and the initial and
previous-step profiles take values in $[0, 1] \times [0, \infty)$ with $\varphi_p(0) > 0$. -/
theorem stepFreq_mem_Icc_and_stepPop_nonneg
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 ≤ τC) {φx φp x p : ℝ → ℝ}
    (hφx : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0)
    (hx : ∀ s ≥ -maxDelay τC τD, x s ∈ Set.Icc 0 1)
    (hp : ∀ s ≥ -maxDelay τC τD, 0 ≤ p s) :
    (∀ t ≥ 0, 0 < stepPop U τC τD φx φp x p t) ∧
      (∀ t ≥ -maxDelay τC τD,
        stepFreq U τC τD φx φp x p t ∈ Set.Icc 0 1 ∧ 0 ≤ stepPop U τC τD φx φp x p t) := by
  have hpos : ∀ t ≥ 0, 0 < stepPop U τC τD φx φp x p t := fun t ht ↦
    lt_of_lt_of_le (mul_pos (Real.exp_pos (-t)) hφp0)
      (exp_neg_mul_le_stepPop hU τC τD φx φp hx hp ht)
  refine ⟨hpos, fun t ht ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [stepFreq_of_nonpos U τC τD φx φp x p ht0, stepPop_of_nonpos U τC τD φx φp x p ht0]
    exact ⟨hφx t ⟨ht, ht0⟩, hφp t ⟨ht, ht0⟩⟩
  · have ht_nonneg : 0 ≤ t := le_of_lt ht0
    have hφx0 : φx 0 ∈ Set.Icc 0 1 := hφx 0 (zero_mem_Icc_neg_maxDelay hτC)
    have hC_nonneg : 0 ≤ stepPopC U τC φx φp x p t :=
      le_trans (mul_nonneg (Real.exp_nonneg (-t)) (mul_nonneg hφx0.1 (le_of_lt hφp0)))
        (exp_neg_mul_le_stepPopC hU τC τD φx φp hx hp ht_nonneg)
    have hD_nonneg : 0 ≤ stepPopD U τD φx φp x p t :=
      le_trans (mul_nonneg (Real.exp_nonneg (-t))
        (mul_nonneg (sub_nonneg.mpr hφx0.2) (le_of_lt hφp0)))
        (exp_neg_mul_le_stepPopD hU τC τD φx φp hx hp ht_nonneg)
    have hP_pos : 0 < stepPop U τC τD φx φp x p t := hpos t ht_nonneg
    rw [stepFreq_of_nonneg U τC τD (ne_of_gt hφp0) x p ht_nonneg]
    refine ⟨⟨div_nonneg hC_nonneg (le_of_lt hP_pos), (div_le_one hP_pos).mpr ?_⟩,
      le_of_lt hP_pos⟩
    rw [stepPop_def]; linarith

/-- Continuity of `stepFreq` on $[-\tau_M, \infty)$ when $U$ is nonnegative, $\tau_C \ge 0$,
$\varphi_x$ is continuous on $[-\tau_M, 0]$, $\varphi_p(0) > 0$, and $x, p$ are continuous and
take values in $[0, 1] \times [0, \infty)$ on $[-\tau_M, \infty)$. -/
theorem continuousOn_stepFreq
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 ≤ τC) {φx φp x p : ℝ → ℝ}
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0)) (hφp0 : 0 < φp 0)
    (hx_cont : ContinuousOn x (Set.Ici (-maxDelay τC τD)))
    (hp_cont : ContinuousOn p (Set.Ici (-maxDelay τC τD)))
    (hx_mem : ∀ s ≥ -maxDelay τC τD, x s ∈ Set.Icc 0 1)
    (hp_nonneg : ∀ s ≥ -maxDelay τC τD, 0 ≤ p s) :
    ContinuousOn (stepFreq U τC τD φx φp x p) (Set.Ici (-maxDelay τC τD)) := by
  apply continuousOn_Ici_of_Icc_of_Ici (neg_maxDelay_nonpos hτC)
    (hφx_cont.congr fun _ ht ↦ stepFreq_of_nonpos U τC τD φx φp x p ht.2)
  intro t ht
  have hP_pos : 0 < stepPop U τC τD φx φp x p t :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos (-t)) hφp0)
      (exp_neg_mul_le_stepPop hU τC τD φx φp hx_mem hp_nonneg ht)
  exact (hasDerivWithinAt_stepFreq U τC τD (ne_of_gt hφp0) hx_cont hp_cont ht
    (ne_of_gt hP_pos)).continuousWithinAt

/-- Step advancement of congruence: if $(x_1, p_1)$ and $(x_2, p_2)$ agree on $(-\infty, T]$, then
their images under `stepPopC`, `stepPopD`, `stepPop`, and `stepFreq` agree on
$(-\infty, T + \min(\tau_C, \tau_D)]$. -/
theorem stepFreq_stepPop_congr_of_le
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) {x₁ p₁ x₂ p₂ : ℝ → ℝ} {T : ℝ}
    (hEq : ∀ s ≤ T, x₁ s = x₂ s ∧ p₁ s = p₂ s) {t : ℝ} (ht : t ≤ T + minDelay τC τD) :
    stepPopC U τC φx φp x₁ p₁ t = stepPopC U τC φx φp x₂ p₂ t ∧
      stepPopD U τD φx φp x₁ p₁ t = stepPopD U τD φx φp x₂ p₂ t ∧
      stepPop U τC τD φx φp x₁ p₁ t = stepPop U τC τD φx φp x₂ p₂ t ∧
      stepFreq U τC τD φx φp x₁ p₁ t = stepFreq U τC τD φx φp x₂ p₂ t := by
  have hC : stepPopC U τC φx φp x₁ p₁ t = stepPopC U τC φx φp x₂ p₂ t := by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [stepPopC_of_nonpos U τC φx φp x₁ p₁ ht0, stepPopC_of_nonpos U τC φx φp x₂ p₂ ht0]
    · have ht_nonneg : 0 ≤ t := le_of_lt ht0
      rw [stepPopC_of_nonneg U τC φx φp x₁ p₁ ht_nonneg,
        stepPopC_of_nonneg U τC φx φp x₂ p₂ ht_nonneg]
      congr 2; apply intervalIntegral.integral_congr; intro s hs
      rw [Set.uIcc_of_le ht_nonneg] at hs
      have hsC : s - τC ≤ T := by linarith [hs.2, minDelay_le_left τC τD]
      dsimp only; rw [birthC_def, birthC_def, (hEq (s - τC) hsC).1, (hEq (s - τC) hsC).2]
  have hD : stepPopD U τD φx φp x₁ p₁ t = stepPopD U τD φx φp x₂ p₂ t := by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [stepPopD_of_nonpos U τD φx φp x₁ p₁ ht0, stepPopD_of_nonpos U τD φx φp x₂ p₂ ht0]
    · have ht_nonneg : 0 ≤ t := le_of_lt ht0
      rw [stepPopD_of_nonneg U τD φx φp x₁ p₁ ht_nonneg,
        stepPopD_of_nonneg U τD φx φp x₂ p₂ ht_nonneg]
      congr 2; apply intervalIntegral.integral_congr; intro s hs
      rw [Set.uIcc_of_le ht_nonneg] at hs
      have hsD : s - τD ≤ T := by linarith [hs.2, minDelay_le_right τC τD]
      dsimp only; rw [birthD_def, birthD_def, (hEq (s - τD) hsD).1, (hEq (s - τD) hsD).2]
  have hP : stepPop U τC τD φx φp x₁ p₁ t = stepPop U τC τD φx φp x₂ p₂ t := by
    rw [stepPop_def, stepPop_def, hC, hD]
  have hX : stepFreq U τC τD φx φp x₁ p₁ t = stepFreq U τC τD φx φp x₂ p₂ t := by
    rw [stepFreq_def, stepFreq_def, hC, hP]
  exact ⟨hC, hD, hP, hX⟩

/-! ### 4. Inductive step approximations, global solution construction, and Proposition 1 -/

/-- Inductive sequence of method-of-steps approximations $(x_n, p_n)$ on $\mathbb{R}$, initialized
by extending $(\varphi_x, \varphi_p)$ constantly by $(\varphi_x(0), \varphi_p(0))$ on
$(0, \infty)$ and iterated via `(stepFreq, stepPop)`. -/
def iterStepPair
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun t ↦ if t ≤ 0 then φx t else φx 0, fun t ↦ if t ≤ 0 then φp t else φp 0)
  | n + 1 =>
    let xp := iterStepPair U τC τD φx φp n
    (stepFreq U τC τD φx φp xp.1 xp.2, stepPop U τC τD φx φp xp.1 xp.2)

/-- $n$-th method-of-steps approximation $x_n(t)$ to the strategy frequency trajectory. -/
def iterStepFreq (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (iterStepPair U τC τD φx φp n).1

/-- $n$-th method-of-steps approximation $p_n(t)$ to the total population trajectory. -/
def iterStepPop (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (iterStepPair U τC τD φx φp n).2

/-- Definitional unfolding of `iterStepFreq`. -/
theorem iterStepFreq_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (n : ℕ) :
    iterStepFreq U τC τD φx φp n = (iterStepPair U τC τD φx φp n).1 := by rfl

/-- Definitional unfolding of `iterStepPop`. -/
theorem iterStepPop_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (n : ℕ) :
    iterStepPop U τC τD φx φp n = (iterStepPair U τC τD φx φp n).2 := by rfl

/-- Base case evaluation of `iterStepFreq` at $n = 0$. -/
@[simp, grind =]
theorem iterStepFreq_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (t : ℝ) :
    iterStepFreq U τC τD φx φp 0 t = if t ≤ 0 then φx t else φx 0 := by rfl

/-- Base case evaluation of `iterStepPop` at $n = 0$. -/
@[simp, grind =]
theorem iterStepPop_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (t : ℝ) :
    iterStepPop U τC τD φx φp 0 t = if t ≤ 0 then φp t else φp 0 := by rfl

/-- Inductive step equation for `iterStepFreq`. -/
@[simp, grind =]
theorem iterStepFreq_succ
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (n : ℕ) :
    iterStepFreq U τC τD φx φp (n + 1) =
      stepFreq U τC τD φx φp
        (iterStepFreq U τC τD φx φp n) (iterStepPop U τC τD φx φp n) := by rfl

/-- Inductive step equation for `iterStepPop`. -/
@[simp, grind =]
theorem iterStepPop_succ
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (n : ℕ) :
    iterStepPop U τC τD φx φp (n + 1) =
      stepPop U τC τD φx φp
        (iterStepFreq U τC τD φx φp n) (iterStepPop U τC τD φx φp n) := by rfl

/-- For $t \le 0$, every step iterate $(x_n(t), p_n(t))$ agrees with the initial history
$(\varphi_x(t), \varphi_p(t))$. -/
theorem iterStepFreq_iterStepPop_of_nonpos
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    iterStepFreq U τC τD φx φp n t = φx t ∧ iterStepPop U τC τD φx φp n t = φp t := by
  cases n with
  | zero => simp [ht]
  | succ n =>
    exact ⟨stepFreq_of_nonpos U τC τD φx φp _ _ ht, stepPop_of_nonpos U τC τD φx φp _ _ ht⟩

/-- Consecutive step iterates $(x_{n+1}, p_{n+1})$ and $(x_n, p_n)$ coincide on
$(-\infty, n \min(\tau_C, \tau_D)]$. -/
theorem iterStepFreq_iterStepPop_succ_eq_of_le
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (n : ℕ)
    {t : ℝ} (ht : t ≤ n * minDelay τC τD) :
    iterStepFreq U τC τD φx φp (n + 1) t = iterStepFreq U τC τD φx φp n t ∧
      iterStepPop U τC τD φx φp (n + 1) t = iterStepPop U τC τD φx φp n t := by
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at ht
    have h1 := iterStepFreq_iterStepPop_of_nonpos U τC τD φx φp 1 ht
    have h0 := iterStepFreq_iterStepPop_of_nonpos U τC τD φx φp 0 ht
    exact ⟨h1.1.trans h0.1.symm, h1.2.trans h0.2.symm⟩
  | succ n ih =>
    have hcongr := stepFreq_stepPop_congr_of_le U τC τD φx φp
      (T := n * minDelay τC τD) (fun s hs ↦ ih hs) (t := t) (by push_cast at ht; linarith)
    exact ⟨hcongr.2.2.2, hcongr.2.2.1⟩

/-- Step stabilization: if $\tau_C \ge 0$, $\tau_D \ge 0$, $n \le m$, and
$t \le n \min(\tau_C, \tau_D)$, then $(x_m(t), p_m(t)) = (x_n(t), p_n(t))$. -/
theorem iterStepFreq_iterStepPop_eq_of_le
    (U : Matrix (Fin 2) (Fin 2) ℝ) {τC τD : ℝ} (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (φx φp : ℝ → ℝ)
    {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : t ≤ n * minDelay τC τD) :
    iterStepFreq U τC τD φx φp m t = iterStepFreq U τC τD φx φp n t ∧
      iterStepPop U τC τD φx φp m t = iterStepPop U τC τD φx φp n t := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hnk ih =>
    have htk : t ≤ k * minDelay τC τD :=
      le_trans ht (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk) (minDelay_nonneg hτC hτD))
    have hstep := iterStepFreq_iterStepPop_succ_eq_of_le U τC τD φx φp k htk
    exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩

/-- Continuity and nonnegativity invariants of the $n$-th step approximation $(x_n, p_n)$ on
$[-\tau_M, \infty)$. -/
theorem iterStepFreq_iterStepPop_continuousOn_and_bounds
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 ≤ τC) {φx φp : ℝ → ℝ}
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0))
    (hφp_cont : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hφx_mem : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp_nonneg : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0) (n : ℕ) :
    ContinuousOn (iterStepFreq U τC τD φx φp n) (Set.Ici (-maxDelay τC τD)) ∧
      ContinuousOn (iterStepPop U τC τD φx φp n) (Set.Ici (-maxDelay τC τD)) ∧
      (∀ t ≥ -maxDelay τC τD,
        iterStepFreq U τC τD φx φp n t ∈ Set.Icc 0 1 ∧ 0 ≤ iterStepPop U τC τD φx φp n t) := by
  have hM := neg_maxDelay_nonpos (τD := τD) hτC
  have h0_mem := zero_mem_Icc_neg_maxDelay (τD := τD) hτC
  induction n with
  | zero =>
    refine ⟨continuousOn_Ici_of_Icc_of_Ici hM (hφx_cont.congr fun t ht ↦ by simp [ht.2])
      ((continuousOn_const (c := φx 0)).congr fun t (ht : 0 ≤ t) ↦ by
        rcases eq_or_lt_of_le ht with rfl | ht_pos <;> simp [not_le.mpr, *]),
      continuousOn_Ici_of_Icc_of_Ici hM (hφp_cont.congr fun t ht ↦ by simp [ht.2])
        ((continuousOn_const (c := φp 0)).congr fun t (ht : 0 ≤ t) ↦ by
          rcases eq_or_lt_of_le ht with rfl | ht_pos <;> simp [not_le.mpr, *]), fun t ht ↦ ?_⟩
    rcases le_or_gt t 0 with ht0 | ht0
    · simp only [iterStepFreq_zero, iterStepPop_zero, ht0, ↓reduceIte]
      exact ⟨hφx_mem t ⟨ht, ht0⟩, hφp_nonneg t ⟨ht, ht0⟩⟩
    · simp only [iterStepFreq_zero, iterStepPop_zero, not_le.mpr ht0, ↓reduceIte]
      exact ⟨hφx_mem 0 h0_mem, hφp_nonneg 0 h0_mem⟩
  | succ n ih =>
    rcases ih with ⟨hx_cont, hp_cont, hbounds⟩
    have hstep_bounds := stepFreq_mem_Icc_and_stepPop_nonneg hU hτC hφx_mem hφp_nonneg hφp0
      (fun s hs ↦ (hbounds s hs).1) (fun s hs ↦ (hbounds s hs).2)
    exact ⟨continuousOn_stepFreq hU hτC hφx_cont hφp0 hx_cont hp_cont
        (fun s hs ↦ (hbounds s hs).1) (fun s hs ↦ (hbounds s hs).2),
      continuousOn_stepPop U hτC φx hφp_cont hx_cont hp_cont, hstep_bounds.2⟩

/-- Step index $N(t) = \lfloor t / \min(\tau_C, \tau_D) \rfloor_+ + 1$ such that
$t < N(t) \min(\tau_C, \tau_D)$ for all $t \in \mathbb{R}$. -/
def stepIndex (τC τD t : ℝ) : ℕ := Nat.floor (t / minDelay τC τD) + 1

/-- Definitional unfolding of `stepIndex`. -/
theorem stepIndex_def (τC τD t : ℝ) :
    stepIndex τC τD t = Nat.floor (t / minDelay τC τD) + 1 := by rfl

/-- For $\tau_C > 0$ and $\tau_D > 0$, any time $t \in \mathbb{R}$ lies strictly below
`stepIndex τC τD t * minDelay τC τD`. -/
theorem lt_stepIndex_mul_minDelay {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD) (t : ℝ) :
    t < (stepIndex τC τD t : ℝ) * minDelay τC τD := by
  rw [stepIndex_def, Nat.cast_add, Nat.cast_one]
  exact (div_lt_iff₀ (minDelay_pos hτC hτD)).mp (Nat.lt_floor_add_one (t / minDelay τC τD))

/-- Global strategy frequency trajectory $x(t)$ constructed by the method of steps. -/
def globalFreq (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (t : ℝ) : ℝ :=
  iterStepFreq U τC τD φx φp (stepIndex τC τD t) t

/-- Global total population trajectory $p(t)$ constructed by the method of steps. -/
def globalPop (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (t : ℝ) : ℝ :=
  iterStepPop U τC τD φx φp (stepIndex τC τD t) t

/-- Definitional unfolding of `globalFreq`. -/
theorem globalFreq_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (t : ℝ) :
    globalFreq U τC τD φx φp t = iterStepFreq U τC τD φx φp (stepIndex τC τD t) t := by rfl

/-- Definitional unfolding of `globalPop`. -/
theorem globalPop_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp : ℝ → ℝ) (t : ℝ) :
    globalPop U τC τD φx φp t = iterStepPop U τC τD φx φp (stepIndex τC τD t) t := by rfl

/-- For any $n \in \mathbb{N}$ and any $t \le n \min(\tau_C, \tau_D)$, the global trajectories
`globalFreq` and `globalPop` coincide with the $n$-th step approximations `iterStepFreq` and
`iterStepPop`. -/
theorem globalFreq_globalPop_eq_iterStep
    (U : Matrix (Fin 2) (Fin 2) ℝ) {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD) (φx φp : ℝ → ℝ)
    (n : ℕ) {t : ℝ} (ht : t ≤ n * minDelay τC τD) :
    globalFreq U τC τD φx φp t = iterStepFreq U τC τD φx φp n t ∧
      globalPop U τC τD φx φp t = iterStepPop U τC τD φx φp n t := by
  set k := stepIndex τC τD t
  have htk : t ≤ k * minDelay τC τD := le_of_lt (lt_stepIndex_mul_minDelay hτC hτD t)
  have h1 := iterStepFreq_iterStepPop_eq_of_le U (le_of_lt hτC) (le_of_lt hτD) φx φp
    (le_max_left k n) htk
  have h2 := iterStepFreq_iterStepPop_eq_of_le U (le_of_lt hτC) (le_of_lt hτD) φx φp
    (le_max_right k n) ht
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- For $t \le 0$, `globalFreq` and `globalPop` agree with the initial history functions
$(\varphi_x, \varphi_p)$. -/
theorem globalFreq_globalPop_of_nonpos
    (U : Matrix (Fin 2) (Fin 2) ℝ) {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD)
    (φx φp : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    globalFreq U τC τD φx φp t = φx t ∧ globalPop U τC τD φx φp t = φp t := by
  have h0 := globalFreq_globalPop_eq_iterStep U hτC hτD φx φp 0 (t := t) (by simpa using ht)
  have hiter0 := iterStepFreq_iterStepPop_of_nonpos U τC τD φx φp 0 ht
  exact ⟨h0.1.trans hiter0.1, h0.2.trans hiter0.2⟩

/-- Fixed-point property of `(globalFreq, globalPop)` under the variation-of-constants step
operators `(stepFreq, stepPop)`. -/
theorem stepFreq_stepPop_globalFreq_globalPop
    (U : Matrix (Fin 2) (Fin 2) ℝ) {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD)
    (φx φp : ℝ → ℝ) (t : ℝ) :
    stepFreq U τC τD φx φp (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) t =
        globalFreq U τC τD φx φp t ∧
      stepPop U τC τD φx φp (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) t =
        globalPop U τC τD φx φp t := by
  set n := stepIndex τC τD t
  have htn : t ≤ n * minDelay τC τD := le_of_lt (lt_stepIndex_mul_minDelay hτC hτD t)
  have hδ : 0 ≤ minDelay τC τD := minDelay_nonneg (le_of_lt hτC) (le_of_lt hτD)
  have hcongr := stepFreq_stepPop_congr_of_le U τC τD φx φp (T := n * minDelay τC τD)
    (fun s hs ↦ globalFreq_globalPop_eq_iterStep U hτC hτD φx φp n hs) (t := t) (by linarith)
  have hsucc := globalFreq_globalPop_eq_iterStep U hτC hτD φx φp (n + 1)
    (t := t) (by push_cast; linarith)
  exact ⟨hcongr.2.2.2.trans hsucc.1.symm, hcongr.2.2.1.trans hsucc.2.symm⟩

/-- Continuity and nonnegativity of `globalFreq` and `globalPop` on $[-\tau_M, \infty)$, together
with the exponential lower bound $p(t) \ge e^{-t} \varphi_p(0) > 0$ for all $t \ge 0$. -/
theorem globalFreq_globalPop_continuousOn_and_bounds
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD) {φx φp : ℝ → ℝ}
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0))
    (hφp_cont : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hφx_mem : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp_nonneg : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0) :
    ContinuousOn (globalFreq U τC τD φx φp) (Set.Ici (-maxDelay τC τD)) ∧
      ContinuousOn (globalPop U τC τD φx φp) (Set.Ici (-maxDelay τC τD)) ∧
      (∀ t ≥ -maxDelay τC τD,
        globalFreq U τC τD φx φp t ∈ Set.Icc 0 1 ∧ 0 ≤ globalPop U τC τD φx φp t) ∧
      (∀ t ≥ 0, Real.exp (-t) * φp 0 ≤ globalPop U τC τD φx φp t ∧
        0 < globalPop U τC τD φx φp t) := by
  have hbounds : ∀ t ≥ -maxDelay τC τD,
      globalFreq U τC τD φx φp t ∈ Set.Icc 0 1 ∧ 0 ≤ globalPop U τC τD φx φp t := fun t ht ↦
    (iterStepFreq_iterStepPop_continuousOn_and_bounds hU (le_of_lt hτC)
      hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0 (stepIndex τC τD t)).2.2 t ht
  have hx_cont : ContinuousOn (globalFreq U τC τD φx φp) (Set.Ici (-maxDelay τC τD)) := by
    intro t ht
    have htn := lt_stepIndex_mul_minDelay hτC hτD t
    have hiter_cont := (iterStepFreq_iterStepPop_continuousOn_and_bounds hU (le_of_lt hτC)
      hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0 (stepIndex τC τD t)).1 t ht
    refine hiter_cont.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htn)] with s hs
    exact (globalFreq_globalPop_eq_iterStep U hτC hτD φx φp _ (le_of_lt hs)).1
  have hp_cont : ContinuousOn (globalPop U τC τD φx φp) (Set.Ici (-maxDelay τC τD)) := by
    intro t ht
    have htn := lt_stepIndex_mul_minDelay hτC hτD t
    have hiter_cont := (iterStepFreq_iterStepPop_continuousOn_and_bounds hU (le_of_lt hτC)
      hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0 (stepIndex τC τD t)).2.1 t ht
    refine hiter_cont.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htn)] with s hs
    exact (globalFreq_globalPop_eq_iterStep U hτC hτD φx φp _ (le_of_lt hs)).2
  refine ⟨hx_cont, hp_cont, hbounds, fun t ht ↦ ?_⟩
  have hle : Real.exp (-t) * φp 0 ≤ globalPop U τC τD φx φp t := by
    rw [← (stepFreq_stepPop_globalFreq_globalPop U hτC hτD φx φp t).2]
    exact exp_neg_mul_le_stepPop hU τC τD φx φp
      (fun s hs ↦ (hbounds s hs).1) (fun s hs ↦ (hbounds s hs).2) ht
  exact ⟨hle, lt_of_lt_of_le (mul_pos (Real.exp_pos (-t)) hφp0) hle⟩

/-- The method-of-steps trajectories `(globalFreq, globalPop)` form a global solution on
$[0, \infty)$ of the coupled delayed replicator DDE system `IsDelayedReplicatorSol`. -/
theorem isDelayedReplicatorSol_globalFreq_globalPop
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD) {φx φp : ℝ → ℝ}
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0))
    (hφp_cont : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hφx_mem : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp_nonneg : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0) :
    IsDelayedReplicatorSol U τC τD φx φp
      (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) := by
  have hreg := globalFreq_globalPop_continuousOn_and_bounds hU hτC hτD
    hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  have hfp_x :
      stepFreq U τC τD φx φp (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) =
        globalFreq U τC τD φx φp :=
    funext fun t ↦ (stepFreq_stepPop_globalFreq_globalPop U hτC hτD φx φp t).1
  have hfp_p :
      stepPop U τC τD φx φp (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) =
        globalPop U τC τD φx φp :=
    funext fun t ↦ (stepFreq_stepPop_globalFreq_globalPop U hτC hτD φx φp t).2
  rw [isDelayedReplicatorSol_iff]
  refine ⟨fun t ht ↦ (globalFreq_globalPop_of_nonpos U hτC hτD φx φp ht.2).1,
    fun t ht ↦ (globalFreq_globalPop_of_nonpos U hτC hτD φx φp ht.2).2,
    hreg.1, hreg.2.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hpop_ne :
        stepPop U τC τD φx φp (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) t ≠ 0 := by
      rw [hfp_p]; exact ne_of_gt (hreg.2.2.2 t ht).2
    have hderiv := hasDerivWithinAt_stepFreq U τC τD (ne_of_gt hφp0) hreg.1 hreg.2.1 ht hpop_ne
    rw [hfp_x, hfp_p, ← freqRHS_def] at hderiv; exact hderiv
  · have hderiv := hasDerivWithinAt_stepPop U τC τD φx φp hreg.1 hreg.2.1 ht
    rw [hfp_p, ← popRHS_def] at hderiv; exact hderiv

/-- Stepwise identification with `(globalFreq, globalPop)` on $[-\tau_M, n \min(\tau_C, \tau_D)]$:
under the standing hypotheses of Proposition 1, any solution $(x, p)$ of
`IsDelayedReplicatorSol` coincides with `(globalFreq, globalPop)` on
$[-\tau_M, n \min(\tau_C, \tau_D)]$ for all $n \in \mathbb{N}$. -/
theorem IsDelayedReplicatorSol.eqOn_Icc_step_global
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD) {φx φp x p : ℝ → ℝ}
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0))
    (hφp_cont : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hφx_mem : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp_nonneg : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0)
    (h : IsDelayedReplicatorSol U τC τD φx φp x p) (n : ℕ) :
    Set.EqOn x (globalFreq U τC τD φx φp)
        (Set.Icc (-maxDelay τC τD) (n * minDelay τC τD)) ∧
      Set.EqOn p (globalPop U τC τD φx φp)
        (Set.Icc (-maxDelay τC τD) (n * minDelay τC τD)) := by
  have hglob_sol := isDelayedReplicatorSol_globalFreq_globalPop hU hτC hτD
    hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  have hglob_reg := globalFreq_globalPop_continuousOn_and_bounds hU hτC hτD
    hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    have h' := (isDelayedReplicatorSol_iff U τC τD φx φp x p).mp h
    have hg' := (isDelayedReplicatorSol_iff U τC τD φx φp _ _).mp hglob_sol
    exact ⟨fun t ht ↦ (h'.1 ht).trans (hg'.1 ht).symm,
      fun t ht ↦ (h'.2.1 ht).trans (hg'.2.1 ht).symm⟩
  | succ n ih =>
    rcases ih with ⟨ihx, ihp⟩
    have hn_nonneg : 0 ≤ (n : ℝ) * minDelay τC τD :=
      mul_nonneg (Nat.cast_nonneg n) (minDelay_nonneg (le_of_lt hτC) (le_of_lt hτD))
    have hbirthC_eq : ∀ s ∈ Set.Icc (0 : ℝ) ((n + 1 : ℕ) * minDelay τC τD),
        birthC U τC x p s =
          birthC U τC (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) s :=
      fun s hs ↦ by
        have hsC : s - τC ∈ Set.Icc (-maxDelay τC τD) (n * minDelay τC τD) :=
          ⟨sub_mem_Ici_neg_maxDelay_left hs.1,
            by push_cast at hs; linarith [hs.2, minDelay_le_left τC τD]⟩
        rw [birthC_def, birthC_def, ihx hsC, ihp hsC]
    have hbirthD_eq : ∀ s ∈ Set.Icc (0 : ℝ) ((n + 1 : ℕ) * minDelay τC τD),
        birthD U τD x p s =
          birthD U τD (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) s :=
      fun s hs ↦ by
        have hsD : s - τD ∈ Set.Icc (-maxDelay τC τD) (n * minDelay τC τD) :=
          ⟨sub_mem_Ici_neg_maxDelay_right hs.1,
            by push_cast at hs; linarith [hs.2, minDelay_le_right τC τD]⟩
        rw [birthD_def, birthD_def, ihx hsD, ihp hsD]
    have hp_step : ∀ t ∈ Set.Icc (-maxDelay τC τD) ((n + 1 : ℕ) * minDelay τC τD),
        p t = globalPop U τC τD φx φp t := fun t ht ↦ by
      rcases le_or_gt t (n * minDelay τC τD) with htle | htgt
      · exact ihp ⟨ht.1, htle⟩
      · have ht0 : 0 ≤ t := le_trans hn_nonneg (le_of_lt htgt)
        have hint_eq :
            (∫ s in (0 : ℝ)..t,
              Real.exp s * (birthC U τC x p s + birthD U τD x p s)) =
              ∫ s in (0 : ℝ)..t,
                Real.exp s *
                  (birthC U τC (globalFreq U τC τD φx φp)
                      (globalPop U τC τD φx φp) s +
                    birthD U τD (globalFreq U τC τD φx φp)
                      (globalPop U τC τD φx φp) s) := by
          apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le ht0] at hs
          dsimp only
          rw [hbirthC_eq s ⟨hs.1, le_trans hs.2 ht.2⟩,
            hbirthD_eq s ⟨hs.1, le_trans hs.2 ht.2⟩]
        have hexp_eq : Real.exp t * p t = Real.exp t * globalPop U τC τD φx φp t := by
          rw [h.exp_mul_p_eq (le_of_lt hτC) ht0,
            hglob_sol.exp_mul_p_eq (le_of_lt hτC) ht0, hint_eq]
        exact mul_left_cancel₀ (Real.exp_ne_zero t) hexp_eq
    refine ⟨fun t ht ↦ ?_, hp_step⟩
    rcases le_or_gt t (n * minDelay τC τD) with htle | htgt
    · exact ihx ⟨ht.1, htle⟩
    · have ht0 : 0 ≤ t := le_trans hn_nonneg (le_of_lt htgt)
      have hM : -maxDelay τC τD ≤ 0 := neg_maxDelay_nonpos (le_of_lt hτC)
      have hp_pos_Icc : ∀ s ∈ Set.Icc 0 t, p s ≠ 0 := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc (-maxDelay τC τD) ((n + 1 : ℕ) * minDelay τC τD) :=
          ⟨le_trans hM hs.1, le_trans hs.2 ht.2⟩
        rw [hp_step s hs_mem]
        exact ne_of_gt (hglob_reg.2.2.2 s hs.1).2
      have hpg_pos_Icc : ∀ s ∈ Set.Icc 0 t, globalPop U τC τD φx φp s ≠ 0 :=
        fun s hs ↦ ne_of_gt (hglob_reg.2.2.2 s hs.1).2
      have hint_eq :
          (∫ s in (0 : ℝ)..t, Real.exp s * birthC U τC x p s) =
            ∫ s in (0 : ℝ)..t,
              Real.exp s *
                birthC U τC (globalFreq U τC τD φx φp) (globalPop U τC τD φx φp) s := by
        apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le ht0] at hs
        dsimp only; rw [hbirthC_eq s ⟨hs.1, le_trans hs.2 ht.2⟩]
      have hexp_eq :
          Real.exp t * (x t * p t) =
            Real.exp t * (globalFreq U τC τD φx φp t * globalPop U τC τD φx φp t) := by
        rw [exp_mul_C_eq_on h (le_of_lt hτC) ht0 hp_pos_Icc,
          exp_mul_C_eq_on hglob_sol (le_of_lt hτC) ht0 hpg_pos_Icc, hint_eq]
      have hmul_eq :
          x t * p t = globalFreq U τC τD φx φp t * globalPop U τC τD φx φp t :=
        mul_left_cancel₀ (Real.exp_ne_zero t) hexp_eq
      rw [hp_step t ht] at hmul_eq
      exact mul_right_cancel₀ (ne_of_gt (hglob_reg.2.2.2 t ht0).2) hmul_eq

/-- Global identification with `(globalFreq, globalPop)` on $[-\tau_M, \infty)$: under the
standing hypotheses of Proposition 1, any solution $(x, p)$ of `IsDelayedReplicatorSol` coincides
with `(globalFreq, globalPop)` on all of $[-\tau_M, \infty)$. -/
theorem IsDelayedReplicatorSol.eq_globalFreq_globalPop
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD) {φx φp x p : ℝ → ℝ}
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0))
    (hφp_cont : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hφx_mem : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp_nonneg : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0)
    (h : IsDelayedReplicatorSol U τC τD φx φp x p) :
    Set.EqOn x (globalFreq U τC τD φx φp) (Set.Ici (-maxDelay τC τD)) ∧
      Set.EqOn p (globalPop U τC τD φx φp) (Set.Ici (-maxDelay τC τD)) := by
  have hδ : 0 < minDelay τC τD := minDelay_pos hτC hτD
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge (t / minDelay τC τD)
    exact (h.eqOn_Icc_step_global hU hτC hτD hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0 n).1
      ⟨ht, (div_le_iff₀ hδ).mp hn⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge (t / minDelay τC τD)
    exact (h.eqOn_Icc_step_global hU hτC hτD hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0 n).2
      ⟨ht, (div_le_iff₀ hδ).mp hn⟩

/-- Global uniqueness on $[-\tau_M, \infty)$: under the standing hypotheses of Proposition 1, any
two solutions $(x_1, p_1)$ and $(x_2, p_2)$ of `IsDelayedReplicatorSol` coincide on all of
$[-\tau_M, \infty)$. -/
theorem IsDelayedReplicatorSol.unique_on_Ici
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD) {φx φp x₁ p₁ x₂ p₂ : ℝ → ℝ}
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0))
    (hφp_cont : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hφx_mem : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp_nonneg : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0)
    (h₁ : IsDelayedReplicatorSol U τC τD φx φp x₁ p₁)
    (h₂ : IsDelayedReplicatorSol U τC τD φx φp x₂ p₂) :
    Set.EqOn x₁ x₂ (Set.Ici (-maxDelay τC τD)) ∧
      Set.EqOn p₁ p₂ (Set.Ici (-maxDelay τC τD)) := by
  have heq₁ :=
    h₁.eq_globalFreq_globalPop hU hτC hτD hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  have heq₂ :=
    h₂.eq_globalFreq_globalPop hU hτC hτD hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  exact ⟨fun t ht ↦ (heq₁.1 ht).trans (heq₂.1 ht).symm,
    fun t ht ↦ (heq₁.2 ht).trans (heq₂.2 ht).symm⟩

/-- Under the standing hypotheses of Proposition 1 ($U$ has nonnegative entries, $\tau_C > 0$,
$\tau_D > 0$, and $\varphi_x, \varphi_p$ are continuous on $[-\tau_M, 0]$ with
$\varphi_x(t) \in [0, 1]$, $\varphi_p(t) \ge 0$, and $\varphi_p(0) > 0$), any solution $(x, p)$ of
`IsDelayedReplicatorSol` satisfies $x(t) \in [0, 1]$ and $p(t) \ge e^{-t} \varphi_p(0) > 0$ for
all $t \ge 0$. -/
theorem IsDelayedReplicatorSol.mem_Icc_and_pos
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 < τD)
    {φx φp x p : ℝ → ℝ}
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0))
    (hφp_cont : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hφx_mem : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp_nonneg : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0)
    (hsol : IsDelayedReplicatorSol U τC τD φx φp x p) :
    ∀ t ≥ 0, x t ∈ Set.Icc 0 1 ∧ Real.exp (-t) * φp 0 ≤ p t ∧ 0 < p t := by
  have hglob_reg := globalFreq_globalPop_continuousOn_and_bounds hU hτC hτD
    hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  have heq :=
    hsol.eq_globalFreq_globalPop hU hτC hτD hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  intro t ht
  have htM : t ∈ Set.Ici (-maxDelay τC τD) := le_trans (neg_maxDelay_nonpos (le_of_lt hτC)) ht
  rw [heq.1 htM, heq.2 htM]
  exact ⟨(hglob_reg.2.2.1 t htM).1, hglob_reg.2.2.2 t ht⟩

/-- Global existence, nonnegativity, and uniqueness of solutions to the delayed replicator system:
if $U$ has nonnegative entries, $\tau_C > 0$, $\tau_D > 0$, and the initial functions
$\varphi_x, \varphi_p$ are continuous on $[-\tau_M, 0]$ with $\varphi_x(t) \in [0, 1]$,
$\varphi_p(t) \ge 0$ on $[-\tau_M, 0]$, and $\varphi_p(0) > 0$, then there exists a unique global
solution $(x, p)$ of `IsDelayedReplicatorSol` on $[-\tau_M, \infty)$, and this solution satisfies
$x(t) \in [0, 1]$ and $p(t) > 0$ for all $t \ge 0$. -/
theorem exists_unique_isDelayedReplicatorSol
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp : ℝ → ℝ}
    (hU : IsNonnegPayoffMatrix U) (hτC : 0 < τC) (hτD : 0 < τD)
    (hφx_cont : ContinuousOn φx (Set.Icc (-maxDelay τC τD) 0))
    (hφp_cont : ContinuousOn φp (Set.Icc (-maxDelay τC τD) 0))
    (hφx_mem : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, φx t ∈ Set.Icc 0 1)
    (hφp_nonneg : ∀ t ∈ Set.Icc (-maxDelay τC τD) 0, 0 ≤ φp t) (hφp0 : 0 < φp 0) :
    ∃ x p : ℝ → ℝ,
      IsDelayedReplicatorSol U τC τD φx φp x p ∧
      (∀ t ≥ 0, x t ∈ Set.Icc 0 1 ∧ 0 < p t) ∧
      ∀ x' p' : ℝ → ℝ,
        IsDelayedReplicatorSol U τC τD φx φp x' p' →
        Set.EqOn x' x (Set.Ici (-maxDelay τC τD)) ∧
          Set.EqOn p' p (Set.Ici (-maxDelay τC τD)) := by
  have hsol := isDelayedReplicatorSol_globalFreq_globalPop hU hτC hτD
    hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  have hreg := globalFreq_globalPop_continuousOn_and_bounds hU hτC hτD
    hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0
  have hM := neg_maxDelay_nonpos (τD := τD) (le_of_lt hτC)
  refine ⟨globalFreq U τC τD φx φp, globalPop U τC τD φx φp, hsol,
    fun t ht ↦ ⟨(hreg.2.2.1 t (le_trans hM ht)).1, (hreg.2.2.2 t ht).2⟩,
    fun x' p' hsol' ↦
      hsol'.eq_globalFreq_globalPop hU hτC hτD hφx_cont hφp_cont hφx_mem hφp_nonneg hφp0⟩

/-! ### 5. Canonical equal-delay DDE bridge (`ODE.IsDelayDiffSolOn`) -/

/-- Vector field on `Fin 2 → ℝ` (index `0` for $p_C$, index `1` for $p_D$) representing the
component subpopulation delay differential equation system when $\tau_C = \tau_D = \tau$. -/
def componentDelayRHS (U : Matrix (Fin 2) (Fin 2) ℝ) (y z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ -y i +
    (if i = 0 then z 0 * payoffC U (z 0 / (z 0 + z 1))
     else z 1 * payoffD U (z 0 / (z 0 + z 1)))

/-- Definitional unfolding of `componentDelayRHS`. -/
theorem componentDelayRHS_def (U : Matrix (Fin 2) (Fin 2) ℝ) (y z : Fin 2 → ℝ) :
    componentDelayRHS U y z = fun i ↦
      -y i +
        (if i = 0 then z 0 * payoffC U (z 0 / (z 0 + z 1))
         else z 1 * payoffD U (z 0 / (z 0 + z 1))) := by rfl

/-- Coordinate `0` ($C$-subpopulation) of `componentDelayRHS`. -/
@[simp, grind =]
theorem componentDelayRHS_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (y z : Fin 2 → ℝ) :
    componentDelayRHS U y z 0 = -y 0 + z 0 * payoffC U (z 0 / (z 0 + z 1)) := by rfl

/-- Coordinate `1` ($D$-subpopulation) of `componentDelayRHS`. -/
@[simp, grind =]
theorem componentDelayRHS_one (U : Matrix (Fin 2) (Fin 2) ℝ) (y z : Fin 2 → ℝ) :
    componentDelayRHS U y z 1 = -y 1 + z 1 * payoffD U (z 0 / (z 0 + z 1)) := by rfl

/-- Bidirectional bridge between `IsComponentPopSol U τ τ φC φD pC pD` and the canonical
constant-delay predicate `ODE.IsDelayDiffSolOn (componentDelayRHS U) τ` on `Fin 2 → ℝ`,
together with nonvanishing total population on $[0, \infty)$. -/
theorem isComponentPopSol_iff_isDelayDiffSolOn
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ) (φC φD pC pD : ℝ → ℝ) :
    IsComponentPopSol U τ τ φC φD pC pD ↔
      ODE.IsDelayDiffSolOn (componentDelayRHS U) τ
        (fun t i ↦ if i = 0 then φC t else φD t)
        (fun t i ↦ if i = 0 then pC t else pD t) ∧
      (∀ t ≥ 0, pC t + pD t ≠ 0) := by
  rw [isComponentPopSol_iff, ODE.isDelayDiffSolOn_iff, maxDelay_def, max_self]
  have hhist :
      (∀ s ∈ Set.Icc (-τ) 0,
        (fun t (i : Fin 2) ↦ if i = 0 then pC t else pD t) s =
          (fun t (i : Fin 2) ↦ if i = 0 then φC t else φD t) s) ↔
      Set.EqOn pC φC (Set.Icc (-τ) 0) ∧ Set.EqOn pD φD (Set.Icc (-τ) 0) := by
    constructor
    · intro h
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · simpa using congrFun (h s hs) 0
      · simpa using congrFun (h s hs) 1
    · rintro ⟨hC, hD⟩ s hs
      ext i; fin_cases i
      · exact hC hs
      · exact hD hs
  have hcont :
      ContinuousOn (fun t (i : Fin 2) ↦ if i = 0 then pC t else pD t) (Set.Ici (-τ)) ↔
        ContinuousOn pC (Set.Ici (-τ)) ∧ ContinuousOn pD (Set.Ici (-τ)) := by
    rw [continuousOn_pi, Fin.forall_fin_two]
    simp
  have hderiv :
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun t (i : Fin 2) ↦ if i = 0 then pC t else pD t)
          (componentDelayRHS U (fun i ↦ if i = 0 then pC t else pD t)
            (fun i ↦ if i = 0 then pC (t - τ) else pD (t - τ)))
          (Set.Ici 0) t) ↔
      (∀ t ≥ 0, HasDerivWithinAt pC
        (-pC t + pC (t - τ) * payoffC U (pC (t - τ) / (pC (t - τ) + pD (t - τ))))
        (Set.Ici 0) t) ∧
      (∀ t ≥ 0, HasDerivWithinAt pD
        (-pD t + pD (t - τ) * payoffD U (pC (t - τ) / (pC (t - τ) + pD (t - τ))))
        (Set.Ici 0) t) := by
    simp only [Set.mem_Ici, hasDerivWithinAt_pi, Fin.forall_fin_two, componentDelayRHS_zero,
      componentDelayRHS_one]
    constructor
    · intro h
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · simpa using (h t ht).1
      · simpa using (h t ht).2
    · rintro ⟨hC, hD⟩ t ht
      refine ⟨?_, ?_⟩
      · simpa using hC t ht
      · simpa using hD t ht
  rw [hhist, hcont, hderiv]
  tauto

/-- Projection from `IsComponentPopSol` for equal delays $\tau_C = \tau_D = \tau$ to
`ODE.IsDelayDiffSolOn (componentDelayRHS U) τ`. -/
theorem IsComponentPopSol.isDelayDiffSolOn
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ} {φC φD pC pD : ℝ → ℝ}
    (h : IsComponentPopSol U τ τ φC φD pC pD) :
    ODE.IsDelayDiffSolOn (componentDelayRHS U) τ
      (fun t i ↦ if i = 0 then φC t else φD t)
      (fun t i ↦ if i = 0 then pC t else pD t) :=
  ((isComponentPopSol_iff_isDelayDiffSolOn U τ φC φD pC pD).mp h).1

/-- Extract `IsComponentPopSol` from an `ODE.IsDelayDiffSolOn (componentDelayRHS U) τ` solution
`q : ℝ → Fin 2 → ℝ` with nonvanishing total population on $[0, \infty)$. -/
theorem isComponentPopSol_of_isDelayDiffSolOn
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ} {φ q : ℝ → Fin 2 → ℝ}
    (hq : ODE.IsDelayDiffSolOn (componentDelayRHS U) τ φ q)
    (hq_ne : ∀ t ≥ 0, q t 0 + q t 1 ≠ 0) :
    IsComponentPopSol U τ τ
      (fun t ↦ φ t 0) (fun t ↦ φ t 1) (fun t ↦ q t 0) (fun t ↦ q t 1) := by
  have hφ : (fun t i ↦ if i = 0 then φ t 0 else φ t 1) = φ := by
    ext t i; fin_cases i <;> rfl
  have hq' : (fun t i ↦ if i = 0 then q t 0 else q t 1) = q := by
    ext t i; fin_cases i <;> rfl
  refine (isComponentPopSol_iff_isDelayDiffSolOn U τ
    (fun t ↦ φ t 0) (fun t ↦ φ t 1) (fun t ↦ q t 0) (fun t ↦ q t 1)).mpr ⟨?_, hq_ne⟩
  rwa [hφ, hq']

/-- Forward bridge from a solution $(x, p)$ of `IsDelayedReplicatorSol` with equal delays
$\tau_C = \tau_D = \tau \ge 0$ and $p(s) \neq 0$ on $[-\tau, \infty)$ to the canonical DDE
predicate `ODE.IsDelayDiffSolOn (componentDelayRHS U) τ`. -/
theorem IsDelayedReplicatorSol.isDelayDiffSolOn
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τ τ φx φp x p)
    (hτ : 0 ≤ τ) (hp : ∀ s ≥ -τ, p s ≠ 0) :
    ODE.IsDelayDiffSolOn (componentDelayRHS U) τ
      (fun t i ↦ if i = 0 then φx t * φp t else (1 - φx t) * φp t)
      (fun t i ↦ if i = 0 then x t * p t else (1 - x t) * p t) :=
  (h.isComponentPopSol hτ fun s hs ↦ by
    rw [maxDelay_def, max_self] at hs; exact hp s hs).isDelayDiffSolOn

/-- Converse bridge from `ODE.IsDelayDiffSolOn (componentDelayRHS U) τ` with $\tau \ge 0$ and
$q(s)_0 + q(s)_1 \neq 0$ on $[-\tau, \infty)$ to `IsDelayedReplicatorSol U τ τ`. -/
theorem isDelayedReplicatorSol_of_isDelayDiffSolOn
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ} {φ q : ℝ → Fin 2 → ℝ}
    (hτ : 0 ≤ τ) (hq : ODE.IsDelayDiffSolOn (componentDelayRHS U) τ φ q)
    (hq_ne : ∀ s ≥ -τ, q s 0 + q s 1 ≠ 0) :
    IsDelayedReplicatorSol U τ τ
      (fun t ↦ φ t 0 / (φ t 0 + φ t 1)) (fun t ↦ φ t 0 + φ t 1)
      (fun t ↦ q t 0 / (q t 0 + q t 1)) (fun t ↦ q t 0 + q t 1) := by
  have hcomp := isComponentPopSol_of_isDelayDiffSolOn hq fun t ht ↦ hq_ne t (by linarith)
  exact hcomp.isDelayedReplicatorSol fun s hs ↦ by
    rw [maxDelay_def, max_self] at hs; exact hq_ne s hs

/-! ### 6. Standing-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness showing that all hypotheses of `exists_unique_isDelayedReplicatorSol`
hold jointly on the nontrivial payoff matrix `classicalStagHuntMatrix`, positive unequal delays
$\tau_C = 2$ and $\tau_D = 1$, and continuous initial history $\varphi_x \equiv 1 / 2$,
$\varphi_p \equiv 1$, yielding a unique global solution in $[0, 1] \times (0, \infty)$. -/
theorem exists_unique_isDelayedReplicatorSol_witness :
    ∃ x p : ℝ → ℝ,
      IsDelayedReplicatorSol classicalStagHuntMatrix 2 1
        (fun _ ↦ 1 / 2) (fun _ ↦ 1) x p ∧
      (∀ t ≥ 0, x t ∈ Set.Icc 0 1 ∧ 0 < p t) ∧
      ∀ x' p' : ℝ → ℝ,
        IsDelayedReplicatorSol classicalStagHuntMatrix 2 1
          (fun _ ↦ 1 / 2) (fun _ ↦ 1) x' p' →
        Set.EqOn x' x (Set.Ici (-maxDelay 2 1)) ∧
          Set.EqOn p' p (Set.Ici (-maxDelay 2 1)) :=
  exists_unique_isDelayedReplicatorSol classicalStagHuntMatrix_nonneg
    (by norm_num) (by norm_num) continuousOn_const continuousOn_const
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ by norm_num) (by norm_num)

/-- Non-vacuity witness for the equal-delay canonical DDE bridge, exhibiting a global solution
$q : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{R}$ to
`ODE.IsDelayDiffSolOn (componentDelayRHS snowdriftMatrix1) 1` with positive total population and
nonnegative components on $[-1, \infty)$. -/
theorem exists_isDelayDiffSolOn_componentDelayRHS_witness :
    ∃ q : ℝ → Fin 2 → ℝ,
      ODE.IsDelayDiffSolOn (componentDelayRHS snowdriftMatrix1) 1
        (fun _ i ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 2) q ∧
      (∀ s ≥ (-1 : ℝ), 0 < q s 0 + q s 1 ∧ q s 0 ∈ Set.Icc 0 (q s 0 + q s 1)) := by
  let x := globalFreq snowdriftMatrix1 1 1 (fun _ ↦ 1 / 2) (fun _ ↦ 1)
  let p := globalPop snowdriftMatrix1 1 1 (fun _ ↦ 1 / 2) (fun _ ↦ 1)
  have hsol : IsDelayedReplicatorSol snowdriftMatrix1 1 1 (fun _ ↦ 1 / 2) (fun _ ↦ 1) x p :=
    isDelayedReplicatorSol_globalFreq_globalPop snowdriftMatrix1_nonneg
      (by norm_num) (by norm_num) continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ by norm_num) (by norm_num)
  have hreg := globalFreq_globalPop_continuousOn_and_bounds snowdriftMatrix1_nonneg
    (τC := 1) (τD := 1) (φx := fun _ ↦ 1 / 2) (φp := fun _ ↦ 1)
    (by norm_num) (by norm_num) continuousOn_const continuousOn_const
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ by norm_num) (by norm_num)
  have hp_pos : ∀ s ≥ (-1 : ℝ), 0 < p s := fun s hs ↦ by
    rcases le_or_gt s 0 with hs0 | hs0
    · have hp_eq : p s = 1 := (globalFreq_globalPop_of_nonpos snowdriftMatrix1 (τC := 1) (τD := 1)
        (by norm_num) (by norm_num) (fun _ ↦ 1 / 2) (fun _ ↦ 1) hs0).2
      rw [hp_eq]; norm_num
    · exact (hreg.2.2.2 s (le_of_lt hs0)).2
  have hode := hsol.isDelayDiffSolOn (by norm_num) fun s hs ↦ ne_of_gt (hp_pos s hs)
  refine ⟨fun t i ↦ if i = 0 then x t * p t else (1 - x t) * p t, ?_, fun s hs ↦ ?_⟩
  · convert hode using 1
    ext _ i; fin_cases i <;> norm_num
  · have hx_mem : x s ∈ Set.Icc 0 1 :=
      (hreg.2.2.1 s (by rw [maxDelay_def, max_self]; exact hs)).1
    have hp_s : 0 < p s := hp_pos s hs
    have hsum : (if (0 : Fin 2) = 0 then x s * p s else (1 - x s) * p s) +
        (if (1 : Fin 2) = 0 then x s * p s else (1 - x s) * p s) = p s := by
      simp; ring
    rw [hsum]
    refine ⟨hp_s, ?_⟩
    simp only [Fin.isValue, ↓reduceIte]
    exact ⟨mul_nonneg hx_mem.1 (le_of_lt hp_s), mul_le_of_le_one_left (le_of_lt hp_s) hx_mem.2⟩

end Papers.arxiv_2102_03823

end

end
