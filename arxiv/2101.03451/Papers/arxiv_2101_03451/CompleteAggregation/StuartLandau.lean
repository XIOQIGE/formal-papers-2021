module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Razumikhin
public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2101_03451.CompleteAggregation.CloseSLConvergence
import Papers.arxiv_2101_03451.CompleteAggregation.CloseSLPairwise
import Papers.arxiv_2101_03451.WellPosednessSpecial

/-!
# Complete Aggregation for Stuart–Landau Delayed LHS Ensembles

This module formalizes Section 3.1 (Lemmas `L3.1`–`L3.4` and Theorem `T3.1`) of
`arXiv:2101.03451v1` for homogeneous Lohe Hermitian sphere (LHS) ensembles on complete graphs with
zero free flow under the Stuart–Landau coupling gain pair `κ₁ = -κ₀ / 2` (`\eqref{C-2}`), obtained
by specializing the close-to-Stuart–Landau estimates and convergence theorems at `κ̃ = 0`.

## Main declarations

* `hasDerivAt_sl_pair_diff_norm_sq`: exact time derivative of `‖z_i(r) - z_j(r - s)‖^2` along a
  global solution to `\eqref{C-2}`.
* `sl_pair_diff_norm_sq_deriv_le`: pairwise differential inequality (`Lemma L3.1`).
* `sl_pair_diff_norm_sq_sub_re_inner_le`: delay-increment inner-product approximation bound
  (`Lemma L3.2`).
* `sl_delayedEnsembleDiam_upperRightDini_le`: repaired upper right Dini derivative estimate for the
  delayed ensemble diameter (`Lemma L3.3`).
* `sl_norm_sub_delayed_le`: repaired delay-increment bound (`Lemma L3.4`).
* `sl_delayedEnsembleDiam_lt_half_of_ge`, `sl_tendsto_norm_sub_zero`,
  `sl_completeAggregation_of_sol`, `sl_completeAggregation`: trapping-set invariance, pairwise
  convergence, and asymptotic complete aggregation (`Theorem T3.1`).

## Source correspondence

* `arXiv:2101.03451v1`, Section 3.1 (Lemma `L3.1`, Lemma `L3.2`, Lemma `L3.3`, Lemma `L3.4`,
  Theorem `T3.1`): `sl_pair_diff_norm_sq_deriv_le`, `sl_pair_diff_norm_sq_sub_re_inner_le`,
  `sl_delayedEnsembleDiam_upperRightDini_le`, `sl_norm_sub_delayed_le`,
  `sl_delayedEnsembleDiam_lt_half_of_ge`, `sl_tendsto_norm_sub_zero`,
  `sl_completeAggregation_of_sol`, `sl_completeAggregation`.

## Formalization notes

* In `arXiv:2101.03451v1`, Lemma `L3.4` states `‖z_j(t) - z_j(t - τ)‖ ≤ 2 κ₀ τ (N - 1) / N` for
  all `t ≥ 0` without restricting to `t ≥ τ`; restricting to `τ ≤ t` avoids evaluating the ODE on
  the initial history strip `[-τ, 0)`.
* In `arXiv:2101.03451v1`, Lemma `L3.3` writes `d/dt D^{0,τ}(t)` for the piecewise-smooth maximum
  `D^{0,τ}(t)` (formalized here via `Real.upperRightDini`), Theorem `T3.1` (Step A) prints
  `4 κ₀² τ (N + 1) / N` in place of the sharper `4 κ₀² τ (N + 1) / N²` from Lemma `L3.3`, and
  Step A claims `D^{0,τ}(t) < 1 / 2` for all `t ≥ 0` instead of `t ≥ τ`.
-/

public section

open Filter Finset Metric Real Set Topology
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2101_03451

private lemma hasDerivAt_shift_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t c : ℝ} (hf : HasDerivAt f f' (t + c)) :
    HasDerivAt (fun u ↦ f (u + c)) f' t := by
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).add_const c)

private lemma isGlobalSLLHSSol_to_closeSL {κ₀ : ℝ} {d N : ℕ}
    {φ : ℝ → Ensemble d N} {τ : ℝ} (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z) :
    IsGlobalCloseSLLHSSol κ₀ 0 φ τ z := by
  rw [isGlobalCloseSLLHSSol_iff]; have hz' := (isGlobalSLLHSSol_iff κ₀ φ τ z).mp hz
  refine ⟨hz'.1, hz'.2.1, fun j t ht ↦ ?_⟩
  have h1 := norm_eq_one_of_isGlobalSLLHSSol κ₀ φ τ hτ hφ hz j t ht.le
  have hinner : inner ℂ (z t j) (z t j) = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; norm_num
  simpa only [closeSLRHS_apply, slRHS_apply, hinner, one_smul, zero_div, Complex.ofReal_zero,
    zero_smul, add_zero] using hz'.2.2 j t ht

/-- Exact time derivative of `r ↦ ‖z r i - z (r - s) j‖ ^ 2` along a global solution `z` to the
Stuart–Landau delayed LHS system whenever `0 < t` and `s < t`. -/
theorem hasDerivAt_sl_pair_diff_norm_sq (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z)
    (i j : Fin N) (s t : ℝ) (ht0 : 0 < t) (hts : s < t) :
    HasDerivAt (fun r ↦ ‖z r i - z (r - s) j‖ ^ 2) (2 * (inner ℂ (z t i - z (t - s) j)
        (slRHS κ₀ (z t) (z (t - τ)) i - slRHS κ₀ (z (t - s)) (z (t - s - τ)) j)).re) t := by
  have hderiv := (isGlobalSLLHSSol_iff κ₀ φ τ z).mp hz |>.2.2
  exact hasDerivAt_norm_sq ((hderiv i t ht0).sub (by
    simpa [sub_eq_add_neg] using hasDerivAt_shift_add (c := -s)
      (by simpa [sub_eq_add_neg] using hderiv j (t - s) (sub_pos.mpr hts))))

/-- Derivative bound on the delayed squared pairwise distance `‖z_i(t) - z_j(t - s)‖^2` along a
global solution to the Stuart–Landau delayed LHS system for `0 ≤ s` and `s < t` (in particular for
all `t ≥ s + τ` when `0 < τ`). -/
theorem sl_pair_diff_norm_sq_deriv_le (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z)
    (i j : Fin N) (s t : ℝ) (hs : 0 ≤ s) (hts : s < t) : ∃ dval : ℝ,
      HasDerivAt (fun r ↦ ‖z r i - z (r - s) j‖ ^ 2) dval t ∧ dval ≤ 2 * κ₀ *
          (inner ℂ (ensembleCenter (z (t - τ)) - ensembleCenter (z (t - (s + τ))))
            (z t i - z (t - s) j)).re -
        κ₀ * ‖z t i - z (t - s) j‖ ^ 2 * ((inner ℂ (ensembleCenter (z (t - τ))) (z t i)).re +
           (inner ℂ (ensembleCenter (z (t - (s + τ)))) (z (t - s) j)).re) -
        (2 * κ₀ / (N : ℝ)) * ((inner ℂ (z t i - z (t - s) j)
            (z (t - τ) i - z (t - (s + τ)) j)).re -
           ‖z t i - z (t - s) j‖ ^ 2) := by
  obtain ⟨dval, hd, hle⟩ := closeSL_pair_diff_norm_sq_deriv_le κ₀ 0 φ τ hτ hκ₀ hφ
    (isGlobalSLLHSSol_to_closeSL hτ hφ hz) i j s t hs hts
  exact ⟨dval, hd, by simpa using hle⟩

/-- Delay-increment inner-product approximation bound along a global solution to the Stuart–Landau
delayed LHS system for `0 ≤ s`, `0 < u`, and `u + s ≤ t`. -/
theorem sl_pair_diff_norm_sq_sub_re_inner_le (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 < κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z)
    (i j : Fin N) (s u t : ℝ) (hs : 0 ≤ s) (hu : 0 < u) (ht : u + s ≤ t) :
    |‖z t i - z (t - s) j‖ ^ 2 -
      (inner ℂ (z (t - u) i - z (t - (u + s)) j) (z t i - z (t - s) j)).re| ≤ 2 * u * κ₀ *
        sSup ((fun v ↦ ‖z v i - z (v - s) j‖ +
          ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (s + τ)))‖) '' Set.Ioo (t - u) t) *
        ‖z t i - z (t - s) j‖ +
      (2 * u * κ₀ / (N : ℝ)) * sSup ((fun v ↦ ‖z v i - z (v - s) j‖ +
          ‖z (v - τ) i - z (v - (s + τ)) j‖) '' Set.Ioo (t - u) t) *
        ‖z t i - z (t - s) j‖ := by
  simpa using closeSL_pair_diff_norm_sq_sub_re_inner_le κ₀ 0 φ τ hτ hκ₀ hφ
    (isGlobalSLLHSSol_to_closeSL hτ hφ hz) i j s u t hs hu ht

/-- Upper right Dini derivative bound for `delayedEnsembleDiam hN z τ` along a global solution to
the Stuart–Landau delayed LHS system for all `2 * τ ≤ t`. -/
theorem sl_delayedEnsembleDiam_upperRightDini_le (κ₀ : ℝ) {d N : ℕ}
    (hN : 0 < N) (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 < τ) (hκ₀ : 0 < κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z)
    {t : ℝ} (ht : 2 * τ ≤ t) :
    Real.upperRightDini (delayedEnsembleDiam hN z τ) t ≤
      ((κ₀ * ‖ensembleCenter (z (t - τ)) - ensembleCenter (z (t - 2 * τ))‖ -
        (κ₀ / 2) * delayedEnsembleDiam hN z τ t * (2 - delayedEnsembleDiam hN z τ t ^ 2 / 2 -
            delayedEnsembleDiam hN z τ (t - τ) ^ 2 / 2) +
        (4 * κ₀ ^ 2 * τ * ((N : ℝ) + 1) / (N : ℝ) ^ 2) *
          sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (t - 2 * τ) t) : ℝ) : EReal) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine (closeSL_delayedEnsembleDiam_upperRightDini_le κ₀ 0 hN φ τ hτ hκ₀ hφ
    (isGlobalSLLHSSol_to_closeSL hτ.le hφ hz) ht).trans_eq (EReal.coe_eq_coe_iff.mpr ?_)
  simp only [abs_zero, mul_zero, zero_mul, add_zero]
  field_simp [hNne]
  ring

private lemma slDelayConst_sl_eq (κ₀ : ℝ) (N : ℕ) :
    slDelayConst κ₀ (-κ₀ / 2) N = 2 * κ₀ * (((N : ℝ) - 1) / (N : ℝ)) := by
  rw [slDelayConst_def, show min (κ₀ + |-κ₀ / 2|) (κ₀ + |κ₀ / 2 + -κ₀ / 2|) = κ₀ by
    rw [show κ₀ / 2 + -κ₀ / 2 = 0 by ring, abs_zero, add_zero]
    exact min_eq_right (le_add_of_nonneg_right (abs_nonneg _))]
  ring

/-- Delay-increment bound `‖z t j - z (t - τ) j‖ ≤ 2 * κ₀ * τ * (((N : ℝ) - 1) / (N : ℝ))` along a
global solution to the Stuart–Landau delayed LHS system for all `τ ≤ t`. -/
theorem sl_norm_sub_delayed_le (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z) (j : Fin N) (t : ℝ) (ht : τ ≤ t) :
    ‖z t j - z (t - τ) j‖ ≤ 2 * κ₀ * τ * (((N : ℝ) - 1) / (N : ℝ)) := by
  have hz_c : IsGlobalCloseSLLHSSol κ₀ (κ₀ / 2 + -κ₀ / 2) φ τ z := by
    rw [show κ₀ / 2 + -κ₀ / 2 = 0 by ring]
    exact isGlobalSLLHSSol_to_closeSL hτ hφ hz
  exact (closeSL_norm_sub_delayed_le κ₀ (-κ₀ / 2) φ τ hτ hκ₀ hφ hz_c j t ht).trans_eq
    (by rw [slDelayConst_sl_eq]; ring)

private lemma isGlobalSLLHSSol_closeSL_hyp {κ₀ : ℝ} {d N : ℕ} (hN3 : 3 ≤ N)
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hκ₀ : 0 < κ₀) (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / (16 * κ₀))
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z) : |(0 : ℝ)| < (9 / 256) * κ₀ ∧
      slDelayConst κ₀ (0 - κ₀ / 2) N * τ < 1 / 8 ∧ IsGlobalCloseSLLHSSol κ₀ 0 φ τ z := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hfrac_lt : ((N : ℝ) - 1) / (N : ℝ) < 1 := by rw [div_lt_one hN_pos]; linarith
  have hmul : 16 * κ₀ * τ < 1 := (lt_div_iff₀' (by positivity : 0 < 16 * κ₀)).mp hτ_lt
  refine ⟨by simpa using mul_pos (by norm_num : (0 : ℝ) < 9 / 256) hκ₀, ?_,
    isGlobalSLLHSSol_to_closeSL hτ_pos.le hφ_norm hz⟩
  rw [show 0 - κ₀ / 2 = -κ₀ / 2 by ring, slDelayConst_sl_eq]
  nlinarith [mul_pos hκ₀ hτ_pos]

/-- Trapping-set invariance on `[τ, ∞)`: along a global solution `z` to the Stuart–Landau delayed
LHS system satisfying `0 < κ₀`, `3 ≤ N`, `0 < τ < 1 / (16 * κ₀)`, unit-sphere initial data, and
`ensembleDiam hN (φ t) < 1 / 8` on `[-τ, 0]`, `delayedEnsembleDiam hN z τ t < 1 / 2` holds for all
`t ≥ τ`. -/
theorem sl_delayedEnsembleDiam_lt_half_of_ge (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀) (hN3 : 3 ≤ N)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / (16 * κ₀))
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z) :
    ∀ t : ℝ, τ ≤ t → delayedEnsembleDiam (by omega : 0 < N) z τ t < 1 / 2 :=
  have h := isGlobalSLLHSSol_closeSL_hyp hN3 φ hκ₀ hτ_pos hτ_lt hφ_norm hz
  closeSL_delayedEnsembleDiam_lt_half_of_ge κ₀ 0 φ τ hκ₀ h.1 hτ_pos h.2.1 hN3 hφ_norm hφ_diam h.2.2

/-- Pairwise convergence along a global solution `z` to the Stuart–Landau delayed LHS system under
small-delay assumptions: `‖z t i - z t j‖ → 0` as `t → ∞` for all particles `i, j`. -/
theorem sl_tendsto_norm_sub_zero (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀) (hN3 : 3 ≤ N)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / (16 * κ₀))
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z) (i j : Fin N) :
    Tendsto (fun t ↦ ‖z t i - z t j‖) atTop (𝓝 0) :=
  have h := isGlobalSLLHSSol_closeSL_hyp hN3 φ hκ₀ hτ_pos hτ_lt hφ_norm hz
  closeSL_tendsto_norm_sub_zero κ₀ 0 φ τ hκ₀ h.1 hτ_pos h.2.1 hN3 hφ_norm hφ_diam h.2.2 i j

/-- Asymptotic complete aggregation for global solutions to the Stuart–Landau delayed LHS system
under small-delay and concentrated unit-sphere initial data hypotheses. -/
theorem sl_completeAggregation_of_sol (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀) (hN3 : 3 ≤ N)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / (16 * κ₀))
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z) :
    IsCompleteAggregation (by omega : 0 < N) z :=
  have h := isGlobalSLLHSSol_closeSL_hyp hN3 φ hκ₀ hτ_pos hτ_lt hφ_norm hz
  closeSL_completeAggregation_of_sol κ₀ 0 φ τ hκ₀ h.1 hτ_pos h.2.1 hN3 hφ_norm hφ_diam h.2.2

/-- Unconditional asymptotic complete aggregation for the Stuart–Landau delayed LHS system from
continuous, concentrated unit-sphere initial data `φ` on `[-τ, 0]`. -/
theorem sl_completeAggregation (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀) (hN3 : 3 ≤ N)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / (16 * κ₀))
    (hφ_cont : ContinuousOn φ (Set.Icc (-τ) 0))
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8) :
    ∃ z : ℝ → Ensemble d N,
      IsGlobalSLLHSSol κ₀ φ τ z ∧
      (∀ w : ℝ → Ensemble d N, IsGlobalSLLHSSol κ₀ φ τ w →
        Set.EqOn w z (Set.Ici (-τ))) ∧
      IsCompleteAggregation (by omega : 0 < N) z := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_isGlobalSLLHSSol κ₀ φ hτ_pos hφ_cont hφ_norm
  exact ⟨z, hz, huniq, sl_completeAggregation_of_sol κ₀ φ τ hκ₀ hN3 hτ_pos hτ_lt
    hφ_norm hφ_diam hz⟩

end Papers.arxiv_2101_03451
