module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13799.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section III: Minimum Inter-Update Time Guarantees

This module formalizes Section III (`sec:MinIUT_Offline`) of Omar J. Faqir and Eric C. Kerrigan,
*"Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
predictive control"* (`arXiv:2105.13799v1`), under standard Lean axioms:

1. **Guaranteed minimum inter-update time (IUT) formulas**:
   - `minIUTRel`, `minIUTRel_one_le`, `minIUTMaxRel`, `minIUTAbs`, and their strict positivity
     theorems `minIUTRel_pos`, `minIUTRel_one_le_pos`, `minIUTMaxRel_pos`, `minIUTAbs_pos`.
2. **Prediction-error and next-update-time guarantees**:
   - `weightedNorm_measuredPredictionError_le_of_le_minIUTRel`,
     `weightedNorm_measuredPredictionError_le_of_le_minIUTRel_one_le`,
     `minIUTRel_le_sub_of_first_trigger`, `min_sub_minIUTRel_le_etcNextUpdateTime`,
     `minIUTRel_le_etcNextUpdateTime`, `minIUTMaxRel_spec`, and `minIUTAbs_spec`.
3. **Nodal scaling weight bounds**:
   - `relErrorScale_le_of_state_and_deriv_bounds`,
     `relErrorScale_le_of_state_bounds_of_equilibrium`, and
     `relErrorScale_le_of_state_bounds_of_equilibrium_dim_one`.
4. **Non-vacuity witness and source-errata counterexamples**:
   - `witness_minIUT_positive`, `counterexample_literal_th1_cor1_numerator_sign`,
     `counterexample_th1_denominator_minRootWeight`, and
     `counterexample_maxScaling2_missing_dim_factor`.

## Source correspondence

Read against `main.tex` (`arXiv:2105.13799v1`, Section III
`\label{sec:MinIUT_Offline}`):
- `\label{th:MinIUTRel}`, `\label{eq:min_IUT}`: `minIUTRel`, `minIUTRel_one_le`, `minIUTRel_pos`,
  `weightedNorm_measuredPredictionError_le_of_le_minIUTRel`, `minIUTRel_le_etcNextUpdateTime`.
- Eq. (16): `minIUTMaxRel`, `minIUTMaxRel_pos`, `minIUTMaxRel_spec`.
- `\label{eq:maxScaling1}`: `relErrorScale_le_of_state_and_deriv_bounds`.
- `\label{eq:maxScaling2}`: `relErrorScale_le_of_state_bounds_of_equilibrium`,
  `relErrorScale_le_of_state_bounds_of_equilibrium_dim_one`.
- `\label{cor:absoluteMinIUT}`, `\label{eq:min_IUT_Absolute}`: `minIUTAbs`, `minIUTAbs_pos`,
  `minIUTAbs_spec`.

## Source discrepancies

1. **Numerator sign in `th:MinIUTRel` (`\label{eq:min_IUT}`) and `cor:absoluteMinIUT`
   (`\label{eq:min_IUT_Absolute}`)**: in `arXiv:2105.13799v1` (lines 400, 487, and 530), the
   printed minimum IUT numerator adds `+ ‖M‖ 2 θ̂` instead of subtracting `- 2 ‖M‖ θ̂` when
   solving `(t / (σ h) + 1) ‖(ŵ + 1) ε̂‖_M + ‖M‖ (2 θ̂ + t (L_x Δ + v̂)) ≤ Δ` for `t`
   (contrast eq. (16) on line 499 and lines 402 and 489, which use the minus sign). Formalized in
   `counterexample_literal_th1_cor1_numerator_sign`.
2. **Anisotropic weight ratio in the state-Lipschitz denominator term**: in `arXiv:2105.13799v1`
   (lines 452, 472, 478), converting unweighted $\ell^p$ Lipschitz continuity of `f` to the
   $M$-weighted norm introduces `diagRootInducedNorm p M / minRootWeight p M` (reducing to
   `diagRootInducedNorm p M` as a sound upper bound when `∀ i, 1 ≤ M i`). Formalized in
   `exists_weightedLpNorm_gt_diagMax_mul_lpNorm` and
   `counterexample_th1_denominator_minRootWeight`.
3. **Dimensional factor `n ^ (1 / p)` in `\label{eq:maxScaling2}`**: in `arXiv:2105.13799v1`
   (line 522), bounding `‖x̃(t_j)‖_p` by coordinatewise box bounds `[x̲, x̄]` in $\mathbb{R}^n$
   introduces the factor `n ^ (1 / p)` (`1` when `n = 1`). Formalized in
   `counterexample_maxScaling2_missing_dim_factor`.
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set

/-! ### 1. Guaranteed minimum inter-update time formulas -/

section MinIUTFormulas

/-- Guaranteed minimum inter-update time under componentwise relative local error bounds `epsHat`,
nodal scaling bounds `wHat`, and positive diagonal trigger weights `M`. -/
noncomputable def minIUTRel {n : ℕ} [NeZero n] (p : ℝ) (M epsHat wHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) : ℝ :=
  (Δ - weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) -
    2 * diagRootInducedNorm p M * thetaHat) /
  (weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) / (σ * h) +
    (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ +
    diagRootInducedNorm p M * vHat)

/-- Definitional unfolding of `minIUTRel`. -/
lemma minIUTRel_def {n : ℕ} [NeZero n] (p : ℝ) (M epsHat wHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ =
      (Δ - weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) -
        2 * diagRootInducedNorm p M * thetaHat) /
      (weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) / (σ * h) +
        (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ +
        diagRootInducedNorm p M * vHat) := rfl

/-- Pointwise evaluation of `minIUTRel`. -/
@[simp, grind =] lemma minIUTRel_apply {n : ℕ} [NeZero n] (p : ℝ) (M epsHat wHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ =
      (Δ - weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) -
        2 * diagRootInducedNorm p M * thetaHat) /
      (weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) / (σ * h) +
        (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ +
        diagRootInducedNorm p M * vHat) := rfl

/-- Simplified guaranteed minimum inter-update time formula when all diagonal weights satisfy
`1 ≤ M i`, eliminating division by `minRootWeight p M`. -/
noncomputable def minIUTRel_one_le {n : ℕ} [NeZero n] (p : ℝ) (M epsHat wHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) : ℝ :=
  (Δ - weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) -
    2 * diagRootInducedNorm p M * thetaHat) /
  (weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) / (σ * h) +
    diagRootInducedNorm p M * Lx * Δ +
    diagRootInducedNorm p M * vHat)

/-- Definitional unfolding of `minIUTRel_one_le`. -/
lemma minIUTRel_one_le_def {n : ℕ} [NeZero n] (p : ℝ) (M epsHat wHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTRel_one_le p M epsHat wHat σ h Lx thetaHat vHat Δ =
      (Δ - weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) -
        2 * diagRootInducedNorm p M * thetaHat) /
      (weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) / (σ * h) +
        diagRootInducedNorm p M * Lx * Δ +
        diagRootInducedNorm p M * vHat) := rfl

/-- Pointwise evaluation of `minIUTRel_one_le`. -/
@[simp, grind =] lemma minIUTRel_one_le_apply {n : ℕ} [NeZero n] (p : ℝ)
    (M epsHat wHat : Fin n → ℝ) (σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTRel_one_le p M epsHat wHat σ h Lx thetaHat vHat Δ =
      (Δ - weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) -
        2 * diagRootInducedNorm p M * thetaHat) /
      (weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) / (σ * h) +
        diagRootInducedNorm p M * Lx * Δ +
        diagRootInducedNorm p M * vHat) := rfl

/-- Guaranteed minimum inter-update time under a uniform maximum relative local error tolerance
`epsMax` across all state components. -/
noncomputable def minIUTMaxRel {n : ℕ} [NeZero n] (p : ℝ) (M wHat : Fin n → ℝ)
    (epsMax σ h Lx thetaHat vHat Δ : ℝ) : ℝ :=
  minIUTRel p M (fun _ ↦ epsMax) wHat σ h Lx thetaHat vHat Δ

/-- Definitional unfolding of `minIUTMaxRel` in terms of `minIUTRel`. -/
lemma minIUTMaxRel_def {n : ℕ} [NeZero n] (p : ℝ) (M wHat : Fin n → ℝ)
    (epsMax σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTMaxRel p M wHat epsMax σ h Lx thetaHat vHat Δ =
      minIUTRel p M (fun _ ↦ epsMax) wHat σ h Lx thetaHat vHat Δ := rfl

/-- Pointwise evaluation of `minIUTMaxRel`. -/
@[simp, grind =] lemma minIUTMaxRel_apply {n : ℕ} [NeZero n] (p : ℝ) (M wHat : Fin n → ℝ)
    (epsMax σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTMaxRel p M wHat epsMax σ h Lx thetaHat vHat Δ =
      (Δ - weightedNorm p M (fun i ↦ (wHat i + 1) * epsMax) -
        2 * diagRootInducedNorm p M * thetaHat) /
      (weightedNorm p M (fun i ↦ (wHat i + 1) * epsMax) / (σ * h) +
        (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ +
        diagRootInducedNorm p M * vHat) := rfl

/-- Scalar-factorized form of `minIUTMaxRel` when `0 < p`, `∀ i, 0 ≤ M i`, and `0 ≤ epsMax`. -/
lemma minIUTMaxRel_eq_of_nonneg {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) (wHat : Fin n → ℝ) {epsMax : ℝ} (heps : 0 ≤ epsMax)
    (σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTMaxRel p M wHat epsMax σ h Lx thetaHat vHat Δ =
      (Δ - weightedNorm p M (fun i ↦ wHat i + 1) * epsMax -
        2 * diagRootInducedNorm p M * thetaHat) /
      (weightedNorm p M (fun i ↦ wHat i + 1) * epsMax / (σ * h) +
        (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ +
        diagRootInducedNorm p M * vHat) := by
  have hfun : (fun i ↦ (wHat i + 1) * epsMax) = epsMax • (fun i ↦ wHat i + 1) := by
    ext i; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [minIUTMaxRel_apply, hfun, weightedNorm_smul hp hM epsMax, abs_of_nonneg heps, mul_comm]

/-- Guaranteed minimum inter-update time under componentwise absolute local quadrature error bounds
`etaHat`. -/
noncomputable def minIUTAbs {n : ℕ} [NeZero n] (p : ℝ) (M etaHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) : ℝ :=
  (Δ - weightedNorm p M etaHat - 2 * diagRootInducedNorm p M * thetaHat) /
  (weightedNorm p M etaHat / (σ * h) +
    (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ +
    diagRootInducedNorm p M * vHat)

/-- Definitional unfolding of `minIUTAbs`. -/
lemma minIUTAbs_def {n : ℕ} [NeZero n] (p : ℝ) (M etaHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ =
      (Δ - weightedNorm p M etaHat - 2 * diagRootInducedNorm p M * thetaHat) /
      (weightedNorm p M etaHat / (σ * h) +
        (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ +
        diagRootInducedNorm p M * vHat) := rfl

/-- Pointwise evaluation of `minIUTAbs`. -/
@[simp, grind =] lemma minIUTAbs_apply {n : ℕ} [NeZero n] (p : ℝ) (M etaHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ =
      (Δ - weightedNorm p M etaHat - 2 * diagRootInducedNorm p M * thetaHat) /
      (weightedNorm p M etaHat / (σ * h) +
        (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ +
        diagRootInducedNorm p M * vHat) := rfl

/-- Equivalence between `minIUTAbs` and `minIUTRel` with zero scaling weights `wHat = 0`. -/
lemma minIUTAbs_eq_minIUTRel {n : ℕ} [NeZero n] (p : ℝ) (M etaHat : Fin n → ℝ)
    (σ h Lx thetaHat vHat Δ : ℝ) :
    minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ =
      minIUTRel p M etaHat 0 σ h Lx thetaHat vHat Δ := by
  simp [minIUTAbs_apply, minIUTRel_apply]

private lemma minRootWeight_le_diagRootInducedNorm {n : ℕ} [NeZero n] (p : ℝ)
    (M : Fin n → ℝ) : minRootWeight p M ≤ diagRootInducedNorm p M := by
  rw [minRootWeight_def, diagRootInducedNorm_def]
  exact (Finset.inf'_le (fun i : Fin n ↦ (M i) ^ (1 / p)) (Finset.mem_univ 0)).trans
    (Finset.le_sup' (fun i : Fin n ↦ (M i) ^ (1 / p)) (Finset.mem_univ 0))

private lemma minIUT_denom_pos_of_pos {n : ℕ} [NeZero n] {p : ℝ} {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) {W c σ h Lx thetaHat vHat Δ : ℝ} (hW : 0 ≤ W) (hc : 0 < c)
    (hσ : 0 < σ) (hh : 0 < h) (hLx : 0 ≤ Lx) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : W + 2 * diagRootInducedNorm p M * thetaHat < Δ)
    (hnd : 0 < W ∨ 0 < Lx * Δ + vHat) :
    0 < W / (σ * h) + c * Lx * Δ + diagRootInducedNorm p M * vHat := by
  have hmin_pos : 0 < minRootWeight p M := minRootWeight_pos p hM
  have hroot_pos : 0 < diagRootInducedNorm p M :=
    hmin_pos.trans_le (minRootWeight_le_diagRootInducedNorm p M)
  have hΔ_pos : 0 < Δ := by
    have hθ_term : 0 ≤ 2 * diagRootInducedNorm p M * thetaHat :=
      mul_nonneg (mul_nonneg zero_le_two hroot_pos.le) hθ
    linarith
  have ht1 : 0 ≤ W / (σ * h) := div_nonneg hW (mul_pos hσ hh).le
  have ht2 : 0 ≤ c * Lx * Δ := mul_nonneg (mul_nonneg hc.le hLx) hΔ_pos.le
  have ht3 : 0 ≤ diagRootInducedNorm p M * vHat := mul_nonneg hroot_pos.le hv
  rcases hnd with hW_pos | hLxv_pos
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (div_pos hW_pos (mul_pos hσ hh)) ht2) ht3
  · rcases lt_or_ge 0 (Lx * Δ) with hLxΔ_pos | hLxΔ_nonpos
    · have hLx_pos : 0 < Lx := pos_of_mul_pos_left hLxΔ_pos hΔ_pos.le
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos ht1 (mul_pos (mul_pos hc hLx_pos) hΔ_pos)) ht3
    · exact add_pos_of_nonneg_of_pos (add_nonneg ht1 ht2) (mul_pos hroot_pos (by linarith))

/-- When all diagonal weights satisfy `1 ≤ M i`, `minIUTRel_one_le` is a sound lower bound on
`minIUTRel`. -/
theorem minIUTRel_one_le_le_minIUTRel {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {M : Fin n → ℝ} (hM : ∀ i, 1 ≤ M i) (epsHat wHat : Fin n → ℝ)
    {σ h Lx thetaHat vHat Δ : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hLx : 0 ≤ Lx)
    (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat ≤ Δ) :
    minIUTRel_one_le p M epsHat wHat σ h Lx thetaHat vHat Δ ≤
      minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ := by
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ zero_le_one.trans (hM i)
  set W := weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i)
  have hmin_ge : 1 ≤ minRootWeight p M := by
    rw [minRootWeight_def, Finset.le_inf'_iff]; intro i _
    simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (hM i) (one_div_nonneg.mpr hp.le)
  have hroot_nonneg : 0 ≤ diagRootInducedNorm p M := diagRootInducedNorm_nonneg p hM_nonneg
  have hΔ_nonneg : 0 ≤ Δ := by
    have hW := weightedNorm_nonneg p hM_nonneg (fun i ↦ (wHat i + 1) * epsHat i)
    have hθ_nonneg := mul_nonneg (mul_nonneg zero_le_two hroot_nonneg) hθ
    linarith
  have hnum_nonneg : 0 ≤ Δ - W - 2 * diagRootInducedNorm p M * thetaHat := by linarith
  set t1 := W / (σ * h)
  set t2 := (diagRootInducedNorm p M / minRootWeight p M) * Lx * Δ
  set t3 := diagRootInducedNorm p M * vHat
  set d1 := t1 + t2 + t3
  set d2 := t1 + diagRootInducedNorm p M * Lx * Δ + t3
  have ht1_nonneg : 0 ≤ t1 := div_nonneg (weightedNorm_nonneg p hM_nonneg _) (mul_pos hσ hh).le
  have ht2_nonneg : 0 ≤ t2 := mul_nonneg (mul_nonneg
    (div_nonneg hroot_nonneg (zero_le_one.trans hmin_ge)) hLx) hΔ_nonneg
  have ht3_nonneg : 0 ≤ t3 := mul_nonneg hroot_nonneg hv
  have hd1_le_d2 : d1 ≤ d2 := by
    have hmid := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_self hroot_nonneg hmin_ge) hLx) hΔ_nonneg
    dsimp only [d1, d2, t2]; linarith
  rw [minIUTRel_one_le_apply, minIUTRel_apply]
  change (Δ - W - 2 * diagRootInducedNorm p M * thetaHat) / d2 ≤
    (Δ - W - 2 * diagRootInducedNorm p M * thetaHat) / d1
  rcases (add_nonneg (add_nonneg ht1_nonneg ht2_nonneg) ht3_nonneg).eq_or_lt with
    hd1_zero | hd1_pos
  · have hd1_eq : d1 = 0 := hd1_zero.symm
    have ht1_zero : t1 = 0 := by dsimp only [d1] at hd1_eq; linarith
    have ht2_zero : t2 = 0 := by dsimp only [d1] at hd1_eq; linarith
    have ht3_zero : t3 = 0 := by dsimp only [d1] at hd1_eq; linarith
    have hmin_pos : 0 < minRootWeight p M := zero_lt_one.trans_le hmin_ge
    have hroot_pos : 0 < diagRootInducedNorm p M :=
      hmin_pos.trans_le (minRootWeight_le_diagRootInducedNorm p M)
    have hratio_ne : diagRootInducedNorm p M / minRootWeight p M ≠ 0 :=
      (div_pos hroot_pos hmin_pos).ne'
    have hLx_zero : Lx * Δ = 0 := by
      have hmul : (diagRootInducedNorm p M / minRootWeight p M) * (Lx * Δ) = 0 := by
        simpa only [t2, mul_assoc] using ht2_zero
      exact (mul_eq_zero.mp hmul).resolve_left hratio_ne
    have hd2_eq : d2 = 0 := by
      dsimp only [d2]
      rw [ht1_zero, mul_assoc, hLx_zero, mul_zero, ht3_zero, add_zero, add_zero]
    rw [hd1_eq, hd2_eq, div_zero]
  · exact div_le_div_of_nonneg_left hnum_nonneg hd1_pos hd1_le_d2

/-- Strict positivity of `minIUTRel` when `Δ` exceeds the baseline error and noise margin and
the denominator is nondegenerate. -/
theorem minIUTRel_pos {n : ℕ} [NeZero n] {p : ℝ} {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) (epsHat wHat : Fin n → ℝ) {σ h Lx thetaHat vHat Δ : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hLx : 0 ≤ Lx) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat < Δ)
    (hnd : 0 < weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) ∨ 0 < Lx * Δ + vHat) :
    0 < minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ := by
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have hmin_pos : 0 < minRootWeight p M := minRootWeight_pos p hM
  have hroot_pos : 0 < diagRootInducedNorm p M :=
    hmin_pos.trans_le (minRootWeight_le_diagRootInducedNorm p M)
  rw [minIUTRel_apply]
  exact div_pos (by linarith) (minIUT_denom_pos_of_pos hM (weightedNorm_nonneg p hM_nonneg _)
    (div_pos hroot_pos hmin_pos) hσ hh hLx hθ hv hΔ hnd)

/-- Strict positivity of `minIUTRel_one_le` under the same threshold and nondegeneracy
hypotheses as `minIUTRel_pos`. -/
theorem minIUTRel_one_le_pos {n : ℕ} [NeZero n] {p : ℝ} {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) (epsHat wHat : Fin n → ℝ) {σ h Lx thetaHat vHat Δ : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hLx : 0 ≤ Lx) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat < Δ)
    (hnd : 0 < weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) ∨ 0 < Lx * Δ + vHat) :
    0 < minIUTRel_one_le p M epsHat wHat σ h Lx thetaHat vHat Δ := by
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have hroot_pos : 0 < diagRootInducedNorm p M :=
    (minRootWeight_pos p hM).trans_le (minRootWeight_le_diagRootInducedNorm p M)
  rw [minIUTRel_one_le_apply]
  exact div_pos (by linarith) (minIUT_denom_pos_of_pos hM (weightedNorm_nonneg p hM_nonneg _)
    hroot_pos hσ hh hLx hθ hv hΔ hnd)

/-- Strict positivity of `minIUTMaxRel`. -/
theorem minIUTMaxRel_pos {n : ℕ} [NeZero n] {p : ℝ} {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) (wHat : Fin n → ℝ) {epsMax σ h Lx thetaHat vHat Δ : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hLx : 0 ≤ Lx) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsMax) +
      2 * diagRootInducedNorm p M * thetaHat < Δ)
    (hnd : 0 < weightedNorm p M (fun i ↦ (wHat i + 1) * epsMax) ∨ 0 < Lx * Δ + vHat) :
    0 < minIUTMaxRel p M wHat epsMax σ h Lx thetaHat vHat Δ :=
  minIUTRel_pos hM (fun _ ↦ epsMax) wHat hσ hh hLx hθ hv hΔ hnd

/-- Strict positivity of `minIUTAbs`. -/
theorem minIUTAbs_pos {n : ℕ} [NeZero n] {p : ℝ} {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) (etaHat : Fin n → ℝ) {σ h Lx thetaHat vHat Δ : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hLx : 0 ≤ Lx) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M etaHat + 2 * diagRootInducedNorm p M * thetaHat < Δ)
    (hnd : 0 < weightedNorm p M etaHat ∨ 0 < Lx * Δ + vHat) :
    0 < minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ := by
  rw [minIUTAbs_eq_minIUTRel]
  refine minIUTRel_pos hM etaHat 0 hσ hh hLx hθ hv ?_ ?_ <;> simpa using ‹_›

end MinIUTFormulas

/-! ### 2. Main prediction-error and inter-update time theorems -/

section MinIUTTheorems

private lemma weightedNorm_prefix_absLocalError_le {K n m : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {deg : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {xTilde : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {etaHat : Fin n → ℝ}
    {σ h : ℝ} (hqu : IsMeshQuasiUniform mesh σ h)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (habs : AbsErrorBounded mesh f xTilde u etaHat)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    weightedNorm p M (fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|) ≤
      ((t - t₀) / (σ * h) + 1) * weightedNorm p M etaHat := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hqu' := (isMeshQuasiUniform_iff mesh σ h).mp hqu
  have hcoeff_nonneg : 0 ≤ (t - t₀) / (σ * h) + 1 :=
    add_nonneg (div_nonneg (sub_nonneg.mpr ht.1) (mul_pos hqu'.1 hqu'.2.1).le) zero_le_one
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h00 : (0 : Fin (0 + 1)) = ⟨0, Nat.lt_succ_self 0⟩ := rfl
    have ht_eq : t = t₀ := le_antisymm
      (ht.2.trans_eq (mesh.left_eq.symm.trans (h00 ▸ mesh.right_eq)).symm) ht.1
    subst ht_eq
    simp only [intervalIntegral.integral_same, sub_self, zero_div, zero_add, one_mul]
    change weightedNorm p M 0 ≤ weightedNorm p M etaHat
    rw [weightedNorm_zero hp_pos M]
    exact weightedNorm_nonneg p hM etaHat
  · have heta_nonneg : ∀ i : Fin n, 0 ≤ etaHat i := fun i ↦
      (quadratureError_nonneg mesh f xTilde u ⟨0, hK⟩ i).trans (habs ⟨0, hK⟩ i)
    have hcoord : ∀ i : Fin n,
        ∫ τ in t₀..t, |absLocalError f xTilde u τ i| ≤
          ((t - t₀) / (σ * h) + 1) * etaHat i := by
      intro i
      have hres_int : IntervalIntegrable (fun τ ↦ |absLocalError f xTilde u τ i|) volume t₀ t_f :=
        (by
          simpa only [absLocalError_apply] using
            (hxT.intervalIntegrable_deriv i).sub (hfxT_int i) :
          IntervalIntegrable (fun τ ↦ absLocalError f xTilde u τ i) volume t₀ t_f).abs
      have hpref := mesh.integral_prefix_le_sum_activeSegs ht (fun _ _ ↦ abs_nonneg _) hres_int
      have hsum : ∑ k ∈ mesh.activeSegs t,
          ∫ τ in mesh.leftNode k..mesh.rightNode k, |absLocalError f xTilde u τ i| ≤
          ((mesh.activeSegs t).card : ℝ) * etaHat i := by
        calc ∑ k ∈ mesh.activeSegs t,
              ∫ τ in mesh.leftNode k..mesh.rightNode k, |absLocalError f xTilde u τ i|
            = ∑ k ∈ mesh.activeSegs t, quadratureError mesh f xTilde u k i :=
              Finset.sum_congr rfl fun k _ ↦ (quadratureError_apply mesh f xTilde u k i).symm
          _ ≤ ∑ _k ∈ mesh.activeSegs t, etaHat i := Finset.sum_le_sum fun k _ ↦ habs k i
          _ = ((mesh.activeSegs t).card : ℝ) * etaHat i := by simp [nsmul_eq_mul]
      exact hpref.trans (hsum.trans (mul_le_mul_of_nonneg_right
        (hqu.activeSegs_card_le ht.1) (heta_nonneg i)))
    have hmono : weightedNorm p M (fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|) ≤
        weightedNorm p M (((t - t₀) / (σ * h) + 1) • etaHat) := by
      refine weightedNorm_mono_abs hp_pos.le hM fun i ↦ ?_
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _),
        Pi.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg hcoeff_nonneg (heta_nonneg i))]
      exact hcoord i
    rwa [weightedNorm_smul hp_pos hM, abs_of_nonneg hcoeff_nonneg] at hmono

private lemma weightedNorm_measuredPredictionError_le_exp_of_abs {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {etaHat : Fin n → ℝ} {σ h thetaHat vHat LxM : ℝ} (hLxM : 0 ≤ LxM)
    (hqu : IsMeshQuasiUniform mesh σ h)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (habs : AbsErrorBounded mesh f xTilde u etaHat)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ LxM * weightedNorm p M (x₁ - x₂))
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    weightedNorm p M (measuredPredictionError xTilde x θ t) ≤
      (((t - t₀) / (σ * h) + 1) * weightedNorm p M etaHat +
        diagRootInducedNorm p M * (2 * thetaHat + (t - t₀) * vHat)) *
        Real.exp (LxM * (t - t₀)) := by
  have hgron := measuredPredictionError_weightedNorm_le_gronwall mesh hp hM hLxM hx hxT
    hx₀ hθ hv hf_lip hfxT_int hfx_int t ht
  have hpref := weightedNorm_prefix_absLocalError_le mesh hp hM hqu hxT habs hfxT_int ht
  rw [measuredPredictionError_apply]
  exact hgron.trans (mul_le_mul_of_nonneg_right (add_le_add hpref le_rfl) (Real.exp_pos _).le)

private lemma one_sub_mul_exp_le_one (u : ℝ) : (1 - u) * Real.exp u ≤ 1 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  calc (1 - u) * Real.exp u
      ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma exp_bound_le_delta_of_le_quot {W R σ h LxM thetaHat vHat Δ dt : ℝ}
    (hdt : 0 ≤ dt) (hW : 0 ≤ W) (hR : 0 ≤ R) (hσ : 0 < σ) (hh : 0 < h) (hLxM : 0 ≤ LxM)
    (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hΔ : W + 2 * R * thetaHat ≤ Δ)
    (hquot : dt ≤ (Δ - W - 2 * R * thetaHat) / (W / (σ * h) + LxM * Δ + R * vHat)) :
    ((dt / (σ * h) + 1) * W + R * (2 * thetaHat + dt * vHat)) * Real.exp (LxM * dt) ≤ Δ := by
  set D := W / (σ * h) + LxM * Δ + R * vHat
  have hΔ_nn : 0 ≤ Δ := by linarith [mul_nonneg (mul_nonneg zero_le_two hR) hθ]
  have hD_nn : 0 ≤ D := add_nonneg (add_nonneg (div_nonneg hW (mul_pos hσ hh).le)
    (mul_nonneg hLxM hΔ_nn)) (mul_nonneg hR hv)
  rcases hD_nn.eq_or_lt with hD0 | hDpos
  · have hdt0 : dt = 0 := le_antisymm (by simpa [← hD0] using hquot) hdt
    subst hdt0; simp only [zero_div, zero_add, one_mul, zero_mul, add_zero, mul_zero,
      Real.exp_zero, mul_one]; linarith
  · have hmul : dt * D ≤ Δ - W - 2 * R * thetaHat := (le_div_iff₀ hDpos).mp hquot
    have hpre : (dt / (σ * h) + 1) * W + R * (2 * thetaHat + dt * vHat) ≤ Δ * (1 - LxM * dt) := by
      have hid : dt * D = dt * (W / (σ * h) + R * vHat) + dt * LxM * Δ := by dsimp [D]; ring
      linarith [show (dt / (σ * h) + 1) * W + R * (2 * thetaHat + dt * vHat) =
        W + 2 * R * thetaHat + dt * (W / (σ * h) + R * vHat) by ring]
    calc ((dt / (σ * h) + 1) * W + R * (2 * thetaHat + dt * vHat)) * Real.exp (LxM * dt)
        ≤ (Δ * (1 - LxM * dt)) * Real.exp (LxM * dt) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ = Δ * ((1 - LxM * dt) * Real.exp (LxM * dt)) := mul_assoc _ _ _
      _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left (one_sub_mul_exp_le_one _) hΔ_nn
      _ = Δ := mul_one Δ

private lemma exp_bound_lt_delta_of_lt_quot {W R σ h LxM thetaHat vHat Δ dt : ℝ}
    (hdt : 0 ≤ dt) (hW : 0 ≤ W) (hR : 0 ≤ R) (hσ : 0 < σ) (hh : 0 < h) (hLxM : 0 ≤ LxM)
    (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hΔ : W + 2 * R * thetaHat < Δ)
    (hquot : dt < (Δ - W - 2 * R * thetaHat) / (W / (σ * h) + LxM * Δ + R * vHat)) :
    ((dt / (σ * h) + 1) * W + R * (2 * thetaHat + dt * vHat)) * Real.exp (LxM * dt) < Δ := by
  set D := W / (σ * h) + LxM * Δ + R * vHat
  have hΔ_pos : 0 < Δ := by linarith [mul_nonneg (mul_nonneg zero_le_two hR) hθ]
  have hD_nn : 0 ≤ D := add_nonneg (add_nonneg (div_nonneg hW (mul_pos hσ hh).le)
    (mul_nonneg hLxM hΔ_pos.le)) (mul_nonneg hR hv)
  rcases hD_nn.eq_or_lt with hD0 | hDpos
  · exfalso; have hlt0 : dt < 0 := by simpa [← hD0] using hquot
    exact hlt0.not_ge hdt
  · have hmul : dt * D < Δ - W - 2 * R * thetaHat := (lt_div_iff₀ hDpos).mp hquot
    have hpre : (dt / (σ * h) + 1) * W + R * (2 * thetaHat + dt * vHat) < Δ * (1 - LxM * dt) := by
      have hid : dt * D = dt * (W / (σ * h) + R * vHat) + dt * LxM * Δ := by dsimp [D]; ring
      linarith [show (dt / (σ * h) + 1) * W + R * (2 * thetaHat + dt * vHat) =
        W + 2 * R * thetaHat + dt * (W / (σ * h) + R * vHat) by ring]
    calc ((dt / (σ * h) + 1) * W + R * (2 * thetaHat + dt * vHat)) * Real.exp (LxM * dt)
        < (Δ * (1 - LxM * dt)) * Real.exp (LxM * dt) :=
          mul_lt_mul_of_pos_right hpre (Real.exp_pos _)
      _ = Δ * ((1 - LxM * dt) * Real.exp (LxM * dt)) := mul_assoc _ _ _
      _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left (one_sub_mul_exp_le_one _) hΔ_pos.le
      _ = Δ := mul_one Δ

private lemma le_etcNextUpdateTime_of_sub_lt {n : ℕ} {p : ℝ} {M : Fin n → ℝ}
    {t₀ t_f Δ T : ℝ} {err : ℝ → (Fin n → ℝ)}
    (hg_lt : ∀ t ∈ Icc t₀ t_f, t - t₀ < T → weightedNorm p M (err t) < Δ)
    {t_upd : ℝ} (ht_upd : t_upd ∈ Ioc t₀ t_f) (ht_upd_nonneg : 0 ≤ t_upd)
    (htrig : Δ ≤ weightedNorm p M (err t_upd)) :
    T ≤ etcNextUpdateTime (fun y ↦ -etcTriggerResidual p M Δ y) err t₀ - t₀ := by
  have hmem : t_upd ∈ {t : ℝ | 0 ≤ t ∧ t₀ < t ∧
      0 ≤ -etcTriggerResidual p M Δ (err t)} :=
    ⟨ht_upd_nonneg, ht_upd.1, by rw [etcTriggerResidual_apply]; linarith⟩
  have hle_min : min t_f (t₀ + T) ≤
      etcNextUpdateTime (fun y ↦ -etcTriggerResidual p M Δ y) err t₀ := by
    refine le_etcNextUpdateTime ⟨t_upd, hmem⟩ fun t _ ht₀ ht_lt ↦ ?_
    rw [lt_min_iff] at ht_lt
    have hlt_Δ := hg_lt t ⟨ht₀.le, ht_lt.1.le⟩ (by linarith [ht_lt.2])
    rw [etcTriggerResidual_apply]; linarith
  rcases lt_or_ge T (t_f - t₀) with hlt | hge
  · have hmin_eq : min t_f (t₀ + T) = t₀ + T := min_eq_right (by linarith)
    linarith [hmin_eq ▸ hle_min]
  · have hmin_eq : min t_f (t₀ + T) = t_f := min_eq_left (by linarith)
    have hnext_le : etcNextUpdateTime (fun y ↦ -etcTriggerResidual p M Δ y) err t₀ ≤ t_upd :=
      csInf_le ⟨0, fun _ ht ↦ ht.1⟩ hmem
    have ht_eq : t_upd = t_f := le_antisymm ht_upd.2 (by linarith [hmin_eq ▸ hle_min])
    subst ht_eq
    by_contra hnot; push Not at hnot
    have hupd_lt : t_upd - t₀ < T := by linarith [hmin_eq ▸ hle_min]
    exact (hg_lt t_upd (Ioc_subset_Icc_self ht_upd) hupd_lt).not_ge htrig

/-- **Theorem 1 (`th:MinIUTRel`, eq. 14 repaired): Sub-threshold prediction-error guarantee up to
`minIUTRel`.** For every `t ∈ [t₀, t_f]`, `weightedNorm p M (measuredPredictionError xTilde x θ t)`
is `≤ Δ` whenever `W + 2 * diagRootInducedNorm p M * thetaHat ≤ Δ` and `t - t₀ ≤ minIUTRel ...`,
and strictly `< Δ` whenever `W + 2 * diagRootInducedNorm p M * thetaHat < Δ` and
`t - t₀ < minIUTRel ...`. -/
theorem weightedNorm_measuredPredictionError_le_of_le_minIUTRel {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {epsHat wHat : Fin n → ℝ} {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hqu : IsMeshQuasiUniform mesh σ h)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat ≤ Δ →
      t - t₀ ≤ minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ →
      weightedNorm p M (measuredPredictionError xTilde x θ t) ≤ Δ) ∧
    (weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat < Δ →
      t - t₀ < minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ →
      weightedNorm p M (measuredPredictionError xTilde x θ t) < Δ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have hqu' := (isMeshQuasiUniform_iff mesh σ h).mp hqu
  have hθ_nn := (lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right))
  have hv_nn := (lpVecNorm_nonneg p (v t₀)).trans (hv t₀ (left_mem_Icc.mpr mesh.left_le_right))
  have hLxM_nn : 0 ≤ (diagRootInducedNorm p M / minRootWeight p M) * Lx :=
    mul_nonneg (div_nonneg (diagRootInducedNorm_nonneg p hM_nn)
      (minRootWeight_nonneg p hM_nn)) hLx
  have hexp := weightedNorm_measuredPredictionError_le_exp_of_abs mesh hp hM_nn hLxM_nn
    hqu hx hxT (hrel.absErrorBounded hw) hx₀ hθ hv
    (fun τ hτ x₁ x₂ ↦ weightedNorm_diff_lipschitz hp_pos hLx hM hf hτ x₁ x₂ (u τ))
    hfxT_int hfx_int ht
  refine ⟨fun hΔ ht_le ↦ hexp.trans (exp_bound_le_delta_of_le_quot (sub_nonneg.mpr ht.1)
    (weightedNorm_nonneg p hM_nn _) (diagRootInducedNorm_nonneg p hM_nn) hqu'.1 hqu'.2.1
    hLxM_nn hθ_nn hv_nn hΔ (by simpa [minIUTRel_apply, mul_assoc] using ht_le)),
    fun hΔ ht_lt ↦ hexp.trans_lt (exp_bound_lt_delta_of_lt_quot (sub_nonneg.mpr ht.1)
    (weightedNorm_nonneg p hM_nn _) (diagRootInducedNorm_nonneg p hM_nn) hqu'.1 hqu'.2.1
    hLxM_nn hθ_nn hv_nn hΔ (by simpa [minIUTRel_apply, mul_assoc] using ht_lt))⟩

/-- Sub-threshold prediction error guarantee up to `minIUTRel_one_le` when `∀ i, 1 ≤ M i`. -/
theorem weightedNorm_measuredPredictionError_le_of_le_minIUTRel_one_le {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 1 ≤ M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {epsHat wHat : Fin n → ℝ} {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hqu : IsMeshQuasiUniform mesh σ h)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat < Δ)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f)
    (ht_lt : t - t₀ < minIUTRel_one_le p M epsHat wHat σ h Lx thetaHat vHat Δ) :
    weightedNorm p M (measuredPredictionError xTilde x θ t) < Δ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hqu' := (isMeshQuasiUniform_iff mesh σ h).mp hqu
  have hθ_nn := (lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right))
  have hv_nn := (lpVecNorm_nonneg p (v t₀)).trans (hv t₀ (left_mem_Icc.mpr mesh.left_le_right))
  exact (weightedNorm_measuredPredictionError_le_of_le_minIUTRel mesh hp
    (fun i ↦ zero_lt_one.trans_le (hM i)) hLx hqu hx hxT hrel hw hx₀ hθ hv hf
    hfxT_int hfx_int ht).2 hΔ (ht_lt.trans_le (minIUTRel_one_le_le_minIUTRel hp_pos hM epsHat wHat
      hqu'.1 hqu'.2.1 hLx hθ_nn hv_nn hΔ.le))

/-- **First-trigger-time lower bound.** If `t_next ∈ Ioc t₀ t_f` is a triggering time where
`Δ ≤ weightedNorm p M (measuredPredictionError xTilde x θ t_next)`, then
`minIUTRel ... ≤ t_next - t₀`. -/
theorem minIUTRel_le_sub_of_first_trigger {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {epsHat wHat : Fin n → ℝ} {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hqu : IsMeshQuasiUniform mesh σ h)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat < Δ)
    {t_next : ℝ} (ht_next : t_next ∈ Ioc t₀ t_f)
    (htrig : Δ ≤ weightedNorm p M (measuredPredictionError xTilde x θ t_next)) :
    minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ ≤ t_next - t₀ := by
  by_contra hlt; push Not at hlt
  exact ((weightedNorm_measuredPredictionError_le_of_le_minIUTRel mesh hp hM hLx hqu hx hxT
    hrel hw hx₀ hθ hv hf hfxT_int hfx_int (Ioc_subset_Icc_self ht_next)).2 hΔ hlt).not_ge htrig

/-- **Horizon-capped lower bound on `etcNextUpdateTime`.** Whenever `Δ` exceeds the baseline error
and noise margin and the event trigger eventually fires at some `t > t₀`,
`etcNextUpdateTime ... - t₀` is bounded below by `min (t_f - t₀) (minIUTRel ...)`. -/
theorem min_sub_minIUTRel_le_etcNextUpdateTime {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {epsHat wHat : Fin n → ℝ} {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hqu : IsMeshQuasiUniform mesh σ h)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat < Δ)
    (hne : {t : ℝ | 0 ≤ t ∧ t₀ < t ∧
      0 ≤ -etcTriggerResidual p M Δ (measuredPredictionError xTilde x θ t)}.Nonempty) :
    min (t_f - t₀) (minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ) ≤
      etcNextUpdateTime (fun y ↦ -etcTriggerResidual p M Δ y)
        (measuredPredictionError xTilde x θ) t₀ - t₀ := by
  have hle : min t_f (t₀ + minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ) ≤
      etcNextUpdateTime (fun y ↦ -etcTriggerResidual p M Δ y)
        (measuredPredictionError xTilde x θ) t₀ := by
    refine le_etcNextUpdateTime hne fun t _ ht₀ ht_lt ↦ ?_
    rw [lt_min_iff] at ht_lt
    have hlt_Δ := (weightedNorm_measuredPredictionError_le_of_le_minIUTRel
      mesh hp hM hLx hqu hx hxT hrel hw hx₀ hθ hv hf hfxT_int hfx_int
      ⟨ht₀.le, ht_lt.1.le⟩).2 hΔ (by linarith [ht_lt.2])
    rw [etcTriggerResidual_apply]; linarith
  have hmin : min t_f (t₀ + minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ) - t₀ =
      min (t_f - t₀) (minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ) := by
    simpa [add_sub_cancel_left] using
      (min_sub_sub_right t_f (t₀ + minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ) t₀).symm
  linarith

/-- **Guaranteed minimum inter-update time for `etcNextUpdateTime`.** Whenever `Δ` exceeds the
baseline error and noise margin and an event trigger occurs at some `t_upd ∈ Ioc t₀ t_f` with
`0 ≤ t_upd`, `etcNextUpdateTime ... - t₀` is at least `minIUTRel ...`. -/
theorem minIUTRel_le_etcNextUpdateTime {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {epsHat wHat : Fin n → ℝ} {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hqu : IsMeshQuasiUniform mesh σ h)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat < Δ)
    {t_upd : ℝ} (ht_upd : t_upd ∈ Ioc t₀ t_f) (ht_upd_nonneg : 0 ≤ t_upd)
    (htrig : Δ ≤ weightedNorm p M (measuredPredictionError xTilde x θ t_upd)) :
    minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ ≤
      etcNextUpdateTime (fun y ↦ -etcTriggerResidual p M Δ y)
        (measuredPredictionError xTilde x θ) t₀ - t₀ :=
  le_etcNextUpdateTime_of_sub_lt
    (fun _ ht ht_lt ↦ (weightedNorm_measuredPredictionError_le_of_le_minIUTRel
      mesh hp hM hLx hqu hx hxT hrel hw hx₀ hθ hv hf hfxT_int hfx_int ht).2 hΔ ht_lt)
    ht_upd ht_upd_nonneg htrig

/-- **Maximum relative error specialization.** When every segment satisfies
`maxRelLocalError mesh f xTilde u k ≤ epsMax`, `minIUTMaxRel` bounds the pre-trigger prediction
error and lower-bounds `etcNextUpdateTime`. -/
theorem minIUTMaxRel_spec {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {wHat : Fin n → ℝ} {epsMax σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hqu : IsMeshQuasiUniform mesh σ h)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hmax : ∀ k : Fin K, maxRelLocalError mesh f xTilde u k ≤ epsMax)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsMax) +
      2 * diagRootInducedNorm p M * thetaHat < Δ) :
    (∀ t ∈ Icc t₀ t_f, t - t₀ < minIUTMaxRel p M wHat epsMax σ h Lx thetaHat vHat Δ →
      weightedNorm p M (measuredPredictionError xTilde x θ t) < Δ) ∧
    (∀ t_upd ∈ Ioc t₀ t_f, 0 ≤ t_upd →
      Δ ≤ weightedNorm p M (measuredPredictionError xTilde x θ t_upd) →
      minIUTMaxRel p M wHat epsMax σ h Lx thetaHat vHat Δ ≤
        etcNextUpdateTime (fun y ↦ -etcTriggerResidual p M Δ y)
          (measuredPredictionError xTilde x θ) t₀ - t₀) := by
  have hrel : RelErrorBounded mesh f xTilde u (fun _ ↦ epsMax) := fun k i ↦
    (relLocalError_le_maxRelLocalError mesh f xTilde u k i).trans (hmax k)
  exact ⟨fun _ ht ht_lt ↦ (weightedNorm_measuredPredictionError_le_of_le_minIUTRel
      mesh hp hM hLx hqu hx hxT hrel hw hx₀ hθ hv hf hfxT_int hfx_int ht).2 hΔ ht_lt,
    fun _ ht_upd ht_upd_nonneg htrig ↦ minIUTRel_le_etcNextUpdateTime
      mesh hp hM hLx hqu hx hxT hrel hw hx₀ hθ hv hf hfxT_int hfx_int hΔ
      ht_upd ht_upd_nonneg htrig⟩

/-- **Corollary 1 (`cor:absoluteMinIUT`, eq. 19 repaired): Absolute local error specialization.**
When segment quadrature residuals satisfy `AbsErrorBounded mesh f xTilde u etaHat`, `minIUTAbs`
(equal to `minIUTRel` at `wHat = 0`) provides the sub-threshold prediction-error bounds and
`etcNextUpdateTime` lower bound. -/
theorem minIUTAbs_spec {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {etaHat : Fin n → ℝ} {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hqu : IsMeshQuasiUniform mesh σ h)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (habs : AbsErrorBounded mesh f xTilde u etaHat)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) :
    (weightedNorm p M etaHat + 2 * diagRootInducedNorm p M * thetaHat ≤ Δ →
      ∀ t ∈ Icc t₀ t_f, t - t₀ ≤ minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ →
      weightedNorm p M (measuredPredictionError xTilde x θ t) ≤ Δ) ∧
    (weightedNorm p M etaHat + 2 * diagRootInducedNorm p M * thetaHat < Δ →
      ∀ t ∈ Icc t₀ t_f, t - t₀ < minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ →
      weightedNorm p M (measuredPredictionError xTilde x θ t) < Δ) ∧
    (weightedNorm p M etaHat + 2 * diagRootInducedNorm p M * thetaHat < Δ →
      ∀ t_upd ∈ Ioc t₀ t_f, 0 ≤ t_upd →
      Δ ≤ weightedNorm p M (measuredPredictionError xTilde x θ t_upd) →
      minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ ≤
        etcNextUpdateTime (fun y ↦ -etcTriggerResidual p M Δ y)
          (measuredPredictionError xTilde x θ) t₀ - t₀) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have hqu' := (isMeshQuasiUniform_iff mesh σ h).mp hqu
  have hθ_nn := (lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right))
  have hv_nn := (lpVecNorm_nonneg p (v t₀)).trans (hv t₀ (left_mem_Icc.mpr mesh.left_le_right))
  have hLxM_nn : 0 ≤ (diagRootInducedNorm p M / minRootWeight p M) * Lx :=
    mul_nonneg (div_nonneg (diagRootInducedNorm_nonneg p hM_nn)
      (minRootWeight_nonneg p hM_nn)) hLx
  have hlt_fn : weightedNorm p M etaHat + 2 * diagRootInducedNorm p M * thetaHat < Δ →
      ∀ t ∈ Icc t₀ t_f, t - t₀ < minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ →
      weightedNorm p M (measuredPredictionError xTilde x θ t) < Δ := fun hΔ t ht ht_lt ↦
    (weightedNorm_measuredPredictionError_le_exp_of_abs mesh hp hM_nn hLxM_nn hqu hx hxT habs
      hx₀ hθ hv (fun τ hτ x₁ x₂ ↦ weightedNorm_diff_lipschitz hp_pos hLx hM hf hτ x₁ x₂ (u τ))
      hfxT_int hfx_int ht).trans_lt (exp_bound_lt_delta_of_lt_quot (sub_nonneg.mpr ht.1)
      (weightedNorm_nonneg p hM_nn _) (diagRootInducedNorm_nonneg p hM_nn) hqu'.1 hqu'.2.1
      hLxM_nn hθ_nn hv_nn hΔ (by simpa [minIUTAbs_apply, mul_assoc] using ht_lt))
  refine ⟨fun hΔ t ht ht_le ↦ (weightedNorm_measuredPredictionError_le_exp_of_abs mesh hp hM_nn
    hLxM_nn hqu hx hxT habs hx₀ hθ hv
    (fun τ hτ x₁ x₂ ↦ weightedNorm_diff_lipschitz hp_pos hLx hM hf hτ x₁ x₂ (u τ))
    hfxT_int hfx_int ht).trans (exp_bound_le_delta_of_le_quot (sub_nonneg.mpr ht.1)
    (weightedNorm_nonneg p hM_nn _) (diagRootInducedNorm_nonneg p hM_nn) hqu'.1 hqu'.2.1
    hLxM_nn hθ_nn hv_nn hΔ (by simpa [minIUTAbs_apply, mul_assoc] using ht_le)),
    hlt_fn, fun hΔ _ ht_upd ht_upd_nn htrig ↦
      le_etcNextUpdateTime_of_sub_lt (hlt_fn hΔ) ht_upd ht_upd_nn htrig⟩

end MinIUTTheorems

/-! ### 3. Nodal scaling weight bounds -/

section ScalingWeightBounds

private lemma abs_le_max_abs_of_mem_Icc {a z b : ℝ} (haz : a ≤ z) (hzb : z ≤ b) :
    |z| ≤ max |a| |b| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans haz),
    hzb.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- Each coordinate's absolute value is bounded above by the unweighted $\ell^p$ norm for
`0 < p`. -/
theorem abs_coord_le_lpVecNorm {n : ℕ} {p : ℝ} (hp : 0 < p) (y : Fin n → ℝ) (i : Fin n) :
    |y i| ≤ lpVecNorm p y := by
  rw [lpVecNorm_def, weightedLpNorm_def]
  have hterm : |y i| ^ p ≤ ∑ k : Fin n, (1 : ℝ) * |y k| ^ p := by
    have hi := Finset.single_le_sum (f := fun k : Fin n ↦ (1 : ℝ) * |y k| ^ p)
      (fun k _ ↦ mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ i)
    simpa only [one_mul] using hi
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hterm
    (one_div_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow

/-- Unweighted $\ell^p$ norm bound from coordinatewise uniform bounds `∀ k, |z k| ≤ B` for
`0 < p`. -/
theorem lpVecNorm_le_of_coord_abs_le {n : ℕ} {p : ℝ} (hp : 0 < p) (z : Fin n → ℝ) {B : ℝ}
    (hB : ∀ k : Fin n, |z k| ≤ B) :
    lpVecNorm p z ≤ (n : ℝ) ^ (1 / p) * B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lpVecNorm_def, weightedLpNorm_def, Real.zero_rpow (inv_ne_zero hp.ne')]
  · have hB_nonneg : 0 ≤ B := (abs_nonneg (z ⟨0, hn⟩)).trans (hB ⟨0, hn⟩)
    rw [lpVecNorm_def, weightedLpNorm_def]
    have hsum_le : ∑ k : Fin n, (1 : ℝ) * |z k| ^ p ≤ (n : ℝ) * B ^ p := by
      calc ∑ k : Fin n, (1 : ℝ) * |z k| ^ p
          = ∑ k : Fin n, |z k| ^ p := by simp
        _ ≤ ∑ _k : Fin n, B ^ p :=
            Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hB k) hp.le
        _ = (n : ℝ) * B ^ p := by simp [nsmul_eq_mul]
    have hsum_nonneg : 0 ≤ ∑ k : Fin n, (1 : ℝ) * |z k| ^ p :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
    have hrpow := Real.rpow_le_rpow hsum_nonneg hsum_le (one_div_nonneg.mpr hp.le)
    rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hB_nonneg p),
      ← Real.rpow_mul hB_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
    exact hrpow

/-- **Nodal scaling bound from state and derivative box constraints.** If `xTilde · i` and its
derivative lie in `[xLo, xHi]` and `[dxLo, dxHi]` at all mesh nodes, then
`relErrorScale mesh xTilde i ≤ max (max |xLo| |xHi|) (max |dxLo| |dxHi|)`. -/
theorem relErrorScale_le_of_state_and_deriv_bounds {K n : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (xTilde : ℝ → (Fin n → ℝ)) (i : Fin n)
    {xLo xHi dxLo dxHi : ℝ}
    (hx_bnd : ∀ j : Fin (K + 1), xLo ≤ xTilde (mesh.nodes j) i ∧ xTilde (mesh.nodes j) i ≤ xHi)
    (hdx_bnd : ∀ j : Fin (K + 1),
      dxLo ≤ deriv (fun s ↦ xTilde s i) (mesh.nodes j) ∧
        deriv (fun s ↦ xTilde s i) (mesh.nodes j) ≤ dxHi) :
    relErrorScale mesh xTilde i ≤ max (max |xLo| |xHi|) (max |dxLo| |dxHi|) := by
  rw [relErrorScale_apply, Finset.sup'_le_iff]
  intro j _
  exact max_le
    ((abs_le_max_abs_of_mem_Icc (hdx_bnd j).1 (hdx_bnd j).2).trans (le_max_right _ _))
    ((abs_le_max_abs_of_mem_Icc (hx_bnd j).1 (hx_bnd j).2).trans (le_max_left _ _))

/-- **Nodal scaling bound at an equilibrium origin without derivative box constraints.** When `f`
is `Lx`-Lipschitz in state (`0 ≤ Lx`), vanishes at `0` at every mesh node, and agrees with
`deriv (fun s ↦ xTilde s i)` at every mesh node, coordinatewise state box bounds `[xLo, xHi]`
imply `relErrorScale mesh xTilde i ≤
max (max |xLo| |xHi|) (max (Lx * n ^ (1 / p) * |xLo|) (Lx * n ^ (1 / p) * |xHi|))`. -/
theorem relErrorScale_le_of_state_bounds_of_equilibrium {K n m : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p Lx : ℝ} (hp : 0 < p) (hLx : 0 ≤ Lx)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (i : Fin n)
    (hf : IsStateLipschitz p Lx f t₀ t_f)
    (heq : ∀ j : Fin (K + 1), f (mesh.nodes j) 0 (u (mesh.nodes j)) = 0)
    (hcol : ∀ j : Fin (K + 1),
      deriv (fun s ↦ xTilde s i) (mesh.nodes j) =
        f (mesh.nodes j) (xTilde (mesh.nodes j)) (u (mesh.nodes j)) i)
    {xLo xHi : ℝ}
    (hx_bnd : ∀ j : Fin (K + 1), ∀ k : Fin n,
      xLo ≤ xTilde (mesh.nodes j) k ∧ xTilde (mesh.nodes j) k ≤ xHi) :
    relErrorScale mesh xTilde i ≤
      max (max |xLo| |xHi|)
        (max (Lx * (n : ℝ) ^ (1 / p) * |xLo|) (Lx * (n : ℝ) ^ (1 / p) * |xHi|)) := by
  have hc_nonneg : 0 ≤ Lx * (n : ℝ) ^ (1 / p) :=
    mul_nonneg hLx (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [relErrorScale_apply, Finset.sup'_le_iff]
  intro j _
  have hstate : |xTilde (mesh.nodes j) i| ≤ max |xLo| |xHi| :=
    abs_le_max_abs_of_mem_Icc (hx_bnd j i).1 (hx_bnd j i).2
  have hderiv : |deriv (fun s ↦ xTilde s i) (mesh.nodes j)| ≤
      max (Lx * (n : ℝ) ^ (1 / p) * |xLo|) (Lx * (n : ℝ) ^ (1 / p) * |xHi|) := by
    have hdiff_eq : deriv (fun s ↦ xTilde s i) (mesh.nodes j) =
        (f (mesh.nodes j) (xTilde (mesh.nodes j)) (u (mesh.nodes j)) -
          f (mesh.nodes j) 0 (u (mesh.nodes j))) i := by
      rw [Pi.sub_apply, heq j, Pi.zero_apply, sub_zero, hcol j]
    have h1 := abs_coord_le_lpVecNorm hp
      (f (mesh.nodes j) (xTilde (mesh.nodes j)) (u (mesh.nodes j)) -
        f (mesh.nodes j) 0 (u (mesh.nodes j))) i
    have h2 := hf (mesh.nodes j) (mesh.nodes_mem_Icc j)
      (xTilde (mesh.nodes j)) 0 (u (mesh.nodes j))
    rw [sub_zero] at h2
    have h3 := lpVecNorm_le_of_coord_abs_le hp (xTilde (mesh.nodes j))
      fun k ↦ abs_le_max_abs_of_mem_Icc (hx_bnd j k).1 (hx_bnd j k).2
    have h4 : Lx * lpVecNorm p (xTilde (mesh.nodes j)) ≤
        (Lx * (n : ℝ) ^ (1 / p)) * max |xLo| |xHi| :=
      (mul_le_mul_of_nonneg_left h3 hLx).trans_eq (by ring)
    rw [← hdiff_eq] at h1
    rw [← mul_max_of_nonneg |xLo| |xHi| hc_nonneg]
    exact h1.trans (h2.trans h4)
  exact max_le (hderiv.trans (le_max_right _ _)) (hstate.trans (le_max_left _ _))

/-- Scalar (`n = 1`) equilibrium nodal scaling bound where `1 ^ (1 / p) = 1`. -/
theorem relErrorScale_le_of_state_bounds_of_equilibrium_dim_one {K m : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p Lx : ℝ} (hp : 0 < p) (hLx : 0 ≤ Lx)
    {f : ℝ → (Fin 1 → ℝ) → (Fin m → ℝ) → (Fin 1 → ℝ)}
    (xTilde : ℝ → (Fin 1 → ℝ)) (u : ℝ → (Fin m → ℝ)) (i : Fin 1)
    (hf : IsStateLipschitz p Lx f t₀ t_f)
    (heq : ∀ j : Fin (K + 1), f (mesh.nodes j) 0 (u (mesh.nodes j)) = 0)
    (hcol : ∀ j : Fin (K + 1),
      deriv (fun s ↦ xTilde s i) (mesh.nodes j) =
        f (mesh.nodes j) (xTilde (mesh.nodes j)) (u (mesh.nodes j)) i)
    {xLo xHi : ℝ}
    (hx_bnd : ∀ j : Fin (K + 1), xLo ≤ xTilde (mesh.nodes j) 0 ∧ xTilde (mesh.nodes j) 0 ≤ xHi) :
    relErrorScale mesh xTilde i ≤
      max (max |xLo| |xHi|) (max (Lx * |xLo|) (Lx * |xHi|)) := by
  have h := relErrorScale_le_of_state_bounds_of_equilibrium mesh hp hLx xTilde u i hf heq hcol
    (fun j k ↦ by obtain rfl := Fin.eq_zero k; exact hx_bnd j)
  simpa only [Nat.cast_one, Real.one_rpow, mul_one] using h

end ScalingWeightBounds

/-! ### 4. Non-vacuity witness and source-errata counterexample -/

section WitnessAndCounterexamples

/-- Concrete non-vacuity witness on a 2-state perturbed linear-exponential system over `[0, 1]`
with diagonal weights `M = ![1, 2]` and `p = 1`: verifies all trajectory, mesh, piecewise-linear,
collocation, relative/absolute error, Lipschitz, and noise hypotheses and shows strict positivity
of `minIUTRel`, `minIUTRel_one_le`, `minIUTMaxRel`, and `minIUTAbs`. -/
theorem witness_minIUT_positive :
    let mesh := Mesh.uniform 2 (by omega) 0 1 (by norm_num)
    let M : Fin 2 → ℝ := ![1, 2]
    let f : ℝ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun _ x u ↦ ![-x 0 + u 0, -x 1]
    let x : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 / 20 + (19 / 20) * Real.exp (-t), Real.exp (-t)]
    let xTilde : ℝ → (Fin 2 → ℝ) := fun t ↦ ![21 / 20 - (21 / 20) * t, 1 - t]
    let θ : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![1 / 20, 0]
    let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ ![0]
    let v : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![1 / 20, 0]
    let epsHat : Fin 2 → ℝ := ![1, 1]
    let wHat : Fin 2 → ℝ := ![3, 3]
    let etaHat : Fin 2 → ℝ := ![1, 1]
    IsMeshQuasiUniform mesh 1 (1 / 2) ∧
    IsPlantTrajectory f x u v 0 1 ∅ ∧
    IsPiecewisePolyOnMesh mesh 1 xTilde ∧
    IsCollocatedOn mesh (fun k ↦ if k = 0 then {0} else ∅) f xTilde u ∧
    RelErrorBounded mesh f xTilde u epsHat ∧
    (∀ i : Fin 2, relErrorScale mesh xTilde i ≤ wHat i) ∧
    AbsErrorBounded mesh f xTilde u etaHat ∧
    IsBoundedSignal 1 (1 / 10) θ 0 1 ∧
    IsBoundedSignal 1 (1 / 10) v 0 1 ∧
    IsStateLipschitz 1 1 f 0 1 ∧
    xTilde 0 = measuredState x θ 0 ∧
    0 < minIUTRel 1 M epsHat wHat 1 (1 / 2) 1 (1 / 10) (1 / 10) 20 ∧
    0 < minIUTRel_one_le 1 M epsHat wHat 1 (1 / 2) 1 (1 / 10) (1 / 10) 20 ∧
    0 < minIUTMaxRel 1 M wHat 1 1 (1 / 2) 1 (1 / 10) (1 / 10) 20 ∧
    0 < minIUTAbs 1 M etaHat 1 (1 / 2) 1 (1 / 10) (1 / 10) 20 := by
  intro mesh M f x xTilde θ u v epsHat wHat etaHat
  have hM_pos : ∀ i : Fin 2, 0 < M i := fun i ↦ by fin_cases i <;> norm_num [M]
  have hqu : IsMeshQuasiUniform mesh 1 (1 / 2) := by
    rw [isMeshQuasiUniform_def]
    have h0 := Mesh.isQuasiUniform_uniform 2 (by omega) 0 1 (by norm_num)
    have hstep : ((1 : ℝ) - 0) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rwa [hstep] at h0
  have hx_deriv : ∀ t : ℝ, ∀ i : Fin 2,
      HasDerivAt (fun s ↦ x s i) (f t (x t) (u t) i + v t i) t := by
    intro t i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ((hasDerivAt_const t (1 / 20 : ℝ)).add
        ((hasDerivAt_id t).neg.exp.const_mul (19 / 20 : ℝ))).congr_deriv ?_
      simp [f, x, u, v]
    · refine (hasDerivAt_id t).neg.exp.congr_deriv ?_
      simp [f, x, v]
  have hx_int : ∀ i : Fin 2, IntervalIntegrable (fun t ↦ deriv (fun s ↦ x s i) t) volume 0 1 := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hfn : (fun t ↦ deriv (fun s ↦ x s 0) t) = fun t ↦ -(19 / 20 : ℝ) * Real.exp (-t) := by
        ext t; exact (hx_deriv t 0).deriv.trans (by simp [f, x, u, v])
      rw [hfn]
      exact ((Real.continuous_exp.comp continuous_neg).const_mul _).intervalIntegrable 0 1
    · have hfn : (fun t ↦ deriv (fun s ↦ x s 1) t) = fun t ↦ -Real.exp (-t) := by
        ext t; exact (hx_deriv t 1).deriv.trans (by simp [f, x, v])
      rw [hfn]
      exact (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 1
  have hx_traj : IsPlantTrajectory f x u v 0 1 ∅ := by
    refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t _ ↦ hx_deriv t, hx_int⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact (continuous_const.add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).continuousOn
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hxT_poly : IsPiecewisePolyOnMesh mesh 1 xTilde := by
    intro _ i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact ⟨Polynomial.C (-(21 / 20 : ℝ)) * Polynomial.X + Polynomial.C (21 / 20),
        Polynomial.natDegree_linear_le, fun t _ ↦ by simp [xTilde]; ring⟩
    · exact ⟨Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 1,
        Polynomial.natDegree_linear_le, fun t _ ↦ by simp [xTilde]; ring⟩
  have hxT_deriv0 : ∀ t : ℝ, deriv (fun s ↦ xTilde s 0) t = -(21 / 20) := fun t ↦
    ((hasDerivAt_const t (21 / 20 : ℝ)).sub
      ((hasDerivAt_id t).const_mul (21 / 20 : ℝ))).deriv.trans (by norm_num)
  have hxT_deriv1 : ∀ t : ℝ, deriv (fun s ↦ xTilde s 1) t = -1 := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).deriv.trans (by norm_num)
  have hcol : IsCollocatedOn mesh (fun k ↦ if k = 0 then {0} else ∅) f xTilde u := by
    refine ⟨fun k t ht ↦ ?_, fun k t ht i ↦ ?_⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · simp only [↓reduceIte, Finset.mem_singleton] at ht; subst ht
        have h0 : mesh.leftNode 0 = 0 := mesh.left_eq
        have hle := mesh.leftNode_le_rightNode 0; rw [h0] at hle; exact ⟨h0.le, hle⟩
      · simp at ht
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · simp only [↓reduceIte, Finset.mem_singleton] at ht; subst ht
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · rw [hxT_deriv0]; simp [f, xTilde, u]
        · rw [hxT_deriv1]; simp [f, xTilde, u]
      · simp at ht
  have hw_bnd : ∀ i : Fin 2, relErrorScale mesh xTilde i ≤ wHat i := by
    intro i; rw [relErrorScale_apply, Finset.sup'_le_iff]; intro j _
    obtain ⟨hj0, hj1⟩ := mem_Icc.mp (mesh.nodes_mem_Icc j)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [hxT_deriv0]
      dsimp only [xTilde, wHat, Matrix.cons_val_zero]
      exact max_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [hxT_deriv1]
      dsimp only [xTilde, wHat, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact max_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have habs_bnd : AbsErrorBounded mesh f xTilde u etaHat := by
    intro k i; rw [quadratureError_def]
    have hseg_eq : mesh.segLen k = 1 / 2 :=
      (Mesh.uniform_segLen 2 (by omega) 0 1 (by norm_num) k).trans (by norm_num)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hres : ∀ τ ∈ Icc (mesh.leftNode k) (mesh.rightNode k),
          |odeResidual f xTilde u τ 0| ≤ 21 / 20 := fun τ hτ ↦ by
        have hτ_mem := mesh.Icc_seg_subset_Icc k hτ
        rw [odeResidual_apply, hxT_deriv0]
        simp only [f, xTilde, u, Matrix.cons_val_zero]
        have heq : -(21 / 20 : ℝ) - (-(21 / 20 - 21 / 20 * τ) + 0) = -(21 / 20) * τ := by ring
        rw [heq, abs_mul, abs_of_neg (by norm_num), abs_of_nonneg hτ_mem.1]
        nlinarith [hτ_mem.2]
      have hint0 : IntervalIntegrable (fun τ ↦ |odeResidual f xTilde u τ 0|) volume
          (mesh.leftNode k) (mesh.rightNode k) := by
        have hfn : (fun τ ↦ |odeResidual f xTilde u τ 0|) = fun τ ↦ |-(21 / 20 : ℝ) * τ| :=
          funext fun τ ↦ congrArg abs (by
            rw [odeResidual_apply, hxT_deriv0]; simp [f, xTilde, u]; ring)
        rw [hfn]; exact (continuous_const.mul continuous_id).abs.intervalIntegrable _ _
      have hq := segQuadratureError_le_segLen_mul hres hint0
      rw [hseg_eq] at hq
      exact hq.trans (by norm_num [etaHat])
    · have hres : ∀ τ ∈ Icc (mesh.leftNode k) (mesh.rightNode k),
          |odeResidual f xTilde u τ 1| ≤ 1 := fun τ hτ ↦ by
        have hτ_mem := mesh.Icc_seg_subset_Icc k hτ
        rw [odeResidual_apply, hxT_deriv1]
        simp only [f, xTilde, Matrix.cons_val_one, Matrix.cons_val_zero]
        have heq : (-1 : ℝ) - -(1 - τ) = -τ := by ring
        rw [heq, abs_neg, abs_of_nonneg hτ_mem.1]; exact hτ_mem.2
      have hint1 : IntervalIntegrable (fun τ ↦ |odeResidual f xTilde u τ 1|) volume
          (mesh.leftNode k) (mesh.rightNode k) := by
        have hfn : (fun τ ↦ |odeResidual f xTilde u τ 1|) = fun τ ↦ |-τ| :=
          funext fun τ ↦ congrArg abs (by
            rw [odeResidual_apply, hxT_deriv1]; simp [f, xTilde]; ring)
        rw [hfn]; exact continuous_neg.abs.intervalIntegrable _ _
      have hq := segQuadratureError_le_segLen_mul hres hint1
      rw [hseg_eq] at hq
      exact hq.trans (by norm_num [etaHat])
  have hrel_bnd : RelErrorBounded mesh f xTilde u epsHat := by
    intro k i
    rw [relLocalError_apply, div_le_iff₀ (relErrorScale_add_one_pos mesh xTilde i)]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact (habs_bnd k 0).trans (by simp [etaHat, epsHat])
    · exact (habs_bnd k 1).trans (by simp [etaHat, epsHat])
  have hθ_bnd : IsBoundedSignal 1 (1 / 10) θ 0 1 := fun t _ ↦ by
    rw [lpVecNorm_def, weightedLpNorm_def]; simp [θ]; norm_num
  have hv_bnd : IsBoundedSignal 1 (1 / 10) v 0 1 := fun t _ ↦ by
    rw [lpVecNorm_def, weightedLpNorm_def]; simp [v]; norm_num
  have hf_lip : IsStateLipschitz 1 1 f 0 1 := fun t _ x₁ x₂ u_val ↦ by
    have hsub : f t x₁ u_val - f t x₂ u_val = -(x₁ - x₂) := by
      ext i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · simp [f]; ring
      · simp [f]; ring
    rw [hsub, lpVecNorm_neg, one_mul]
  have hx₀ : xTilde 0 = measuredState x θ 0 := by
    ext i
    rw [measuredState_apply]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [xTilde, x, θ]; norm_num
    · simp [xTilde, x, θ]
  have hroot_le : diagRootInducedNorm 1 M ≤ 2 := by
    rw [diagRootInducedNorm_def, Finset.sup'_le_iff]
    intro i _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · norm_num [M]
    · norm_num [M]
  have hWrel_le : weightedNorm 1 M (fun i ↦ (wHat i + 1) * epsHat i) ≤ 12 := by
    rw [weightedNorm_def, weightedLpNorm_def]; simp [M, wHat, epsHat]; norm_num
  have hWabs_le : weightedNorm 1 M etaHat ≤ 3 := by
    rw [weightedNorm_def, weightedLpNorm_def]; simp [M, etaHat]; norm_num
  have hΔ_rel : weightedNorm 1 M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm 1 M * (1 / 10) < 20 := by nlinarith
  have hΔ_max : weightedNorm 1 M (fun i ↦ (wHat i + 1) * (1 : ℝ)) +
      2 * diagRootInducedNorm 1 M * (1 / 10) < 20 := by
    have hWmax : weightedNorm 1 M (fun i ↦ (wHat i + 1) * (1 : ℝ)) ≤ 12 := by
      rw [weightedNorm_def, weightedLpNorm_def]; simp [M, wHat]; norm_num
    nlinarith
  have hΔ_abs : weightedNorm 1 M etaHat + 2 * diagRootInducedNorm 1 M * (1 / 10) < 20 := by
    nlinarith
  have hnd : 0 < (1 : ℝ) * 20 + 1 / 10 := by norm_num
  exact ⟨hqu, hx_traj, hxT_poly, hcol, hrel_bnd, hw_bnd, habs_bnd, hθ_bnd, hv_bnd, hf_lip, hx₀,
    minIUTRel_pos hM_pos epsHat wHat (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) hΔ_rel (Or.inr hnd),
    minIUTRel_one_le_pos hM_pos epsHat wHat (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) hΔ_rel (Or.inr hnd),
    minIUTMaxRel_pos hM_pos wHat (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) hΔ_max (Or.inr hnd),
    minIUTAbs_pos hM_pos etaHat (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) hΔ_abs (Or.inr hnd)⟩

/-- **Counterexample to the literal `+ 2 ‖M‖ θ̂` numerator sign in `th:MinIUTRel` and
`cor:absoluteMinIUT`.** On the 1D system `ẋ = 0`, `y(t) = -2/5 + θ(t)` with `θ(0) = 2/5`,
`θ(t) = -2/5` (`t ≠ 0`), `x̃(t) = t / 2`, `M = ![1]`, `p = 1`, `σ = 1`, `h = 1`, `L_x = 0`,
`v̂ = 0`, `θ̂ = 2/5`, `η̂ = ![1/2]`, `ε̂ = ![1/6]`, `ŵ = ![2]`, and `Δ = 7/5`, all standing and
local hypotheses hold, the literal `+ 2 ‖M‖ θ̂` formula evaluates to `17 / 5 = 3.4`, yet the
event trigger fires at `t = 6 / 5 = 1.2 < 3.4` (`weightedNorm = 7 / 5 = Δ`) and strictly exceeds
`Δ` at `t = 13 / 10 = 1.3 < 3.4` (`weightedNorm = 29 / 20 > 7 / 5`), whereas the repaired
formula evaluates to `1 / 5 = 0.2` and holds on `[0, 1 / 5]`. -/
theorem counterexample_literal_th1_cor1_numerator_sign :
    let mesh := Mesh.uniform 4 (by omega) 0 4 (by norm_num)
    let M : Fin 1 → ℝ := ![1]
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ ![0]
    let x : ℝ → (Fin 1 → ℝ) := fun _ ↦ ![-(2 / 5)]
    let θ : ℝ → (Fin 1 → ℝ) := fun t ↦ if t = 0 then ![2 / 5] else ![-(2 / 5)]
    let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![t / 2]
    let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ ![0]
    let v : ℝ → (Fin 1 → ℝ) := fun _ ↦ ![0]
    let etaHat : Fin 1 → ℝ := ![1 / 2]
    let epsHat : Fin 1 → ℝ := ![1 / 6]
    let wHat : Fin 1 → ℝ := ![2]
    let thetaHat : ℝ := 2 / 5
    let Δ : ℝ := 7 / 5
    let literalFormula : ℝ :=
      (Δ - weightedNorm 1 M etaHat + 2 * diagRootInducedNorm 1 M * thetaHat) /
        (weightedNorm 1 M etaHat / (1 * 1) + diagRootInducedNorm 1 M * (0 * Δ + 0))
    IsMeshQuasiUniform mesh 1 1 ∧
    IsPlantTrajectory f x u v 0 4 ∅ ∧
    IsPiecewisePolyOnMesh mesh 1 xTilde ∧
    IsCollocatedOn mesh (fun _ ↦ ∅) f xTilde u ∧
    AbsErrorBounded mesh f xTilde u etaHat ∧
    RelErrorBounded mesh f xTilde u epsHat ∧
    (∀ i : Fin 1, relErrorScale mesh xTilde i ≤ wHat i) ∧
    IsBoundedSignal 1 thetaHat θ 0 4 ∧
    IsBoundedSignal 1 0 v 0 4 ∧
    IsStateLipschitz 1 0 f 0 4 ∧
    xTilde 0 = measuredState x θ 0 ∧
    weightedNorm 1 M etaHat + 2 * diagRootInducedNorm 1 M * thetaHat < Δ ∧
    weightedNorm 1 M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm 1 M * thetaHat < Δ ∧
    literalFormula = 17 / 5 ∧
    (6 / 5 : ℝ) < literalFormula ∧
    weightedNorm 1 M (measuredPredictionError xTilde x θ (6 / 5)) = Δ ∧
    (13 / 10 : ℝ) < literalFormula ∧
    Δ < weightedNorm 1 M (measuredPredictionError xTilde x θ (13 / 10)) ∧
    minIUTAbs 1 M etaHat 1 1 0 thetaHat 0 Δ = 1 / 5 ∧
    minIUTRel 1 M epsHat wHat 1 1 0 thetaHat 0 Δ = 1 / 5 ∧
    (∀ τ ∈ Icc (0 : ℝ) (1 / 5),
      weightedNorm 1 M (measuredPredictionError xTilde x θ τ) ≤ Δ) := by
  intro mesh M f x θ xTilde u v etaHat epsHat wHat thetaHat Δ literalFormula
  have hqu : IsMeshQuasiUniform mesh 1 1 := by
    rw [isMeshQuasiUniform_def]
    have h0 := Mesh.isQuasiUniform_uniform 4 (by omega) 0 4 (by norm_num)
    have hstep : ((4 : ℝ) - 0) / ((4 : ℕ) : ℝ) = 1 := by norm_num
    rwa [hstep] at h0
  have hx_deriv : ∀ t : ℝ, ∀ i : Fin 1,
      HasDerivAt (fun s ↦ x s i) (f t (x t) (u t) i + v t i) t := by
    intro t i; obtain rfl := Fin.eq_zero i
    simpa [f, x, u, v] using hasDerivAt_const t (-(2 / 5 : ℝ))
  have hx_int : ∀ i : Fin 1, IntervalIntegrable (fun t ↦ deriv (fun s ↦ x s i) t) volume 0 4 := by
    intro i; obtain rfl := Fin.eq_zero i
    have hfn : (fun t ↦ deriv (fun s ↦ x s 0) t) = fun _ ↦ 0 := by
      ext t; exact (hx_deriv t 0).deriv.trans (by simp [f, u, v])
    rw [hfn]; exact intervalIntegrable_const
  have hx_traj : IsPlantTrajectory f x u v 0 4 ∅ :=
    ⟨continuousOn_const, fun t _ ↦ hx_deriv t, hx_int⟩
  have hxT_poly : IsPiecewisePolyOnMesh mesh 1 xTilde := by
    intro _ i; obtain rfl := Fin.eq_zero i
    exact ⟨Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C 0,
      Polynomial.natDegree_linear_le, fun t _ ↦ by simp [xTilde]; ring⟩
  have hcol : IsCollocatedOn mesh (fun _ ↦ ∅) f xTilde u :=
    ⟨fun _ _ ht ↦ False.elim (Finset.notMem_empty _ ht),
      fun _ _ ht ↦ False.elim (Finset.notMem_empty _ ht)⟩
  have hxT_deriv0 : ∀ t : ℝ, deriv (fun s ↦ xTilde s 0) t = 1 / 2 := fun t ↦
    ((hasDerivAt_id t).div_const (2 : ℝ)).deriv.trans (by norm_num)
  have habs_bnd : AbsErrorBounded mesh f xTilde u etaHat := by
    intro k i; obtain rfl := Fin.eq_zero i
    rw [quadratureError_def]
    have hseg_eq : mesh.segLen k = 1 :=
      (Mesh.uniform_segLen 4 (by omega) 0 4 (by norm_num) k).trans (by norm_num)
    have hres : ∀ τ ∈ Icc (mesh.leftNode k) (mesh.rightNode k),
        |odeResidual f xTilde u τ 0| ≤ 1 / 2 := fun τ _ ↦ by
      rw [odeResidual_apply, hxT_deriv0]; simp [f]
    have hint0 : IntervalIntegrable (fun τ ↦ |odeResidual f xTilde u τ 0|) volume
        (mesh.leftNode k) (mesh.rightNode k) := by
      have hfn : (fun τ ↦ |odeResidual f xTilde u τ 0|) = fun _ ↦ (1 / 2 : ℝ) :=
        funext fun τ ↦ by rw [odeResidual_apply, hxT_deriv0]; simp [f]
      rw [hfn]; exact intervalIntegrable_const
    have hq := segQuadratureError_le_segLen_mul hres hint0
    rw [hseg_eq] at hq
    exact hq.trans (by norm_num [etaHat])
  have hw_bnd : ∀ i : Fin 1, relErrorScale mesh xTilde i ≤ wHat i := by
    intro i; obtain rfl := Fin.eq_zero i
    rw [relErrorScale_apply, Finset.sup'_le_iff]; intro j _
    obtain ⟨hj0, hj1⟩ := mem_Icc.mp (mesh.nodes_mem_Icc j)
    rw [hxT_deriv0]
    dsimp only [xTilde, wHat, Matrix.cons_val_zero]
    exact max_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hrel_bnd : RelErrorBounded mesh f xTilde u epsHat := by
    intro k i; obtain rfl := Fin.eq_zero i
    rw [relLocalError_apply, div_le_iff₀ (relErrorScale_add_one_pos mesh xTilde 0)]
    have h1 : quadratureError mesh f xTilde u k 0 ≤ 1 / 2 := habs_bnd k 0
    have h2 : (1 / 2 : ℝ) ≤ (1 / 6) * (relErrorScale mesh xTilde 0 + 1) := by
      have hnode4 := abs_node_le_relErrorScale mesh xTilde 0 ⟨4, by omega⟩
      have hn4 : mesh.nodes ⟨4, by omega⟩ = 4 := by dsimp [mesh]; norm_num
      rw [hn4] at hnode4
      have h2_le : (2 : ℝ) ≤ |xTilde 4 0| := by dsimp [xTilde]; norm_num
      linarith
    exact h1.trans (by simpa [epsHat] using h2)
  have hθ_bnd : IsBoundedSignal 1 thetaHat θ 0 4 := fun t _ ↦ by
    rw [lpVecNorm_def, weightedLpNorm_def]
    by_cases ht0 : t = 0
    · subst ht0; simp [θ, thetaHat]; norm_num
    · simp [θ, ht0, thetaHat]; norm_num
  have hv_bnd : IsBoundedSignal 1 0 v 0 4 := fun t _ ↦ by
    have hv0 : v t = 0 := by ext i; simp [v]
    rw [hv0, lpVecNorm_zero zero_lt_one]
  have hf_lip : IsStateLipschitz 1 0 f 0 4 := fun t _ x₁ x₂ u_val ↦ by
    have hsub : f t x₁ u_val - f t x₂ u_val = 0 := by ext i; simp [f]
    rw [hsub, lpVecNorm_zero zero_lt_one, zero_mul]
  have hx₀ : xTilde 0 = measuredState x θ 0 := by
    ext i; obtain rfl := Fin.eq_zero i
    rw [measuredState_apply]; simp [xTilde, x, θ]
  have hroot_eq : diagRootInducedNorm 1 M = 1 := by simp [diagRootInducedNorm_def, M]
  have hWeta_eq : weightedNorm 1 M etaHat = 1 / 2 := by
    rw [weightedNorm_def, weightedLpNorm_def]; simp [M, etaHat]
  have hWeps_eq : weightedNorm 1 M (fun i ↦ (wHat i + 1) * epsHat i) = 1 / 2 := by
    rw [weightedNorm_def, weightedLpNorm_def]; simp [M, wHat, epsHat]; norm_num
  have hlit_eq : literalFormula = 17 / 5 := by
    dsimp only [literalFormula]; rw [hWeta_eq, hroot_eq]; norm_num [thetaHat, Δ]
  have herr_6_5 : weightedNorm 1 M (measuredPredictionError xTilde x θ (6 / 5)) = Δ := by
    have hne : (6 / 5 : ℝ) ≠ 0 := by norm_num
    rw [weightedNorm_def, weightedLpNorm_def, measuredPredictionError_apply,
      measuredState_apply]
    simp only [xTilde, x, θ, M, hne, ↓reduceIte]
    norm_num [Δ]
  have herr_13_10 : Δ < weightedNorm 1 M (measuredPredictionError xTilde x θ (13 / 10)) := by
    have hne : (13 / 10 : ℝ) ≠ 0 := by norm_num
    rw [weightedNorm_def, weightedLpNorm_def, measuredPredictionError_apply,
      measuredState_apply]
    simp only [xTilde, x, θ, M, hne, ↓reduceIte]
    norm_num [Δ]
  have hrep_abs : minIUTAbs 1 M etaHat 1 1 0 thetaHat 0 Δ = 1 / 5 := by
    rw [minIUTAbs_apply, hWeta_eq, hroot_eq]; norm_num [thetaHat, Δ]
  have hrep_rel : minIUTRel 1 M epsHat wHat 1 1 0 thetaHat 0 Δ = 1 / 5 := by
    rw [minIUTRel_apply, hWeps_eq, hroot_eq]; norm_num [thetaHat, Δ]
  have hsafe : ∀ τ ∈ Icc (0 : ℝ) (1 / 5),
      weightedNorm 1 M (measuredPredictionError xTilde x θ τ) ≤ Δ := by
    intro τ hτ
    rw [weightedNorm_def, weightedLpNorm_def, measuredPredictionError_apply,
      measuredState_apply]
    rcases eq_or_ne τ 0 with rfl | hne
    · simp only [xTilde, x, θ, M]
      norm_num [Δ]
    · simp only [xTilde, x, θ, M, hne, ↓reduceIte, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_zero, Pi.sub_apply, Pi.add_apply,
        one_mul, Real.rpow_one, div_one, Finset.sum_singleton]
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2]
  refine ⟨hqu, hx_traj, hxT_poly, hcol, habs_bnd, hrel_bnd, hw_bnd, hθ_bnd, hv_bnd, hf_lip, hx₀,
    ?_, ?_, hlit_eq, ?_, herr_6_5, ?_, herr_13_10, hrep_abs, hrep_rel, hsafe⟩
  · rw [hWeta_eq, hroot_eq]; norm_num [thetaHat, Δ]
  · rw [hWeps_eq, hroot_eq]; norm_num [thetaHat, Δ]
  · rw [hlit_eq]; norm_num
  · rw [hlit_eq]; norm_num

/-- **Counterexample to omitting `minRootWeight p M` in the state-Lipschitz denominator term of
`th:MinIUTRel`, eq. (16), and `cor:absoluteMinIUT`.** On the noiseless (`θ = 0`, `v = 0`) 2D
coupled linear system `ẋ₁ = x₂, ẋ₂ = 0` (`L_x = 1` in `ℓ¹`) over `[0, 1]` (`K = 1, σ = 1, h = 1`),
with `x(t) = (0, 0)`, `x̃(t) = (50 t², 100 t)`, `M = ![1, 1 / 1000]`, `p = 1`, `η̂ = ![0, 100]`,
and `Δ = 1`, all standing and local hypotheses hold, `‖η̂‖_M = 1 / 10 < Δ`, and `‖M‖ = 1`; the
literal denominator formula without `minRootWeight 1 M` gives `9 / 11`, yet at `t = 1 / 2 < 9 / 11`
the weighted prediction error norm is `251 / 20 > 1 = Δ` (repaired `minIUTAbs = 9 / 10001`). -/
theorem counterexample_th1_denominator_minRootWeight :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let M : Fin 2 → ℝ := ![1, 1 / 1000]
    let f : ℝ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun _ z _ ↦ ![z 1, 0]
    let z2 : ℝ → (Fin 2 → ℝ) := fun _ ↦ 0
    let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let xTilde : ℝ → (Fin 2 → ℝ) := fun t ↦ ![50 * t ^ 2, 100 * t]
    let etaHat : Fin 2 → ℝ := ![0, 100]
    let Δ : ℝ := 1
    let literalNoMinWeight : ℝ :=
      (Δ - weightedNorm 1 M etaHat - 0) /
        (weightedNorm 1 M etaHat / (1 * 1) + diagRootInducedNorm 1 M * (1 * Δ + 0))
    IsMeshQuasiUniform mesh 1 1 ∧
    IsPlantTrajectory f z2 u z2 0 1 ∅ ∧
    IsPiecewisePolyOnMesh mesh 2 xTilde ∧
    AbsErrorBounded mesh f xTilde u etaHat ∧
    IsBoundedSignal 1 0 z2 0 1 ∧
    IsStateLipschitz 1 1 f 0 1 ∧
    xTilde 0 = measuredState z2 z2 0 ∧
    weightedNorm 1 M etaHat < Δ ∧
    literalNoMinWeight = 9 / 11 ∧
    (1 / 2 : ℝ) < literalNoMinWeight ∧
    Δ < weightedNorm 1 M (measuredPredictionError xTilde z2 z2 (1 / 2)) ∧
    minIUTAbs 1 M etaHat 1 1 1 0 0 Δ = 9 / 10001 := by
  intro mesh M f z2 u xTilde etaHat Δ literalNoMinWeight
  have hqu : IsMeshQuasiUniform mesh 1 1 := by
    rw [isMeshQuasiUniform_def]
    have h := Mesh.isQuasiUniform_uniform 1 Nat.one_pos 0 1 zero_lt_one
    have h1 : ((1 : ℝ) - 0) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1] at h
    exact h
  have hx_traj : IsPlantTrajectory f z2 u z2 0 1 ∅ :=
    ⟨continuousOn_const, fun t _ i ↦ by fin_cases i <;> simpa [f, z2] using hasDerivAt_const t 0,
      fun i ↦ by simp only [z2, Pi.zero_apply, deriv_const]; exact intervalIntegrable_const⟩
  have hxT_poly : IsPiecewisePolyOnMesh mesh 2 xTilde := fun _ i ↦ by
    fin_cases i
    · exact ⟨Polynomial.C 50 * Polynomial.X ^ 2, (Polynomial.natDegree_C_mul_le _ _).trans
        (by simp), fun t _ ↦ by simp [xTilde]⟩
    · exact ⟨Polynomial.C 100 * Polynomial.X, (Polynomial.natDegree_C_mul_le _ _).trans
        (by simp), fun t _ ↦ by simp [xTilde]⟩
  have hd0 : ∀ τ : ℝ, deriv (fun s ↦ xTilde s 0) τ = 100 * τ := fun τ ↦
    (((hasDerivAt_pow 2 τ).const_mul 50).congr_deriv (by ring)).deriv
  have hd1 : ∀ τ : ℝ, deriv (fun s ↦ xTilde s 1) τ = 100 := fun τ ↦
    (((hasDerivAt_id τ).const_mul 100).congr_deriv (by ring)).deriv
  have habs : AbsErrorBounded mesh f xTilde u etaHat := fun k i ↦ by
    obtain rfl := Fin.eq_zero k; rw [quadratureError_def]
    have hseg : mesh.segLen 0 = 1 :=
      (Mesh.uniform_segLen 1 Nat.one_pos 0 1 zero_lt_one 0).trans (by norm_num)
    fin_cases i
    · change segQuadratureError mesh f xTilde u 0 0 ≤ etaHat 0
      have hint0 : IntervalIntegrable (fun τ ↦ |odeResidual f xTilde u τ 0|) volume
          (mesh.leftNode 0) (mesh.rightNode 0) := by
        have hfn : (fun τ ↦ |odeResidual f xTilde u τ 0|) = fun _ ↦ (0 : ℝ) :=
          funext fun τ ↦ by rw [odeResidual_apply, hd0 τ]; simp [f, xTilde]
        rw [hfn]; exact intervalIntegrable_const
      refine (segQuadratureError_le_segLen_mul (M := 0) (fun τ _ ↦ ?_) hint0).trans
        (by norm_num [etaHat])
      rw [odeResidual_apply, hd0 τ]; simp [f, xTilde]
    · change segQuadratureError mesh f xTilde u 0 1 ≤ etaHat 1
      have hint1 : IntervalIntegrable (fun τ ↦ |odeResidual f xTilde u τ 1|) volume
          (mesh.leftNode 0) (mesh.rightNode 0) := by
        have hfn : (fun τ ↦ |odeResidual f xTilde u τ 1|) = fun _ ↦ (100 : ℝ) :=
          funext fun τ ↦ by rw [odeResidual_apply, hd1 τ]; simp [f]
        rw [hfn]; exact intervalIntegrable_const
      refine (segQuadratureError_le_segLen_mul (M := 100) (fun τ _ ↦ ?_) hint1).trans
        (by rw [hseg]; norm_num [etaHat])
      rw [odeResidual_apply, hd1 τ]; simp [f]
  have hroot : diagRootInducedNorm 1 M = 1 := by
    rw [diagRootInducedNorm_def]; refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [M]
    · simp [M]
  have hmin : minRootWeight 1 M = 1 / 1000 := by
    rw [minRootWeight_def]; refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · simp [M]
    · fin_cases i <;> norm_num [M]
  have hW : weightedNorm 1 M etaHat = 1 / 10 := by
    rw [weightedNorm_def, weightedLpNorm_def]; simp [Fin.sum_univ_two, M, etaHat]; norm_num
  have hlit : literalNoMinWeight = 9 / 11 := by
    dsimp only [literalNoMinWeight]; rw [hW, hroot]; norm_num [Δ]
  refine ⟨hqu, hx_traj, hxT_poly, habs, fun _ _ ↦ by rw [lpVecNorm_zero zero_lt_one],
    fun _ _ x₁ x₂ _ ↦ by
      rw [lpVecNorm_def, weightedLpNorm_def, lpVecNorm_def, weightedLpNorm_def]
      simp [Fin.sum_univ_two, f],
    by ext i; fin_cases i <;> simp [xTilde, measuredState_apply, z2],
    by rw [hW]; norm_num [Δ], hlit, by rw [hlit]; norm_num, ?_, ?_⟩
  · rw [weightedNorm_def, weightedLpNorm_def]
    simp [Fin.sum_univ_two, M, measuredPredictionError_apply, xTilde, measuredState_apply, z2, Δ]
    norm_num
  · rw [minIUTAbs_apply, hW, hroot, hmin]; norm_num [Δ]

/-- **Counterexample to omitting `n ^ (1 / p)` in `\label{eq:maxScaling2}`.** On the 2-state
system `f(t, z, u) = (z₀ + z₁, 0)` over `[0, 1]` (`K = 1`), `f` vanishes at `0`, is `1`-Lipschitz
in `ℓ¹` (`p = 1`, `L_x = 1`), and `x̃(t) = (2/3 t² + 2/3 t - 1/3, 1)` satisfies exact collocation
at every mesh node (`0` and `1`) with coordinatewise state bounds `[-1, 1]` at all mesh nodes, yet
`relErrorScale mesh xTilde 0 ≥ 2 > 1 = max (max |-1| |1|) (max (1 * |-1|) (1 * |1|))`. -/
theorem counterexample_maxScaling2_missing_dim_factor :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let f : ℝ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun _ z _ ↦ ![z 0 + z 1, 0]
    let xTilde : ℝ → (Fin 2 → ℝ) := fun t ↦ ![(2 / 3) * t ^ 2 + (2 / 3) * t - 1 / 3, 1]
    let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    IsStateLipschitz 1 1 f 0 1 ∧
    (∀ j : Fin 2, f (mesh.nodes j) 0 (u (mesh.nodes j)) = 0) ∧
    (∀ j : Fin 2, ∀ i : Fin 2,
      deriv (fun s ↦ xTilde s i) (mesh.nodes j) =
        f (mesh.nodes j) (xTilde (mesh.nodes j)) (u (mesh.nodes j)) i) ∧
    (∀ j : Fin 2, ∀ k : Fin 2,
      (-1 : ℝ) ≤ xTilde (mesh.nodes j) k ∧ xTilde (mesh.nodes j) k ≤ 1) ∧
    max (max |(-1 : ℝ)| |(1 : ℝ)|) (max (1 * |(-1 : ℝ)|) (1 * |(1 : ℝ)|)) <
      relErrorScale mesh xTilde 0 := by
  intro mesh f xTilde u
  have hn0 : mesh.nodes 0 = 0 := mesh.left_eq
  have hn1 : mesh.nodes 1 = 1 := mesh.right_eq
  have hd0 : ∀ s : ℝ, deriv (fun t ↦ xTilde t 0) s = (4 / 3) * s + 2 / 3 := fun s ↦ by
    have heq : (fun t ↦ xTilde t 0) = fun t ↦ ((2 / 3 : ℝ) * t ^ 2 + (2 / 3) * t) - 1 / 3 := rfl
    rw [heq]
    exact (((((hasDerivAt_pow 2 s).const_mul (2 / 3 : ℝ)).add
      ((hasDerivAt_id s).const_mul (2 / 3 : ℝ))).sub_const (1 / 3 : ℝ)).congr_deriv (by ring)).deriv
  have hd1 : ∀ s : ℝ, deriv (fun t ↦ xTilde t 1) s = 0 := fun s ↦ deriv_const s 1
  refine ⟨fun _ _ z₁ z₂ _ ↦ ?_, fun _ ↦ by ext i; fin_cases i <;> simp [f],
    fun j i ↦ ?_, fun j k ↦ ?_, ?_⟩
  · rw [lpVecNorm_def, weightedLpNorm_def, lpVecNorm_def, weightedLpNorm_def]
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
      one_mul, Real.rpow_one, div_one, sub_zero, abs_zero, add_zero]
    exact (by ring : (z₁ 0 + z₁ 1) - (z₂ 0 + z₂ 1) = (z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1)) ▸
      abs_add_le _ _
  · fin_cases j <;> fin_cases i <;> dsimp
    · rw [hn0, hd0]; simp [f, xTilde]; norm_num
    · rw [hn0, hd1]; simp [f]
    · rw [hn1, hd0]; simp [f, xTilde]; norm_num
    · rw [hn1, hd1]; simp [f]
  · fin_cases j <;> fin_cases k <;> dsimp
    · rw [hn0]; simp [xTilde]; norm_num
    · rw [hn0]; simp [xTilde]
    · rw [hn1]; simp [xTilde]; norm_num
    · rw [hn1]; simp [xTilde]
  · have hge2 : (2 : ℝ) ≤ relErrorScale mesh xTilde 0 := by
      rw [relErrorScale_apply]
      have h1 : (2 : ℝ) ≤
          max |deriv (fun s ↦ xTilde s 0) (mesh.nodes 1)| |xTilde (mesh.nodes 1) 0| := by
        rw [hn1, hd0]; norm_num [xTilde]
      exact h1.trans (Finset.le_sup' (fun j : Fin 2 ↦
        max |deriv (fun s ↦ xTilde s 0) (mesh.nodes j)| |xTilde (mesh.nodes j) 0|)
        (Finset.mem_univ 1))
    have hmax1 : max (max |(-1 : ℝ)| |(1 : ℝ)|) (max (1 * |(-1 : ℝ)|) (1 * |(1 : ℝ)|)) = 1 := by
      norm_num
    linarith

end WitnessAndCounterexamples

end Papers.arxiv_2105_13799
