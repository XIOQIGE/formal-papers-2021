module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, "Generalized
   Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined
   System", arXiv:2103.05829, https://arxiv.org/abs/2103.05829, DOI:
   https://doi.org/10.1007/s10915-021-01566-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Papers.arxiv_2103_05829.LocalConvergence

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Local Q-Superlinear and Q-Linear Convergence Rates (Theorem 3.2)

Formalization of Section 3 Theorem 3.2 (`\label{LOCSCON}`) from Xin-long Luo and Hang Xiao,
*Generalized Continuation Newton Methods and the Trust-Region Updating Strategy for the
Underdetermined System* (`arXiv:2103.05829`), under standard Lean axioms:

* **Finite rejected steps**: along any converging trajectory in `Metric.closedBall xStar δ`, both
  `exactJacIter` and `updjk1Iter` accept every step after a finite index `K`.
* **Local Q-superlinear convergence for `exactJacIter`**: because `exactJacIter` refreshes
  `J_k = fderiv ℝ F x_k` at every step, `Δt_k → ∞` and `‖F(x_k)‖ → 0` imply Q-superlinear
  residual decay and hence `Optimization.ConvergesQSuperlinearlyTo` to the trajectory zero limit
  `xHat ∈ B_δ(xStar)` for general `m ≤ n`, and to `xStar` when `m = n` (including `ContDiff ℝ 1`
  specializations).
* **Local Q-linear convergence for `updjk1Iter` and `alg1LiteralIter`**: under the fixed-threshold
  rule `\eqref{UPDJK1}`, for every `ρ ∈ (0, 1)` there is a neighborhood `B_r(xStar)` on which
  `updjk1Iter` and `alg1LiteralIter` converge Q-linearly (`Optimization.ConvergesQLinearlyTo`) to
  `xHat` (`m ≤ n`) or `xStar` (`m = n`).
* **Local curved-manifold non-vacuity**: a concrete nonlinear smooth system `ℝ² → ℝ¹` with curved
  parabolic zero set exhibiting all standing local assumptions and both convergence rates.

## Main declarations

* Finite rejected steps:
  `Papers.«arxiv-2103.05829».exactJacIter_eventually_accepted_of_tendsto_zero`,
  `Papers.«arxiv-2103.05829».updjk1Iter_eventually_accepted_of_tendsto`.
* `exactJacIter` Q-superlinear convergence (trajectory, `m ≤ n`, `m = n`, and `ContDiff ℝ 1`):
  `Papers.«arxiv-2103.05829».exactJacIter_convergesQSuperlinearlyTo_of_tendsto_zero`,
  `Papers.«arxiv-2103.05829».exactJacIter_local_superlinear_convergence`,
  `Papers.«arxiv-2103.05829».exactJacIter_local_superlinear_convergence_square`,
  `Papers.«arxiv-2103.05829».exactJacIter_local_superlinear_convergence_of_contDiff`,
  `Papers.«arxiv-2103.05829».exactJacIter_local_superlinear_convergence_square_of_contDiff`.
* `updjk1Iter` and `alg1LiteralIter` Q-linear convergence (`m ≤ n`, `m = n`, and `ContDiff ℝ 1`):
  `Papers.«arxiv-2103.05829».updjk1Iter_local_qLinear_convergence`,
  `Papers.«arxiv-2103.05829».updjk1Iter_local_qLinear_convergence_of_contDiff`,
  `Papers.«arxiv-2103.05829».updjk1Iter_local_qLinear_convergence_square`,
  `Papers.«arxiv-2103.05829».updjk1Iter_local_qLinear_convergence_square_of_contDiff`,
  `Papers.«arxiv-2103.05829».alg1LiteralIter_local_qLinear_convergence`,
  `Papers.«arxiv-2103.05829».alg1LiteralIter_local_qLinear_convergence_of_contDiff`,
  `Papers.«arxiv-2103.05829».alg1LiteralIter_local_qLinear_convergence_square`,
  `Papers.«arxiv-2103.05829».alg1LiteralIter_local_qLinear_convergence_square_of_contDiff`.
* Curved underdetermined non-vacuity witness (`m = 1 < n = 2`):
  `Papers.«arxiv-2103.05829».exists_curved_underdetermined_local_convergence_witness`.

## Source correspondence

`ptctrunle_R1.tex` (Section 3, lines 1176--1259): `\label{LOCSCON}`,
`\label{FXKLENA}`, `\label{CAUCHYSQ}`, `\label{RHOUALK}`, `\label{RHOKNALE}`, `\label{EK1VSEK}`.

## Formalization notes

Theorem 3.2 (`\label{LOCSCON}`) in `ptctrunle_R1.tex` claims Q-superlinear convergence to a
pre-fixed zero `x^*` for Algorithm 1 (`UPDJK1`) when `m ≤ n`. That statement fails in three
ways formalized in `Counterexamples.lean`: (1) for `m < n`, trajectories converge to an adjacent
zero `\hat{x} ≠ x^*` on the zero manifold; (2) fixed-threshold Jacobian freezing (`η_1 > 0`)
reduces `updjk1Iter`/`alg1LiteralIter` to a chord method with strictly positive asymptotic error
ratio on both `m = n = 1` and `m = 1 < n = 2`; (3) the bound `\eqref{EK1VSEK}` relies on
`J_k^+ J_k = I`, which holds when `m = n` (not `m < n`) and fails when `J_k ≠ J(x_k)`. Here
`exactJacIter` (exact Jacobian refresh at every step) achieves Q-superlinear convergence to
`\hat{x}` (for `m ≤ n`, via superlinear residual decay and geometric step tails) and to `x^*`
(for `m = n`), while `updjk1Iter` and `alg1LiteralIter` achieve Q-linear convergence with any
prescribed rate `ρ ∈ (0, 1)` on a sufficiently small neighborhood. See `Counterexamples.lean`
and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05829

open Filter InnerProductSpace Module
open scoped InnerProductSpace Topology

/-! ### Core Step-Tail and Residual-Contraction Helpers -/

section CoreRateEngine

private lemma norm_sub_tendsto_le_of_geom_steps {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xHat : EuclideanSpace ℝ (Fin n)}
    (hx_lim : Tendsto x atTop (𝓝 xHat)) {a : ℕ} {C q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ i : ℕ, ‖x (a + i + 1) - x (a + i)‖ ≤ C * q ^ i) :
    ‖x a - xHat‖ ≤ C / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg (x (a + 0 + 1) - x (a + 0))).trans (hstep 0)
    simpa using h0
  have hsum_geom : ∀ N : ℕ, ∑ i ∈ Finset.range N, q ^ i ≤ (1 - q)⁻¹ := fun N ↦ by
    have hmul : (∑ i ∈ Finset.range N, q ^ i) * (1 - q) = 1 - q ^ N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
    have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
    calc
      ∑ i ∈ Finset.range N, q ^ i = (1 - q ^ N) / (1 - q) := eq_div_of_mul_eq h1q.ne' hmul
      _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith) h1q.le
      _ = (1 - q)⁻¹ := one_div (1 - q)
  have hnorm_N : ∀ N : ℕ, ‖x a - x (a + N)‖ ≤ C / (1 - q) := fun N ↦ by
    have htri : ‖x a - x (a + N)‖ ≤ ∑ i ∈ Finset.range N, ‖x (a + i + 1) - x (a + i)‖ := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ,
          show x a - x (a + (N + 1)) = (x a - x (a + N)) - (x (a + N + 1) - x (a + N)) by
            rw [Nat.add_assoc]; abel]
        exact (norm_sub_le _ _).trans (add_le_add ih le_rfl)
    calc
      ‖x a - x (a + N)‖ ≤ ∑ i ∈ Finset.range N, ‖x (a + i + 1) - x (a + i)‖ := htri
      _ ≤ ∑ i ∈ Finset.range N, C * q ^ i := Finset.sum_le_sum fun i _ ↦ hstep i
      _ = C * ∑ i ∈ Finset.range N, q ^ i := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left (hsum_geom N) hC
      _ = C / (1 - q) := div_eq_mul_inv C (1 - q) |>.symm
  have htend : Tendsto (fun N : ℕ ↦ ‖x a - x (a + N)‖) atTop (𝓝 ‖x a - xHat‖) :=
    (((tendsto_const_nhds (x := x a)).sub (hx_lim.comp (tendsto_add_atTop_nat a))).norm).congr
      fun N ↦ by dsimp; rw [Nat.add_comm]
  exact le_of_tendsto htend (Eventually.of_forall hnorm_N)

private lemma eq_const_of_tail_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xHat : EuclideanSpace ℝ (Fin n)}
    (hx_lim : Tendsto x atTop (𝓝 xHat))
    {k : ℕ} (hfix : ∀ j ≥ k, F (x j) = 0 → x (j + 1) = x j)
    (hFk : F (x k) = 0) :
    x (k + 1) = xHat ∧ x k = xHat := by
  have hconst : ∀ i : ℕ, x (k + i) = x k := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← Nat.add_assoc, hfix (k + i) (Nat.le_add_right k i) (ih ▸ hFk), ih]
  have hxHat : xHat = x k :=
    tendsto_nhds_unique (hx_lim.comp (tendsto_add_atTop_nat k))
      (tendsto_const_nhds.congr fun i ↦ by dsimp; rw [Nat.add_comm, hconst i])
  exact ⟨(hfix k le_rfl hFk).trans hxHat.symm, hxHat.symm⟩

private lemma norm_next_sub_le_of_residual_contraction {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xHat : EuclideanSpace ℝ (Fin n)}
    (hx_lim : Tendsto x atTop (𝓝 xHat)) {k : ℕ} {cσ Mj q0 θk : ℝ}
    (hc : 0 < cσ) (hMj : 0 < Mj) (hq0_pos : 0 < q0) (hq0_lt : q0 < 1)
    (hθ_nn : 0 ≤ θk) (hθ_le : θk ≤ q0)
    (hstep_up : ∀ j ≥ k, ‖x (j + 1) - x j‖ ≤ cσ⁻¹ * ‖F (x j)‖)
    (hfix : ∀ j ≥ k, F (x j) = 0 → x (j + 1) = x j)
    (hstep_lo : ∀ j ≥ k, F (x j) ≠ 0 → ‖F (x j)‖ ≤ (2 * Mj) * ‖x (j + 1) - x j‖)
    (hF_decay : ∀ j ≥ k, ‖F (x (j + 1))‖ ≤ q0 * ‖F (x j)‖)
    (hFk_decay : ‖F (x (k + 1))‖ ≤ θk * ‖F (x k)‖)
    {δlow : ℝ} (hδlow : 0 < δlow)
    (hδlow_le : cσ⁻¹ * (q0 / (1 - q0)) + δlow ≤ (2 * Mj)⁻¹) :
    ‖x (k + 1) - xHat‖ ≤ ((cσ⁻¹ / (1 - q0)) / δlow * θk) * ‖x k - xHat‖ := by
  by_cases h0 : F (x k) = 0
  · obtain ⟨h1, hk⟩ := eq_const_of_tail_zero hx_lim hfix h0
    rw [h1, hk, sub_self, norm_zero, mul_zero]
  · have hpow : ∀ i : ℕ, ‖F (x (k + 1 + i))‖ ≤ q0 ^ i * (θk * ‖F (x k)‖) := fun i ↦ by
      induction i with
      | zero => simpa using hFk_decay
      | succ i ih =>
        rw [← Nat.add_assoc]
        refine (hF_decay (k + 1 + i) (by omega)).trans ?_
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih hq0_pos.le
    have hstep_tail : ∀ i : ℕ,
        ‖x (k + 1 + i + 1) - x (k + 1 + i)‖ ≤ (cσ⁻¹ * (θk * ‖F (x k)‖)) * q0 ^ i := fun i ↦ by
      refine (hstep_up (k + 1 + i) (by omega)).trans ?_
      refine (mul_le_mul_of_nonneg_left (hpow i) (by positivity)).trans_eq ?_
      ring
    have htail : ‖x (k + 1) - xHat‖ ≤ (cσ⁻¹ / (1 - q0)) * θk * ‖F (x k)‖ := by
      refine (norm_sub_tendsto_le_of_geom_steps hx_lim hq0_pos.le hq0_lt hstep_tail).trans_eq ?_
      ring
    have hstep_k : (2 * Mj)⁻¹ * ‖F (x k)‖ ≤ ‖x (k + 1) - x k‖ :=
      (inv_mul_le_iff₀ (by positivity : 0 < 2 * Mj)).mpr (hstep_lo k le_rfl h0)
    have hnext_q : ‖x (k + 1) - xHat‖ ≤ (cσ⁻¹ * (q0 / (1 - q0))) * ‖F (x k)‖ := by
      refine htail.trans ?_
      have h1q : 0 ≤ 1 - q0 := sub_nonneg.mpr hq0_lt.le
      have hC : 0 ≤ cσ⁻¹ / (1 - q0) := by positivity
      calc
        (cσ⁻¹ / (1 - q0)) * θk * ‖F (x k)‖
            ≤ (cσ⁻¹ / (1 - q0)) * q0 * ‖F (x k)‖ := by gcongr
        _ = (cσ⁻¹ * (q0 / (1 - q0))) * ‖F (x k)‖ := by ring
    have htri : ‖x (k + 1) - x k‖ ≤ ‖x k - xHat‖ + ‖x (k + 1) - xHat‖ := by
      rw [show x (k + 1) - x k = (x (k + 1) - xHat) - (x k - xHat) by abel]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hlow : δlow * ‖F (x k)‖ ≤ ‖x k - xHat‖ := by
      have hsub : δlow * ‖F (x k)‖ ≤ ((2 * Mj)⁻¹ - cσ⁻¹ * (q0 / (1 - q0))) * ‖F (x k)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      rw [sub_mul] at hsub
      linarith [hstep_k, hnext_q, htri]
    have hFk_le : ‖F (x k)‖ ≤ δlow⁻¹ * ‖x k - xHat‖ := (le_inv_mul_iff₀ hδlow).mpr hlow
    refine htail.trans ?_
    refine (mul_le_mul_of_nonneg_left hFk_le (by positivity)).trans_eq ?_
    ring

private lemma norm_F_step_le_of_gcnm {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ}
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hL : 0 ≤ L) (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hc : 0 < cσ) {x z : EuclideanSpace ℝ (Fin n)} {dt : ℝ}
    (hdt : 0 ≤ dt) (hx : x ∈ Metric.closedBall xStar δ) (hz : z ∈ Metric.closedBall xStar δ)
    (hσ : cσ ≤ rowMinSingularValue (fderiv ℝ F z))
    (hxs : x + gcnmStep dt (fderiv ℝ F z) (F x) ∈ Metric.closedBall xStar δ) :
    ‖F (x + gcnmStep dt (fderiv ℝ F z) (F x))‖ ≤
      (1 / (1 + dt) + (L / cσ) * ‖x - z‖ + (L / (2 * cσ ^ 2)) * ‖F x‖) * ‖F x‖ := by
  let J := fderiv ℝ F z
  let s := gcnmStep dt J (F x)
  have h1dt : 0 < 1 + dt := by linarith
  have hsurj : Function.Surjective J := surjective_of_rowMinSingularValue_ge hc hσ
  have hpred : F x + J s = (1 / (1 + dt)) • F x :=
    predicted_residual_eq h1dt.ne' hsurj (F x)
  have htri : ‖F (x + s)‖ ≤ ‖F x + J s‖ + ‖F (x + s) - F x - J s‖ := by
    simpa [add_sub_cancel_left] using norm_add_le (F x + J s) (F (x + s) - F x - J s)
  have hlin : ‖F x + J s‖ = (1 / (1 + dt)) * ‖F x‖ := by
    rw [hpred, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htay :=
    norm_sub_fderiv_le_of_lipschitzOn (convex_closedBall xStar δ) hF_diff hL hLip hx hxs hz
  have hs_le : ‖s‖ ≤ cσ⁻¹ * ‖F x‖ := by
    refine (norm_gcnmStep_le hdt hc hσ (F x)).trans ?_
    have hdiv : dt / (cσ * (1 + dt)) ≤ cσ⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      exact (by linarith : dt ≤ 1 + dt).trans_eq (by field_simp [hc.ne'])
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have hquad : L * (‖x - z‖ * ‖s‖ + (1 / 2) * ‖s‖ ^ 2) ≤
      ((L / cσ) * ‖x - z‖ + (L / (2 * cσ ^ 2)) * ‖F x‖) * ‖F x‖ := by
    have hterm1 : ‖x - z‖ * ‖s‖ ≤ ‖x - z‖ * (cσ⁻¹ * ‖F x‖) :=
      mul_le_mul_of_nonneg_left hs_le (norm_nonneg _)
    have hterm2 : (1 / 2 : ℝ) * ‖s‖ ^ 2 ≤ (1 / 2 : ℝ) * (cσ⁻¹ * ‖F x‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs_le 2) (by norm_num)
    calc
      L * (‖x - z‖ * ‖s‖ + (1 / 2) * ‖s‖ ^ 2)
          ≤ L * (‖x - z‖ * (cσ⁻¹ * ‖F x‖) + (1 / 2) * (cσ⁻¹ * ‖F x‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hL
      _ = ((L / cσ) * ‖x - z‖ + (L / (2 * cσ ^ 2)) * ‖F x‖) * ‖F x‖ := by
            field_simp [hc.ne']
  exact (htri.trans (add_le_add hlin.le (htay.trans hquad))).trans_eq (by ring)

private lemma norm_gcnmStep_ge_of_opNorm_le {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ Mj dt : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J)
    (hMj : ‖J‖ ≤ Mj) (hdt : 1 ≤ dt) (Fx : EuclideanSpace ℝ (Fin m)) :
    ‖Fx‖ ≤ (2 * Mj) * ‖gcnmStep dt J Fx‖ := by
  have hsurj : Function.Surjective J := surjective_of_rowMinSingularValue_ge hc hσ
  have hFx : ‖Fx‖ ≤ Mj * ‖newtonStep J Fx‖ := by
    have heq := apply_newtonStep_of_surjective hsurj Fx
    calc
      ‖Fx‖ = ‖-Fx‖ := (norm_neg Fx).symm
      _ = ‖J (newtonStep J Fx)‖ := by rw [heq]
      _ ≤ ‖J‖ * ‖newtonStep J Fx‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mj * ‖newtonStep J Fx‖ := mul_le_mul_of_nonneg_right hMj (norm_nonneg _)
  have h1dt : 0 < 1 + dt := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ dt / (1 + dt) := by
    rw [le_div_iff₀ h1dt]; linarith
  have hstep : ‖newtonStep J Fx‖ ≤ 2 * ‖gcnmStep dt J Fx‖ := by
    rw [gcnmStep_def, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h1dt.le)]
    calc
      ‖newtonStep J Fx‖ = 2 * ((1 / 2 : ℝ) * ‖newtonStep J Fx‖) := by ring
      _ ≤ 2 * ((dt / (1 + dt)) * ‖newtonStep J Fx‖) := by gcongr
  exact hFx.trans
    ((mul_le_mul_of_nonneg_left hstep (norm_nonneg J |>.trans hMj)).trans_eq (by ring))

private lemma opNorm_fderiv_le_of_lipschitzOn {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall xStar δ) :
    ‖fderiv ℝ F x‖ ≤ ‖fderiv ℝ F xStar‖ + L * δ + 1 := by
  have hdx : ‖x - xStar‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have htri : ‖fderiv ℝ F x‖ ≤
      ‖fderiv ℝ F xStar‖ + ‖fderiv ℝ F x - fderiv ℝ F xStar‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (fderiv ℝ F xStar) (fderiv ℝ F x - fderiv ℝ F xStar)
  have hdiff := (hLip x hx xStar (Metric.mem_closedBall_self hδ)).trans
    (mul_le_mul_of_nonneg_left hdx hL)
  linarith [htri, hdiff]

end CoreRateEngine

/-! ### Finite Rejected Steps Along Converging Trajectories -/

section FiniteRejectedSteps

/-- Along any converging trajectory of `exactJacIter` in `closedBall xStar δ`, all steps after
some finite index `K` are accepted. -/
theorem exactJacIter_eventually_accepted_of_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar x0 : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
    (hL : 0 ≤ L) (hc : 0 < cσ) (hth : th.Admissible)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    (hx_mem : ∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ)
    (htrial_mem : ∀ k, F (exactJacIter F (fderiv ℝ F) th x0 k).x ≠ 0 →
      (exactJacIter F (fderiv ℝ F) th x0 k).x +
        gcnmStep (exactJacIter F (fderiv ℝ F) th x0 k).dt
          (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)
          (F (exactJacIter F (fderiv ℝ F) th x0 k).x) ∈ Metric.closedBall xStar δ)
    (hF_tendsto : Tendsto (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0)) :
    ∃ K : ℕ, ∀ k ≥ K, (exactJacIter F (fderiv ℝ F) th x0 (k + 1)).accepted = true := by
  let it := exactJacIter F (fderiv ℝ F) th x0
  let C := (L + 1) / (2 * cσ ^ 2)
  have hC_pos : 0 < C := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hF_tendsto (Iio_mem_nhds (div_pos hth.eta1_pos hC_pos)))
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [exactJacIter_succ, exactJacStep_def]
  by_cases h0 : F (it k).x = 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0]; dsimp only
    have hdt_pos := exactJacIter_dt_pos F (fderiv ℝ F) hth x0 k
    have habs := abs_one_sub_effectiveTrustRatio_self_le (convex_closedBall xStar δ)
      hF_diff hL hLip hc (hσ _ (hx_mem k)) hdt_pos h0 (hx_mem k) (htrial_mem k h0)
    have hfr : (it k).dt / (1 + (it k).dt) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hLl : L ≤ L + 1 := by linarith
    have hle : |1 - effectiveTrustRatio F (it k).x (it k).dt (fderiv ℝ F (it k).x)| ≤ th.eta1 :=
      calc |1 - effectiveTrustRatio F (it k).x (it k).dt (fderiv ℝ F (it k).x)|
          ≤ (L / (2 * cσ ^ 2)) * ((it k).dt / (1 + (it k).dt)) * ‖F (it k).x‖ := habs
        _ ≤ ((L + 1) / (2 * cσ ^ 2)) * 1 * ‖F (it k).x‖ := by gcongr
        _ = C * ‖F (it k).x‖ := by dsimp only [C]; ring
        _ ≤ th.eta1 := (mul_le_mul_of_nonneg_left (hK k hk).le hC_pos.le).trans_eq
            (mul_div_cancel₀ _ hC_pos.ne')
    have hacc : th.etaA ≤ effectiveTrustRatio F (it k).x (it k).dt (fderiv ℝ F (it k).x) := by
      linarith [le_abs_self (1 - effectiveTrustRatio F (it k).x (it k).dt (fderiv ℝ F (it k).x)),
        hth.etaA_add_eta1_lt_one]
    rw [ite_eq_left hacc]

/-- Along any converging trajectory of `updjk1Iter` in `closedBall xStar δ`, all steps after some
finite index `K` are accepted. -/
theorem updjk1Iter_eventually_accepted_of_tendsto {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar xHat x0 : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
    (hL : 0 ≤ L) (hc : 0 < cσ) (hth : th.Admissible)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    (hx_mem : ∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ)
    (htrial_mem : ∀ k, F (updjk1Iter F (fderiv ℝ F) th x0 k).x ≠ 0 →
      (updjk1Iter F (fderiv ℝ F) th x0 k).x +
        gcnmStep (updjk1Iter F (fderiv ℝ F) th x0 k).dt (updjk1Iter F (fderiv ℝ F) th x0 k).jac
          (F (updjk1Iter F (fderiv ℝ F) th x0 k).x) ∈ Metric.closedBall xStar δ)
    (hx_tendsto : Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat))
    (hF_tendsto : Tendsto (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0)) :
    ∃ K : ℕ, ∀ k ≥ K, (updjk1Iter F (fderiv ℝ F) th x0 (k + 1)).accepted = true := by
  let it := updjk1Iter F (fderiv ℝ F) th x0
  have heta1 := hth.eta1_pos
  have hK1_bound : 0 < th.eta1 * cσ ^ 2 / (L + 1) := by positivity
  have hK2_bound : 0 < th.eta1 * cσ / (2 * (L + 1)) := by positivity
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp (hF_tendsto (Iio_mem_nhds hK1_bound))
  obtain ⟨K2, hK2⟩ := Metric.cauchySeq_iff.mp hx_tendsto.cauchySeq _ hK2_bound
  let K := max K1 K2
  have hrho_close : ∀ k l, K ≤ k → K ≤ l → (it k).jac = fderiv ℝ F (it l).x →
      F (it k).x ≠ 0 →
      |1 - effectiveTrustRatio F (it k).x (it k).dt (it k).jac| ≤ th.eta1 := by
    intro k l hk hl hjac h0
    have hdt_pos := updjk1Iter_dt_pos F (fderiv ℝ F) hth x0 k
    have habs := abs_one_sub_effectiveTrustRatio_le (convex_closedBall xStar δ) hF_diff hL hLip hc
      (hjac ▸ hσ _ (hx_mem l)) hdt_pos h0 (hx_mem k) (htrial_mem k h0) (hx_mem l) hjac
    have hfr : (it k).dt / (1 + (it k).dt) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hkl : ‖(it k).x - (it l).x‖ ≤ th.eta1 * cσ / (2 * (L + 1)) := by
      rw [← dist_eq_norm]
      exact (hK2 k (le_trans (le_max_right K1 K2) hk) l (le_trans (le_max_right K1 K2) hl)).le
    have hFk : ‖F (it k).x‖ ≤ th.eta1 * cσ ^ 2 / (L + 1) :=
      (hK1 k (le_trans (le_max_left K1 K2) hk)).le
    have hLl : L ≤ L + 1 := by linarith
    calc |1 - effectiveTrustRatio F (it k).x (it k).dt (it k).jac|
        ≤ (L / cσ) * (‖(it k).x - (it l).x‖ +
            (1 / (2 * cσ)) * ((it k).dt / (1 + (it k).dt)) * ‖F (it k).x‖) := habs
      _ ≤ ((L + 1) / cσ) * (th.eta1 * cσ / (2 * (L + 1)) +
            (1 / (2 * cσ)) * 1 * (th.eta1 * cσ ^ 2 / (L + 1))) := by gcongr
      _ = th.eta1 := by field_simp [hc.ne', (by linarith : L + 1 ≠ 0)]; ring
  by_cases hall : ∀ k ≥ K, F (it k).x ≠ 0 →
      |1 - effectiveTrustRatio F (it k).x (it k).dt (it k).jac| ≤ th.eta1
  · refine ⟨K, fun k hk ↦ ?_⟩
    rw [updjk1Iter_succ, updjk1Step_def]
    by_cases h0 : F (it k).x = 0
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]; dsimp only
      have hle := hall k hk h0
      have hacc : th.etaA ≤ effectiveTrustRatio F (it k).x (it k).dt (it k).jac := by
        linarith [le_abs_self (1 - effectiveTrustRatio F (it k).x (it k).dt (it k).jac),
          hth.etaA_add_eta1_lt_one]
      rw [ite_eq_left hacc]
  · push Not at hall
    obtain ⟨k0, hk0, h0_ne, hgt⟩ := hall
    have href : (it (k0 + 1)).jac = fderiv ℝ F (it (k0 + 1)).x := by
      dsimp only [it] at hgt ⊢
      rw [updjk1Iter_succ, updjk1Step_def, ite_eq_right h0_ne]; dsimp only
      by_cases hacc0 : th.etaA ≤ effectiveTrustRatio F
          (updjk1Iter F (fderiv ℝ F) th x0 k0).x
          (updjk1Iter F (fderiv ℝ F) th x0 k0).dt
          (updjk1Iter F (fderiv ℝ F) th x0 k0).jac
      · rw [ite_eq_left hacc0]; dsimp only
        rw [updjk1NextJac_def, ite_eq_right (not_le.mpr hgt)]
      · rw [ite_eq_right hacc0]; dsimp only
        rw [updjk1NextJac_def, ite_eq_right (not_le.mpr hgt)]
    have hind : ∀ m : ℕ, (∃ l, k0 + 1 ≤ l ∧ (it (k0 + 1 + m)).jac = fderiv ℝ F (it l).x) ∧
        (it (k0 + 1 + m + 1)).accepted = true := fun m ↦ by
      induction m with
      | zero =>
        refine ⟨⟨k0 + 1, le_rfl, href⟩, ?_⟩
        dsimp only [it]
        rw [Nat.add_zero, updjk1Iter_succ, updjk1Step_def]
        by_cases h0 : F (it (k0 + 1)).x = 0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0]; dsimp only
          have hle := hrho_close (k0 + 1) (k0 + 1) (by omega) (by omega) href h0
          have hacc : th.etaA ≤
              effectiveTrustRatio F (it (k0 + 1)).x (it (k0 + 1)).dt (it (k0 + 1)).jac := by
            linarith [le_abs_self (1 - effectiveTrustRatio F (it (k0 + 1)).x
              (it (k0 + 1)).dt (it (k0 + 1)).jac), hth.etaA_add_eta1_lt_one]
          rw [ite_eq_left hacc]
      | succ m ih =>
        obtain ⟨⟨l, hl, hjl⟩, _⟩ := ih
        have hstep_jac : (it (k0 + 1 + (m + 1))).jac = fderiv ℝ F (it l).x := by
          by_cases h0 : F (it (k0 + 1 + m)).x = 0
          · dsimp only [it] at hjl ⊢
            rw [← Nat.add_assoc, updjk1Iter_succ, updjk1Step_def, ite_eq_left h0]
            exact hjl
          · have hle := hrho_close (k0 + 1 + m) l (by omega) (by omega) hjl h0
            dsimp only [it] at hjl hle ⊢
            rw [← Nat.add_assoc, updjk1Iter_succ, updjk1Step_def, ite_eq_right h0]; dsimp only
            by_cases hacc0 : th.etaA ≤ effectiveTrustRatio F
                (updjk1Iter F (fderiv ℝ F) th x0 (k0 + 1 + m)).x
                (updjk1Iter F (fderiv ℝ F) th x0 (k0 + 1 + m)).dt
                (updjk1Iter F (fderiv ℝ F) th x0 (k0 + 1 + m)).jac
            · rw [ite_eq_left hacc0]; dsimp only
              rw [updjk1NextJac_def, ite_eq_left hle, hjl]
            · rw [ite_eq_right hacc0]; dsimp only
              rw [updjk1NextJac_def, ite_eq_left hle, hjl]
        refine ⟨⟨l, hl, hstep_jac⟩, ?_⟩
        dsimp only [it]
        rw [updjk1Iter_succ, updjk1Step_def]
        by_cases h0 : F (it (k0 + 1 + (m + 1))).x = 0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0]; dsimp only
          have hle := hrho_close (k0 + 1 + (m + 1)) l (by omega) (by omega) hstep_jac h0
          have hacc : th.etaA ≤ effectiveTrustRatio F (it (k0 + 1 + (m + 1))).x
              (it (k0 + 1 + (m + 1))).dt (it (k0 + 1 + (m + 1))).jac := by
            linarith [le_abs_self (1 - effectiveTrustRatio F (it (k0 + 1 + (m + 1))).x
              (it (k0 + 1 + (m + 1))).dt (it (k0 + 1 + (m + 1))).jac), hth.etaA_add_eta1_lt_one]
          rw [ite_eq_left hacc]
    refine ⟨k0 + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (hind m).2

end FiniteRejectedSteps

/-! ### Local Q-Superlinear Convergence for `exactJacIter` (Theorem 3.2) -/

section ExactJacSuperlinear

/-- Trajectory-level Q-superlinear convergence for `exactJacIter`: along any converging
trajectory `x_k → xHat` in `closedBall xStar δ` with `‖F(x_k)‖ → 0` under `hσ` and Lipschitz
`fderiv ℝ F`, the sequence `(exactJacIter ...).x` converges Q-superlinearly to `xHat`. -/
theorem exactJacIter_convergesQSuperlinearlyTo_of_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar xHat x0 : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hc : 0 < cσ) (hth : th.Admissible)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    (hx_mem : ∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ)
    (htrial_mem : ∀ k, F (exactJacIter F (fderiv ℝ F) th x0 k).x ≠ 0 →
      (exactJacIter F (fderiv ℝ F) th x0 k).x +
        gcnmStep (exactJacIter F (fderiv ℝ F) th x0 k).dt
          (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)
          (F (exactJacIter F (fderiv ℝ F) th x0 k).x) ∈ Metric.closedBall xStar δ)
    (hx_lim : Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat))
    (hF_tendsto : Tendsto (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0)) :
    Optimization.ConvergesQSuperlinearlyTo
      (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) xHat := by
  let it := exactJacIter F (fderiv ℝ F) th x0
  let Mj : ℝ := ‖fderiv ℝ F xStar‖ + L * δ + 1
  have hMj_pos : 0 < Mj := by positivity
  let q0 : ℝ := cσ / (4 * Mj + cσ)
  have hq0_pos : 0 < q0 := by positivity
  have hq0_lt : q0 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hdt_lim := exactJacIter_tendsto_dt_atTop_of_tendsto_zero hL hc hth hF_diff hLip hσ
    hx_mem htrial_mem hF_tendsto
  obtain ⟨Kacc, hacc⟩ := exactJacIter_eventually_accepted_of_tendsto_zero hL hc hth hF_diff hLip hσ
    hx_mem htrial_mem hF_tendsto
  let θ : ℕ → ℝ := fun k ↦ 1 / (1 + (it k).dt) + (L / (2 * cσ ^ 2)) * ‖F (it k).x‖
  have hθ_nn : ∀ k, 0 ≤ θ k := fun k ↦ by
    have hdt := (exactJacIter_dt_pos F (fderiv ℝ F) hth x0 k).le
    dsimp only [θ]; positivity
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    have h1dt : Tendsto (fun k ↦ 1 / (1 + (it k).dt)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_left atTop 1 hdt_lim)
    have hres : Tendsto (fun k ↦ (L / (2 * cσ ^ 2)) * ‖F (it k).x‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hF_tendsto.const_mul (L / (2 * cσ ^ 2))
    simpa only [add_zero] using h1dt.add hres
  obtain ⟨Kdt, hKdt⟩ := eventually_atTop.mp (tendsto_atTop.mp hdt_lim 1)
  obtain ⟨Kθ, hKθ⟩ := eventually_atTop.mp (hθ_lim (Iic_mem_nhds hq0_pos))
  let K := max Kacc (max Kdt Kθ)
  have hstep_eq : ∀ k ≥ K,
      (F (it k).x = 0 → (it (k + 1)).x = (it k).x) ∧
      (F (it k).x ≠ 0 →
        (it (k + 1)).x = (it k).x + gcnmStep (it k).dt (fderiv ℝ F (it k).x) (F (it k).x)) := by
    intro k hk
    have ha := hacc k (le_trans (le_max_left _ _) hk)
    dsimp only [it]
    rw [exactJacIter_succ, exactJacStep_def] at ha ⊢
    refine ⟨fun h0 ↦ by rw [ite_eq_left h0], fun h0 ↦ ?_⟩
    rw [ite_eq_right h0]; dsimp only
    rw [ite_eq_right h0] at ha; dsimp only at ha
    have hge : th.etaA ≤ effectiveTrustRatio F (it k).x (it k).dt (fderiv ℝ F (it k).x) := by
      by_contra hnot
      rw [ite_eq_right hnot] at ha
      exact Bool.false_ne_true ha
    rw [ite_eq_left hge]
  have hstep_up : ∀ k ≥ K, ‖(it (k + 1)).x - (it k).x‖ ≤ cσ⁻¹ * ‖F (it k).x‖ := fun k hk ↦ by
    by_cases h0 : F (it k).x = 0
    · rw [(hstep_eq k hk).1 h0, sub_self, norm_zero]; positivity
    · rw [(hstep_eq k hk).2 h0, add_sub_cancel_left]
      have hdt := (exactJacIter_dt_pos F (fderiv ℝ F) hth x0 k).le
      have hdiv : (it k).dt / (cσ * (1 + (it k).dt)) ≤ cσ⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact (by linarith : (it k).dt ≤ 1 + (it k).dt).trans_eq (by field_simp [hc.ne'])
      exact (norm_gcnmStep_le hdt hc (hσ _ (hx_mem k)) _).trans
        (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))
  have hstep_lo : ∀ k ≥ K, F (it k).x ≠ 0 →
      ‖F (it k).x‖ ≤ (2 * Mj) * ‖(it (k + 1)).x - (it k).x‖ := fun k hk h0 ↦ by
    rw [(hstep_eq k hk).2 h0, add_sub_cancel_left]
    exact norm_gcnmStep_ge_of_opNorm_le hc (hσ _ (hx_mem k))
      (opNorm_fderiv_le_of_lipschitzOn hδ hL hLip (hx_mem k))
      (hKdt k (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hk)) _
  have hF_step : ∀ k ≥ K, ‖F (it (k + 1)).x‖ ≤ θ k * ‖F (it k).x‖ := fun k hk ↦ by
    by_cases h0 : F (it k).x = 0
    · rw [(hstep_eq k hk).1 h0, h0, norm_zero, mul_zero]
    · rw [(hstep_eq k hk).2 h0]
      have hbound := norm_F_step_le_of_gcnm hF_diff hL hLip hc
        (exactJacIter_dt_pos F (fderiv ℝ F) hth x0 k).le (hx_mem k) (hx_mem k)
        (hσ _ (hx_mem k)) (htrial_mem k h0)
      simpa only [sub_self, norm_zero, mul_zero, add_zero] using hbound
  have hF_q : ∀ k ≥ K, ‖F (it (k + 1)).x‖ ≤ q0 * ‖F (it k).x‖ := fun k hk ↦
    (hF_step k hk).trans (mul_le_mul_of_nonneg_right
      (hKθ k (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hk)) (norm_nonneg _))
  have hδlow : cσ⁻¹ * (q0 / (1 - q0)) + (4 * Mj)⁻¹ ≤ (2 * Mj)⁻¹ := by
    have h1q : 1 - q0 = (4 * Mj) / (4 * Mj + cσ) := by
      dsimp only [q0]; field_simp [(by positivity : 4 * Mj + cσ ≠ 0)]; ring
    have hquot : cσ⁻¹ * (q0 / (1 - q0)) = (4 * Mj)⁻¹ := by
      rw [h1q]; dsimp only [q0]
      field_simp [hc.ne', hMj_pos.ne', (by positivity : 4 * Mj + cσ ≠ 0)]
    rw [hquot]
    have : 2 * (4 * Mj)⁻¹ = (2 * Mj)⁻¹ := by field_simp [hMj_pos.ne']; ring
    linarith
  let Cscale := (cσ⁻¹ / (1 - q0)) / (4 * Mj)⁻¹
  have hε_lim : Tendsto (fun k ↦ Cscale * θ k) atTop (𝓝 0) := by
    simpa using hθ_lim.const_mul Cscale
  refine Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul hε_lim ?_
  rw [eventually_atTop]
  refine ⟨K, fun k hk ↦ ?_⟩
  simpa only [dist_eq_norm, Cscale] using norm_next_sub_le_of_residual_contraction hx_lim hc
    hMj_pos hq0_pos hq0_lt (hθ_nn k)
    (hKθ k (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hk))
    (fun j hj ↦ hstep_up j (le_trans hk hj))
    (fun j hj ↦ (hstep_eq j (le_trans hk hj)).1)
    (fun j hj ↦ hstep_lo j (le_trans hk hj))
    (fun j hj ↦ hF_q j (le_trans hk hj))
    (hF_step k hk) (by positivity) hδlow

section ExactJacLocalNeighborhood

variable {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
  (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < cσ) (hth : th.Admissible) (hF_zero : F xStar = 0)
  (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
  (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
    ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
  (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))

include hδ hL hc hth hF_zero hLip hσ

section WithDiff
include hF_diff

/-- Local Q-superlinear convergence of `exactJacIter` in the general underdetermined case `m ≤ n`:
every `x0 ∈ B_r(xStar)` converges Q-superlinearly to a zero `xHat ∈ B_δ(xStar)` with
`Δt_k → ∞` and all steps accepted. -/
theorem exactJacIter_local_superlinear_convergence :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
        (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).accepted = true) ∧
        Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).dt) atTop atTop ∧
        Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) xHat := by
  let δ₁ := δ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ
  have hδ₁_le : δ₁ ≤ δ := by dsimp only [δ₁]; linarith
  obtain ⟨r, hr, hle, htrap⟩ :=
    exactJacIter_local_trapping hδ hL.le hc hth hF_zero hF_diff hLip hσ hδ₁_pos hδ₁_le
  refine ⟨r, hr, hle.trans hδ₁_le, fun x0 hx0 ↦ ?_⟩
  obtain ⟨hx, _, hacc, _, hdt, hF_lim, xHat, hxH, hF_hat, _, hx_lim⟩ := htrap x0 hx0
  have hx_mem : ∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ :=
    fun k ↦ Metric.closedBall_subset_closedBall hδ₁_le (hx k)
  have htrial_mem : ∀ k, F (exactJacIter F (fderiv ℝ F) th x0 k).x ≠ 0 →
      (exactJacIter F (fderiv ℝ F) th x0 k).x +
        gcnmStep (exactJacIter F (fderiv ℝ F) th x0 k).dt
          (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)
          (F (exactJacIter F (fderiv ℝ F) th x0 k).x) ∈ Metric.closedBall xStar δ := by
    intro k h0
    have ha := hacc (k + 1)
    rw [exactJacIter_succ, exactJacStep_def, ite_eq_right h0] at ha; dsimp only at ha
    have hge : th.etaA ≤ effectiveTrustRatio F (exactJacIter F (fderiv ℝ F) th x0 k).x
        (exactJacIter F (fderiv ℝ F) th x0 k).dt
        (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x) := by
      by_contra hnot
      simp [hnot] at ha
    have hsucc : (exactJacIter F (fderiv ℝ F) th x0 (k + 1)).x =
        (exactJacIter F (fderiv ℝ F) th x0 k).x +
          gcnmStep (exactJacIter F (fderiv ℝ F) th x0 k).dt
            (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)
            (F (exactJacIter F (fderiv ℝ F) th x0 k).x) := by
      rw [exactJacIter_succ, exactJacStep_def, ite_eq_right h0]; dsimp only
      rw [ite_eq_left hge]
    rw [← hsucc]
    exact hx_mem (k + 1)
  exact ⟨xHat, Metric.closedBall_subset_closedBall hδ₁_le hxH, hF_hat, hx_mem, hacc, hdt,
    exactJacIter_convergesQSuperlinearlyTo_of_tendsto_zero hδ.le hL.le hc hth hF_diff hLip hσ
      hx_mem htrial_mem hx_lim hF_lim⟩

end WithDiff

/-- `ContDiff ℝ 1 F` specialization of `exactJacIter_local_superlinear_convergence`. -/
theorem exactJacIter_local_superlinear_convergence_of_contDiff (hFc : ContDiff ℝ 1 F) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
        (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).accepted = true) ∧
        Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).dt) atTop atTop ∧
        Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) xHat :=
  exactJacIter_local_superlinear_convergence hδ hL hc hth hF_zero
    (fun x _ ↦ hFc.differentiable_one x) hLip hσ

end ExactJacLocalNeighborhood

section ExactJacSquareNeighborhood

variable {n : ℕ} {Fs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {xs : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
  (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < cσ) (hth : th.Admissible) (hFs_zero : Fs xs = 0)
  (hFs_diff : ∀ x ∈ Metric.closedBall xs δ, DifferentiableAt ℝ Fs x)
  (hLips : ∀ x ∈ Metric.closedBall xs δ, ∀ y ∈ Metric.closedBall xs δ,
    ‖fderiv ℝ Fs x - fderiv ℝ Fs y‖ ≤ L * ‖x - y‖)
  (hσs : ∀ x ∈ Metric.closedBall xs δ, cσ ≤ rowMinSingularValue (fderiv ℝ Fs x))

include hδ hL hc hth hFs_zero hLips hσs

section WithDiff
include hFs_diff

/-- Local Q-superlinear convergence to `xStar` for `exactJacIter` in the square case `m = n`. -/
theorem exactJacIter_local_superlinear_convergence_square :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      (∀ k, (exactJacIter Fs (fderiv ℝ Fs) th x0 k).accepted = true) ∧
      Tendsto (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop ∧
      Optimization.ConvergesQSuperlinearlyTo
        (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x) xs := by
  let δ' := min δ (cσ / L)
  have hδ'_pos : 0 < δ' := lt_min hδ (div_pos hc hL)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hsub := Metric.closedBall_subset_closedBall (x := xs) hδ'_le
  obtain ⟨r, hr, hle, hconv⟩ := exactJacIter_local_superlinear_convergence hδ'_pos hL hc hth
    hFs_zero (fun x hx ↦ hFs_diff x (hsub hx)) (fun x hx y hy ↦ hLips x (hsub hx) y (hsub hy))
    (fun x hx ↦ hσs x (hsub hx))
  refine ⟨r, hr, hle.trans hδ'_le, fun x0 hx0 ↦ ?_⟩
  obtain ⟨xHat, hxH, hF_hat, hx_mem, hacc, hdt, hsup⟩ := hconv x0 hx0
  have hrad : ‖xHat - xs‖ ≤ δ' := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxH
  have hclose : L * ‖xHat - xs‖ < 2 * cσ := by
    have hle1 : L * ‖xHat - xs‖ ≤ L * (cσ / L) :=
      mul_le_mul_of_nonneg_left (hrad.trans (min_le_right _ _)) hL.le
    rw [mul_div_cancel₀ cσ hL.ne'] at hle1
    linarith
  have hxHat_eq : xHat = xs := eq_xStar_of_zero_square hδ.le hL.le hc hFs_zero hFs_diff hLips
    (hσs xs (Metric.mem_closedBall_self hδ.le)) (hsub hxH) hclose hF_hat
  exact ⟨fun k ↦ hsub (hx_mem k), hacc, hdt, hxHat_eq ▸ hsup⟩

end WithDiff

/-- `ContDiff ℝ 1 Fs` specialization of `exactJacIter_local_superlinear_convergence_square`. -/
theorem exactJacIter_local_superlinear_convergence_square_of_contDiff (hFc : ContDiff ℝ 1 Fs) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      (∀ k, (exactJacIter Fs (fderiv ℝ Fs) th x0 k).accepted = true) ∧
      Tendsto (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop ∧
      Optimization.ConvergesQSuperlinearlyTo
        (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x) xs :=
  exactJacIter_local_superlinear_convergence_square hδ hL hc hth hFs_zero
    (fun x _ ↦ hFc.differentiable_one x) hLips hσs

end ExactJacSquareNeighborhood

end ExactJacSuperlinear

/-! ### Local Q-Linear Convergence for `updjk1Iter` and `alg1LiteralIter` -/

section Updjk1QLinear

private lemma updjk1Iter_local_qLinear_trapping {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ δ₀ L cσ ρ : ℝ} {th : TrustRegionThresholds}
    (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < cσ) (hth : th.Admissible) (hF_zero : F xStar = 0)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ₀ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      ∃ xHat ∈ Metric.closedBall xStar δ₀, F xHat = 0 ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ₀) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).accepted = true) ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).dt) atTop atTop ∧
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) xHat ρ := by
  let Mj : ℝ := ‖fderiv ℝ F xStar‖ + L * δ + 1
  let Mf : ℝ := ‖fderiv ℝ F xStar‖ + 2 * L * δ + 1
  have hMj_pos : 0 < Mj := by positivity
  have hMf_pos : 0 < Mf := by positivity
  let q0 : ℝ := ρ * cσ / (2 * (1 + ρ) * Mj + ρ * cσ)
  have hq0_pos : 0 < q0 := by positivity
  have hq0_lt : q0 < 1 := by
    have hpos_term : 0 < 2 * (1 + ρ) * Mj := by positivity
    exact (div_lt_one (by positivity)).mpr (by linarith)
  let C_err : ℝ := (2 * L / cσ) + (L / (2 * cσ ^ 2)) * Mf + 1
  have hCerr_pos : 0 < C_err := by positivity
  let δ₁ : ℝ := min δ₀ (q0 / (2 * C_err))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by positivity)
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := min_le_left _ _
  have hδ₁_le_δ : δ₁ ≤ δ := hδ₁_le_δ₀.trans hδ₀_le
  obtain ⟨r, hr, hle, htrap⟩ :=
    updjk1Iter_local_trapping hδ hL.le hc hth hF_zero hF_diff hLip hσ hδ₁_pos hδ₁_le_δ
  refine ⟨r, hr, hle.trans hδ₁_le_δ₀, fun x0 hx0 ↦ ?_⟩
  obtain ⟨hx, _, hacc, _, hdt_lim, _, xHat, hxH, hF_hat, _, hx_lim⟩ := htrap x0 hx0
  let it := updjk1Iter F (fderiv ℝ F) th x0
  have hx_δ : ∀ k, (it k).x ∈ Metric.closedBall xStar δ :=
    fun k ↦ Metric.closedBall_subset_closedBall hδ₁_le_δ (hx k)
  have hstep_eq : ∀ k,
      (F (it k).x = 0 → (it (k + 1)).x = (it k).x) ∧
      (F (it k).x ≠ 0 →
        (it (k + 1)).x = (it k).x + gcnmStep (it k).dt (it k).jac (F (it k).x)) := by
    intro k
    have ha := hacc (k + 1)
    dsimp only [it]
    rw [updjk1Iter_succ, updjk1Step_def] at ha ⊢
    refine ⟨fun h0 ↦ by rw [ite_eq_left h0], fun h0 ↦ ?_⟩
    rw [ite_eq_right h0]; dsimp only
    rw [ite_eq_right h0] at ha; dsimp only at ha
    have hge : th.etaA ≤ effectiveTrustRatio F (it k).x (it k).dt (it k).jac := by
      by_contra hnot
      rw [ite_eq_right hnot] at ha
      exact Bool.false_ne_true ha
    rw [ite_eq_left hge]
  have hjac_eq : ∀ k, ∃ l ≤ k, (it k).jac = fderiv ℝ F (it l).x :=
    updjk1Iter_exists_jac_eq F (fderiv ℝ F) th x0
  have hσ_k : ∀ k, cσ ≤ rowMinSingularValue (it k).jac := fun k ↦ by
    obtain ⟨l, _, hjl⟩ := hjac_eq k; exact hjl ▸ hσ _ (hx_δ l)
  have htrial_δ : ∀ k, F (it k).x ≠ 0 →
      (it k).x + gcnmStep (it k).dt (it k).jac (F (it k).x) ∈ Metric.closedBall xStar δ := by
    intro k h0
    rw [← (hstep_eq k).2 h0]
    exact hx_δ (k + 1)
  have hstep_up : ∀ k, ‖(it (k + 1)).x - (it k).x‖ ≤ cσ⁻¹ * ‖F (it k).x‖ := fun k ↦ by
    by_cases h0 : F (it k).x = 0
    · rw [(hstep_eq k).1 h0, sub_self, norm_zero]; positivity
    · rw [(hstep_eq k).2 h0, add_sub_cancel_left]
      have hdt := (updjk1Iter_dt_pos F (fderiv ℝ F) hth x0 k).le
      have hdiv : (it k).dt / (cσ * (1 + (it k).dt)) ≤ cσ⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact (by linarith : (it k).dt ≤ 1 + (it k).dt).trans_eq (by field_simp [hc.ne'])
      exact (norm_gcnmStep_le hdt hc (hσ_k k) _).trans
        (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))
  obtain ⟨Kdt, hKdt⟩ := eventually_atTop.mp (tendsto_atTop.mp hdt_lim 1)
  have h1dt_bound : ∃ K1, ∀ k ≥ K1, 1 / (1 + (it k).dt) ≤ q0 / 2 := by
    have h1dt_lim : Tendsto (fun k ↦ 1 / (1 + (it k).dt)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_left atTop 1 hdt_lim)
    exact eventually_atTop.mp (h1dt_lim (Iic_mem_nhds (half_pos hq0_pos)))
  obtain ⟨K1, hK1⟩ := h1dt_bound
  let K := max Kdt K1
  have hstep_lo : ∀ k ≥ K, F (it k).x ≠ 0 →
      ‖F (it k).x‖ ≤ (2 * Mj) * ‖(it (k + 1)).x - (it k).x‖ := fun k hk h0 ↦ by
    rw [(hstep_eq k).2 h0, add_sub_cancel_left]
    obtain ⟨l, _, hjl⟩ := hjac_eq k
    exact norm_gcnmStep_ge_of_opNorm_le hc (hσ_k k)
      (hjl ▸ opNorm_fderiv_le_of_lipschitzOn hδ.le hL.le hLip (hx_δ l))
      (hKdt k (le_trans (le_max_left _ _) hk)) _
  have hF_q : ∀ k ≥ K, ‖F (it (k + 1)).x‖ ≤ q0 * ‖F (it k).x‖ := fun k hk ↦ by
    by_cases h0 : F (it k).x = 0
    · rw [(hstep_eq k).1 h0, h0, norm_zero, mul_zero]
    · obtain ⟨l, _, hjl⟩ := hjac_eq k
      have hkl : ‖(it k).x - (it l).x‖ ≤ 2 * δ₁ := by
        have hkx : ‖(it k).x - xStar‖ ≤ δ₁ := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hx k)
        have hlx : ‖(it l).x - xStar‖ ≤ δ₁ := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hx l)
        rw [show (it k).x - (it l).x = ((it k).x - xStar) - ((it l).x - xStar) by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have hFk : ‖F (it k).x‖ ≤ Mf * δ₁ := by
        have hFsub := norm_F_sub_le_of_lipschitzOn_closedBall hδ.le hL.le hF_diff hLip
          (hx_δ k) (Metric.mem_closedBall_self hδ.le)
        rw [hF_zero, sub_zero] at hFsub
        have hkx : ‖(it k).x - xStar‖ ≤ δ₁ := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hx k)
        exact hFsub.trans (mul_le_mul_of_nonneg_left hkx hMf_pos.le)
      have hstep_b : ‖F (it (k + 1)).x‖ ≤
          (1 / (1 + (it k).dt) + (L / cσ) * ‖(it k).x - (it l).x‖ +
            (L / (2 * cσ ^ 2)) * ‖F (it k).x‖) * ‖F (it k).x‖ := by
        rw [(hstep_eq k).2 h0, hjl]
        exact norm_F_step_le_of_gcnm hF_diff hL.le hLip hc
          (updjk1Iter_dt_pos F (fderiv ℝ F) hth x0 k).le (hx_δ k) (hx_δ l)
          (hσ _ (hx_δ l)) (hjl ▸ htrial_δ k h0)
      have herr_δ : (L / cσ) * ‖(it k).x - (it l).x‖ + (L / (2 * cσ ^ 2)) * ‖F (it k).x‖ ≤
          q0 / 2 := by
        have h1 : (L / cσ) * ‖(it k).x - (it l).x‖ ≤ (2 * L / cσ) * δ₁ := by
          calc
            (L / cσ) * ‖(it k).x - (it l).x‖ ≤ (L / cσ) * (2 * δ₁) := by gcongr
            _ = (2 * L / cσ) * δ₁ := by ring
        have h2 : (L / (2 * cσ ^ 2)) * ‖F (it k).x‖ ≤ ((L / (2 * cσ ^ 2)) * Mf) * δ₁ := by
          calc
            (L / (2 * cσ ^ 2)) * ‖F (it k).x‖ ≤ (L / (2 * cσ ^ 2)) * (Mf * δ₁) := by gcongr
            _ = ((L / (2 * cσ ^ 2)) * Mf) * δ₁ := by ring
        have h3 : ((2 * L / cσ) + (L / (2 * cσ ^ 2)) * Mf) * δ₁ ≤ C_err * δ₁ := by
          have : (2 * L / cσ) + (L / (2 * cσ ^ 2)) * Mf ≤ C_err := by dsimp only [C_err]; linarith
          exact mul_le_mul_of_nonneg_right this hδ₁_pos.le
        have h4 : C_err * δ₁ ≤ q0 / 2 :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hCerr_pos.le).trans_eq
            (by field_simp [hCerr_pos.ne'])
        linarith
      have hfac : 1 / (1 + (it k).dt) + (L / cσ) * ‖(it k).x - (it l).x‖ +
          (L / (2 * cσ ^ 2)) * ‖F (it k).x‖ ≤ q0 := by
        linarith [hK1 k (le_trans (le_max_right _ _) hk), herr_δ]
      exact hstep_b.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
  let δlow : ℝ := (2 * (1 + ρ) * Mj)⁻¹
  have hδlow_pos : 0 < δlow := by positivity
  have h1q0 : 1 - q0 = (2 * (1 + ρ) * Mj) / (2 * (1 + ρ) * Mj + ρ * cσ) := by
    dsimp only [q0]; field_simp [(by positivity : 2 * (1 + ρ) * Mj + ρ * cσ ≠ 0)]; ring
  have hquot : cσ⁻¹ * (q0 / (1 - q0)) = ρ * δlow := by
    rw [h1q0]; dsimp only [q0, δlow]
    field_simp [hc.ne', hMj_pos.ne', (by positivity : 1 + ρ ≠ 0),
      (by positivity : 2 * (1 + ρ) * Mj + ρ * cσ ≠ 0)]
  have hδlow_le : cσ⁻¹ * (q0 / (1 - q0)) + δlow ≤ (2 * Mj)⁻¹ := by
    rw [hquot]
    have hsum : ρ * δlow + δlow = (2 * Mj)⁻¹ := by
      dsimp only [δlow]
      field_simp [hMj_pos.ne', (by positivity : 1 + ρ ≠ 0)]
      ring
    exact hsum.le
  have hrate_eq : (cσ⁻¹ / (1 - q0)) / δlow * q0 = ρ := by
    calc
      (cσ⁻¹ / (1 - q0)) / δlow * q0 = (cσ⁻¹ * (q0 / (1 - q0))) / δlow := by ring
      _ = (ρ * δlow) / δlow := by rw [hquot]
      _ = ρ := mul_div_cancel_right₀ ρ hδlow_pos.ne'
  refine ⟨xHat, Metric.closedBall_subset_closedBall hδ₁_le_δ₀ hxH, hF_hat,
    fun k ↦ Metric.closedBall_subset_closedBall hδ₁_le_δ₀ (hx k), hacc, hdt_lim, ?_⟩
  rw [Optimization.convergesQLinearlyTo_iff]
  refine ⟨hρ0, hρ1, eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩⟩
  have hnext := norm_next_sub_le_of_residual_contraction hx_lim hc hMj_pos hq0_pos hq0_lt
    hq0_pos.le le_rfl (fun j _ ↦ hstep_up j) (fun j _ ↦ (hstep_eq j).1)
    (fun j hj ↦ hstep_lo j (le_trans hk hj)) (fun j hj ↦ hF_q j (le_trans hk hj))
    (hF_q k hk) hδlow_pos hδlow_le
  rw [hrate_eq] at hnext
  simpa only [dist_eq_norm] using hnext

section Updjk1GeneralQLinear

variable {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
  (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < cσ) (hth : th.Admissible) (hF_zero : F xStar = 0)
  (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
  (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
    ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
  (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))

include hδ hL hc hth hF_zero hLip hσ

section WithDiff
include hF_diff

/-- Local Q-linear convergence of `updjk1Iter` for any prescribed rate `ρ ∈ (0, 1)` in the
general underdetermined case `m ≤ n`. -/
theorem updjk1Iter_local_qLinear_convergence {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).accepted = true) ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).dt) atTop atTop ∧
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) xHat ρ :=
  updjk1Iter_local_qLinear_trapping hδ hL hc hth hF_zero hF_diff hLip hσ hδ le_rfl hρ0 hρ1

/-- Local Q-linear convergence of `alg1LiteralIter` for any prescribed rate `ρ ∈ (0, 1)` in the
general underdetermined case `m ≤ n`. -/
theorem alg1LiteralIter_local_qLinear_convergence {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        (∀ k, (alg1LiteralIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
        ((∀ k, F (alg1LiteralIter F (fderiv ℝ F) th x0 k).x ≠ 0) →
          Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).dt) atTop atTop) ∧
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).x) xHat ρ := by
  obtain ⟨r, hr, hle, hconv⟩ := updjk1Iter_local_qLinear_convergence hδ hL hc hth hF_zero hF_diff
    hLip hσ hρ0 hρ1
  refine ⟨r, hr, hle, fun x0 hx0 ↦ ?_⟩
  obtain ⟨xHat, hxH, hF_hat, hx_mem, hacc, hdt, hqlin⟩ := hconv x0 hx0
  have heq : ∀ k, (alg1LiteralIter F (fderiv ℝ F) th x0 k).x =
      (updjk1Iter F (fderiv ℝ F) th x0 k).x :=
    alg1LiteralIter_x_eq_updjk1Iter_x_of_forall_accepted F (fderiv ℝ F) hth x0
      fun j _ ↦ hacc (j + 1)
  have hdtA : (∀ k, F (alg1LiteralIter F (fderiv ℝ F) th x0 k).x ≠ 0) →
      Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).dt) atTop atTop := by
    intro hne
    have hdt_eq : ∀ k, (alg1LiteralIter F (fderiv ℝ F) th x0 k).dt =
        (updjk1Iter F (fderiv ℝ F) th x0 k).dt := fun k ↦
      (alg1LiteralIter_eq_updjk1Iter_of_accepted_before F (fderiv ℝ F) hth x0 k
        (fun j _ ↦ heq j ▸ hne j) (fun j _ ↦ hacc (j + 1))).2.1
    simpa only [hdt_eq] using hdt
  exact ⟨xHat, hxH, hF_hat, fun k ↦ (heq k).symm ▸ hx_mem k, hdtA,
    (Optimization.convergesQLinearlyTo_congr (Eventually.of_forall heq)).mpr hqlin⟩

end WithDiff

/-- `ContDiff ℝ 1 F` specialization of `updjk1Iter_local_qLinear_convergence`. -/
theorem updjk1Iter_local_qLinear_convergence_of_contDiff (hFc : ContDiff ℝ 1 F)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).accepted = true) ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).dt) atTop atTop ∧
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) xHat ρ :=
  updjk1Iter_local_qLinear_convergence hδ hL hc hth hF_zero
    (fun x _ ↦ hFc.differentiable_one x) hLip hσ hρ0 hρ1

/-- `ContDiff ℝ 1 F` specialization of `alg1LiteralIter_local_qLinear_convergence`. -/
theorem alg1LiteralIter_local_qLinear_convergence_of_contDiff (hFc : ContDiff ℝ 1 F)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        (∀ k, (alg1LiteralIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
        ((∀ k, F (alg1LiteralIter F (fderiv ℝ F) th x0 k).x ≠ 0) →
          Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).dt) atTop atTop) ∧
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).x) xHat ρ :=
  alg1LiteralIter_local_qLinear_convergence hδ hL hc hth hF_zero
    (fun x _ ↦ hFc.differentiable_one x) hLip hσ hρ0 hρ1

end Updjk1GeneralQLinear

section Updjk1SquareQLinear

variable {n : ℕ} {Fs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {xs : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
  (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < cσ) (hth : th.Admissible) (hFs_zero : Fs xs = 0)
  (hFs_diff : ∀ x ∈ Metric.closedBall xs δ, DifferentiableAt ℝ Fs x)
  (hLips : ∀ x ∈ Metric.closedBall xs δ, ∀ y ∈ Metric.closedBall xs δ,
    ‖fderiv ℝ Fs x - fderiv ℝ Fs y‖ ≤ L * ‖x - y‖)
  (hσs : ∀ x ∈ Metric.closedBall xs δ, cσ ≤ rowMinSingularValue (fderiv ℝ Fs x))

include hδ hL hc hth hFs_zero hLips hσs

section WithDiff
include hFs_diff

/-- Local Q-linear convergence to `xStar` for `updjk1Iter` with any rate `ρ ∈ (0, 1)` in the
square case `m = n`. -/
theorem updjk1Iter_local_qLinear_convergence_square {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      (∀ k, (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).accepted = true) ∧
      Tendsto (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop ∧
      Optimization.ConvergesQLinearlyTo
        (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x) xs ρ := by
  let δ₀ := min δ (cσ / L)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (div_pos hc hL)
  have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
  obtain ⟨r, hr, hle, hconv⟩ := updjk1Iter_local_qLinear_trapping hδ hL hc hth hFs_zero hFs_diff
    hLips hσs hδ₀_pos hδ₀_le hρ0 hρ1
  refine ⟨r, hr, hle.trans hδ₀_le, fun x0 hx0 ↦ ?_⟩
  obtain ⟨xHat, hxH, hF_hat, hx_mem, hacc, hdt, hqlin⟩ := hconv x0 hx0
  have hrad : ‖xHat - xs‖ ≤ δ₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxH
  have hclose : L * ‖xHat - xs‖ < 2 * cσ := by
    have hle1 : L * ‖xHat - xs‖ ≤ L * (cσ / L) :=
      mul_le_mul_of_nonneg_left (hrad.trans (min_le_right _ _)) hL.le
    rw [mul_div_cancel₀ cσ hL.ne'] at hle1
    linarith
  have hxHat_eq : xHat = xs := eq_xStar_of_zero_square hδ.le hL.le hc hFs_zero hFs_diff hLips
    (hσs xs (Metric.mem_closedBall_self hδ.le)) (Metric.closedBall_subset_closedBall hδ₀_le hxH)
    hclose hF_hat
  exact ⟨fun k ↦ Metric.closedBall_subset_closedBall hδ₀_le (hx_mem k), hacc, hdt,
    hxHat_eq ▸ hqlin⟩

/-- Local Q-linear convergence to `xStar` for `alg1LiteralIter` with any rate `ρ ∈ (0, 1)` in the
square case `m = n`. -/
theorem alg1LiteralIter_local_qLinear_convergence_square {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      ((∀ k, Fs (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x ≠ 0) →
        Tendsto (fun k ↦ (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop) ∧
      Optimization.ConvergesQLinearlyTo
        (fun k ↦ (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x) xs ρ := by
  obtain ⟨r, hr, hle, hconv⟩ := updjk1Iter_local_qLinear_convergence_square hδ hL hc hth hFs_zero
    hFs_diff hLips hσs hρ0 hρ1
  refine ⟨r, hr, hle, fun x0 hx0 ↦ ?_⟩
  obtain ⟨hx_mem, hacc, hdt, hqlin⟩ := hconv x0 hx0
  have heq : ∀ k, (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x =
      (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x :=
    alg1LiteralIter_x_eq_updjk1Iter_x_of_forall_accepted Fs (fderiv ℝ Fs) hth x0
      fun j _ ↦ hacc (j + 1)
  have hdtA : (∀ k, Fs (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x ≠ 0) →
      Tendsto (fun k ↦ (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop := by
    intro hne
    have hdt_eq : ∀ k, (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).dt =
        (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).dt := fun k ↦
      (alg1LiteralIter_eq_updjk1Iter_of_accepted_before Fs (fderiv ℝ Fs) hth x0 k
        (fun j _ ↦ heq j ▸ hne j) (fun j _ ↦ hacc (j + 1))).2.1
    simpa only [hdt_eq] using hdt
  exact ⟨fun k ↦ (heq k).symm ▸ hx_mem k, hdtA,
    (Optimization.convergesQLinearlyTo_congr (Eventually.of_forall heq)).mpr hqlin⟩

end WithDiff

/-- `ContDiff ℝ 1 Fs` specialization of `updjk1Iter_local_qLinear_convergence_square`. -/
theorem updjk1Iter_local_qLinear_convergence_square_of_contDiff (hFc : ContDiff ℝ 1 Fs)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      (∀ k, (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).accepted = true) ∧
      Tendsto (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop ∧
      Optimization.ConvergesQLinearlyTo
        (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x) xs ρ :=
  updjk1Iter_local_qLinear_convergence_square hδ hL hc hth hFs_zero
    (fun x _ ↦ hFc.differentiable_one x) hLips hσs hρ0 hρ1

/-- `ContDiff ℝ 1 Fs` specialization of `alg1LiteralIter_local_qLinear_convergence_square`. -/
theorem alg1LiteralIter_local_qLinear_convergence_square_of_contDiff (hFc : ContDiff ℝ 1 Fs)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      ((∀ k, Fs (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x ≠ 0) →
        Tendsto (fun k ↦ (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop) ∧
      Optimization.ConvergesQLinearlyTo
        (fun k ↦ (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x) xs ρ :=
  alg1LiteralIter_local_qLinear_convergence_square hδ hL hc hth hFs_zero
    (fun x _ ↦ hFc.differentiable_one x) hLips hσs hρ0 hρ1

end Updjk1SquareQLinear

end Updjk1QLinear

/-! ### Local Curved-Manifold Non-Vacuity Witness (`m = 1 < n = 2`) -/

section CurvedManifoldWitness

private noncomputable abbrev curveE10 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def curveProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
private lemma curveProj_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    curveProj i x = x i :=
  rfl

private noncomputable def curvedMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  (x 0 + (1 / 2 : ℝ) * x 1 ^ 2) • curveE10

private lemma contDiff_curvedMap : ContDiff ℝ 1 curvedMap := by
  have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (curveProj 0).contDiff
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (curveProj 1).contDiff
  exact (h0.add (contDiff_const.mul (h1.pow 2))).smul contDiff_const

private noncomputable def curvedJac (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (curveProj 0 + (x 1) • curveProj 1).smulRight curveE10

private lemma fderiv_curvedMap (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ curvedMap x = curvedJac x := by
  have hp1 := (curveProj 1).hasFDerivAt (x := x)
  have h11 := (hp1.mul hp1).const_mul (1 / 2 : ℝ)
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * u 1 ^ 2)
      (x 1 • curveProj 1) x :=
    (h11.congr_fderiv (by ext v; simp [curveProj_apply]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [sq, curveProj_apply])
  exact (((curveProj 0).hasFDerivAt.add hsq).smul_const curveE10).fderiv

private lemma lipschitz_fderiv_curvedMap (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ curvedMap x - fderiv ℝ curvedMap y‖ ≤ 1 * ‖x - y‖ := by
  rw [fderiv_curvedMap, fderiv_curvedMap]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have happ : (curvedJac x - curvedJac y) v = ((x 1 - y 1) * v 1) • curveE10 := by
    simp only [curvedJac, sub_apply, ContinuousLinearMap.smulRight_apply,
      add_apply, smul_apply, smul_eq_mul, curveProj_apply]
    rw [← sub_smul]; congr 1; ring
  have he : ‖curveE10‖ = 1 := by simp [curveE10]
  have hx1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hv1 : |v 1| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  rw [happ, norm_smul, Real.norm_eq_abs, he, mul_one, abs_mul, one_mul]
  exact mul_le_mul hx1 hv1 (abs_nonneg _) (norm_nonneg _)

private lemma rowMinSingularValue_fderiv_curvedMap (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ rowMinSingularValue (fderiv ℝ curvedMap x) := by
  let b0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hb0 : ‖b0‖ = 1 := by simp [b0]
  have hJb0 : fderiv ℝ curvedMap x b0 = curveE10 := by
    rw [fderiv_curvedMap]
    simp [curvedJac, b0, EuclideanSpace.single]
  have hrange : LinearMap.range (fderiv ℝ curvedMap x).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦ ⟨y 0 • b0, by
      change (fderiv ℝ curvedMap x) (y 0 • b0) = y
      rw [map_smul, hJb0]; ext i; fin_cases i; simp [curveE10, EuclideanSpace.single]⟩
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ curvedMap x).toLinearMap) = 1 := by
    rw [hrange, finrank_top, finrank_euclideanSpace_fin]
  have hAdj_ne : (fderiv ℝ curvedMap x).adjoint ≠ 0 := fun h0 ↦ by
    have h1 := ContinuousLinearMap.adjoint_inner_left (fderiv ℝ curvedMap x) b0 curveE10
    rw [h0, zero_apply, inner_zero_left, hJb0, real_inner_self_eq_norm_sq,
      show ‖curveE10‖ = 1 by simp [curveE10]] at h1
    norm_num at h1
  obtain ⟨u, _, hu_norm, hu_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hAdj_ne
  have he1 : ‖curveE10‖ = 1 := by simp [curveE10]
  have hu0 : |u 0| = 1 := by
    have h1 := hu_norm
    have hu_eq' : u = u 0 • curveE10 := by
      ext i; fin_cases i; simp [curveE10, EuclideanSpace.single]
    rw [hu_eq', norm_smul, Real.norm_eq_abs, he1, mul_one] at h1; exact h1
  have hadj_norm : ‖(fderiv ℝ curvedMap x).adjoint u‖ =
      ‖(fderiv ℝ curvedMap x).adjoint curveE10‖ := by
    have hu_eq' : u = u 0 • curveE10 := by
      ext i; fin_cases i; simp [curveE10, EuclideanSpace.single]
    conv_lhs => rw [hu_eq']
    rw [map_smul, norm_smul, Real.norm_eq_abs, hu0, one_mul]
  have hinner : ⟪(fderiv ℝ curvedMap x).adjoint curveE10, b0⟫_ℝ = 1 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hJb0, real_inner_self_eq_norm_sq, he1, one_pow]
  have hle := real_inner_le_norm ((fderiv ℝ curvedMap x).adjoint curveE10) b0
  rw [hinner, hb0, mul_one] at hle
  have hsmv : rowMinSingularValue (fderiv ℝ curvedMap x) =
      (fderiv ℝ curvedMap x).adjoint.smallestNonzeroSingularValue := by
    rw [ContinuousLinearMap.smallestNonzeroSingularValue_adjoint,
      ContinuousLinearMap.smallestNonzeroSingularValue_def, hrank, ite_eq_right one_ne_zero,
      rowMinSingularValue_def]
  rwa [hsmv, ← hu_eq, hadj_norm]

/-- Non-vacuity witness on a smooth nonlinear curved underdetermined system
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)` (`x ↦ (x₀ + (1/2) x₁²) • e₀`) with
non-singleton curved zero manifold: all standing local hypotheses hold around `xStar = 0`, and
there exists a starting point `x0` with `F x0 ≠ 0` from which `exactJacIter` converges
Q-superlinearly to a zero `xHatE` (`Δt_k → ∞`) while `updjk1Iter` and `alg1LiteralIter` converge
Q-linearly with rate `1 / 2` to a zero `xHatU`. -/
theorem exists_curved_underdetermined_local_convergence_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (xStar yAlt x0 : EuclideanSpace ℝ (Fin 2)) (δ L cσ : ℝ),
      ContDiff ℝ 1 F ∧ F xStar = 0 ∧ F yAlt = 0 ∧ yAlt ≠ xStar ∧
      fderiv ℝ F yAlt ≠ fderiv ℝ F xStar ∧
      0 < δ ∧ 0 < L ∧ 0 < cσ ∧
      (∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
        ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x)) ∧
      x0 ∈ Metric.closedBall xStar δ ∧ F x0 ≠ 0 ∧
      (∃ xHatE ∈ Metric.closedBall xStar δ, F xHatE = 0 ∧
        (∀ k, (exactJacIter F (fderiv ℝ F) defaultThresholds x0 k).accepted = true) ∧
        Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) defaultThresholds x0 k).dt) atTop atTop ∧
        Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (exactJacIter F (fderiv ℝ F) defaultThresholds x0 k).x) xHatE) ∧
      (∃ xHatU ∈ Metric.closedBall xStar δ, F xHatU = 0 ∧
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x) xHatU (1 / 2) ∧
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x) xHatU (1 / 2)) := by
  have hadm := admissible_defaultThresholds
  have hdiff : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      DifferentiableAt ℝ curvedMap x := fun x _ ↦ contDiff_curvedMap.differentiable_one x
  have hlip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖fderiv ℝ curvedMap x - fderiv ℝ curvedMap y‖ ≤ 1 * ‖x - y‖ :=
    fun x _ y _ ↦ lipschitz_fderiv_curvedMap x y
  have hsig : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      1 ≤ rowMinSingularValue (fderiv ℝ curvedMap x) :=
    fun x _ ↦ rowMinSingularValue_fderiv_curvedMap x
  have hz0 : curvedMap 0 = 0 := by simp [curvedMap]
  obtain ⟨rE, hrE, hrE_le, hconvE⟩ := exactJacIter_local_superlinear_convergence zero_lt_one
    zero_lt_one zero_lt_one hadm hz0 hdiff hlip hsig
  obtain ⟨rU, hrU, hrU_le, hconvU⟩ := updjk1Iter_local_qLinear_convergence zero_lt_one
    zero_lt_one zero_lt_one hadm hz0 hdiff hlip hsig (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let ρ0 := min rE rU
  have hρ0_pos : 0 < ρ0 := lt_min hrE hrU
  let x0 : EuclideanSpace ℝ (Fin 2) := ρ0 • EuclideanSpace.single 1 (1 : ℝ)
  have hx0_norm : ‖x0‖ = ρ0 := by
    have h1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp
    rw [norm_smul, Real.norm_of_nonneg hρ0_pos.le, h1, mul_one]
  have hx0_rE : x0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) rE := by
    rw [Metric.mem_closedBall, dist_zero_right, hx0_norm]; exact min_le_left _ _
  have hx0_rU : x0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) rU := by
    rw [Metric.mem_closedBall, dist_zero_right, hx0_norm]; exact min_le_right _ _
  have hx0_δ : x0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.closedBall_subset_closedBall hrE_le hx0_rE
  have hx0_ne : curvedMap x0 ≠ 0 := fun h0 ↦ by
    have hc0 := congrFun (congrArg WithLp.ofLp h0) 0
    have hval : (curvedMap x0) 0 = (1 / 2 : ℝ) * ρ0 ^ 2 := by
      simp [curvedMap, x0, curveE10, EuclideanSpace.single]
    rw [hval] at hc0
    simp only [PiLp.zero_apply] at hc0
    have : 0 < (1 / 2 : ℝ) * ρ0 ^ 2 := by positivity
    linarith
  let yAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 / 8 : ℝ), 1 / 2]
  have hy_zero : curvedMap yAlt = 0 := by
    have hval : yAlt 0 + (1 / 2 : ℝ) * yAlt 1 ^ 2 = 0 := by norm_num [yAlt]
    rw [curvedMap, hval, zero_smul]
  have hy_ne : yAlt ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [yAlt] at h1
  have hy_jac : fderiv ℝ curvedMap yAlt ≠ fderiv ℝ curvedMap 0 := fun h ↦ by
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have happ := DFunLike.congr_fun h e1
    rw [fderiv_curvedMap, fderiv_curvedMap] at happ
    have hc0 := congrFun (congrArg WithLp.ofLp happ) 0
    simp [curvedJac, yAlt, e1, curveE10, EuclideanSpace.single] at hc0
  obtain ⟨xHatE, hxHE, hFE, _, haccE, hdtE, hsupE⟩ := hconvE x0 hx0_rE
  obtain ⟨xHatU, hxHU, hFU, _, haccU, _, hlinU⟩ := hconvU x0 hx0_rU
  have heq : ∀ k, (alg1LiteralIter curvedMap (fderiv ℝ curvedMap) defaultThresholds x0 k).x =
      (updjk1Iter curvedMap (fderiv ℝ curvedMap) defaultThresholds x0 k).x :=
    alg1LiteralIter_x_eq_updjk1Iter_x_of_forall_accepted curvedMap (fderiv ℝ curvedMap) hadm x0
      fun j _ ↦ haccU (j + 1)
  have hlinA : Optimization.ConvergesQLinearlyTo
      (fun k ↦ (alg1LiteralIter curvedMap (fderiv ℝ curvedMap) defaultThresholds x0 k).x)
      xHatU (1 / 2) :=
    (Optimization.convergesQLinearlyTo_congr (Eventually.of_forall heq)).mpr hlinU
  exact ⟨curvedMap, 0, yAlt, x0, 1, 1, 1, contDiff_curvedMap, hz0, hy_zero, hy_ne, hy_jac,
    zero_lt_one, zero_lt_one, zero_lt_one, hlip, hsig, hx0_δ, hx0_ne,
    ⟨xHatE, hxHE, hFE, haccE, hdtE, hsupE⟩,
    ⟨xHatU, hxHU, hFU, hlinU, hlinA⟩⟩

end CurvedManifoldWitness

end Papers.arxiv_2103_05829
