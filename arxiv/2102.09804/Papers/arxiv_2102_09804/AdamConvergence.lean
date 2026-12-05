module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß, "Local
   Convergence of Adaptive Gradient Descent Optimizers", arXiv:2102.09804 (v1),
   https://arxiv.org/abs/2102.09804. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09804.AdamJacobian
public import Papers.arxiv_2102_09804.AppendixPillars
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local Exponential Convergence of Smoothed, Original, and Upstream ADAM

Formalization of the local exponential convergence corollaries from Section III of Bock and Weiß
(`arXiv:2102.09804v1`), together with the convergence bridge to upstream
`Optimization.adamFeedback`:

1. **Corollary III.4 (``)**: bias-factor decay bound
   `abs_one_sub_adamBiasFactor_le`, perturbation envelope `exists_norm_adamBiasPerturbation_le`,
   non-autonomous local exponential stability `isNonautoLocallyExpStablePt_adamSystem`, and orbit
   convergence `tendsto_adamOrbit_of_near` / `tendsto_adamInitOrbit_of_near`.
2. **Corollary III.5 (``)**: denominator perturbation
   estimate `abs_inv_sqrt_add_sub_inv_sqrt_add_sq_le`, little-o bound `origAdamDisturbance_littleO`,
   and local exponential stability `isLocallyExpStablePt_origAdamAutonomous` (with `_of_sup'`,
   `_of_isLocalMin`, `_of_strictConvexOn`, and `tendsto_origAdamAutonomous_of_near`).
3. **Corollary III.6 (``)**: bias-perturbation bound
   `exists_norm_origAdamBiasPerturbation_le`, non-autonomous local exponential stability
   `isNonautoLocallyExpStablePt_origAdamSystem`, and orbit convergence
   `tendsto_origAdamOrbit_of_near` / `tendsto_origAdamInitOrbit_of_near`.
4. **Upstream `Optimization.adamFeedback` Bridge**: time-dependent rescaled-`ε` dynamical system
   `adamFeedbackSystem`, exact trajectory equivalence `adamFeedback_eq_toAdamState_nonautoOrbit`,
   perturbation estimate `exists_norm_adamFeedbackPerturbation_le`, and local exponential
   convergence `tendsto_adamFeedback_of_near`.

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Smoothed ADAM (Cor III.4)**: `adamOrbit_eq_nonautoOrbit`, `adamInitOrbit_eq_nonautoOrbit`,
  `abs_one_sub_adamBiasFactor_le`, `exists_norm_adamBiasPerturbation_le`,
  `isNonautoLocallyExpStablePt_adamSystem`, `tendsto_adamOrbit_of_near`,
  `tendsto_adamInitOrbit_of_near`.
- **Original ADAM without bias correction (Cor III.5)**:
  `abs_inv_sqrt_add_sub_inv_sqrt_add_sq_le`, `origAdamDisturbance_littleO`,
  `isLocallyExpStablePt_origAdamAutonomous`, `isLocallyExpStablePt_origAdamAutonomous_of_sup'`,
  `isLocallyExpStablePt_origAdamAutonomous_of_isLocalMin`,
  `isLocallyExpStablePt_origAdamAutonomous_of_strictConvexOn`,
  `tendsto_origAdamAutonomous_of_near`.
- **Original ADAM with bias correction (Cor III.6)**:
  `origAdamOrbit_eq_nonautoOrbit`, `origAdamInitOrbit_eq_nonautoOrbit`,
  `exists_norm_origAdamBiasPerturbation_le`, `isNonautoLocallyExpStablePt_origAdamSystem`,
  `tendsto_origAdamOrbit_of_near`, `tendsto_origAdamInitOrbit_of_near`.
- **Upstream bridge**: `adamFeedbackSystem`, `adamFeedback_eq_toAdamState_nonautoOrbit`,
  `exists_norm_adamFeedbackPerturbation_le`, `isNonautoLocallyExpStablePt_adamFeedbackSystem`,
  `tendsto_adamFeedback_of_near`.

## Source correspondence

Formalized from `arXiv:2102.09804v1`
(`Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex`):
- `` (Section III, L548-609): `abs_one_sub_adamBiasFactor_le`,
  `exists_norm_adamBiasPerturbation_le`, `isNonautoLocallyExpStablePt_adamSystem`,
  `tendsto_adamOrbit_of_near`, `tendsto_adamInitOrbit_of_near`.
- `` (Section III.A, L870-917):
  `abs_inv_sqrt_add_sub_inv_sqrt_add_sq_le`, `origAdamDisturbance_littleO`,
  `isLocallyExpStablePt_origAdamAutonomous`,
  `isLocallyExpStablePt_origAdamAutonomous_of_strictConvexOn`, `tendsto_origAdamAutonomous_of_near`.
- Corollary III.6 (Section III.A, L918-950): `exists_norm_origAdamBiasPerturbation_le`,
  `isNonautoLocallyExpStablePt_origAdamSystem`, `tendsto_origAdamOrbit_of_near`,
  `tendsto_origAdamInitOrbit_of_near`.

## Formalization Notes

1. Positivity `0 < ε` is assumed throughout (repairing the negative-`ε` ambiguity of
   ``).
2. In the proof of ``, the text bounds
   `‖h(x_t)‖ ≤ (α / ε) ‖x_t - x_*‖`, which does not by itself supply a sufficiently small
   constant for Theorem B.5 when `α / ε` is not small; `origAdamDisturbance_littleO` proves the
   sharp `o(‖x - x_*‖)` estimate instead, yielding local exponential stability without extra
   smallness on `α / ε` and without global strict convexity.
-/

public section

open Filter
open scoped Gradient Topology

namespace Papers.arxiv_2102_09804

/-! ### Private analytic and Euclidean helpers -/

section PrivateHelpers

private lemma norm_toLp_le_mul_of_abs_le {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hle : ∀ i : Fin n, |a i| ≤ γ * |b i|) :
    ‖WithLp.toLp 2 a‖ ≤ γ * ‖WithLp.toLp 2 b‖ := by
  have hsq : ‖WithLp.toLp 2 a‖ ^ 2 ≤ (γ * ‖WithLp.toLp 2 b‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, mul_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hle i
    have hi_sq : |a i| ^ 2 ≤ (γ * |b i|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hi 2
    simpa [sq_abs, mul_pow] using hi_sq
  exact le_of_sq_le_sq hsq (mul_nonneg hγ (norm_nonneg _))

private lemma norm_vecDiv_le_of_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : 0 < c) (hv : ∀ i : Fin n, c ≤ v i) :
    ‖vecDiv u v‖ ≤ (1 / c) * ‖u‖ := by
  have h : ‖WithLp.toLp 2 (fun i : Fin n ↦ u i / v i)‖ ≤
      (1 / c) * ‖WithLp.toLp 2 u.ofLp‖ := by
    refine norm_toLp_le_mul_of_abs_le (by positivity) fun i ↦ ?_
    have hvi : 0 < v i := lt_of_lt_of_le hc (hv i)
    rw [abs_div, abs_of_pos hvi, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc (hv i)) (abs_nonneg _)
  simpa [vecDiv_def] using h

private lemma exists_norm_grad_le_near {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) :
    ∃ r > 0, ∃ L_g : ℝ, 1 ≤ L_g ∧
      ∀ w ∈ Metric.ball w_star r, ‖∇ f w‖ ≤ L_g * ‖w - w_star‖ := by
  have hlo := hf.hasFDerivAt_gradient.isLittleO.bound zero_lt_one
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlo
  have hnorm_H : 0 ≤ ‖TauCeti.hessianOperator f w_star‖ := norm_nonneg _
  refine ⟨r, hr, ‖TauCeti.hessianOperator f w_star‖ + 1, by linarith, fun w hw ↦ ?_⟩
  have hw_bound := hball (by simpa [dist_eq_norm] using hw)
  rw [hcrit, sub_zero, one_mul] at hw_bound
  calc ‖∇ f w‖
      = ‖(∇ f w - TauCeti.hessianOperator f w_star (w - w_star)) +
          TauCeti.hessianOperator f w_star (w - w_star)‖ := by congr 1; abel
    _ ≤ ‖∇ f w - TauCeti.hessianOperator f w_star (w - w_star)‖ +
          ‖TauCeti.hessianOperator f w_star (w - w_star)‖ := norm_add_le _ _
    _ ≤ ‖w - w_star‖ + ‖TauCeti.hessianOperator f w_star‖ * ‖w - w_star‖ :=
          add_le_add hw_bound ((TauCeti.hessianOperator f w_star).le_opNorm _)
    _ = (‖TauCeti.hessianOperator f w_star‖ + 1) * ‖w - w_star‖ := by ring

private lemma exists_norm_adamNextM_le {n : ℕ} {β₁ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) :
    ∃ r > 0, ∃ L_m ≥ 0, ∀ x ∈ Metric.ball (threeBlock 0 0 w_star) r,
      ‖adamNextM β₁ f (block1 x) (block3 x)‖ ≤ L_m * ‖x - threeBlock 0 0 w_star‖ := by
  obtain ⟨r, hr, L_g, hLg1, hgrad⟩ := exists_norm_grad_le_near hf hcrit
  let L_m : ℝ := β₁ + (1 - β₁) * L_g
  have hLm : 0 ≤ L_m := by
    have h1 : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁1
    have hLg0 : 0 ≤ L_g := by linarith
    exact add_nonneg hβ₁0 (mul_nonneg h1 hLg0)
  refine ⟨r, hr, L_m, hLm, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hx1 : ‖block1 x‖ ≤ ‖x - threeBlock 0 0 w_star‖ := by
    simpa [block1_sub, block1_threeBlock, sub_zero] using norm_block1_le (x - threeBlock 0 0 w_star)
  have hx3 : ‖block3 x - w_star‖ ≤ ‖x - threeBlock 0 0 w_star‖ := by
    simpa [block3_sub, block3_threeBlock] using norm_block3_le (x - threeBlock 0 0 w_star)
  have hw_ball : block3 x ∈ Metric.ball w_star r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hx3 hx
  have h1β₁ : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁1
  calc ‖adamNextM β₁ f (block1 x) (block3 x)‖
      = ‖β₁ • block1 x + (1 - β₁) • ∇ f (block3 x)‖ := by rw [adamNextM_def]
    _ ≤ ‖β₁ • block1 x‖ + ‖(1 - β₁) • ∇ f (block3 x)‖ := norm_add_le _ _
    _ = β₁ * ‖block1 x‖ + (1 - β₁) * ‖∇ f (block3 x)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁0, Real.norm_of_nonneg h1β₁]
    _ ≤ β₁ * ‖x - threeBlock 0 0 w_star‖ + (1 - β₁) * (L_g * ‖block3 x - w_star‖) := by
          gcongr
          exact hgrad (block3 x) hw_ball
    _ ≤ β₁ * ‖x - threeBlock 0 0 w_star‖ +
          (1 - β₁) * (L_g * ‖x - threeBlock 0 0 w_star‖) := by
          have hLg0 : 0 ≤ L_g := by linarith
          gcongr
    _ = L_m * ‖x - threeBlock 0 0 w_star‖ := by dsimp [L_m]; ring

private lemma gradient_eq_zero_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMin f w_star) :
    ∇ f w_star = 0 := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, hmin.fderiv_eq_zero, map_zero]

private lemma isLocalMin_of_isMinOn_univ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn f Set.univ w_star) :
    IsLocalMin f w_star :=
  Filter.Eventually.of_forall fun w ↦ hmin (Set.mem_univ w)

private lemma strictMin_of_strictConvexOn_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hconv : StrictConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ w_star) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ w_star) :
    f w_star < f w := by
  have hmid : f ((1 / 2 : ℝ) • w_star + (1 / 2 : ℝ) • w) <
      (1 / 2 : ℝ) * f w_star + (1 / 2 : ℝ) * f w :=
    hconv.2 (Set.mem_univ w_star) (Set.mem_univ w) hw.symm
      (by norm_num) (by norm_num) (by norm_num)
  have hle : f w_star ≤ f ((1 / 2 : ℝ) • w_star + (1 / 2 : ℝ) • w) :=
    hmin (Set.mem_univ _)
  linarith

private lemma initOrbit_convergence_of_stable {n : ℕ}
    {T : ℕ → ThreeBlockSpace n → ThreeBlockSpace n} {w_star : EuclideanSpace ℝ (Fin n)}
    (hstab : Dynamics.IsNonautoLocallyExpStablePt T (threeBlock 0 0 w_star)) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ, ‖Dynamics.nonautoOrbit T (threeBlock 0 0 w₀) t -
            threeBlock 0 0 w_star‖ ≤ K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ Dynamics.nonautoOrbit T (threeBlock 0 0 w₀) t)
          atTop (𝓝 (threeBlock 0 0 w_star)) ∧
        Tendsto (fun t : ℕ ↦ block3 (Dynamics.nonautoOrbit T (threeBlock 0 0 w₀) t))
          atTop (𝓝 w_star) := by
  rcases hstab with ⟨_, δ, hδ, K, hK, c, ⟨hc0, hc1⟩, hbound⟩
  refine ⟨δ, hδ, K, hK, c, ⟨hc0, hc1⟩, fun w₀ hw₀ ↦ ?_⟩
  have hx₀ : ‖threeBlock (0 : EuclideanSpace ℝ (Fin n)) 0 w₀ -
      threeBlock 0 0 w_star‖ < δ := by
    rwa [threeBlock_sub, sub_zero, norm_threeBlock_zero_zero]
  have hdecay : ∀ t : ℕ,
      ‖Dynamics.nonautoOrbit T (threeBlock 0 0 w₀) t - threeBlock 0 0 w_star‖ ≤
        K * c ^ t * ‖w₀ - w_star‖ := fun t ↦ by
    simpa [threeBlock_sub, sub_zero, norm_threeBlock_zero_zero] using hbound _ hx₀ t
  have htend_norm : Tendsto
      (fun t : ℕ ↦ ‖Dynamics.nonautoOrbit T (threeBlock 0 0 w₀) t - threeBlock 0 0 w_star‖)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℕ ↦ (K * ‖w₀ - w_star‖) * c ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul (K * ‖w₀ - w_star‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
    exact (hdecay t).trans_eq (by ring)
  have htend : Tendsto (fun t : ℕ ↦ Dynamics.nonautoOrbit T (threeBlock 0 0 w₀) t)
      atTop (𝓝 (threeBlock 0 0 w_star)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  have htend3 : Tendsto (fun t : ℕ ↦ block3 (Dynamics.nonautoOrbit T (threeBlock 0 0 w₀) t))
      atTop (𝓝 w_star) := by
    have hcont : ContinuousAt (block3CLM n) (threeBlock 0 0 w_star) :=
      (block3CLM n).continuous.continuousAt
    have hcomp := hcont.tendsto.comp htend
    simpa [Function.comp_def, block3CLM_apply, block3_threeBlock] using hcomp
  exact ⟨hdecay, htend, htend3⟩

end PrivateHelpers

/-! ### Corollary III.4: Local exponential convergence of smoothed ADAM -/

section SmoothedAdamConvergence

/-- The recursive orbit `adamOrbit` coincides with `Dynamics.nonautoOrbit (adamSystem ...)`. -/
theorem adamOrbit_eq_nonautoOrbit {n : ℕ} (α ε β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : ThreeBlockSpace n) (t : ℕ) :
    adamOrbit α ε β₁ β₂ f x₀ t =
      Dynamics.nonautoOrbit (adamSystem α ε β₁ β₂ f) x₀ t := by
  induction t with
  | zero => simp [adamOrbit_zero]
  | succ t ih => simp [adamOrbit_succ, Dynamics.nonautoOrbit_succ, ih]

/-- The zero-moment initialized orbit `adamInitOrbit` coincides with `Dynamics.nonautoOrbit`
started from `threeBlock 0 0 w₀`. -/
theorem adamInitOrbit_eq_nonautoOrbit {n : ℕ} (α ε β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    adamInitOrbit α ε β₁ β₂ f w₀ t =
      Dynamics.nonautoOrbit (adamSystem α ε β₁ β₂ f) (threeBlock 0 0 w₀) t := by
  rw [adamInitOrbit_def, adamOrbit_eq_nonautoOrbit]

/-- Exponential decay bound
`|1 - √(1 - β₂^(t+1)) / (1 - β₁^(t+1))| ≤ 4 / (1 - β₁)^2 * (max β₁ β₂)^t`
for all `β₁, β₂ ∈ [0, 1)` and `t : ℕ`. -/
theorem abs_one_sub_adamBiasFactor_le {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    |1 - adamBiasFactor β₁ β₂ t| ≤ (4 / (1 - β₁) ^ 2) * (max β₁ β₂) ^ t := by
  have hβ₁p_le : β₁ ^ (t + 1) ≤ β₁ :=
    pow_le_of_le_one hβ₁0 hβ₁1.le (Nat.succ_ne_zero t)
  have h1β₁_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hden1 : 1 - β₁ ≤ 1 - β₁ ^ (t + 1) := by linarith
  have hden1_pos : 0 < 1 - β₁ ^ (t + 1) := lt_of_lt_of_le h1β₁_pos hden1
  have hβ₂_lt : β₂ ^ (t + 1) < 1 := pow_lt_one₀ hβ₂0 hβ₂1 (Nat.succ_ne_zero t)
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - β₂ ^ (t + 1)) := Real.sqrt_nonneg _
  have hden2 : 1 - β₁ ≤ (1 - β₁ ^ (t + 1)) + Real.sqrt (1 - β₂ ^ (t + 1)) := by linarith
  have hden2_pos : 0 < (1 - β₁ ^ (t + 1)) + Real.sqrt (1 - β₂ ^ (t + 1)) :=
    lt_of_lt_of_le h1β₁_pos hden2
  have hrat :
      1 - adamBiasFactor β₁ β₂ t =
        (β₂ ^ (t + 1) - 2 * β₁ ^ (t + 1) + β₁ ^ (2 * (t + 1))) /
          ((1 - β₁ ^ (t + 1)) * ((1 - β₁ ^ (t + 1)) + Real.sqrt (1 - β₂ ^ (t + 1)))) := by
    have hsq : Real.sqrt (1 - β₂ ^ (t + 1)) ^ 2 = 1 - β₂ ^ (t + 1) :=
      Real.sq_sqrt (by linarith)
    have hpow2 : β₁ ^ (2 * (t + 1)) = (β₁ ^ (t + 1)) ^ 2 := by
      rw [mul_comm 2 (t + 1), pow_mul]
    have hdiff : ((1 - β₁ ^ (t + 1)) - Real.sqrt (1 - β₂ ^ (t + 1))) *
        ((1 - β₁ ^ (t + 1)) + Real.sqrt (1 - β₂ ^ (t + 1))) =
        β₂ ^ (t + 1) - 2 * β₁ ^ (t + 1) + β₁ ^ (2 * (t + 1)) := by
      calc ((1 - β₁ ^ (t + 1)) - Real.sqrt (1 - β₂ ^ (t + 1))) *
            ((1 - β₁ ^ (t + 1)) + Real.sqrt (1 - β₂ ^ (t + 1)))
          = (1 - β₁ ^ (t + 1)) ^ 2 - Real.sqrt (1 - β₂ ^ (t + 1)) ^ 2 := by ring
        _ = β₂ ^ (t + 1) - 2 * β₁ ^ (t + 1) + β₁ ^ (2 * (t + 1)) := by
            rw [hsq, hpow2]; ring
    rw [adamBiasFactor_def, one_sub_div hden1_pos.ne',
      div_eq_div_iff hden1_pos.ne' (mul_pos hden1_pos hden2_pos).ne', ← hdiff]
    ring
  have hden_ge : (1 - β₁) ^ 2 ≤
      (1 - β₁ ^ (t + 1)) * ((1 - β₁ ^ (t + 1)) + Real.sqrt (1 - β₂ ^ (t + 1))) := by
    calc (1 - β₁) ^ 2 = (1 - β₁) * (1 - β₁) := sq _
      _ ≤ (1 - β₁ ^ (t + 1)) * ((1 - β₁ ^ (t + 1)) + Real.sqrt (1 - β₂ ^ (t + 1))) :=
          mul_le_mul hden1 hden2 h1β₁_pos.le hden1_pos.le
  let β : ℝ := max β₁ β₂
  have hβ0 : 0 ≤ β := le_trans hβ₁0 (le_max_left _ _)
  have hβ1 : β ≤ 1 := max_le hβ₁1.le hβ₂1.le
  have hb1_le : β₁ ^ (t + 1) ≤ β ^ t := by
    calc β₁ ^ (t + 1) ≤ β ^ (t + 1) := pow_le_pow_left₀ hβ₁0 (le_max_left _ _) (t + 1)
      _ = β ^ t * β := pow_succ β t
      _ ≤ β ^ t * 1 := mul_le_mul_of_nonneg_left hβ1 (pow_nonneg hβ0 t)
      _ = β ^ t := mul_one _
  have hb2_le : β₂ ^ (t + 1) ≤ β ^ t := by
    calc β₂ ^ (t + 1) ≤ β ^ (t + 1) := pow_le_pow_left₀ hβ₂0 (le_max_right _ _) (t + 1)
      _ = β ^ t * β := pow_succ β t
      _ ≤ β ^ t * 1 := mul_le_mul_of_nonneg_left hβ1 (pow_nonneg hβ0 t)
      _ = β ^ t := mul_one _
  have hb1_sq_le : β₁ ^ (2 * (t + 1)) ≤ β ^ t := by
    have hpow2 : β₁ ^ (2 * (t + 1)) = (β₁ ^ (t + 1)) ^ 2 := by
      rw [mul_comm 2 (t + 1), pow_mul]
    rw [hpow2]
    have hle1 : β₁ ^ (t + 1) ≤ 1 := (pow_le_one₀ hβ₁0 hβ₁1.le)
    calc (β₁ ^ (t + 1)) ^ 2 = β₁ ^ (t + 1) * β₁ ^ (t + 1) := sq _
      _ ≤ β₁ ^ (t + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (pow_nonneg hβ₁0 _)
      _ = β₁ ^ (t + 1) := mul_one _
      _ ≤ β ^ t := hb1_le
  have hnum_le : |β₂ ^ (t + 1) - 2 * β₁ ^ (t + 1) + β₁ ^ (2 * (t + 1))| ≤ 4 * β ^ t := by
    have h1 := abs_add_le (β₂ ^ (t + 1) - 2 * β₁ ^ (t + 1)) (β₁ ^ (2 * (t + 1)))
    have h2 := abs_sub (β₂ ^ (t + 1)) (2 * β₁ ^ (t + 1))
    have h3 : |β₂ ^ (t + 1)| = β₂ ^ (t + 1) := abs_of_nonneg (pow_nonneg hβ₂0 _)
    have h4 : |2 * β₁ ^ (t + 1)| = 2 * β₁ ^ (t + 1) :=
      abs_of_nonneg (mul_nonneg zero_le_two (pow_nonneg hβ₁0 _))
    have h5 : |β₁ ^ (2 * (t + 1))| = β₁ ^ (2 * (t + 1)) := abs_of_nonneg (pow_nonneg hβ₁0 _)
    linarith
  rw [hrat, abs_div, abs_of_pos (mul_pos hden1_pos hden2_pos)]
  calc |β₂ ^ (t + 1) - 2 * β₁ ^ (t + 1) + β₁ ^ (2 * (t + 1))| /
        ((1 - β₁ ^ (t + 1)) * ((1 - β₁ ^ (t + 1)) + Real.sqrt (1 - β₂ ^ (t + 1))))
      ≤ (4 * β ^ t) / (1 - β₁) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos h1β₁_pos) hden_ge
    _ = (4 / (1 - β₁) ^ 2) * β ^ t := by ring

/-- Local linear-plus-exponential-decay bound on the smoothed ADAM bias perturbation
`adamBiasPerturbation` around `(0, 0, w_star)`. -/
theorem exists_norm_adamBiasPerturbation_le {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ t : ℕ, ∀ x ∈ Metric.ball (threeBlock 0 0 w_star) r,
      ‖adamBiasPerturbation α ε β₁ β₂ f t x‖ ≤
        C * (max β₁ β₂) ^ t * ‖x - threeBlock 0 0 w_star‖ := by
  obtain ⟨r_m, hr_m, L_m, hLm, hm_bound⟩ :=
    exists_norm_adamNextM_le hβ₁0 hβ₁1.le hf hcrit
  let r : ℝ := min r_m (ε ^ 2 / 2)
  have hr : 0 < r := lt_min hr_m (by positivity)
  let C : ℝ := α * (4 / (1 - β₁) ^ 2) * (2 / ε) * L_m
  have hC : 0 ≤ C := by positivity
  refine ⟨r, hr, C, hC, fun t x hx ↦ ?_⟩
  have hxm : x ∈ Metric.ball (threeBlock 0 0 w_star) r_m :=
    Metric.ball_subset_ball (min_le_left _ _) hx
  have hx_eps : ‖x - threeBlock 0 0 w_star‖ < ε ^ 2 / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact lt_of_lt_of_le hx (min_le_right _ _)
  have hden : ∀ i : Fin n,
      ε / 2 ≤ vecSqrtAddSq (adamNextV β₂ f (block2 x) (block3 x)) ε i := by
    intro i
    rw [vecSqrtAddSq_apply]
    have hxi : |block2 x i| ≤ ε ^ 2 / 2 := by
      have hi1 : |block2 x i| ≤ ‖block2 x‖ := PiLp.norm_apply_le (block2 x) i
      have hi2 : ‖block2 x‖ ≤ ‖x - threeBlock 0 0 w_star‖ := by
        simpa [block2_sub, block2_threeBlock, sub_zero] using
          norm_block2_le (x - threeBlock 0 0 w_star)
      exact (hi1.trans hi2).trans hx_eps.le
    have hβ2_mul : -(ε ^ 2 / 2) ≤ β₂ * block2 x i := by
      have h1 : |β₂ * block2 x i| ≤ ε ^ 2 / 2 := by
        rw [abs_mul, abs_of_nonneg hβ₂0]
        calc β₂ * |block2 x i| ≤ 1 * (ε ^ 2 / 2) :=
              mul_le_mul hβ₂1.le hxi (abs_nonneg _) zero_le_one
          _ = ε ^ 2 / 2 := one_mul _
      exact (abs_le.mp h1).1
    have hgrad_nn : 0 ≤ (1 - β₂) * (∇ f (block3 x) i) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hβ₂1.le) (sq_nonneg _)
    have hrad : (ε / 2) ^ 2 ≤ adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2 := by
      rw [adamNextV_apply]
      nlinarith [sq_nonneg ε]
    calc ε / 2 = Real.sqrt ((ε / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2) :=
          Real.sqrt_le_sqrt hrad
  have hdiv := norm_vecDiv_le_of_le (adamNextM β₁ f (block1 x) (block3 x))
    (vecSqrtAddSq (adamNextV β₂ f (block2 x) (block3 x)) ε) (half_pos hε) hden
  have hdiv' : ‖vecDiv (adamNextM β₁ f (block1 x) (block3 x))
      (vecSqrtAddSq (adamNextV β₂ f (block2 x) (block3 x)) ε)‖ ≤
      (2 / ε) * (L_m * ‖x - threeBlock 0 0 w_star‖) := by
    have hinv : 1 / (ε / 2) = 2 / ε := by ring
    rw [hinv] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left (hm_bound x hxm) (by positivity))
  have hbias := abs_one_sub_adamBiasFactor_le hβ₁0 hβ₁1 hβ₂0 hβ₂1 t
  calc ‖adamBiasPerturbation α ε β₁ β₂ f t x‖
      = ‖α • adamTheta3 ε β₁ β₂ f t x‖ := by
          rw [adamBiasPerturbation_def, norm_threeBlock_zero_zero]
    _ = α * |1 - adamBiasFactor β₁ β₂ t| *
          ‖vecDiv (adamNextM β₁ f (block1 x) (block3 x))
            (vecSqrtAddSq (adamNextV β₂ f (block2 x) (block3 x)) ε)‖ := by
          rw [adamTheta3_def, norm_smul, norm_smul, Real.norm_of_nonneg hα.le,
            Real.norm_eq_abs, mul_assoc]
    _ ≤ α * ((4 / (1 - β₁) ^ 2) * (max β₁ β₂) ^ t) *
          ((2 / ε) * (L_m * ‖x - threeBlock 0 0 w_star‖)) := by
          have hnn1 : 0 ≤ (4 / (1 - β₁) ^ 2) * (max β₁ β₂) ^ t := by
            have hmax0 : 0 ≤ max β₁ β₂ := le_trans hβ₁0 (le_max_left _ _)
            positivity
          gcongr
    _ = C * (max β₁ β₂) ^ t * ‖x - threeBlock 0 0 w_star‖ := by dsimp [C]; ring

/-- **Corollary III.4 (``)**: under `0 < α`, `0 < ε`, `β₁, β₂ ∈ [0, 1)`,
`f` `C²` at `w_star`, `∇f(w_star) = 0`, positive definite Hessian `H = ∇²f(w_star)`, and
`SatisfiesAdamBound α ε β₁ H`, `(0, 0, w_star)` is a locally exponentially stable equilibrium of
the non-autonomous smoothed ADAM system `adamSystem`. -/
theorem isNonautoLocallyExpStablePt_adamSystem {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsNonautoLocallyExpStablePt (adamSystem α ε β₁ β₂ f) (threeBlock 0 0 w_star) := by
  have hatt := isDiscreteAttractingPt_adamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH hbound
  have hC1 := contDiffAt_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε.ne'
  obtain ⟨r, hr, C, hC, hΘ⟩ :=
    exists_norm_adamBiasPerturbation_le hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit
  have hβ : max β₁ β₂ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨le_trans hβ₁0 (le_max_left _ _), max_lt hβ₁1 hβ₂1⟩
  have hstab := convergence_with_perturbation_stein hatt hC1 hr hC hβ
    (fun t x hx ↦ hΘ t x (by rwa [Metric.mem_ball, dist_eq_norm]))
  have heq : (fun t x ↦ adamAutonomous α ε β₁ β₂ f x +
      adamBiasPerturbation α ε β₁ β₂ f t x) = adamSystem α ε β₁ β₂ f := by
    ext t x i
    rw [← adamSystem_eq_add_perturbation]
  rwa [heq] at hstab

/-- Positive-dimension `Finset.univ.sup'` variant of Corollary III.4. -/
theorem isNonautoLocallyExpStablePt_adamSystem_of_sup' {n : ℕ} [NeZero n] {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : (α / ε) * (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
      (1 - β₁) < 2 * β₁ + 2) :
    Dynamics.IsNonautoLocallyExpStablePt (adamSystem α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  isNonautoLocallyExpStablePt_adamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
    ((satisfiesAdamBound_iff_sup' hH.isHermitian hα hε hβ₁1).mpr hbound)

/-- Local-minimum variant of Corollary III.4 deriving `∇f(w_star) = 0` from `IsLocalMin`. -/
theorem isNonautoLocallyExpStablePt_adamSystem_of_isLocalMin {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsNonautoLocallyExpStablePt (adamSystem α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  isNonautoLocallyExpStablePt_adamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf
    (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- Local-minimum plus `Finset.univ.sup'` variant of Corollary III.4. -/
theorem isNonautoLocallyExpStablePt_adamSystem_of_isLocalMin_of_sup' {n : ℕ} [NeZero n]
    {α ε β₁ β₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : (α / ε) * (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
      (1 - β₁) < 2 * β₁ + 2) :
    Dynamics.IsNonautoLocallyExpStablePt (adamSystem α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  isNonautoLocallyExpStablePt_adamSystem_of_sup' hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf
    (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- Local convergence of general `adamOrbit` trajectories starting sufficiently close to
`(0, 0, w_star)`. -/
theorem tendsto_adamOrbit_of_near {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - threeBlock 0 0 w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ adamOrbit α ε β₁ β₂ f x₀ t) atTop (𝓝 (threeBlock 0 0 w_star)) := by
  obtain ⟨δ, hδ, hconv⟩ := tendsto_atTop_of_isNonautoLocallyExpStablePt
    (isNonautoLocallyExpStablePt_adamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH hbound)
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  simpa only [adamOrbit_eq_nonautoOrbit] using hconv x₀ hx₀

/-- **Corollary III.4 (``, initialized orbit form)**: zero-moment
initialized smoothed ADAM trajectories `adamInitOrbit` starting near `w_star` decay
exponentially and converge to `(0, 0, w_star)` (with weight block converging to `w_star`). -/
theorem tendsto_adamInitOrbit_of_near {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ, ‖adamInitOrbit α ε β₁ β₂ f w₀ t - threeBlock 0 0 w_star‖ ≤
          K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ adamInitOrbit α ε β₁ β₂ f w₀ t)
          atTop (𝓝 (threeBlock 0 0 w_star)) ∧
        Tendsto (fun t : ℕ ↦ block3 (adamInitOrbit α ε β₁ β₂ f w₀ t))
          atTop (𝓝 w_star) := by
  simpa only [adamInitOrbit_eq_nonautoOrbit] using initOrbit_convergence_of_stable
    (isNonautoLocallyExpStablePt_adamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH hbound)

/-- Local-minimum variant of `tendsto_adamInitOrbit_of_near`. -/
theorem tendsto_adamInitOrbit_of_near_of_isLocalMin {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ, ‖adamInitOrbit α ε β₁ β₂ f w₀ t - threeBlock 0 0 w_star‖ ≤
          K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ adamInitOrbit α ε β₁ β₂ f w₀ t)
          atTop (𝓝 (threeBlock 0 0 w_star)) ∧
        Tendsto (fun t : ℕ ↦ block3 (adamInitOrbit α ε β₁ β₂ f w₀ t))
          atTop (𝓝 w_star) :=
  tendsto_adamInitOrbit_of_near hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf
    (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- Positive-dimension `Finset.univ.sup'` variant of `tendsto_adamInitOrbit_of_near`. -/
theorem tendsto_adamInitOrbit_of_near_of_sup' {n : ℕ} [NeZero n] {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : (α / ε) * (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
      (1 - β₁) < 2 * β₁ + 2) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ, ‖adamInitOrbit α ε β₁ β₂ f w₀ t - threeBlock 0 0 w_star‖ ≤
          K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ adamInitOrbit α ε β₁ β₂ f w₀ t)
          atTop (𝓝 (threeBlock 0 0 w_star)) ∧
        Tendsto (fun t : ℕ ↦ block3 (adamInitOrbit α ε β₁ β₂ f w₀ t))
          atTop (𝓝 w_star) :=
  tendsto_adamInitOrbit_of_near hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
    ((satisfiesAdamBound_iff_sup' hH.isHermitian hα hε hβ₁1).mpr hbound)

end SmoothedAdamConvergence

/-! ### Corollary III.5: Original ADAM without bias correction -/

section OriginalAdamWithoutBias

/-- Uniform bound `|(√v + ε)⁻¹ - (√(v + ε^2))⁻¹| ≤ 1 / ε` valid for all `v ≥ 0` (including
`v = 0`) and `ε > 0`. -/
theorem abs_inv_sqrt_add_sub_inv_sqrt_add_sq_le {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) :
    |(Real.sqrt v + ε)⁻¹ - (Real.sqrt (v + ε ^ 2))⁻¹| ≤ 1 / ε := by
  let a : ℝ := Real.sqrt v
  let b : ℝ := Real.sqrt (v + ε ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg v
  have ha_sq : a ^ 2 = v := Real.sq_sqrt hv
  have hb_sq : b ^ 2 = v + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hε_le_b : ε ≤ b := by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb_pos : 0 < b := lt_of_lt_of_le hε hε_le_b
  have ha_le_b : a ≤ b := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hb_le_add : b ≤ a + ε := by
    have hsq : b ^ 2 ≤ (a + ε) ^ 2 := by
      rw [hb_sq]; nlinarith [ha_sq, ha0, hε.le]
    exact le_of_sq_le_sq hsq (by linarith)
  have hae_pos : 0 < a + ε := by linarith
  have hdiff_eq : (a + ε)⁻¹ - b⁻¹ = -(((a + ε) - b) / ((a + ε) * b)) := by
    field_simp [hae_pos.ne', hb_pos.ne']
    ring
  have hnum_nn : 0 ≤ (a + ε) - b := sub_nonneg.mpr hb_le_add
  have hnum_le : (a + ε) - b ≤ ε := by linarith
  have hden_ge : ε * ε ≤ (a + ε) * b :=
    mul_le_mul (by linarith) hε_le_b hε.le hae_pos.le
  rw [show (Real.sqrt v + ε)⁻¹ - (Real.sqrt (v + ε ^ 2))⁻¹ = (a + ε)⁻¹ - b⁻¹ from rfl,
    hdiff_eq, abs_neg, abs_of_nonneg (div_nonneg hnum_nn (mul_pos hae_pos hb_pos).le)]
  calc ((a + ε) - b) / ((a + ε) * b)
      ≤ ε / (ε * ε) := div_le_div₀ hε.le hnum_le (mul_pos hε hε) hden_ge
    _ = 1 / ε := by field_simp [hε.ne']

/-- Little-o estimate `‖origAdamDisturbance x‖ ≤ η * ‖x - threeBlock 0 0 w_star‖` around
`(0, 0, w_star)` for `origAdamAutonomous = adamAutonomous + origAdamDisturbance`. -/
theorem origAdamDisturbance_littleO {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) :
    ∀ η > 0, ∃ r' > 0, ∀ x ∈ Metric.ball (threeBlock 0 0 w_star) r',
      ‖origAdamDisturbance α ε β₁ β₂ f x‖ ≤ η * ‖x - threeBlock 0 0 w_star‖ := by
  obtain ⟨r_m, hr_m, L_m, hLm, hm_bound⟩ :=
    exists_norm_adamNextM_le hβ₁0 hβ₁1.le hf hcrit
  let ψ : ℝ → ℝ := fun u ↦ |(Real.sqrt u + ε)⁻¹ - (Real.sqrt (u + ε ^ 2))⁻¹|
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, Real.sqrt_sq hε.le]
  have hψ_cont : ContinuousAt ψ 0 := by
    have hsqrt0 : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    have hden1 : ContinuousAt (fun u : ℝ ↦ (Real.sqrt u + ε)⁻¹) 0 :=
      (hsqrt0.add continuousAt_const).inv₀ (by simpa using hε.ne')
    have hsqrt_sq : ContinuousAt (fun u : ℝ ↦ Real.sqrt (u + ε ^ 2)) 0 :=
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_id.add continuousAt_const))
    have hden2 : ContinuousAt (fun u : ℝ ↦ (Real.sqrt (u + ε ^ 2))⁻¹) 0 := by
      refine hsqrt_sq.inv₀ ?_
      simp [Real.sqrt_sq hε.le, hε.ne']
    exact (hden1.sub hden2).abs
  have hv_cont : ∀ i : Fin n,
      ContinuousAt (fun x : ThreeBlockSpace n ↦ adamNextV β₂ f (block2 x) (block3 x) i)
        (threeBlock 0 0 w_star) := by
    intro i
    have hb2 : ContinuousAt (fun x : ThreeBlockSpace n ↦ block2 x i)
        (threeBlock 0 0 w_star) := by
      simp_rw [← block2CLM_apply]
      exact (EuclideanSpace.proj i).continuous.continuousAt.comp
        (block2CLM n).continuous.continuousAt
    have hgrad : ContinuousAt (fun w ↦ ∇ f w) w_star :=
      (hf.gradient_right (m := 1) (by norm_num)).continuousAt
    have hb3 : ContinuousAt (fun x : ThreeBlockSpace n ↦ ∇ f (block3 x) i)
        (threeBlock 0 0 w_star) := by
      have h3 : ContinuousAt (fun x : ThreeBlockSpace n ↦ block3 x)
          (threeBlock 0 0 w_star) := by
        simp_rw [← block3CLM_apply]
        exact (block3CLM n).continuous.continuousAt
      have hg3 : ContinuousAt (fun x : ThreeBlockSpace n ↦ ∇ f (block3 x))
          (threeBlock 0 0 w_star) :=
        ContinuousAt.comp_of_eq (g := fun w ↦ ∇ f w) hgrad h3 (block3_threeBlock 0 0 w_star)
      exact (EuclideanSpace.proj i).continuous.continuousAt.comp hg3
    have hsum : ContinuousAt (fun x : ThreeBlockSpace n ↦
        β₂ * block2 x i + (1 - β₂) * (∇ f (block3 x) i) ^ 2) (threeBlock 0 0 w_star) :=
      (continuousAt_const.mul hb2).add (continuousAt_const.mul (hb3.pow 2))
    simp_rw [adamNextV_apply]
    exact hsum
  have hv0 : ∀ i : Fin n,
      adamNextV β₂ f (block2 (threeBlock 0 0 w_star)) (block3 (threeBlock 0 0 w_star)) i = 0 := by
    intro i
    simp [hcrit]
  intro η hη
  let γ : ℝ := η / (α * L_m + 1)
  have hγ_pos : 0 < γ := div_pos hη (by positivity)
  have hev_i : ∀ i : Fin n, ∀ᶠ x in 𝓝 (threeBlock 0 0 w_star),
      ψ (adamNextV β₂ f (block2 x) (block3 x) i) < γ := fun i ↦ by
    have hcomp : ContinuousAt
        (fun x : ThreeBlockSpace n ↦ ψ (adamNextV β₂ f (block2 x) (block3 x) i))
        (threeBlock 0 0 w_star) :=
      ContinuousAt.comp_of_eq (g := ψ) hψ_cont (hv_cont i) (hv0 i)
    have htend := hcomp.tendsto
    rw [hv0 i, hψ0] at htend
    exact htend.eventually (Iio_mem_nhds hγ_pos)
  obtain ⟨r_ψ, hr_ψ, hψ_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hev_i)
  refine ⟨min r_m r_ψ, lt_min hr_m hr_ψ, fun x hx ↦ ?_⟩
  have hxm : x ∈ Metric.ball (threeBlock 0 0 w_star) r_m :=
    Metric.ball_subset_ball (min_le_left _ _) hx
  have hxψ : dist x (threeBlock 0 0 w_star) < r_ψ :=
    lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
  let m' := adamNextM β₁ f (block1 x) (block3 x)
  let v' := adamNextV β₂ f (block2 x) (block3 x)
  have hdiff_le : ‖vecDiv m' (vecSqrtAddSq v' ε) - vecDiv m' (vecAddScalar (vecSqrt v') ε)‖ ≤
      γ * ‖m'‖ := by
    have hvec_eq :
        vecDiv m' (vecSqrtAddSq v' ε) - vecDiv m' (vecAddScalar (vecSqrt v') ε) =
        WithLp.toLp 2 (fun i : Fin n ↦
          m' i / Real.sqrt (v' i + ε ^ 2) - m' i / (Real.sqrt (v' i) + ε)) := by
      ext i
      simp [vecDiv_apply, vecSqrtAddSq_apply, vecAddScalar_apply, vecSqrt_apply]
    have hnorm : ‖WithLp.toLp 2 (fun i : Fin n ↦
          m' i / Real.sqrt (v' i + ε ^ 2) - m' i / (Real.sqrt (v' i) + ε))‖ ≤
        γ * ‖WithLp.toLp 2 m'.ofLp‖ := by
      refine norm_toLp_le_mul_of_abs_le hγ_pos.le fun i ↦ ?_
      have hψi : ψ (v' i) ≤ γ := (hψ_ball hxψ i).le
      have hfac : m' i / Real.sqrt (v' i + ε ^ 2) - m' i / (Real.sqrt (v' i) + ε) =
          m' i * ((Real.sqrt (v' i + ε ^ 2))⁻¹ - (Real.sqrt (v' i) + ε)⁻¹) := by
        simp only [div_eq_mul_inv, mul_sub]
      rw [hfac, abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right hψi (abs_nonneg _)
    rw [hvec_eq]
    rwa [WithLp.toLp_ofLp] at hnorm
  calc ‖origAdamDisturbance α ε β₁ β₂ f x‖
      = α * ‖vecDiv m' (vecSqrtAddSq v' ε) - vecDiv m' (vecAddScalar (vecSqrt v') ε)‖ := by
          rw [origAdamDisturbance_def, norm_threeBlock_zero_zero, norm_smul,
            Real.norm_of_nonneg hα.le]
    _ ≤ α * (γ * ‖m'‖) := mul_le_mul_of_nonneg_left hdiff_le hα.le
    _ ≤ α * (γ * (L_m * ‖x - threeBlock 0 0 w_star‖)) := by
          gcongr
          exact hm_bound x hxm
    _ = (α * L_m) / (α * L_m + 1) * η * ‖x - threeBlock 0 0 w_star‖ := by
          dsimp [γ]; ring
    _ ≤ 1 * η * ‖x - threeBlock 0 0 w_star‖ := by
          have hfrac : (α * L_m) / (α * L_m + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have hnn : 0 ≤ η * ‖x - threeBlock 0 0 w_star‖ :=
            mul_nonneg hη.le (norm_nonneg _)
          nlinarith
    _ = η * ‖x - threeBlock 0 0 w_star‖ := by ring

/-- **Corollary III.5 (``, local form)**: under `0 < α`,
`0 < ε`, `β₁, β₂ ∈ [0, 1)`, `f` `C²` at `w_star`, `∇f(w_star) = 0`, positive definite Hessian
`H = ∇²f(w_star)`, and `SatisfiesAdamBound α ε β₁ H`, `(0, 0, w_star)` is a locally
exponentially stable fixed point of `origAdamAutonomous`. -/
theorem isLocallyExpStablePt_origAdamAutonomous {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsLocallyExpStablePt (origAdamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) := by
  have hatt := isDiscreteAttractingPt_adamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH hbound
  have hC1 := contDiffAt_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε.ne'
  have hlittle := origAdamDisturbance_littleO (β₂ := β₂) hα hε hβ₁0 hβ₁1 hf hcrit
  have hstab := local_exp_stability_under_littleO_disturbance hatt hC1 hlittle
  have heq : (fun x ↦ adamAutonomous α ε β₁ β₂ f x + origAdamDisturbance α ε β₁ β₂ f x) =
      origAdamAutonomous α ε β₁ β₂ f := by
    ext x i
    rw [← origAdamAutonomous_eq_add_disturbance]
  rwa [heq] at hstab

/-- Positive-dimension `Finset.univ.sup'` variant of Corollary III.5. -/
theorem isLocallyExpStablePt_origAdamAutonomous_of_sup' {n : ℕ} [NeZero n] {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : (α / ε) * (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
      (1 - β₁) < 2 * β₁ + 2) :
    Dynamics.IsLocallyExpStablePt (origAdamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  isLocallyExpStablePt_origAdamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
    ((satisfiesAdamBound_iff_sup' hH.isHermitian hα hε hβ₁1).mpr hbound)

/-- Local-minimum variant of Corollary III.5 deriving `∇f(w_star) = 0` from `IsLocalMin`. -/
theorem isLocallyExpStablePt_origAdamAutonomous_of_isLocalMin {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsLocallyExpStablePt (origAdamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  isLocallyExpStablePt_origAdamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf
    (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- **Corollary III.5 (``, global strict-convexity form)**:
matching the literal hypotheses of Corollary III.5 with `StrictConvexOn ℝ Set.univ f` and global
minimizer `IsMinOn f Set.univ w_star`, proving strict uniqueness of `w_star` and local
exponential stability of `(0, 0, w_star)` for `origAdamAutonomous`. -/
theorem isLocallyExpStablePt_origAdamAutonomous_of_strictConvexOn {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hconv : StrictConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ w_star)
    (hf : ContDiffAt ℝ 2 f w_star) (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    (∀ w : EuclideanSpace ℝ (Fin n), w ≠ w_star → f w_star < f w) ∧
      Dynamics.IsLocallyExpStablePt (origAdamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  ⟨fun _ hw ↦ strictMin_of_strictConvexOn_isMinOn hconv hmin hw,
    isLocallyExpStablePt_origAdamAutonomous_of_isLocalMin hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf
      (isLocalMin_of_isMinOn_univ hmin) hH hbound⟩

/-- Local convergence of autonomous `origAdamAutonomous` iterates to `(0, 0, w_star)`. -/
theorem tendsto_origAdamAutonomous_of_near {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - threeBlock 0 0 w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ (origAdamAutonomous α ε β₁ β₂ f)^[t] x₀)
        atTop (𝓝 (threeBlock 0 0 w_star)) :=
  (isLocallyExpStablePt_origAdamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
    hbound).tendsto_atTop

end OriginalAdamWithoutBias

/-! ### Corollary III.6: Original Kingma–Ba ADAM with bias correction -/

section OriginalAdamWithBias

/-- The recursive orbit `origAdamOrbit` coincides with
`Dynamics.nonautoOrbit (origAdamSystem ...)`. -/
theorem origAdamOrbit_eq_nonautoOrbit {n : ℕ} (α ε β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : ThreeBlockSpace n) (t : ℕ) :
    origAdamOrbit α ε β₁ β₂ f x₀ t =
      Dynamics.nonautoOrbit (origAdamSystem α ε β₁ β₂ f) x₀ t := by
  induction t with
  | zero => simp [origAdamOrbit_zero]
  | succ t ih => simp [origAdamOrbit_succ, Dynamics.nonautoOrbit_succ, ih]

/-- The zero-moment initialized orbit `origAdamInitOrbit` coincides with `Dynamics.nonautoOrbit`
started from `threeBlock 0 0 w₀`. -/
theorem origAdamInitOrbit_eq_nonautoOrbit {n : ℕ} (α ε β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    origAdamInitOrbit α ε β₁ β₂ f w₀ t =
      Dynamics.nonautoOrbit (origAdamSystem α ε β₁ β₂ f) (threeBlock 0 0 w₀) t := by
  rw [origAdamInitOrbit_def, origAdamOrbit_eq_nonautoOrbit]

/-- Local linear-plus-exponential-decay bound on the original ADAM bias perturbation
`origAdamBiasPerturbation` around `(0, 0, w_star)`. -/
theorem exists_norm_origAdamBiasPerturbation_le {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ t : ℕ, ∀ x ∈ Metric.ball (threeBlock 0 0 w_star) r,
      ‖origAdamBiasPerturbation α ε β₁ β₂ f t x‖ ≤
        C * (max β₁ β₂) ^ t * ‖x - threeBlock 0 0 w_star‖ := by
  obtain ⟨r, hr, L_m, hLm, hm_bound⟩ :=
    exists_norm_adamNextM_le hβ₁0 hβ₁1.le hf hcrit
  let C : ℝ := α * (4 / (1 - β₁) ^ 2) * (1 / ε) * L_m
  have hC : 0 ≤ C := by positivity
  refine ⟨r, hr, C, hC, fun t x hx ↦ ?_⟩
  have hden : ∀ i : Fin n,
      ε ≤ vecAddScalar (vecSqrt (adamNextV β₂ f (block2 x) (block3 x))) ε i := fun i ↦ by
    rw [vecAddScalar_apply, vecSqrt_apply]
    linarith [Real.sqrt_nonneg (adamNextV β₂ f (block2 x) (block3 x) i)]
  have hdiv := norm_vecDiv_le_of_le (adamNextM β₁ f (block1 x) (block3 x))
    (vecAddScalar (vecSqrt (adamNextV β₂ f (block2 x) (block3 x))) ε) hε hden
  have hdiv' : ‖vecDiv (adamNextM β₁ f (block1 x) (block3 x))
      (vecAddScalar (vecSqrt (adamNextV β₂ f (block2 x) (block3 x))) ε)‖ ≤
      (1 / ε) * (L_m * ‖x - threeBlock 0 0 w_star‖) :=
    hdiv.trans (mul_le_mul_of_nonneg_left (hm_bound x hx) (by positivity))
  have hbias := abs_one_sub_adamBiasFactor_le hβ₁0 hβ₁1 hβ₂0 hβ₂1 t
  calc ‖origAdamBiasPerturbation α ε β₁ β₂ f t x‖
      = ‖α • origAdamTheta3 ε β₁ β₂ f t x‖ := by
          rw [origAdamBiasPerturbation_def, norm_threeBlock_zero_zero]
    _ = α * |1 - adamBiasFactor β₁ β₂ t| *
          ‖vecDiv (adamNextM β₁ f (block1 x) (block3 x))
            (vecAddScalar (vecSqrt (adamNextV β₂ f (block2 x) (block3 x))) ε)‖ := by
          rw [origAdamTheta3_def, norm_smul, norm_smul, Real.norm_of_nonneg hα.le,
            Real.norm_eq_abs, mul_assoc]
    _ ≤ α * ((4 / (1 - β₁) ^ 2) * (max β₁ β₂) ^ t) *
          ((1 / ε) * (L_m * ‖x - threeBlock 0 0 w_star‖)) := by
          have hnn1 : 0 ≤ (4 / (1 - β₁) ^ 2) * (max β₁ β₂) ^ t := by
            have hmax0 : 0 ≤ max β₁ β₂ := le_trans hβ₁0 (le_max_left _ _)
            positivity
          gcongr
    _ = C * (max β₁ β₂) ^ t * ‖x - threeBlock 0 0 w_star‖ := by dsimp [C]; ring

/-- **Corollary III.6 (Section III.A, local form)**: under `0 < α`, `0 < ε`, `β₁, β₂ ∈ [0, 1)`,
`f` `C²` at `w_star`, `∇f(w_star) = 0`, positive definite Hessian `H = ∇²f(w_star)`, and
`SatisfiesAdamBound α ε β₁ H`, `(0, 0, w_star)` is a locally exponentially stable equilibrium of
the non-autonomous original Kingma–Ba ADAM system `origAdamSystem`. -/
theorem isNonautoLocallyExpStablePt_origAdamSystem {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsNonautoLocallyExpStablePt (origAdamSystem α ε β₁ β₂ f) (threeBlock 0 0 w_star) := by
  have hatt := isDiscreteAttractingPt_adamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH hbound
  have hC1 := contDiffAt_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε.ne'
  have hlittle := origAdamDisturbance_littleO (β₂ := β₂) hα hε hβ₁0 hβ₁1 hf hcrit
  obtain ⟨r_Θ, hr_Θ, C, hC, hΘ⟩ :=
    exists_norm_origAdamBiasPerturbation_le hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit
  have hβ : max β₁ β₂ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨le_trans hβ₁0 (le_max_left _ _), max_lt hβ₁1 hβ₂1⟩
  have hstab := local_nonauto_exp_stability_under_littleO_and_decay hatt hC1 hlittle
    hr_Θ hC hβ hΘ
  have heq : (fun t x ↦ adamAutonomous α ε β₁ β₂ f x + origAdamDisturbance α ε β₁ β₂ f x +
      origAdamBiasPerturbation α ε β₁ β₂ f t x) = origAdamSystem α ε β₁ β₂ f := by
    ext t x i
    rw [← origAdamSystem_eq_adamAutonomous_add]
  rwa [heq] at hstab

/-- Positive-dimension `Finset.univ.sup'` variant of Corollary III.6. -/
theorem isNonautoLocallyExpStablePt_origAdamSystem_of_sup' {n : ℕ} [NeZero n] {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : (α / ε) * (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
      (1 - β₁) < 2 * β₁ + 2) :
    Dynamics.IsNonautoLocallyExpStablePt (origAdamSystem α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  isNonautoLocallyExpStablePt_origAdamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
    ((satisfiesAdamBound_iff_sup' hH.isHermitian hα hε hβ₁1).mpr hbound)

/-- Local-minimum variant of Corollary III.6 deriving `∇f(w_star) = 0` from `IsLocalMin`. -/
theorem isNonautoLocallyExpStablePt_origAdamSystem_of_isLocalMin {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsNonautoLocallyExpStablePt (origAdamSystem α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  isNonautoLocallyExpStablePt_origAdamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf
    (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- **Corollary III.6 (Section III.A, global strict-convexity form)**: matching the literal
hypotheses of Corollary III.6 with `StrictConvexOn ℝ Set.univ f` and global minimizer
`IsMinOn f Set.univ w_star`, proving strict uniqueness of `w_star` and non-autonomous local
exponential stability of `(0, 0, w_star)` for `origAdamSystem`. -/
theorem isNonautoLocallyExpStablePt_origAdamSystem_of_strictConvexOn {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hconv : StrictConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ w_star)
    (hf : ContDiffAt ℝ 2 f w_star) (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    (∀ w : EuclideanSpace ℝ (Fin n), w ≠ w_star → f w_star < f w) ∧
      Dynamics.IsNonautoLocallyExpStablePt
        (origAdamSystem α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  ⟨fun _ hw ↦ strictMin_of_strictConvexOn_isMinOn hconv hmin hw,
    isNonautoLocallyExpStablePt_origAdamSystem_of_isLocalMin hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf
      (isLocalMin_of_isMinOn_univ hmin) hH hbound⟩

/-- Local convergence of general `origAdamOrbit` trajectories starting near `(0, 0, w_star)`. -/
theorem tendsto_origAdamOrbit_of_near {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - threeBlock 0 0 w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ origAdamOrbit α ε β₁ β₂ f x₀ t) atTop (𝓝 (threeBlock 0 0 w_star)) := by
  obtain ⟨δ, hδ, hconv⟩ := tendsto_atTop_of_isNonautoLocallyExpStablePt
    (isNonautoLocallyExpStablePt_origAdamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH hbound)
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  simpa only [origAdamOrbit_eq_nonautoOrbit] using hconv x₀ hx₀

/-- **Corollary III.6 (initialized orbit form)**: zero-moment initialized original Kingma–Ba ADAM
trajectories `origAdamInitOrbit` starting near `w_star` decay exponentially and converge to
`(0, 0, w_star)`. -/
theorem tendsto_origAdamInitOrbit_of_near {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ, ‖origAdamInitOrbit α ε β₁ β₂ f w₀ t - threeBlock 0 0 w_star‖ ≤
          K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ origAdamInitOrbit α ε β₁ β₂ f w₀ t)
          atTop (𝓝 (threeBlock 0 0 w_star)) ∧
        Tendsto (fun t : ℕ ↦ block3 (origAdamInitOrbit α ε β₁ β₂ f w₀ t))
          atTop (𝓝 w_star) := by
  simpa only [origAdamInitOrbit_eq_nonautoOrbit] using initOrbit_convergence_of_stable
    (isNonautoLocallyExpStablePt_origAdamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH hbound)

/-- Positive-dimension `Finset.univ.sup'` variant of `tendsto_origAdamInitOrbit_of_near`. -/
theorem tendsto_origAdamInitOrbit_of_near_of_sup' {n : ℕ} [NeZero n] {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : (α / ε) * (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
      (1 - β₁) < 2 * β₁ + 2) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ, ‖origAdamInitOrbit α ε β₁ β₂ f w₀ t - threeBlock 0 0 w_star‖ ≤
          K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ origAdamInitOrbit α ε β₁ β₂ f w₀ t)
          atTop (𝓝 (threeBlock 0 0 w_star)) ∧
        Tendsto (fun t : ℕ ↦ block3 (origAdamInitOrbit α ε β₁ β₂ f w₀ t))
          atTop (𝓝 w_star) :=
  tendsto_origAdamInitOrbit_of_near hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
    ((satisfiesAdamBound_iff_sup' hH.isHermitian hα hε hβ₁1).mpr hbound)

end OriginalAdamWithBias

/-! ### Bridge to upstream `Optimization.adamFeedback` -/

section UpstreamAdamFeedbackBridge

/-- Time-varying rescaled-`ε` dynamical system on `ThreeBlockSpace n` matching upstream
`Optimization.adamStep` (which adds `cfg.eps` outside `√v̂`). -/
noncomputable def adamFeedbackSystem {n : ℕ} (cfg : Optimization.AdamParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) (x : ThreeBlockSpace n) : ThreeBlockSpace n :=
  origAdamSystem cfg.lr (cfg.eps * Real.sqrt (1 - cfg.beta2 ^ (t + 1)))
    cfg.beta1 cfg.beta2 f t x

theorem adamFeedbackSystem_def {n : ℕ} (cfg : Optimization.AdamParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) (x : ThreeBlockSpace n) :
    adamFeedbackSystem cfg f t x =
      origAdamSystem cfg.lr (cfg.eps * Real.sqrt (1 - cfg.beta2 ^ (t + 1)))
        cfg.beta1 cfg.beta2 f t x := by rfl

@[simp, grind =]
theorem block1_adamFeedbackSystem {n : ℕ} (cfg : Optimization.AdamParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) (x : ThreeBlockSpace n) :
    block1 (adamFeedbackSystem cfg f t x) = adamNextM cfg.beta1 f (block1 x) (block3 x) := by
  simp [adamFeedbackSystem_def]

@[simp, grind =]
theorem block2_adamFeedbackSystem {n : ℕ} (cfg : Optimization.AdamParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) (x : ThreeBlockSpace n) :
    block2 (adamFeedbackSystem cfg f t x) = adamNextV cfg.beta2 f (block2 x) (block3 x) := by
  simp [adamFeedbackSystem_def]

@[simp, grind =]
theorem block3_adamFeedbackSystem {n : ℕ} (cfg : Optimization.AdamParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) (x : ThreeBlockSpace n) :
    block3 (adamFeedbackSystem cfg f t x) =
      block3 x - (cfg.lr * adamBiasFactor cfg.beta1 cfg.beta2 t) •
        vecDiv (adamNextM cfg.beta1 f (block1 x) (block3 x))
          (vecAddScalar (vecSqrt (adamNextV cfg.beta2 f (block2 x) (block3 x)))
            (cfg.eps * Real.sqrt (1 - cfg.beta2 ^ (t + 1)))) := by
  simp [adamFeedbackSystem_def]

/-- Exact trajectory agreement between upstream `Optimization.adamFeedback` and the non-autonomous
orbit of `adamFeedbackSystem` starting from `(0, 0, w₀)`, together with second-moment
nonnegativity. -/
theorem adamFeedback_eq_toAdamState_nonautoOrbit {n : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let x := Dynamics.nonautoOrbit (adamFeedbackSystem cfg f) (threeBlock 0 0 w₀) t
    Optimization.adamFeedback cfg (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp =
        toAdamState t x ∧
      ∀ i : Fin n, 0 ≤ block2 x i := by
  induction t with
  | zero =>
    refine ⟨?_, fun _ ↦ by simp⟩
    ext i <;> simp [toAdamState_def]
  | succ t ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨ih_eq, ih_nn⟩
    let x := Dynamics.nonautoOrbit (adamFeedbackSystem cfg f) (threeBlock 0 0 w₀) t
    have hnn' : ∀ i : Fin n, 0 ≤ block2 (adamFeedbackSystem cfg f t x) i := fun i ↦ by
      rw [block2_adamFeedbackSystem]
      exact adamNextV_nonneg f hcfg.beta2_nonneg hcfg.beta2_lt_one.le ih_nn i
    refine ⟨?_, hnn'⟩
    rw [Optimization.adamFeedback_succ, ih_eq, Dynamics.nonautoOrbit_succ,
      toAdamState_params, WithLp.toLp_ofLp]
    ext i
    · simp
    · simp only [toAdamState_params]
      exact block3_origAdamSystem_rescaledEps_eq_adamStep_params f hcfg t ih_nn i
    · simp [adamFeedbackSystem_def]
    · simp [adamFeedbackSystem_def]

/-- Linear-plus-exponential-decay bound for the difference `adamFeedbackSystem cfg f t x -
origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x` around `(0, 0, w_star)`. -/
theorem exists_norm_adamFeedbackPerturbation_le {n : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ t : ℕ, ∀ x ∈ Metric.ball (threeBlock 0 0 w_star) r,
      ‖adamFeedbackSystem cfg f t x -
          origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x‖ ≤
        C * (max cfg.beta1 cfg.beta2) ^ t * ‖x - threeBlock 0 0 w_star‖ := by
  obtain ⟨r, hr, L_m, hLm, hm_bound⟩ :=
    exists_norm_adamNextM_le hcfg.beta1_nonneg hcfg.beta1_lt_one.le hf hcrit
  have hs2_base_pos : 0 < Real.sqrt (1 - cfg.beta2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hcfg.beta2_lt_one)
  have hden_base_pos : 0 < cfg.eps * Real.sqrt (1 - cfg.beta2) :=
    mul_pos hcfg.eps_pos hs2_base_pos
  let K_diff : ℝ := (1 + 4 / (1 - cfg.beta1) ^ 2) / (cfg.eps * Real.sqrt (1 - cfg.beta2))
  let C : ℝ := cfg.lr * K_diff * L_m
  have hC : 0 ≤ C := by
    have hlr := hcfg.lr_pos.le
    have hb1 := sub_pos.mpr hcfg.beta1_lt_one
    positivity
  refine ⟨r, hr, C, hC, fun t x hx ↦ ?_⟩
  let m' := adamNextM cfg.beta1 f (block1 x) (block3 x)
  let v' := adamNextV cfg.beta2 f (block2 x) (block3 x)
  let s₂ : ℝ := Real.sqrt (1 - cfg.beta2 ^ (t + 1))
  let β : ℝ := max cfg.beta1 cfg.beta2
  have hβ0 : 0 ≤ β := le_trans hcfg.beta1_nonneg (le_max_left _ _)
  have hβ1 : β < 1 := max_lt hcfg.beta1_lt_one hcfg.beta2_lt_one
  have hs2_ge : Real.sqrt (1 - cfg.beta2) ≤ s₂ := by
    apply Real.sqrt_le_sqrt
    have hpow : cfg.beta2 ^ (t + 1) ≤ cfg.beta2 :=
      pow_le_of_le_one hcfg.beta2_nonneg hcfg.beta2_lt_one.le (Nat.succ_ne_zero t)
    linarith
  have hs2_le1 : s₂ ≤ 1 := by
    have h1 : 1 - cfg.beta2 ^ (t + 1) ≤ 1 := by
      linarith [pow_nonneg hcfg.beta2_nonneg (t + 1)]
    calc s₂ = Real.sqrt (1 - cfg.beta2 ^ (t + 1)) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  have hs2_pos : 0 < s₂ := lt_of_lt_of_le hs2_base_pos hs2_ge
  have hs2_sub : 1 - s₂ ≤ β ^ t := by
    have h1s : 1 ≤ 1 + s₂ := by linarith
    have hsq : s₂ ^ 2 = 1 - cfg.beta2 ^ (t + 1) :=
      Real.sq_sqrt (Optimization.one_sub_beta2_pow_succ_pos hcfg t).le
    have hratio : 1 - s₂ = cfg.beta2 ^ (t + 1) / (1 + s₂) := by
      field_simp [(by linarith : (1 : ℝ) + s₂ ≠ 0)]
      linear_combination -hsq
    have hdiv_le : cfg.beta2 ^ (t + 1) / (1 + s₂) ≤ cfg.beta2 ^ (t + 1) :=
      div_le_self (pow_nonneg hcfg.beta2_nonneg _) h1s
    have hβ2_le : cfg.beta2 ^ (t + 1) ≤ β ^ t := by
      calc cfg.beta2 ^ (t + 1)
          ≤ β ^ (t + 1) := pow_le_pow_left₀ hcfg.beta2_nonneg (le_max_right _ _) (t + 1)
        _ = β ^ t * β := pow_succ β t
        _ ≤ β ^ t * 1 := mul_le_mul_of_nonneg_left hβ1.le (pow_nonneg hβ0 t)
        _ = β ^ t := mul_one _
    linarith
  have hmult_le : ∀ i : Fin n,
      |(Real.sqrt (v' i) + cfg.eps)⁻¹ -
          adamBiasFactor cfg.beta1 cfg.beta2 t / (Real.sqrt (v' i) + cfg.eps * s₂)| ≤
        K_diff * β ^ t := fun i ↦ by
    let u : ℝ := Real.sqrt (v' i)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hd1_ge : cfg.eps ≤ u + cfg.eps := by linarith
    have hd2_ge : cfg.eps * Real.sqrt (1 - cfg.beta2) ≤ u + cfg.eps * s₂ := by
      have hm := mul_le_mul_of_nonneg_left hs2_ge hcfg.eps_pos.le
      linarith
    have hd1_pos : 0 < u + cfg.eps := lt_of_lt_of_le hcfg.eps_pos hd1_ge
    have hd2_pos : 0 < u + cfg.eps * s₂ := lt_of_lt_of_le hden_base_pos hd2_ge
    have hsplit :
        (u + cfg.eps)⁻¹ - adamBiasFactor cfg.beta1 cfg.beta2 t / (u + cfg.eps * s₂) =
          ((u + cfg.eps)⁻¹ - (u + cfg.eps * s₂)⁻¹) +
            (1 - adamBiasFactor cfg.beta1 cfg.beta2 t) / (u + cfg.eps * s₂) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have hpart1 : |(u + cfg.eps)⁻¹ - (u + cfg.eps * s₂)⁻¹| ≤
        (1 / (cfg.eps * Real.sqrt (1 - cfg.beta2))) * β ^ t := by
      have heq1 : (u + cfg.eps)⁻¹ - (u + cfg.eps * s₂)⁻¹ =
          -(cfg.eps * (1 - s₂)) / ((u + cfg.eps) * (u + cfg.eps * s₂)) := by
        field_simp [hd1_pos.ne', hd2_pos.ne']
        ring
      have hnum_nn : 0 ≤ cfg.eps * (1 - s₂) := mul_nonneg hcfg.eps_pos.le (sub_nonneg.mpr hs2_le1)
      have hden_ge : cfg.eps * (cfg.eps * Real.sqrt (1 - cfg.beta2)) ≤
          (u + cfg.eps) * (u + cfg.eps * s₂) :=
        mul_le_mul hd1_ge hd2_ge hden_base_pos.le hd1_pos.le
      rw [heq1, abs_div, abs_neg, abs_of_nonneg hnum_nn, abs_of_pos (mul_pos hd1_pos hd2_pos)]
      calc (cfg.eps * (1 - s₂)) / ((u + cfg.eps) * (u + cfg.eps * s₂))
          ≤ (cfg.eps * β ^ t) / (cfg.eps * (cfg.eps * Real.sqrt (1 - cfg.beta2))) :=
            div_le_div₀ (mul_nonneg hcfg.eps_pos.le (pow_nonneg hβ0 t))
              (mul_le_mul_of_nonneg_left hs2_sub hcfg.eps_pos.le)
              (mul_pos hcfg.eps_pos hden_base_pos) hden_ge
        _ = (1 / (cfg.eps * Real.sqrt (1 - cfg.beta2))) * β ^ t := by
            field_simp [hcfg.eps_pos.ne']
    have hpart2 : |(1 - adamBiasFactor cfg.beta1 cfg.beta2 t) / (u + cfg.eps * s₂)| ≤
        ((4 / (1 - cfg.beta1) ^ 2) / (cfg.eps * Real.sqrt (1 - cfg.beta2))) * β ^ t := by
      have hbias := abs_one_sub_adamBiasFactor_le hcfg.beta1_nonneg hcfg.beta1_lt_one
        hcfg.beta2_nonneg hcfg.beta2_lt_one t
      rw [abs_div, abs_of_pos hd2_pos]
      calc |1 - adamBiasFactor cfg.beta1 cfg.beta2 t| / (u + cfg.eps * s₂)
          ≤ ((4 / (1 - cfg.beta1) ^ 2) * β ^ t) / (cfg.eps * Real.sqrt (1 - cfg.beta2)) :=
            div_le_div₀ (by positivity) hbias hden_base_pos hd2_ge
        _ = ((4 / (1 - cfg.beta1) ^ 2) / (cfg.eps * Real.sqrt (1 - cfg.beta2))) * β ^ t := by
            ring
    rw [hsplit]
    calc |((u + cfg.eps)⁻¹ - (u + cfg.eps * s₂)⁻¹) +
          (1 - adamBiasFactor cfg.beta1 cfg.beta2 t) / (u + cfg.eps * s₂)|
        ≤ |(u + cfg.eps)⁻¹ - (u + cfg.eps * s₂)⁻¹| +
            |(1 - adamBiasFactor cfg.beta1 cfg.beta2 t) / (u + cfg.eps * s₂)| := abs_add_le _ _
      _ ≤ (1 / (cfg.eps * Real.sqrt (1 - cfg.beta2))) * β ^ t +
            ((4 / (1 - cfg.beta1) ^ 2) / (cfg.eps * Real.sqrt (1 - cfg.beta2))) * β ^ t :=
            add_le_add hpart1 hpart2
      _ = K_diff * β ^ t := by dsimp [K_diff]; ring
  have hblk1 : block1 (adamFeedbackSystem cfg f t x -
      origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x) = 0 := by
    simp
  have hblk2 : block2 (adamFeedbackSystem cfg f t x -
      origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x) = 0 := by
    simp
  have hnorm_blk : ‖adamFeedbackSystem cfg f t x -
      origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x‖ =
      ‖block3 (adamFeedbackSystem cfg f t x -
        origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x)‖ := by
    conv_lhs => rw [← threeBlock_eta (adamFeedbackSystem cfg f t x -
      origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x), hblk1, hblk2]
    exact norm_threeBlock_zero_zero _
  have hblk3_eq : block3 (adamFeedbackSystem cfg f t x -
      origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x) =
      WithLp.toLp 2 (fun i : Fin n ↦ cfg.lr * (m' i *
        ((Real.sqrt (v' i) + cfg.eps)⁻¹ -
          adamBiasFactor cfg.beta1 cfg.beta2 t / (Real.sqrt (v' i) + cfg.eps * s₂)))) := by
    ext i
    simp only [block3_sub, block3_adamFeedbackSystem, block3_origAdamAutonomous, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, vecDiv_apply, vecAddScalar_apply, vecSqrt_apply]
    change (block3 x i - cfg.lr * adamBiasFactor cfg.beta1 cfg.beta2 t *
          (m' i / (Real.sqrt (v' i) + cfg.eps * s₂))) -
        (block3 x i - cfg.lr * (m' i / (Real.sqrt (v' i) + cfg.eps))) =
      cfg.lr * (m' i * ((Real.sqrt (v' i) + cfg.eps)⁻¹ -
        adamBiasFactor cfg.beta1 cfg.beta2 t / (Real.sqrt (v' i) + cfg.eps * s₂)))
    simp only [div_eq_mul_inv]
    ring
  have hnorm_lp : ‖WithLp.toLp 2 (fun i : Fin n ↦ m' i * ((Real.sqrt (v' i) + cfg.eps)⁻¹ -
        adamBiasFactor cfg.beta1 cfg.beta2 t / (Real.sqrt (v' i) + cfg.eps * s₂)))‖ ≤
      (K_diff * β ^ t) * ‖m'‖ := by
    have hK_nn : 0 ≤ K_diff * β ^ t := by
      have hb1 := sub_pos.mpr hcfg.beta1_lt_one
      dsimp [K_diff]; positivity
    have h := norm_toLp_le_mul_of_abs_le hK_nn (a := fun i : Fin n ↦ m' i *
        ((Real.sqrt (v' i) + cfg.eps)⁻¹ -
          adamBiasFactor cfg.beta1 cfg.beta2 t / (Real.sqrt (v' i) + cfg.eps * s₂)))
      (b := m'.ofLp) fun i ↦ by
      rw [abs_mul, mul_comm (K_diff * β ^ t) |m' i|]
      exact mul_le_mul_of_nonneg_left (hmult_le i) (abs_nonneg _)
    rwa [WithLp.toLp_ofLp] at h
  have hblk3_smul : block3 (adamFeedbackSystem cfg f t x -
      origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x) =
      cfg.lr • WithLp.toLp 2 (fun i : Fin n ↦ m' i * ((Real.sqrt (v' i) + cfg.eps)⁻¹ -
        adamBiasFactor cfg.beta1 cfg.beta2 t / (Real.sqrt (v' i) + cfg.eps * s₂))) := by
    rw [hblk3_eq]; ext i; rfl
  rw [hnorm_blk, hblk3_smul, norm_smul, Real.norm_of_nonneg hcfg.lr_pos.le]
  calc cfg.lr * ‖WithLp.toLp 2 (fun i : Fin n ↦ m' i * ((Real.sqrt (v' i) + cfg.eps)⁻¹ -
          adamBiasFactor cfg.beta1 cfg.beta2 t / (Real.sqrt (v' i) + cfg.eps * s₂)))‖
      ≤ cfg.lr * ((K_diff * β ^ t) * ‖m'‖) :=
          mul_le_mul_of_nonneg_left hnorm_lp hcfg.lr_pos.le
    _ ≤ cfg.lr * ((K_diff * β ^ t) * (L_m * ‖x - threeBlock 0 0 w_star‖)) := by
          have hK_nn : 0 ≤ K_diff * β ^ t := by
            have hb1 := sub_pos.mpr hcfg.beta1_lt_one
            dsimp [K_diff]; positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hm_bound x hx) hK_nn) hcfg.lr_pos.le
    _ = C * β ^ t * ‖x - threeBlock 0 0 w_star‖ := by dsimp [C]; ring

/-- Non-autonomous local exponential stability of `(0, 0, w_star)` for `adamFeedbackSystem`. -/
theorem isNonautoLocallyExpStablePt_adamFeedbackSystem {n : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound cfg.lr cfg.eps cfg.beta1 (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsNonautoLocallyExpStablePt (adamFeedbackSystem cfg f) (threeBlock 0 0 w_star) := by
  have hatt := isDiscreteAttractingPt_adamAutonomous hcfg.lr_pos hcfg.eps_pos
    hcfg.beta1_nonneg hcfg.beta1_lt_one hcfg.beta2_nonneg hcfg.beta2_lt_one
    hf hcrit hH hbound
  have hC1 := contDiffAt_adamAutonomous_zero_zero cfg.lr cfg.eps cfg.beta1 cfg.beta2
    hf hcrit hcfg.eps_pos.ne'
  have hlittle := origAdamDisturbance_littleO (β₂ := cfg.beta2) hcfg.lr_pos hcfg.eps_pos
    hcfg.beta1_nonneg hcfg.beta1_lt_one hf hcrit
  obtain ⟨r_Θ, hr_Θ, C, hC, hΘ⟩ :=
    exists_norm_adamFeedbackPerturbation_le hcfg hf hcrit
  have hβ : max cfg.beta1 cfg.beta2 ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨le_trans hcfg.beta1_nonneg (le_max_left _ _),
      max_lt hcfg.beta1_lt_one hcfg.beta2_lt_one⟩
  have hstab := local_nonauto_exp_stability_under_littleO_and_decay hatt hC1 hlittle
    hr_Θ hC hβ hΘ
  have heq : (fun t x ↦ adamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x +
      origAdamDisturbance cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x +
      (adamFeedbackSystem cfg f t x -
        origAdamAutonomous cfg.lr cfg.eps cfg.beta1 cfg.beta2 f x)) =
      adamFeedbackSystem cfg f := by
    ext t x i
    rw [← origAdamAutonomous_eq_add_disturbance, add_sub_cancel]
  rwa [heq] at hstab

/-- Local exponential convergence of upstream `Optimization.adamFeedback` trajectories
(parameters, first moments, and second moments) starting near `w_star`. -/
theorem tendsto_adamFeedback_of_near {n : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound cfg.lr cfg.eps cfg.beta1 (hessianMatrix f w_star) hH.isHermitian) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ,
          ‖(WithLp.toLp 2 (Optimization.adamFeedback cfg
              (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params :
              EuclideanSpace ℝ (Fin n)) - w_star‖ ≤ K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params)
          atTop (𝓝 w_star.ofLp) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).firstMoment)
          atTop (𝓝 0) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).secondMoment)
          atTop (𝓝 0) := by
  obtain ⟨δ, hδ, K, hK, c, hc, hconv⟩ := initOrbit_convergence_of_stable
    (isNonautoLocallyExpStablePt_adamFeedbackSystem hcfg hf hcrit hH hbound)
  refine ⟨δ, hδ, K, hK, c, hc, fun w₀ hw₀ ↦ ?_⟩
  obtain ⟨hdecay, htend_x, htend3⟩ := hconv w₀ hw₀
  have hofLp_cont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
  have hparams_eq : ∀ t : ℕ, (Optimization.adamFeedback cfg
      (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params =
      (block3 (Dynamics.nonautoOrbit (adamFeedbackSystem cfg f) (threeBlock 0 0 w₀) t)).ofLp :=
    fun t ↦ by
      rw [(adamFeedback_eq_toAdamState_nonautoOrbit hcfg f w₀ t).1, toAdamState_params]
  have hm_eq : ∀ t : ℕ, (Optimization.adamFeedback cfg
      (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).firstMoment =
      (block1 (Dynamics.nonautoOrbit (adamFeedbackSystem cfg f) (threeBlock 0 0 w₀) t)).ofLp :=
    fun t ↦ by
      rw [(adamFeedback_eq_toAdamState_nonautoOrbit hcfg f w₀ t).1, toAdamState_firstMoment]
  have hv_eq : ∀ t : ℕ, (Optimization.adamFeedback cfg
      (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).secondMoment =
      (block2 (Dynamics.nonautoOrbit (adamFeedbackSystem cfg f) (threeBlock 0 0 w₀) t)).ofLp :=
    fun t ↦ by
      rw [(adamFeedback_eq_toAdamState_nonautoOrbit hcfg f w₀ t).1, toAdamState_secondMoment]
  refine ⟨fun t ↦ ?_, ?_, ?_, ?_⟩
  · rw [hparams_eq t]
    calc ‖block3 (Dynamics.nonautoOrbit (adamFeedbackSystem cfg f) (threeBlock 0 0 w₀) t) -
            w_star‖
        = ‖block3 (Dynamics.nonautoOrbit (adamFeedbackSystem cfg f) (threeBlock 0 0 w₀) t -
            threeBlock 0 0 w_star)‖ := by rw [block3_sub, block3_threeBlock]
      _ ≤ ‖Dynamics.nonautoOrbit (adamFeedbackSystem cfg f) (threeBlock 0 0 w₀) t -
            threeBlock 0 0 w_star‖ := norm_block3_le _
      _ ≤ K * c ^ t * ‖w₀ - w_star‖ := hdecay t
  · simp_rw [hparams_eq]
    exact hofLp_cont.continuousAt.tendsto.comp htend3
  · simp_rw [hm_eq]
    have htend1 : Tendsto
        (fun t : ℕ ↦ block1 (Dynamics.nonautoOrbit (adamFeedbackSystem cfg f)
          (threeBlock 0 0 w₀) t)) atTop (𝓝 0) := by
      have hcomp := (block1CLM n).continuous.continuousAt.tendsto.comp htend_x
      simpa [Function.comp_def, block1CLM_apply, block1_threeBlock] using hcomp
    exact hofLp_cont.continuousAt.tendsto.comp htend1
  · simp_rw [hv_eq]
    have htend2 : Tendsto
        (fun t : ℕ ↦ block2 (Dynamics.nonautoOrbit (adamFeedbackSystem cfg f)
          (threeBlock 0 0 w₀) t)) atTop (𝓝 0) := by
      have hcomp := (block2CLM n).continuous.continuousAt.tendsto.comp htend_x
      simpa [Function.comp_def, block2CLM_apply, block2_threeBlock] using hcomp
    exact hofLp_cont.continuousAt.tendsto.comp htend2

/-- Local-minimum variant of `tendsto_adamFeedback_of_near`. -/
theorem tendsto_adamFeedback_of_near_of_isLocalMin {n : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hmin : IsLocalMin f w_star) (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound cfg.lr cfg.eps cfg.beta1 (hessianMatrix f w_star) hH.isHermitian) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ,
          ‖(WithLp.toLp 2 (Optimization.adamFeedback cfg
              (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params :
              EuclideanSpace ℝ (Fin n)) - w_star‖ ≤ K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params)
          atTop (𝓝 w_star.ofLp) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).firstMoment)
          atTop (𝓝 0) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).secondMoment)
          atTop (𝓝 0) :=
  tendsto_adamFeedback_of_near hcfg hf (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- Positive-dimension `Finset.univ.sup'` variant of `tendsto_adamFeedback_of_near`. -/
theorem tendsto_adamFeedback_of_near_of_sup' {n : ℕ} [NeZero n] {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : (cfg.lr / cfg.eps) *
      (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
      (1 - cfg.beta1) < 2 * cfg.beta1 + 2) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ,
          ‖(WithLp.toLp 2 (Optimization.adamFeedback cfg
              (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params :
              EuclideanSpace ℝ (Fin n)) - w_star‖ ≤ K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params)
          atTop (𝓝 w_star.ofLp) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).firstMoment)
          atTop (𝓝 0) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).secondMoment)
          atTop (𝓝 0) :=
  tendsto_adamFeedback_of_near hcfg hf hcrit hH
    ((satisfiesAdamBound_iff_sup' hH.isHermitian hcfg.lr_pos hcfg.eps_pos
      hcfg.beta1_lt_one).mpr hbound)

/-- Local-minimum plus `Finset.univ.sup'` variant of `tendsto_adamFeedback_of_near`. -/
theorem tendsto_adamFeedback_of_near_of_isLocalMin_of_sup' {n : ℕ} [NeZero n]
    {cfg : Optimization.AdamParams} (hcfg : cfg.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : (cfg.lr / cfg.eps) *
      (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
      (1 - cfg.beta1) < 2 * cfg.beta1 + 2) :
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ w₀ : EuclideanSpace ℝ (Fin n), ‖w₀ - w_star‖ < δ →
        (∀ t : ℕ,
          ‖(WithLp.toLp 2 (Optimization.adamFeedback cfg
              (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params :
              EuclideanSpace ℝ (Fin n)) - w_star‖ ≤ K * c ^ t * ‖w₀ - w_star‖) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params)
          atTop (𝓝 w_star.ofLp) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).firstMoment)
          atTop (𝓝 0) ∧
        Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
            (fun w ↦ (∇ f (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).secondMoment)
          atTop (𝓝 0) :=
  tendsto_adamFeedback_of_near_of_sup' hcfg hf (gradient_eq_zero_of_isLocalMin hmin) hH hbound

end UpstreamAdamFeedbackBridge

end Papers.arxiv_2102_09804
