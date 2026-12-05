module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mark W. Spong,
   "Quadratic Optimization-Based Nonlinear Control for Protein Conformation Prediction",
   arXiv:2104.13147 (v1), https://arxiv.org/abs/2104.13147. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ForwardEulerError
public import Papers.arxiv_2104_13147.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Closed-Loop Trajectory Relation Between KCM Folding Iterations and Control-Affine Dynamics

This module formalizes the forward Euler discretization of the kinetostatic compliance method
(KCM) iteration, transfers boundedness and Lipschitz regularity from the open-loop KCM torque
to the normalized closed-loop reference field away from zero-torque equilibria, proves
localized first-order trajectory-discretization error bounds, and constructs genuine
conformation-space counterexamples under standard Lean axioms.

## Main declarations
* `kcmStep_eq_forwardEulerStep`, `kcmIter_eq_forwardEuler_iterate`, `kcmIter_eq_eulerRollout`,
  `hasDerivWithinAt_kcmFeedback_iff`, `closedLoop_trajectory_iff_kcmRefField`: forward Euler
  identities and closed-loop ODE equivalence with `kcmRefField`.
* `norm_kcmRefField_le_div_of_torque_lower_bound`,
  `norm_kcmRefField_sub_le_of_torque_lower_bound`,
  `norm_kcmRefField_sub_le_sqrt_of_torque_lower_bound`: norm and Lipschitz transfer from
  `kcmTorque` to `kcmRefField` where `maxNorm (kcmTorque J F θ) ≥ μ > 0`.
* `prop_trajRel_kcmRefField_sharp`, `prop_trajRel_kcmRefField`,
  `prop_trajRel_kcmRefField_tube_sharp`, `prop_trajRel_kcmRefField_tube`,
  `prop_trajRel_torque_lower_bound`, `prop_trajRel_torque_lower_bound_sharp_dim`,
  `prop_trajRel_torque_lower_bound_tube`, `prop_trajRel_unit_torque_threshold`: localized
  `O(h)` error bounds under closed-loop or open-loop torque hypotheses and iterate/tube
  containment.
* `prop_trajRel_small_torque_counterexample`, `prop_trajRel_iterate_escape_counterexample`:
  explicit `Conformation 2` witnesses showing why both a positive torque lower bound (or
  direct `kcmRefField` regularity) and iterate/tube localization in `Nbh` are indispensable.

## Source correspondence
* `section/prot_ContProbFormulation.tex` (Section III,
  Remark 3.1, Proposition 3.2 `\label{prop:trajRel}`, Eq. (8) `\label{eq:KCM_control}`,
  Eq. (9) `\label{eq:KCM_diff_ode_relation}`, Remark 3.3, Eq. (10) `\label{eq:KCM_vecField}`)
  and `section/Supp.tex` (Section D, lines 110–115, citing
  A. Iserles, 2009, Theorem 1.1; Section E, lines 119–121, threshold
  $|\boldsymbol{\tau}|_\infty \le 1$).

## Formalization notes
* Proposition 3.2 (`\label{prop:trajRel}`, Eq. (9)) states boundedness and Lipschitz bounds
  on $\boldsymbol{\tau} = \mathcal{J}^\top\mathcal{F}$ over $\mathcal{N}_{\boldsymbol{\theta}_0}$,
  while the closed-loop ODE under $\mathbf{u}_{\mathrm{KCM}}$ and the KCM iteration follow
  $\dot{\boldsymbol{\theta}}^{\mathrm{KCM}} = \boldsymbol{\tau} / |\boldsymbol{\tau}|_\infty$.
  Small $|\boldsymbol{\tau}|_\infty$ scales the Lipschitz constant by
  $O(1 / |\boldsymbol{\tau}|_\infty)$ and can violate Eq. (9) inside a convex ball
  (`prop_trajRel_small_torque_counterexample`), while
  $\boldsymbol{\theta}([0, t^\ast]) \subseteq \mathcal{N}_{\boldsymbol{\theta}_0}$ alone does
  not keep Euler iterates inside a non-tube open set even when $|\boldsymbol{\tau}|_\infty \ge 1$
  (`prop_trajRel_iterate_escape_counterexample`). Both hypotheses are supplied in
  `prop_trajRel_kcmRefField`, `prop_trajRel_kcmRefField_tube`,
  `prop_trajRel_torque_lower_bound`, and `prop_trajRel_torque_lower_bound_tube`.
-/

public section

namespace Papers.arxiv_2104_13147

open scoped Matrix

/-! ### Forward Euler identification and closed-loop ODE equivalence -/

section ForwardEulerIdentification
variable {N : ℕ}
/-- Every single-step KCM conformational update coincides with an explicit forward Euler step of
the KCM reference vector field `kcmRefField J F` with step size `h`. -/
theorem kcmStep_eq_forwardEulerStep (J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ)
    (F : Conformation N → GeneralizedForce N) (h : ℝ) (θ : Conformation N) :
    kcmStep J F h θ = forwardEulerStep (kcmRefField J F) h θ := by
  rw [kcmStep_eq_add_smul_kcmRefField, forwardEulerStep_apply]
/-- The `k`-th KCM conformational iterate equals the `k`-fold iterate of `forwardEulerStep`
applied to `kcmRefField J F` from initial conformation `θ₀`. -/
theorem kcmIter_eq_forwardEuler_iterate
    (J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ)
    (F : Conformation N → GeneralizedForce N) (h : ℝ) (θ₀ : Conformation N) (k : ℕ) :
    kcmIter J F h θ₀ k = (forwardEulerStep (kcmRefField J F) h)^[k] θ₀ := by
  rw [kcmIter_def, funext (kcmStep_eq_forwardEulerStep J F h)]
/-- The `k`-th KCM conformational iterate coincides with the autonomous `eulerRollout` of
`kcmRefField J F` initialized at time `0` and state `θ₀`. -/
theorem kcmIter_eq_eulerRollout (J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ)
    (F : Conformation N → GeneralizedForce N) (h : ℝ) (θ₀ : Conformation N) (k : ℕ) :
    kcmIter J F h θ₀ k =
      NumericalAnalysis.eulerRollout (fun _ y ↦ kcmRefField J F y) 0 h θ₀ k := by
  rw [kcmIter_eq_forwardEuler_iterate, NumericalAnalysis.eulerRollout_autonomous_eq_iterate]
/-- At any time `t` where `kcmTorque` is nonzero, a curve `θ` satisfies the control-affine ODE
under `kcmFeedback` within `s` if and only if it satisfies the autonomous `kcmRefField` ODE. -/
theorem hasDerivWithinAt_kcmFeedback_iff
    {J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ}
    {F : Conformation N → GeneralizedForce N} {θ : ℝ → Conformation N} {s : Set ℝ} {t : ℝ}
    (hτ : kcmTorque J F (θ t) ≠ 0) :
    HasDerivWithinAt θ (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) s t ↔
      HasDerivWithinAt θ (kcmRefField J F (θ t)) s t := by
  rw [kcmControlAffineRHS_kcmFeedback J F hτ]
/-- Along any horizon `[0, tStar]` on which `kcmTorque` never vanishes, closed-loop solutions
under `kcmFeedback` coincide with trajectories of the autonomous vector field `kcmRefField`. -/
theorem closedLoop_trajectory_iff_kcmRefField
    {J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ}
    {F : Conformation N → GeneralizedForce N} {θ : ℝ → Conformation N} {tStar : ℝ}
    (hτ : ∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0) :
    (∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
        (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t) ↔
      ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ (kcmRefField J F (θ t)) (Set.Icc 0 tStar) t :=
  forall₂_congr fun _ ht ↦ hasDerivWithinAt_kcmFeedback_iff (hτ _ ht)
end ForwardEulerIdentification

/-! ### Regularity transfer from open-loop joint torque to the KCM reference field -/

section RegularityTransfer
variable {N : ℕ} {J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ}
  {F : Conformation N → GeneralizedForce N}
/-- When `kcmTorque` has Euclidean norm at most `lam` and maximum norm bounded below by `μ > 0`,
the Euclidean norm of `kcmRefField` is bounded above by `lam / μ`. -/
theorem norm_kcmRefField_le_div_of_torque_lower_bound {θ : Conformation N} {μ lam : ℝ}
    (hμ : 0 < μ) (hlow : μ ≤ maxNorm (kcmTorque J F θ)) (hub : ‖kcmTorque J F θ‖ ≤ lam) :
    ‖kcmRefField J F θ‖ ≤ lam / μ := by
  set m := maxNorm (kcmTorque J F θ)
  have hm_pos : 0 < m := lt_of_lt_of_le hμ hlow
  rw [kcmRefField_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc m⁻¹ * ‖kcmTorque J F θ‖
      ≤ m⁻¹ * lam := mul_le_mul_of_nonneg_left hub (inv_nonneg.mpr hm_pos.le)
    _ = lam / m := by ring
    _ ≤ lam / μ := div_le_div_of_nonneg_left ((norm_nonneg _).trans hub) hμ hlow
/-- Lipschitz transfer from `kcmTorque` to `kcmRefField` under
`0 < μ ≤ maxNorm (kcmTorque J F θᵢ)` and Euclidean torque bound `‖kcmTorque J F θ₂‖ ≤ lam`. -/
theorem norm_kcmRefField_sub_le_of_torque_lower_bound {θ₁ θ₂ : Conformation N} {μ lam lam' : ℝ}
    (hμ : 0 < μ) (hlow₁ : μ ≤ maxNorm (kcmTorque J F θ₁))
    (hlow₂ : μ ≤ maxNorm (kcmTorque J F θ₂)) (hub₂ : ‖kcmTorque J F θ₂‖ ≤ lam)
    (hlip : ‖kcmTorque J F θ₁ - kcmTorque J F θ₂‖ ≤ lam' * ‖θ₁ - θ₂‖) :
    ‖kcmRefField J F θ₁ - kcmRefField J F θ₂‖ ≤ ((μ + lam) * lam' / μ ^ 2) * ‖θ₁ - θ₂‖ := by
  set τ₁ := kcmTorque J F θ₁; set τ₂ := kcmTorque J F θ₂
  set m₁ := maxNorm τ₁; set m₂ := maxNorm τ₂
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le hμ hlow₁
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hμ hlow₂
  have hlam_nonneg : 0 ≤ lam := (norm_nonneg _).trans hub₂
  have hdecomp : kcmRefField J F θ₁ - kcmRefField J F θ₂ =
      m₁⁻¹ • (τ₁ - τ₂) + (m₁⁻¹ - m₂⁻¹) • τ₂ := by
    rw [kcmRefField_def, kcmRefField_def, smul_sub, sub_smul]; abel
  have hinv_diff : |m₁⁻¹ - m₂⁻¹| ≤ ‖τ₁ - τ₂‖ / μ ^ 2 := by
    have heq : m₁⁻¹ - m₂⁻¹ = (m₂ - m₁) / (m₁ * m₂) := by field_simp [hm₁_pos.ne', hm₂_pos.ne']
    have hm_diff : |m₂ - m₁| ≤ ‖τ₁ - τ₂‖ := by
      rw [abs_sub_comm]; exact (abs_sub_maxNorm_le τ₁ τ₂).trans (maxNorm_le_norm (τ₁ - τ₂))
    rw [heq, abs_div, abs_of_pos (mul_pos hm₁_pos hm₂_pos)]
    exact (div_le_div_of_nonneg_right hm_diff (mul_pos hm₁_pos hm₂_pos).le).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hμ) (by nlinarith))
  have hterm₁ : ‖m₁⁻¹ • (τ₁ - τ₂)‖ ≤ ‖τ₁ - τ₂‖ / μ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm₁_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hμ hlow₁
  have hterm₂ : ‖(m₁⁻¹ - m₂⁻¹) • τ₂‖ ≤ (‖τ₁ - τ₂‖ / μ ^ 2) * lam := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hinv_diff hub₂ (norm_nonneg _) (by positivity)
  calc ‖kcmRefField J F θ₁ - kcmRefField J F θ₂‖
      ≤ ‖m₁⁻¹ • (τ₁ - τ₂)‖ + ‖(m₁⁻¹ - m₂⁻¹) • τ₂‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ ≤ ‖τ₁ - τ₂‖ / μ + (‖τ₁ - τ₂‖ / μ ^ 2) * lam := add_le_add hterm₁ hterm₂
    _ = ((μ + lam) / μ ^ 2) * ‖τ₁ - τ₂‖ := by field_simp [hμ.ne']
    _ ≤ ((μ + lam) / μ ^ 2) * (lam' * ‖θ₁ - θ₂‖) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = ((μ + lam) * lam' / μ ^ 2) * ‖θ₁ - θ₂‖ := by ring
/-- Dimension-based Lipschitz transfer from `kcmTorque` to `kcmRefField` requiring only
`0 < μ ≤ maxNorm (kcmTorque J F θᵢ)` and no separate upper bound `lam` on the torque norm. -/
theorem norm_kcmRefField_sub_le_sqrt_of_torque_lower_bound {θ₁ θ₂ : Conformation N} {μ lam' : ℝ}
    (hμ : 0 < μ) (hlow₁ : μ ≤ maxNorm (kcmTorque J F θ₁))
    (hlow₂ : μ ≤ maxNorm (kcmTorque J F θ₂))
    (hlip : ‖kcmTorque J F θ₁ - kcmTorque J F θ₂‖ ≤ lam' * ‖θ₁ - θ₂‖) :
    ‖kcmRefField J F θ₁ - kcmRefField J F θ₂‖ ≤
      ((1 + Real.sqrt (2 * N)) * lam' / μ) * ‖θ₁ - θ₂‖ := by
  set τ₁ := kcmTorque J F θ₁; set τ₂ := kcmTorque J F θ₂
  set m₁ := maxNorm τ₁; set m₂ := maxNorm τ₂
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le hμ hlow₁
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hμ hlow₂
  have hdecomp : kcmRefField J F θ₁ - kcmRefField J F θ₂ =
      m₁⁻¹ • (τ₁ - τ₂) + ((m₂ - m₁) / m₁) • kcmRefField J F θ₂ := by
    rw [kcmRefField_def, kcmRefField_def, smul_smul]
    have hsc : ((m₂ - m₁) / m₁) * m₂⁻¹ = m₁⁻¹ - m₂⁻¹ := by field_simp [hm₁_pos.ne', hm₂_pos.ne']
    rw [hsc, smul_sub, sub_smul]; abel
  have hm_diff : |m₂ - m₁| / m₁ ≤ ‖τ₁ - τ₂‖ / μ := by
    have hnum : |m₂ - m₁| ≤ ‖τ₁ - τ₂‖ := by
      rw [abs_sub_comm]; exact (abs_sub_maxNorm_le τ₁ τ₂).trans (maxNorm_le_norm (τ₁ - τ₂))
    exact (div_le_div_of_nonneg_right hnum hm₁_pos.le).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hμ hlow₁)
  have hterm₁ : ‖m₁⁻¹ • (τ₁ - τ₂)‖ ≤ ‖τ₁ - τ₂‖ / μ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm₁_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hμ hlow₁
  have hterm₂ : ‖((m₂ - m₁) / m₁) • kcmRefField J F θ₂‖ ≤
      (‖τ₁ - τ₂‖ / μ) * Real.sqrt (2 * N) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hm₁_pos]
    exact mul_le_mul hm_diff (norm_kcmRefField_le J F θ₂) (norm_nonneg _) (by positivity)
  calc ‖kcmRefField J F θ₁ - kcmRefField J F θ₂‖
      ≤ ‖m₁⁻¹ • (τ₁ - τ₂)‖ + ‖((m₂ - m₁) / m₁) • kcmRefField J F θ₂‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ ≤ ‖τ₁ - τ₂‖ / μ + (‖τ₁ - τ₂‖ / μ) * Real.sqrt (2 * N) := add_le_add hterm₁ hterm₂
    _ = ((1 + Real.sqrt (2 * N)) / μ) * ‖τ₁ - τ₂‖ := by ring
    _ ≤ ((1 + Real.sqrt (2 * N)) / μ) * (lam' * ‖θ₁ - θ₂‖) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = ((1 + Real.sqrt (2 * N)) * lam' / μ) * ‖θ₁ - θ₂‖ := by ring
end RegularityTransfer

/-! ### Localized first-order trajectory-discretization error bounds -/

section RepairedTrajectoryRelation
variable {N : ℕ} {J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ}
  {F : Conformation N → GeneralizedForce N}
private lemma mul_step_le_of_le_floor {tStar h : ℝ} {k : ℕ}
    (htStar : 0 ≤ tStar) (hh : 0 < h) (hk : k ≤ Nat.floor (tStar / h)) : (k : ℝ) * h ≤ tStar :=
  (le_div_iff₀ hh).mp ((Nat.le_floor_iff (div_nonneg htStar hh.le)).mp hk)
/-- Sharp localized `O(h)` global error bound between a closed-loop KCM trajectory `θ` and
`kcmIter` when `kcmRefField` is bounded by `lam` and `lam'`-Lipschitz on `Nbh`. -/
theorem prop_trajRel_kcmRefField_sharp {θ₀ : Conformation N} {Nbh : Set (Conformation N)}
    {θ : ℝ → Conformation N} {tStar h lam lam' : ℝ} {k : ℕ}
    (htStar : 0 < tStar) (hh : 0 < h) (hlam' : 0 < lam') (hθ₀ : θ 0 = θ₀)
    (hθ_mem : ∀ t ∈ Set.Icc 0 tStar, θ t ∈ Nbh)
    (hτ_ne : ∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0)
    (hθ_ode : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
      (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t)
    (href_bound : ∀ z ∈ Nbh, ‖kcmRefField J F z‖ ≤ lam)
    (href_lip : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh,
      ‖kcmRefField J F z₁ - kcmRefField J F z₂‖ ≤ lam' * ‖z₁ - z₂‖)
    (hk : k ≤ Nat.floor (tStar / h)) (hiter_mem : ∀ j < k, kcmIter J F h θ₀ j ∈ Nbh) :
    ‖θ (h * k) - kcmIter J F h θ₀ k‖ ≤ lam / 2 * (Real.exp (tStar * lam') - 1) * h := by
  have hiter_fe : ∀ j < k, (forwardEulerStep (kcmRefField J F) h)^[j] (θ 0) ∈ Nbh := fun j hj ↦ by
    rw [hθ₀, ← kcmIter_eq_forwardEuler_iterate]; exact hiter_mem j hj
  rw [mul_comm h (k : ℝ), kcmIter_eq_forwardEuler_iterate, ← hθ₀]
  exact NumericalAnalysis.norm_autonomous_euler_iterate_sub_le hh.le hlam'.le
    (mul_step_le_of_le_floor htStar.le hh hk) hθ_mem
    ((closedLoop_trajectory_iff_kcmRefField hτ_ne).mp hθ_ode) href_bound href_lip hiter_fe
/-- Localized `O(h)` trajectory relation with the `(1 + lam) / 2` prefactor when `kcmRefField` is
bounded by `lam` and `lam'`-Lipschitz on `Nbh` and prior discrete iterates remain in `Nbh`. -/
theorem prop_trajRel_kcmRefField {θ₀ : Conformation N} {Nbh : Set (Conformation N)}
    {θ : ℝ → Conformation N} {tStar h lam lam' : ℝ} {k : ℕ}
    (htStar : 0 < tStar) (hh : 0 < h) (hlam' : 0 < lam') (hθ₀ : θ 0 = θ₀)
    (hθ_mem : ∀ t ∈ Set.Icc 0 tStar, θ t ∈ Nbh)
    (hτ_ne : ∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0)
    (hθ_ode : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
      (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t)
    (href_bound : ∀ z ∈ Nbh, ‖kcmRefField J F z‖ ≤ lam)
    (href_lip : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh,
      ‖kcmRefField J F z₁ - kcmRefField J F z₂‖ ≤ lam' * ‖z₁ - z₂‖)
    (hk : k ≤ Nat.floor (tStar / h)) (hiter_mem : ∀ j < k, kcmIter J F h θ₀ j ∈ Nbh) :
    ‖θ (h * k) - kcmIter J F h θ₀ k‖ ≤ (1 + lam) / 2 * (Real.exp (tStar * lam') - 1) * h := by
  have hiter_fe : ∀ j < k, (forwardEulerStep (kcmRefField J F) h)^[j] (θ 0) ∈ Nbh := fun j hj ↦ by
    rw [hθ₀, ← kcmIter_eq_forwardEuler_iterate]; exact hiter_mem j hj
  rw [mul_comm h (k : ℝ), kcmIter_eq_forwardEuler_iterate, ← hθ₀]
  exact NumericalAnalysis.norm_autonomous_euler_iterate_sub_le_iserles hh.le hlam'.le
    (mul_step_le_of_le_floor htStar.le hh hk) hθ_mem
    ((closedLoop_trajectory_iff_kcmRefField hτ_ne).mp hθ_ode) href_bound href_lip hiter_fe
/-- Sharp closed-tube KCM trajectory relation: if the closed `r`-tube around `θ([0, tStar])` lies
in `Nbh` with `lam / 2 * (exp (tStar * lam') - 1) * h ≤ r`, then every KCM iterate up to
`⌊tStar / h⌋₊` stays in `Nbh` and satisfies the sharp `O(h)` error bound. -/
theorem prop_trajRel_kcmRefField_tube_sharp {θ₀ : Conformation N} {Nbh : Set (Conformation N)}
    {θ : ℝ → Conformation N} {tStar h lam lam' r : ℝ} {k : ℕ}
    (htStar : 0 < tStar) (hh : 0 < h) (hlam : 0 < lam) (hlam' : 0 < lam') (hθ₀ : θ 0 = θ₀)
    (hr : lam / 2 * (Real.exp (tStar * lam') - 1) * h ≤ r)
    (hr_tube : ∀ t ∈ Set.Icc 0 tStar, Metric.closedBall (θ t) r ⊆ Nbh)
    (hτ_ne : ∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0)
    (hθ_ode : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
      (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t)
    (href_bound : ∀ z ∈ Nbh, ‖kcmRefField J F z‖ ≤ lam)
    (href_lip : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh,
      ‖kcmRefField J F z₁ - kcmRefField J F z₂‖ ≤ lam' * ‖z₁ - z₂‖)
    (hk : k ≤ Nat.floor (tStar / h)) :
    kcmIter J F h θ₀ k ∈ Nbh ∧
      ‖θ (h * k) - kcmIter J F h θ₀ k‖ ≤ lam / 2 * (Real.exp (tStar * lam') - 1) * h := by
  have hexp_nonneg : 0 ≤ Real.exp (tStar * lam') - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg htStar.le hlam'.le))
  rw [mul_comm h (k : ℝ), kcmIter_eq_forwardEuler_iterate, ← hθ₀]
  exact NumericalAnalysis.norm_autonomous_euler_iterate_sub_le_of_tube hh.le hlam'.le
    (le_trans (by positivity) hr) hr hr_tube
    ((closedLoop_trajectory_iff_kcmRefField hτ_ne).mp hθ_ode) href_bound href_lip
    (mul_step_le_of_le_floor htStar.le hh hk)
/-- Closed-tube KCM trajectory relation concluding both `kcmIter J F h θ₀ k ∈ Nbh` and the
`(1 + lam) / 2 * (exp (tStar * lam') - 1) * h` bound without assuming iterate membership. -/
theorem prop_trajRel_kcmRefField_tube {θ₀ : Conformation N} {Nbh : Set (Conformation N)}
    {θ : ℝ → Conformation N} {tStar h lam lam' r : ℝ} {k : ℕ}
    (htStar : 0 < tStar) (hh : 0 < h) (hlam : 0 < lam) (hlam' : 0 < lam') (hθ₀ : θ 0 = θ₀)
    (hr : lam / 2 * (Real.exp (tStar * lam') - 1) * h ≤ r)
    (hr_tube : ∀ t ∈ Set.Icc 0 tStar, Metric.closedBall (θ t) r ⊆ Nbh)
    (hτ_ne : ∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0)
    (hθ_ode : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
      (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t)
    (href_bound : ∀ z ∈ Nbh, ‖kcmRefField J F z‖ ≤ lam)
    (href_lip : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh,
      ‖kcmRefField J F z₁ - kcmRefField J F z₂‖ ≤ lam' * ‖z₁ - z₂‖)
    (hk : k ≤ Nat.floor (tStar / h)) :
    kcmIter J F h θ₀ k ∈ Nbh ∧
      ‖θ (h * k) - kcmIter J F h θ₀ k‖ ≤ (1 + lam) / 2 * (Real.exp (tStar * lam') - 1) * h := by
  obtain ⟨hmem, herr⟩ := prop_trajRel_kcmRefField_tube_sharp htStar hh hlam hlam' hθ₀ hr hr_tube
    hτ_ne hθ_ode href_bound href_lip hk
  have hexp_nonneg : 0 ≤ Real.exp (tStar * lam') - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg htStar.le hlam'.le))
  exact ⟨hmem, herr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hexp_nonneg) hh.le)⟩
/-- Open-loop KCM trajectory relation: when `kcmTorque` is bounded by `lam`, `lam'`-Lipschitz, and
bounded below in maximum norm by `μ > 0` on `Nbh`, the global discretization error is `O(h)`. -/
theorem prop_trajRel_torque_lower_bound {θ₀ : Conformation N} {Nbh : Set (Conformation N)}
    {θ : ℝ → Conformation N} {tStar h μ lam lam' : ℝ} {k : ℕ}
    (htStar : 0 < tStar) (hh : 0 < h) (hμ : 0 < μ) (hlam' : 0 < lam') (hθ₀ : θ 0 = θ₀)
    (hθ_mem : ∀ t ∈ Set.Icc 0 tStar, θ t ∈ Nbh)
    (hθ_ode : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
      (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t)
    (hτ_low : ∀ z ∈ Nbh, μ ≤ maxNorm (kcmTorque J F z))
    (hτ_bound : ∀ z ∈ Nbh, ‖kcmTorque J F z‖ ≤ lam)
    (hτ_lip : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh, ‖kcmTorque J F z₁ - kcmTorque J F z₂‖ ≤ lam' * ‖z₁ - z₂‖)
    (hk : k ≤ Nat.floor (tStar / h)) (hiter_mem : ∀ j < k, kcmIter J F h θ₀ j ∈ Nbh) :
    ‖θ (h * k) - kcmIter J F h θ₀ k‖ ≤
      (1 + lam / μ) / 2 * (Real.exp (tStar * ((μ + lam) * lam' / μ ^ 2)) - 1) * h := by
  have hlam_nn : 0 ≤ lam := (norm_nonneg _).trans (hτ_bound (θ 0) (hθ_mem 0 ⟨le_rfl, htStar.le⟩))
  have hτ_ne : ∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0 := fun t ht ↦
    maxNorm_pos_iff.mp (lt_of_lt_of_le hμ (hτ_low (θ t) (hθ_mem t ht)))
  exact prop_trajRel_kcmRefField htStar hh (by positivity) hθ₀ hθ_mem hτ_ne hθ_ode
    (fun z hz ↦ norm_kcmRefField_le_div_of_torque_lower_bound hμ (hτ_low z hz) (hτ_bound z hz))
    (fun z₁ hz₁ z₂ hz₂ ↦ norm_kcmRefField_sub_le_of_torque_lower_bound hμ (hτ_low z₁ hz₁)
      (hτ_low z₂ hz₂) (hτ_bound z₂ hz₂) (hτ_lip z₁ hz₁ z₂ hz₂)) hk hiter_mem
/-- Sharp dimension-dependent open-loop KCM trajectory relation using the universal bound
`‖kcmRefField J F z‖ ≤ √(2N)`, requiring no upper bound `lam` on `‖kcmTorque J F z‖`. -/
theorem prop_trajRel_torque_lower_bound_sharp_dim {θ₀ : Conformation N}
    {Nbh : Set (Conformation N)} {θ : ℝ → Conformation N} {tStar h μ lam' : ℝ} {k : ℕ}
    (htStar : 0 < tStar) (hh : 0 < h) (hμ : 0 < μ) (hlam' : 0 < lam') (hθ₀ : θ 0 = θ₀)
    (hθ_mem : ∀ t ∈ Set.Icc 0 tStar, θ t ∈ Nbh)
    (hθ_ode : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
      (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t)
    (hτ_low : ∀ z ∈ Nbh, μ ≤ maxNorm (kcmTorque J F z))
    (hτ_lip : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh, ‖kcmTorque J F z₁ - kcmTorque J F z₂‖ ≤ lam' * ‖z₁ - z₂‖)
    (hk : k ≤ Nat.floor (tStar / h)) (hiter_mem : ∀ j < k, kcmIter J F h θ₀ j ∈ Nbh) :
    ‖θ (h * k) - kcmIter J F h θ₀ k‖ ≤ Real.sqrt (2 * N) / 2 *
      (Real.exp (tStar * ((1 + Real.sqrt (2 * N)) * lam' / μ)) - 1) * h := by
  have hτ_ne : ∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0 := fun t ht ↦
    maxNorm_pos_iff.mp (lt_of_lt_of_le hμ (hτ_low (θ t) (hθ_mem t ht)))
  exact prop_trajRel_kcmRefField_sharp htStar hh (by positivity) hθ₀ hθ_mem hτ_ne hθ_ode
    (fun z _ ↦ norm_kcmRefField_le J F z)
    (fun z₁ hz₁ z₂ hz₂ ↦ norm_kcmRefField_sub_le_sqrt_of_torque_lower_bound hμ (hτ_low z₁ hz₁)
      (hτ_low z₂ hz₂) (hτ_lip z₁ hz₁ z₂ hz₂)) hk hiter_mem
/-- Fully open-loop closed-tube KCM trajectory relation: under torque boundedness, Lipschitz
continuity, `0 < μ ≤ maxNorm (kcmTorque J F z)` on `Nbh`, and closed `r`-tube containment around
`θ([0, tStar])`, every KCM iterate remains in `Nbh` and satisfies the `O(h)` error bound. -/
theorem prop_trajRel_torque_lower_bound_tube {θ₀ : Conformation N} {Nbh : Set (Conformation N)}
    {θ : ℝ → Conformation N} {tStar h μ lam lam' r : ℝ} {k : ℕ}
    (htStar : 0 < tStar) (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 < lam) (hlam' : 0 < lam')
    (hθ₀ : θ 0 = θ₀)
    (hr : (lam / μ) / 2 * (Real.exp (tStar * ((μ + lam) * lam' / μ ^ 2)) - 1) * h ≤ r)
    (hr_tube : ∀ t ∈ Set.Icc 0 tStar, Metric.closedBall (θ t) r ⊆ Nbh)
    (hθ_ode : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
      (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t)
    (hτ_low : ∀ z ∈ Nbh, μ ≤ maxNorm (kcmTorque J F z))
    (hτ_bound : ∀ z ∈ Nbh, ‖kcmTorque J F z‖ ≤ lam)
    (hτ_lip : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh, ‖kcmTorque J F z₁ - kcmTorque J F z₂‖ ≤ lam' * ‖z₁ - z₂‖)
    (hk : k ≤ Nat.floor (tStar / h)) :
    kcmIter J F h θ₀ k ∈ Nbh ∧ ‖θ (h * k) - kcmIter J F h θ₀ k‖ ≤
      (1 + lam / μ) / 2 * (Real.exp (tStar * ((μ + lam) * lam' / μ ^ 2)) - 1) * h := by
  have hM_pos : 0 < lam / μ := div_pos hlam hμ
  have hL_pos : 0 < (μ + lam) * lam' / μ ^ 2 := by positivity
  have hexp_nonneg : 0 ≤ Real.exp (tStar * ((μ + lam) * lam' / μ ^ 2)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg htStar.le hL_pos.le))
  have hr_nonneg : 0 ≤ r := le_trans (by positivity) hr
  have hτ_ne : ∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0 := fun t ht ↦
    maxNorm_pos_iff.mp (lt_of_lt_of_le hμ
      (hτ_low (θ t) (hr_tube t ht (Metric.mem_closedBall_self hr_nonneg))))
  exact prop_trajRel_kcmRefField_tube htStar hh hM_pos hL_pos hθ₀ hr hr_tube hτ_ne hθ_ode
    (fun z hz ↦ norm_kcmRefField_le_div_of_torque_lower_bound hμ (hτ_low z hz) (hτ_bound z hz))
    (fun z₁ hz₁ z₂ hz₂ ↦ norm_kcmRefField_sub_le_of_torque_lower_bound hμ (hτ_low z₁ hz₁)
      (hτ_low z₂ hz₂) (hτ_bound z₂ hz₂) (hτ_lip z₁ hz₁ z₂ hz₂)) hk
/-- Specialization of `prop_trajRel_torque_lower_bound` to the active-folding torque threshold
`1 ≤ maxNorm (kcmTorque J F z)` (`μ = 1`), recovering the `(1 + lam) / 2` prefactor with
exponential rate `(1 + lam) * lam'`. -/
theorem prop_trajRel_unit_torque_threshold {θ₀ : Conformation N} {Nbh : Set (Conformation N)}
    {θ : ℝ → Conformation N} {tStar h lam lam' : ℝ} {k : ℕ}
    (htStar : 0 < tStar) (hh : 0 < h) (hlam' : 0 < lam') (hθ₀ : θ 0 = θ₀)
    (hθ_mem : ∀ t ∈ Set.Icc 0 tStar, θ t ∈ Nbh)
    (hθ_ode : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
      (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t)
    (hτ_low : ∀ z ∈ Nbh, 1 ≤ maxNorm (kcmTorque J F z))
    (hτ_bound : ∀ z ∈ Nbh, ‖kcmTorque J F z‖ ≤ lam)
    (hτ_lip : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh, ‖kcmTorque J F z₁ - kcmTorque J F z₂‖ ≤ lam' * ‖z₁ - z₂‖)
    (hk : k ≤ Nat.floor (tStar / h)) (hiter_mem : ∀ j < k, kcmIter J F h θ₀ j ∈ Nbh) :
    ‖θ (h * k) - kcmIter J F h θ₀ k‖ ≤
      (1 + lam) / 2 * (Real.exp (tStar * ((1 + lam) * lam')) - 1) * h := by
  simpa using prop_trajRel_torque_lower_bound htStar hh zero_lt_one hlam' hθ₀ hθ_mem hθ_ode
    hτ_low hτ_bound hτ_lip hk hiter_mem
end RepairedTrajectoryRelation

/-! ### Genuine conformation-space counterexamples (`N = 2`) -/

section Counterexamples

private noncomputable def vec4 (a b c d : ℝ) : Conformation 2 := WithLp.toLp 2 ![a, b, c, d]
private def embedJacobian2 : Conformation 2 → Matrix (Fin (6 * 2)) (Fin (2 * 2)) ℝ :=
  fun _ i j ↦ if i.val = j.val then 1 else 0
private noncomputable def liftTorque2 (τ : Conformation 2 → Conformation 2) :
    Conformation 2 → GeneralizedForce 2 :=
  fun θ ↦ WithLp.toLp 2 fun i : Fin (6 * 2) ↦ if hi : i.val < 2 * 2 then τ θ ⟨i.val, hi⟩ else 0

private lemma kcmTorque_embedJacobian2 (τ : Conformation 2 → Conformation 2)
    (θ : Conformation 2) : kcmTorque embedJacobian2 (liftTorque2 τ) θ = τ θ := by
  rw [kcmTorque_def]; ext j
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    embedJacobian2, liftTorque2]
  rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
  · simp [j.isLt]
  · intro i _ hne; simp [show i.val ≠ j.val from fun heq ↦ hne (Fin.ext heq)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma vec4_zero : vec4 0 0 0 0 = 0 := by ext i; fin_cases i <;> simp [vec4]
private lemma vec4_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    vec4 a₁ b₁ c₁ d₁ + vec4 a₂ b₂ c₂ d₂ = vec4 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i; fin_cases i <;> simp [vec4]
private lemma vec4_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    vec4 a₁ b₁ c₁ d₁ - vec4 a₂ b₂ c₂ d₂ = vec4 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i; fin_cases i <;> simp [vec4]
private lemma vec4_smul (r a b c d : ℝ) :
    r • vec4 a b c d = vec4 (r * a) (r * b) (r * c) (r * d) := by
  ext i; fin_cases i <;> simp [vec4]
private lemma norm_sq_vec4 (a b c d : ℝ) :
    ‖vec4 a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_four]; simp [vec4, Real.norm_eq_abs, sq_abs]
private lemma norm_vec4_eq_of_nonneg {a b c d r : ℝ} (hr : 0 ≤ r)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = r ^ 2) : ‖vec4 a b c d‖ = r := by
  nlinarith [norm_nonneg (vec4 a b c d), norm_sq_vec4 a b c d]
private lemma norm_vec4_le_of_nonneg {a b c d r : ℝ} (hr : 0 ≤ r)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ r ^ 2) : ‖vec4 a b c d‖ ≤ r := by
  nlinarith [norm_nonneg (vec4 a b c d), norm_sq_vec4 a b c d]
private lemma norm_vec4_lt_of_pos {a b c d r : ℝ} (hr : 0 < r)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 < r ^ 2) : ‖vec4 a b c d‖ < r := by
  nlinarith [norm_nonneg (vec4 a b c d), norm_sq_vec4 a b c d]
private lemma maxNorm_vec4_first {a b : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ a) :
    maxNorm (vec4 a b 0 0) = a := by
  apply le_antisymm
  · rw [maxNorm_le_iff ha]; intro i; fin_cases i <;> simp [vec4, abs_of_nonneg ha, hb, ha]
  · simpa [vec4, abs_of_nonneg ha] using abs_apply_le_maxNorm (vec4 a b 0 0) 0
private lemma hasDerivAt_vec4 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vec4 (f s) (g s) 0 0) (vec4 f' g' 0 0) t := by
  have hfun : (fun s ↦ vec4 (f s) (g s) 0 0) =
      fun s ↦ f s • vec4 1 0 0 0 + g s • vec4 0 1 0 0 := by ext s i; fin_cases i <;> simp [vec4]
  have hval : f' • vec4 1 0 0 0 + g' • vec4 0 1 0 0 = vec4 f' g' 0 0 := by
    ext i; fin_cases i <;> simp [vec4]
  rw [hfun, ← hval]; exact (hf.smul_const _).add (hg.smul_const _)
/-- Genuine two-peptide-link (`N = 2`) counterexample showing that boundedness and Lipschitz
continuity of `kcmTorque J F` on an open convex ball `Nbh` — even when `kcmTorque` is nonzero
along `θ` and all discrete KCM iterates remain in `Nbh` — do not imply the unnormalized bound
`(1 + lam) / 2 * (exp (tStar * lam') - 1) * h` when `maxNorm (kcmTorque J F θ)` is small. -/
theorem prop_trajRel_small_torque_counterexample :
    ∃ (J : Conformation 2 → Matrix (Fin (6 * 2)) (Fin (2 * 2)) ℝ)
      (F : Conformation 2 → GeneralizedForce 2) (θ₀ : Conformation 2)
      (Nbh : Set (Conformation 2)) (tStar h lam lam' : ℝ) (θ : ℝ → Conformation 2),
      θ₀ ∈ Nbh ∧ IsOpen Nbh ∧ 0 < tStar ∧ 0 < h ∧ 0 < lam ∧ 0 < lam' ∧
      (∀ z ∈ Nbh, ‖kcmTorque J F z‖ ≤ lam) ∧
      (∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh, ‖kcmTorque J F z₁ - kcmTorque J F z₂‖ ≤ lam' * ‖z₁ - z₂‖) ∧
      θ 0 = θ₀ ∧ (∀ t ∈ Set.Icc 0 tStar, θ t ∈ Nbh) ∧
      (∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0) ∧
      (∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
        (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t) ∧
      (∀ k ≤ Nat.floor (tStar / h), kcmIter J F h θ₀ k ∈ Nbh) ∧ 1 ≤ Nat.floor (tStar / h) ∧
      (1 + lam) / 2 * (Real.exp (tStar * lam') - 1) * h <
        ‖θ (h * (1 : ℕ)) - kcmIter J F h θ₀ 1‖ := by
  let τ : Conformation 2 → Conformation 2 := fun z ↦ vec4 (1 / 10) (z 0) 0 0
  let J := embedJacobian2; let F := liftTorque2 τ
  let θ : ℝ → Conformation 2 := fun t ↦ vec4 t (5 * t ^ 2) 0 0
  have hτ : ∀ z, kcmTorque J F z = vec4 (1 / 10) (z 0) 0 0 := kcmTorque_embedJacobian2 τ
  have hfloor : Nat.floor ((1 / 10 : ℝ) / (1 / 10)) = 1 := by norm_num
  have hiter1 : kcmIter J F (1 / 10) 0 1 = vec4 (1 / 10) 0 0 0 := by
    rw [kcmIter_succ, kcmIter_zero, kcmStep_def, hτ, zero_add]
    have hm0 : maxNorm (vec4 (1 / 10) ((0 : Conformation 2) 0) 0 0) = 1 / 10 :=
      maxNorm_vec4_first (by norm_num) (by simp)
    rw [hm0, div_self (by norm_num : (1 / 10 : ℝ) ≠ 0), one_smul]
    ext i; fin_cases i <;> simp [vec4]
  have hτ_ne : ∀ t, kcmTorque J F (θ t) ≠ 0 := fun t hzero ↦ by
    rw [hτ] at hzero
    have h0 : (vec4 (1 / 10) (θ t 0) 0 0) 0 = 0 := by rw [hzero]; simp
    simp [vec4] at h0
  refine ⟨J, F, 0, Metric.ball 0 2, 1 / 10, 1 / 10, 3, 1, θ, Metric.mem_ball_self (by norm_num),
    Metric.isOpen_ball, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, by simpa [θ] using vec4_zero, ?_, fun t _ ↦ hτ_ne t, ?_, ?_, by omega, ?_⟩
  · intro z hz
    have hz0 : |z 0| < 2 := lt_of_le_of_lt ((abs_apply_le_maxNorm z 0).trans (maxNorm_le_norm z))
      (by simpa using hz)
    have hsq : (z 0) ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
    rw [hτ]; exact norm_vec4_le_of_nonneg (by norm_num) (by linarith)
  · intro z₁ _ z₂ _; rw [hτ, hτ, vec4_sub, sub_self, one_mul]
    have hc : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
      simpa using (abs_apply_le_maxNorm (z₁ - z₂) 0).trans (maxNorm_le_norm (z₁ - z₂))
    have hsq : (z₁ 0 - z₂ 0) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    exact norm_vec4_le_of_nonneg (norm_nonneg _) (by linarith)
  · intro t ht; rw [Metric.mem_ball, dist_zero_right]
    exact norm_vec4_lt_of_pos (by norm_num)
      (by nlinarith [sq_nonneg t, show t ^ 2 ≤ 1 / 100 by nlinarith [ht.1, ht.2]])
  · intro t ht; rw [kcmControlAffineRHS_kcmFeedback J F (hτ_ne t), kcmRefField_def, hτ]
    have h0 : θ t 0 = t := by simp [vec4, θ]
    have hm : maxNorm (vec4 (1 / 10) (θ t 0) 0 0) = 1 / 10 := by
      rw [h0]; exact maxNorm_vec4_first (by norm_num) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    rw [show (maxNorm (vec4 (1 / 10) (θ t 0) 0 0))⁻¹ • vec4 (1 / 10) (θ t 0) 0 0 =
      vec4 1 (10 * t) 0 0 by rw [hm, h0, vec4_smul]; congr 1 <;> ring]
    have hd2 : HasDerivAt (fun s : ℝ ↦ 5 * s ^ 2) (10 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul 5 using 1; ring
    exact (hasDerivAt_vec4 (hasDerivAt_id t) hd2).hasDerivWithinAt
  · intro k hk; rw [hfloor] at hk; interval_cases k
    · simp
    · rw [hiter1, Metric.mem_ball, dist_zero_right]
      exact norm_vec4_lt_of_pos (by norm_num) (by norm_num)
  · rw [hiter1]
    have hd : θ ((1 / 10 : ℝ) * (1 : ℕ)) - vec4 (1 / 10) 0 0 0 = vec4 0 (1 / 20) 0 0 := by
      dsimp [θ]; rw [vec4_sub]; congr 1 <;> norm_num
    rw [show ‖θ ((1 / 10 : ℝ) * (1 : ℕ)) - vec4 (1 / 10) 0 0 0‖ = 1 / 20 by
      rw [hd]; exact norm_vec4_eq_of_nonneg (by norm_num) (by norm_num), mul_one]
    nlinarith [Real.add_one_le_exp (-1 / 10), Real.exp_pos (1 / 10),
      show Real.exp (-1 / 10) * Real.exp (1 / 10) = 1 by rw [← Real.exp_add]; norm_num]
/-- Genuine two-peptide-link (`N = 2`) counterexample showing that even when
`1 ≤ maxNorm (kcmTorque J F z)` holds throughout `Nbh` (so both `kcmTorque J F` and `kcmRefField`
are bounded by `lam` and `lam'`-Lipschitz on `Nbh`), `θ([0, tStar]) ⊆ Nbh` does not prevent an
Euler step from exiting a non-tube open neighborhood `Nbh` (`kcmIter J F h θ₀ 1 ∉ Nbh`) and
violating the global `O(h)` bound at step `k = 2`. -/
theorem prop_trajRel_iterate_escape_counterexample :
    ∃ (J : Conformation 2 → Matrix (Fin (6 * 2)) (Fin (2 * 2)) ℝ)
      (F : Conformation 2 → GeneralizedForce 2) (θ₀ : Conformation 2)
      (Nbh : Set (Conformation 2)) (tStar h lam lam' : ℝ) (θ : ℝ → Conformation 2),
      θ₀ ∈ Nbh ∧ IsOpen Nbh ∧ 0 < tStar ∧ 0 < h ∧ 0 < lam ∧ 0 < lam' ∧
      (∀ z ∈ Nbh, 1 ≤ maxNorm (kcmTorque J F z)) ∧
      (∀ z ∈ Nbh, ‖kcmTorque J F z‖ ≤ lam ∧ ‖kcmRefField J F z‖ ≤ lam) ∧
      (∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh,
        ‖kcmTorque J F z₁ - kcmTorque J F z₂‖ ≤ lam' * ‖z₁ - z₂‖ ∧
          ‖kcmRefField J F z₁ - kcmRefField J F z₂‖ ≤ lam' * ‖z₁ - z₂‖) ∧
      θ 0 = θ₀ ∧ (∀ t ∈ Set.Icc 0 tStar, θ t ∈ Nbh) ∧
      (∀ t ∈ Set.Icc 0 tStar, kcmTorque J F (θ t) ≠ 0) ∧
      (∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt θ
        (kcmControlAffineRHS J F (θ t) (kcmFeedback J F (θ t))) (Set.Icc 0 tStar) t) ∧
      kcmIter J F h θ₀ 1 ∉ Nbh ∧ 2 ≤ Nat.floor (tStar / h) ∧
      (1 + lam) / 2 * (Real.exp (tStar * lam') - 1) * h <
        ‖θ (h * (2 : ℕ)) - kcmIter J F h θ₀ 2‖ := by
  classical
  let p₁ : Conformation 2 := vec4 (1 / 20) 0 0 0
  let Nbh : Set (Conformation 2) := Metric.ball 0 (1 / 2) \ Metric.closedBall p₁ (1 / 1000)
  let τ : Conformation 2 → Conformation 2 :=
    fun z ↦ if z ∈ Nbh then vec4 1 (2 * z 0) 0 0 else vec4 (-1) 0 0 0
  let J := embedJacobian2; let F := liftTorque2 τ
  let θ : ℝ → Conformation 2 := fun t ↦ vec4 t (t ^ 2) 0 0
  have hτ : ∀ z, kcmTorque J F z = τ z := kcmTorque_embedJacobian2 τ
  have hz0_lt : ∀ z ∈ Nbh, |z 0| < 1 / 2 := fun z hz ↦
    lt_of_le_of_lt ((abs_apply_le_maxNorm z 0).trans (maxNorm_le_norm z)) (by simpa using hz.1)
  have hmax_on : ∀ z ∈ Nbh, maxNorm (kcmTorque J F z) = 1 := fun z hz ↦ by
    have h2 : |2 * z 0| ≤ 1 := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith [hz0_lt z hz]
    rw [hτ]; simp only [τ, hz, ↓reduceIte]; exact maxNorm_vec4_first zero_le_one h2
  have href_eq : ∀ z ∈ Nbh, kcmRefField J F z = kcmTorque J F z := fun z hz ↦ by
    rw [kcmRefField_def, hmax_on z hz, inv_one, one_smul]
  have h0_mem : (0 : Conformation 2) ∈ Nbh := by
    refine ⟨Metric.mem_ball_self (by norm_num), fun hcl ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hcl
    linarith [norm_vec4_eq_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num :
      (1 / 20 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 / 20) ^ 2)]
  have hθ_mem : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10), θ t ∈ Nbh := fun t ht ↦ by
    refine ⟨?_, fun hcl ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact norm_vec4_lt_of_pos (by norm_num)
        (by nlinarith [sq_nonneg t, show t ^ 2 ≤ 1 / 100 by nlinarith [ht.1, ht.2]])
    · rw [Metric.mem_closedBall, dist_eq_norm] at hcl
      have hsq : ‖θ t - p₁‖ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcl 2
      rw [show ‖θ t - p₁‖ ^ 2 = (t - 1 / 20) ^ 2 + t ^ 4 by
        dsimp [θ, p₁]; rw [vec4_sub, norm_sq_vec4]; ring] at hsq
      rcases le_or_gt t (1 / 25) with hlow | hhigh
      · nlinarith [sq_nonneg (t ^ 2)]
      · nlinarith [sq_nonneg (t - 1 / 20), show (1 / 25 : ℝ) ^ 2 < t ^ 2 by nlinarith [ht.1]]
  have hiter1 : kcmIter J F (1 / 20) 0 1 = p₁ := by
    rw [kcmIter_succ, kcmIter_zero, kcmStep_def, hmax_on 0 h0_mem, div_one, hτ, zero_add]
    simp only [τ, h0_mem, ↓reduceIte, p₁, vec4_smul]; congr 1 <;> norm_num
  have hp1_not_mem : p₁ ∉ Nbh := fun hp ↦ hp.2 (Metric.mem_closedBall_self (by norm_num))
  have hiter2 : kcmIter J F (1 / 20) 0 2 = 0 := by
    rw [kcmIter_succ J F (1 / 20) 0 1, hiter1, kcmStep_def, hτ]
    simp only [τ, hp1_not_mem, ↓reduceIte]
    have hm1 : maxNorm (vec4 (-1) 0 0 0) = 1 := by
      have hneg : vec4 (-1) 0 0 0 = -vec4 1 0 0 0 := by ext i; fin_cases i <;> simp [vec4]
      rw [hneg, maxNorm_neg]; exact maxNorm_vec4_first zero_le_one (by simp)
    rw [hm1, div_one]; dsimp [p₁]; rw [vec4_smul, vec4_add]
    convert vec4_zero using 2 <;> norm_num
  refine ⟨J, F, 0, Nbh, 1 / 10, 1 / 20, 2, 2, θ, h0_mem,
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall, by norm_num, by norm_num, by norm_num,
    by norm_num, fun z hz ↦ by rw [hmax_on z hz], ?_, ?_, by simpa [θ] using vec4_zero, hθ_mem,
    fun t ht ↦ maxNorm_pos_iff.mp (by rw [hmax_on _ (hθ_mem t ht)]; exact zero_lt_one),
    ?_, by rw [hiter1]; exact hp1_not_mem, by norm_num, ?_⟩
  · intro z hz
    have hsq : (z 0) ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [hz0_lt z hz, abs_nonneg (z 0)]
    have hbnd : ‖kcmTorque J F z‖ ≤ 2 := by
      rw [hτ]; simp only [τ, hz, ↓reduceIte]
      exact norm_vec4_le_of_nonneg (by norm_num) (by linarith)
    exact ⟨hbnd, by rw [href_eq z hz]; exact hbnd⟩
  · intro z₁ hz₁ z₂ hz₂
    have hlip : ‖kcmTorque J F z₁ - kcmTorque J F z₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
      rw [hτ, hτ]; simp only [τ, hz₁, hz₂, ↓reduceIte, vec4_sub, sub_self]
      have hc : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
        simpa using (abs_apply_le_maxNorm (z₁ - z₂) 0).trans (maxNorm_le_norm (z₁ - z₂))
      have hsq : (z₁ 0 - z₂ 0) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      exact norm_vec4_le_of_nonneg (by positivity) (by linarith)
    exact ⟨hlip, by rw [href_eq z₁ hz₁, href_eq z₂ hz₂]; exact hlip⟩
  · intro t ht; have hmem := hθ_mem t ht
    have hne : kcmTorque J F (θ t) ≠ 0 :=
      maxNorm_pos_iff.mp (by rw [hmax_on (θ t) hmem]; exact zero_lt_one)
    rw [kcmControlAffineRHS_kcmFeedback J F hne, href_eq (θ t) hmem, hτ]
    simp only [τ, hmem, ↓reduceIte, show θ t 0 = t by simp [vec4, θ]]
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (hasDerivAt_vec4 (hasDerivAt_id t) hd2).hasDerivWithinAt
  · rw [hiter2, sub_zero]
    have hlow_lhs : (1 / 10 : ℝ) ≤ ‖θ ((1 / 20 : ℝ) * (2 : ℕ))‖ := by
      have hc := (abs_apply_le_maxNorm (θ ((1 / 20 : ℝ) * (2 : ℕ))) 0).trans
        (maxNorm_le_norm (θ ((1 / 20 : ℝ) * (2 : ℕ))))
      have h0 : |θ ((1 / 20 : ℝ) * (2 : ℕ)) 0| = 1 / 10 := by simp [θ, vec4]; norm_num
      linarith
    have hexp_prod : Real.exp (-1 / 5) * Real.exp (1 / 5) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_le : Real.exp ((1 / 10 : ℝ) * 2) ≤ 5 / 4 := by
      rw [show (1 / 10 : ℝ) * 2 = 1 / 5 by norm_num]
      nlinarith [Real.add_one_le_exp (-1 / 5), Real.exp_pos (1 / 5), hexp_prod]
    nlinarith
end Counterexamples

end Papers.arxiv_2104_13147
