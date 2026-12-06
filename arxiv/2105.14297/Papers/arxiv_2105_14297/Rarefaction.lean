module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Krunić, Marko Nedeljkov, "Shadow wave
   solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit",
   arXiv:2105.14297 (v1), https://arxiv.org/abs/2105.14297. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14297.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Admissible Interface States and Centered Rarefaction Waves

This module develops, under standard Lean axioms, the admissible interface state selection and
centered backward/forward rarefaction wave theory for the scalar two-flux conservation law
$$\partial_t u + \partial_x\bigl(H(x) f_r(u) + (1 - H(x)) f_l(u)\bigr) = 0$$
on positive-time spacetime $\mathbb{R} \times (0, \infty)$.

We formalize the effective interface states $(u_0, u_1) = (\max(u_l, \theta_l), \max(u_r,
\theta_r))$, prove their uniqueness under overcompressibility and classical left/right wave
admissibility, construct centered backward and forward rarefaction waves
$\overleftarrow{R}(u_l, \theta_l)$ and $\overrightarrow{R}(\theta_r, u_r)$ under $C^1$ regularity
without $C^2$ hypotheses via a Legendre-type derivative identity, and establish exact zero
weak-form PDE / interaction integrals on $\{x < 0, t > 0\}$ and $\{x > 0, t > 0\}$.

## Main declarations

* `Papers.arxiv_2105_14297.effectiveLeftState`,
  `Papers.arxiv_2105_14297.effectiveRightState`,
  `Papers.arxiv_2105_14297.isOvercompressive_effectiveStates`,
  `Papers.arxiv_2105_14297.IsLeftWaveAdmissible`,
  `Papers.arxiv_2105_14297.IsRightWaveAdmissible`,
  `Papers.arxiv_2105_14297.IsLeftShockAdmissible`,
  `Papers.arxiv_2105_14297.IsRightShockAdmissible`,
  `Papers.arxiv_2105_14297.left_rh_speed_pos_of_ge_convexFluxMin`,
  `Papers.arxiv_2105_14297.right_rh_speed_neg_of_ge_concaveFluxMax`,
  `Papers.arxiv_2105_14297.unique_admissible_intermediate_states_iff`: effective interface state
  selection, Rankine--Hugoniot shock-speed impossibility, and sharp uniqueness of $(u_0, u_1)$.
* `Papers.arxiv_2105_14297.backwardRarefaction`,
  `Papers.arxiv_2105_14297.forwardRarefaction`,
  `Papers.arxiv_2105_14297.continuous_backwardRarefaction`,
  `Papers.arxiv_2105_14297.hasDerivAt_legendre_backwardRarefaction`,
  `Papers.arxiv_2105_14297.integral_backwardRarefaction_weak_eq_zero`,
  `Papers.arxiv_2105_14297.continuous_forwardRarefaction`,
  `Papers.arxiv_2105_14297.hasDerivAt_legendre_forwardRarefaction`,
  `Papers.arxiv_2105_14297.integral_forwardRarefaction_weak_eq_zero`: centered rarefaction fans,
  $C^1$ Legendre derivative identities, and weak-form PDE / zero-interaction identities.

## Source correspondence

Source file: `KrunicNedeljkovShadowWaves.tex` (`arXiv:2105.14297v1`):
* Section 1 lines 251--264 (``) and Section 2.2 (``, lines 658--737).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2105_14297

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
/-! ### 1. Effective Interface States and Unique Admissible Wave Selection -/

/-- Effective left interface state $u_0 = \max(u_l, \theta_l)$ connecting left Riemann datum $u_l$
to the stationary shadow wave at $x = 0$. -/
@[expose] def effectiveLeftState (fₗ : ℝ → ℝ) (uₗ : ℝ) : ℝ :=
  max uₗ (convexFluxMin fₗ)

/-- Unfolding identity for `effectiveLeftState`. -/
theorem effectiveLeftState_def (fₗ : ℝ → ℝ) (uₗ : ℝ) :
    effectiveLeftState fₗ uₗ = max uₗ (convexFluxMin fₗ) := by rfl

/-- When $\theta_l \le u_l$, `effectiveLeftState fₗ uₗ` evaluates to $u_l$. -/
@[simp, grind =]
theorem effectiveLeftState_of_ge {fₗ : ℝ → ℝ} {uₗ : ℝ} (h : convexFluxMin fₗ ≤ uₗ) :
    effectiveLeftState fₗ uₗ = uₗ :=
  max_eq_left h

/-- When $u_l < \theta_l$, `effectiveLeftState fₗ uₗ` evaluates to $\theta_l$. -/
@[simp, grind =]
theorem effectiveLeftState_of_lt {fₗ : ℝ → ℝ} {uₗ : ℝ} (h : uₗ < convexFluxMin fₗ) :
    effectiveLeftState fₗ uₗ = convexFluxMin fₗ :=
  max_eq_right h.le

/-- When $u_l \le \theta_l$, `effectiveLeftState fₗ uₗ` evaluates to $\theta_l$. -/
theorem effectiveLeftState_of_le {fₗ : ℝ → ℝ} {uₗ : ℝ} (h : uₗ ≤ convexFluxMin fₗ) :
    effectiveLeftState fₗ uₗ = convexFluxMin fₗ :=
  max_eq_right h

/-- Lower bound $u_l \le \mathrm{effectiveLeftState}(f_l, u_l)$. -/
theorem le_effectiveLeftState (fₗ : ℝ → ℝ) (uₗ : ℝ) : uₗ ≤ effectiveLeftState fₗ uₗ :=
  le_max_left _ _

/-- Lower bound $\theta_l \le \mathrm{effectiveLeftState}(f_l, u_l)$. -/
theorem convexFluxMin_le_effectiveLeftState (fₗ : ℝ → ℝ) (uₗ : ℝ) :
    convexFluxMin fₗ ≤ effectiveLeftState fₗ uₗ :=
  le_max_right _ _

/-- Effective right interface state $u_1 = \max(u_r, \theta_r)$ connecting the stationary shadow
wave at $x = 0$ to right Riemann datum $u_r$. -/
@[expose] def effectiveRightState (fᵣ : ℝ → ℝ) (uᵣ : ℝ) : ℝ :=
  max uᵣ (concaveFluxMax fᵣ)

/-- Unfolding identity for `effectiveRightState`. -/
theorem effectiveRightState_def (fᵣ : ℝ → ℝ) (uᵣ : ℝ) :
    effectiveRightState fᵣ uᵣ = max uᵣ (concaveFluxMax fᵣ) := by rfl

/-- When $\theta_r \le u_r$, `effectiveRightState fᵣ uᵣ` evaluates to $u_r$. -/
@[simp, grind =]
theorem effectiveRightState_of_ge {fᵣ : ℝ → ℝ} {uᵣ : ℝ} (h : concaveFluxMax fᵣ ≤ uᵣ) :
    effectiveRightState fᵣ uᵣ = uᵣ :=
  max_eq_left h

/-- When $u_r < \theta_r$, `effectiveRightState fᵣ uᵣ` evaluates to $\theta_r$. -/
@[simp, grind =]
theorem effectiveRightState_of_lt {fᵣ : ℝ → ℝ} {uᵣ : ℝ} (h : uᵣ < concaveFluxMax fᵣ) :
    effectiveRightState fᵣ uᵣ = concaveFluxMax fᵣ :=
  max_eq_right h.le

/-- When $u_r \le \theta_r$, `effectiveRightState fᵣ uᵣ` evaluates to $\theta_r$. -/
theorem effectiveRightState_of_le {fᵣ : ℝ → ℝ} {uᵣ : ℝ} (h : uᵣ ≤ concaveFluxMax fᵣ) :
    effectiveRightState fᵣ uᵣ = concaveFluxMax fᵣ :=
  max_eq_right h

/-- Lower bound $u_r \le \mathrm{effectiveRightState}(f_r, u_r)$. -/
theorem le_effectiveRightState (fᵣ : ℝ → ℝ) (uᵣ : ℝ) : uᵣ ≤ effectiveRightState fᵣ uᵣ :=
  le_max_left _ _

/-- Lower bound $\theta_r \le \mathrm{effectiveRightState}(f_r, u_r)$. -/
theorem concaveFluxMax_le_effectiveRightState (fᵣ : ℝ → ℝ) (uᵣ : ℝ) :
    concaveFluxMax fᵣ ≤ effectiveRightState fᵣ uᵣ :=
  le_max_right _ _

/-- Evaluation of `(effectiveLeftState, effectiveRightState)` when $\theta_l \le u_l$ and
$\theta_r \le u_r$. -/
theorem effectiveStates_subcase_i {fₗ fᵣ : ℝ → ℝ} {uₗ uᵣ : ℝ}
    (hl : convexFluxMin fₗ ≤ uₗ) (hr : concaveFluxMax fᵣ ≤ uᵣ) :
    (effectiveLeftState fₗ uₗ, effectiveRightState fᵣ uᵣ) = (uₗ, uᵣ) := by
  simp [hl, hr]

/-- Evaluation of `(effectiveLeftState, effectiveRightState)` when $\theta_l \le u_l$ and
$u_r < \theta_r$. -/
theorem effectiveStates_subcase_ii {fₗ fᵣ : ℝ → ℝ} {uₗ uᵣ : ℝ}
    (hl : convexFluxMin fₗ ≤ uₗ) (hr : uᵣ < concaveFluxMax fᵣ) :
    (effectiveLeftState fₗ uₗ, effectiveRightState fᵣ uᵣ) = (uₗ, concaveFluxMax fᵣ) := by
  simp [hl, hr]

/-- Evaluation of `(effectiveLeftState, effectiveRightState)` when $u_l < \theta_l$ and
$\theta_r \le u_r$. -/
theorem effectiveStates_subcase_iii {fₗ fᵣ : ℝ → ℝ} {uₗ uᵣ : ℝ}
    (hl : uₗ < convexFluxMin fₗ) (hr : concaveFluxMax fᵣ ≤ uᵣ) :
    (effectiveLeftState fₗ uₗ, effectiveRightState fᵣ uᵣ) = (convexFluxMin fₗ, uᵣ) := by
  simp [hl, hr]

/-- Evaluation of `(effectiveLeftState, effectiveRightState)` when $u_l < \theta_l$ and
$u_r < \theta_r$. -/
theorem effectiveStates_subcase_iv {fₗ fᵣ : ℝ → ℝ} {uₗ uᵣ : ℝ}
    (hl : uₗ < convexFluxMin fₗ) (hr : uᵣ < concaveFluxMax fᵣ) :
    (effectiveLeftState fₗ uₗ, effectiveRightState fᵣ uᵣ) =
      (convexFluxMin fₗ, concaveFluxMax fᵣ) := by
  simp [hl, hr]

/-- For any convex-type left flux $f_l$, concave-type right flux $f_r$, and arbitrary Riemann data
$(u_l, u_r) \in \mathbb{R}^2$, the effective state pair `(effectiveLeftState fₗ uₗ,
effectiveRightState fᵣ uᵣ)` satisfies `IsOvercompressive`. -/
theorem isOvercompressive_effectiveStates {fₗ fᵣ : ℝ → ℝ}
    (hl : IsConvexTypeFlux fₗ) (hr : IsConcaveTypeFlux fᵣ) (uₗ uᵣ : ℝ) :
    IsOvercompressive fₗ fᵣ (effectiveLeftState fₗ uₗ) (effectiveRightState fᵣ uᵣ) :=
  isOvercompressive_of_ge_extrema hl hr
    (convexFluxMin_le_effectiveLeftState fₗ uₗ)
    (concaveFluxMax_le_effectiveRightState fᵣ uᵣ)

/-- Classical left-wave admissibility connecting $u_l$ on the left to $u_0$ on the right in
$\{x < 0\}$: either a trivial constant connection $u_0 = u_l$ or a non-positive-speed backward
rarefaction connection $u_l < u_0$ with $f_l'(u_l) \le f_l'(u_0) \le 0$. -/
def IsLeftWaveAdmissible (fₗ : ℝ → ℝ) (uₗ u₀ : ℝ) : Prop :=
  u₀ = uₗ ∨ (uₗ < u₀ ∧ deriv fₗ uₗ ≤ deriv fₗ u₀ ∧ deriv fₗ u₀ ≤ 0)

/-- Unfolding identity for `IsLeftWaveAdmissible`. -/
theorem isLeftWaveAdmissible_def (fₗ : ℝ → ℝ) (uₗ u₀ : ℝ) :
    IsLeftWaveAdmissible fₗ uₗ u₀ =
      (u₀ = uₗ ∨ (uₗ < u₀ ∧ deriv fₗ uₗ ≤ deriv fₗ u₀ ∧ deriv fₗ u₀ ≤ 0)) := by rfl

/-- Equivalence characterization of `IsLeftWaveAdmissible`. -/
@[simp, grind =]
theorem isLeftWaveAdmissible_iff {fₗ : ℝ → ℝ} {uₗ u₀ : ℝ} :
    IsLeftWaveAdmissible fₗ uₗ u₀ ↔
      u₀ = uₗ ∨ (uₗ < u₀ ∧ deriv fₗ uₗ ≤ deriv fₗ u₀ ∧ deriv fₗ u₀ ≤ 0) := Iff.rfl

/-- Classical right-wave admissibility connecting $u_1$ on the left to $u_r$ on the right in
$\{x > 0\}$: either a trivial constant connection $u_1 = u_r$ or a non-negative-speed forward
rarefaction connection $u_r < u_1$ with $0 \le f_r'(u_1) \le f_r'(u_r)$. -/
def IsRightWaveAdmissible (fᵣ : ℝ → ℝ) (u₁ uᵣ : ℝ) : Prop :=
  u₁ = uᵣ ∨ (uᵣ < u₁ ∧ 0 ≤ deriv fᵣ u₁ ∧ deriv fᵣ u₁ ≤ deriv fᵣ uᵣ)

/-- Unfolding identity for `IsRightWaveAdmissible`. -/
theorem isRightWaveAdmissible_def (fᵣ : ℝ → ℝ) (u₁ uᵣ : ℝ) :
    IsRightWaveAdmissible fᵣ u₁ uᵣ =
      (u₁ = uᵣ ∨ (uᵣ < u₁ ∧ 0 ≤ deriv fᵣ u₁ ∧ deriv fᵣ u₁ ≤ deriv fᵣ uᵣ)) := by rfl

/-- Equivalence characterization of `IsRightWaveAdmissible`. -/
@[simp, grind =]
theorem isRightWaveAdmissible_iff {fᵣ : ℝ → ℝ} {u₁ uᵣ : ℝ} :
    IsRightWaveAdmissible fᵣ u₁ uᵣ ↔
      u₁ = uᵣ ∨ (uᵣ < u₁ ∧ 0 ≤ deriv fᵣ u₁ ∧ deriv fᵣ u₁ ≤ deriv fᵣ uᵣ) := Iff.rfl

/-- Rankine--Hugoniot shock-speed admissibility on $\{x < 0\}$: either $u_0 = u_l$ or a jump with
non-positive Rankine--Hugoniot propagation speed $(f_l(u_0) - f_l(u_l)) / (u_0 - u_l) \le 0$. -/
def IsLeftShockAdmissible (fₗ : ℝ → ℝ) (uₗ u₀ : ℝ) : Prop :=
  u₀ = uₗ ∨ (u₀ ≠ uₗ ∧ (fₗ u₀ - fₗ uₗ) / (u₀ - uₗ) ≤ 0)

/-- Unfolding identity for `IsLeftShockAdmissible`. -/
theorem isLeftShockAdmissible_def (fₗ : ℝ → ℝ) (uₗ u₀ : ℝ) :
    IsLeftShockAdmissible fₗ uₗ u₀ =
      (u₀ = uₗ ∨ (u₀ ≠ uₗ ∧ (fₗ u₀ - fₗ uₗ) / (u₀ - uₗ) ≤ 0)) := by rfl

/-- Equivalence characterization of `IsLeftShockAdmissible`. -/
@[simp, grind =]
theorem isLeftShockAdmissible_iff {fₗ : ℝ → ℝ} {uₗ u₀ : ℝ} :
    IsLeftShockAdmissible fₗ uₗ u₀ ↔
      u₀ = uₗ ∨ (u₀ ≠ uₗ ∧ (fₗ u₀ - fₗ uₗ) / (u₀ - uₗ) ≤ 0) := Iff.rfl

/-- Rankine--Hugoniot shock-speed admissibility on $\{x > 0\}$: either $u_1 = u_r$ or a jump with
non-negative Rankine--Hugoniot propagation speed $0 \le (f_r(u_r) - f_r(u_1)) / (u_r - u_1)$. -/
def IsRightShockAdmissible (fᵣ : ℝ → ℝ) (u₁ uᵣ : ℝ) : Prop :=
  u₁ = uᵣ ∨ (u₁ ≠ uᵣ ∧ 0 ≤ (fᵣ uᵣ - fᵣ u₁) / (uᵣ - u₁))

/-- Unfolding identity for `IsRightShockAdmissible`. -/
theorem isRightShockAdmissible_def (fᵣ : ℝ → ℝ) (u₁ uᵣ : ℝ) :
    IsRightShockAdmissible fᵣ u₁ uᵣ =
      (u₁ = uᵣ ∨ (u₁ ≠ uᵣ ∧ 0 ≤ (fᵣ uᵣ - fᵣ u₁) / (uᵣ - u₁))) := by rfl

/-- Equivalence characterization of `IsRightShockAdmissible`. -/
@[simp, grind =]
theorem isRightShockAdmissible_iff {fᵣ : ℝ → ℝ} {u₁ uᵣ : ℝ} :
    IsRightShockAdmissible fᵣ u₁ uᵣ ↔
      u₁ = uᵣ ∨ (u₁ ≠ uᵣ ∧ 0 ≤ (fᵣ uᵣ - fᵣ u₁) / (uᵣ - u₁)) := Iff.rfl

/-- Strict positivity of the Rankine--Hugoniot shock speed $(f_l(u_0) - f_l(u_l)) / (u_0 - u_l) > 0$
for any distinct states $u_l, u_0 \ge \theta_l$ of a convex-type flux $f_l$, ruling out
left-going shocks in $\{x < 0\}$. -/
theorem left_rh_speed_pos_of_ge_convexFluxMin {fₗ : ℝ → ℝ} (hl : IsConvexTypeFlux fₗ)
    {uₗ u₀ : ℝ} (huₗ : convexFluxMin fₗ ≤ uₗ) (hu₀ : convexFluxMin fₗ ≤ u₀) (hne : u₀ ≠ uₗ) :
    0 < (fₗ u₀ - fₗ uₗ) / (u₀ - uₗ) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnum : fₗ u₀ - fₗ uₗ < 0 := sub_neg.mpr (hl.strictMonoOn_Ici hu₀ huₗ hlt)
    exact div_pos_of_neg_of_neg hnum (sub_neg.mpr hlt)
  · have hnum : 0 < fₗ u₀ - fₗ uₗ := sub_pos.mpr (hl.strictMonoOn_Ici huₗ hu₀ hgt)
    exact div_pos hnum (sub_pos.mpr hgt)

/-- Strict negativity of the Rankine--Hugoniot shock speed $(f_r(u_r) - f_r(u_1)) / (u_r - u_1) < 0$
for any distinct states $u_r, u_1 \ge \theta_r$ of a concave-type flux $f_r$, ruling out
right-going shocks in $\{x > 0\}$. -/
theorem right_rh_speed_neg_of_ge_concaveFluxMax {fᵣ : ℝ → ℝ} (hr : IsConcaveTypeFlux fᵣ)
    {u₁ uᵣ : ℝ} (hu₁ : concaveFluxMax fᵣ ≤ u₁) (huᵣ : concaveFluxMax fᵣ ≤ uᵣ) (hne : u₁ ≠ uᵣ) :
    (fᵣ uᵣ - fᵣ u₁) / (uᵣ - u₁) < 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnum : fᵣ uᵣ - fᵣ u₁ < 0 := sub_neg.mpr (hr.strictAntiOn_Ici hu₁ huᵣ hlt)
    exact div_neg_of_neg_of_pos hnum (sub_pos.mpr hlt)
  · have hnum : 0 < fᵣ uᵣ - fᵣ u₁ := sub_pos.mpr (hr.strictAntiOn_Ici huᵣ hu₁ hgt)
    exact div_neg_of_pos_of_neg hnum (sub_neg.mpr hgt)

/-- When $\theta_l \le u_l$ and $\theta_l \le u_0$ for a convex-type flux $f_l$, non-positive
Rankine--Hugoniot shock speed forces $u_0 = u_l$. -/
theorem eq_of_isLeftShockAdmissible_of_ge {fₗ : ℝ → ℝ} (hl : IsConvexTypeFlux fₗ)
    {uₗ u₀ : ℝ} (huₗ : convexFluxMin fₗ ≤ uₗ) (hu₀ : convexFluxMin fₗ ≤ u₀)
    (hadm : IsLeftShockAdmissible fₗ uₗ u₀) : u₀ = uₗ := by
  rcases isLeftShockAdmissible_iff.mp hadm with rfl | ⟨hne, hle⟩
  · rfl
  · exact absurd (left_rh_speed_pos_of_ge_convexFluxMin hl huₗ hu₀ hne) (not_lt.mpr hle)

/-- When $\theta_r \le u_r$ and $\theta_r \le u_1$ for a concave-type flux $f_r$, non-negative
Rankine--Hugoniot shock speed forces $u_1 = u_r$. -/
theorem eq_of_isRightShockAdmissible_of_ge {fᵣ : ℝ → ℝ} (hr : IsConcaveTypeFlux fᵣ)
    {u₁ uᵣ : ℝ} (hu₁ : concaveFluxMax fᵣ ≤ u₁) (huᵣ : concaveFluxMax fᵣ ≤ uᵣ)
    (hadm : IsRightShockAdmissible fᵣ u₁ uᵣ) : u₁ = uᵣ := by
  rcases isRightShockAdmissible_iff.mp hadm with rfl | ⟨hne, hge⟩
  · rfl
  · exact absurd (right_rh_speed_neg_of_ge_concaveFluxMax hr hu₁ huᵣ hne) (not_lt.mpr hge)

/-- Sharp characterization of admissible left interface states: for a convex-type flux $f_l$ with
strict derivative signs away from $\theta_l$, $0 \le f_l'(u_0)$ and `IsLeftWaveAdmissible fₗ uₗ u₀`
hold if and only if $u_0 = \mathrm{effectiveLeftState}(f_l, u_l)$. -/
theorem isLeftWaveAdmissible_and_deriv_nonneg_iff {fₗ : ℝ → ℝ} (hl : IsConvexTypeFlux fₗ)
    (hl_neg : ∀ u < convexFluxMin fₗ, deriv fₗ u < 0)
    (hl_pos : ∀ u > convexFluxMin fₗ, 0 < deriv fₗ u) (uₗ u₀ : ℝ) :
    (0 ≤ deriv fₗ u₀ ∧ IsLeftWaveAdmissible fₗ uₗ u₀) ↔ u₀ = effectiveLeftState fₗ uₗ := by
  set θₗ := convexFluxMin fₗ
  constructor
  · rintro ⟨hderiv, hadm⟩
    have hθ_le : θₗ ≤ u₀ := by
      by_contra hlt; push Not at hlt; linarith [hl_neg u₀ hlt]
    rcases isLeftWaveAdmissible_iff.mp hadm with rfl | ⟨huₗ_lt, _, hle0⟩
    · exact (effectiveLeftState_of_ge hθ_le).symm
    · have hu₀_eq : u₀ = θₗ := by
        by_contra hne
        have hgt : θₗ < u₀ := lt_of_le_of_ne hθ_le (Ne.symm hne)
        linarith [hl_pos u₀ hgt]
      subst hu₀_eq
      exact (effectiveLeftState_of_lt huₗ_lt).symm
  · rintro rfl
    refine ⟨hl.deriv_nonneg_of_ge (convexFluxMin_le_effectiveLeftState fₗ uₗ), ?_⟩
    rw [isLeftWaveAdmissible_iff]
    rcases le_or_gt θₗ uₗ with hge | hlt
    · exact Or.inl (effectiveLeftState_of_ge hge)
    · rw [effectiveLeftState_of_lt hlt]
      refine Or.inr ⟨hlt, ?_, hl.deriv_convexFluxMin.le⟩
      rw [hl.deriv_convexFluxMin]
      exact (hl_neg uₗ hlt).le

/-- Sharp characterization of admissible right interface states: for a concave-type flux $f_r$ with
strict derivative signs away from $\theta_r$, $f_r'(u_1) \le 0$ and `IsRightWaveAdmissible fᵣ u₁ uᵣ`
hold if and only if $u_1 = \mathrm{effectiveRightState}(f_r, u_r)$. -/
theorem isRightWaveAdmissible_and_deriv_nonpos_iff {fᵣ : ℝ → ℝ} (hr : IsConcaveTypeFlux fᵣ)
    (hr_pos : ∀ u < concaveFluxMax fᵣ, 0 < deriv fᵣ u)
    (hr_neg : ∀ u > concaveFluxMax fᵣ, deriv fᵣ u < 0) (u₁ uᵣ : ℝ) :
    (deriv fᵣ u₁ ≤ 0 ∧ IsRightWaveAdmissible fᵣ u₁ uᵣ) ↔ u₁ = effectiveRightState fᵣ uᵣ := by
  set θᵣ := concaveFluxMax fᵣ
  constructor
  · rintro ⟨hderiv, hadm⟩
    have hθ_le : θᵣ ≤ u₁ := by
      by_contra hlt; push Not at hlt; linarith [hr_pos u₁ hlt]
    rcases isRightWaveAdmissible_iff.mp hadm with rfl | ⟨huᵣ_lt, hge0, _⟩
    · exact (effectiveRightState_of_ge hθ_le).symm
    · have hu₁_eq : u₁ = θᵣ := by
        by_contra hne
        have hgt : θᵣ < u₁ := lt_of_le_of_ne hθ_le (Ne.symm hne)
        linarith [hr_neg u₁ hgt]
      subst hu₁_eq
      exact (effectiveRightState_of_lt huᵣ_lt).symm
  · rintro rfl
    refine ⟨hr.deriv_nonpos_of_ge (concaveFluxMax_le_effectiveRightState fᵣ uᵣ), ?_⟩
    rw [isRightWaveAdmissible_iff]
    rcases le_or_gt θᵣ uᵣ with hge | hlt
    · exact Or.inl (effectiveRightState_of_ge hge)
    · rw [effectiveRightState_of_lt hlt]
      refine Or.inr ⟨hlt, hr.deriv_concaveFluxMax.ge, ?_⟩
      rw [hr.deriv_concaveFluxMax]
      exact (hr_pos uᵣ hlt).le

/-- Unique intermediate state selection theorem: for a convex-type left flux $f_l$ with strict
derivative signs away from $\theta_l$ and a concave-type right flux $f_r$ with strict derivative
signs away from $\theta_r$, a pair $(u_0, u_1)$ satisfies overcompressibility together with left
and right wave admissibility if and only if $(u_0, u_1) = (\max(u_l, \theta_l), \max(u_r,
\theta_r))$. -/
theorem unique_admissible_intermediate_states_iff {fₗ fᵣ : ℝ → ℝ}
    (hl : IsConvexTypeFlux fₗ)
    (hl_neg : ∀ u < convexFluxMin fₗ, deriv fₗ u < 0)
    (hl_pos : ∀ u > convexFluxMin fₗ, 0 < deriv fₗ u)
    (hr : IsConcaveTypeFlux fᵣ)
    (hr_pos : ∀ u < concaveFluxMax fᵣ, 0 < deriv fᵣ u)
    (hr_neg : ∀ u > concaveFluxMax fᵣ, deriv fᵣ u < 0)
    (uₗ uᵣ u₀ u₁ : ℝ) :
    (IsOvercompressive fₗ fᵣ u₀ u₁ ∧
      IsLeftWaveAdmissible fₗ uₗ u₀ ∧
      IsRightWaveAdmissible fᵣ u₁ uᵣ) ↔
      u₀ = effectiveLeftState fₗ uₗ ∧ u₁ = effectiveRightState fᵣ uᵣ := by
  rw [isOvercompressive_iff,
    ← isLeftWaveAdmissible_and_deriv_nonneg_iff hl hl_neg hl_pos uₗ u₀,
    ← isRightWaveAdmissible_and_deriv_nonpos_iff hr hr_pos hr_neg u₁ uᵣ]
  tauto

/-! ### 2. Centered Backward and Forward Rarefaction Waves -/

/-- Self-similar centered backward rarefaction profile $\overleftarrow{R}(u_l, \theta_l)(\xi)$
on $\{x < 0\}$ ($\xi = x / t$): constant $u_l$ when $\theta_l \le u_l$, and otherwise clamping the
inverse of $f_l'$ on $[u_l, \theta_l]$ to $[f_l'(u_l), 0]$. -/
def backwardRarefaction (fₗ : ℝ → ℝ) (uₗ θₗ ξ : ℝ) : ℝ :=
  if θₗ ≤ uₗ then uₗ
  else if ξ ≤ deriv fₗ uₗ then uₗ
  else if 0 ≤ ξ then θₗ
  else sInf {u ∈ Set.Icc uₗ θₗ | ξ ≤ deriv fₗ u}

/-- Unfolding identity for `backwardRarefaction`. -/
theorem backwardRarefaction_def (fₗ : ℝ → ℝ) (uₗ θₗ ξ : ℝ) :
    backwardRarefaction fₗ uₗ θₗ ξ =
      if θₗ ≤ uₗ then uₗ
      else if ξ ≤ deriv fₗ uₗ then uₗ
      else if 0 ≤ ξ then θₗ
      else sInf {u ∈ Set.Icc uₗ θₗ | ξ ≤ deriv fₗ u} := by rfl

/-- Self-similar centered forward rarefaction profile $\overrightarrow{R}(\theta_r, u_r)(\xi)$
on $\{x > 0\}$ ($\xi = x / t$): constant $u_r$ when $\theta_r \le u_r$, and otherwise clamping the
inverse of $f_r'$ on $[u_r, \theta_r]$ to $[0, f_r'(u_r)]$. -/
def forwardRarefaction (fᵣ : ℝ → ℝ) (θᵣ uᵣ ξ : ℝ) : ℝ :=
  if θᵣ ≤ uᵣ then uᵣ
  else if ξ ≤ 0 then θᵣ
  else if deriv fᵣ uᵣ ≤ ξ then uᵣ
  else sInf {u ∈ Set.Icc uᵣ θᵣ | deriv fᵣ u ≤ ξ}

/-- Unfolding identity for `forwardRarefaction`. -/
theorem forwardRarefaction_def (fᵣ : ℝ → ℝ) (θᵣ uᵣ ξ : ℝ) :
    forwardRarefaction fᵣ θᵣ uᵣ ξ =
      if θᵣ ≤ uᵣ then uᵣ
      else if ξ ≤ 0 then θᵣ
      else if deriv fᵣ uᵣ ≤ ξ then uᵣ
      else sInf {u ∈ Set.Icc uᵣ θᵣ | deriv fᵣ u ≤ ξ} := by rfl

/-- When $\theta_l \le u_l$, `backwardRarefaction fₗ uₗ θₗ` is identically equal to $u_l$. -/
@[simp, grind =]
theorem backwardRarefaction_of_ge {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ} (h : θₗ ≤ uₗ) (ξ : ℝ) :
    backwardRarefaction fₗ uₗ θₗ ξ = uₗ :=
  ite_eq_left h

/-- When $\theta_r \le u_r$, `forwardRarefaction fᵣ θᵣ uᵣ` is identically equal to $u_r$. -/
@[simp, grind =]
theorem forwardRarefaction_of_ge {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ} (h : θᵣ ≤ uᵣ) (ξ : ℝ) :
    forwardRarefaction fᵣ θᵣ uᵣ ξ = uᵣ :=
  ite_eq_left h

private lemma backwardRarefaction_exists_unique_of_lt {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ}
    (hf : ContDiff ℝ 1 fₗ) (hθ : deriv fₗ θₗ = 0) (hlt : uₗ < θₗ)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc uₗ θₗ)) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (deriv fₗ uₗ) 0) :
    backwardRarefaction fₗ uₗ θₗ ξ ∈ Set.Icc uₗ θₗ ∧
      deriv fₗ (backwardRarefaction fₗ uₗ θₗ ξ) = ξ := by
  have hd_cont : Continuous (deriv fₗ) := hf.continuous_deriv le_rfl
  have ha_lt_zero : deriv fₗ uₗ < 0 := by
    rw [← hθ]; exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  have hmem_ivt : ξ ∈ Set.Icc (deriv fₗ uₗ) (deriv fₗ θₗ) := by rwa [hθ]
  obtain ⟨u, hu_mem, hfu⟩ :=
    intermediate_value_Icc hlt.le hd_cont.continuousOn hmem_ivt
  have hnot_ge : ¬ θₗ ≤ uₗ := not_le.mpr hlt
  by_cases hξ_le : ξ ≤ deriv fₗ uₗ
  · have hξ_eq : ξ = deriv fₗ uₗ := le_antisymm hξ_le hξ.1
    rw [backwardRarefaction_def, ite_eq_right hnot_ge, ite_eq_left hξ_le]
    exact ⟨⟨le_rfl, hlt.le⟩, hξ_eq.symm⟩
  · by_cases h0_le : 0 ≤ ξ
    · have hξ_eq : ξ = 0 := le_antisymm hξ.2 h0_le
      rw [backwardRarefaction_def, ite_eq_right hnot_ge, ite_eq_right hξ_le, ite_eq_left h0_le]
      exact ⟨⟨hlt.le, le_rfl⟩, hθ.trans hξ_eq.symm⟩
    · rw [backwardRarefaction_def, ite_eq_right hnot_ge, ite_eq_right hξ_le, ite_eq_right h0_le]
      set S : Set ℝ := {v ∈ Set.Icc uₗ θₗ | ξ ≤ deriv fₗ v}
      have huS : u ∈ S := ⟨hu_mem, hfu.ge⟩
      have hbdd : BddBelow S := ⟨uₗ, fun _ hv ↦ hv.1.1⟩
      have h_eq : sInf S = u := by
        refine le_antisymm (csInf_le hbdd huS) (le_csInf ⟨u, huS⟩ fun v hv ↦ ?_)
        by_contra hv_lt; push Not at hv_lt
        linarith [hmono hv.1 hu_mem hv_lt, hv.2]
      rw [h_eq]
      exact ⟨hu_mem, hfu⟩

/-- Range containment `backwardRarefaction fₗ uₗ θₗ ξ ∈ [min uₗ θₗ, max uₗ θₗ]` for all $\xi$. -/
theorem backwardRarefaction_mem_Icc {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ}
    (hf : ContDiff ℝ 1 fₗ) (hθ : deriv fₗ θₗ = 0)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ θₗ) θₗ)) (ξ : ℝ) :
    backwardRarefaction fₗ uₗ θₗ ξ ∈ Set.Icc (min uₗ θₗ) (max uₗ θₗ) := by
  rcases le_or_gt θₗ uₗ with hge | hlt
  · rw [backwardRarefaction_of_ge hge, min_eq_right hge, max_eq_left hge]
    exact ⟨hge, le_rfl⟩
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    rw [min_eq_left hlt.le] at hmono
    by_cases h1 : ξ ≤ deriv fₗ uₗ
    · rw [backwardRarefaction_def, ite_eq_right (not_le.mpr hlt), ite_eq_left h1]
      exact ⟨le_rfl, hlt.le⟩
    · by_cases h2 : 0 ≤ ξ
      · rw [backwardRarefaction_def, ite_eq_right (not_le.mpr hlt), ite_eq_right h1, ite_eq_left h2]
        exact ⟨hlt.le, le_rfl⟩
      · exact (backwardRarefaction_exists_unique_of_lt hf hθ hlt hmono
          ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩).1

/-- For every $\xi \ge 0$, `backwardRarefaction fₗ uₗ θₗ ξ` equals $\max(u_l, \theta_l)$. -/
theorem backwardRarefaction_of_nonneg {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ}
    (hθ : deriv fₗ θₗ = 0)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ θₗ) θₗ))
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    backwardRarefaction fₗ uₗ θₗ ξ = max uₗ θₗ := by
  rcases le_or_gt θₗ uₗ with hge | hlt
  · rw [backwardRarefaction_of_ge hge, max_eq_left hge]
  · rw [min_eq_left hlt.le] at hmono
    have ha_neg : deriv fₗ uₗ < 0 := by
      rw [← hθ]; exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    have hnot : ¬ ξ ≤ deriv fₗ uₗ := not_le.mpr (ha_neg.trans_le hξ)
    rw [backwardRarefaction_def, ite_eq_right (not_le.mpr hlt), ite_eq_right hnot,
      ite_eq_left hξ, max_eq_right hlt.le]

/-- For every $\xi \le f_l'(\min(u_l, \theta_l))$, `backwardRarefaction fₗ uₗ θₗ ξ` equals $u_l$. -/
theorem backwardRarefaction_of_le_deriv_min {fₗ : ℝ → ℝ} {uₗ θₗ ξ : ℝ}
    (hξ : ξ ≤ deriv fₗ (min uₗ θₗ)) :
    backwardRarefaction fₗ uₗ θₗ ξ = uₗ := by
  rcases le_or_gt θₗ uₗ with hge | hlt
  · exact backwardRarefaction_of_ge hge ξ
  · rw [min_eq_left hlt.le] at hξ
    rw [backwardRarefaction_def, ite_eq_right (not_le.mpr hlt), ite_eq_left hξ]

/-- Inverse-derivative identity $f_l'(\overleftarrow{R}(u_l, \theta_l)(\xi)) = \xi$ across the
fan interval $[f_l'(u_l), 0]$ when $u_l < \theta_l$. -/
theorem deriv_backwardRarefaction_eq {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ}
    (hf : ContDiff ℝ 1 fₗ) (hθ : deriv fₗ θₗ = 0)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ θₗ) θₗ))
    (hlt : uₗ < θₗ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (deriv fₗ uₗ) 0) :
    deriv fₗ (backwardRarefaction fₗ uₗ θₗ ξ) = ξ := by
  rw [min_eq_left hlt.le] at hmono
  exact (backwardRarefaction_exists_unique_of_lt hf hθ hlt hmono hξ).2

/-- Monotonicity of $\xi \mapsto \mathrm{backwardRarefaction}(f_l, u_l, \theta_l, \xi)$ on
$\mathbb{R}$. -/
theorem monotone_backwardRarefaction {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ}
    (hf : ContDiff ℝ 1 fₗ) (hθ : deriv fₗ θₗ = 0)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ θₗ) θₗ)) :
    Monotone (backwardRarefaction fₗ uₗ θₗ) := by
  intro ξ₁ ξ₂ h₁₂
  rcases le_or_gt θₗ uₗ with hge | hlt
  · simp [hge]
  · have hmem₁ := backwardRarefaction_mem_Icc hf hθ hmono ξ₁
    have hmem₂ := backwardRarefaction_mem_Icc hf hθ hmono ξ₂
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hmem₁ hmem₂
    by_cases h₁_low : ξ₁ ≤ deriv fₗ uₗ
    · rw [backwardRarefaction_of_le_deriv_min (by rwa [min_eq_left hlt.le])]
      exact hmem₂.1
    · by_cases h₂_high : 0 ≤ ξ₂
      · rw [backwardRarefaction_of_nonneg hθ hmono h₂_high, max_eq_right hlt.le]
        exact hmem₁.2
      · push Not at h₁_low h₂_high
        have hd₁ := deriv_backwardRarefaction_eq hf hθ hmono hlt ⟨h₁_low.le, h₁₂.trans h₂_high.le⟩
        have hd₂ := deriv_backwardRarefaction_eq hf hθ hmono hlt ⟨(h₁_low.trans_le h₁₂).le,
          h₂_high.le⟩
        rw [min_eq_left hlt.le] at hmono
        by_contra hgt; push Not at hgt
        linarith [hmono hmem₂ hmem₁ hgt]

private lemma continuous_of_monotone_surj_Icc {w : ℝ → ℝ} {a b : ℝ}
    (hmono : Monotone w) (hmem : ∀ x, w x ∈ Set.Icc a b)
    (hsurj : ∀ u ∈ Set.Icc a b, ∃ x, w x = u) : Continuous w := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hx_mem := hmem x
  have hlow : ∃ δ₁ > 0, ∀ y, x - δ₁ < y → w x - ε < w y := by
    rcases eq_or_lt_of_le hx_mem.1 with hwa | hwa
    · exact ⟨1, zero_lt_one, fun y _ ↦ by linarith [(hmem y).1, hwa]⟩
    · set u₁ := max a (w x - ε / 2)
      have hu₁_mem : u₁ ∈ Set.Icc a b :=
        ⟨le_max_left _ _, max_le (hwa.le.trans hx_mem.2) (by linarith [hx_mem.2])⟩
      have hu₁_lt : u₁ < w x := max_lt hwa (by linarith)
      obtain ⟨x₁, hx₁⟩ := hsurj u₁ hu₁_mem
      have hx₁_lt : x₁ < x := by
        by_contra hge; push Not at hge; linarith [hmono hge, hx₁]
      refine ⟨x - x₁, sub_pos.mpr hx₁_lt, fun y hy ↦ ?_⟩
      have hxy : x₁ ≤ y := by linarith
      linarith [hmono hxy, hx₁, le_max_right a (w x - ε / 2)]
  have hhigh : ∃ δ₂ > 0, ∀ y, y < x + δ₂ → w y < w x + ε := by
    rcases eq_or_lt_of_le hx_mem.2 with hwb | hwb
    · exact ⟨1, zero_lt_one, fun y _ ↦ by linarith [(hmem y).2, hwb]⟩
    · set u₂ := min b (w x + ε / 2)
      have hu₂_mem : u₂ ∈ Set.Icc a b :=
        ⟨le_min (hx_mem.1.trans hwb.le) (by linarith [hx_mem.1]), min_le_left _ _⟩
      have hu₂_gt : w x < u₂ := lt_min hwb (by linarith)
      obtain ⟨x₂, hx₂⟩ := hsurj u₂ hu₂_mem
      have hx_lt_x₂ : x < x₂ := by
        by_contra hge; push Not at hge; linarith [hmono hge, hx₂]
      refine ⟨x₂ - x, sub_pos.mpr hx_lt_x₂, fun y hy ↦ ?_⟩
      have hxy : y ≤ x₂ := by linarith
      linarith [hmono hxy, hx₂, min_le_right b (w x + ε / 2)]
  obtain ⟨δ₁, hδ₁, h₁⟩ := hlow
  obtain ⟨δ₂, hδ₂, h₂⟩ := hhigh
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy ⊢
  exact ⟨by linarith [h₁ y (by linarith [min_le_left δ₁ δ₂])],
    by linarith [h₂ y (by linarith [min_le_right δ₁ δ₂])]⟩

/-- Continuity of the centered backward rarefaction profile `backwardRarefaction fₗ uₗ θₗ` on
$\mathbb{R}$ under $C^1$ regularity. -/
theorem continuous_backwardRarefaction {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ}
    (hf : ContDiff ℝ 1 fₗ) (hθ : deriv fₗ θₗ = 0)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ θₗ) θₗ)) :
    Continuous (backwardRarefaction fₗ uₗ θₗ) := by
  rcases le_or_gt θₗ uₗ with hge | hlt
  · have heq : backwardRarefaction fₗ uₗ θₗ = fun _ ↦ uₗ := by
      ext ξ; exact backwardRarefaction_of_ge hge ξ
    rw [heq]; exact continuous_const
  · refine continuous_of_monotone_surj_Icc
      (monotone_backwardRarefaction hf hθ hmono)
      (fun ξ ↦ by
        simpa [min_eq_left hlt.le, max_eq_right hlt.le] using
          backwardRarefaction_mem_Icc hf hθ hmono ξ)
      fun u hu ↦ ⟨deriv fₗ u, ?_⟩
    have hmono' : StrictMonoOn (deriv fₗ) (Set.Icc uₗ θₗ) := by rwa [min_eq_left hlt.le] at hmono
    have hξ_mem : deriv fₗ u ∈ Set.Icc (deriv fₗ uₗ) 0 :=
      ⟨hmono'.monotoneOn ⟨le_rfl, hlt.le⟩ hu hu.1,
        hθ ▸ hmono'.monotoneOn hu ⟨hlt.le, le_rfl⟩ hu.2⟩
    have hd := deriv_backwardRarefaction_eq hf hθ hmono hlt hξ_mem
    have hw_mem : backwardRarefaction fₗ uₗ θₗ (deriv fₗ u) ∈ Set.Icc uₗ θₗ := by
      simpa [min_eq_left hlt.le, max_eq_right hlt.le] using
        backwardRarefaction_mem_Icc hf hθ hmono (deriv fₗ u)
    exact hmono'.injOn hw_mem hu hd

private lemma deriv_mul_sub_le_sub_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : Differentiable ℝ f) (hmono : StrictMonoOn (deriv f) (Set.Icc a b))
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    deriv f u * (v - u) ≤ f v - f u := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn
      hf.differentiableOn
    have hc_mem : c ∈ Set.Icc a b := ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
    have hdu : deriv f u < deriv f c := hmono hu hc_mem hc.1
    have hprod : deriv f u * (v - u) ≤ deriv f c * (v - u) :=
      mul_le_mul_of_nonneg_right hdu.le (sub_nonneg.mpr hlt.le)
    rwa [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hprod
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hgt hf.continuous.continuousOn
      hf.differentiableOn
    have hc_mem : c ∈ Set.Icc a b := ⟨hv.1.trans hc.1.le, hc.2.le.trans hu.2⟩
    have hdu : deriv f c < deriv f u := hmono hc_mem hu hc.2
    have hprod : deriv f u * (v - u) ≤ deriv f c * (v - u) :=
      mul_le_mul_of_nonpos_right hdu.le (sub_nonpos.mpr hgt.le)
    have hfv : deriv f c * (u - v) = f u - f v := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    linarith

/-- Zero-$C^2$ Legendre-type derivative identity for `backwardRarefaction`: under $C^1$ regularity
and strict monotonicity of $f_l'$ on $[\min(u_l, \theta_l), \theta_l]$, for every $\xi < 0$,
$s \mapsto f_l(w(s)) - s w(s)$ has derivative $-w(\xi)$ at $\xi$. -/
theorem hasDerivAt_legendre_backwardRarefaction {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ}
    (hf : ContDiff ℝ 1 fₗ) (hθ : deriv fₗ θₗ = 0)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ θₗ) θₗ))
    {ξ : ℝ} (hξ : ξ < 0) :
    HasDerivAt
      (fun s ↦ fₗ (backwardRarefaction fₗ uₗ θₗ s) - s * backwardRarefaction fₗ uₗ θₗ s)
      (-backwardRarefaction fₗ uₗ θₗ ξ) ξ := by
  set w := backwardRarefaction fₗ uₗ θₗ
  rcases le_or_gt θₗ uₗ with hge | hlt
  · have hw_eq : w = fun _ ↦ uₗ := by ext s; exact backwardRarefaction_of_ge hge s
    rw [hw_eq]
    have hd := (hasDerivAt_const ξ (fₗ uₗ)).sub ((hasDerivAt_id ξ).mul_const uₗ)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  · have hmono' : StrictMonoOn (deriv fₗ) (Set.Icc uₗ θₗ) := by rwa [min_eq_left hlt.le] at hmono
    have hf_diff : Differentiable ℝ fₗ := hf.differentiable one_ne_zero
    have hw_mem : ∀ s, w s ∈ Set.Icc uₗ θₗ := fun s ↦ by
      simpa [min_eq_left hlt.le, max_eq_right hlt.le] using
        backwardRarefaction_mem_Icc hf hθ hmono s
    have hkey : ∀ s < 0, ∀ t < 0, s * (w t - w s) ≤ fₗ (w t) - fₗ (w s) := by
      intro s hs t _
      have hconv := deriv_mul_sub_le_sub_of_strictMonoOn hf_diff hmono' (hw_mem s) (hw_mem t)
      refine le_trans ?_ hconv
      by_cases hsa : deriv fₗ uₗ ≤ s
      · rw [deriv_backwardRarefaction_eq hf hθ hmono hlt ⟨hsa, hs.le⟩]
      · push Not at hsa
        have hws : w s = uₗ :=
          backwardRarefaction_of_le_deriv_min (by rw [min_eq_left hlt.le]; exact hsa.le)
        rw [hws]
        exact mul_le_mul_of_nonneg_right hsa.le (sub_nonneg.mpr (hw_mem t).1)
    rw [hasDerivAt_iff_tendsto]
    have hw_cont : Continuous w := continuous_backwardRarefaction hf hθ hmono
    have hlim_w : Tendsto (fun t ↦ |w t - w ξ|) (𝓝 ξ) (𝓝 0) := by
      simpa using ((hw_cont.tendsto ξ).sub_const (w ξ)).abs
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim_w
    filter_upwards [Iio_mem_nhds hξ] with t (ht : t < 0)
    simp only [Real.norm_eq_abs, smul_eq_mul]
    have hrem : fₗ (w t) - t * w t - (fₗ (w ξ) - ξ * w ξ) - (t - ξ) * -w ξ =
        (fₗ (w t) - fₗ (w ξ)) - t * (w t - w ξ) := by ring
    rw [hrem]
    have h1 : (ξ - t) * (w t - w ξ) ≤ (fₗ (w t) - fₗ (w ξ)) - t * (w t - w ξ) := by
      linarith [hkey ξ hξ t ht]
    have h2 : (fₗ (w t) - fₗ (w ξ)) - t * (w t - w ξ) ≤ 0 := by
      linarith [hkey t ht ξ hξ]
    have h3 : (ξ - t) * (w t - w ξ) ≤ 0 := h1.trans h2
    have habs_rem : |(fₗ (w t) - fₗ (w ξ)) - t * (w t - w ξ)| ≤ |t - ξ| * |w t - w ξ| := by
      rw [abs_of_nonpos h2, ← abs_mul, ← abs_neg ((t - ξ) * (w t - w ξ)),
        show -((t - ξ) * (w t - w ξ)) = (ξ - t) * (w t - w ξ) by ring, abs_of_nonpos h3]
      linarith
    by_cases htξ : t = ξ
    · subst htξ; simp
    · have hpos : 0 < |t - ξ| := abs_pos.mpr (sub_ne_zero.mpr htξ)
      calc |t - ξ|⁻¹ * |(fₗ (w t) - fₗ (w ξ)) - t * (w t - w ξ)|
          ≤ |t - ξ|⁻¹ * (|t - ξ| * |w t - w ξ|) :=
            mul_le_mul_of_nonneg_left habs_rem (inv_nonneg.mpr hpos.le)
        _ = |w t - w ξ| := inv_mul_cancel_left₀ hpos.ne' _

private lemma exists_support_box_upperHalfPlane (φ : TestFunction upperHalfPlane ℝ ⊤) :
    ∃ R t₀ : ℝ, 0 < R ∧ 0 < t₀ ∧
      ∀ x t : ℝ, (R < |x| ∨ R < t ∨ t < t₀) → φ (x, t) = 0 := by
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hout : ∀ x t : ℝ, (R < |x| ∨ R < t) → φ (x, t) = 0 := by
    intro x t hxt
    by_contra hne
    have hle := Metric.mem_closedBall.mp (hR₀ (subset_tsupport φ (Function.mem_support.mpr hne)))
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hle
    have hle' : max |x| |t| ≤ R := hle.trans (le_max_left _ _)
    rcases hxt with hx | ht
    · exact not_lt_of_ge ((le_max_left _ _).trans hle') hx
    · exact not_lt_of_ge ((le_abs_self t).trans ((le_max_right _ _).trans hle')) ht
  by_cases hne_supp : (tsupport φ).Nonempty
  · obtain ⟨q, hq_mem, hq_min⟩ :=
      φ.hasCompactSupport.isCompact.exists_isMinOn hne_supp continuous_snd.continuousOn
    have hq_pos : 0 < q.2 := φ.tsupport_subset' hq_mem
    refine ⟨R, q.2, hR_pos, hq_pos, fun x t hxt ↦ ?_⟩
    rcases hxt with hx | ht | ht₀
    · exact hout x t (Or.inl hx)
    · exact hout x t (Or.inr ht)
    · refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      exact not_le_of_gt ht₀ (hq_min hm)
  · rw [Set.not_nonempty_iff_eq_empty] at hne_supp
    refine ⟨R, 1, hR_pos, zero_lt_one, fun x t _ ↦ ?_⟩
    exact image_eq_zero_of_notMem_tsupport (by simp [hne_supp])

private lemma hasDerivAt_ray_time (φ : TestFunction upperHalfPlane ℝ ⊤) (ξ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (ξ * s, s))
      (ξ * ((TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ :
          TestFunction upperHalfPlane ℝ ⊤) (ξ * t, t)) +
        ((TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ :
          TestFunction upperHalfPlane ℝ ⊤) (ξ * t, t))) t := by
  have hdiff := (φ.contDiff.differentiable (by simp)).differentiableAt (x := (ξ * t, t))
  have hpath : HasDerivAt (fun s : ℝ ↦ (ξ * s, s)) (ξ * 1, 1) t :=
    ((hasDerivAt_id t).const_mul ξ).prodMk (hasDerivAt_id t)
  have hf := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (ξ * s, s)) t hdiff.hasFDerivAt hpath
  have hx : (fderiv ℝ φ (ξ * t, t)) (1, 0) =
      (TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ :
        TestFunction upperHalfPlane ℝ ⊤) (ξ * t, t) := by
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, hdiff.lineDeriv_eq_fderiv]
  have ht' : (fderiv ℝ φ (ξ * t, t)) (0, 1) =
      (TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ :
        TestFunction upperHalfPlane ℝ ⊤) (ξ * t, t) := by
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, hdiff.lineDeriv_eq_fderiv]
  have hlin : (fderiv ℝ φ (ξ * t, t)) (ξ * 1, 1) =
      ξ * (fderiv ℝ φ (ξ * t, t)) (1, 0) + (fderiv ℝ φ (ξ * t, t)) (0, 1) := by
    have hdecomp : ((ξ * 1 : ℝ), (1 : ℝ)) = ξ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul]
  rwa [hlin, hx, ht'] at hf

private lemma hasDerivAt_ray_slope (φ : TestFunction upperHalfPlane ℝ ⊤) (ξ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (s * t, t))
      (t * ((TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ :
        TestFunction upperHalfPlane ℝ ⊤) (ξ * t, t))) ξ := by
  have hdiff := (φ.contDiff.differentiable (by simp)).differentiableAt (x := (ξ * t, t))
  have hpath : HasDerivAt (fun s : ℝ ↦ (s * t, t)) (1 * t, 0) ξ :=
    ((hasDerivAt_id ξ).mul_const t).prodMk (hasDerivAt_const ξ t)
  have hf := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s * t, t)) ξ hdiff.hasFDerivAt hpath
  have hx : (fderiv ℝ φ (ξ * t, t)) (1, 0) =
      (TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ :
        TestFunction upperHalfPlane ℝ ⊤) (ξ * t, t) := by
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, hdiff.lineDeriv_eq_fderiv]
  have hlin : (fderiv ℝ φ (ξ * t, t)) (1 * t, 0) = t * (fderiv ℝ φ (ξ * t, t)) (1, 0) := by
    have hdecomp : ((1 * t : ℝ), (0 : ℝ)) = t • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_smul, smul_eq_mul]
  rwa [hlin, hx] at hf

/-- Exact weak-form PDE and zero-interaction identity on $\{x < 0, t > 0\}$ for the centered
backward rarefaction wave `w := backwardRarefaction fₗ uₗ θₗ` relative to $u_0 = \max(u_l,
\theta_l)$. -/
theorem integral_backwardRarefaction_weak_eq_zero {fₗ : ℝ → ℝ} {uₗ θₗ : ℝ}
    (hf : ContDiff ℝ 1 fₗ) (hθ : deriv fₗ θₗ = 0)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ θₗ) θₗ))
    (φ : TestFunction upperHalfPlane ℝ ⊤) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Iio (0 : ℝ),
      ((backwardRarefaction fₗ uₗ θₗ (x / t) - max uₗ θₗ) *
          ((TestFunction.lineDerivCLM ℝ (0, 1) φ :
            TestFunction upperHalfPlane ℝ ⊤) (x, t)) +
        (fₗ (backwardRarefaction fₗ uₗ θₗ (x / t)) - fₗ (max uₗ θₗ)) *
          ((TestFunction.lineDerivCLM ℝ (1, 0) φ :
            TestFunction upperHalfPlane ℝ ⊤) (x, t))) = 0 := by
  set w := backwardRarefaction fₗ uₗ θₗ
  set u₀ := max uₗ θₗ
  set φ_t : TestFunction upperHalfPlane ℝ ⊤ := TestFunction.lineDerivCLM ℝ (0, 1) φ
  set φ_x : TestFunction upperHalfPlane ℝ ⊤ := TestFunction.lineDerivCLM ℝ (1, 0) φ
  obtain ⟨R₀, t₀₀, hR₀_pos, ht₀₀_pos, hφ_out⟩ := exists_support_box_upperHalfPlane φ
  obtain ⟨R₁, t₀₁, _, ht₀₁_pos, hφt_out⟩ := exists_support_box_upperHalfPlane φ_t
  obtain ⟨R₂, t₀₂, _, ht₀₂_pos, hφx_out⟩ := exists_support_box_upperHalfPlane φ_x
  set R : ℝ := max R₀ (max R₁ R₂)
  set t₀ : ℝ := min t₀₀ (min t₀₁ t₀₂)
  have hR_pos : 0 < R := hR₀_pos.trans_le (le_max_left _ _)
  have ht₀_pos : 0 < t₀ := lt_min ht₀₀_pos (lt_min ht₀₁_pos ht₀₂_pos)
  have hout_all : ∀ x t : ℝ, (R < |x| ∨ R < t ∨ t < t₀) →
      φ (x, t) = 0 ∧ φ_t (x, t) = 0 ∧ φ_x (x, t) = 0 := by
    intro x t h
    have h0 : R₀ < |x| ∨ R₀ < t ∨ t < t₀₀ := by
      rcases h with hx | ht | ht0
      · exact Or.inl ((le_max_left _ _).trans_lt hx)
      · exact Or.inr (Or.inl ((le_max_left _ _).trans_lt ht))
      · exact Or.inr (Or.inr (ht0.trans_le (min_le_left _ _)))
    have h1 : R₁ < |x| ∨ R₁ < t ∨ t < t₀₁ := by
      rcases h with hx | ht | ht0
      · exact Or.inl (((le_max_left R₁ R₂).trans (le_max_right _ _)).trans_lt hx)
      · exact Or.inr (Or.inl (((le_max_left R₁ R₂).trans (le_max_right _ _)).trans_lt ht))
      · exact Or.inr (Or.inr (ht0.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 : R₂ < |x| ∨ R₂ < t ∨ t < t₀₂ := by
      rcases h with hx | ht | ht0
      · exact Or.inl (((le_max_right R₁ R₂).trans (le_max_right _ _)).trans_lt hx)
      · exact Or.inr (Or.inl (((le_max_right R₁ R₂).trans (le_max_right _ _)).trans_lt ht))
      · exact Or.inr (Or.inr (ht0.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    exact ⟨hφ_out x t h0, hφt_out x t h1, hφx_out x t h2⟩
  have hw_cont : Continuous w := continuous_backwardRarefaction hf hθ hmono
  set A : ℝ → ℝ := fun ξ ↦ w ξ - u₀
  set G : ℝ → ℝ := fun ξ ↦ (fₗ (w ξ) - fₗ u₀) - ξ * (w ξ - u₀)
  have hA_cont : Continuous A := hw_cont.sub continuous_const
  have hG_cont : Continuous G :=
    ((hf.continuous.comp hw_cont).sub continuous_const).sub (continuous_id.mul hA_cont)
  have hG_zero : G 0 = 0 := by
    dsimp [G, u₀, w]
    rw [backwardRarefaction_of_nonneg hθ hmono le_rfl]
    ring
  have hG_deriv : ∀ ξ < 0, HasDerivAt G (-A ξ) ξ := by
    intro ξ hξ
    have hd1 := hasDerivAt_legendre_backwardRarefaction hf hθ hmono hξ
    have hd2 : HasDerivAt (fun s : ℝ ↦ fₗ u₀ - s * u₀) (-u₀) ξ :=
      (((hasDerivAt_id ξ).mul_const u₀).const_sub (fₗ u₀)).congr_deriv (by ring)
    have hd := hd1.sub hd2
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp [G, w]; ring
    · dsimp [A, w]; ring
  set H₁ : ℝ × ℝ → ℝ := fun q ↦
    A q.1 * (φ (q.1 * q.2, q.2) + q.2 * (q.1 * φ_x (q.1 * q.2, q.2) + φ_t (q.1 * q.2, q.2)))
  set H₂ : ℝ × ℝ → ℝ := fun q ↦
    -A q.1 * φ (q.1 * q.2, q.2) + G q.1 * (q.2 * φ_x (q.1 * q.2, q.2))
  have hmap_cont : Continuous (fun q : ℝ × ℝ ↦ (q.1 * q.2, q.2)) :=
    (continuous_fst.mul continuous_snd).prodMk continuous_snd
  have hH₁_cont : Continuous H₁ :=
    (hA_cont.comp continuous_fst).mul
      ((φ.continuous.comp hmap_cont).add
        (continuous_snd.mul
          ((continuous_fst.mul (φ_x.continuous.comp hmap_cont)).add
            (φ_t.continuous.comp hmap_cont))))
  have hH₂_cont : Continuous H₂ :=
    (hA_cont.neg.comp continuous_fst).mul (φ.continuous.comp hmap_cont) |>.add
      ((hG_cont.comp continuous_fst).mul (continuous_snd.mul (φ_x.continuous.comp hmap_cont)))
  have hbox_zero : ∀ q : ℝ × ℝ,
      (R / t₀ < |q.1| ∨ R < q.2 ∨ q.2 < t₀) → H₁ q = 0 ∧ H₂ q = 0 := by
    intro ⟨ξ, t⟩ hq
    have hzero : φ (ξ * t, t) = 0 ∧ φ_t (ξ * t, t) = 0 ∧ φ_x (ξ * t, t) = 0 := by
      refine hout_all (ξ * t) t ?_
      rcases hq with hξ | ht | ht0
      · by_cases ht_lt : t < t₀
        · exact Or.inr (Or.inr ht_lt)
        · push Not at ht_lt
          refine Or.inl ?_
          rw [abs_mul, abs_of_pos (ht₀_pos.trans_le ht_lt)]
          have h1 : R < |ξ| * t₀ := (div_lt_iff₀ ht₀_pos).mp hξ
          exact h1.trans_le (mul_le_mul_of_nonneg_left ht_lt (abs_nonneg ξ))
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ht0)
    rcases hzero with ⟨hz0, hzt, hzx⟩
    simp [H₁, H₂, hz0, hzt, hzx]
  have hslice_eq : ∀ t > (0 : ℝ),
      (∫ x in Set.Iio (0 : ℝ),
        ((w (x / t) - u₀) * φ_t (x, t) + (fₗ (w (x / t)) - fₗ u₀) * φ_x (x, t))) =
        ∫ ξ in Set.Iio (0 : ℝ), H₁ (ξ, t) := by
    intro t ht
    let k : ℝ → ℝ := (Set.Iio (0 : ℝ)).indicator fun ξ ↦
      (w ξ - u₀) * φ_t (ξ * t, t) + (fₗ (w ξ) - fₗ u₀) * φ_x (ξ * t, t)
    have hk_eq : (Set.Iio (0 : ℝ)).indicator (fun x ↦
        (w (x / t) - u₀) * φ_t (x, t) + (fₗ (w (x / t)) - fₗ u₀) * φ_x (x, t)) =
        fun x ↦ k (x / t) := by
      ext x
      by_cases hx : x < 0
      · have hxt : x / t < 0 := div_neg_of_neg_of_pos hx ht
        simp [k, indicator_of_mem (mem_Iio.mpr hx), indicator_of_mem (mem_Iio.mpr hxt),
          div_mul_cancel₀ x ht.ne']
      · have hxt : ¬ (x / t < 0) := fun hneg ↦ hx (by
          have := mul_neg_of_neg_of_pos hneg ht
          rwa [div_mul_cancel₀ x ht.ne'] at this)
        simp [k, indicator_of_notMem (mem_Iio.not.mpr hx),
          indicator_of_notMem (mem_Iio.not.mpr hxt)]
    rw [← integral_indicator measurableSet_Iio, hk_eq]
    have hcomp := Measure.integral_comp_div k t
    rw [abs_of_pos ht, smul_eq_mul, ← integral_const_mul] at hcomp
    have hcomp' : ∫ x : ℝ, k (x / t) =
        ∫ ξ in Set.Iio (0 : ℝ),
          t * ((w ξ - u₀) * φ_t (ξ * t, t) + (fₗ (w ξ) - fₗ u₀) * φ_x (ξ * t, t)) := by
      rw [hcomp, ← integral_indicator measurableSet_Iio]
      congr 1; ext ξ
      by_cases hξ : ξ < 0 <;> simp [k, hξ]
    rw [hcomp']
    have hsum_pt : ∀ ξ : ℝ,
        t * ((w ξ - u₀) * φ_t (ξ * t, t) + (fₗ (w ξ) - fₗ u₀) * φ_x (ξ * t, t)) =
          H₁ (ξ, t) + H₂ (ξ, t) := fun ξ ↦ by
      dsimp [H₁, H₂, A, G]; ring
    have hint₁ : IntegrableOn (fun ξ : ℝ ↦ H₁ (ξ, t)) (Set.Iio 0) := by
      refine ((hH₁_cont.comp
        (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport ?_).integrableOn
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R / t₀)) (b := R / t₀)) fun ξ hξ ↦ ?_
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have hgt : R / t₀ < |ξ| := hnot.elim
        (fun hl ↦ by
          rw [abs_of_neg (hl.trans_le (neg_nonpos.mpr (div_pos hR_pos ht₀_pos).le))]; linarith)
        (fun hr ↦ hr.trans_le (le_abs_self ξ))
      exact hξ (hbox_zero (ξ, t) (Or.inl hgt)).1
    have hint₂ : IntegrableOn (fun ξ : ℝ ↦ H₂ (ξ, t)) (Set.Iio 0) := by
      refine ((hH₂_cont.comp
        (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport ?_).integrableOn
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R / t₀)) (b := R / t₀)) fun ξ hξ ↦ ?_
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have hgt : R / t₀ < |ξ| := hnot.elim
        (fun hl ↦ by
          rw [abs_of_neg (hl.trans_le (neg_nonpos.mpr (div_pos hR_pos ht₀_pos).le))]; linarith)
        (fun hr ↦ hr.trans_le (le_abs_self ξ))
      exact hξ (hbox_zero (ξ, t) (Or.inl hgt)).2
    have hH₂_int_zero : ∫ ξ in Set.Iio (0 : ℝ), H₂ (ξ, t) = 0 := by
      set M : ℝ := (R + 1) / t
      have hM_pos : 0 < M := div_pos (by linarith) ht
      have hunion : Set.Iic (-M) ∪ Set.Ioo (-M) (0 : ℝ) = Set.Iio (0 : ℝ) :=
        Iic_union_Ioo_eq_Iio (neg_lt_zero.mpr hM_pos)
      have hdisj : Disjoint (Set.Iic (-M)) (Set.Ioo (-M) (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioo
        (hint₂.mono_set (fun _ h ↦ h.trans_lt (neg_lt_zero.mpr hM_pos)))
        (hint₂.mono_set (fun _ h ↦ h.2))]
      have hleft_zero : ∫ ξ in Set.Iic (-M), H₂ (ξ, t) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun ξ (hξ : ξ ≤ -M) ↦ by
          have hmul : ξ * t ≤ -(R + 1) := by
            have := mul_le_mul_of_nonneg_right hξ ht.le
            rwa [show -M * t = -(R + 1) by dsimp [M]; field_simp [ht.ne']] at this
          have habs : R < |ξ * t| := by
            rw [abs_of_neg (by linarith)]; linarith
          rcases hout_all (ξ * t) t (Or.inl habs) with ⟨hz0, _, hzx⟩
          simp [H₂, hz0, hzx]
      rw [hleft_zero, zero_add, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (neg_nonpos.mpr hM_pos.le)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (a := -M) (b := 0) (f := fun ξ ↦ G ξ * φ (ξ * t, t)) (f' := fun ξ ↦ H₂ (ξ, t))
        (neg_nonpos.mpr hM_pos.le)
        ((hG_cont.mul (φ.continuous.comp
          ((continuous_id.mul continuous_const).prodMk continuous_const))).continuousOn)
        (fun ξ hξ ↦ (hG_deriv ξ hξ.2).mul (hasDerivAt_ray_slope φ ξ t))
        ((hH₂_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-M) 0)
      have hφM : φ (-M * t, t) = 0 := by
        have habs : R < |-M * t| := by
          rw [show -M * t = -(R + 1) by dsimp [M]; field_simp [ht.ne'], abs_neg,
            abs_of_pos (by linarith)]
          linarith
        exact (hout_all (-M * t) t (Or.inl habs)).1
      rw [hftc, hG_zero, zero_mul, hφM, mul_zero, sub_zero]
    rw [setIntegral_congr_fun measurableSet_Iio (fun ξ _ ↦ hsum_pt ξ),
      integral_add hint₁ hint₂, hH₂_int_zero, add_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hslice_eq]
  have hH₁_supp : HasCompactSupport H₁ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-(R / t₀), t₀)) (b := (R / t₀, R))) fun q hq ↦ ?_
    by_contra hnot
    have hgt : R / t₀ < |q.1| ∨ R < q.2 ∨ q.2 < t₀ := by
      by_cases h1 : q.1 ∈ Set.Icc (-(R / t₀)) (R / t₀)
      · by_cases h2 : q.2 ∈ Set.Icc t₀ R
        · exact absurd ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ hnot
        · rw [mem_Icc, not_and_or, not_le, not_le] at h2
          exact h2.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)
      · rw [mem_Icc, not_and_or, not_le, not_le] at h1
        refine Or.inl (h1.elim ?_ (fun hr ↦ hr.trans_le (le_abs_self q.1)))
        intro hl
        rw [abs_of_neg (hl.trans_le (neg_nonpos.mpr (div_pos hR_pos ht₀_pos).le))]; linarith
    exact hq (hbox_zero q hgt).1
  set F₁ : ℝ × ℝ → ℝ := fun q ↦ if q.1 < 0 then H₁ q else 0
  have hF₁_int : Integrable F₁ (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine (hH₁_cont.integrable_of_hasCompactSupport hH₁_supp).norm.mono' ?_
      (ae_of_all _ fun q ↦ ?_)
    · exact (Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet
        hH₁_cont.measurable measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp [F₁]; split_ifs <;> [exact le_rfl; simp]
  have h_outer : (∫ t in Set.Ioi (0 : ℝ), ∫ ξ in Set.Iio (0 : ℝ), H₁ (ξ, t)) =
      ∫ t : ℝ, ∫ ξ : ℝ, F₁ (ξ, t) := by
    have h_ind : ∀ t : ℝ, (∫ ξ in Set.Iio (0 : ℝ), H₁ (ξ, t)) = ∫ ξ : ℝ, F₁ (ξ, t) := fun t ↦ by
      rw [← integral_indicator measurableSet_Iio]; rfl
    calc (∫ t in Set.Ioi (0 : ℝ), ∫ ξ in Set.Iio (0 : ℝ), H₁ (ξ, t))
        = ∫ t in Set.Ioi (0 : ℝ), ∫ ξ : ℝ, F₁ (ξ, t) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ h_ind t
      _ = ∫ t : ℝ, ∫ ξ : ℝ, F₁ (ξ, t) := by
          refine setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ ?_)
          have ht_lt : t < t₀ := (not_lt.mp ht).trans_lt ht₀_pos
          have hz : ∀ ξ : ℝ, F₁ (ξ, t) = 0 := fun ξ ↦ by
            dsimp [F₁]; split_ifs <;> [exact (hbox_zero (ξ, t) (Or.inr (Or.inr ht_lt))).1; rfl]
          simp [hz]
  rw [h_outer, ← integral_prod_symm _ hF₁_int, integral_prod _ hF₁_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ξ ↦ ?_)
  by_cases hξ : ξ < 0
  · simp only [F₁, ite_eq_left hξ]
    have hsupp_t : (∫ t : ℝ, H₁ (ξ, t)) = ∫ t in Set.Ioc 0 (R + 1), H₁ (ξ, t) := by
      symm
      refine setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ ?_)
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle0 | hgtR
      · exact (hbox_zero (ξ, t) (Or.inr (Or.inr (hle0.trans_lt ht₀_pos)))).1
      · exact (hbox_zero (ξ, t) (Or.inr (Or.inl (by linarith)))).1
    rw [hsupp_t, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ R + 1)]
    have hderiv_t : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ A ξ * (s * φ (ξ * s, s))) (H₁ (ξ, t)) t :=
      fun t ↦ by
        have hd := ((hasDerivAt_id t).mul (hasDerivAt_ray_time φ ξ t)).const_mul (A ξ)
        exact hd.congr_deriv (by dsimp [H₁]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_t t)
      ((hH₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (R + 1))]
    have hφR : φ (ξ * (R + 1), R + 1) = 0 :=
      (hout_all (ξ * (R + 1)) (R + 1) (Or.inr (Or.inl (by linarith)))).1
    simp [hφR]
  · simp [F₁, ite_eq_right hξ]

private lemma contDiff_neg_fun {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (-f) := hf.neg

private lemma deriv_neg_fun (f : ℝ → ℝ) (u : ℝ) : deriv (-f) u = -deriv f u := by
  change deriv (fun x ↦ -f x) u = -deriv f u; exact deriv.neg

private lemma strictMonoOn_deriv_neg_of_strictAntiOn {f : ℝ → ℝ} {s : Set ℝ}
    (hanti : StrictAntiOn (deriv f) s) : StrictMonoOn (deriv (-f)) s := fun _ ha _ hb hab ↦ by
  rw [deriv_neg_fun, deriv_neg_fun]
  exact neg_lt_neg_iff.mpr (hanti ha hb hab)

/-- Negation-reflection duality relating `forwardRarefaction` and `backwardRarefaction`: under
$C^1$ regularity, $f_r'(\theta_r) = 0$, and strict antitonicity of $f_r'$ on
$[\min(u_r, \theta_r), \theta_r]$, $\overrightarrow{R}(\theta_r, u_r)(\xi) =
\overleftarrow{R}(u_r, \theta_r)_{-f_r}(-\xi)$ for all $\xi \in \mathbb{R}$. -/
theorem forwardRarefaction_eq_backwardRarefaction_neg {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ)) (ξ : ℝ) :
    forwardRarefaction fᵣ θᵣ uᵣ ξ = backwardRarefaction (-fᵣ) uᵣ θᵣ (-ξ) := by
  have _ := hf
  rcases le_or_gt θᵣ uᵣ with hge | hlt
  · rw [forwardRarefaction_of_ge hge, backwardRarefaction_of_ge hge]
  · rw [min_eq_left hlt.le] at hanti
    have hdu_pos : 0 < deriv fᵣ uᵣ := by
      rw [← hθ]; exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    have hnot_ge : ¬ θᵣ ≤ uᵣ := not_le.mpr hlt
    rw [forwardRarefaction_def, backwardRarefaction_def, ite_eq_right hnot_ge,
      ite_eq_right hnot_ge, deriv_neg_fun]
    by_cases hξ0 : ξ ≤ 0
    · have hnot_du : ¬ (-ξ ≤ -deriv fᵣ uᵣ) := by linarith
      have h0_neg : 0 ≤ -ξ := by linarith
      rw [ite_eq_left hξ0, ite_eq_right hnot_du, ite_eq_left h0_neg]
    · by_cases hdu : deriv fᵣ uᵣ ≤ ξ
      · have hneg_du : -ξ ≤ -deriv fᵣ uᵣ := neg_le_neg hdu
        rw [ite_eq_right hξ0, ite_eq_left hdu, ite_eq_left hneg_du]
      · have hnot_neg_du : ¬ (-ξ ≤ -deriv fᵣ uᵣ) := by linarith
        have hnot_0_neg : ¬ (0 ≤ -ξ) := by linarith
        rw [ite_eq_right hξ0, ite_eq_right hdu, ite_eq_right hnot_neg_du, ite_eq_right hnot_0_neg]
        congr 1; ext u
        simp only [mem_sep_iff, deriv_neg_fun, neg_le_neg_iff]

/-- Range containment `forwardRarefaction fᵣ θᵣ uᵣ ξ ∈ [min uᵣ θᵣ, max uᵣ θᵣ]` for all $\xi$. -/
theorem forwardRarefaction_mem_Icc {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ)) (ξ : ℝ) :
    forwardRarefaction fᵣ θᵣ uᵣ ξ ∈ Set.Icc (min uᵣ θᵣ) (max uᵣ θᵣ) := by
  rw [forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti]
  exact backwardRarefaction_mem_Icc (contDiff_neg_fun hf)
    (by rw [deriv_neg_fun, hθ, neg_zero])
    (strictMonoOn_deriv_neg_of_strictAntiOn hanti) (-ξ)

/-- For every $\xi \le 0$, `forwardRarefaction fᵣ θᵣ uᵣ ξ` equals $\max(u_r, \theta_r)$. -/
theorem forwardRarefaction_of_nonpos {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ)) {ξ : ℝ} (hξ : ξ ≤ 0) :
    forwardRarefaction fᵣ θᵣ uᵣ ξ = max uᵣ θᵣ := by
  rw [forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti]
  exact backwardRarefaction_of_nonneg (by rw [deriv_neg_fun, hθ, neg_zero])
    (strictMonoOn_deriv_neg_of_strictAntiOn hanti) (neg_nonneg.mpr hξ)

/-- For every $\xi \ge f_r'(\min(u_r, \theta_r))$, `forwardRarefaction fᵣ θᵣ uᵣ ξ` equals $u_r$. -/
theorem forwardRarefaction_of_deriv_min_le {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ)) {ξ : ℝ}
    (hξ : deriv fᵣ (min uᵣ θᵣ) ≤ ξ) :
    forwardRarefaction fᵣ θᵣ uᵣ ξ = uᵣ := by
  rw [forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti]
  exact backwardRarefaction_of_le_deriv_min (by rw [deriv_neg_fun]; exact neg_le_neg hξ)

/-- Inverse-derivative identity $f_r'(\overrightarrow{R}(\theta_r, u_r)(\xi)) = \xi$ across the
fan interval $[0, f_r'(u_r)]$ when $u_r < \theta_r$. -/
theorem deriv_forwardRarefaction_eq {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ))
    (hlt : uᵣ < θᵣ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 (deriv fᵣ uᵣ)) :
    deriv fᵣ (forwardRarefaction fᵣ θᵣ uᵣ ξ) = ξ := by
  rw [forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti]
  have hd := deriv_backwardRarefaction_eq (contDiff_neg_fun hf)
    (by rw [deriv_neg_fun, hθ, neg_zero])
    (strictMonoOn_deriv_neg_of_strictAntiOn hanti) hlt
    (ξ := -ξ) ⟨by rw [deriv_neg_fun]; linarith [hξ.2], by linarith [hξ.1]⟩
  rw [deriv_neg_fun] at hd; linarith

/-- Antitonicity of $\xi \mapsto \mathrm{forwardRarefaction}(f_r, \theta_r, u_r, \xi)$ on
$\mathbb{R}$. -/
theorem antitone_forwardRarefaction {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ)) :
    Antitone (forwardRarefaction fᵣ θᵣ uᵣ) := fun ξ₁ ξ₂ h₁₂ ↦ by
  rw [forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti ξ₁,
    forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti ξ₂]
  exact monotone_backwardRarefaction (contDiff_neg_fun hf) (by rw [deriv_neg_fun, hθ, neg_zero])
    (strictMonoOn_deriv_neg_of_strictAntiOn hanti) (neg_le_neg h₁₂)

/-- Continuity of the centered forward rarefaction profile `forwardRarefaction fᵣ θᵣ uᵣ` on
$\mathbb{R}$ under $C^1$ regularity. -/
theorem continuous_forwardRarefaction {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ)) :
    Continuous (forwardRarefaction fᵣ θᵣ uᵣ) := by
  have heq : forwardRarefaction fᵣ θᵣ uᵣ =
      fun ξ ↦ backwardRarefaction (-fᵣ) uᵣ θᵣ (-ξ) := by
    ext ξ; exact forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti ξ
  rw [heq]
  exact (continuous_backwardRarefaction (contDiff_neg_fun hf)
    (by rw [deriv_neg_fun, hθ, neg_zero])
    (strictMonoOn_deriv_neg_of_strictAntiOn hanti)).comp continuous_neg

/-- Zero-$C^2$ Legendre-type derivative identity for `forwardRarefaction`: under $C^1$ regularity
and strict antitonicity of $f_r'$ on $[\min(u_r, \theta_r), \theta_r]$, for every $\xi > 0$,
$s \mapsto f_r(w_r(s)) - s w_r(s)$ has derivative $-w_r(\xi)$ at $\xi$. -/
theorem hasDerivAt_legendre_forwardRarefaction {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ))
    {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt
      (fun s ↦ fᵣ (forwardRarefaction fᵣ θᵣ uᵣ s) - s * forwardRarefaction fᵣ θᵣ uᵣ s)
      (-forwardRarefaction fᵣ θᵣ uᵣ ξ) ξ := by
  have hd := (hasDerivAt_legendre_backwardRarefaction (contDiff_neg_fun hf)
    (by rw [deriv_neg_fun, hθ, neg_zero])
    (strictMonoOn_deriv_neg_of_strictAntiOn hanti) (neg_lt_zero.mpr hξ)).comp ξ
    (hasDerivAt_neg ξ)
  have hd_neg := hd.neg
  refine (hd_neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def, Pi.neg_apply]
    rw [← forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti s]
    change fᵣ (forwardRarefaction fᵣ θᵣ uᵣ s) - s * forwardRarefaction fᵣ θᵣ uᵣ s =
      -(-fᵣ (forwardRarefaction fᵣ θᵣ uᵣ s) - -s * forwardRarefaction fᵣ θᵣ uᵣ s)
    ring
  · rw [← forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti ξ]; ring

private def reflectTestFunctionX (φ : TestFunction upperHalfPlane ℝ ⊤) :
    TestFunction upperHalfPlane ℝ ⊤ where
  toFun p := φ (-p.1, p.2)
  contDiff' := φ.contDiff.comp (contDiff_fst.neg.prodMk contDiff_snd)
  hasCompactSupport' := by
    obtain ⟨R, _, hR_pos, _, hR⟩ := exists_support_box_upperHalfPlane φ
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-R, -R)) (b := (R, R))) fun p hp ↦ ?_
    by_contra hnot
    have hout : R < |-p.1| ∨ R < p.2 ∨ p.2 < -R := by
      by_cases h1 : p.1 ∈ Set.Icc (-R) R
      · by_cases h2 : p.2 ∈ Set.Icc (-R) R
        · exact absurd ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ hnot
        · rw [mem_Icc, not_and_or, not_le, not_le] at h2
          exact h2.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)
      · rw [mem_Icc, not_and_or, not_le, not_le] at h1
        refine Or.inl ?_
        rw [abs_neg]
        exact h1.elim (fun hl ↦ by rw [abs_of_neg (by linarith)]; linarith)
          (fun hr ↦ hr.trans_le (le_abs_self p.1))
    rcases hout with hx | ht | ht_neg
    · exact hp (hR (-p.1) p.2 (Or.inl hx))
    · exact hp (hR (-p.1) p.2 (Or.inr (Or.inl ht)))
    · have hnot_mem : (-p.1, p.2) ∉ (upperHalfPlane : Set (ℝ × ℝ)) := by
        rw [SetLike.mem_coe, mem_upperHalfPlane]; linarith
      exact hp (φ.zero_on_compl hnot_mem)
  tsupport_subset' := by
    intro p hp
    change 0 < p.2
    by_contra hle; push Not at hle
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, φ (-q.1, q.2) = 0 := by
      obtain ⟨_, t₀, _, ht₀, hR⟩ := exists_support_box_upperHalfPlane φ
      have hopen : IsOpen {q : ℝ × ℝ | q.2 < t₀} := isOpen_lt continuous_snd continuous_const
      filter_upwards [hopen.mem_nhds (hle.trans_lt ht₀)] with q hq
      exact hR (-q.1) q.2 (Or.inr (Or.inr hq))
    have hnot : p ∉ tsupport (fun q : ℝ × ℝ ↦ φ (-q.1, q.2)) :=
      notMem_tsupport_iff_eventuallyEq.mpr hev
    exact hnot hp

private lemma lineDeriv_reflectTestFunctionX (φ : TestFunction upperHalfPlane ℝ ⊤) (x t : ℝ) :
    ((TestFunction.lineDerivCLM ℝ (0, 1) (reflectTestFunctionX φ) :
        TestFunction upperHalfPlane ℝ ⊤) (x, t) =
      (TestFunction.lineDerivCLM ℝ (0, 1) φ : TestFunction upperHalfPlane ℝ ⊤) (-x, t)) ∧
    ((TestFunction.lineDerivCLM ℝ (1, 0) (reflectTestFunctionX φ) :
        TestFunction upperHalfPlane ℝ ⊤) (x, t) =
      -((TestFunction.lineDerivCLM ℝ (1, 0) φ : TestFunction upperHalfPlane ℝ ⊤) (-x, t))) := by
  set ψ := reflectTestFunctionX φ
  have hdφ := (φ.contDiff.differentiable (by simp)).differentiableAt (x := (-x, t))
  have hdψ := (ψ.contDiff.differentiable (by simp)).differentiableAt (x := (x, t))
  constructor
  · have h1 : HasDerivAt (fun s : ℝ ↦ ψ (x, s))
        ((TestFunction.lineDerivCLM ℝ (0, 1) ψ :
          TestFunction upperHalfPlane ℝ ⊤) (x, t)) t := by
      rw [TestFunction.lineDerivCLM_apply_of_le le_top, hdψ.lineDeriv_eq_fderiv]
      have hp : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x, s)) t hdψ.hasFDerivAt hp
    have h2 : HasDerivAt (fun s : ℝ ↦ φ (-x, s))
        ((TestFunction.lineDerivCLM ℝ (0, 1) φ :
          TestFunction upperHalfPlane ℝ ⊤) (-x, t)) t := by
      rw [TestFunction.lineDerivCLM_apply_of_le le_top, hdφ.lineDeriv_eq_fderiv]
      have hp : HasDerivAt (fun s : ℝ ↦ (-x, s)) (0, 1) t :=
        (hasDerivAt_const t (-x)).prodMk (hasDerivAt_id t)
      exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (-x, s)) t hdφ.hasFDerivAt hp
    exact h1.unique h2
  · have h1 : HasDerivAt (fun y : ℝ ↦ ψ (y, t))
        ((TestFunction.lineDerivCLM ℝ (1, 0) ψ :
          TestFunction upperHalfPlane ℝ ⊤) (x, t)) x := by
      rw [TestFunction.lineDerivCLM_apply_of_le le_top, hdψ.lineDeriv_eq_fderiv]
      have hp : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
      exact HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ ↦ (y, t)) x hdψ.hasFDerivAt hp
    have h2 : HasDerivAt (fun y : ℝ ↦ φ (-y, t))
        (-((TestFunction.lineDerivCLM ℝ (1, 0) φ :
          TestFunction upperHalfPlane ℝ ⊤) (-x, t))) x := by
      have hbase : HasDerivAt (fun z : ℝ ↦ φ (z, t))
          ((TestFunction.lineDerivCLM ℝ (1, 0) φ :
            TestFunction upperHalfPlane ℝ ⊤) (-x, t)) (-x) := by
        rw [TestFunction.lineDerivCLM_apply_of_le le_top, hdφ.lineDeriv_eq_fderiv]
        have hp : HasDerivAt (fun z : ℝ ↦ (z, t)) (1, 0) (-x) :=
          (hasDerivAt_id (-x)).prodMk (hasDerivAt_const (-x) t)
        exact HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ ↦ (z, t)) (-x) hdφ.hasFDerivAt hp
      exact (hbase.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact h1.unique h2

/-- Exact weak-form PDE and zero-interaction identity on $\{x > 0, t > 0\}$ for the centered
forward rarefaction wave `wᵣ := forwardRarefaction fᵣ θᵣ uᵣ` relative to $u_1 = \max(u_r,
\theta_r)$. -/
theorem integral_forwardRarefaction_weak_eq_zero {fᵣ : ℝ → ℝ} {θᵣ uᵣ : ℝ}
    (hf : ContDiff ℝ 1 fᵣ) (hθ : deriv fᵣ θᵣ = 0)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ))
    (φ : TestFunction upperHalfPlane ℝ ⊤) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ),
      ((forwardRarefaction fᵣ θᵣ uᵣ (x / t) - max uᵣ θᵣ) *
          ((TestFunction.lineDerivCLM ℝ (0, 1) φ :
            TestFunction upperHalfPlane ℝ ⊤) (x, t)) +
        (fᵣ (forwardRarefaction fᵣ θᵣ uᵣ (x / t)) - fᵣ (max uᵣ θᵣ)) *
          ((TestFunction.lineDerivCLM ℝ (1, 0) φ :
            TestFunction upperHalfPlane ℝ ⊤) (x, t))) = 0 := by
  have hback := integral_backwardRarefaction_weak_eq_zero (contDiff_neg_fun hf)
    (by rw [deriv_neg_fun, hθ, neg_zero])
    (strictMonoOn_deriv_neg_of_strictAntiOn hanti)
    (reflectTestFunctionX φ)
  refine Eq.trans ?_ hback
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  let k : ℝ → ℝ := fun y ↦
    (backwardRarefaction (-fᵣ) uᵣ θᵣ (y / t) - max uᵣ θᵣ) *
      ((TestFunction.lineDerivCLM ℝ (0, 1) (reflectTestFunctionX φ) :
        TestFunction upperHalfPlane ℝ ⊤) (y, t)) +
    ((-fᵣ) (backwardRarefaction (-fᵣ) uᵣ θᵣ (y / t)) - (-fᵣ) (max uᵣ θᵣ)) *
      ((TestFunction.lineDerivCLM ℝ (1, 0) (reflectTestFunctionX φ) :
        TestFunction upperHalfPlane ℝ ⊤) (y, t))
  have hneg_int := integral_comp_neg_Ioi (0 : ℝ) k
  rw [neg_zero, integral_Iic_eq_integral_Iio] at hneg_int
  rw [← hneg_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  obtain ⟨hdt, hdx⟩ := lineDeriv_reflectTestFunctionX φ (-x) t
  dsimp only [k, Pi.neg_apply]
  rw [hdt, hdx, neg_neg, show -x / t = -(x / t) by ring,
    ← forwardRarefaction_eq_backwardRarefaction_neg hf hθ hanti (x / t)]
  ring
end Papers.arxiv_2105_14297

end
