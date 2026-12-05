module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation
   in Soma", arXiv:2109.14095 (v1), https://arxiv.org/abs/2109.14095. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2109_14095.Kernels
public import Papers.arxiv_2109_14095.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control Law, Closed-Loop Plant, Target PDE--ODE System, and Lyapunov Functional

Formalization of the boundary feedback control law (`\eqref{real-input}`), the closed-loop
linearized reference error system, the nonlinear backstepping target PDE--ODE system
(`\eqref{tar-PDE}`--`\eqref{tar-ODE}`, `\eqref{F-def}`), and the Lyapunov functional
`\eqref{Vtotal}`--`\eqref{V2-def}` of Cenk Demir, Shumon Koga, and Miroslav Krstic, *Neuron
Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation in Soma*
(`arXiv:2109.14095v1`, `final_CDC_draft.tex`).

## Main declarations

- **Boundary Control Law & Closed-Loop Plant**: `feedbackKernelVec`, `realControlLaw`,
  `IsClosedLoopSol`, `IsClosedLoopSol.toLinearizedErrorSol`,
  `IsClosedLoopSol.hasDerivWithinAt_l`.
- **Target System**: `IsTargetSystemSol`, `IsTargetSystemSol.hasDerivWithinAt_l`,
  `IsTargetSystemSol.hasDerivWithinAt_w_left`, `IsTargetSystemSol.wt_at_boundary`.
- **Lyapunov Functional**: `lyapunovV1`, `lyapunovV2`, `lyapunovV3`, `lyapunovTotal`,
  `lyapunovTotal_nonneg`, `d2_mul_lyapunovV3_le_lyapunovTotal`, `boundary_sq_le_lyapunovTotal`,
  `continuousOn_lyapunovV3`.

## Source correspondence

- Section 3.1 (``--``, lines 349--367): `IsTargetSystemSol`.
- Section 3.3 (``, lines 485--490): `feedbackKernelVec`, `realControlLaw`,
  `IsClosedLoopSol`.
- Section 4.3 (``--``, lines 569--578): `lyapunovV1`, `lyapunovV2`,
  `lyapunovV3`, `lyapunovTotal`.

## Formalization Notes

See `README.md#formalization-notes` for the sign discrepancy in `\eqref{tar-PDE}` (line 350
prints `-\dot{l}(t) F(x, X(t))` whereas differentiation of `\eqref{bkst}` and `\eqref{V1dot-2}`
in Section 4 give `+\dot{l}(t) F(x, X(t))`). `IsTargetSystemSol` uses the consistent `+` sign.
-/

@[expose] public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Boundary Feedback Control Law and Closed-Loop System -/

/-- Feedback kernel vector $p(x)^\top = \phi'(-x) - \gamma \phi(-x)$ from `\eqref{real-input}`
(line 490). -/
noncomputable def feedbackKernelVec (p : AxonParameters) (K : Fin 2 → ℝ) (γ x : ℝ) :
    Fin 2 → ℝ :=
  phiKernelDeriv p K (-x) - γ • phiKernel p K (-x)

/-- Function-level definitional unfolding of `feedbackKernelVec`. -/
theorem feedbackKernelVec_def (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ) :
    feedbackKernelVec p K γ = fun x ↦ phiKernelDeriv p K (-x) - γ • phiKernel p K (-x) := rfl

/-- Pointwise evaluation of `feedbackKernelVec`. -/
theorem feedbackKernelVec_apply (p : AxonParameters) (K : Fin 2 → ℝ) (γ x : ℝ) :
    feedbackKernelVec p K γ x = phiKernelDeriv p K (-x) - γ • phiKernel p K (-x) := rfl

/-- Global continuity of `feedbackKernelVec p K γ`. -/
theorem continuous_feedbackKernelVec (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ) :
    Continuous (feedbackKernelVec p K γ) :=
  ((continuous_phiKernelDeriv p K).comp continuous_neg).sub
    (((continuous_phiKernel p K).comp continuous_neg).const_smul γ)

/-- Boundary feedback control law $U(t)$ from `\eqref{real-input}` (lines 485--487):
$U(t) = (\gamma - \beta / D) u(0, t) - \frac{1}{D} \int_0^{l(t)} (p(x) \cdot B) u(x, t)\, dx
+ p(l(t)) \cdot X(t)$. -/
noncomputable def realControlLaw (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  (γ - p.beta / p.D) * u 0 t -
    (1 / p.D) * (∫ x in (0 : ℝ)..(l t), (feedbackKernelVec p K γ x ⬝ᵥ p.vecB) * u x t) +
    feedbackKernelVec p K γ (l t) ⬝ᵥ X t

/-- Function-level definitional unfolding of `realControlLaw`. -/
theorem realControlLaw_def (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    realControlLaw p K γ u X l = fun t ↦ (γ - p.beta / p.D) * u 0 t -
      (1 / p.D) * (∫ x in (0 : ℝ)..(l t), (feedbackKernelVec p K γ x ⬝ᵥ p.vecB) * u x t) +
      feedbackKernelVec p K γ (l t) ⬝ᵥ X t := rfl

/-- Pointwise evaluation of `realControlLaw`. -/
theorem realControlLaw_apply (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    realControlLaw p K γ u X l t = (γ - p.beta / p.D) * u 0 t -
      (1 / p.D) * (∫ x in (0 : ℝ)..(l t), (feedbackKernelVec p K γ x ⬝ᵥ p.vecB) * u x t) +
      feedbackKernelVec p K γ (l t) ⬝ᵥ X t := rfl

/-- Classical closed-loop solution predicate for the linearized reference error plant
`\eqref{ulin-PDE}`--`\eqref{ulin-ODE}` under the boundary feedback law `\eqref{real-input}`. -/
def IsClosedLoopSol (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (u ux ut uxx uxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) : Prop :=
  IsLinearizedErrorSol p u ux ut uxx uxt X l (realControlLaw p K γ u X l)

/-- Definitional unfolding of `IsClosedLoopSol`. -/
theorem isClosedLoopSol_def (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (u ux ut uxx uxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    IsClosedLoopSol p K γ u ux ut uxx uxt X l =
      IsLinearizedErrorSol p u ux ut uxx uxt X l (realControlLaw p K γ u X l) := rfl

/-- Equivalence characterization of `IsClosedLoopSol`. -/
@[simp, grind =]
theorem isClosedLoopSol_iff (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (u ux ut uxx uxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    IsClosedLoopSol p K γ u ux ut uxx uxt X l ↔
      IsLinearizedErrorSol p u ux ut uxx uxt X l (realControlLaw p K γ u X l) := Iff.rfl

namespace IsClosedLoopSol

/-- Underlying linearized reference error solution. -/
theorem toLinearizedErrorSol {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    IsLinearizedErrorSol p u ux ut uxx uxt X l (realControlLaw p K γ u X l) := h

/-- Classical $C^{2,1}$ regularity of `u` in a closed-loop solution. -/
theorem classicalField {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    IsClassicalAxonFieldOn l u ux ut uxx uxt := h.toLinearizedErrorSol.classicalField

/-- Continuity of the ODE error state `X` on `[0, ∞)`. -/
theorem continuousOn_X {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    ContinuousOn X (Set.Ici 0) := h.toLinearizedErrorSol.continuousOn_X

/-- Strict positivity of `l t` for `t ≥ 0`. -/
theorem l_pos {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    0 < l t := h.toLinearizedErrorSol.l_pos ht

/-- Length deviation identity `l t = p.lS + X t 1` for `t ≥ 0`. -/
theorem l_eq {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    l t = p.lS + X t 1 := h.toLinearizedErrorSol.l_eq ht

/-- Interior PDE for `u` on `spacetimeDomain l`. -/
theorem pde {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeDomain l) :
    ut x t = p.D * uxx x t - p.a * ux x t - p.g * u x t :=
  h.toLinearizedErrorSol.pde hxt

/-- Left boundary feedback condition `ux 0 t = realControlLaw p K γ u X l t` for `t ≥ 0`. -/
theorem bc_left {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    ux 0 t = realControlLaw p K γ u X l t := h.toLinearizedErrorSol.bc_left ht

/-- Right boundary coupling condition `u (l t) t = p.vecC ⬝ᵥ X t` for `t ≥ 0`. -/
theorem bc_right {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    u (l t) t = p.vecC ⬝ᵥ X t := h.toLinearizedErrorSol.bc_right ht

/-- Coupled ODE for `X` on `[0, ∞)`. -/
theorem hasDerivWithinAt_X {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt X (p.matA *ᵥ X t + ux (l t) t • p.vecB) (Set.Ici 0) t :=
  h.toLinearizedErrorSol.hasDerivWithinAt_X ht

/-- Moving-boundary velocity $\dot{l}(t) = r_{\mathrm{g}} X_1(t)$ on `[0, ∞)`. -/
theorem hasDerivWithinAt_l {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt l (p.rG * X t 0) (Set.Ici 0) t :=
  h.toLinearizedErrorSol.hasDerivWithinAt_l ht

end IsClosedLoopSol

/-! ### 2. Nonlinear Backstepping Target PDE--ODE System -/

/-- Classical solution predicate for the nonlinear moving-boundary target PDE--ODE system
(`\eqref{tar-PDE}`--`\eqref{tar-ODE}`, `\eqref{F-def}`) with consistent forcing sign
`+\dot{l}(t) F(x, X(t))` matching the differentiation of `\eqref{bkst}` and `\eqref{V1dot-2}`. -/
def IsTargetSystemSol (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (w wx wt wxx wxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) : Prop :=
  IsClassicalAxonFieldOn l w wx wt wxx wxt ∧ ContinuousOn X (Set.Ici 0) ∧
  (∀ t ≥ 0, 0 < l t) ∧ (∀ t ≥ 0, l t = p.lS + X t 1) ∧
  (∀ x t, (x, t) ∈ spacetimeDomain l →
    wt x t = p.D * wxx x t - p.a * wx x t - p.g * w x t +
      (p.rG * X t 0) * (targetForcingVec p K (x - l t) ⬝ᵥ X t)) ∧
  (∀ t ≥ 0, wx 0 t = γ * w 0 t) ∧ (∀ t ≥ 0, w (l t) t = 0) ∧
  (∀ t ≥ 0, HasDerivWithinAt X (closedLoopMatA p K *ᵥ X t + wx (l t) t • p.vecB) (Set.Ici 0) t)

/-- Definitional unfolding of `IsTargetSystemSol`. -/
theorem isTargetSystemSol_def (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (w wx wt wxx wxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    IsTargetSystemSol p K γ w wx wt wxx wxt X l =
      (IsClassicalAxonFieldOn l w wx wt wxx wxt ∧ ContinuousOn X (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 < l t) ∧ (∀ t ≥ 0, l t = p.lS + X t 1) ∧
      (∀ x t, (x, t) ∈ spacetimeDomain l →
        wt x t = p.D * wxx x t - p.a * wx x t - p.g * w x t +
          (p.rG * X t 0) * (targetForcingVec p K (x - l t) ⬝ᵥ X t)) ∧
      (∀ t ≥ 0, wx 0 t = γ * w 0 t) ∧ (∀ t ≥ 0, w (l t) t = 0) ∧
      (∀ t ≥ 0,
        HasDerivWithinAt X (closedLoopMatA p K *ᵥ X t + wx (l t) t • p.vecB) (Set.Ici 0) t)) :=
  rfl

/-- Equivalence characterization of `IsTargetSystemSol`. -/
theorem isTargetSystemSol_iff (p : AxonParameters) (K : Fin 2 → ℝ) (γ : ℝ)
    (w wx wt wxx wxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    IsTargetSystemSol p K γ w wx wt wxx wxt X l ↔
      IsClassicalAxonFieldOn l w wx wt wxx wxt ∧ ContinuousOn X (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 < l t) ∧ (∀ t ≥ 0, l t = p.lS + X t 1) ∧
      (∀ x t, (x, t) ∈ spacetimeDomain l →
        wt x t = p.D * wxx x t - p.a * wx x t - p.g * w x t +
          (p.rG * X t 0) * (targetForcingVec p K (x - l t) ⬝ᵥ X t)) ∧
      (∀ t ≥ 0, wx 0 t = γ * w 0 t) ∧ (∀ t ≥ 0, w (l t) t = 0) ∧
      (∀ t ≥ 0,
        HasDerivWithinAt X (closedLoopMatA p K *ᵥ X t + wx (l t) t • p.vecB) (Set.Ici 0) t) :=
  Iff.rfl

namespace IsTargetSystemSol

/-- Classical $C^{2,1}$ regularity of `w` in a target-system solution. -/
theorem classicalField {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) :
    IsClassicalAxonFieldOn l w wx wt wxx wxt := h.1

/-- Continuity of the ODE state `X` on `[0, ∞)`. -/
theorem continuousOn_X {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) :
    ContinuousOn X (Set.Ici 0) := h.2.1

/-- Strict positivity of `l t` for `t ≥ 0`. -/
theorem l_pos {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    0 < l t := h.2.2.1 t ht

/-- Length deviation identity `l t = p.lS + X t 1` for `t ≥ 0`. -/
theorem l_eq {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    l t = p.lS + X t 1 := h.2.2.2.1 t ht

/-- Target PDE satisfied by `w` on `spacetimeDomain l`. -/
theorem pde {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeDomain l) :
    wt x t = p.D * wxx x t - p.a * wx x t - p.g * w x t +
      (p.rG * X t 0) * (targetForcingVec p K (x - l t) ⬝ᵥ X t) :=
  h.2.2.2.2.1 x t hxt

/-- Left Robin boundary condition `wx 0 t = γ * w 0 t` (`\eqref{tar-BC1}`). -/
theorem bc_left {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    wx 0 t = γ * w 0 t := h.2.2.2.2.2.1 t ht

/-- Right Dirichlet boundary condition `w (l t) t = 0` (`\eqref{tar-BC2}`). -/
theorem bc_right {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    w (l t) t = 0 := h.2.2.2.2.2.2.1 t ht

/-- Closed-loop target ODE for `X` (`\eqref{tar-ODE}`). -/
theorem hasDerivWithinAt_X {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt X (closedLoopMatA p K *ᵥ X t + wx (l t) t • p.vecB) (Set.Ici 0) t :=
  h.2.2.2.2.2.2.2 t ht

/-- Moving-boundary velocity $\dot{l}(t) = r_{\mathrm{g}} X_1(t)$ on `[0, ∞)` derived from
`l(t) = l_s + X_2(t)` and the target ODE (`closedLoopMatA p K` row 1). -/
theorem hasDerivWithinAt_l {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt l (p.rG * X t 0) (Set.Ici 0) t := by
  have hX1 := (hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_X ht)) 1
  have h1 : (closedLoopMatA p K *ᵥ X t + wx (l t) t • p.vecB) 1 = p.rG * X t 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, AxonParameters.vecB_one, mul_zero,
      add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, closedLoopMatA_one_zero,
      closedLoopMatA_one_one, zero_mul]
  have hl1 : HasDerivWithinAt (fun τ ↦ p.lS + X τ 1) (p.rG * X t 0) (Set.Ici 0) t := by
    refine ((hasDerivWithinAt_const t (Set.Ici 0) p.lS).add hX1).congr_deriv ?_
    simpa [zero_add] using h1
  exact hl1.congr (fun τ hτ ↦ h.l_eq hτ) (h.l_eq ht)

/-- Continuity of `l` on `[0, ∞)`. -/
theorem continuousOn_l {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) :
    ContinuousOn l (Set.Ici 0) :=
  fun _ ht ↦ (h.hasDerivWithinAt_l ht).continuousWithinAt

/-- Left-edge time derivative of `τ ↦ w 0 τ` on `[0, ∞)`. -/
theorem hasDerivWithinAt_w_left {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ w 0 τ) (wt 0 t) (Set.Ici 0) t :=
  h.classicalField.hasDerivWithinAt_left_edge ht
    (eventually_nhdsWithin_of_forall fun _ hτ ↦ (h.l_pos hτ).le)

/-- Moving-boundary time-derivative identity $w_t(l(t), t) + \dot{l}(t) w_x(l(t), t) = 0$
obtained by differentiating `w (l τ) τ = 0` along `τ ∈ [0, ∞)`. -/
theorem wt_at_boundary {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (h : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    wt (l t) t + (p.rG * X t 0) * wx (l t) t = 0 := by
  have hd1 := h.classicalField.hasDerivWithinAt_boundary_comp_of_pos ht (h.l_pos ht)
    (h.hasDerivWithinAt_l ht)
  have hd0 : HasDerivWithinAt (fun τ ↦ w (l τ) τ) 0 (Set.Ici 0) t :=
    (hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)).congr
      (fun τ hτ ↦ h.bc_right hτ) (h.bc_right ht)
  exact (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ hd1 hd0

end IsTargetSystemSol

/-! ### 3. Target-System Lyapunov Functional (`\eqref{Vtotal}`--`\eqref{V2-def}`) -/

/-- First $L^2$ Lyapunov component $V_1(t) = \frac{1}{2} \int_0^{l(t)} w(x, t)^2\, dx$
(`\eqref{Vtotal}`--`\eqref{V2-def}`, line 575). -/
noncomputable def lyapunovV1 (w : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..(l t), w x t ^ 2

/-- Function-level definitional unfolding of `lyapunovV1`. -/
theorem lyapunovV1_def (w : ℝ → ℝ → ℝ) (l : ℝ → ℝ) :
    lyapunovV1 w l = fun t ↦ (1 / 2) * ∫ x in (0 : ℝ)..(l t), w x t ^ 2 := rfl

/-- Pointwise evaluation of `lyapunovV1`. -/
theorem lyapunovV1_apply (w : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    lyapunovV1 w l t = (1 / 2) * ∫ x in (0 : ℝ)..(l t), w x t ^ 2 := rfl

/-- Nonnegativity of `lyapunovV1 w l t` when `0 ≤ l t`. -/
theorem lyapunovV1_nonneg (w : ℝ → ℝ → ℝ) (l : ℝ → ℝ) {t : ℝ} (hl : 0 ≤ l t) :
    0 ≤ lyapunovV1 w l t := by
  rw [lyapunovV1_apply]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg_of_forall hl fun _ ↦ sq_nonneg _)

/-- Second $H^1$ Lyapunov component $V_2(t) = \frac{1}{2} \int_0^{l(t)} w_x(x, t)^2\, dx$
(``, line 576). -/
noncomputable def lyapunovV2 (wx : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..(l t), wx x t ^ 2

/-- Function-level definitional unfolding of `lyapunovV2`. -/
theorem lyapunovV2_def (wx : ℝ → ℝ → ℝ) (l : ℝ → ℝ) :
    lyapunovV2 wx l = fun t ↦ (1 / 2) * ∫ x in (0 : ℝ)..(l t), wx x t ^ 2 := rfl

/-- Pointwise evaluation of `lyapunovV2`. -/
theorem lyapunovV2_apply (wx : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    lyapunovV2 wx l t = (1 / 2) * ∫ x in (0 : ℝ)..(l t), wx x t ^ 2 := rfl

/-- Nonnegativity of `lyapunovV2 wx l t` when `0 ≤ l t`. -/
theorem lyapunovV2_nonneg (wx : ℝ → ℝ → ℝ) (l : ℝ → ℝ) {t : ℝ} (hl : 0 ≤ l t) :
    0 ≤ lyapunovV2 wx l t := by
  rw [lyapunovV2_apply]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg_of_forall hl fun _ ↦ sq_nonneg _)

/-- Quadratic ODE Lyapunov component $V_3(t) = X(t)^\top P X(t)$ (line 577). -/
noncomputable def lyapunovV3 (P : Matrix (Fin 2) (Fin 2) ℝ) (X : ℝ → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  X t ⬝ᵥ (P *ᵥ X t)

/-- Function-level definitional unfolding of `lyapunovV3`. -/
theorem lyapunovV3_def (P : Matrix (Fin 2) (Fin 2) ℝ) (X : ℝ → Fin 2 → ℝ) :
    lyapunovV3 P X = fun t ↦ X t ⬝ᵥ (P *ᵥ X t) := rfl

/-- Pointwise evaluation of `lyapunovV3`. -/
theorem lyapunovV3_apply (P : Matrix (Fin 2) (Fin 2) ℝ) (X : ℝ → Fin 2 → ℝ) (t : ℝ) :
    lyapunovV3 P X t = X t ⬝ᵥ (P *ᵥ X t) := rfl

/-- Nonnegativity of `lyapunovV3 P X t` when `P.PosDef`. -/
theorem lyapunovV3_nonneg {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (X : ℝ → Fin 2 → ℝ) (t : ℝ) :
    0 ≤ lyapunovV3 P X t := by
  rw [lyapunovV3_apply]
  have hdot : 0 ≤ X t ⬝ᵥ X t := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact (mul_nonneg (lambdaMin_pos hP).le hdot).trans
    (lambdaMin_mul_dotProduct_le hP.isHermitian (X t))

/-- Total target-system Lyapunov functional
$V(t) = d_1 V_1(t) + V_2(t) + \frac{\gamma}{2} w(0, t)^2 + d_2 V_3(t)$ (`\eqref{Vtotal}`,
line 570). -/
noncomputable def lyapunovTotal (γ d1 d2 : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  d1 * lyapunovV1 w l t + lyapunovV2 wx l t + (γ / 2) * w 0 t ^ 2 + d2 * lyapunovV3 P X t

/-- Function-level definitional unfolding of `lyapunovTotal`. -/
theorem lyapunovTotal_def (γ d1 d2 : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    lyapunovTotal γ d1 d2 P w wx X l = fun t ↦
      d1 * lyapunovV1 w l t + lyapunovV2 wx l t + (γ / 2) * w 0 t ^ 2 + d2 * lyapunovV3 P X t :=
  rfl

/-- Pointwise evaluation of `lyapunovTotal`. -/
theorem lyapunovTotal_apply (γ d1 d2 : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    lyapunovTotal γ d1 d2 P w wx X l t =
      d1 * lyapunovV1 w l t + lyapunovV2 wx l t + (γ / 2) * w 0 t ^ 2 + d2 * lyapunovV3 P X t :=
  rfl

/-- Nonnegativity of `lyapunovTotal` when `0 ≤ γ`, `0 ≤ d1`, `0 ≤ d2`, `P.PosDef`, and
`0 ≤ l t`. -/
theorem lyapunovTotal_nonneg {γ d1 d2 : ℝ} (hγ : 0 ≤ γ) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ)
    (l : ℝ → ℝ) {t : ℝ} (hl : 0 ≤ l t) :
    0 ≤ lyapunovTotal γ d1 d2 P w wx X l t := by
  rw [lyapunovTotal_apply]
  have h1 : 0 ≤ d1 * lyapunovV1 w l t := mul_nonneg hd1 (lyapunovV1_nonneg w l hl)
  have h2 : 0 ≤ lyapunovV2 wx l t := lyapunovV2_nonneg wx l hl
  have h3 : 0 ≤ (γ / 2) * w 0 t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : 0 ≤ d2 * lyapunovV3 P X t := mul_nonneg hd2 (lyapunovV3_nonneg hP X t)
  linarith

/-- Lower bound `d1 * lyapunovV1 w l t ≤ lyapunovTotal γ d1 d2 P w wx X l t`. -/
theorem d1_mul_lyapunovV1_le_lyapunovTotal {γ d1 d2 : ℝ} (hγ : 0 ≤ γ) (hd2 : 0 ≤ d2)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ)
    (l : ℝ → ℝ) {t : ℝ} (hl : 0 ≤ l t) :
    d1 * lyapunovV1 w l t ≤ lyapunovTotal γ d1 d2 P w wx X l t := by
  rw [lyapunovTotal_apply]
  have h2 : 0 ≤ lyapunovV2 wx l t := lyapunovV2_nonneg wx l hl
  have h3 : 0 ≤ (γ / 2) * w 0 t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : 0 ≤ d2 * lyapunovV3 P X t := mul_nonneg hd2 (lyapunovV3_nonneg hP X t)
  linarith

/-- Lower bound `lyapunovV2 wx l t ≤ lyapunovTotal γ d1 d2 P w wx X l t`. -/
theorem lyapunovV2_le_lyapunovTotal {γ d1 d2 : ℝ} (hγ : 0 ≤ γ) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ)
    (l : ℝ → ℝ) {t : ℝ} (hl : 0 ≤ l t) :
    lyapunovV2 wx l t ≤ lyapunovTotal γ d1 d2 P w wx X l t := by
  rw [lyapunovTotal_apply]
  have h1 : 0 ≤ d1 * lyapunovV1 w l t := mul_nonneg hd1 (lyapunovV1_nonneg w l hl)
  have h3 : 0 ≤ (γ / 2) * w 0 t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : 0 ≤ d2 * lyapunovV3 P X t := mul_nonneg hd2 (lyapunovV3_nonneg hP X t)
  linarith

/-- Lower bound `(γ / 2) * w 0 t ^ 2 ≤ lyapunovTotal γ d1 d2 P w wx X l t`. -/
theorem boundary_sq_le_lyapunovTotal {γ d1 d2 : ℝ} (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ)
    (l : ℝ → ℝ) {t : ℝ} (hl : 0 ≤ l t) :
    (γ / 2) * w 0 t ^ 2 ≤ lyapunovTotal γ d1 d2 P w wx X l t := by
  rw [lyapunovTotal_apply]
  have h1 : 0 ≤ d1 * lyapunovV1 w l t := mul_nonneg hd1 (lyapunovV1_nonneg w l hl)
  have h2 : 0 ≤ lyapunovV2 wx l t := lyapunovV2_nonneg wx l hl
  have h4 : 0 ≤ d2 * lyapunovV3 P X t := mul_nonneg hd2 (lyapunovV3_nonneg hP X t)
  linarith

/-- Lower bound `d2 * lyapunovV3 P X t ≤ lyapunovTotal γ d1 d2 P w wx X l t`. -/
theorem d2_mul_lyapunovV3_le_lyapunovTotal {γ d1 d2 : ℝ} (hγ : 0 ≤ γ) (hd1 : 0 ≤ d1)
    (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (l : ℝ → ℝ) {t : ℝ} (hl : 0 ≤ l t) :
    d2 * lyapunovV3 P X t ≤ lyapunovTotal γ d1 d2 P w wx X l t := by
  rw [lyapunovTotal_apply]
  have h1 : 0 ≤ d1 * lyapunovV1 w l t := mul_nonneg hd1 (lyapunovV1_nonneg w l hl)
  have h2 : 0 ≤ lyapunovV2 wx l t := lyapunovV2_nonneg wx l hl
  have h3 : 0 ≤ (γ / 2) * w 0 t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Continuity of `lyapunovV3 P X` on `[0, ∞)` when `X` is continuous on `[0, ∞)`. -/
theorem continuousOn_lyapunovV3 (P : Matrix (Fin 2) (Fin 2) ℝ) {X : ℝ → Fin 2 → ℝ}
    (hX : ContinuousOn X (Set.Ici 0)) :
    ContinuousOn (lyapunovV3 P X) (Set.Ici 0) := by
  have hPmul : Continuous (fun v : Fin 2 → ℝ ↦ P *ᵥ v) := by
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))
  have hquad : Continuous (fun v : Fin 2 → ℝ ↦ v ⬝ᵥ (P *ᵥ v)) :=
    continuous_id.dotProduct hPmul
  exact hquad.comp_continuousOn hX

end Papers.arxiv_2109_14095

end
