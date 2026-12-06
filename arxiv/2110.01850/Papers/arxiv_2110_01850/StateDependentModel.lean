module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony R. Humphries, Bernd Krauskopf,
   Stefan Ruschel, Jan Sieber, "Nonlinear effects of instantaneous and delayed state dependence
   in a delayed feedback loop", arXiv:2110.01850 (arXiv:2110.01850v3),
   https://arxiv.org/abs/2110.01850, DOI: https://doi.org/10.3934/dcdsb.2022042. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Scalar State-Dependent Delay Differential Equation Model and Functional Regularity

Mathematical formulation of the scalar delay differential equations with instantaneous and
state-dependent delayed feedback studied by Humphries, Krauskopf, Ruschel, and Sieber
(`arXiv:2110.01850v3`), together with time-and-state rescaling equivalences, history-segment
functional representation on $C([-\tau_{\max}, 0], \mathbb{R})$, failure of Fréchet
differentiability and local Lipschitz continuity on $C^0$, directional differentiability at $0$
along $C^1$ rays, and the compatible $C^1$ solution manifold $C^1_{\mathrm{comp}}$, formalized
under standard Lean axioms.

## Main declarations

* Linear & unscaled state-dependent scalar DDEs:
  `IsLinearDDESol`, `isLinearDDESol_def`, `isLinearDDESol_iff`,
  `isLinearDDESol_zero`, `isLinearDDESol_rescale_iff`,
  `IsUnscaledSDDDESol`, `isUnscaledSDDDESol_def`, `isUnscaledSDDDESol_iff`,
  `isUnscaledSDDDESol_zero`.
* Rescaled state-dependent DDE & history-segment RHS:
  `sdDDERHS`, `sdDDERHS_def`, `sdDDERHS_apply`, `sdDDERHS_zero`,
  `IsSDDDESol`, `isSDDDESol_def`, `isSDDDESol_iff`, `isSDDDESol_zero`,
  `isSDDDESol_const_of_add_eq_zero`,
  `IsForwardSDDDESol`, `isForwardSDDDESol_def`, `isForwardSDDDESol_iff`,
  `IsSDDDESol.isForwardSDDDESol`,
  `sdDDERHS_historySegment`, `isSDDDESol_iff_historySegment`,
  `isUnscaledSDDDESol_iff_isSDDDESol`, `isSDDDESol_iff_isUnscaledSDDDESol`.
* Genuine Banach-space functional on $C([-\tau_{\max}, 0], \mathbb{R})$ & $C^0$ irregularity:
  `sdDDEContFunctional`, `sdDDEContFunctional_def`, `sdDDEContFunctional_apply`,
  `sdDDEContFunctional_zero`, `sdDDEContFunctional_eq_of_causal`,
  `sdDDEContFunctional_eq_sdDDERHS_of_causal`,
  `not_differentiableAt_sdDDEContFunctional_zero`,
  `not_lipschitzOnWith_sdDDEContFunctional_ball_zero`.
* Directional derivative along $C^1$ rays & compatible $C^1$ manifold $C^1_{\mathrm{comp}}$:
  `hasDerivAt_sdDDEContFunctional_smul_zero`,
  `IsCompatibleC1History`, `isCompatibleC1History_def`, `isCompatibleC1History_iff`,
  `isCompatibleC1History_iff_contFunctional`, `isCompatibleC1History_zero`,
  `isCompatibleC1History_const_of_add_eq_zero`,
  `IsSDDDESol.isCompatibleC1History_historySegment`.

## Source correspondence

- Source file: `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`), Section 1.
- Eq. (1): `IsLinearDDESol`, `isLinearDDESol_rescale_iff`.
- Eq. (2): `IsUnscaledSDDDESol`, `isUnscaledSDDDESol_iff_isSDDDESol`,
  `isSDDDESol_iff_isUnscaledSDDDESol`.
- Eq. (3): `IsSDDDESol`, `IsForwardSDDDESol`,
  `IsSDDDESol.isForwardSDDDESol`, `isSDDDESol_const_of_add_eq_zero`.
- Eq. (4): `sdDDERHS`, `sdDDERHS_historySegment`,
  `isSDDDESol_iff_historySegment`, `sdDDEContFunctional`,
  `sdDDEContFunctional_eq_of_causal`, `sdDDEContFunctional_eq_sdDDERHS_of_causal`.
- Section 1 ($C^0$ non-differentiability, non-local-Lipschitz irregularity, directional
  differentiability along $C^1$ histories, and $C^1_{\mathrm{comp}}$):
  `not_differentiableAt_sdDDEContFunctional_zero`,
  `not_lipschitzOnWith_sdDDEContFunctional_ball_zero`,
  `hasDerivAt_sdDDEContFunctional_smul_zero`, `IsCompatibleC1History`,
  `isCompatibleC1History_const_of_add_eq_zero`,
  `IsSDDDESol.isCompatibleC1History_historySegment`.
-/

public section

namespace Papers.arxiv_2110_01850

open Filter Metric ODE Real Set
open scoped NNReal Topology

section LinearAndRescaledEquations

/-- Global classical solution of the scalar linear delay differential equation
$u'(t) = \alpha u(t) + \beta u(t - \tau)$ on $\mathbb{R}$. -/
def IsLinearDDESol (α β τ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (α * u t + β * u (t - τ)) t

lemma isLinearDDESol_def (α β τ : ℝ) (u : ℝ → ℝ) :
    IsLinearDDESol α β τ u = ∀ t : ℝ, HasDerivAt u (α * u t + β * u (t - τ)) t := by rfl

@[simp] lemma isLinearDDESol_iff (α β τ : ℝ) (u : ℝ → ℝ) :
    IsLinearDDESol α β τ u ↔ ∀ t : ℝ, HasDerivAt u (α * u t + β * u (t - τ)) t := by rfl

/-- The identically zero function solves $u'(t) = \alpha u(t) + \beta u(t - \tau)$. -/
theorem isLinearDDESol_zero (α β τ : ℝ) : IsLinearDDESol α β τ 0 := fun _ ↦ by simp

/-- Time-unit rescaling equivalence for $u'(t) = \alpha u(t) + \beta u(t - \tau)$ when
$\tau > 0$: $u$ solves the delay-$\tau$ equation if and only if $s \mapsto u(\tau s)$ solves the
unit-delay equation with coefficients $(\tau \alpha, \tau \beta)$. -/
theorem isLinearDDESol_rescale_iff {α β τ : ℝ} (hτ : 0 < τ) (u : ℝ → ℝ) :
    IsLinearDDESol α β τ u ↔
      IsLinearDDESol (τ * α) (τ * β) 1 (fun s ↦ u (τ * s)) := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  constructor
  · intro hu s
    have hcomp := (hu (τ * s)).comp s (((hasDerivAt_id s).const_mul τ).congr_deriv (mul_one τ))
    have harg : τ * s - τ = τ * (s - 1) := by ring
    rw [harg] at hcomp
    exact hcomp.congr_deriv (by ring)
  · intro hv t
    have hcomp := (hv (τ⁻¹ * t)).comp t
      (((hasDerivAt_id t).const_mul τ⁻¹).congr_deriv (mul_one τ⁻¹))
    have hfun : ((fun s ↦ u (τ * s)) ∘ fun x ↦ τ⁻¹ * x) = u := by
      ext x
      simp [Function.comp_apply, mul_inv_cancel_left₀ hτ0]
    have h0 : τ * (τ⁻¹ * t) = t := mul_inv_cancel_left₀ hτ0 t
    have h1 : τ * (τ⁻¹ * t - 1) = t - τ := by
      calc τ * (τ⁻¹ * t - 1) = τ * (τ⁻¹ * t) - τ := by ring
        _ = t - τ := by rw [h0]
    rw [hfun] at hcomp
    dsimp only at hcomp
    rw [h0, h1] at hcomp
    refine hcomp.congr_deriv ?_
    calc ((τ * α) * u t + (τ * β) * u (t - τ)) * τ⁻¹
      _ = (τ * τ⁻¹) * (α * u t + β * u (t - τ)) := by ring
      _ = α * u t + β * u (t - τ) := by rw [mul_inv_cancel₀ hτ0, one_mul]

/-- Global classical solution of the unscaled scalar state-dependent delay differential equation
$U'(T) = \alpha U(T) + \beta U(T - a - \eta U(T - b))$ on $\mathbb{R}$. -/
def IsUnscaledSDDDESol (α β a η b : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, HasDerivAt U (α * U T + β * U (T - a - η * U (T - b))) T

lemma isUnscaledSDDDESol_def (α β a η b : ℝ) (U : ℝ → ℝ) :
    IsUnscaledSDDDESol α β a η b U =
      ∀ T : ℝ, HasDerivAt U (α * U T + β * U (T - a - η * U (T - b))) T := by rfl

@[simp] lemma isUnscaledSDDDESol_iff (α β a η b : ℝ) (U : ℝ → ℝ) :
    IsUnscaledSDDDESol α β a η b U ↔
      ∀ T : ℝ, HasDerivAt U (α * U T + β * U (T - a - η * U (T - b))) T := by rfl

/-- The identically zero function solves $U'(T) = \alpha U(T) + \beta U(T - a - \eta U(T - b))$. -/
theorem isUnscaledSDDDESol_zero (α β a η b : ℝ) : IsUnscaledSDDDESol α β a η b 0 := fun _ ↦ by
  simp

/-- Right-hand side functional $f(\phi) = \alpha \phi(0) + \beta \phi(-1 - \phi(-b))$ of the
dimensionless scalar state-dependent delay differential equation on $\mathbb{R} \to \mathbb{R}$. -/
def sdDDERHS (α β b : ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  α * ϕ 0 + β * ϕ (-1 - ϕ (-b))

lemma sdDDERHS_def (α β b : ℝ) (ϕ : ℝ → ℝ) :
    sdDDERHS α β b ϕ = α * ϕ 0 + β * ϕ (-1 - ϕ (-b)) := by rfl

@[simp] lemma sdDDERHS_apply (α β b : ℝ) (ϕ : ℝ → ℝ) :
    sdDDERHS α β b ϕ = α * ϕ 0 + β * ϕ (-1 - ϕ (-b)) := by rfl

/-- Evaluating `sdDDERHS` at the zero history returns $0$. -/
theorem sdDDERHS_zero (α β b : ℝ) : sdDDERHS α β b 0 = 0 := by simp

/-- Global classical solution of the dimensionless state-dependent delay differential equation
$u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ on $\mathbb{R}$. -/
def IsSDDDESol (α β b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (α * u t + β * u (t - 1 - u (t - b))) t

lemma isSDDDESol_def (α β b : ℝ) (u : ℝ → ℝ) :
    IsSDDDESol α β b u = ∀ t : ℝ, HasDerivAt u (α * u t + β * u (t - 1 - u (t - b))) t := by rfl

@[simp] lemma isSDDDESol_iff (α β b : ℝ) (u : ℝ → ℝ) :
    IsSDDDESol α β b u ↔ ∀ t : ℝ, HasDerivAt u (α * u t + β * u (t - 1 - u (t - b))) t := by rfl

/-- The identically zero function solves $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$. -/
theorem isSDDDESol_zero (α β b : ℝ) : IsSDDDESol α β b 0 := fun _ ↦ by simp

/-- Along the zero-eigenvalue locus $\alpha + \beta = 0$, every constant function $u \equiv c$ is a
global solution of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$. -/
theorem isSDDDESol_const_of_add_eq_zero {α β : ℝ} (hαβ : α + β = 0) (b c : ℝ) :
    IsSDDDESol α β b (fun _ ↦ c) := fun t ↦ by
  have hsum : α * c + β * c = 0 := by linear_combination c * hαβ
  simpa [hsum] using hasDerivAt_const t c

/-- Forward-time solution of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ for $t \ge 0$,
continuous on $[-\tau_0, \infty)$ and right-differentiable at every $t \ge 0$. -/
def IsForwardSDDDESol (α β b τ₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Ici (-τ₀)) ∧
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (α * u t + β * u (t - 1 - u (t - b))) (Set.Ici t) t

lemma isForwardSDDDESol_def (α β b τ₀ : ℝ) (u : ℝ → ℝ) :
    IsForwardSDDDESol α β b τ₀ u =
      (ContinuousOn u (Set.Ici (-τ₀)) ∧
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt u (α * u t + β * u (t - 1 - u (t - b))) (Set.Ici t) t) := by rfl

@[simp] lemma isForwardSDDDESol_iff (α β b τ₀ : ℝ) (u : ℝ → ℝ) :
    IsForwardSDDDESol α β b τ₀ u ↔
      ContinuousOn u (Set.Ici (-τ₀)) ∧
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt u (α * u t + β * u (t - 1 - u (t - b))) (Set.Ici t) t := by rfl

/-- Every global two-sided solution of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ restricts
to a forward solution on $[-\tau_0, \infty)$ for any $\tau_0 \in \mathbb{R}$. -/
theorem IsSDDDESol.isForwardSDDDESol {α β b τ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsSDDDESol α β b u) : IsForwardSDDDESol α β b τ₀ u :=
  ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt).continuousOn,
    fun t _ ↦ (hu t).hasDerivWithinAt⟩

/-- Evaluating `sdDDERHS` on the history segment $u_t$ reproduces the state-dependent feedback
$\alpha u(t) + \beta u(t - 1 - u(t - b))$. -/
theorem sdDDERHS_historySegment (α β b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    sdDDERHS α β b (ODE.historySegment u t) = α * u t + β * u (t - 1 - u (t - b)) := by
  simp only [sdDDERHS_apply, ODE.historySegment_apply, add_zero]
  congr 2
  have hb : t + -b = t - b := by ring
  rw [hb]
  congr 1
  ring

/-- History-segment formulation $u'(t) = f(u_t)$ of the dimensionless state-dependent DDE. -/
theorem isSDDDESol_iff_historySegment (α β b : ℝ) (u : ℝ → ℝ) :
    IsSDDDESol α β b u ↔ ∀ t : ℝ, HasDerivAt u (sdDDERHS α β b (ODE.historySegment u t)) t := by
  simp only [isSDDDESol_iff, sdDDERHS_historySegment]

/-- Bidirectional rescaling equivalence between the dimensional state-dependent DDE
$U'(T) = \alpha U(T) + \beta U(T - a - \eta U(T - b))$ and the dimensionless equation for
$u(t) = (\eta / a) U(a t)$ when $a > 0$ and $\eta > 0$. -/
theorem isUnscaledSDDDESol_iff_isSDDDESol {α β a η b : ℝ} (ha : 0 < a) (hη : 0 < η)
    (U : ℝ → ℝ) :
    IsUnscaledSDDDESol α β a η b U ↔
      IsSDDDESol (a * α) (a * β) (b / a) (fun t ↦ (η / a) * U (a * t)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hη0 : η ≠ 0 := hη.ne'
  constructor
  · intro hU t
    have hinner : HasDerivAt (fun s ↦ U (a * s))
        ((α * U (a * t) + β * U (a * t - a - η * U (a * t - b))) * a) t :=
      (hU (a * t)).comp t (((hasDerivAt_id t).const_mul a).congr_deriv (mul_one a))
    have hmul := hinner.const_mul (η / a)
    have hba : a * (t - b / a) = a * t - b := by field_simp
    have hdelay : a * (t - 1 - η / a * U (a * (t - b / a))) =
        a * t - a - η * U (a * t - b) := by
      rw [hba]
      field_simp
    rw [← hdelay] at hmul
    refine hmul.congr_deriv ?_
    field_simp
  · intro hu T
    let v : ℝ → ℝ := fun t ↦ (η / a) * U (a * t)
    have hinner : HasDerivAt (fun s ↦ v (s / a))
        (((a * α) * v (T / a) + (a * β) * v (T / a - 1 - v (T / a - b / a))) * a⁻¹) T := by
      have hd : HasDerivAt (fun s : ℝ ↦ s / a) a⁻¹ T := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id T).mul_const a⁻¹
      exact (Function.comp_def v (fun s : ℝ ↦ s / a)) ▸ (hu (T / a)).comp T hd
    have hmul := hinner.const_mul (a / η)
    have hfun : (fun x ↦ (a / η) * v (x / a)) = U := by
      ext x
      dsimp only [v]
      have hx : a * (x / a) = x := mul_div_cancel₀ x ha0
      rw [hx]
      field_simp
    have hvT : v (T / a) = (η / a) * U T := by
      dsimp only [v]
      rw [mul_div_cancel₀ T ha0]
    have hvB : v (T / a - b / a) = (η / a) * U (T - b) := by
      dsimp only [v]
      have harg : a * (T / a - b / a) = T - b := by field_simp
      rw [harg]
    have hvDelay : v (T / a - 1 - v (T / a - b / a)) =
        (η / a) * U (T - a - η * U (T - b)) := by
      rw [hvB]
      dsimp only [v]
      have harg : a * (T / a - 1 - η / a * U (T - b)) = T - a - η * U (T - b) := by
        field_simp
      rw [harg]
    rw [hfun, hvT, hvDelay] at hmul
    refine hmul.congr_deriv ?_
    field_simp

/-- Inverse parameter-and-state rescaling equivalence expressing solutions $u$ of the dimensionless
equation $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ via $U(T) = (a / \eta) u(T / a)$ for
$a > 0$ and $\eta > 0$. -/
theorem isSDDDESol_iff_isUnscaledSDDDESol {α β a η b : ℝ} (ha : 0 < a) (hη : 0 < η)
    (u : ℝ → ℝ) :
    IsSDDDESol α β b u ↔
      IsUnscaledSDDDESol (α / a) (β / a) a η (a * b) (fun T ↦ (a / η) * u (T / a)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hη0 : η ≠ 0 := hη.ne'
  rw [isUnscaledSDDDESol_iff_isSDDDESol ha hη]
  have hα : a * (α / a) = α := mul_div_cancel₀ α ha0
  have hβ : a * (β / a) = β := mul_div_cancel₀ β ha0
  have hb : a * b / a = b := mul_div_cancel_left₀ b ha0
  have hu : (fun t ↦ η / a * (a / η * u (a * t / a))) = u := by
    ext t
    rw [mul_div_cancel_left₀ t ha0]
    field_simp
  rw [hα, hβ, hb, hu]

end LinearAndRescaledEquations

section BanachSpaceFunctional

/-- Right-hand side functional of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ defined on the
Banach space $C([-\tau_{\max}, 0], \mathbb{R})$ via metric projection onto $[-\tau_{\max}, 0]$; it
agrees with $\alpha \phi(0) + \beta \phi(-1 - \phi(-b))$ whenever $b \in [0, \tau_{\max}]$ and the
state-dependent delay $1 + \phi(-b)$ lies in $[0, \tau_{\max}]$. -/
noncomputable def sdDDEContFunctional (α β b τ_max : ℝ) (hτ : 0 ≤ τ_max)
    (ϕ : C(Set.Icc (-τ_max) 0, ℝ)) : ℝ :=
  α * ϕ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ +
    β * ϕ (Set.projIcc (-τ_max) 0 (neg_nonpos.mpr hτ)
      (-1 - ϕ (Set.projIcc (-τ_max) 0 (neg_nonpos.mpr hτ) (-b))))

lemma sdDDEContFunctional_def (α β b τ_max : ℝ) (hτ : 0 ≤ τ_max)
    (ϕ : C(Set.Icc (-τ_max) 0, ℝ)) :
    sdDDEContFunctional α β b τ_max hτ ϕ =
      α * ϕ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ +
        β * ϕ (Set.projIcc (-τ_max) 0 (neg_nonpos.mpr hτ)
          (-1 - ϕ (Set.projIcc (-τ_max) 0 (neg_nonpos.mpr hτ) (-b)))) := by rfl

@[simp] lemma sdDDEContFunctional_apply (α β b τ_max : ℝ) (hτ : 0 ≤ τ_max)
    (ϕ : C(Set.Icc (-τ_max) 0, ℝ)) :
    sdDDEContFunctional α β b τ_max hτ ϕ =
      α * ϕ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ +
        β * ϕ (Set.projIcc (-τ_max) 0 (neg_nonpos.mpr hτ)
          (-1 - ϕ (Set.projIcc (-τ_max) 0 (neg_nonpos.mpr hτ) (-b)))) := by rfl

/-- `sdDDEContFunctional` maps the zero history in $C([-\tau_{\max}, 0], \mathbb{R})$ to $0$. -/
theorem sdDDEContFunctional_zero (α β b τ_max : ℝ) (hτ : 0 ≤ τ_max) :
    sdDDEContFunctional α β b τ_max hτ 0 = 0 := by simp

/-- On causal histories satisfying $b \in [0, \tau_{\max}]$ and
$1 + \phi(-b) \in [0, \tau_{\max}]$, `sdDDEContFunctional` evaluates without clamping as
$\alpha \phi(0) + \beta \phi(-1 - \phi(-b))$. -/
theorem sdDDEContFunctional_eq_of_causal {α β b τ_max : ℝ} (hτ : 0 ≤ τ_max)
    (ϕ : C(Set.Icc (-τ_max) 0, ℝ)) (hb : b ∈ Set.Icc 0 τ_max)
    (hcausal : 1 + ϕ ⟨-b, ⟨neg_le_neg hb.2, neg_nonpos.mpr hb.1⟩⟩ ∈ Set.Icc 0 τ_max) :
    sdDDEContFunctional α β b τ_max hτ ϕ =
      α * ϕ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ +
        β * ϕ ⟨-1 - ϕ ⟨-b, ⟨neg_le_neg hb.2, neg_nonpos.mpr hb.1⟩⟩,
          ⟨by linarith [hcausal.2], by linarith [hcausal.1]⟩⟩ := by
  have hnb : -b ∈ Set.Icc (-τ_max) 0 := ⟨neg_le_neg hb.2, neg_nonpos.mpr hb.1⟩
  have hproj_b : Set.projIcc (-τ_max) 0 (neg_nonpos.mpr hτ) (-b) = ⟨-b, hnb⟩ :=
    Set.projIcc_of_mem (neg_nonpos.mpr hτ) hnb
  have hdel : -1 - ϕ ⟨-b, hnb⟩ ∈ Set.Icc (-τ_max) 0 :=
    ⟨by linarith [hcausal.2], by linarith [hcausal.1]⟩
  rw [sdDDEContFunctional_def, hproj_b, Set.projIcc_of_mem (neg_nonpos.mpr hτ) hdel]

/-- If $\phi_{\mathrm{ext}} \colon \mathbb{R} \to \mathbb{R}$ extends $\phi \in
C([-\tau_{\max}, 0], \mathbb{R})$ with $b \in [0, \tau_{\max}]$ and
$1 + \phi_{\mathrm{ext}}(-b) \in [0, \tau_{\max}]$, then `sdDDEContFunctional` coincides with
`sdDDERHS` applied to $\phi_{\mathrm{ext}}$. -/
theorem sdDDEContFunctional_eq_sdDDERHS_of_causal {α β b τ_max : ℝ} (hτ : 0 ≤ τ_max)
    (ϕ : C(Set.Icc (-τ_max) 0, ℝ)) (ϕ_ext : ℝ → ℝ)
    (hϕ : ∀ x : Set.Icc (-τ_max) 0, ϕ x = ϕ_ext x) (hb : b ∈ Set.Icc 0 τ_max)
    (hcausal : 1 + ϕ_ext (-b) ∈ Set.Icc 0 τ_max) :
    sdDDEContFunctional α β b τ_max hτ ϕ = sdDDERHS α β b ϕ_ext := by
  have hcausal' : 1 + ϕ ⟨-b, ⟨neg_le_neg hb.2, neg_nonpos.mpr hb.1⟩⟩ ∈ Set.Icc 0 τ_max := by
    rwa [hϕ ⟨-b, ⟨neg_le_neg hb.2, neg_nonpos.mpr hb.1⟩⟩]
  rw [sdDDEContFunctional_eq_of_causal hτ ϕ hb hcausal', hϕ, hϕ]
  simp only [sdDDERHS_apply]
  rw [hϕ ⟨-b, ⟨neg_le_neg hb.2, neg_nonpos.mpr hb.1⟩⟩]

private noncomputable def oscWave (c₀ ε Ω θ : ℝ) : ℝ :=
  c₀ + ε * Real.sin (Ω * (θ + 1))

private noncomputable def oscContMap {τ_max : ℝ} (_hτ : 0 ≤ τ_max) (c₀ ε Ω : ℝ) :
    C(Set.Icc (-τ_max) 0, ℝ) :=
  ⟨fun x ↦ oscWave c₀ ε Ω x.1, by unfold oscWave; fun_prop⟩

private lemma norm_oscContMap_le {τ_max : ℝ} (hτ : 0 ≤ τ_max) (c₀ ε Ω : ℝ) :
    ‖oscContMap hτ c₀ ε Ω‖ ≤ |c₀| + |ε| := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  change |c₀ + ε * Real.sin (Ω * (x.1 + 1))| ≤ |c₀| + |ε|
  calc |c₀ + ε * Real.sin (Ω * (x.1 + 1))|
    _ ≤ |c₀| + |ε * Real.sin (Ω * (x.1 + 1))| := abs_add_le _ _
    _ = |c₀| + |ε| * |Real.sin (Ω * (x.1 + 1))| := by rw [abs_mul]
    _ ≤ |c₀| + |ε| * 1 := by gcongr; exact Real.abs_sin_le_one _
    _ = |c₀| + |ε| := by ring

private lemma sdDDEContFunctional_oscContMap {α β b τ_max : ℝ} (hτ : 0 ≤ τ_max)
    (hb : b ∈ Set.Icc 0 τ_max) (δ ε Ω : ℝ) (hδ : 1 + δ ∈ Set.Icc 0 τ_max) :
    sdDDEContFunctional α β b τ_max hτ (oscContMap hτ (δ - ε * Real.sin (Ω * (1 - b))) ε Ω) =
      α * (δ - ε * Real.sin (Ω * (1 - b)) + ε * Real.sin Ω) +
        β * (δ - ε * Real.sin (Ω * (1 - b)) + ε * Real.sin (Ω * (-δ))) := by
  let c₀ := δ - ε * Real.sin (Ω * (1 - b))
  have hnb : oscWave c₀ ε Ω (-b) = δ := by
    dsimp only [oscWave, c₀]
    have harg : -b + 1 = 1 - b := by ring
    rw [harg]
    ring
  have hcausal : 1 + oscWave c₀ ε Ω (-b) ∈ Set.Icc 0 τ_max := by rwa [hnb]
  rw [sdDDEContFunctional_eq_sdDDERHS_of_causal hτ _ (oscWave c₀ ε Ω) (fun _ ↦ rfl) hb hcausal]
  dsimp only [sdDDERHS]
  rw [hnb]
  dsimp only [oscWave, c₀]
  have h0 : Ω * ((0 : ℝ) + 1) = Ω := by ring
  have hd : (-1 - δ) + 1 = -δ := by ring
  rw [h0, hd]

/-- For $\tau_{\max} > 1$, $b \in [0, \tau_{\max}]$, and $\beta \ne 0$, the state-dependent DDE
functional `sdDDEContFunctional` on $C([-\tau_{\max}, 0], \mathbb{R})$ is not Fréchet
differentiable at $0$. -/
theorem not_differentiableAt_sdDDEContFunctional_zero {α β b τ_max : ℝ}
    (hτ1 : 1 < τ_max) (hb : b ∈ Set.Icc 0 τ_max) (hβ : β ≠ 0) :
    ¬ DifferentiableAt ℝ (sdDDEContFunctional α β b τ_max (by linarith)) 0 := by
  have hτ : 0 ≤ τ_max := by linarith
  let f := sdDDEContFunctional α β b τ_max hτ
  intro hd
  let L := fderiv ℝ f 0
  have hf : HasFDerivAt f L 0 := hd.hasFDerivAt
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  have ho : ∀ᶠ x in 𝓝 (0 : C(Set.Icc (-τ_max) 0, ℝ)),
      ‖f x - f 0 - L (x - 0)‖ ≤ (|β| / 4) * ‖x - 0‖ :=
    hf.isLittleO.def (by positivity)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp ho
  let m := min 1 (τ_max - 1)
  have hm : 0 < m := lt_min zero_lt_one (sub_pos.mpr hτ1)
  let ε := min (δ₀ / 4) (m / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_δ₀ : 3 * ε < δ₀ := by
    have hle : ε ≤ δ₀ / 4 := min_le_left _ _
    linarith
  have hε_m : ε ≤ m / 2 := min_le_right _ _
  have hε1 : ε ≤ 1 / 2 := by
    have hm1 : m ≤ 1 := min_le_left _ _
    linarith
  have hετ : ε ≤ (τ_max - 1) / 2 := by
    have hmτ : m ≤ τ_max - 1 := min_le_right _ _
    linarith
  let Ω := Real.pi / (2 * ε)
  let s := Real.sin (Ω * (1 - b))
  let h := oscContMap hτ (-ε - ε * s) ε Ω
  have hnorm : ‖h‖ ≤ 3 * ε := by
    have hc₀ : |-ε - ε * s| ≤ 2 * ε := by
      calc |-ε - ε * s| = |-(ε + ε * s)| := by ring_nf
        _ = |ε + ε * s| := abs_neg _
        _ ≤ |ε| + |ε * s| := abs_add_le _ _
        _ = ε + ε * |s| := by rw [abs_mul, abs_of_pos hε]
        _ ≤ ε + ε * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = 2 * ε := by ring
    calc ‖h‖ ≤ |-ε - ε * s| + |ε| := norm_oscContMap_le hτ _ _ _
      _ ≤ 2 * ε + ε := by rw [abs_of_pos hε]; linarith
      _ = 3 * ε := by ring
  have hh_lt : dist h 0 < δ₀ := by
    rw [dist_zero_right]
    exact hnorm.trans_lt hε_δ₀
  have hnh_lt : dist (-h) 0 < δ₀ := by
    rw [dist_zero_right, norm_neg]
    exact hnorm.trans_lt hε_δ₀
  have hb1 : ‖f h - L h‖ ≤ (|β| / 4) * ‖h‖ := by
    simpa [f, sdDDEContFunctional_zero] using hball hh_lt
  have hb2 : ‖f (-h) + L h‖ ≤ (|β| / 4) * ‖h‖ := by
    simpa [f, sdDDEContFunctional_zero, map_neg, sub_neg_eq_add] using hball hnh_lt
  have hsum_upper : ‖f h + f (-h)‖ ≤ (3 / 2) * |β| * ε := by
    calc ‖f h + f (-h)‖ = ‖(f h - L h) + (f (-h) + L h)‖ := by ring_nf
      _ ≤ ‖f h - L h‖ + ‖f (-h) + L h‖ := norm_add_le _ _
      _ ≤ (|β| / 4) * ‖h‖ + (|β| / 4) * ‖h‖ := add_le_add hb1 hb2
      _ = (|β| / 2) * ‖h‖ := by ring
      _ ≤ (|β| / 2) * (3 * ε) := by gcongr
      _ = (3 / 2) * |β| * ε := by ring
  have hfh : f h = α * (-ε - ε * s + ε * Real.sin Ω) + β * (-ε - ε * s + ε) := by
    have hΩε : Ω * (-(-ε)) = Real.pi / 2 := by
      dsimp only [Ω]
      field_simp [hε.ne']
    have hval := sdDDEContFunctional_oscContMap (α := α) (β := β) hτ hb (-ε) ε Ω
      ⟨by linarith, by linarith⟩
    rw [hΩε, Real.sin_pi_div_two] at hval
    simpa [f, h, s] using hval
  have hnegh_eq : -h = oscContMap hτ (ε - (-ε) * s) (-ε) Ω := by
    ext x
    change -((-ε - ε * s) + ε * Real.sin (Ω * (x.1 + 1))) =
      (ε - (-ε) * s) + (-ε) * Real.sin (Ω * (x.1 + 1))
    ring
  have hfnh : f (-h) = α * (ε + ε * s - ε * Real.sin Ω) + β * (ε + ε * s + ε) := by
    change sdDDEContFunctional α β b τ_max hτ (-h) = _
    rw [hnegh_eq]
    have hΩε : Ω * (-ε) = -(Real.pi / 2) := by
      dsimp only [Ω]
      field_simp [hε.ne']
    have hval := sdDDEContFunctional_oscContMap (α := α) (β := β) hτ hb ε (-ε) Ω
      ⟨by linarith, by linarith⟩
    rw [hΩε, Real.sin_neg, Real.sin_pi_div_two] at hval
    convert hval using 1
    ring
  have hsum_exact : ‖f h + f (-h)‖ = 2 * |β| * ε := by
    have hadd : f h + f (-h) = 2 * β * ε := by
      rw [hfh, hfnh]
      ring
    rw [hadd, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hε]
  rw [hsum_exact] at hsum_upper
  nlinarith

/-- For $\tau_{\max} > 1$, $b \in [0, \tau_{\max}]$, $\beta \ne 0$, and any radius $r > 0$ and
constant $K \ge 0$, `sdDDEContFunctional` fails to be $K$-Lipschitz on the open ball $B(0, r)
\subseteq C([-\tau_{\max}, 0], \mathbb{R})$. -/
theorem not_lipschitzOnWith_sdDDEContFunctional_ball_zero {α β b τ_max : ℝ}
    (hτ1 : 1 < τ_max) (hb : b ∈ Set.Icc 0 τ_max) (hβ : β ≠ 0)
    {r : ℝ} (hr : 0 < r) (K : NNReal) :
    ¬ LipschitzOnWith K (sdDDEContFunctional α β b τ_max (by linarith)) (Metric.ball 0 r) := by
  have hτ : 0 ≤ τ_max := by linarith
  let f := sdDDEContFunctional α β b τ_max hτ
  intro hLip
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  let m := min 1 (τ_max - 1)
  have hm : 0 < m := lt_min zero_lt_one (sub_pos.mpr hτ1)
  let ε := min (r / 5) (m / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_r : 4 * ε < r := by
    have hle : ε ≤ r / 5 := min_le_left _ _
    linarith
  have hε1 : ε ≤ 1 / 2 := by
    have hm1 : m ≤ 1 := min_le_left _ _
    have hle : ε ≤ m / 2 := min_le_right _ _
    linarith
  have hετ : ε ≤ (τ_max - 1) / 2 := by
    have hmτ : m ≤ τ_max - 1 := min_le_right _ _
    have hle : ε ≤ m / 2 := min_le_right _ _
    linarith
  let M : ℝ := (K : ℝ) + |α| + |β| + 1
  have hM : 0 < M := by positivity
  let c := min ε (|β| * ε / M)
  have hc : 0 < c := lt_min hε (by positivity)
  have hc_ε : c ≤ ε := min_le_left _ _
  have hc_M : M * c ≤ |β| * ε := by
    calc M * c ≤ M * (|β| * ε / M) := by gcongr; exact min_le_right _ _
      _ = |β| * ε := mul_div_cancel₀ _ hM.ne'
  let Ω := Real.pi / c
  let s := Real.sin (Ω * (1 - b))
  let ϕ₁ := oscContMap hτ (-(c / 2) - ε * s) ε Ω
  let ϕ₂ := oscContMap hτ (c / 2 - ε * s) ε Ω
  have hϕ₁_ball : ϕ₁ ∈ Metric.ball (0 : C(Set.Icc (-τ_max) 0, ℝ)) r := by
    rw [mem_ball_zero_iff]
    have hc1 : |-(c / 2) - ε * s| ≤ c / 2 + ε := by
      calc |-(c / 2) - ε * s| = |c / 2 + ε * s| := by rw [← abs_neg]; ring_nf
        _ ≤ |c / 2| + |ε * s| := abs_add_le _ _
        _ = c / 2 + ε * |s| := by rw [abs_of_pos (half_pos hc), abs_mul, abs_of_pos hε]
        _ ≤ c / 2 + ε * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = c / 2 + ε := by ring
    calc ‖ϕ₁‖ ≤ |-(c / 2) - ε * s| + |ε| := norm_oscContMap_le hτ _ _ _
      _ ≤ (c / 2 + ε) + ε := by rw [abs_of_pos hε]; linarith
      _ ≤ 4 * ε := by linarith
      _ < r := hε_r
  have hϕ₂_ball : ϕ₂ ∈ Metric.ball (0 : C(Set.Icc (-τ_max) 0, ℝ)) r := by
    rw [mem_ball_zero_iff]
    have hc2 : |c / 2 - ε * s| ≤ c / 2 + ε := by
      calc |c / 2 - ε * s| ≤ |c / 2| + |ε * s| := abs_sub _ _
        _ = c / 2 + ε * |s| := by rw [abs_of_pos (half_pos hc), abs_mul, abs_of_pos hε]
        _ ≤ c / 2 + ε * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = c / 2 + ε := by ring
    calc ‖ϕ₂‖ ≤ |c / 2 - ε * s| + |ε| := norm_oscContMap_le hτ _ _ _
      _ ≤ (c / 2 + ε) + ε := by rw [abs_of_pos hε]; linarith
      _ ≤ 4 * ε := by linarith
      _ < r := hε_r
  have hdist_ϕ : dist ϕ₁ ϕ₂ ≤ c := by
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ hc.le).mpr fun x ↦ ?_
    have hpt : (ϕ₁ - ϕ₂) x = -c := by
      change (-(c / 2) - ε * s + ε * Real.sin (Ω * (x.1 + 1))) -
        (c / 2 - ε * s + ε * Real.sin (Ω * (x.1 + 1))) = -c
      ring
    rw [hpt, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
  have hf₁ : f ϕ₁ = α * (-(c / 2) - ε * s + ε * Real.sin Ω) + β * (-(c / 2) - ε * s + ε) := by
    have hΩc : Ω * (-(-(c / 2))) = Real.pi / 2 := by
      dsimp only [Ω]
      field_simp [hc.ne']
    have hval := sdDDEContFunctional_oscContMap (α := α) (β := β) hτ hb (-(c / 2)) ε Ω
      ⟨by linarith, by linarith⟩
    rw [hΩc, Real.sin_pi_div_two] at hval
    simpa [f, ϕ₁, s] using hval
  have hf₂ : f ϕ₂ = α * (c / 2 - ε * s + ε * Real.sin Ω) + β * (c / 2 - ε * s - ε) := by
    have hΩc : Ω * (-(c / 2)) = -(Real.pi / 2) := by
      dsimp only [Ω]
      field_simp [hc.ne']
    have hval := sdDDEContFunctional_oscContMap (α := α) (β := β) hτ hb (c / 2) ε Ω
      ⟨by linarith, by linarith⟩
    rw [hΩc, Real.sin_neg, Real.sin_pi_div_two] at hval
    convert hval using 1
    ring
  have hdiff_eq : 2 * β * ε = (f ϕ₁ - f ϕ₂) + (α + β) * c := by
    rw [hf₁, hf₂]
    ring
  have hlower : 2 * |β| * ε ≤ dist (f ϕ₁) (f ϕ₂) + (|α| + |β|) * c := by
    have h2 : |2 * β * ε| = 2 * |β| * ε := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hε]
    calc 2 * |β| * ε = |(f ϕ₁ - f ϕ₂) + (α + β) * c| := by rw [← h2, hdiff_eq]
      _ ≤ |f ϕ₁ - f ϕ₂| + |(α + β) * c| := abs_add_le _ _
      _ = dist (f ϕ₁) (f ϕ₂) + |α + β| * c := by rw [Real.dist_eq, abs_mul, abs_of_pos hc]
      _ ≤ dist (f ϕ₁) (f ϕ₂) + (|α| + |β|) * c := by gcongr; exact abs_add_le _ _
  have hupper : dist (f ϕ₁) (f ϕ₂) ≤ (K : ℝ) * c := by
    calc dist (f ϕ₁) (f ϕ₂) ≤ (K : ℝ) * dist ϕ₁ ϕ₂ :=
          (lipschitzOnWith_iff_dist_le_mul.mp hLip) ϕ₁ hϕ₁_ball ϕ₂ hϕ₂_ball
      _ ≤ (K : ℝ) * c := by gcongr
  have hcomb : 2 * |β| * ε < M * c := by
    calc 2 * |β| * ε ≤ (K : ℝ) * c + (|α| + |β|) * c := by linarith
      _ < M * c := by
        dsimp only [M]
        nlinarith [hc]
  nlinarith

end BanachSpaceFunctional

section DirectionalDerivativeAndCompatibleManifold

/-- Along any ray $t \mapsto t \cdot \psi$ generated by a history $\psi$ continuous on
$[-\tau_{\max}, 0]$ and differentiable at $-1$, with $\tau_{\max} > 1$ and
$b \in [0, \tau_{\max}]$, `sdDDEContFunctional` is differentiable at $t = 0$ with directional
derivative $\alpha \psi(0) + \beta \psi(-1)$. -/
theorem hasDerivAt_sdDDEContFunctional_smul_zero {α β b τ_max : ℝ}
    (hτ1 : 1 < τ_max) (hb : b ∈ Set.Icc 0 τ_max) {ψ : ℝ → ℝ} {ψ' : ℝ}
    (hcont : ContinuousOn ψ (Set.Icc (-τ_max) 0)) (hd : HasDerivAt ψ ψ' (-1)) :
    HasDerivAt (fun t : ℝ ↦ sdDDEContFunctional α β b τ_max (by linarith)
      (t • ⟨Set.domRestrict (Set.Icc (-τ_max) 0) ψ,
        continuousOn_iff_continuous_domRestrict.mp hcont⟩))
      (α * ψ 0 + β * ψ (-1)) 0 := by
  have hτ : 0 ≤ τ_max := by linarith
  let Ψ : C(Set.Icc (-τ_max) 0, ℝ) :=
    ⟨Set.domRestrict (Set.Icc (-τ_max) 0) ψ, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0, 1 + t * ψ (-b) ∈ Set.Icc 0 τ_max := by
    have hcont_lin : Continuous (fun t : ℝ ↦ 1 + t * ψ (-b)) := by fun_prop
    have hmem : Set.Ioo (0 : ℝ) τ_max ∈ 𝓝 (1 + (0 : ℝ) * ψ (-b)) := by
      simpa using isOpen_Ioo.mem_nhds ⟨zero_lt_one, hτ1⟩
    exact Filter.Eventually.mono (hcont_lin.tendsto 0 hmem) fun _ ht ↦ Ioo_subset_Icc_self ht
  have hev : (fun t : ℝ ↦ sdDDEContFunctional α β b τ_max hτ (t • Ψ)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ α * (t * ψ 0) + β * (t * ψ (-1 - t * ψ (-b))) :=
    hnhds.mono fun t ht ↦ by
      simpa [sdDDERHS_apply] using
        sdDDEContFunctional_eq_sdDDERHS_of_causal hτ (t • Ψ) (fun θ ↦ t * ψ θ)
          (fun _ ↦ rfl) hb ht
  have hd_arg : HasDerivAt (fun t : ℝ ↦ -1 - t * ψ (-b)) (-ψ (-b)) 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * ψ (-b)) (1 * ψ (-b)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (ψ (-b))
    have hsub := (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).sub hmul
    exact hsub.congr_deriv (by ring)
  have hd_comp : HasDerivAt (fun t : ℝ ↦ ψ (-1 - t * ψ (-b))) (ψ' * -ψ (-b)) 0 := by
    have hd0 : HasDerivAt ψ ψ' (-1 - (0 : ℝ) * ψ (-b)) := by simpa using hd
    exact hd0.comp 0 hd_arg
  have hd_prod : HasDerivAt (fun t : ℝ ↦ t * ψ (-1 - t * ψ (-b))) (ψ (-1)) 0 := by
    have hprod := (hasDerivAt_id (0 : ℝ)).mul hd_comp
    exact hprod.congr_deriv (by simp)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ α * (t * ψ 0) + β * (t * ψ (-1 - t * ψ (-b))))
      (α * ψ 0 + β * ψ (-1)) 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ α * (t * ψ 0)) (α * (1 * ψ 0)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (ψ 0)).const_mul α
    exact (hd1.add (hd_prod.const_mul β)).congr_deriv (by ring)
  exact hd_lin.congr_of_eventuallyEq hev

/-- Compatible $C^1$ initial-history manifold predicate
$C^1_{\mathrm{comp}} = \{\phi \in C^1([-\tau_{\max}, 0], \mathbb{R}) : \phi'(0) = f(\phi)\}$ for
the dimensionless state-dependent DDE on $[-\tau_{\max}, 0]$ ($\tau_{\max} > 0$), enforcing
$b \in [0, \tau_{\max}]$ and $1 + \phi(-b) \in [0, \tau_{\max}]$ so that all delayed arguments
remain inside the history domain $[-\tau_{\max}, 0]$. -/
def IsCompatibleC1History (α β b τ_max : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  0 < τ_max ∧ b ∈ Set.Icc 0 τ_max ∧ 1 + ϕ (-b) ∈ Set.Icc 0 τ_max ∧
    ContDiffOn ℝ 1 ϕ (Set.Icc (-τ_max) 0) ∧
    derivWithin ϕ (Set.Icc (-τ_max) 0) 0 = sdDDERHS α β b ϕ

lemma isCompatibleC1History_def (α β b τ_max : ℝ) (ϕ : ℝ → ℝ) :
    IsCompatibleC1History α β b τ_max ϕ =
      (0 < τ_max ∧ b ∈ Set.Icc 0 τ_max ∧ 1 + ϕ (-b) ∈ Set.Icc 0 τ_max ∧
        ContDiffOn ℝ 1 ϕ (Set.Icc (-τ_max) 0) ∧
        derivWithin ϕ (Set.Icc (-τ_max) 0) 0 = sdDDERHS α β b ϕ) := by rfl

@[simp] lemma isCompatibleC1History_iff (α β b τ_max : ℝ) (ϕ : ℝ → ℝ) :
    IsCompatibleC1History α β b τ_max ϕ ↔
      0 < τ_max ∧ b ∈ Set.Icc 0 τ_max ∧ 1 + ϕ (-b) ∈ Set.Icc 0 τ_max ∧
        ContDiffOn ℝ 1 ϕ (Set.Icc (-τ_max) 0) ∧
        derivWithin ϕ (Set.Icc (-τ_max) 0) 0 = sdDDERHS α β b ϕ := by rfl

/-- Equivalent characterization of `IsCompatibleC1History` using the Banach-space functional
`sdDDEContFunctional` on $C([-\tau_{\max}, 0], \mathbb{R})$ when $\tau_{\max} > 0$,
$b \in [0, \tau_{\max}]$, $1 + \phi(-b) \in [0, \tau_{\max}]$, and $\phi$ is $C^1$ on
$[-\tau_{\max}, 0]$. -/
theorem isCompatibleC1History_iff_contFunctional {α β b τ_max : ℝ}
    (hτ : 0 < τ_max) (hb : b ∈ Set.Icc 0 τ_max) {ϕ : ℝ → ℝ}
    (hcausal : 1 + ϕ (-b) ∈ Set.Icc 0 τ_max)
    (hC1 : ContDiffOn ℝ 1 ϕ (Set.Icc (-τ_max) 0)) :
    IsCompatibleC1History α β b τ_max ϕ ↔
      derivWithin ϕ (Set.Icc (-τ_max) 0) 0 =
        sdDDEContFunctional α β b τ_max hτ.le
          ⟨Set.domRestrict (Set.Icc (-τ_max) 0) ϕ,
            continuousOn_iff_continuous_domRestrict.mp hC1.continuousOn⟩ := by
  have hfun : sdDDEContFunctional α β b τ_max hτ.le
      ⟨Set.domRestrict (Set.Icc (-τ_max) 0) ϕ,
        continuousOn_iff_continuous_domRestrict.mp hC1.continuousOn⟩ =
      sdDDERHS α β b ϕ :=
    sdDDEContFunctional_eq_sdDDERHS_of_causal hτ.le _ ϕ (fun _ ↦ rfl) hb hcausal
  rw [hfun, isCompatibleC1History_iff]
  exact ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨hτ, hb, hcausal, hC1, h⟩⟩

/-- When $\tau_{\max} \ge 1$ and $b \in [0, \tau_{\max}]$, the zero history belongs to the
compatible $C^1$ manifold $C^1_{\mathrm{comp}}$. -/
theorem isCompatibleC1History_zero (α β : ℝ) {b τ_max : ℝ} (hτ : 1 ≤ τ_max)
    (hb : b ∈ Set.Icc 0 τ_max) :
    IsCompatibleC1History α β b τ_max 0 := by
  refine ⟨by linarith, hb, ⟨by simp, by simpa using hτ⟩,
    contDiffOn_const (c := (0 : ℝ)), ?_⟩
  rw [derivWithin_zero, Pi.zero_apply, sdDDERHS_zero]

/-- When $\alpha + \beta = 0$, $\tau_{\max} > 0$, $b \in [0, \tau_{\max}]$, and
$1 + c \in [0, \tau_{\max}]$, every constant history $\phi \equiv c$ belongs to the compatible
$C^1$ solution manifold $C^1_{\mathrm{comp}}$. -/
theorem isCompatibleC1History_const_of_add_eq_zero {α β : ℝ} (hαβ : α + β = 0)
    {b τ_max c : ℝ} (hτ : 0 < τ_max) (hb : b ∈ Set.Icc 0 τ_max)
    (hc : 1 + c ∈ Set.Icc 0 τ_max) :
    IsCompatibleC1History α β b τ_max (fun _ ↦ c) := by
  refine ⟨hτ, hb, hc, contDiffOn_const, ?_⟩
  rw [derivWithin_fun_const, Pi.zero_apply, sdDDERHS_apply]
  linear_combination -c * hαβ

/-- For any $C^1$ global solution $u$ of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$,
$\tau_{\max} > 0$, $b \in [0, \tau_{\max}]$, and any time $t$ where the delay
$1 + u(t - b)$ lies in $[0, \tau_{\max}]$, the history segment $u_t$ lies in the compatible $C^1$
solution manifold $C^1_{\mathrm{comp}}$. -/
theorem IsSDDDESol.isCompatibleC1History_historySegment {α β b τ_max : ℝ} {u : ℝ → ℝ}
    (hu : IsSDDDESol α β b u) (hsmooth : ContDiff ℝ 1 u) (hτ : 0 < τ_max)
    (hb : b ∈ Set.Icc 0 τ_max) {t : ℝ} (hcausal : 1 + u (t - b) ∈ Set.Icc 0 τ_max) :
    IsCompatibleC1History α β b τ_max (ODE.historySegment u t) := by
  refine ⟨hτ, hb, ?_, ?_, ?_⟩
  · simpa [ODE.historySegment_apply, sub_eq_add_neg] using hcausal
  · rw [ODE.historySegment_def]
    exact (hsmooth.comp (contDiff_const.add contDiff_id)).contDiffOn
  · have hderiv_t : HasDerivAt u (sdDDERHS α β b (ODE.historySegment u t)) (t + 0) := by
      simpa only [add_zero] using (isSDDDESol_iff_historySegment α β b u).mp hu t
    have hcomp : HasDerivAt (u ∘ fun θ : ℝ ↦ t + θ)
        (sdDDERHS α β b (ODE.historySegment u t)) 0 :=
      (hderiv_t.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)).congr_deriv (mul_one _)
    have hderiv_0 : HasDerivAt (ODE.historySegment u t)
        (sdDDERHS α β b (ODE.historySegment u t)) 0 :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ODE.historySegment_apply u t θ)
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (-τ_max) 0) 0 :=
      uniqueDiffOn_Icc (neg_lt_zero.mpr hτ) 0 ⟨(neg_lt_zero.mpr hτ).le, le_rfl⟩
    exact hderiv_0.hasDerivWithinAt.derivWithin huniq

end DirectionalDerivativeAndCompatibleManifold

end Papers.arxiv_2110_01850
