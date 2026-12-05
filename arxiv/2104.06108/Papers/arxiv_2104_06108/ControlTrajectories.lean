module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Control-Affine Trajectories, Running Cost, Chain-Rule FTC, and Carathéodory Uniqueness

This module formalizes the control-affine state equation, quadratic-control running cost,
Carathéodory admissible trajectories for $L^2$ controls, restriction and splicing operations,
classical derivative bridges, the Carathéodory chain-rule fundamental theorem of calculus along
admissible trajectories, and Carathéodory trajectory uniqueness under standard Lean axioms for
Section 2 of Oster, Sallandt, and Schneider (`arXiv:2104.06108`).

## Main declarations

* `Papers.arxiv_2104_06108.controlAffineRHS`: control-affine vector field
  $f(t, y) + g(t, y) u$.
* `Papers.arxiv_2104_06108.quadControlRunningCost`: running cost
  $\ell(t, y, u) = c(t, y) + \langle u, R(t) u\rangle_{\mathbb{R}}$ and its integrability.
* `Papers.arxiv_2104_06108.IsAdmissibleControlTrajOn`: Carathéodory integral trajectory on
  $[t_0, t_1]$ in $\Omega$ driven by an $L^2(t_0, t_1; U)$ control, with restriction, splicing,
  and classical derivative bridges.
* `Papers.arxiv_2104_06108.IsAdmissibleControlTrajOn.sub_eq_integral_deriv_add_fderiv`:
  Carathéodory chain-rule fundamental theorem of calculus along admissible trajectories.
* `Papers.arxiv_2104_06108.IsAdmissibleControlTrajOn.eq_on_of_locallyLipschitz`,
  `Papers.arxiv_2104_06108.IsAdmissibleControlTrajOn.eq_on_of_lipschitzOnWith`:
  Carathéodory uniqueness of admissible trajectories.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - `\label{eq:rhs}` (lines 384–386, 404) — `controlAffineRHS`, `IsAdmissibleControlTrajOn`,
    `IsAdmissibleControlTrajOn.eq_on_of_locallyLipschitz`.
  - `\label{eq:cost}` (lines 380–399) — `quadControlRunningCost` and its $L^1$ integrability.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Control-Affine Vector Field and Quadratic-Control Running Cost -/

section ControlAffineRHS

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Control-affine ODE right-hand side $f(t, y) + g(t, y) u$. -/
def controlAffineRHS (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (t : ℝ) (y : E) (u : U) : E :=
  f t y + g t y u

/-- Function-level unfolding of `controlAffineRHS`. -/
theorem controlAffineRHS_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) :
    controlAffineRHS f g = fun t y u ↦ f t y + g t y u := by rfl

@[simp, grind =]
theorem controlAffineRHS_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (t : ℝ) (y : E) (u : U) :
    controlAffineRHS f g t y u = f t y + g t y u := by rfl

/-- Evaluating `controlAffineRHS` at zero control recovers the drift $f(t, y)$. -/
theorem controlAffineRHS_zero_control (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (t : ℝ) (y : E) :
    controlAffineRHS f g t y 0 = f t y := by simp

end ControlAffineRHS

section RunningCost

variable {E U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Running cost $\ell(t, y, u) = c(t, y) + \langle u, R(t) u\rangle_{\mathbb{R}}$. -/
def quadControlRunningCost (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U))
    (t : ℝ) (y : E) (u : U) : ℝ :=
  c t y + ⟪u, R t u⟫_ℝ

/-- Function-level unfolding of `quadControlRunningCost`. -/
theorem quadControlRunningCost_def (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) :
    quadControlRunningCost c R = fun t y u ↦ c t y + ⟪u, R t u⟫_ℝ := by rfl

@[simp, grind =]
theorem quadControlRunningCost_apply (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U))
    (t : ℝ) (y : E) (u : U) :
    quadControlRunningCost c R t y u = c t y + ⟪u, R t u⟫_ℝ := by rfl

/-- Evaluating `quadControlRunningCost` at zero control recovers $c(t, y)$. -/
theorem quadControlRunningCost_zero_control (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U))
    (t : ℝ) (y : E) :
    quadControlRunningCost c R t y 0 = c t y := by simp

/-- Nonnegativity of `quadControlRunningCost` under $c \ge 0$ and positive semidefinite `R`. -/
theorem quadControlRunningCost_nonneg {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {t : ℝ} {y : E} {u : U} (hc : 0 ≤ c t y) (hR : 0 ≤ ⟪u, R t u⟫_ℝ) :
    0 ≤ quadControlRunningCost c R t y u := by rw [quadControlRunningCost_apply]; linarith

/-- Quadratic coercivity $\ell_0 \|u\|^2 \le \ell(t, y, u)$ when $0 \le c(t, y)$. -/
theorem mul_norm_sq_le_quadControlRunningCost {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {t ℓ₀ : ℝ} {y : E} {u : U} (hc : 0 ≤ c t y) (hR : ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ) :
    ℓ₀ * ‖u‖ ^ 2 ≤ quadControlRunningCost c R t y u := by
  rw [quadControlRunningCost_apply]; linarith

/-- Integrability of `quadControlRunningCost` on $[t_0, t_1]$ under domain-restricted
continuity of `c` and `R`, continuous trajectory `y` in `Ω`, and $L^2$ control `u`. -/
theorem integrableOn_quadControlRunningCost_of_continuousOn [TopologicalSpace E]
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {Ω : Set E} {t₀ t₁ : ℝ} {y : ℝ → E} {u : ℝ → U}
    (hc : ContinuousOn (Function.uncurry c) (Icc t₀ t₁ ×ˢ Ω)) (hR : ContinuousOn R (Icc t₀ t₁))
    (hy : ContinuousOn y (Icc t₀ t₁)) (hyΩ : ∀ t ∈ Icc t₀ t₁, y t ∈ Ω)
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    IntegrableOn (fun t ↦ quadControlRunningCost c R t (y t) (u t)) (Icc t₀ t₁) volume := by
  have hcy_int : IntegrableOn (fun t ↦ c t (y t)) (Icc t₀ t₁) volume :=
    (hc.comp (continuousOn_id.prodMk hy) fun t ht ↦ ⟨ht, hyΩ t ht⟩).integrableOn_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  have hRu_meas : AEStronglyMeasurable (fun t ↦ R t (u t)) (volume.restrict (Icc t₀ t₁)) :=
    (ContinuousLinearMap.id ℝ (U →L[ℝ] U)).aestronglyMeasurable_comp₂
      (hR.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable
  have hquad_meas : AEStronglyMeasurable (fun t ↦ ⟪u t, R t (u t)⟫_ℝ)
      (volume.restrict (Icc t₀ t₁)) :=
    (innerSL ℝ (E := U)).aestronglyMeasurable_comp₂ hu.aestronglyMeasurable hRu_meas
  have hquad_int : IntegrableOn (fun t ↦ ⟪u t, R t (u t)⟫_ℝ) (Icc t₀ t₁) volume := by
    refine ((hu.integrable_norm_pow (by norm_num)).const_mul (max M 0)).mono' hquad_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    calc ‖⟪u t, R t (u t)⟫_ℝ‖ ≤ ‖u t‖ * ‖R t (u t)‖ := norm_inner_le_norm (u t) (R t (u t))
      _ ≤ ‖u t‖ * (‖R t‖ * ‖u t‖) :=
          mul_le_mul_of_nonneg_left ((R t).le_opNorm (u t)) (norm_nonneg _)
      _ = ‖R t‖ * ‖u t‖ ^ 2 := by ring
      _ ≤ max M 0 * ‖u t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (sq_nonneg _)
  exact (hcy_int.add hquad_int).congr_fun (fun _ _ ↦ rfl) measurableSet_Icc

/-- Integrability of `quadControlRunningCost` on $[t_0, t_1]$ for globally continuous
`c` and `R`, continuous trajectory `y`, and $L^2$ control `u`. -/
theorem integrableOn_quadControlRunningCost [TopologicalSpace E]
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {t₀ t₁ : ℝ} {y : ℝ → E} {u : ℝ → U}
    (hc : Continuous (Function.uncurry c)) (hR : Continuous R) (hy : ContinuousOn y (Icc t₀ t₁))
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    IntegrableOn (fun t ↦ quadControlRunningCost c R t (y t) (u t)) (Icc t₀ t₁) volume :=
  integrableOn_quadControlRunningCost_of_continuousOn hc.continuousOn hR.continuousOn hy
    (fun _ _ ↦ mem_univ _) hu

/-- Interval integrability of `quadControlRunningCost` under domain continuity. -/
theorem intervalIntegrable_quadControlRunningCost_of_continuousOn [TopologicalSpace E]
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {Ω : Set E} {t₀ t₁ : ℝ} {y : ℝ → E} {u : ℝ → U}
    (ht : t₀ ≤ t₁) (hc : ContinuousOn (Function.uncurry c) (Icc t₀ t₁ ×ˢ Ω))
    (hR : ContinuousOn R (Icc t₀ t₁)) (hy : ContinuousOn y (Icc t₀ t₁))
    (hyΩ : ∀ t ∈ Icc t₀ t₁, y t ∈ Ω) (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y t) (u t)) volume t₀ t₁ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (integrableOn_quadControlRunningCost_of_continuousOn hc hR hy hyΩ hu)

/-- Interval integrability of `quadControlRunningCost` for globally continuous `c` and `R`. -/
theorem intervalIntegrable_quadControlRunningCost [TopologicalSpace E]
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {t₀ t₁ : ℝ} {y : ℝ → E} {u : ℝ → U}
    (ht : t₀ ≤ t₁) (hc : Continuous (Function.uncurry c)) (hR : Continuous R)
    (hy : ContinuousOn y (Icc t₀ t₁)) (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y t) (u t)) volume t₀ t₁ :=
  intervalIntegrable_quadControlRunningCost_of_continuousOn ht hc.continuousOn hR.continuousOn hy
    (fun _ _ ↦ mem_univ _) hu

end RunningCost

/-! ### 2. Admissible Control Trajectories, Splicing, and Classical Derivative Bridges -/

section AdmissibleTrajectories

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A pair `(u, y)` is an admissible Carathéodory control trajectory of
$\dot y(t) = f(t, y(t)) + g(t, y(t)) u(t)$, $y(t_0) = x$ on $[t_0, t_1]$ staying in $\Omega$. -/
def IsAdmissibleControlTrajOn (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (t₀ t₁ : ℝ) (x : E) (u : ℝ → U) (y : ℝ → E) : Prop :=
  t₀ ≤ t₁ ∧ ContinuousOn y (Set.Icc t₀ t₁) ∧ (∀ t ∈ Set.Icc t₀ t₁, y t ∈ Ω) ∧
    MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc t₀ t₁)) ∧
    MeasureTheory.IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s))
      (Set.Icc t₀ t₁) MeasureTheory.volume ∧
    ∀ t ∈ Set.Icc t₀ t₁, y t = x + ∫ s in t₀..t, controlAffineRHS f g s (y s) (u s)

/-- Definitional unfolding of `IsAdmissibleControlTrajOn`. -/
theorem isAdmissibleControlTrajOn_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (t₀ t₁ : ℝ) (x : E) (u : ℝ → U) (y : ℝ → E) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y =
      (t₀ ≤ t₁ ∧ ContinuousOn y (Set.Icc t₀ t₁) ∧ (∀ t ∈ Set.Icc t₀ t₁, y t ∈ Ω) ∧
        MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc t₀ t₁)) ∧
        MeasureTheory.IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s))
          (Set.Icc t₀ t₁) MeasureTheory.volume ∧
        ∀ t ∈ Set.Icc t₀ t₁, y t = x + ∫ s in t₀..t, controlAffineRHS f g s (y s) (u s)) := by
  rfl

@[simp, grind =]
theorem isAdmissibleControlTrajOn_iff {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E} :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y ↔
      t₀ ≤ t₁ ∧ ContinuousOn y (Set.Icc t₀ t₁) ∧ (∀ t ∈ Set.Icc t₀ t₁, y t ∈ Ω) ∧
        MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc t₀ t₁)) ∧
        MeasureTheory.IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s))
          (Set.Icc t₀ t₁) MeasureTheory.volume ∧
        ∀ t ∈ Set.Icc t₀ t₁, y t = x + ∫ s in t₀..t, controlAffineRHS f g s (y s) (u s) :=
  Iff.rfl

section Accessors
variable {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω Ω' : Set E}
  {t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}

/-- Start-to-end time ordering $t_0 \le t_1$ of an admissible trajectory. -/
theorem IsAdmissibleControlTrajOn.le (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    t₀ ≤ t₁ := h.1

/-- Continuity of an admissible trajectory on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.continuousOn (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    ContinuousOn y (Icc t₀ t₁) := h.2.1

/-- Domain invariance $y(t) \in \Omega$ of an admissible trajectory on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.mem_domain (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    ∀ t ∈ Icc t₀ t₁, y t ∈ Ω := h.2.2.1

/-- $L^2(t_0, t_1; U)$ regularity of the control in an admissible trajectory. -/
theorem IsAdmissibleControlTrajOn.memLp_control (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    MemLp u 2 (volume.restrict (Icc t₀ t₁)) := h.2.2.2.1

/-- $L^1(t_0, t_1; E)$ integrability of the control-affine right-hand side. -/
theorem IsAdmissibleControlTrajOn.integrableOn_rhs
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s)) (Icc t₀ t₁) volume := h.2.2.2.2.1

/-- Carathéodory integral equation satisfied by an admissible trajectory on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.eq_add_integral
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    ∀ t ∈ Icc t₀ t₁, y t = x + ∫ s in t₀..t, controlAffineRHS f g s (y s) (u s) := h.2.2.2.2.2

/-- Every admissible trajectory on $[t_0, t_1]$ satisfies $y(t_0) = x$. -/
theorem IsAdmissibleControlTrajOn.init_eq (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    y t₀ = x := by
  have heq := h.eq_add_integral t₀ (left_mem_Icc.mpr h.le)
  rwa [intervalIntegral.integral_same, add_zero] at heq

/-- The initial state $x$ of an admissible trajectory lies in $\Omega$. -/
theorem IsAdmissibleControlTrajOn.init_mem (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    x ∈ Ω := h.init_eq ▸ h.mem_domain t₀ (left_mem_Icc.mpr h.le)

/-- The terminal state $y(t_1)$ of an admissible trajectory lies in $\Omega$. -/
theorem IsAdmissibleControlTrajOn.terminal_mem (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    y t₁ ∈ Ω := h.mem_domain t₁ (right_mem_Icc.mpr h.le)

/-- Enlarging the state constraint set $\Omega \subseteq \Omega'$ preserves admissibility. -/
theorem IsAdmissibleControlTrajOn.mono_domain (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y)
    (hsub : Ω ⊆ Ω') : IsAdmissibleControlTrajOn f g Ω' t₀ t₁ x u y :=
  ⟨h.le, h.continuousOn, fun t ht ↦ hsub (h.mem_domain t ht), h.memLp_control,
    h.integrableOn_rhs, h.eq_add_integral⟩

/-- Interval integrability of the control-affine RHS between any two points of $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.intervalIntegrable_rhs_sub
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {a b : ℝ}
    (ha : a ∈ Icc t₀ t₁) (hb : b ∈ Icc t₀ t₁) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ controlAffineRHS f g s (y s) (u s)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (h.integrableOn_rhs.mono_set (Icc_subset_Icc ha.1 hb.2))
end Accessors

/-- Trivial zero-length admissible trajectory on $[t_0, t_0]$ for any $x \in \Omega$. -/
theorem isAdmissibleControlTrajOn_refl (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    {Ω : Set E} (t₀ : ℝ) {x : E} (hx : x ∈ Ω) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₀ x 0 (Function.const ℝ x) := by
  have hzero_meas : volume.restrict (Icc t₀ t₀) = 0 := by
    rw [Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton t₀)]
  refine ⟨le_rfl, continuousOn_const, fun _ _ ↦ hx, MemLp.zero, ?_, fun t ht ↦ ?_⟩
  · simp only [IntegrableOn, hzero_meas, integrable_zero_measure]
  · rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp

/-- Alias for `isAdmissibleControlTrajOn_refl` in the `IsAdmissibleControlTrajOn` namespace. -/
theorem IsAdmissibleControlTrajOn.refl (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    {Ω : Set E} (t₀ : ℝ) {x : E} (hx : x ∈ Ω) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₀ x 0 (Function.const ℝ x) :=
  isAdmissibleControlTrajOn_refl f g t₀ hx

/-- Invariance of `IsAdmissibleControlTrajOn` under a.e.-equal controls on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.congr_control_ae
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ : ℝ} {x : E} {u₁ u₂ : ℝ → U} {y : ℝ → E}
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y)
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₂ y := by
  have hrhs_ae : (fun s ↦ controlAffineRHS f g s (y s) (u₁ s)) =ᵐ[volume.restrict (Icc t₀ t₁)]
      (fun s ↦ controlAffineRHS f g s (y s) (u₂ s)) := hu.mono fun s hs ↦ by dsimp only; rw [hs]
  refine ⟨h.le, h.continuousOn, h.mem_domain, h.memLp_control.ae_eq hu,
    h.integrableOn_rhs.congr hrhs_ae, fun t ht ↦ ?_⟩
  rw [h.eq_add_integral t ht]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hrhs_ae

/-- Invariance of `IsAdmissibleControlTrajOn` under pointwise-equal controls on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.congr_control
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ : ℝ} {x : E} {u₁ u₂ : ℝ → U} {y : ℝ → E}
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y) (hu : EqOn u₁ u₂ (Icc t₀ t₁)) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₂ y :=
  h.congr_control_ae ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hu))

/-- Invariance of `IsAdmissibleControlTrajOn` under changing `y` outside $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.congr_traj_on {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y₁ y₂ : ℝ → E}
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y₁) (hy : EqOn y₁ y₂ (Icc t₀ t₁)) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y₂ := by
  refine ⟨h.le, h.continuousOn.congr hy.symm, fun t ht ↦ hy ht ▸ h.mem_domain t ht,
    h.memLp_control,
    h.integrableOn_rhs.congr_fun (fun s hs ↦ by dsimp only; rw [hy hs]) measurableSet_Icc,
    fun t ht ↦ ?_⟩
  rw [← hy ht, h.eq_add_integral t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; rw [hy ⟨hs.1, hs.2.trans ht.2⟩]

/-- Left restriction of an admissible trajectory from $[t_0, t_1]$ to $[t_0, t_m]$. -/
theorem IsAdmissibleControlTrajOn.restrict_left {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {t₀ tₘ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) (ht₀ : t₀ ≤ tₘ) (ht₁ : tₘ ≤ t₁) :
    IsAdmissibleControlTrajOn f g Ω t₀ tₘ x u y := by
  have hsub : Icc t₀ tₘ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht₁
  exact ⟨ht₀, h.continuousOn.mono hsub, fun t ht ↦ h.mem_domain t (hsub ht),
    h.memLp_control.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.integrableOn_rhs.mono_set hsub, fun t ht ↦ h.eq_add_integral t (hsub ht)⟩

/-- Right restriction of an admissible trajectory from $[t_0, t_1]$ to $[t_m, t_1]$. -/
theorem IsAdmissibleControlTrajOn.restrict_right {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {t₀ tₘ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) (ht₀ : t₀ ≤ tₘ) (ht₁ : tₘ ≤ t₁) :
    IsAdmissibleControlTrajOn f g Ω tₘ t₁ (y tₘ) u y := by
  have hsub : Icc tₘ t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left ht₀
  have htₘ_mem : tₘ ∈ Icc t₀ t₁ := ⟨ht₀, ht₁⟩
  refine ⟨ht₁, h.continuousOn.mono hsub, fun t ht ↦ h.mem_domain t (hsub ht),
    h.memLp_control.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.integrableOn_rhs.mono_set hsub, fun t ht ↦ ?_⟩
  rw [h.eq_add_integral t (hsub ht), h.eq_add_integral tₘ htₘ_mem, add_assoc]; congr 1
  exact (intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_rhs_sub (left_mem_Icc.mpr h.le) htₘ_mem ht₀)
    (h.intervalIntegrable_rhs_sub htₘ_mem (hsub ht) ht.1)).symm

/-- Restriction of an admissible trajectory from $[t_0, t_1]$ to any subinterval $[s_0, s_1]$. -/
theorem IsAdmissibleControlTrajOn.restrict {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {t₀ s₀ s₁ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y)
    (hs₀ : t₀ ≤ s₀) (hs₀₁ : s₀ ≤ s₁) (hs₁ : s₁ ≤ t₁) :
    IsAdmissibleControlTrajOn f g Ω s₀ s₁ (y s₀) u y :=
  (h.restrict_left (hs₀.trans hs₀₁) hs₁).restrict_right hs₀ hs₀₁

/-- Splicing admissible trajectories `(u₁, y₁)` on $[t_0, t_m]$ and `(u₂, y₂)` on $[t_m, t_1]$
with $y_2(t_m) = y_1(t_m)$ yields an admissible trajectory on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.splice {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ tₘ t₁ : ℝ} {x : E} {u₁ u₂ : ℝ → U} {y₁ y₂ : ℝ → E}
    (h₁ : IsAdmissibleControlTrajOn f g Ω t₀ tₘ x u₁ y₁)
    (h₂ : IsAdmissibleControlTrajOn f g Ω tₘ t₁ (y₁ tₘ) u₂ y₂) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x
      (Set.piecewise (Set.Ico t₀ tₘ) u₁ u₂) (fun t ↦ if t ≤ tₘ then y₁ t else y₂ t) := by
  set u : ℝ → U := Set.piecewise (Ico t₀ tₘ) u₁ u₂
  set y : ℝ → E := fun t ↦ if t ≤ tₘ then y₁ t else y₂ t
  have hy_left : EqOn y y₁ (Icc t₀ tₘ) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have hy_right : EqOn y y₂ (Icc tₘ t₁) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · dsimp only [y]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, h₂.init_eq]
    · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt)
  have hu_right : EqOn u u₂ (Icc tₘ t₁) := fun s hs ↦
    piecewise_eq_of_notMem _ _ _ fun hmem ↦ not_lt_of_ge hs.1 hmem.2
  have hy_cont : ContinuousOn y (Icc t₀ t₁) := by
    rw [← Icc_union_Icc_eq_Icc h₁.le h₂.le]; intro t ht
    rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]; constructor
    · by_cases htL : t ∈ Icc t₀ tₘ
      · exact h₁.continuousOn.congr hy_left t htL
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [isClosed_Icc.closure_eq])]
        exact tendsto_bot
    · by_cases htR : t ∈ Icc tₘ t₁
      · exact h₂.continuousOn.congr hy_right t htR
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [isClosed_Icc.closure_eq])]
        exact tendsto_bot
  have hy_mem : ∀ t ∈ Icc t₀ t₁, y t ∈ Ω := fun t ht ↦ by
    by_cases hle : t ≤ tₘ
    · rw [hy_left ⟨ht.1, hle⟩]; exact h₁.mem_domain t ⟨ht.1, hle⟩
    · rw [hy_right ⟨le_of_not_ge hle, ht.2⟩]; exact h₂.mem_domain t ⟨le_of_not_ge hle, ht.2⟩
  have hcompl_inter : Icc t₀ t₁ ∩ (Ico t₀ tₘ)ᶜ = Icc tₘ t₁ := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_compl_iff, mem_Ico, not_and, not_lt]
    exact ⟨fun ⟨⟨hs0, hs1⟩, hnc⟩ ↦ ⟨hnc hs0, hs1⟩,
      fun ⟨hsm, hs1⟩ ↦ ⟨⟨h₁.le.trans hsm, hs1⟩, fun _ ↦ hsm⟩⟩
  have hu_memLp : MemLp u 2 (volume.restrict (Icc t₀ t₁)) := by
    refine MemLp.piecewise measurableSet_Ico.nullMeasurableSet ?_ ?_
    · rw [Measure.restrict_restrict measurableSet_Ico]
      exact h₁.memLp_control.mono_measure
        (Measure.restrict_mono (inter_subset_left.trans Ico_subset_Icc_self) le_rfl)
    · rw [Measure.restrict_restrict measurableSet_Ico.compl, inter_comm, hcompl_inter]
      exact h₂.memLp_control
  have hrhs_left_ico : IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s))
      (Ico t₀ tₘ) volume :=
    (h₁.integrableOn_rhs.mono_set Ico_subset_Icc_self).congr_fun
      (fun s hs ↦ by
        dsimp only
        rw [hy_left (Ico_subset_Icc_self hs), show u s = u₁ s from piecewise_eq_of_mem _ _ _ hs])
      measurableSet_Ico
  have hrhs_right_icc : IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s))
      (Icc tₘ t₁) volume :=
    h₂.integrableOn_rhs.congr_fun
      (fun s hs ↦ by dsimp only; rw [hy_right hs, hu_right hs]) measurableSet_Icc
  have hrhs_int : IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s))
      (Icc t₀ t₁) volume := by
    rw [← Ico_union_Icc_eq_Icc h₁.le h₂.le]; exact hrhs_left_ico.union hrhs_right_icc
  have hint_left_eq : ∀ r ∈ Icc t₀ tₘ,
      (∫ s in t₀..r, controlAffineRHS f g s (y s) (u s)) =
        ∫ s in t₀..r, controlAffineRHS f g s (y₁ s) (u₁ s) := fun r hr ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hr.1, ← ae_restrict_iff' measurableSet_Ioc,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_ico : s ∈ Ico t₀ tₘ := ⟨hs.1.le, hs.2.trans_le hr.2⟩
    rw [hy_left (Ico_subset_Icc_self hs_ico),
      show u s = u₁ s from piecewise_eq_of_mem _ _ _ hs_ico]
  refine ⟨h₁.le.trans h₂.le, hy_cont, hy_mem, hu_memLp, hrhs_int, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ tₘ
  · have htL : t ∈ Icc t₀ tₘ := ⟨ht.1, hle⟩
    change y t = x + ∫ s in t₀..t, controlAffineRHS f g s (y s) (u s)
    rw [hy_left htL, h₁.eq_add_integral t htL, hint_left_eq t htL]
  · have htR : t ∈ Icc tₘ t₁ := ⟨le_of_not_ge hle, ht.2⟩
    have hi1 : IntervalIntegrable (fun s ↦ controlAffineRHS f g s (y s) (u s)) volume t₀ tₘ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h₁.le).mpr
        (hrhs_int.mono_set (Icc_subset_Icc_right h₂.le))
    have hi2 : IntervalIntegrable (fun s ↦ controlAffineRHS f g s (y s) (u s)) volume tₘ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htR.1).mpr
        (hrhs_int.mono_set (Icc_subset_Icc h₁.le ht.2))
    have hint_right_eq : (∫ s in tₘ..t, controlAffineRHS f g s (y s) (u s)) =
        ∫ s in tₘ..t, controlAffineRHS f g s (y₂ s) (u₂ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le htR.1] at hs
        rw [hy_right ⟨hs.1, hs.2.trans htR.2⟩, hu_right ⟨hs.1, hs.2.trans htR.2⟩]
    change y t = x + ∫ s in t₀..t, controlAffineRHS f g s (y s) (u s)
    rw [hy_right htR, h₂.eq_add_integral t htR, h₁.eq_add_integral tₘ ⟨h₁.le, le_rfl⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      hint_left_eq tₘ ⟨h₁.le, le_rfl⟩, hint_right_eq, add_assoc]

/-! ### 3. Classical Derivatives and Carathéodory Chain-Rule Fundamental Theorem of Calculus -/

section ClassicalDerivAndFTC

variable [CompleteSpace E] {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
  {t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}

/-- Classical-derivative introduction rule for `IsAdmissibleControlTrajOn`. -/
theorem IsAdmissibleControlTrajOn.of_hasDerivAt
    (ht : t₀ ≤ t₁) (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_mem : ∀ t ∈ Icc t₀ t₁, y t ∈ Ω) (hy_init : y t₀ = x)
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁)))
    (hrhs_int : IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s)) (Icc t₀ t₁) volume)
    (hderiv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt y (controlAffineRHS f g t (y t) (u t)) t) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y := by
  refine ⟨ht, hy_cont, hy_mem, hu, hrhs_int, fun t htm ↦ ?_⟩
  rcases htm.1.eq_or_lt with rfl | hlt
  · simp [hy_init]
  · have hint : IntervalIntegrable (fun s ↦ controlAffineRHS f g s (y s) (u s)) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htm.1).mpr
        (hrhs_int.mono_set (Icc_subset_Icc_right htm.2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htm.1
      (hy_cont.mono (Icc_subset_Icc_right htm.2))
      (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le htm.2⟩) hint, hy_init, add_sub_cancel]

/-- Top-level alias for `IsAdmissibleControlTrajOn.of_hasDerivAt`. -/
theorem isAdmissibleControlTrajOn_of_hasDerivAt
    (ht : t₀ ≤ t₁) (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_mem : ∀ t ∈ Icc t₀ t₁, y t ∈ Ω) (hy_init : y t₀ = x)
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁)))
    (hrhs_int : IntegrableOn (fun s ↦ controlAffineRHS f g s (y s) (u s)) (Icc t₀ t₁) volume)
    (hderiv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt y (controlAffineRHS f g t (y t) (u t)) t) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y :=
  IsAdmissibleControlTrajOn.of_hasDerivAt ht hy_cont hy_mem hy_init hu hrhs_int hderiv

/-- Derivative of an admissible trajectory within $[t_0, t_1]$ at continuity points of the RHS. -/
theorem IsAdmissibleControlTrajOn.hasDerivWithinAt_Icc
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hcont : ContinuousWithinAt (fun s ↦ controlAffineRHS f g s (y s) (u s)) (Icc t₀ t₁) t) :
    HasDerivWithinAt y (controlAffineRHS f g t (y t) (u t)) (Icc t₀ t₁) t := by
  have : Fact (t ∈ Icc t₀ t₁) := ⟨ht⟩
  have hmeas : StronglyMeasurableAtFilter
      (fun s ↦ controlAffineRHS f g s (y s) (u s)) (𝓝[Icc t₀ t₁] t) volume :=
    ⟨Icc t₀ t₁, self_mem_nhdsWithin, h.integrableOn_rhs.aestronglyMeasurable⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right
    (h.intervalIntegrable_rhs_sub (left_mem_Icc.mpr h.le) ht ht.1) hmeas hcont).const_add x).congr
    (fun r hr ↦ h.eq_add_integral r hr) (h.eq_add_integral t ht)

/-- Right-hand derivative of an admissible trajectory at $t_0 < t_1$ within $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.hasDerivWithinAt_Icc_right
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) (hlt : t₀ < t₁)
    (hcont : ContinuousWithinAt (fun s ↦ controlAffineRHS f g s (y s) (u s)) (Icc t₀ t₁) t₀) :
    HasDerivWithinAt y (controlAffineRHS f g t₀ x (u t₀)) (Icc t₀ t₁) t₀ := by
  have hd := h.hasDerivWithinAt_Icc ⟨le_rfl, hlt.le⟩ hcont
  rwa [h.init_eq] at hd

/-- Right-hand derivative of an admissible trajectory at $t_0 < t_1$ within $[t_0, \infty)$. -/
theorem IsAdmissibleControlTrajOn.hasDerivWithinAt_Ici_right
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) (hlt : t₀ < t₁)
    (hcont : ContinuousWithinAt (fun s ↦ controlAffineRHS f g s (y s) (u s)) (Icc t₀ t₁) t₀) :
    HasDerivWithinAt y (controlAffineRHS f g t₀ x (u t₀)) (Ici t₀) t₀ :=
  (h.hasDerivWithinAt_Icc_right hlt hcont).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt)

/-- Classical derivative of an admissible trajectory at $t \in (t_0, t_1)$. -/
theorem IsAdmissibleControlTrajOn.hasDerivAt
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    (hcont : ContinuousWithinAt (fun s ↦ controlAffineRHS f g s (y s) (u s)) (Icc t₀ t₁) t) :
    HasDerivAt y (controlAffineRHS f g t (y t) (u t)) t :=
  (h.hasDerivWithinAt_Icc (Ioo_subset_Icc_self ht) hcont).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

omit [CompleteSpace E] in
/-- Continuity within $[t_0, t_1]$ of `controlAffineRHS` at continuity points of `f`, `g`, `u`. -/
theorem IsAdmissibleControlTrajOn.continuousWithinAt_rhs
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hf : ContinuousAt (Function.uncurry f) (t, y t))
    (hg : ContinuousAt (Function.uncurry g) (t, y t))
    (hu : ContinuousWithinAt u (Icc t₀ t₁) t) :
    ContinuousWithinAt (fun s ↦ controlAffineRHS f g s (y s) (u s)) (Icc t₀ t₁) t := by
  have hprod : ContinuousWithinAt (fun s ↦ (s, y s)) (Icc t₀ t₁) t :=
    (continuousWithinAt_id (s := Icc t₀ t₁)).prodMk (h.continuousOn t ht)
  have hf_c : ContinuousWithinAt (fun s ↦ f s (y s)) (Icc t₀ t₁) t :=
    ContinuousAt.comp_continuousWithinAt (f := fun s ↦ (s, y s)) hf hprod
  have hg_c : ContinuousWithinAt (fun s ↦ g s (y s)) (Icc t₀ t₁) t :=
    ContinuousAt.comp_continuousWithinAt (f := fun s ↦ (s, y s)) hg hprod
  have hbil : Continuous fun p : (U →L[ℝ] E) × U ↦ p.1 p.2 :=
    (ContinuousLinearMap.id ℝ (U →L[ℝ] E)).isBoundedBilinearMap.continuous
  exact hf_c.add (ContinuousAt.comp_continuousWithinAt
    (f := fun s ↦ (g s (y s), u s)) hbil.continuousAt (hg_c.prodMk hu))

/-- Classical derivative of an admissible trajectory at interior continuity points of `u`. -/
theorem IsAdmissibleControlTrajOn.hasDerivAt_of_continuousAt_control
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    (hf : ContinuousAt (Function.uncurry f) (t, y t))
    (hg : ContinuousAt (Function.uncurry g) (t, y t))
    (hu : ContinuousAt u t) :
    HasDerivAt y (controlAffineRHS f g t (y t) (u t)) t :=
  h.hasDerivAt ht
    (h.continuousWithinAt_rhs (Ioo_subset_Icc_self ht) hf hg hu.continuousWithinAt)

/-- Every admissible trajectory on $[t_0, t_1]$ in a complete normed space is absolutely
continuous on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.absolutelyContinuousOnInterval
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    AbsolutelyContinuousOnInterval y t₀ t₁ :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h.le h.integrableOn_rhs).mpr fun t ht ↦ by rw [h.init_eq]; exact h.eq_add_integral t ht).1

/-- Almost-everywhere classical derivative of an admissible trajectory on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.ae_hasDerivAt
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt y (controlAffineRHS f g t (y t) (u t)) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h.le h.integrableOn_rhs).mpr fun t ht ↦ by rw [h.init_eq]; exact h.eq_add_integral t ht).2

private lemma ae_deriv_comp_traj_eq
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {φ : ℝ → E → ℝ}
    (hφ : ∀ s ∈ Icc t₀ t₁, ContDiffAt ℝ 1 (Function.uncurry φ) (s, y s)) :
    ∀ᵐ s ∂volume.restrict (Icc t₀ t₁),
      deriv (fun r ↦ φ r (y r)) s =
        deriv (fun τ ↦ φ τ (y s)) s +
          fderiv ℝ (φ s) (y s) (controlAffineRHS f g s (y s) (u s)) := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt] with s hys hs
  have hdφ : HasFDerivAt (Function.uncurry φ)
      (fderiv ℝ (Function.uncurry φ) (s, y s)) (s, y s) :=
    ((hφ s hs).differentiableAt one_ne_zero).hasFDerivAt
  set Dφ := fderiv ℝ (Function.uncurry φ) (s, y s)
  set V := controlAffineRHS f g s (y s) (u s)
  have hd_tot : HasDerivAt (fun r ↦ φ r (y r)) (Dφ (1, V)) s :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry φ) (f := fun r ↦ (r, y r)) s hdφ
      ((hasDerivAt_id s).prodMk (hys hs))
  have hd_t : HasDerivAt (fun τ ↦ φ τ (y s)) (Dφ (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry φ) (f := fun τ ↦ (τ, y s)) s hdφ
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (y s)))
  have hd_z : HasFDerivAt (φ s) (Dφ.comp (ContinuousLinearMap.inr ℝ ℝ E)) (y s) :=
    HasFDerivAt.comp (g := Function.uncurry φ) (y s) hdφ
      ((hasFDerivAt_const s (y s)).prodMk (hasFDerivAt_id (y s)))
  have hsplit : ((1 : ℝ), V) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), V) := by simp
  rw [hd_tot.deriv, hd_t.deriv, hd_z.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, hsplit, map_add]

/-- Interval integrability of the chain-rule derivative along an admissible trajectory for a
jointly $C^1$ test function $\varphi$ along the trajectory graph. -/
theorem IsAdmissibleControlTrajOn.intervalIntegrable_deriv_add_fderiv
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {φ : ℝ → E → ℝ}
    (hφ : ∀ s ∈ Icc t₀ t₁, ContDiffAt ℝ 1 (Function.uncurry φ) (s, y s)) :
    IntervalIntegrable
      (fun s ↦ deriv (fun τ ↦ φ τ (y s)) s +
        fderiv ℝ (φ s) (y s) (controlAffineRHS f g s (y s) (u s))) volume t₀ t₁ := by
  have hγ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (s, y s)) t₀ t₁ :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      h.absolutelyContinuousOnInterval
  have hψ_ac : AbsolutelyContinuousOnInterval (fun s ↦ φ s (y s)) t₀ t₁ :=
    hγ_ac.comp_of_contDiffAt (φ := Function.uncurry φ) fun q hq ↦ by
      obtain ⟨s, hs, rfl⟩ := hq
      rw [uIcc_of_le h.le] at hs
      exact hφ s hs
  refine hψ_ac.intervalIntegrable_deriv.congr_ae ?_
  rw [uIoc_of_le h.le]
  exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (ae_deriv_comp_traj_eq h hφ)

/-- **Carathéodory chain-rule fundamental theorem of calculus along admissible trajectories.**
If $\varphi : \mathbb{R} \to E \to \mathbb{R}$ is $C^1$ at $(s, y(s))$ for every
$s \in [t_0, t_1]$, then
$\varphi(t_1, y(t_1)) - \varphi(t_0, y(t_0)) = \int_{t_0}^{t_1}
(\partial_t \varphi(s, y(s)) + D_y \varphi(s, y(s)) (f(s, y(s)) + g(s, y(s)) u(s)))\,ds$. -/
theorem IsAdmissibleControlTrajOn.sub_eq_integral_deriv_add_fderiv
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {φ : ℝ → E → ℝ}
    (hφ : ∀ s ∈ Icc t₀ t₁, ContDiffAt ℝ 1 (Function.uncurry φ) (s, y s)) :
    φ t₁ (y t₁) - φ t₀ (y t₀) =
      ∫ s in t₀..t₁, (deriv (fun τ ↦ φ τ (y s)) s +
        fderiv ℝ (φ s) (y s) (controlAffineRHS f g s (y s) (u s))) := by
  have hγ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (s, y s)) t₀ t₁ :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      h.absolutelyContinuousOnInterval
  have hψ_ac : AbsolutelyContinuousOnInterval (fun s ↦ φ s (y s)) t₀ t₁ :=
    hγ_ac.comp_of_contDiffAt (φ := Function.uncurry φ) fun q hq ↦ by
      obtain ⟨s, hs, rfl⟩ := hq
      rw [uIcc_of_le h.le] at hs
      exact hφ s hs
  rw [← hψ_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le h.le, ← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (ae_deriv_comp_traj_eq h hφ)

/-- Autonomous specialization of `IsAdmissibleControlTrajOn.sub_eq_integral_deriv_add_fderiv`
for $\psi : E \to \mathbb{R}$ that is $C^1$ along $y([t_0, t_1])$. -/
theorem IsAdmissibleControlTrajOn.sub_eq_integral_fderiv
    (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) {ψ : E → ℝ}
    (hψ : ∀ s ∈ Icc t₀ t₁, ContDiffAt ℝ 1 ψ (y s)) :
    ψ (y t₁) - ψ (y t₀) =
      ∫ s in t₀..t₁, fderiv ℝ ψ (y s) (controlAffineRHS f g s (y s) (u s)) := by
  have hftc := h.sub_eq_integral_deriv_add_fderiv (φ := fun _ z ↦ ψ z) fun s hs ↦
    (hψ s hs).comp (s, y s) contDiffAt_snd
  simpa only [deriv_const, zero_add] using hftc

end ClassicalDerivAndFTC
end AdmissibleTrajectories

/-! ### 4. $L^1$-Grönwall Trajectory Comparison and Carathéodory Uniqueness -/

section Uniqueness

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [NormedSpace ℝ U] in
/-- Every $L^2(t_0, t_1; U)$ control has $L^1$-integrable norm on $[t_0, t_1]$. -/
theorem integrableOn_norm_of_memLp_two {t₀ t₁ : ℝ} {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    IntegrableOn (fun s ↦ ‖u s‖) (Icc t₀ t₁) volume := by
  have : IsFiniteMeasure (volume.restrict (Icc t₀ t₁)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact (hu.integrable one_le_two).norm

omit [NormedSpace ℝ U] in
/-- Affine combinations $A + B \|u(s)\|$ of an $L^2$ control norm are $L^1$-integrable on
$[t_0, t_1]$. -/
theorem integrableOn_affine_norm_control {t₀ t₁ : ℝ} {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) (A B : ℝ) :
    IntegrableOn (fun s ↦ A + B * ‖u s‖) (Icc t₀ t₁) volume :=
  ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
    ((integrableOn_norm_of_memLp_two hu).const_mul B)).congr_fun (fun _ _ ↦ rfl) measurableSet_Icc

private lemma integrableOn_mul_continuousOn_Icc {k φ : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b) volume) (hφ : ContinuousOn φ (Icc a b)) :
    IntegrableOn (fun s ↦ k s * φ s) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hφ.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- General $L^1$-Grönwall comparison bound between two admissible trajectories on $[t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.norm_sub_le_of_rhs_lip
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω₁ Ω₂ : Set E}
    {t₀ t₁ : ℝ} {x₁ x₂ : E} {u₁ u₂ : ℝ → U} {y₁ y₂ : ℝ → E} {k rem : ℝ → ℝ}
    (hy₁ : IsAdmissibleControlTrajOn f g Ω₁ t₀ t₁ x₁ u₁ y₁)
    (hy₂ : IsAdmissibleControlTrajOn f g Ω₂ t₀ t₁ x₂ u₂ y₂)
    (hk_int : IntegrableOn k (Icc t₀ t₁) volume) (hk_nn : ∀ s ∈ Icc t₀ t₁, 0 ≤ k s)
    (hrem_int : IntegrableOn rem (Icc t₀ t₁) volume) (hrem_nn : ∀ s ∈ Icc t₀ t₁, 0 ≤ rem s)
    (hpt : ∀ s ∈ Icc t₀ t₁,
      ‖controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₂ s)‖ ≤
        k s * ‖y₁ s - y₂ s‖ + rem s) :
    ∀ t ∈ Icc t₀ t₁,
      ‖y₁ t - y₂ t‖ ≤ Real.exp (∫ s in t₀..t, k s) * (‖x₁ - x₂‖ + ∫ s in t₀..t, rem s) := by
  intro t ht
  have hφ_cont : ContinuousOn (fun s ↦ ‖y₁ s - y₂ s‖) (Icc t₀ t₁) :=
    (hy₁.continuousOn.sub hy₂.continuousOn).norm
  have hkφ_int : IntegrableOn (fun s ↦ k s * ‖y₁ s - y₂ s‖) (Icc t₀ t₁) volume :=
    integrableOn_mul_continuousOn_Icc hk_int hφ_cont
  have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr hy₁.le
  let C : ℝ := ‖x₁ - x₂‖ + ∫ s in t₀..t, rem s
  have hrem_it : IntervalIntegrable rem volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hrem_int.mono_set hsub)
  have hgr : ∀ r ∈ Icc t₀ t, ‖y₁ r - y₂ r‖ ≤ C + ∫ s in t₀..r, k s * ‖y₁ s - y₂ s‖ := by
    intro r hr
    have hr₁ : r ∈ Icc t₀ t₁ := hsub hr
    have hkφ_ir : IntervalIntegrable (fun s ↦ k s * ‖y₁ s - y₂ s‖) volume t₀ r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hkφ_int.mono_set (Icc_subset_Icc_right hr₁.2))
    have hrem_ir : IntervalIntegrable rem volume t₀ r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hrem_int.mono_set (Icc_subset_Icc_right hr₁.2))
    have hdiff_eq : y₁ r - y₂ r = (x₁ - x₂) + ∫ s in t₀..r,
        (controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₂ s)) := by
      rw [hy₁.eq_add_integral r hr₁, hy₂.eq_add_integral r hr₁,
        intervalIntegral.integral_sub (hy₁.intervalIntegrable_rhs_sub ht₀_mem hr₁ hr.1)
          (hy₂.intervalIntegrable_rhs_sub ht₀_mem hr₁ hr.1)]
      abel
    have hrem_mono : (∫ s in t₀..r, rem s) ≤ ∫ s in t₀..t, rem s :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          hrem_nn s ⟨hs.1.le, hs.2.trans ht.2⟩) hrem_it
    have hpt_ae : ∀ᵐ s, s ∈ Ioc t₀ r →
        ‖controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₂ s)‖ ≤
          k s * ‖y₁ s - y₂ s‖ + rem s :=
      Filter.Eventually.of_forall fun s hs ↦ hpt s ⟨hs.1.le, hs.2.trans hr₁.2⟩
    calc ‖y₁ r - y₂ r‖
      _ ≤ ‖x₁ - x₂‖ + ‖∫ s in t₀..r,
            (controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₂ s))‖ := by
          rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ ‖x₁ - x₂‖ + ∫ s in t₀..r, (k s * ‖y₁ s - y₂ s‖ + rem s) :=
          add_le_add le_rfl
            (intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt_ae (hkφ_ir.add hrem_ir))
      _ = ‖x₁ - x₂‖ + (∫ s in t₀..r, rem s) + ∫ s in t₀..r, k s * ‖y₁ s - y₂ s‖ := by
          rw [intervalIntegral.integral_add hkφ_ir hrem_ir]; ring
      _ ≤ C + ∫ s in t₀..r, k s * ‖y₁ s - y₂ s‖ := by linarith
  linarith [ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (hφ_cont.mono hsub) (hk_int.mono_set hsub)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hk_nn s (hsub hs))
    hgr t ⟨ht.1, le_rfl⟩]

/-- Pointwise state-difference bound on `controlAffineRHS` under a shared control value `v`. -/
theorem norm_controlAffineRHS_sub_same_control_le
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {s Lf Lg : ℝ} {z₁ z₂ : E} {v : U}
    (hf : ‖f s z₁ - f s z₂‖ ≤ Lf * ‖z₁ - z₂‖) (hg : ‖g s z₁ - g s z₂‖ ≤ Lg * ‖z₁ - z₂‖) :
    ‖controlAffineRHS f g s z₁ v - controlAffineRHS f g s z₂ v‖ ≤
      (Lf + Lg * ‖v‖) * ‖z₁ - z₂‖ := by
  have hdiff : controlAffineRHS f g s z₁ v - controlAffineRHS f g s z₂ v =
      (f s z₁ - f s z₂) + (g s z₁ - g s z₂) v := by
    simp only [controlAffineRHS_apply, FunLike.coe_sub, Pi.sub_apply]
    abel
  rw [hdiff]
  calc ‖(f s z₁ - f s z₂) + (g s z₁ - g s z₂) v‖
    _ ≤ ‖f s z₁ - f s z₂‖ + ‖(g s z₁ - g s z₂) v‖ := norm_add_le _ _
    _ ≤ Lf * ‖z₁ - z₂‖ + (Lg * ‖z₁ - z₂‖) * ‖v‖ :=
        add_le_add hf (((g s z₁ - g s z₂).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
    _ = (Lf + Lg * ‖v‖) * ‖z₁ - z₂‖ := by ring

/-- **Carathéodory uniqueness under local Lipschitz regularity** on closed balls uniformly in
$t \in [t_0, t_1]$. -/
theorem IsAdmissibleControlTrajOn.eq_on_of_locallyLipschitz
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω₁ Ω₂ : Set E}
    {t₀ t₁ : ℝ} {x : E} {u₁ u₂ : ℝ → U} {y₁ y₂ : ℝ → E}
    (hy₁ : IsAdmissibleControlTrajOn f g Ω₁ t₀ t₁ x u₁ y₁)
    (hy₂ : IsAdmissibleControlTrajOn f g Ω₂ t₀ t₁ x u₂ y₂)
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂)
    (hlip_f : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖) :
    ∀ t ∈ Icc t₀ t₁, y₁ t = y₂ t := by
  have hy₂' : IsAdmissibleControlTrajOn f g Ω₂ t₀ t₁ x u₁ y₂ := hy₂.congr_control_ae hu.symm
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₂'.continuousOn
  set R : ℝ := max (max M₁ M₂) 0
  obtain ⟨Lf, hLf0, hLf⟩ := hlip_f R
  obtain ⟨Lg, hLg0, hLg⟩ := hlip_g R
  have hmem₁ : ∀ s ∈ Icc t₀ t₁, y₁ s ∈ Metric.closedBall (0 : E) R := fun s hs ↦
    mem_closedBall_zero_iff.mpr ((hM₁ s hs).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0)))
  have hmem₂ : ∀ s ∈ Icc t₀ t₁, y₂ s ∈ Metric.closedBall (0 : E) R := fun s hs ↦
    mem_closedBall_zero_iff.mpr ((hM₂ s hs).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0)))
  have hpt : ∀ s ∈ Icc t₀ t₁,
      ‖controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₁ s)‖ ≤
        (Lf + Lg * ‖u₁ s‖) * ‖y₁ s - y₂ s‖ + 0 := fun s hs ↦ by
    rw [add_zero]
    exact norm_controlAffineRHS_sub_same_control_le
      (hLf s hs _ (hmem₁ s hs) _ (hmem₂ s hs)) (hLg s hs _ (hmem₁ s hs) _ (hmem₂ s hs))
  intro t ht
  have hle := hy₁.norm_sub_le_of_rhs_lip hy₂'
    (integrableOn_affine_norm_control hy₁.memLp_control Lf Lg) (fun _ _ ↦ by positivity)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ ↦ le_rfl) hpt t ht
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Carathéodory uniqueness under `LipschitzOnWith`** on a common state domain $\Omega$. -/
theorem IsAdmissibleControlTrajOn.eq_on_of_lipschitzOnWith
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ : ℝ} {K_f K_g : ℝ≥0} {x : E} {u₁ u₂ : ℝ → U} {y₁ y₂ : ℝ → E}
    (hy₁ : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y₁)
    (hy₂ : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₂ y₂)
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂)
    (hlip_f : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith K_f (f t) Ω)
    (hlip_g : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith K_g (g t) Ω) :
    ∀ t ∈ Icc t₀ t₁, y₁ t = y₂ t := by
  have hy₂' : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y₂ := hy₂.congr_control_ae hu.symm
  have hpt : ∀ s ∈ Icc t₀ t₁,
      ‖controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₁ s)‖ ≤
        ((K_f : ℝ) + (K_g : ℝ) * ‖u₁ s‖) * ‖y₁ s - y₂ s‖ + 0 := fun s hs ↦ by
    rw [add_zero]
    exact norm_controlAffineRHS_sub_same_control_le
      ((hlip_f s hs).norm_sub_le (hy₁.mem_domain s hs) (hy₂'.mem_domain s hs))
      ((hlip_g s hs).norm_sub_le (hy₁.mem_domain s hs) (hy₂'.mem_domain s hs))
  intro t ht
  have hle := hy₁.norm_sub_le_of_rhs_lip hy₂'
    (integrableOn_affine_norm_control hy₁.memLp_control K_f K_g) (fun _ _ ↦ by positivity)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ ↦ le_rfl) hpt t ht
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end Uniqueness

/-! ### 5. Domain-Authentic Trajectory Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive admissibility witness on `EuclideanSpace ℝ (Fin 2)` over $[0, 1]$ with active
trajectory $y(t) = (1 - t/2) x$ under constant control $u(t) = (-1/2) x$. -/
theorem isAdmissibleControlTrajOn_integrator_euclidean_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleControlTrajOn
      (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ 0 1 x
      (fun _ ↦ (-1 / 2 : ℝ) • x) (fun t ↦ (1 - t / 2) • x) := by
  have : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  refine IsAdmissibleControlTrajOn.of_hasDerivAt zero_le_one
    (((continuous_const.sub (continuous_id.div_const 2)).smul continuous_const).continuousOn)
    (fun _ _ ↦ mem_univ _) (by simp [sub_zero, one_smul]) (memLp_const ((-1 / 2 : ℝ) • x))
    ((integrableOn_const (C := (-1 / 2 : ℝ) • x) (hs := measure_Icc_lt_top.ne)).congr_fun
      (fun _ _ ↦ by simp [controlAffineRHS_apply]) measurableSet_Icc) fun t _ ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-1 / 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const 2)).congr_deriv
      (by norm_num)
  simpa [controlAffineRHS_apply] using hd.smul_const x

/-- Negative non-triviality witness: `IsAdmissibleControlTrajOn` is refutable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isAdmissibleControlTrajOn_euclidean_fin2 :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2)) (y : ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsAdmissibleControlTrajOn
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ 0 1 0 u y := by
  refine ⟨0, Function.const ℝ (EuclideanSpace.single 0 (1 : ℝ)), fun hadm ↦ ?_⟩
  have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := by simpa using hadm.init_eq
  have h1 : (1 : ℝ) = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  norm_num at h1

end Witnesses

end Papers.arxiv_2104_06108
