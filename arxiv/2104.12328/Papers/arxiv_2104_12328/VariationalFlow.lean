module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2104_12328.ControlFlow
public import Papers.arxiv_2104_12328.PicardOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.ODE.Gronwall

/-!
# Variational Flow, Smooth Dependence, and Regular Boundedness

Establishes smooth initial-state dependence of nonlinear controlled ODE flows `x' = f(x, u)` with
piecewise-continuous inputs `u`, the variational fundamental operator `MHE.flowDeriv` (`Φ_f`), and
time-uniform higher-order derivative bounds under regular boundedness (`arXiv:2104.12328`,
Section 4.3 and Appendix C), building on `Papers.arxiv-2104.12328.PicardOperators`:

1. **Smooth initial-state dependence and variational derivative (`MHE.flowDeriv`)**:
   `C^m` smoothness of `MHE.controlFlowPath` and `MHE.controlFlow` via the Banach implicit function
   theorem, joint continuity `MHE.continuousOn_flowDeriv`, and the variational integral equation
   `MHE.flowDeriv_eq_id_add_integral`.
2. **Regular boundedness (`MHE.IsRegularlyBoundedAt`) and higher-order variational bounds**:
   global reference-trajectory boundedness `MHE.IsRegularlyBoundedAt.exists_bound_refTraj`, uniform
   `C²` and `C³` variational operator bounds `MHE.IsRegularlyBoundedAt.exists_bound_flowDeriv` and
   `MHE.IsRegularlyBoundedAt.exists_bound_flowDeriv_three`, and nontrivial positive/negative
   witnesses `MHE.regularlyBoundedAt_witnesses`.

## Main declarations

* Smooth flow & variational derivative: `MHE.controlFlowPath`,
  `MHE.controlFlowPath_eq_const_add_primCLM`, `MHE.contDiff_controlFlowPath`,
  `MHE.contDiff_controlFlow_xi`, `MHE.flowDeriv`, `MHE.flowDeriv_self`, `MHE.contDiff_flowDeriv_xi`,
  `MHE.continuousOn_flowDeriv`, `MHE.flowDeriv_apply_eq_add_integral`,
  `MHE.flowDeriv_eq_id_add_integral`.
* Regular boundedness: `MHE.IsRegularlyBoundedAt`, `MHE.IsRegularlyBoundedAt.exists_bound_refTraj`,
  `MHE.IsRegularlyBoundedAt.exists_bound_flowDeriv`,
  `MHE.IsRegularlyBoundedAt.exists_bound_flowDeriv_three`, `MHE.regularlyBoundedAt_witnesses`.

## Source correspondence

- `ex_article.tex`:
  - Section 4.2–4.3 (`\label{def:grammian}`, `\label{as:three_times_diff}`, `\label{as:U_compact}`,
    `\label{def:regular_bound}`, `\label{lem:regular_bound_diff}`).
  - Appendix C (`\label{app:regular_bound_diff}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2104_12328.MHE

/-! ## 1. Smooth Dependence of `controlFlowPath`, `controlFlow`, and `flowDeriv` -/

section SmoothFlow

variable {n_x n_u : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}

private noncomputable def constPathCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) : E →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ContinuousMap.const (Icc a b) ξ
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    fun ξ ↦ by rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg ξ)]; intro _; exact le_rfl

@[simp] private lemma constPathCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ξ : E) (s : Icc a b) : constPathCLM E a b ξ s = ξ := rfl

private lemma norm_constPathCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ξ : E) : ‖constPathCLM E a b ξ‖ ≤ ‖ξ‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg ξ)]; intro _; exact le_rfl

/-- Bundled solution trajectory `s ↦ controlFlow f u s s₁ ξ` in `C(Icc s₁ s₂, ℝ^{n_x})` for `C¹`
dynamics `f`, piecewise-continuous `u`, and `0 ≤ s₁ ≤ s₂`. -/
noncomputable def controlFlowPath
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₁ s₂ : ℝ) (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) :=
  ⟨fun s ↦ controlFlow f u s.1 s₁ ξ,
    (isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ).1.comp_continuous
      continuous_subtype_val Subtype.prop⟩

theorem controlFlowPath_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₁ s₂ : ℝ) (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂ ξ =
      ⟨fun s ↦ controlFlow f u s.1 s₁ ξ,
        (isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ).1.comp_continuous
          continuous_subtype_val Subtype.prop⟩ := rfl

@[simp, grind =] theorem controlFlowPath_apply {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ : EuclideanSpace ℝ (Fin n_x)) (s : Icc s₁ s₂) :
    controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂ ξ s = controlFlow f u s.1 s₁ ξ := rfl

/-- Fixed-point Picard equation for `controlFlowPath` in `C(Icc s₁ s₂, ℝ^{n_x})`. -/
theorem controlFlowPath_eq_const_add_primCLM {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂ ξ =
      ContinuousMap.const (Icc s₁ s₂) ξ +
        primCLM (EuclideanSpace ℝ (Fin n_x)) hs₁₂
          (nemLp hu hs₁ hs₁₂ hf.continuous
            (controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂ ξ)) := by
  let γ := controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂ ξ
  have hsol := isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ
  refine ContinuousMap.ext fun s ↦ ?_
  have hsol_s : controlFlow f u s.1 s₁ ξ = _ := hsol.2 s.1 s.2
  rw [ContinuousMap.add_apply, ContinuousMap.const_apply, primCLM_apply, controlFlowPath_apply,
    hsol_s]
  congr 1
  have hsub : uIoc s₁ s.1 ⊆ Icc s₁ s₂ :=
    uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
  refine intervalIntegral.integral_congr_ae_restrict ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (nemLp_coeFn_ae hu hs₁ hs₁₂
      hf.continuous γ), ae_restrict_mem measurableSet_uIoc] with τ hcoe hτ
  rw [hcoe, IccExtend_of_mem hs₁₂ γ (hsub hτ), controlFlowPath_apply]

private lemma eq_controlFlowPath_of_picard_zero {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) {ξ : EuclideanSpace ℝ (Fin n_x)}
    {γ : C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x))}
    (h0 : γ - constPathCLM _ s₁ s₂ ξ -
      primCLM _ hs₁₂ (nemLp hu hs₁ hs₁₂ hf.continuous γ) = 0) :
    γ = controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂ ξ := by
  have hγ_eq : γ = constPathCLM _ s₁ s₂ ξ +
      primCLM _ hs₁₂ (nemLp hu hs₁ hs₁₂ hf.continuous γ) := by
    rw [sub_sub, sub_eq_zero] at h0; exact h0
  have hsol : IsControlSol f u s₁ s₂ ξ (IccExtend hs₁₂ γ) := by
    refine ⟨γ.continuous.Icc_extend'.continuousOn, fun s hs ↦ ?_⟩
    rw [IccExtend_of_mem hs₁₂ γ hs]
    have happ := congr_arg (fun η : C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) ↦ η ⟨s, hs⟩) hγ_eq
    simp only [ContinuousMap.add_apply, constPathCLM_apply, primCLM_apply] at happ
    rw [happ]
    congr 1
    have hsub : uIoc s₁ s ⊆ Icc s₁ s₂ :=
      uIoc_of_le hs.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    exact intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset hsub (nemLp_coeFn_ae hu hs₁ hs₁₂ hf.continuous γ))
  refine ContinuousMap.ext fun s ↦ ?_
  rw [controlFlowPath_apply, controlFlow_eq_of_isControlSol hf hu hs₁ hsol s.1 s.2,
    IccExtend_of_mem hs₁₂ γ s.2]

/-- `C^m` smoothness (`1 ≤ m`) of `ξ ↦ controlFlowPath ... ξ` into the Banach space
`C(Icc s₁ s₂, ℝ^{n_x})`, proved via the Banach-space implicit function theorem applied to the
Picard residual. -/
theorem contDiff_controlFlowPath {s₁ s₂ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    ContDiff ℝ m
      (controlFlowPath f u s₁ s₂ (hf.of_le (by exact_mod_cast hm)) hu hflow hs₁ hs₁₂) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hm)
  let Γ := controlFlowPath f u s₁ s₂ hf1 hu hflow hs₁ hs₁₂
  let Ψ : EuclideanSpace ℝ (Fin n_x) × C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) →
      C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) := fun p ↦
    p.2 - constPathCLM (EuclideanSpace ℝ (Fin n_x)) s₁ s₂ p.1 -
      primCLM (EuclideanSpace ℝ (Fin n_x)) hs₁₂ (nemLp hu hs₁ hs₁₂ hf.continuous p.2)
  have hΨ : ContDiff ℝ m Ψ :=
    (contDiff_snd.sub
      ((constPathCLM (EuclideanSpace ℝ (Fin n_x)) s₁ s₂).contDiff.comp contDiff_fst)).sub
      ((primCLM (EuclideanSpace ℝ (Fin n_x)) hs₁₂).contDiff.comp
        ((contDiff_nemLp hu hs₁ hs₁₂ hf).comp contDiff_snd))
  have hm_ne : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  let L_inl := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
    (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))
    (EuclideanSpace ℝ (Fin n_x))).flip
      (.inl ℝ (EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_u))))
  have hf₁_cont : Continuous (fun p ↦ L_inl (fderiv ℝ f p)) :=
    L_inl.continuous.comp (hf1.continuous_fderiv one_ne_zero)
  rw [contDiff_iff_contDiffAt]
  intro ξ₀
  let u₀ : EuclideanSpace ℝ (Fin n_x) × C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) := (ξ₀, Γ ξ₀)
  have hΨ_u₀ : Ψ u₀ = 0 := by
    have heq := controlFlowPath_eq_const_add_primCLM hf1 hu hflow hs₁ hs₁₂ ξ₀
    dsimp only [Ψ, u₀, Γ]
    change Γ ξ₀ - ContinuousMap.const (Icc s₁ s₂) ξ₀ -
      primCLM (EuclideanSpace ℝ (Fin n_x)) hs₁₂ (nemLp hu hs₁ hs₁₂ hf1.continuous (Γ ξ₀)) = 0
    rw [sub_sub, sub_eq_zero]; exact heq
  let M₀ := nemLp hu hs₁ hs₁₂ hf₁_cont (Γ ξ₀)
  have hfd_inr : HasFDerivAt (fun γ ↦ Ψ (ξ₀, γ))
      (ContinuousLinearMap.id ℝ C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) -
        (primCLM (EuclideanSpace ℝ (Fin n_x)) hs₁₂).comp
          (evalPathCLM (EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x)) hs₁₂ M₀))
      (Γ ξ₀) :=
    ((hasFDerivAt_id (Γ ξ₀)).sub_const
      (constPathCLM (EuclideanSpace ℝ (Fin n_x)) s₁ s₂ ξ₀)).sub
      ((primCLM (EuclideanSpace ℝ (Fin n_x)) hs₁₂).hasFDerivAt.comp (Γ ξ₀)
        (hasFDerivAt_nemLp hu hs₁ hs₁₂ hf1 (Γ ξ₀)))
  have hfderiv_comp :
      fderiv ℝ Ψ u₀ ∘L
        .inr ℝ (EuclideanSpace ℝ (Fin n_x)) C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) =
      ContinuousLinearMap.id ℝ C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) -
        (primCLM (EuclideanSpace ℝ (Fin n_x)) hs₁₂).comp
          (evalPathCLM (EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x)) hs₁₂ M₀) := by
    have hinr : HasFDerivAt (fun γ : C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) ↦ (ξ₀, γ))
        (.inr ℝ (EuclideanSpace ℝ (Fin n_x)) C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x))) (Γ ξ₀) :=
      (hasFDerivAt_const ξ₀ (Γ ξ₀)).prodMk (hasFDerivAt_id (Γ ξ₀))
    exact ((hΨ.differentiable hm_ne u₀).hasFDerivAt.comp (Γ ξ₀) hinr).unique hfd_inr
  have hi : (fderiv ℝ Ψ u₀ ∘L
      .inr ℝ (EuclideanSpace ℝ (Fin n_x))
        C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x))).IsInvertible :=
    hfderiv_comp ▸ picardLinearIsInvertible hs₁₂ M₀
  obtain ⟨W, hW_open, hξ₀W, hψ_smooth⟩ :=
    hΨ.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (mem_univ u₀) hm_ne hi
  let hΨ_at : ContDiffAt ℝ m Ψ u₀ := hΨ.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (mem_univ u₀))
  have hev : hΨ_at.implicitFunction hm_ne hi =ᶠ[𝓝 ξ₀] Γ := by
    filter_upwards [hΨ_at.eventually_apply_implicitFunction hm_ne hi] with ξ hξ
    rw [hΨ_u₀] at hξ
    exact eq_controlFlowPath_of_picard_zero hf1 hu hflow hs₁ hs₁₂ hξ
  exact (hψ_smooth.contDiffAt (hW_open.mem_nhds hξ₀W)).congr_of_eventuallyEq hev.symm

/-- `C^m` smoothness (`1 ≤ m`) of the controlled ODE flow `ξ ↦ controlFlow f u s s₁ ξ` for all
times `s, s₁ : ℝ`. -/
theorem contDiff_controlFlow_xi {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (s s₁ : ℝ) :
    ContDiff ℝ m (fun ξ ↦ controlFlow f u s s₁ ξ) := by
  by_cases h : 0 ≤ s₁ ∧ s₁ ≤ s
  · exact (ContinuousMap.evalCLM ℝ (⟨s, h.2, le_rfl⟩ : Icc s₁ s)).contDiff.comp
      (contDiff_controlFlowPath hm hf hu hflow h.1 h.2)
  · have heq : (fun ξ ↦ controlFlow f u s s₁ ξ) = id := by
      ext ξ; rw [controlFlow_def, dite_eq_right (fun hc ↦ h ⟨hc.1, hc.2.1⟩)]; rfl
    rw [heq]; exact contDiff_id

/-- Variational fundamental operator `Φ_f(s₂; s₁, ξ, u) := D_ξ φ_f(s₂; s₁, ξ, u)` of the controlled
ODE flow with respect to the initial state `ξ`. -/
noncomputable def flowDeriv
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₂ s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x) :=
  fderiv ℝ (fun ξ' ↦ controlFlow f u s₂ s₁ ξ') ξ

theorem flowDeriv_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₂ s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    flowDeriv f u s₂ s₁ ξ = fderiv ℝ (fun ξ' ↦ controlFlow f u s₂ s₁ ξ') ξ := rfl

@[simp, grind =] theorem flowDeriv_self
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    flowDeriv f u s₁ s₁ ξ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_x)) := by
  simp [flowDeriv_def]

/-- `C^m` smoothness of `ξ ↦ flowDeriv f u s s₁ ξ` when `f` is `C^{m + 1}`. -/
theorem contDiff_flowDeriv_xi {m : ℕ} (hf : ContDiff ℝ (m + 1) f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (s s₁ : ℝ) :
    ContDiff ℝ m (fun ξ ↦ flowDeriv f u s s₁ ξ) := by
  have hflow_smooth := contDiff_controlFlow_xi (Nat.le_add_left 1 m) hf hu hflow s s₁
  exact (contDiff_succ_iff_fderiv.mp
    (by exact_mod_cast hflow_smooth :
      ContDiff ℝ ((m : ℕ∞ω) + 1) (fun ξ ↦ controlFlow f u s s₁ ξ))).2.2

private lemma flowDeriv_eq_evalCLM_comp_fderiv {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (s : Icc s₁ s₂) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    flowDeriv f u s.1 s₁ ξ =
      (ContinuousMap.evalCLM ℝ s).comp
        (fderiv ℝ (controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂) ξ) := by
  have hpath := (contDiff_controlFlowPath le_rfl hf hu hflow hs₁ hs₁₂).differentiable one_ne_zero ξ
  exact ((ContinuousMap.evalCLM ℝ s).hasFDerivAt.comp ξ hpath.hasFDerivAt).fderiv

private lemma fderiv_controlFlowPath_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℝ} {g : E × EuclideanSpace ℝ (Fin n_u) → E}
    (hg : ContDiff ℝ 1 g) (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b)
    {Γ : E → C(Icc a b, E)} (hΓ_diff : Differentiable ℝ Γ)
    (hΓ_eq : ∀ ξ, Γ ξ = constPathCLM E a b ξ + primCLM E hab (nemLp hu ha hab hg.continuous (Γ ξ)))
    (ξ : E) :
    fderiv ℝ Γ ξ =
      constPathCLM E a b +
        ((primCLM E hab).comp
          (evalPathCLM E E hab
            (nemLp hu ha hab
              (((ContinuousLinearMap.compL ℝ E (E × EuclideanSpace ℝ (Fin n_u)) E).flip
                (.inl ℝ E _)).continuous.comp (hg.continuous_fderiv one_ne_zero)) (Γ ξ)))).comp
          (fderiv ℝ Γ ξ) := by
  have hfd_lhs : HasFDerivAt Γ (fderiv ℝ Γ ξ) ξ := (hΓ_diff ξ).hasFDerivAt
  have hnem := (hasFDerivAt_nemLp hu ha hab hg (Γ ξ)).comp ξ hfd_lhs
  have hfd_rhs := ((constPathCLM E a b).hasFDerivAt.add
    ((primCLM E hab).hasFDerivAt.comp ξ hnem)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ hΓ_eq z)
  exact hfd_lhs.unique hfd_rhs

private lemma opNorm_le_sum_euclideanBasis {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : EuclideanSpace ℝ (Fin n_x) →L[ℝ] Y) :
    ‖T‖ ≤ ∑ i : Fin n_x, ‖T (EuclideanSpace.single i 1)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = ∑ i : Fin n_x, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  calc
    ‖T v‖ = ‖∑ i : Fin n_x, v i • T (EuclideanSpace.single i 1)‖ := by
      conv_lhs => rw [hv]
      rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i : Fin n_x, ‖v i • T (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n_x, ‖v‖ * ‖T (EuclideanSpace.single i 1)‖ :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : Fin n_x, ‖T (EuclideanSpace.single i 1)‖) * ‖v‖ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Joint continuity of `(s, ξ) ↦ flowDeriv f u s s₁ ξ` on `Icc s₁ s₂ ×ˢ univ` (`0 ≤ s₁ ≤ s₂`). -/
theorem continuousOn_flowDeriv {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n_x) ↦ flowDeriv f u p.1 s₁ p.2)
      (Icc s₁ s₂ ×ˢ univ) := by
  let Γ := controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂
  have hD₁_cont : Continuous (fderiv ℝ Γ) :=
    (contDiff_controlFlowPath le_rfl hf hu hflow hs₁ hs₁₂).continuous_fderiv one_ne_zero
  have hcol_cont : ∀ i : Fin n_x, Continuous
      (fun p : Icc s₁ s₂ × EuclideanSpace ℝ (Fin n_x) ↦
        fderiv ℝ Γ p.2 (EuclideanSpace.single i 1) p.1) := fun i ↦
    continuous_eval.comp ((((ContinuousLinearMap.apply ℝ _
      (EuclideanSpace.single i 1)).continuous.comp hD₁_cont).comp continuous_snd).prodMk
      continuous_fst)
  rintro ⟨s₀, ξ₀⟩ ⟨hs₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont_sum : Continuous
      (fun p : Icc s₁ s₂ × EuclideanSpace ℝ (Fin n_x) ↦ ∑ i ∈ Finset.univ,
        ‖fderiv ℝ Γ p.2 (EuclideanSpace.single i 1) p.1 -
          fderiv ℝ Γ ξ₀ (EuclideanSpace.single i 1) ⟨s₀, hs₀⟩‖) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin n_x)) ?_ ?_
    · exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ Finset.sum_empty.symm
    · intro i s hi ih
      exact (((hcol_cont i).sub
        (continuous_const (y := fderiv ℝ Γ ξ₀ (EuclideanSpace.single i 1) ⟨s₀, hs₀⟩))
        ).norm.add ih).congr fun p ↦ by simp [Finset.sum_insert hi]
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hcont_sum.continuousAt (x := (⟨s₀, hs₀⟩, ξ₀))) ε hε
  have hzero : (∑ i ∈ (Finset.univ : Finset (Fin n_x)),
      ‖fderiv ℝ Γ ξ₀ (EuclideanSpace.single i 1) ⟨s₀, hs₀⟩ -
        fderiv ℝ Γ ξ₀ (EuclideanSpace.single i 1) ⟨s₀, hs₀⟩‖) = 0 := by simp
  rw [hzero] at hball
  refine ⟨δ, hδ, fun ⟨s, ξ⟩ ⟨hs, _⟩ hdist ↦ ?_⟩
  have hdist_sub : dist ((⟨s, hs⟩ : Icc s₁ s₂), ξ) (⟨s₀, hs₀⟩, ξ₀) < δ := by
    rw [Prod.dist_eq, Subtype.dist_eq]; rwa [Prod.dist_eq] at hdist
  have hlt := hball hdist_sub
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hlt
  rw [dist_eq_norm]
  refine ((opNorm_le_sum_euclideanBasis _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    ).trans_lt hlt
  rw [sub_apply, flowDeriv_eq_evalCLM_comp_fderiv hf hu hflow hs₁ hs₁₂ ⟨s, hs⟩ ξ,
    flowDeriv_eq_evalCLM_comp_fderiv hf hu hflow hs₁ hs₁₂ ⟨s₀, hs₀⟩ ξ₀]
  rfl

/-- Vector-applied variational integral equation for `flowDeriv f u s s₁ ξ v` on `[s₁, s₂]`
(`0 ≤ s₁`). -/
theorem flowDeriv_apply_eq_add_integral {s₁ s₂ s : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs : s ∈ Icc s₁ s₂) (ξ v : EuclideanSpace ℝ (Fin n_x)) :
    flowDeriv f u s s₁ ξ v =
      v + ∫ τ in s₁..s,
        ((fderiv ℝ f (controlFlow f u τ s₁ ξ, u τ)).comp (.inl ℝ _ _))
          (flowDeriv f u τ s₁ ξ v) := by
  have hs₁₂ : s₁ ≤ s₂ := hs.1.trans hs.2
  let Γ := controlFlowPath f u s₁ s₂ hf hu hflow hs₁ hs₁₂
  have hf₁_cont : Continuous (fun p ↦
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
        (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))
        (EuclideanSpace ℝ (Fin n_x))).flip (.inl ℝ _ _)) (fderiv ℝ f p)) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
      (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))
      (EuclideanSpace ℝ (Fin n_x))).flip (.inl ℝ _ _)).continuous.comp
        (hf.continuous_fderiv one_ne_zero)
  have hΓ_diff := (contDiff_controlFlowPath le_rfl hf hu hflow hs₁ hs₁₂).differentiable one_ne_zero
  have hfd_eq := fderiv_controlFlowPath_eq hf hu hs₁ hs₁₂ hΓ_diff
    (controlFlowPath_eq_const_add_primCLM hf hu hflow hs₁ hs₁₂) ξ
  have happ := congr_arg
    (fun T : EuclideanSpace ℝ (Fin n_x) →L[ℝ] C(Icc s₁ s₂, EuclideanSpace ℝ (Fin n_x)) ↦
      T v ⟨s, hs⟩) hfd_eq
  rw [flowDeriv_eq_evalCLM_comp_fderiv hf hu hflow hs₁ hs₁₂ ⟨s, hs⟩ ξ]
  change (fderiv ℝ Γ ξ v) ⟨s, hs⟩ = _
  rw [happ, add_apply, ContinuousMap.add_apply, constPathCLM_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    primCLM_evalPathCLM_apply hs₁₂ _ _ ⟨s, hs⟩]
  congr 1
  have hsub : uIoc s₁ s ⊆ Icc s₁ s₂ :=
    uIoc_of_le hs.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  refine intervalIntegral.integral_congr_ae_restrict ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (nemLp_coeFn_ae hu hs₁ hs₁₂ hf₁_cont (Γ ξ)),
    ae_restrict_mem measurableSet_uIoc] with τ hcoe hτ
  have hτ_mem : τ ∈ Icc s₁ s₂ := hsub hτ
  rw [hcoe, IccExtend_of_mem hs₁₂ (Γ ξ) hτ_mem, IccExtend_of_mem hs₁₂ (fderiv ℝ Γ ξ v) hτ_mem,
    controlFlowPath_apply, flowDeriv_eq_evalCLM_comp_fderiv hf hu hflow hs₁ hs₁₂ ⟨τ, hτ_mem⟩ ξ]
  rfl

/-- Operator-valued variational integral equation for `flowDeriv f u s s₁ ξ` on `[s₁, s₂]`
(`0 ≤ s₁`). -/
theorem flowDeriv_eq_id_add_integral {s₁ s₂ s : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs : s ∈ Icc s₁ s₂) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    flowDeriv f u s s₁ ξ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_x)) +
        ∫ τ in s₁..s,
          ((fderiv ℝ f (controlFlow f u τ s₁ ξ, u τ)).comp (.inl ℝ _ _)).comp
            (flowDeriv f u τ s₁ ξ) := by
  have hs₁₂ : s₁ ≤ s₂ := hs.1.trans hs.2
  have hγ_cont : ContinuousOn (fun τ ↦ controlFlow f u τ s₁ ξ) (Icc s₁ s) :=
    (isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ).1.mono (Icc_subset_Icc_right hs.2)
  have hΦ_cont : ContinuousOn (fun τ ↦ flowDeriv f u τ s₁ ξ) (Icc s₁ s) :=
    (continuousOn_flowDeriv hf hu hflow hs₁ hs₁₂).comp
      (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.trans hs.2⟩, trivial⟩
  let L_inl := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
    (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))
    (EuclideanSpace ℝ (Fin n_x))).flip (.inl ℝ _ _))
  have h1 : Continuous
      (fun p : (EuclideanSpace ℝ (Fin n_x) ×
          (EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x))) ×
          EuclideanSpace ℝ (Fin n_u) ↦
        L_inl (fderiv ℝ f (p.1.1, p.2))) :=
    L_inl.continuous.comp ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_fst.fst.prodMk continuous_snd))
  have hψ_cont : Continuous
      (fun p : (EuclideanSpace ℝ (Fin n_x) ×
          (EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x))) ×
          EuclideanSpace ℝ (Fin n_u) ↦
        (L_inl (fderiv ℝ f (p.1.1, p.2))).comp p.1.2) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x))
      (EuclideanSpace ℝ (Fin n_x))).continuous.comp h1).clm_apply continuous_fst.snd
  have hint : IntervalIntegrable
      (fun τ ↦ ((fderiv ℝ f (controlFlow f u τ s₁ ξ, u τ)).comp (.inl ℝ _ _)).comp
        (flowDeriv f u τ s₁ ξ))
      volume s₁ s :=
    hu.intervalIntegrable_comp hs₁ hs.1 (hγ_cont.prodMk hΦ_cont) hψ_cont
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [add_apply, ContinuousLinearMap.id_apply, flowDeriv_apply_eq_add_integral hf hu hflow hs₁ hs]
  congr 1
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] using
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n_x)) v).intervalIntegral_comp_comm hint

end SmoothFlow

/-! ## 2. Regular Boundedness (`IsRegularlyBoundedAt`) and Uniform Variational Bounds -/

section RegularBoundedness

section HigherPicardBounds

variable {n_u : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}

private noncomputable def statePartDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E × EuclideanSpace ℝ (Fin n_u) → F) : E × EuclideanSpace ℝ (Fin n_u) → (E →L[ℝ] F) :=
  (((ContinuousLinearMap.compL ℝ E (E × EuclideanSpace ℝ (Fin n_u)) F).flip (.inl ℝ E _)) ∘
    fderiv ℝ g)

omit [FiniteDimensional ℝ E] in
private lemma contDiff_statePartDeriv {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E × EuclideanSpace ℝ (Fin n_u) → F} (hg : ContDiff ℝ (m + 1) g) :
    ContDiff ℝ m (statePartDeriv g) :=
  (((ContinuousLinearMap.compL ℝ E (E × EuclideanSpace ℝ (Fin n_u)) F).flip
    (.inl ℝ E _)).contDiff).comp
      (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hg : ContDiff ℝ ((m : ℕ∞ω) + 1) g)).2.2

private lemma second_picard_deriv_eq_and_bound {a b σ₁ σ₂ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) {g : E × EuclideanSpace ℝ (Fin n_u) → E}
    (hg : ContDiff ℝ 2 g) (hu : IsPiecewiseContinuousInput u U) {Γ : E → C(Icc a b, E)}
    (hΓ : ContDiff ℝ 2 Γ)
    (hΓ_eq : ∀ z, Γ z = constPathCLM E a b z +
      primCLM E hab (nemLp hu ha hab hg.continuous (Γ z))) :
    let hg₁_c1 : ContDiff ℝ 1 (statePartDeriv g) := contDiff_statePartDeriv hg
    let hg₂_cont : Continuous (statePartDeriv (statePartDeriv g)) :=
      (contDiff_statePartDeriv hg₁_c1).continuous
    let D₁ := fderiv ℝ Γ
    let D₂ := fderiv ℝ D₁
    let P := primCLM E hab
    let B₁ := evalPathCLM E E hab
    let B₂ := evalPathCLM E (E →L[ℝ] E) hab
    (∀ z v₂ v₁, D₂ z v₂ v₁ =
      P (B₁ (B₂ (nemLp hu ha hab hg₂_cont (Γ z)) (D₁ z v₂)) (D₁ z v₁)) +
        P (B₁ (nemLp hu ha hab hg₁_c1.continuous (Γ z)) (D₂ z v₂ v₁))) ∧
    (∀ ξ, ‖nemLp hu ha hab hg₁_c1.continuous (Γ ξ)‖ ≤ σ₁ →
      ‖nemLp hu ha hab hg₂_cont (Γ ξ)‖ ≤ σ₂ →
      (∀ v₁, ‖D₁ ξ v₁‖ ≤ Real.exp (σ₁ * (b - a)) * ‖v₁‖) ∧
      (∀ v₂ v₁, ‖D₂ ξ v₂ v₁‖ ≤
        ((b - a) * σ₂ * Real.exp (σ₁ * (b - a)) ^ 2 * Real.exp (σ₁ * (b - a))) *
          ‖v₂‖ * ‖v₁‖)) := by
  intro hg₁_c1 hg₂_cont D₁ D₂ P B₁ B₂
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hΓ_c1 : ContDiff ℝ 1 Γ := hΓ.of_le (by norm_num)
  have hD₁_c1 : ContDiff ℝ 1 D₁ :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hΓ : ContDiff ℝ ((1 : ℕ∞ω) + 1) Γ)).2.2
  let A₁ := fun z ↦ nemLp hu ha hab hg₁_c1.continuous (Γ z)
  let A₂ := fun z ↦ nemLp hu ha hab hg₂_cont (Γ z)
  have hG₁_eq : ∀ z v₁, D₁ z v₁ = constPathCLM E a b v₁ + P (B₁ (A₁ z) (D₁ z v₁)) := fun z v₁ ↦
    congr_arg (fun T : E →L[ℝ] C(Icc a b, E) ↦ T v₁)
      (fderiv_controlFlowPath_eq hg1 hu ha hab (hΓ_c1.differentiable one_ne_zero) hΓ_eq z)
  have hG₂_eq : ∀ z v₂ v₁,
      D₂ z v₂ v₁ = P (B₁ (B₂ (A₂ z) (D₁ z v₂)) (D₁ z v₁)) + P (B₁ (A₁ z) (D₂ z v₂ v₁)) := by
    intro z v₂ v₁
    have hΓ_fd : HasFDerivAt Γ (D₁ z) z := (hΓ_c1.differentiable one_ne_zero z).hasFDerivAt
    have hA₁_fd : HasFDerivAt A₁ ((B₂ (A₂ z)).comp (D₁ z)) z :=
      (hasFDerivAt_nemLp hu ha hab hg₁_c1 (Γ z)).comp z hΓ_fd
    let ap₁ := ContinuousLinearMap.apply ℝ C(Icc a b, E) v₁
    have hG₁_fd : HasFDerivAt (fun w ↦ D₁ w v₁) (ap₁.comp (D₂ z)) z :=
      ap₁.hasFDerivAt.comp z (hD₁_c1.differentiable one_ne_zero z).hasFDerivAt
    have hbil := B₁.hasFDerivAt_of_bilinear hA₁_fd hG₁_fd
    have hrhs_fd := ((P.hasFDerivAt.comp z hbil).const_add (constPathCLM E a b v₁)
      ).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ hG₁_eq w v₁)
    have happ := congr_arg (fun T : E →L[ℝ] C(Icc a b, E) ↦ T v₂) (hG₁_fd.unique hrhs_fd)
    simp only [ap₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.compL_apply, map_add] at happ
    conv_lhs => rw [happ]
    exact add_comm _ _
  refine ⟨hG₂_eq, fun ξ hA₁_norm hA₂_norm ↦ ?_⟩
  let L₁ := Real.exp (σ₁ * (b - a))
  have hL₁_nonneg : 0 ≤ L₁ := Real.exp_nonneg _
  have hD₁_bound : ∀ v₁, ‖D₁ ξ v₁‖ ≤ L₁ * ‖v₁‖ := fun v₁ ↦ by
    calc
      ‖D₁ ξ v₁‖ ≤ ‖constPathCLM E a b v₁‖ * L₁ :=
        norm_le_mul_exp_of_eq_add_primCLM hab hσ₁ hA₁_norm (hG₁_eq ξ v₁)
      _ ≤ ‖v₁‖ * L₁ := mul_le_mul_of_nonneg_right (norm_constPathCLM_le v₁) hL₁_nonneg
      _ = L₁ * ‖v₁‖ := mul_comm _ _
  refine ⟨hD₁_bound, fun v₂ v₁ ↦ ?_⟩
  have hB₂_le : ‖B₂ (A₂ ξ) (D₁ ξ v₂)‖ ≤ σ₂ * (L₁ * ‖v₂‖) :=
    (norm_evalPathCLM_le hab (A₂ ξ) (D₁ ξ v₂)).trans
      (mul_le_mul hA₂_norm (hD₁_bound v₂) (norm_nonneg _) hσ₂)
  have hB₁_le : ‖B₁ (B₂ (A₂ ξ) (D₁ ξ v₂)) (D₁ ξ v₁)‖ ≤ (σ₂ * (L₁ * ‖v₂‖)) * (L₁ * ‖v₁‖) :=
    (norm_evalPathCLM_le hab _ _).trans (mul_le_mul hB₂_le (hD₁_bound v₁) (norm_nonneg _)
      (mul_nonneg hσ₂ (mul_nonneg hL₁_nonneg (norm_nonneg v₂))))
  have hw_norm : ‖P (B₁ (B₂ (A₂ ξ) (D₁ ξ v₂)) (D₁ ξ v₁))‖ ≤
      (b - a) * σ₂ * L₁ ^ 2 * ‖v₂‖ * ‖v₁‖ := by
    calc
      _ ≤ (b - a) * ((σ₂ * (L₁ * ‖v₂‖)) * (L₁ * ‖v₁‖)) :=
        (norm_primCLM_le hab _).trans (mul_le_mul_of_nonneg_left hB₁_le (sub_nonneg.mpr hab))
      _ = (b - a) * σ₂ * L₁ ^ 2 * ‖v₂‖ * ‖v₁‖ := by ring
  calc
    ‖D₂ ξ v₂ v₁‖ ≤ ((b - a) * σ₂ * L₁ ^ 2 * ‖v₂‖ * ‖v₁‖) * L₁ :=
      (norm_le_mul_exp_of_eq_add_primCLM hab hσ₁ hA₁_norm (hG₂_eq ξ v₂ v₁)).trans
        (mul_le_mul_of_nonneg_right hw_norm hL₁_nonneg)
    _ = ((b - a) * σ₂ * L₁ ^ 2 * L₁) * ‖v₂‖ * ‖v₁‖ := by ring

private lemma third_picard_deriv_bound {a b σ₁ σ₂ σ₃ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hσ₃ : 0 ≤ σ₃) {g : E × EuclideanSpace ℝ (Fin n_u) → E}
    (hg : ContDiff ℝ 3 g) (hu : IsPiecewiseContinuousInput u U) {Γ : E → C(Icc a b, E)}
    (hΓ : ContDiff ℝ 3 Γ)
    (hΓ_eq : ∀ z, Γ z = constPathCLM E a b z +
      primCLM E hab (nemLp hu ha hab hg.continuous (Γ z))) (ξ : E) :
    let hg₁_c2 : ContDiff ℝ 2 (statePartDeriv g) := contDiff_statePartDeriv hg
    let hg₂_c1 : ContDiff ℝ 1 (statePartDeriv (statePartDeriv g)) :=
      contDiff_statePartDeriv hg₁_c2
    let hg₃_cont : Continuous (statePartDeriv (statePartDeriv (statePartDeriv g))) :=
      (contDiff_statePartDeriv hg₂_c1).continuous
    let L₁ := Real.exp (σ₁ * (b - a))
    let L₂ := max 1 ((b - a) * σ₂ * L₁ ^ 2 * L₁)
    let L₃ := max 1 ((b - a) * (σ₃ * L₁ ^ 3 + 3 * σ₂ * L₂ * L₁) * L₁)
    ‖nemLp hu ha hab hg₁_c2.continuous (Γ ξ)‖ ≤ σ₁ →
      ‖nemLp hu ha hab hg₂_c1.continuous (Γ ξ)‖ ≤ σ₂ →
      ‖nemLp hu ha hab hg₃_cont (Γ ξ)‖ ≤ σ₃ →
      (∀ v₁, ‖fderiv ℝ Γ ξ v₁‖ ≤ L₁ * ‖v₁‖) ∧
      (∀ v₂ v₁, ‖fderiv ℝ (fderiv ℝ Γ) ξ v₂ v₁‖ ≤ L₂ * ‖v₂‖ * ‖v₁‖) ∧
      (∀ v₃ v₂ v₁, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Γ)) ξ v₃ v₂ v₁‖ ≤
        L₃ * ‖v₃‖ * ‖v₂‖ * ‖v₁‖) := by
  intro hg₁_c2 hg₂_c1 hg₃_cont L₁ L₂ L₃ hA₁_norm hA₂_norm hA₃_norm
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hg₁_c1 : ContDiff ℝ 1 (statePartDeriv g) := hg₁_c2.of_le (by norm_num)
  have hΓ_c2 : ContDiff ℝ 2 Γ := hΓ.of_le (by norm_num)
  have hΓ_c1 : ContDiff ℝ 1 Γ := hΓ.of_le (by norm_num)
  let D₁ := fderiv ℝ Γ
  let D₂ := fderiv ℝ D₁
  let D₃ := fderiv ℝ D₂
  have hD₁_c2 : ContDiff ℝ 2 D₁ :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hΓ : ContDiff ℝ ((2 : ℕ∞ω) + 1) Γ)).2.2
  have hD₁_c1 : ContDiff ℝ 1 D₁ := hD₁_c2.of_le (by norm_num)
  have hD₂_c1 : ContDiff ℝ 1 D₂ :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hD₁_c2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) D₁)).2.2
  obtain ⟨hG₂_eq_all, hbounds₂⟩ := second_picard_deriv_eq_and_bound ha hab hσ₁ hσ₂ hg2 hu hΓ_c2
    hΓ_eq
  obtain ⟨hD₁_b, hD₂_raw⟩ := hbounds₂ ξ hA₁_norm hA₂_norm
  have hD₂_b : ∀ v₂ v₁, ‖D₂ ξ v₂ v₁‖ ≤ L₂ * ‖v₂‖ * ‖v₁‖ := fun v₂ v₁ ↦
    (hD₂_raw v₂ v₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v₂)) (norm_nonneg v₁))
  let P := primCLM E hab
  let B₁ := evalPathCLM E E hab
  let B₂ := evalPathCLM E (E →L[ℝ] E) hab
  let B₃ := evalPathCLM E (E →L[ℝ] E →L[ℝ] E) hab
  let A₁ := fun z ↦ nemLp hu ha hab hg₁_c1.continuous (Γ z)
  let A₂ := fun z ↦ nemLp hu ha hab hg₂_c1.continuous (Γ z)
  let A₃ := fun z ↦ nemLp hu ha hab hg₃_cont (Γ z)
  have hL₁_pos : 0 < L₁ := Real.exp_pos _
  refine ⟨hD₁_b, hD₂_b, fun v₃ v₂ v₁ ↦ ?_⟩
  have hΓ_fd : HasFDerivAt Γ (D₁ ξ) ξ := (hΓ_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hA₁_fd : HasFDerivAt A₁ ((B₂ (A₂ ξ)).comp (D₁ ξ)) ξ :=
    (hasFDerivAt_nemLp hu ha hab hg₁_c1 (Γ ξ)).comp ξ hΓ_fd
  have hA₂_fd : HasFDerivAt A₂ ((B₃ (A₃ ξ)).comp (D₁ ξ)) ξ :=
    (hasFDerivAt_nemLp hu ha hab hg₂_c1 (Γ ξ)).comp ξ hΓ_fd
  let ap₁ := fun w : E ↦ ContinuousLinearMap.apply ℝ C(Icc a b, E) w
  let ap₂ := fun w₂ w₁ : E ↦
    (ap₁ w₁).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] C(Icc a b, E)) w₂)
  have hG₁_v₁_fd : HasFDerivAt (fun z ↦ D₁ z v₁) ((ap₁ v₁).comp (D₂ ξ)) ξ :=
    (ap₁ v₁).hasFDerivAt.comp ξ (hD₁_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hG₁_v₂_fd : HasFDerivAt (fun z ↦ D₁ z v₂) ((ap₁ v₂).comp (D₂ ξ)) ξ :=
    (ap₁ v₂).hasFDerivAt.comp ξ (hD₁_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hG₂_fd : HasFDerivAt (fun z ↦ D₂ z v₂ v₁) ((ap₂ v₂ v₁).comp (D₃ ξ)) ξ :=
    (ap₂ v₂ v₁).hasFDerivAt.comp ξ (hD₂_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hB₂_fd := B₂.hasFDerivAt_of_bilinear hA₂_fd hG₁_v₂_fd
  have hterm1_fd := P.hasFDerivAt.comp ξ (B₁.hasFDerivAt_of_bilinear hB₂_fd hG₁_v₁_fd)
  have hterm2_fd := P.hasFDerivAt.comp ξ (B₁.hasFDerivAt_of_bilinear hA₁_fd hG₂_fd)
  have hrhs_fd := (hterm1_fd.add hterm2_fd).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ hG₂_eq_all z v₂ v₁)
  have happ := congr_arg (fun T : E →L[ℝ] C(Icc a b, E) ↦ T v₃) (hG₂_fd.unique hrhs_fd)
  simp only [ap₁, ap₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply] at happ
  let q₁ := B₁ (B₂ (A₂ ξ) (D₁ ξ v₂)) (D₂ ξ v₃ v₁)
  let q₂ := B₁ (B₂ (A₂ ξ) (D₂ ξ v₃ v₂) + B₂ (B₃ (A₃ ξ) (D₁ ξ v₃)) (D₁ ξ v₂)) (D₁ ξ v₁)
  let q₃ := B₁ (B₂ (A₂ ξ) (D₁ ξ v₃)) (D₂ ξ v₂ v₁)
  have hG₃_eq : D₃ ξ v₃ v₂ v₁ = P (q₁ + q₂ + q₃) + P (B₁ (A₁ ξ) (D₃ ξ v₃ v₂ v₁)) := by
    conv_lhs => rw [happ]
    rw [P.map_add (B₁ (A₁ ξ) (D₃ ξ v₃ v₂ v₁)) q₃, ← add_assoc,
      add_right_comm (P (q₁ + q₂)) (P (B₁ (A₁ ξ) (D₃ ξ v₃ v₂ v₁))) (P q₃),
      ← P.map_add (q₁ + q₂) q₃]
  have hB₂_D₁ : ∀ v, ‖B₂ (A₂ ξ) (D₁ ξ v)‖ ≤ σ₂ * (L₁ * ‖v‖) := fun v ↦
    (norm_evalPathCLM_le hab (A₂ ξ) (D₁ ξ v)).trans
      (mul_le_mul hA₂_norm (hD₁_b v) (norm_nonneg _) hσ₂)
  have hq₁ : ‖q₁‖ ≤ σ₂ * L₂ * L₁ * ‖v₃‖ * ‖v₂‖ * ‖v₁‖ :=
    ((norm_evalPathCLM_le hab (B₂ (A₂ ξ) (D₁ ξ v₂)) (D₂ ξ v₃ v₁)).trans
      (mul_le_mul (hB₂_D₁ v₂) (hD₂_b v₃ v₁) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hq₃ : ‖q₃‖ ≤ σ₂ * L₂ * L₁ * ‖v₃‖ * ‖v₂‖ * ‖v₁‖ :=
    ((norm_evalPathCLM_le hab (B₂ (A₂ ξ) (D₁ ξ v₃)) (D₂ ξ v₂ v₁)).trans
      (mul_le_mul (hB₂_D₁ v₃) (hD₂_b v₂ v₁) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hq₂ : ‖q₂‖ ≤ (σ₂ * L₂ * L₁ + σ₃ * L₁ ^ 3) * ‖v₃‖ * ‖v₂‖ * ‖v₁‖ := by
    have hb₁ : ‖B₂ (A₂ ξ) (D₂ ξ v₃ v₂)‖ ≤ σ₂ * (L₂ * ‖v₃‖ * ‖v₂‖) :=
      (norm_evalPathCLM_le hab (A₂ ξ) (D₂ ξ v₃ v₂)).trans
        (mul_le_mul hA₂_norm (hD₂_b v₃ v₂) (norm_nonneg _) hσ₂)
    have hb₂_in : ‖B₃ (A₃ ξ) (D₁ ξ v₃)‖ ≤ σ₃ * (L₁ * ‖v₃‖) :=
      (norm_evalPathCLM_le hab (A₃ ξ) (D₁ ξ v₃)).trans
        (mul_le_mul hA₃_norm (hD₁_b v₃) (norm_nonneg _) hσ₃)
    have hb₂ : ‖B₂ (B₃ (A₃ ξ) (D₁ ξ v₃)) (D₁ ξ v₂)‖ ≤ (σ₃ * (L₁ * ‖v₃‖)) * (L₁ * ‖v₂‖) :=
      (norm_evalPathCLM_le hab (B₃ (A₃ ξ) (D₁ ξ v₃)) (D₁ ξ v₂)).trans
        (mul_le_mul hb₂_in (hD₁_b v₂) (norm_nonneg _) (by positivity))
    have hsum : ‖B₂ (A₂ ξ) (D₂ ξ v₃ v₂) + B₂ (B₃ (A₃ ξ) (D₁ ξ v₃)) (D₁ ξ v₂)‖ ≤
        (σ₂ * L₂ + σ₃ * L₁ ^ 2) * ‖v₃‖ * ‖v₂‖ :=
      ((norm_add_le _ _).trans (add_le_add hb₁ hb₂)).trans_eq (by ring)
    exact ((norm_evalPathCLM_le hab _ (D₁ ξ v₁)).trans
      (mul_le_mul hsum (hD₁_b v₁) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hforcing : ‖P (q₁ + q₂ + q₃)‖ ≤
      (b - a) * (σ₃ * L₁ ^ 3 + 3 * σ₂ * L₂ * L₁) * ‖v₃‖ * ‖v₂‖ * ‖v₁‖ := by
    have htri : ‖q₁ + q₂ + q₃‖ ≤ (σ₃ * L₁ ^ 3 + 3 * σ₂ * L₂ * L₁) * ‖v₃‖ * ‖v₂‖ * ‖v₁‖ := by
      linarith [(norm_add_le (q₁ + q₂) q₃).trans (add_le_add (norm_add_le q₁ q₂) le_rfl)]
    exact ((norm_primCLM_le hab (q₁ + q₂ + q₃)).trans
      (mul_le_mul_of_nonneg_left htri (sub_nonneg.mpr hab))).trans_eq (by ring)
  calc
    ‖D₃ ξ v₃ v₂ v₁‖ ≤ ((b - a) * (σ₃ * L₁ ^ 3 + 3 * σ₂ * L₂ * L₁) * L₁) * ‖v₃‖ * ‖v₂‖ * ‖v₁‖ :=
      ((norm_le_mul_exp_of_eq_add_primCLM hab hσ₁ hA₁_norm hG₃_eq).trans
        (mul_le_mul_of_nonneg_right hforcing hL₁_pos.le)).trans_eq (by ring)
    _ ≤ L₃ * ‖v₃‖ * ‖v₂‖ * ‖v₁‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v₃)) (norm_nonneg v₂))
      (norm_nonneg v₁)

end HigherPicardBounds

variable {n_x n_u : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
  {x₀ : EuclideanSpace ℝ (Fin n_x)} {T : ℝ}

/-- Regular boundedness of `x' = f(x, u)` at initial state `x₀` with horizon `T`: existence of
uniform radius `R > 0` and tube bound `L > 0` such that `‖φ_f(s; t - T, ξ, u)‖ ≤ L` for all
`t ≥ T`, `s ∈ [t - T, t]`, and `ξ ∈ closedBall (x(t - T)) R`. -/
def IsRegularlyBoundedAt
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) (T : ℝ) : Prop :=
  ∃ R > 0, ∃ L > 0, ∀ t ≥ T, ∀ s ∈ Icc (t - T) t,
    ∀ ξ ∈ closedBall (refTraj f u x₀ (t - T)) R, ‖controlFlow f u s (t - T) ξ‖ ≤ L

theorem isRegularlyBoundedAt_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) (T : ℝ) :
    IsRegularlyBoundedAt f u x₀ T =
      (∃ R > 0, ∃ L > 0, ∀ t ≥ T, ∀ s ∈ Icc (t - T) t,
        ∀ ξ ∈ closedBall (refTraj f u x₀ (t - T)) R, ‖controlFlow f u s (t - T) ξ‖ ≤ L) := rfl

@[simp, grind =] theorem isRegularlyBoundedAt_iff :
    IsRegularlyBoundedAt f u x₀ T ↔
      ∃ R > 0, ∃ L > 0, ∀ t ≥ T, ∀ s ∈ Icc (t - T) t,
        ∀ ξ ∈ closedBall (refTraj f u x₀ (t - T)) R, ‖controlFlow f u s (t - T) ξ‖ ≤ L := Iff.rfl

/-- Under `IsRegularlyBoundedAt f u x₀ T` (`0 < T`), the reference trajectory `refTraj f u x₀` is
uniformly bounded across all `t ≥ 0`. -/
theorem IsRegularlyBoundedAt.exists_bound_refTraj (hT : 0 < T) (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ M > 0, ∀ t ≥ 0, ‖refTraj f u x₀ t‖ ≤ M := by
  obtain ⟨R, hR, L, hL, htube⟩ := hreg
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (isControlSol_controlFlow hf hu hflow le_rfl hT.le x₀).1
  refine ⟨max L M₀, lt_max_of_lt_left hL, fun t ht ↦ ?_⟩
  rcases le_or_gt t T with htT | hTt
  · exact (hM₀ t ⟨ht, htT⟩).trans (le_max_right L M₀)
  · have hs : t ∈ Icc (t - T) t := ⟨by linarith, le_rfl⟩
    rw [refTraj_eq_controlFlow hf hu hflow hTt.le hs x₀]
    exact (htube t hTt.le t hs (refTraj f u x₀ (t - T)) (mem_closedBall_self hR.le)).trans
      (le_max_left L M₀)

private lemma exists_compact_tube_bound {F : Type*} [NormedAddCommGroup F] {L : ℝ}
    (hU : IsCompact U) {ψ : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → F}
    (hψ : Continuous ψ) :
    ∃ σ ≥ 0, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_x)) L, ∀ w ∈ U, ‖ψ (x, w)‖ ≤ σ := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n_x)) L).prod
    hU).exists_bound_of_continuousOn hψ.continuousOn
  exact ⟨max B 0, le_max_right B 0, fun x hx w hw ↦ (hB (x, w) ⟨hx, hw⟩).trans (le_max_left B 0)⟩

/-- Uniform operator-norm bounds on `flowDeriv` and its first and second initial-state Fréchet
derivatives on moving-horizon tubes `closedBall (refTraj f u x₀ (t - T)) R` under `C³` dynamics,
compact `U`, and regular boundedness. -/
theorem IsRegularlyBoundedAt.exists_bound_flowDeriv_three (hT : 0 < T) (hf : ContDiff ℝ 3 f)
    (hU : IsCompact U) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ R > 0, ∃ L₁ > 0, ∃ L₂ > 0, ∃ L₃ > 0, ∀ t ≥ T, ∀ s ∈ Icc (t - T) t,
      ∀ ξ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ‖flowDeriv f u s (t - T) ξ‖ ≤ L₁ ∧
        ‖fderiv ℝ (fun ξ' ↦ flowDeriv f u s (t - T) ξ') ξ‖ ≤ L₂ ∧
        ‖fderiv ℝ (fderiv ℝ (fun ξ' ↦ flowDeriv f u s (t - T) ξ')) ξ‖ ≤ L₃ := by
  obtain ⟨R, hR, L, _, htube⟩ := hreg
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf₁_c2 : ContDiff ℝ 2 (statePartDeriv f) := contDiff_statePartDeriv hf
  have hf₂_c1 : ContDiff ℝ 1 (statePartDeriv (statePartDeriv f)) :=
    contDiff_statePartDeriv hf₁_c2
  have hf₃_cont : Continuous (statePartDeriv (statePartDeriv (statePartDeriv f))) :=
    (contDiff_statePartDeriv hf₂_c1).continuous
  obtain ⟨σ₁, hσ₁, hbound₁⟩ := exists_compact_tube_bound hU hf₁_c2.continuous
  obtain ⟨σ₂, hσ₂, hbound₂⟩ := exists_compact_tube_bound hU hf₂_c1.continuous
  obtain ⟨σ₃, hσ₃, hbound₃⟩ := exists_compact_tube_bound hU hf₃_cont
  let L₁ := Real.exp (σ₁ * T)
  let L₂ := max 1 (T * σ₂ * L₁ ^ 2 * L₁)
  let L₃ := max 1 (T * (σ₃ * L₁ ^ 3 + 3 * σ₂ * L₂ * L₁) * L₁)
  have hL₂_pos : 0 < L₂ := lt_max_of_lt_left zero_lt_one
  have hL₃_pos : 0 < L₃ := lt_max_of_lt_left zero_lt_one
  refine ⟨R, hR, L₁, Real.exp_pos _, L₂, hL₂_pos, L₃, hL₃_pos, fun t ht s hs ξ hξ ↦ ?_⟩
  have hs₁ : 0 ≤ t - T := sub_nonneg.mpr ht
  have hs₁₂ : t - T ≤ t := by linarith
  have hlen : t - (t - T) = T := sub_sub_cancel t T
  let Γ := controlFlowPath f u (t - T) t hf1 hu hflow hs₁ hs₁₂
  have hΓ_c3 : ContDiff ℝ 3 Γ := contDiff_controlFlowPath (by norm_num) hf hu hflow hs₁ hs₁₂
  have hD₁_c2 : ContDiff ℝ 2 (fderiv ℝ Γ) :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hΓ_c3 : ContDiff ℝ ((2 : ℕ∞ω) + 1) Γ)).2.2
  have hD₁_c1 : ContDiff ℝ 1 (fderiv ℝ Γ) := hD₁_c2.of_le (by norm_num)
  have hD₂_c1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ Γ)) :=
    (contDiff_succ_iff_fderiv.mp
      (by exact_mod_cast hD₁_c2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (fderiv ℝ Γ))).2.2
  have hA₁_norm : ‖nemLp hu hs₁ hs₁₂ hf₁_c2.continuous (Γ ξ)‖ ≤ σ₁ :=
    norm_nemLp_le_of_forall hu hs₁ hs₁₂ hf₁_c2.continuous (Γ ξ) hσ₁ fun τ ↦
      hbound₁ (Γ ξ τ) (mem_closedBall_zero_iff.mpr (htube t ht τ.1 τ.2 ξ hξ))
        (u τ.1) (hu.1 τ.1 (hs₁.trans τ.2.1))
  have hA₂_norm : ‖nemLp hu hs₁ hs₁₂ hf₂_c1.continuous (Γ ξ)‖ ≤ σ₂ :=
    norm_nemLp_le_of_forall hu hs₁ hs₁₂ hf₂_c1.continuous (Γ ξ) hσ₂ fun τ ↦
      hbound₂ (Γ ξ τ) (mem_closedBall_zero_iff.mpr (htube t ht τ.1 τ.2 ξ hξ))
        (u τ.1) (hu.1 τ.1 (hs₁.trans τ.2.1))
  have hA₃_norm : ‖nemLp hu hs₁ hs₁₂ hf₃_cont (Γ ξ)‖ ≤ σ₃ :=
    norm_nemLp_le_of_forall hu hs₁ hs₁₂ hf₃_cont (Γ ξ) hσ₃ fun τ ↦
      hbound₃ (Γ ξ τ) (mem_closedBall_zero_iff.mpr (htube t ht τ.1 τ.2 ξ hξ))
        (u τ.1) (hu.1 τ.1 (hs₁.trans τ.2.1))
  obtain ⟨hD₁_b, hD₂_b, hD₃_b⟩ := third_picard_deriv_bound hs₁ hs₁₂ hσ₁ hσ₂ hσ₃ hf hu hΓ_c3
    (controlFlowPath_eq_const_add_primCLM hf1 hu hflow hs₁ hs₁₂) ξ hA₁_norm hA₂_norm hA₃_norm
  simp only [hlen] at hD₁_b hD₂_b hD₃_b
  let ev₁ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
    C(Icc (t - T) t, EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x))
    (ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (t - T) t))
  let ev₂ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
    (EuclideanSpace ℝ (Fin n_x) →L[ℝ] C(Icc (t - T) t, EuclideanSpace ℝ (Fin n_x)))
    (EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x)) ev₁
  have hflowDeriv_eq : (fun ξ' ↦ flowDeriv f u s (t - T) ξ') = ⇑ev₁ ∘ fderiv ℝ Γ :=
    funext fun ξ' ↦ flowDeriv_eq_evalCLM_comp_fderiv hf1 hu hflow hs₁ hs₁₂ ⟨s, hs⟩ ξ'
  have hfd1_eq : fderiv ℝ (fun ξ' ↦ flowDeriv f u s (t - T) ξ') =
      ⇑ev₂ ∘ fderiv ℝ (fderiv ℝ Γ) := funext fun ξ' ↦ by
    rw [hflowDeriv_eq]
    exact (ev₁.hasFDerivAt.comp ξ' (hD₁_c1.differentiable one_ne_zero ξ').hasFDerivAt).fderiv
  refine ⟨(flowDeriv f u s (t - T) ξ).opNorm_le_bound (Real.exp_nonneg _) fun v₁ ↦ ?_, ?_, ?_⟩
  · rw [flowDeriv_eq_evalCLM_comp_fderiv hf1 hu hflow hs₁ hs₁₂ ⟨s, hs⟩ ξ]
    exact (ContinuousMap.norm_coe_le_norm (fderiv ℝ Γ ξ v₁) ⟨s, hs⟩).trans (hD₁_b v₁)
  · rw [congr_fun hfd1_eq ξ]
    refine (ev₂ (fderiv ℝ (fderiv ℝ Γ) ξ)).opNorm_le_bound hL₂_pos.le fun v₂ ↦
      (ev₂ (fderiv ℝ (fderiv ℝ Γ) ξ) v₂).opNorm_le_bound
        (mul_nonneg hL₂_pos.le (norm_nonneg v₂)) fun v₁ ↦
        (ContinuousMap.norm_coe_le_norm (fderiv ℝ (fderiv ℝ Γ) ξ v₂ v₁) ⟨s, hs⟩).trans
          (hD₂_b v₂ v₁)
  · rw [hfd1_eq,
      (ev₂.hasFDerivAt.comp ξ (hD₂_c1.differentiable one_ne_zero ξ).hasFDerivAt).fderiv]
    refine (ev₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ Γ)) ξ)).opNorm_le_bound hL₃_pos.le fun v₃ ↦
      (ev₂ (fderiv ℝ (fderiv ℝ (fderiv ℝ Γ)) ξ v₃)).opNorm_le_bound
        (mul_nonneg hL₃_pos.le (norm_nonneg v₃)) fun v₂ ↦
        (ev₂ (fderiv ℝ (fderiv ℝ (fderiv ℝ Γ)) ξ v₃) v₂).opNorm_le_bound
          (mul_nonneg (mul_nonneg hL₃_pos.le (norm_nonneg v₃)) (norm_nonneg v₂)) fun v₁ ↦
          (ContinuousMap.norm_coe_le_norm (fderiv ℝ (fderiv ℝ (fderiv ℝ Γ)) ξ v₃ v₂ v₁)
            ⟨s, hs⟩).trans (hD₃_b v₃ v₂ v₁)

/-- Uniform operator-norm bounds on `flowDeriv` and its first initial-state Fréchet derivative on
moving-horizon tubes `closedBall (refTraj f u x₀ (t - T)) R` under `C²` dynamics, compact `U`, and
regular boundedness. -/
theorem IsRegularlyBoundedAt.exists_bound_flowDeriv (hT : 0 < T) (hf : ContDiff ℝ 2 f)
    (hU : IsCompact U) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ R > 0, ∃ L₁ > 0, ∃ L₂ > 0, ∀ t ≥ T, ∀ s ∈ Icc (t - T) t,
      ∀ ξ ∈ closedBall (refTraj f u x₀ (t - T)) R,
        ‖flowDeriv f u s (t - T) ξ‖ ≤ L₁ ∧
        ‖fderiv ℝ (fun ξ' ↦ flowDeriv f u s (t - T) ξ') ξ‖ ≤ L₂ := by
  obtain ⟨R, hR, L, _, htube⟩ := hreg
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf₁_c1 : ContDiff ℝ 1 (statePartDeriv f) := contDiff_statePartDeriv hf
  have hf₂_cont : Continuous (statePartDeriv (statePartDeriv f)) :=
    (contDiff_statePartDeriv hf₁_c1).continuous
  obtain ⟨σ₁, hσ₁, hbound₁⟩ := exists_compact_tube_bound hU hf₁_c1.continuous
  obtain ⟨σ₂, hσ₂, hbound₂⟩ := exists_compact_tube_bound hU hf₂_cont
  let L₁ := Real.exp (σ₁ * T)
  let L₂ := max 1 (T * σ₂ * L₁ ^ 2 * L₁)
  have hL₂_pos : 0 < L₂ := lt_max_of_lt_left zero_lt_one
  refine ⟨R, hR, L₁, Real.exp_pos _, L₂, hL₂_pos, fun t ht s hs ξ hξ ↦ ?_⟩
  have hs₁ : 0 ≤ t - T := sub_nonneg.mpr ht
  have hs₁₂ : t - T ≤ t := by linarith
  let Γ := controlFlowPath f u (t - T) t hf1 hu hflow hs₁ hs₁₂
  have hΓ_c2 : ContDiff ℝ 2 Γ := contDiff_controlFlowPath (by norm_num) hf hu hflow hs₁ hs₁₂
  have hD₁_c1 : ContDiff ℝ 1 (fderiv ℝ Γ) :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hΓ_c2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) Γ)).2.2
  have hA₁_norm : ‖nemLp hu hs₁ hs₁₂ hf₁_c1.continuous (Γ ξ)‖ ≤ σ₁ :=
    norm_nemLp_le_of_forall hu hs₁ hs₁₂ hf₁_c1.continuous (Γ ξ) hσ₁ fun τ ↦
      hbound₁ (Γ ξ τ) (mem_closedBall_zero_iff.mpr (htube t ht τ.1 τ.2 ξ hξ))
        (u τ.1) (hu.1 τ.1 (hs₁.trans τ.2.1))
  have hA₂_norm : ‖nemLp hu hs₁ hs₁₂ hf₂_cont (Γ ξ)‖ ≤ σ₂ :=
    norm_nemLp_le_of_forall hu hs₁ hs₁₂ hf₂_cont (Γ ξ) hσ₂ fun τ ↦
      hbound₂ (Γ ξ τ) (mem_closedBall_zero_iff.mpr (htube t ht τ.1 τ.2 ξ hξ))
        (u τ.1) (hu.1 τ.1 (hs₁.trans τ.2.1))
  obtain ⟨_, hbounds⟩ := second_picard_deriv_eq_and_bound hs₁ hs₁₂ hσ₁ hσ₂ hf hu hΓ_c2
    (controlFlowPath_eq_const_add_primCLM hf1 hu hflow hs₁ hs₁₂)
  obtain ⟨hD₁_b, hD₂_b⟩ := hbounds ξ hA₁_norm hA₂_norm
  rw [sub_sub_cancel t T] at hD₁_b hD₂_b
  let ev₁ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
    C(Icc (t - T) t, EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x))
    (ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (t - T) t))
  have hflowDeriv_eq : (fun ξ' ↦ flowDeriv f u s (t - T) ξ') = ⇑ev₁ ∘ fderiv ℝ Γ :=
    funext fun ξ' ↦ flowDeriv_eq_evalCLM_comp_fderiv hf1 hu hflow hs₁ hs₁₂ ⟨s, hs⟩ ξ'
  refine ⟨(flowDeriv f u s (t - T) ξ).opNorm_le_bound (Real.exp_nonneg _) fun v₁ ↦ ?_, ?_⟩
  · rw [flowDeriv_eq_evalCLM_comp_fderiv hf1 hu hflow hs₁ hs₁₂ ⟨s, hs⟩ ξ]
    exact (ContinuousMap.norm_coe_le_norm (fderiv ℝ Γ ξ v₁) ⟨s, hs⟩).trans (hD₁_b v₁)
  · rw [hflowDeriv_eq,
      (ev₁.hasFDerivAt.comp ξ (hD₁_c1.differentiable one_ne_zero ξ).hasFDerivAt).fderiv]
    refine (ev₁.comp (fderiv ℝ (fderiv ℝ Γ) ξ)).opNorm_le_bound hL₂_pos.le fun v₂ ↦
      (ev₁ (fderiv ℝ (fderiv ℝ Γ) ξ v₂)).opNorm_le_bound
        (mul_nonneg hL₂_pos.le (norm_nonneg v₂)) fun v₁ ↦
        (ContinuousMap.norm_coe_le_norm (fderiv ℝ (fderiv ℝ Γ) ξ v₂ v₁) ⟨s, hs⟩).trans
          ((hD₂_b v₂ v₁).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v₂)) (norm_nonneg v₁)))

/-- Nontrivial positive and negative witnesses for `IsRegularlyBoundedAt` on
`EuclideanSpace ℝ (Fin d)` (`[NeZero d]`): the zero dynamics is regularly bounded at `0` with
horizon `1`, whereas a constant nonzero drift trajectory escapes every bounded tube as `t → ∞`. -/
theorem regularlyBoundedAt_witnesses (d : ℕ) [NeZero d] :
    (∃ (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (u : ℝ → EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ f ∧ IsPiecewiseContinuousInput u univ ∧ HasGlobalControlFlow f u ∧
        IsRegularlyBoundedAt f u 0 1) ∧
    (∃ (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (u : ℝ → EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ f ∧ IsPiecewiseContinuousInput u univ ∧ HasGlobalControlFlow f u ∧
        ¬ IsRegularlyBoundedAt f u 0 1) := by
  let u₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  have hu₀ : IsPiecewiseContinuousInput u₀ univ := isPiecewiseContinuousInput_const (mem_univ _)
  refine ⟨?_, ?_⟩
  · let f_pos : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ ↦ 0
    have hflow_pos : HasGlobalControlFlow f_pos u₀ := fun _ _ _ _ ξ ↦
      ⟨fun _ ↦ ξ, continuousOn_const, fun _ _ ↦ by simp [f_pos]⟩
    refine ⟨f_pos, u₀, contDiff_const, hu₀, hflow_pos, 1, zero_lt_one, 1, zero_lt_one,
      fun t ht s hs ξ hξ ↦ ?_⟩
    have hsol_ref : IsControlSol f_pos u₀ 0 (t - 1) 0 (fun _ ↦ 0) :=
      ⟨continuousOn_const, fun _ _ ↦ by simp [f_pos]⟩
    have href : refTraj f_pos u₀ 0 (t - 1) = 0 := by
      rw [refTraj_def]
      exact controlFlow_eq_of_isControlSol contDiff_const hu₀ le_rfl hsol_ref (t - 1)
        ⟨sub_nonneg.mpr ht, le_rfl⟩
    have hsol_ξ : IsControlSol f_pos u₀ (t - 1) t ξ (fun _ ↦ ξ) :=
      ⟨continuousOn_const, fun _ _ ↦ by simp [f_pos]⟩
    rw [controlFlow_eq_of_isControlSol contDiff_const hu₀ (sub_nonneg.mpr ht) hsol_ξ s hs]
    rwa [href, mem_closedBall_zero_iff] at hξ
  · let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
    let f_neg : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ ↦ v₀
    have hflow_neg : HasGlobalControlFlow f_neg u₀ := fun s₁ _ _ _ ξ ↦
      ⟨fun s ↦ ξ + (s - s₁) • v₀,
        continuousOn_const.add ((continuousOn_id.sub continuousOn_const).smul continuousOn_const),
        fun _ _ ↦ by simp [f_neg]⟩
    refine ⟨f_neg, u₀, contDiff_const, hu₀, hflow_neg, ?_⟩
    rintro ⟨R, hR, L, _, htube⟩
    let t := max 1 (L + 2)
    have ht : t ≥ 1 := le_max_left 1 (L + 2)
    have hsol_ref : IsControlSol f_neg u₀ 0 (t - 1) 0 (fun s ↦ s • v₀) :=
      ⟨continuousOn_id.smul continuousOn_const, fun _ _ ↦ by simp [f_neg]⟩
    have href : refTraj f_neg u₀ 0 (t - 1) = (t - 1) • v₀ := by
      rw [refTraj_def]
      exact controlFlow_eq_of_isControlSol contDiff_const hu₀ le_rfl hsol_ref (t - 1)
        ⟨sub_nonneg.mpr ht, le_rfl⟩
    have hbound := htube t ht (t - 1) ⟨le_rfl, by linarith⟩
      (refTraj f_neg u₀ 0 (t - 1)) (mem_closedBall_self hR.le)
    rw [controlFlow_self, href, norm_smul, hv₀_norm, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr ht)] at hbound
    linarith [le_max_right 1 (L + 2)]

end RegularBoundedness

end Papers.arxiv_2104_12328.MHE
