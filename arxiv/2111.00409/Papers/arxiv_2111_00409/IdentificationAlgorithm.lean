module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00409.DiscreteTimeConfig
public import Papers.arxiv_2111_00409.ContinuousTimeGram
public import Papers.arxiv_2111_00409.ContinuousTimeStandardNorms

/-!
# Closed-Form Step-Input Gram Entries, Algorithm 1, Metrics, and CT Joint Non-Vacuity

This module bridges `ContinuousTimeGram` and `ContinuousTimeStandardNorms` to obtain closed-form
expressions for `nuKernel`, `barNuKernel`, `kappaStep`, `barKappaStep`, and `stepConvRep` for the
standard continuous-time TC, DC, and SS kernels; formalizes Algorithm 1 in
discrete and continuous time together with the cross-validation metric and R-squared fit metric;
and proves
continuous-time joint non-vacuity of the main quadratic identification theorems on
`ScalarRKHS (restrictKernelIci (kernelTCCT e⁻¹))` from Sections V-A, V-B, V-C, and VI of Mohammad
Khosravi and Roy S. Smith, *"Kernel-based Impulse Response Identification with Side-Information on
Steady-State Gain"* (`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.nuKernel_rkhsKernelCT_kernelTCCT`,
  `barNuKernel_rkhsKernelCT_kernelTCCT`, `nuKernel_rkhsKernelCT_kernelDCCT`,
  `barNuKernel_rkhsKernelCT_kernelDCCT`, `nuKernel_rkhsKernelCT_kernelSSCT`, and
  `barNuKernel_rkhsKernelCT_kernelSSCT`: closed-form evaluations of `nuKernel` and `barNuKernel`
  for RKHSs carrying standard TC, DC, or SS kernels.
* `Papers.arxiv_2111_00409.algSSGID_of_gram`,
  `Papers.arxiv_2111_00409.algSSGID_discreteTime`, and
  `Papers.arxiv_2111_00409.algSSGID_continuousTime_step`: end-to-end correctness of
  Algorithm 1 in the general convex setting with extended-real interval
  `[δ_low, δ_high] : EReal` (Steps 2–8, both existence and finite-to-infinite optimality).
* `Papers.arxiv_2111_00409.algSSGID_quad_of_gram`,
  `Papers.arxiv_2111_00409.algSSGID_discreteTime_quad`, and
  `Papers.arxiv_2111_00409.algSSGID_continuousTime_step_quad`: end-to-end correctness of
  Algorithm 1 connecting the analytical Gram matrix configuration `Φ`, `A`,
  `a₀`, the KKT/closed-form coefficient vector `x⋆`, and the optimal impulse response `g⋆`.
* `Papers.arxiv_2111_00409.validationMetric_stepConvCLM`: prediction evaluation metric identity
  for step inputs.
* `Papers.arxiv_2111_00409.jointNonVacuity_continuousTime_tcInvE`: nontrivial continuous-time
  joint instantiation of the quadratic identification framework on
  `ScalarRKHS (restrictKernelIci (kernelTCCT e⁻¹))`.

## Source correspondence

* `sec_05_SettingUpOptimization.tex`, Section V-B: `nuKernel_rkhsKernelCT_*`,
  `barNuKernel_rkhsKernelCT_*`,
  `stepConvRep_apply_kernel*`.
* `sec_05_SettingUpOptimization.tex`, Algorithm 1 (`\label{alg:SSG_ID}`, lines 502–521),
  Section V-C (`\label{eqn:v_model_evaluation_metric}`, lines 522–525),
  `sec_04_MainOptimization.tex` (`\label{cor:main_thm_SE}`, line 377), and Section VI:
  `algSSGID_of_gram`, `algSSGID_discreteTime`,
  `algSSGID_continuousTime_step`, `algSSGID_quad_of_gram`, `algSSGID_discreteTime_quad`,
  `algSSGID_continuousTime_step_quad`, `validationMetric_stepConvCLM`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix Interval Topology
open MeasureTheory Filter Set

/-! ### Section 1: Standard-Kernel Closed Forms for `stepConvRep`, `nuKernel`, and `barNuKernel` -/

section StandardCTKernelGramBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]

private lemma intervalIntegral_eq_of_eqOn_nonneg {k₁ k₂ : ℝ → ℝ → ℝ}
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), k₁ s t = k₂ s t)
    {s x y : ℝ} (hs : 0 ≤ s) (hxy : x ≤ y) (hx : 0 ≤ x) :
    ∫ t in x..y, k₁ s t = ∫ t in x..y, k₂ s t := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hxy] at ht
  exact hker s hs t (hx.trans ht.1)

private lemma stepConvRep_apply_of_psi_eq
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) {k : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℝ}
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = k s t)
    (hpsi : ∀ {t a b : ℝ}, a ≤ b → psiKernel k t a b = ψ t a b)
    {nS : ℕ} (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (τ : ℝ) (t : Set.Ici (0 : ℝ)) :
    ⇑(stepConvRep hcont hk ξ s τ) t =
      ∑ i : Fin nS, ξ i *
        ψ t.1 (shiftedBreakpoint s i.succ τ) (shiftedBreakpoint s i.castSucc τ) := by
  rw [stepConvRep_apply hcont hk ξ hs_mono τ t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hab : shiftedBreakpoint s i.succ τ ≤ shiftedBreakpoint s i.castSucc τ :=
    shiftedBreakpoint_antitone hs_mono τ (Fin.castSucc_le_succ i)
  rw [psiKernel_apply,
    intervalIntegral_eq_of_eqOn_nonneg hker t.2 hab (shiftedBreakpoint_nonneg s i.succ τ),
    ← psiKernel_apply, hpsi hab]

/-- Closed-form step-response representer expansion for the TC kernel. -/
theorem stepConvRep_apply_kernelTCCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelTCCT α s t)
    {nS : ℕ} (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (τ : ℝ) (t : Set.Ici (0 : ℝ)) :
    ⇑(stepConvRep hcont hk ξ s τ) t =
      ∑ i : Fin nS, ξ i *
        psiTCCT α t.1 (shiftedBreakpoint s i.succ τ) (shiftedBreakpoint s i.castSucc τ) :=
  stepConvRep_apply_of_psi_eq hcont hk hker
    (fun hab ↦ psiKernel_kernelTCCT hα0 hα1 hab) ξ hs_mono τ t

/-- Closed-form step-response representer expansion for the DC kernel (for all admissible `γ`,
including `γ = 1`). -/
theorem stepConvRep_apply_kernelDCCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ)))
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ),
      rkhsKernelCT H s t = kernelDCCT α γ s t)
    {nS : ℕ} (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (τ : ℝ) (t : Set.Ici (0 : ℝ)) :
    ⇑(stepConvRep hcont hk ξ s τ) t =
      ∑ i : Fin nS, ξ i *
        psiDCCT α γ t.1 (shiftedBreakpoint s i.succ τ) (shiftedBreakpoint s i.castSucc τ) :=
  stepConvRep_apply_of_psi_eq hcont hk hker
    (fun hab ↦ psiKernel_kernelDCCT hα0 hα1 hγ0 hγ hab) ξ hs_mono τ t

/-- Closed-form step-response representer expansion for the SS kernel. -/
theorem stepConvRep_apply_kernelSSCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelSSCT α s t)
    {nS : ℕ} (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (τ : ℝ) (t : Set.Ici (0 : ℝ)) :
    ⇑(stepConvRep hcont hk ξ s τ) t =
      ∑ i : Fin nS, ξ i *
        psiSSCT α t.1 (shiftedBreakpoint s i.succ τ) (shiftedBreakpoint s i.castSucc τ) :=
  stepConvRep_apply_of_psi_eq hcont hk hker
    (fun hab ↦ psiKernel_kernelSSCT hα0 hα1 hab) ξ hs_mono τ t

private lemma nuKernel_eq_of_eqOn_nonneg {k₁ k₂ : ℝ → ℝ → ℝ}
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), k₁ s t = k₂ s t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    nuKernel k₁ x y = nuKernel k₂ x y := by
  rw [nuKernel_apply, nuKernel_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hx] at hs
  exact intervalIntegral_eq_of_eqOn_nonneg hker hs.1 hy le_rfl

private lemma barNuKernel_eq_of_eqOn_nonneg {k₁ k₂ : ℝ → ℝ → ℝ}
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), k₁ s t = k₂ s t)
    {x : ℝ} (hx : 0 ≤ x) :
    barNuKernel k₁ x = barNuKernel k₂ x := by
  rw [barNuKernel_apply, barNuKernel_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hx] at hs
  exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ hker s hs.1 t ht

/-- Closed-form `nuKernel` for RKHSs with TC kernel (`0 ≤ x`, `0 ≤ y`). -/
theorem nuKernel_rkhsKernelCT_kernelTCCT
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelTCCT α s t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    nuKernel (rkhsKernelCT H) x y = nuTCCT α x y := by
  rw [nuKernel_eq_of_eqOn_nonneg hker hx hy, nuKernel_apply]
  exact integral_integral_kernelTCCT_eq_nuTCCT hα0 hα1 hx hy

/-- Closed-form `barNuKernel` for RKHSs with TC kernel (`0 ≤ x`). -/
theorem barNuKernel_rkhsKernelCT_kernelTCCT
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelTCCT α s t)
    {x : ℝ} (hx : 0 ≤ x) :
    barNuKernel (rkhsKernelCT H) x = barNuTCCT α x := by
  rw [barNuKernel_eq_of_eqOn_nonneg hker hx, barNuKernel_apply]
  exact integral_Ici_kernelTCCT_eq_barNuTCCT hα0 hα1 hx

/-- Closed-form `nuKernel` for RKHSs with DC kernel (for all admissible `γ`, including `γ = 1`,
`0 ≤ x`, `0 ≤ y`). -/
theorem nuKernel_rkhsKernelCT_kernelDCCT
    {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ)))
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ),
      rkhsKernelCT H s t = kernelDCCT α γ s t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    nuKernel (rkhsKernelCT H) x y = nuDCCT α γ x y := by
  rw [nuKernel_eq_of_eqOn_nonneg hker hx hy, nuKernel_apply]
  exact integral_integral_kernelDCCT_eq_nuDCCT hα0 hα1 hγ0 hγ hx hy

/-- Closed-form `barNuKernel` for RKHSs with DC kernel (for all admissible `γ`, including `γ = 1`,
`0 ≤ x`). -/
theorem barNuKernel_rkhsKernelCT_kernelDCCT
    {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ)))
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ),
      rkhsKernelCT H s t = kernelDCCT α γ s t)
    {x : ℝ} (hx : 0 ≤ x) :
    barNuKernel (rkhsKernelCT H) x = barNuDCCT α γ x := by
  rw [barNuKernel_eq_of_eqOn_nonneg hker hx, barNuKernel_apply]
  exact integral_Ici_kernelDCCT_eq_barNuDCCT hα0 hα1 hγ0 hγ hx

/-- Closed-form `nuKernel` for RKHSs with SS kernel (`0 ≤ x`, `0 ≤ y`). -/
theorem nuKernel_rkhsKernelCT_kernelSSCT
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelSSCT α s t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    nuKernel (rkhsKernelCT H) x y = nuSSCT α x y := by
  rw [nuKernel_eq_of_eqOn_nonneg hker hx hy, nuKernel_apply]
  exact integral_integral_kernelSSCT_eq_nuSSCT hα0 hα1 hx hy

/-- Closed-form `barNuKernel` for RKHSs with SS kernel (`0 ≤ x`). -/
theorem barNuKernel_rkhsKernelCT_kernelSSCT
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelSSCT α s t)
    {x : ℝ} (hx : 0 ≤ x) :
    barNuKernel (rkhsKernelCT H) x = barNuSSCT α x := by
  rw [barNuKernel_eq_of_eqOn_nonneg hker hx, barNuKernel_apply]
  exact integral_Ici_kernelSSCT_eq_barNuSSCT hα0 hα1 hx

end StandardCTKernelGramBridge

/-! ### Section 2: Algorithm 1 and Evaluation Metrics -/

section AlgorithmOneAndMetrics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Steps 3–5 and 8 of Algorithm 1 for an arbitrary non-negative convex
loss `ℓ`, regularization weight `0 < lam`, convex strictly increasing radial regularizer `ρ` on
`[0, ∞)`, and extended-real steady-state interval `[δ_low, δ_high] : EReal`: any optimal
coefficient vector `xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high` minimizing
`finiteDimObjective φ₀ φ ℓ y lam ρ` lifts to `gStar = paramExpansion φ₀ φ xStar` minimizing
`infiniteDimObjective φ ℓ y lam ρ` on `steadyStateConstraintSetEReal φ₀ δ_low δ_high`, and such an
optimal `(xStar, gStar)` pair always exists when `φ₀ ≠ 0`. -/
theorem algSSGID_of_gram {nI : ℕ} (φ₀ : H) (φ : Fin nI → H)
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} (y : Fin nI → ℝ)
    (hℓ_nonneg : ∀ v : Fin nI → ℝ, 0 ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : EReal} (hφ₀ : φ₀ ≠ 0) (hδ : δ_low ≤ δ_high)
    (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    (∀ j : Fin (nI + 1), firstColA0 φ₀ φ j = gramMatrixPhi φ₀ φ 0 j) ∧
      (∀ (i : Fin nI) (j : Fin (nI + 1)), subMatrixA φ₀ φ i j = gramMatrixPhi φ₀ φ i.succ j) ∧
      (∃ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar ∧
        paramExpansion φ₀ φ xStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high ∧
        IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
          (steadyStateConstraintSetEReal φ₀ δ_low δ_high) (paramExpansion φ₀ φ xStar)) ∧
      (∀ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar →
        paramExpansion φ₀ φ xStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high ∧
          IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
            (steadyStateConstraintSetEReal φ₀ δ_low δ_high) (paramExpansion φ₀ φ xStar)) := by
  obtain ⟨gStar, hg_mem, hg_min, xStar, hx_mem, rfl, hx_min⟩ :=
    exists_isMinOn_infiniteDimObjective_ereal hℓ_nonneg hℓ_conv hlam hρ_conv hρ_smono
      hφ₀ hδ hlow hhigh
  refine ⟨firstColA0_eq_gramMatrixPhi_zero φ₀ φ, subMatrixA_eq_gramMatrixPhi_succ φ₀ φ,
    ⟨xStar, hx_mem, hx_min, hg_mem, hg_min⟩, fun x hx_mem' hx_min' ↦ ?_⟩
  exact isMinOn_infiniteDimObjective_paramExpansion_of_isMinOn_finiteDimObjective_ereal
    hlam.le hρ_smono.monotoneOn hx_mem' hx_min'

/-- Algorithm 1 (`\label{alg:SSG_ID}`, Steps 2–8) in the discrete-time initially-at-rest setting for
an arbitrary non-negative convex loss `ℓ`, regularization weight `0 < lam`, convex strictly
increasing radial regularizer `ρ` on `[0, ∞)`, and extended-real steady-state interval
`[δ_low, δ_high] : EReal`. -/
theorem algSSGID_discreteTime
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    (hne : ∃ τ : ℕ, (∑' s : ℕ, rkhsScalarKernel H τ s) ≠ 0)
    (u : ℤ → ℝ) (hu : ∀ τ < 0, u τ = 0) {nD : ℕ}
    {ℓ : (Fin nD → ℝ) → (Fin nD → ℝ) → ℝ} (y : Fin nD → ℝ)
    (hℓ_nonneg : ∀ v : Fin nD → ℝ, 0 ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : EReal} (hδ : δ_low ≤ δ_high) (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    let φ₀ := dcRepDT hk
    let φ : Fin nD → H := fun i ↦ inputConvRep (convOpDTAtRestCLM H u hu i.1)
    gramMatrixPhi φ₀ φ 0 0 = ‖φ₀‖ ^ 2 ∧
      (∀ i : Fin nD, gramMatrixPhi φ₀ φ i.succ 0 =
        (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD).mulVec
          (fun s : Fin nD ↦ ⇑φ₀ s.1) i) ∧
      (∀ i j : Fin nD, gramMatrixPhi φ₀ φ i.succ j.succ =
        (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD *
          kernelMatrixDT (rkhsScalarKernel H) nD *
          (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD)ᵀ) i j) ∧
      (∀ t : ℕ, ⇑φ₀ t = ∑' s : ℕ, rkhsScalarKernel H t s) ∧
      (∀ (i : Fin nD) (t : ℕ),
        ⇑(φ i) t = ∑' s : ℕ, rkhsScalarKernel H t s * u ((i.1 : ℤ) - s)) ∧
      (∃ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar ∧
        (dcGainDT ⇑(paramExpansion φ₀ φ xStar) : EReal) ∈ Set.Icc δ_low δ_high ∧
        IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
          {g : H | (dcGainDT ⇑g : EReal) ∈ Set.Icc δ_low δ_high}
          (paramExpansion φ₀ φ xStar)) ∧
      (∀ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar →
        (dcGainDT ⇑(paramExpansion φ₀ φ xStar) : EReal) ∈ Set.Icc δ_low δ_high ∧
          IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
            {g : H | (dcGainDT ⇑g : EReal) ∈ Set.Icc δ_low δ_high}
            (paramExpansion φ₀ φ xStar)) := by
  intro φ₀ φ
  have hblocks := gramMatrixPhi_discreteTime_blocks_rkhs hk u hu nD
  obtain ⟨_, _, hex, hlift⟩ :=
    algSSGID_of_gram φ₀ φ y hℓ_nonneg hℓ_conv hlam hρ_conv hρ_smono
      (dcRepDT_ne_zero hk hne) hδ hlow hhigh
  have hset : {g : H | (dcGainDT ⇑g : EReal) ∈ Set.Icc δ_low δ_high} =
      steadyStateConstraintSetEReal φ₀ δ_low δ_high := by
    ext g; simp only [Set.mem_ofPred_eq, mem_steadyStateConstraintSetEReal_iff]
    rw [dcGainDT_eq_inner_dcRepDT hk]
  refine ⟨hblocks.1, hblocks.2.1, hblocks.2.2.2, dcRepDT_apply hk,
    fun i t ↦ inputConvRep_convOpDTAtRestCLM_apply H u hu i.1 t, ?_, ?_⟩
  · rcases hex with ⟨xStar, hx_mem, hx_min, hg_mem, hg_min⟩
    refine ⟨xStar, hx_mem, hx_min, ?_, ?_⟩
    · rwa [mem_steadyStateConstraintSetEReal_iff, ← dcGainDT_eq_inner_dcRepDT hk] at hg_mem
    · rwa [hset]
  · intro xStar hx_mem hx_min
    obtain ⟨hg_mem, hg_min⟩ := hlift xStar hx_mem hx_min
    refine ⟨?_, ?_⟩
    · rwa [mem_steadyStateConstraintSetEReal_iff, ← dcGainDT_eq_inner_dcRepDT hk] at hg_mem
    · rwa [hset]

/-- Algorithm 1 (`\label{alg:SSG_ID}`, Steps 2–8) in the continuous-time step-input setting for an
arbitrary non-negative convex loss `ℓ`, regularization weight `0 < lam`, convex strictly increasing
radial regularizer `ρ` on `[0, ∞)`, and extended-real steady-state interval
`[δ_low, δ_high] : EReal`. -/
theorem algSSGID_continuousTime_step
    [CompleteSpace H] [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    (hne : ∃ τ ∈ Set.Ici (0 : ℝ), (∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H τ s) ≠ 0)
    {nD nS : ℕ} (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (τ : Fin nD → ℝ) {ℓ : (Fin nD → ℝ) → (Fin nD → ℝ) → ℝ} (y : Fin nD → ℝ)
    (hℓ_nonneg : ∀ v : Fin nD → ℝ, 0 ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : EReal} (hδ : δ_low ≤ δ_high) (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    let φ₀ := dcRepCT hcont hk
    let φ : Fin nD → H := fun i ↦ stepConvRep hcont hk ξ s (τ i)
    gramMatrixPhi φ₀ φ 0 0 = ‖φ₀‖ ^ 2 ∧
      (∀ i : Fin nD, gramMatrixPhi φ₀ φ i.succ 0 =
        ∑ k : Fin nS, ξ k * barKappaStep (rkhsKernelCT H) s k (τ i)) ∧
      (∀ i j : Fin nD, gramMatrixPhi φ₀ φ i.succ j.succ =
        ∑ k : Fin nS, ∑ l : Fin nS,
          ξ k * ξ l * kappaStep (rkhsKernelCT H) s k l (τ i) (τ j)) ∧
      (∀ t : Set.Ici (0 : ℝ), ⇑φ₀ t = ∫ s' in Set.Ici (0 : ℝ), rkhsKernelCT H t.1 s') ∧
      (∀ (i : Fin nD) (t : Set.Ici (0 : ℝ)), ⇑(φ i) t =
        ∑ k : Fin nS, ξ k * psiKernel (rkhsKernelCT H) t.1
          (shiftedBreakpoint s k.succ (τ i)) (shiftedBreakpoint s k.castSucc (τ i))) ∧
      (∃ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar ∧
        (dcGainCT (extendIciZero ⇑(paramExpansion φ₀ φ xStar)) : EReal) ∈ Set.Icc δ_low δ_high ∧
        IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
          {g : H | (dcGainCT (extendIciZero ⇑g) : EReal) ∈ Set.Icc δ_low δ_high}
          (paramExpansion φ₀ φ xStar)) ∧
      (∀ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar →
        (dcGainCT (extendIciZero ⇑(paramExpansion φ₀ φ xStar)) : EReal) ∈ Set.Icc δ_low δ_high ∧
          IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
            {g : H | (dcGainCT (extendIciZero ⇑g) : EReal) ∈ Set.Icc δ_low δ_high}
            (paramExpansion φ₀ φ xStar)) := by
  intro φ₀ φ
  have hblocks := gramMatrixPhi_continuousTime_step_blocks hcont hk ξ hs_mono τ
  obtain ⟨_, _, hex, hlift⟩ :=
    algSSGID_of_gram φ₀ φ y hℓ_nonneg hℓ_conv hlam hρ_conv hρ_smono
      (dcRepCT_ne_zero hcont hk hne) hδ hlow hhigh
  have hset : {g : H | (dcGainCT (extendIciZero ⇑g) : EReal) ∈ Set.Icc δ_low δ_high} =
      steadyStateConstraintSetEReal φ₀ δ_low δ_high := by
    ext g; simp only [Set.mem_ofPred_eq, mem_steadyStateConstraintSetEReal_iff]
    rw [dcGainCT_eq_inner_dcRepCT hcont hk]
  refine ⟨hblocks.1, hblocks.2.2.2.1, hblocks.2.2.2.2.2, dcRepCT_apply hcont hk,
    fun i t ↦ stepConvRep_apply hcont hk ξ hs_mono (τ i) t, ?_, ?_⟩
  · rcases hex with ⟨xStar, hx_mem, hx_min, hg_mem, hg_min⟩
    refine ⟨xStar, hx_mem, hx_min, ?_, ?_⟩
    · rwa [mem_steadyStateConstraintSetEReal_iff, ← dcGainCT_eq_inner_dcRepCT hcont hk] at hg_mem
    · rwa [hset]
  · intro xStar hx_mem hx_min
    obtain ⟨hg_mem, hg_min⟩ := hlift xStar hx_mem hx_min
    refine ⟨?_, ?_⟩
    · rwa [mem_steadyStateConstraintSetEReal_iff, ← dcGainCT_eq_inner_dcRepCT hcont hk] at hg_mem
    · rwa [hset]

/-- Step 2–8 quadratic identification output `x⋆ = closedFormXStar φ₀ φ y lam δ` and
`g⋆ = closedFormGStar φ₀ φ y lam δ` returned by Algorithm 1 in the
equality-constrained squared-error setting. -/
theorem algSSGID_quad_of_gram {nI : ℕ} (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ)
    {lam : ℝ} (δ : ℝ) (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam) :
    let xStar := closedFormXStar φ₀ φ y lam δ
    let gStar := closedFormGStar φ₀ φ y lam δ
    (∀ j : Fin (nI + 1), firstColA0 φ₀ φ j = gramMatrixPhi φ₀ φ 0 j) ∧
      (∀ (i : Fin nI) (j : Fin (nI + 1)), subMatrixA φ₀ φ i j = gramMatrixPhi φ₀ φ i.succ j) ∧
      gStar = paramExpansion φ₀ φ xStar ∧
      SatisfiesKKT φ₀ φ y lam δ xStar (closedFormGammaStar φ₀ φ y lam δ) ∧
      ⟪φ₀, gStar⟫_ℝ = δ ∧
      IsMinOn (infiniteDimQuadObj φ y lam) {g : H | ⟪φ₀, g⟫_ℝ = δ} gStar ∧
      ∀ g : H, ⟪φ₀, g⟫_ℝ = δ → g ≠ gStar →
        infiniteDimQuadObj φ y lam gStar < infiniteDimQuadObj φ y lam g := by
  obtain ⟨hfeas, hmin, hstrict⟩ :=
    isMinOn_infiniteDimQuadObj_closedFormGStar (φ₀ := φ₀) (φ := φ) y δ hli hlam
  exact ⟨firstColA0_eq_gramMatrixPhi_zero φ₀ φ,
    subMatrixA_eq_gramMatrixPhi_succ φ₀ φ,
    closedFormGStar_def φ₀ φ y lam δ,
    satisfiesKKT_closedForm y δ hli hlam, hfeas, hmin, hstrict⟩

/-- Algorithm 1 specialized to the discrete-time initially-at-rest setting:
combines the Toeplitz-kernel Gram matrix configuration (`gramMatrixPhi_discreteTime_blocks_rkhs`)
with the equality-constrained quadratic estimator (`closedFormXStar`, `closedFormGStar`),
verifying steady-state gain `dcGainDT ⇑g⋆ = δ` and strict global optimality. -/
theorem algSSGID_discreteTime_quad
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    (u : ℤ → ℝ) (hu : ∀ τ < 0, u τ = 0) {nD : ℕ} (y : Fin nD → ℝ) {lam : ℝ} (δ : ℝ)
    (hli : LinearIndependent ℝ
      (augBasis (dcRepDT hk) (fun i : Fin nD ↦ inputConvRep (convOpDTAtRestCLM H u hu i.1))))
    (hlam : 0 < lam) :
    let φ₀ := dcRepDT hk
    let φ : Fin nD → H := fun i ↦ inputConvRep (convOpDTAtRestCLM H u hu i.1)
    let xStar := closedFormXStar φ₀ φ y lam δ
    let gStar := closedFormGStar φ₀ φ y lam δ
    gramMatrixPhi φ₀ φ 0 0 = ‖φ₀‖ ^ 2 ∧
      (∀ i : Fin nD, gramMatrixPhi φ₀ φ i.succ 0 =
        (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD).mulVec
          (fun s : Fin nD ↦ ⇑φ₀ s.1) i) ∧
      (∀ i j : Fin nD, gramMatrixPhi φ₀ φ i.succ j.succ =
        (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD *
          kernelMatrixDT (rkhsScalarKernel H) nD *
          (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD)ᵀ) i j) ∧
      gStar = paramExpansion φ₀ φ xStar ∧
      dcGainDT ⇑gStar = δ ∧
      IsMinOn (infiniteDimQuadObj φ y lam) {g : H | dcGainDT ⇑g = δ} gStar := by
  intro φ₀ φ xStar gStar
  have hblocks := gramMatrixPhi_discreteTime_blocks_rkhs hk u hu nD
  obtain ⟨hfeas, hmin, _⟩ :=
    isMinOn_infiniteDimQuadObj_closedFormGStar (φ₀ := φ₀) (φ := φ) y δ hli hlam
  have hset : {g : H | dcGainDT ⇑g = δ} = {g : H | ⟪φ₀, g⟫_ℝ = δ} := by
    ext g; simp only [Set.mem_ofPred_eq]; rw [dcGainDT_eq_inner_dcRepDT hk]
  refine ⟨hblocks.1, hblocks.2.1, hblocks.2.2.2, closedFormGStar_def φ₀ φ y lam δ, ?_, ?_⟩
  · rwa [dcGainDT_eq_inner_dcRepDT hk]
  · rwa [hset]

/-- Algorithm 1 specialized to the continuous-time step-input setting:
combines the continuous-time Gram matrix configuration (`gramMatrixPhi_continuousTime_step_blocks`)
with the equality-constrained quadratic estimator (`closedFormXStar`, `closedFormGStar`),
verifying steady-state gain `dcGainCT (extendIciZero g⋆) = δ` and strict global optimality. -/
theorem algSSGID_continuousTime_step_quad
    [CompleteSpace H] [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {nD nS : ℕ} (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (τ : Fin nD → ℝ) (y : Fin nD → ℝ) {lam : ℝ} (δ : ℝ)
    (hli : LinearIndependent ℝ
      (augBasis (dcRepCT hcont hk) (fun i : Fin nD ↦ stepConvRep hcont hk ξ s (τ i))))
    (hlam : 0 < lam) :
    let φ₀ := dcRepCT hcont hk
    let φ : Fin nD → H := fun i ↦ stepConvRep hcont hk ξ s (τ i)
    let xStar := closedFormXStar φ₀ φ y lam δ
    let gStar := closedFormGStar φ₀ φ y lam δ
    gramMatrixPhi φ₀ φ 0 0 = ‖φ₀‖ ^ 2 ∧
      (∀ i : Fin nD, gramMatrixPhi φ₀ φ i.succ 0 =
        ∑ k : Fin nS, ξ k * barKappaStep (rkhsKernelCT H) s k (τ i)) ∧
      (∀ i j : Fin nD, gramMatrixPhi φ₀ φ i.succ j.succ =
        ∑ k : Fin nS, ∑ l : Fin nS,
          ξ k * ξ l * kappaStep (rkhsKernelCT H) s k l (τ i) (τ j)) ∧
      gStar = paramExpansion φ₀ φ xStar ∧
      dcGainCT (extendIciZero ⇑gStar) = δ ∧
      IsMinOn (infiniteDimQuadObj φ y lam) {g : H | dcGainCT (extendIciZero ⇑g) = δ} gStar := by
  intro φ₀ φ xStar gStar
  have hblocks := gramMatrixPhi_continuousTime_step_blocks hcont hk ξ hs_mono τ
  obtain ⟨hfeas, hmin, _⟩ :=
    isMinOn_infiniteDimQuadObj_closedFormGStar (φ₀ := φ₀) (φ := φ) y δ hli hlam
  have hset : {g : H | dcGainCT (extendIciZero ⇑g) = δ} = {g : H | ⟪φ₀, g⟫_ℝ = δ} := by
    ext g; simp only [Set.mem_ofPred_eq]; rw [dcGainCT_eq_inner_dcRepCT hcont hk]
  refine ⟨hblocks.1, hblocks.2.2.2.1, hblocks.2.2.2.2.2, closedFormGStar_def φ₀ φ y lam δ, ?_, ?_⟩
  · rwa [dcGainCT_eq_inner_dcRepCT hcont hk]
  · rwa [hset]

/-- Cross-validation prediction error metric `validationMetric` evaluated using the continuous-time
step-input causal convolution operators agrees with the RKHS prediction vector
`i ↦ ⟪stepConvRep hcont hk ξ s (τ i), g⟫_ℝ`. -/
theorem validationMetric_stepConvCLM
    [CompleteSpace H] [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {nD nS : ℕ} (IV : Finset (Fin nD)) (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ)
    (τ y : Fin nD → ℝ) (g : H) :
    validationMetric IV y (fun i ↦ convOpCT (stepInputCT ξ s) (τ i) (extendIciZero ⇑g)) =
      validationMetric IV y (fun i ↦ ⟪stepConvRep hcont hk ξ s (τ i), g⟫_ℝ) := by
  simp_rw [← inner_stepConvRep hcont hk ξ s]

end AlgorithmOneAndMetrics

/-! ### Section 3: CT Joint Non-Vacuity on `ScalarRKHS (restrictKernelIci (kernelTCCT e⁻¹))` -/

section ContinuousTimeJointNonVacuity

private lemma exp_one_sq_gt_four : (4 : ℝ) < (Real.exp 1) ^ 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  nlinarith

private lemma barNuTCCT_invExp_two :
    barNuTCCT (1 / Real.exp 1) 2 = 2 - 4 * ((Real.exp 1) ^ 2)⁻¹ := by
  have hlog : Real.log (1 / Real.exp 1 : ℝ) = -1 := by rw [one_div, Real.log_inv, Real.log_exp]
  have hrpow : (1 / Real.exp 1 : ℝ) ^ (2 : ℝ) = ((Real.exp 1) ^ 2)⁻¹ := by
    rw [one_div, Real.inv_rpow (Real.exp_pos 1).le, Real.rpow_two]
  rw [barNuTCCT_apply, hlog, hrpow]; ring

private lemma nuTCCT_invExp_two_two :
    nuTCCT (1 / Real.exp 1) 2 2 = 2 - 6 * ((Real.exp 1) ^ 2)⁻¹ := by
  have hlog : Real.log (1 / Real.exp 1 : ℝ) = -1 := by rw [one_div, Real.log_inv, Real.log_exp]
  have hrpow : (1 / Real.exp 1 : ℝ) ^ (2 : ℝ) = ((Real.exp 1) ^ 2)⁻¹ := by
    rw [one_div, Real.inv_rpow (Real.exp_pos 1).le, Real.rpow_two]
  rw [nuTCCT_apply, min_self, hlog, hrpow]; ring

/-- Joint non-vacuity of the continuous-time identification framework on
`H := ScalarRKHS (restrictKernelIci (kernelTCCT e⁻¹))` with a continuous-time step pulse
`u(t) = 1_{[0, 2)}(t)` observed at `τ = 2`: verifies `IsNonzeroIntegralKernelCT`, closed-form
Gram matrix `Φ` with strictly positive determinant `4 e⁻⁴ (e² - 4) > 0`, linear
independence of `augBasis φ₀ φ`, and unique closed-form optimality in
`isMinOn_infiniteDimQuadObj_closedFormGStar`. -/
theorem jointNonVacuity_continuousTime_tcInvE :
    let α : ℝ := 1 / Real.exp 1
    IsNonzeroIntegralKernelCT (kernelTCCT α) ∧
      ∃ (hfact : Fact (scalarKernelMatrix (restrictKernelIci (kernelTCCT α))).PosSemidef),
        let _ := hfact
        let H := ScalarRKHS (restrictKernelIci (kernelTCCT α))
        ∃ (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
              (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
          (hk : IsIntegrableKernelCT (rkhsKernelCT H)),
          let φ₀ : H := dcRepCT hcont hk
          let ξ : Fin 1 → ℝ := ![1]
          let s : Fin 2 → ℝ := ![0, 2]
          let φ : Fin 1 → H := fun _ ↦ stepConvRep hcont hk ξ s 2
          ‖φ₀‖ ^ 2 = 2 ∧
            ⟪φ₀, φ 0⟫_ℝ = 2 - 4 * ((Real.exp 1) ^ 2)⁻¹ ∧
            ‖φ 0‖ ^ 2 = 2 - 6 * ((Real.exp 1) ^ 2)⁻¹ ∧
            0 < ‖φ₀‖ ^ 2 * ‖φ 0‖ ^ 2 - ⟪φ₀, φ 0⟫_ℝ ^ 2 ∧
            LinearIndependent ℝ (augBasis φ₀ φ) ∧
            closedFormGStar φ₀ φ ![0] 1 1 ≠ 0 ∧
            dcGainCT (extendIciZero ⇑(closedFormGStar φ₀ φ ![0] 1 1)) = 1 ∧
            IsMinOn (infiniteDimQuadObj φ ![0] 1) {g : H | dcGainCT (extendIciZero ⇑g) = 1}
              (closedFormGStar φ₀ φ ![0] 1 1) := by
  intro α
  have hα0 : 0 < α := one_div_pos.mpr (Real.exp_pos 1)
  have hα1 : α < 1 := (div_lt_one (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hM : IsMercerKernel (restrictKernelIci (kernelTCCT α)) := by
    have hk := isMercerKernel_restrict_kernelTCCT hα0 hα1
    rwa [show restrictKernelIci (kernelTCCT α) = fun s t : Set.Ici (0 : ℝ) ↦ kernelTCCT α s.1 t.1
      from funext fun s ↦ funext fun t ↦ restrictKernelIci_apply _ s t]
  let hfact : Fact (scalarKernelMatrix (restrictKernelIci (kernelTCCT α))).PosSemidef :=
    ⟨posSemidef_scalarKernelMatrix hM⟩
  let H := @ScalarRKHS _ (restrictKernelIci (kernelTCCT α)) hfact
  have hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    (continuousOn_uncurry_rkhsKernelCT_iff (kernelTCCT α)).mpr
      (continuous_uncurry_kernelTCCT hα0).continuousOn
  have hk : IsIntegrableKernelCT (rkhsKernelCT H) :=
    (isIntegrableKernelCT_rkhsKernelCT_iff (kernelTCCT α)).mpr
      (isIntegrableKernelCT_kernelTCCT hα0 hα1)
  let φ₀ : H := dcRepCT hcont hk
  let ξ : Fin 1 → ℝ := ![1]
  let s : Fin 2 → ℝ := ![0, 2]
  have hs_mono : Monotone s := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [s]
  let φ : Fin 1 → H := fun _ ↦ stepConvRep hcont hk ξ s 2
  have hker : ∀ u ∈ Set.Ici (0 : ℝ), ∀ v ∈ Set.Ici (0 : ℝ),
      rkhsKernelCT H u v = kernelTCCT α u v := fun _ hu _ hv ↦
    rkhsKernelCT_scalarRKHS (kernelTCCT α) hu hv
  have hlog : Real.log α = -1 := by simp [α]
  have hnorm0 : ‖φ₀‖ ^ 2 = 2 := by
    rw [norm_dcRepCT_sq_kernelTCCT hcont hk hα0 hα1 hker, normPhiZeroTCCT_apply, hlog]; norm_num
  have hs0 : shiftedBreakpoint s 0 2 = 2 := by simp [s, shiftedBreakpoint_apply]
  have hs1 : shiftedBreakpoint s 1 2 = 0 := by simp [s, shiftedBreakpoint_apply]
  have h01 : ⟪φ₀, φ 0⟫_ℝ = 2 - 4 * ((Real.exp 1) ^ 2)⁻¹ := by
    rw [inner_dcRepCT_stepConvRep hcont hk ξ hs_mono 2, Fin.sum_univ_one]
    simp only [ξ, Matrix.cons_val_zero, one_mul, barKappaStep_apply]
    change barNuKernel (rkhsKernelCT H) (shiftedBreakpoint s 0 2) -
        barNuKernel (rkhsKernelCT H) (shiftedBreakpoint s 1 2) = _
    rw [hs0, hs1, barNuKernel_zero, sub_zero,
      barNuKernel_rkhsKernelCT_kernelTCCT hα0 hα1 hker (by norm_num), barNuTCCT_invExp_two]
  have h11 : ‖φ 0‖ ^ 2 = 2 - 6 * ((Real.exp 1) ^ 2)⁻¹ := by
    rw [← real_inner_self_eq_norm_sq, inner_stepConvRep_stepConvRep hcont hk ξ hs_mono 2 2,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [ξ, Matrix.cons_val_zero, one_mul, kappaStep_apply]
    change nuKernel (rkhsKernelCT H) (shiftedBreakpoint s 0 2) (shiftedBreakpoint s 0 2) -
        nuKernel (rkhsKernelCT H) (shiftedBreakpoint s 1 2) (shiftedBreakpoint s 0 2) -
        nuKernel (rkhsKernelCT H) (shiftedBreakpoint s 0 2) (shiftedBreakpoint s 1 2) +
        nuKernel (rkhsKernelCT H) (shiftedBreakpoint s 1 2) (shiftedBreakpoint s 1 2) = _
    simp only [hs0, hs1, nuKernel_zero_left, nuKernel_zero_right, sub_zero, add_zero]
    rw [nuKernel_rkhsKernelCT_kernelTCCT hα0 hα1 hker (by norm_num) (by norm_num),
      nuTCCT_invExp_two_two]
  have hdet_pos : 0 < ‖φ₀‖ ^ 2 * ‖φ 0‖ ^ 2 - ⟪φ₀, φ 0⟫_ℝ ^ 2 := by
    rw [hnorm0, h01, h11]
    have h0 : 0 < ((Real.exp 1) ^ 2)⁻¹ := by positivity
    have h4 : ((Real.exp 1) ^ 2)⁻¹ < 1 / 4 := by
      rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num]
      exact inv_strictAnti₀ zero_lt_four exp_one_sq_gt_four
    have hmul : 0 < ((Real.exp 1) ^ 2)⁻¹ * (1 / 4 - ((Real.exp 1) ^ 2)⁻¹) :=
      mul_pos h0 (sub_pos.mpr h4)
    linarith
  have hli : LinearIndependent ℝ (augBasis φ₀ φ) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    have hsum : c 0 • φ₀ + c 1 • φ 0 = 0 := by
      rwa [Fin.sum_univ_two, h1, augBasis_zero, augBasis_succ] at hc
    have heq0 : c 0 * ‖φ₀‖ ^ 2 + c 1 * ⟪φ₀, φ 0⟫_ℝ = 0 := by
      have hi := congrArg (⟪φ₀, ·⟫_ℝ) hsum
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at hi; linarith
    have heq1 : c 0 * ⟪φ₀, φ 0⟫_ℝ + c 1 * ‖φ 0‖ ^ 2 = 0 := by
      have hi := congrArg (⟪φ 0, ·⟫_ℝ) hsum
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at hi
      rwa [real_inner_comm] at hi
    have hc0_mul : c 0 * (‖φ₀‖ ^ 2 * ‖φ 0‖ ^ 2 - ⟪φ₀, φ 0⟫_ℝ ^ 2) = 0 := by
      linear_combination ‖φ 0‖ ^ 2 * heq0 - ⟪φ₀, φ 0⟫_ℝ * heq1
    have hc1_mul : c 1 * (‖φ₀‖ ^ 2 * ‖φ 0‖ ^ 2 - ⟪φ₀, φ 0⟫_ℝ ^ 2) = 0 := by
      linear_combination ‖φ₀‖ ^ 2 * heq1 - ⟪φ₀, φ 0⟫_ℝ * heq0
    fin_cases i
    · exact (mul_eq_zero.mp hc0_mul).resolve_right hdet_pos.ne'
    · exact (mul_eq_zero.mp hc1_mul).resolve_right hdet_pos.ne'
  obtain ⟨_, _, _, _, hfeas, hmin⟩ :=
    algSSGID_continuousTime_step_quad hcont hk ξ hs_mono (fun _ ↦ 2) ![0] 1 hli one_pos
  have hgStar_ne : closedFormGStar φ₀ φ ![0] 1 1 ≠ 0 := by
    intro h0
    rw [h0, RKHS.coe_zero, extendIciZero_zero, dcGainCT_zero] at hfeas; norm_num at hfeas
  exact ⟨isNonzeroIntegralKernelCT_kernelTCCT hα0 hα1, hfact, hcont, hk,
    hnorm0, h01, h11, hdet_pos, hli, hgStar_ne, hfeas, hmin⟩

end ContinuousTimeJointNonVacuity

end Papers.arxiv_2111_00409
