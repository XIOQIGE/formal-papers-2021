module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Breda, Simone De Reggi, Francesca
   Scarabel, Rossana Vermiglio, and Jianhong Wu, "Bivariate collocation for computing R_0 in
   epidemic models with two structures", arXiv:2109.03206v1 (2021-09-07),
   https://arxiv.org/abs/2109.03206. Original paper copyright (c) 2021 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2109_03206.AgeImmunityModel
public import Papers.arxiv_2109_03206.TwoStructurePDE

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Next-Generation Operator, Compactness, and $R_0$ for the Age-Immunity Model

This module formalizes the linearized age-immunity operators, survival propagator, explicit
inverse $M^{-1}$, translation continuity in $L^q(\mathbb{R}^n)$, uniform translation
equicontinuity, and compactness of the next-generation operator from Section 5.3
(`\label{s_ai_ngo}`, lines 553–617) of Dimitri Breda, Simone De Reggi, Francesca Scarabel,
Rossana Vermiglio, and Jianhong Wu, *Bivariate collocation for computing $R_0$ in epidemic models
with two structures* (`arXiv:2109.03206v1`).

## Main declarations

- **Linearized operators, propagator, and explicit inverse**: `AgeImmunityL1`,
  `ageImmunityBirthOp`, `ageImmunityMortalityOp`, `InAgeImmunityDomain`,
  `ageImmunityPropagator`, `ageImmunityPropagator_self`, `ageImmunityPropagator_pos`,
  `ageImmunityPropagator_le_one`, `hasDerivAt_ageImmunityPropagator_fst`,
  `ageImmunityMortalityInv`, `hasDerivAt_ageImmunityMortalityInv_age`,
  `ageImmunityMortalityOp_mortalityInv_eq`, `ageImmunityInfectivityFunctional`,
  `ageImmunityNGO`, `ageImmunityNGO_nonneg`, `abs_ageImmunityInfectivityFunctional_le`.
- **Translation continuity in $L^q(\mathbb{R}^n)$ (`\ref{lemmaconv}`)**:
  `tendsto_eLpNorm_translate_zero`, `tendsto_integral_norm_translate_zero`.
- **Uniform translation equicontinuity (`\eqref{cosadavedere}`) and compactness**:
  `rectZeroExtend`, `integral_norm_translate_ageImmunityNGO_le`,
  `tendsto_uniform_translate_ageImmunityNGO`, `ageImmunityInfectivityCLM`,
  `ageImmunityModeL1`, `ageImmunityNGOCLM`, `isCompactOperator_ageImmunityNGOCLM`.

## Source correspondence

- `R02_CAMWA.tex` (`arXiv:2109.03206v1`):
  - Section 5.3 (`\label{s_ai_ngo}`, lines 555–586): `AgeImmunityL1`, `ageImmunityBirthOp`,
    `ageImmunityMortalityOp`, `InAgeImmunityDomain`, `ageImmunityPropagator`,
    `ageImmunityMortalityInv`, `ageImmunityInfectivityFunctional`, `ageImmunityNGO`.
  - Lemma `\ref{lemmaconv}` (lines 587–588): `tendsto_eLpNorm_translate_zero`,
    `tendsto_integral_norm_translate_zero`.
  - Theorem and `\eqref{cosadavedere}` (lines 589–617):
    `abs_ageImmunityInfectivityFunctional_le`, `tendsto_uniform_translate_ageImmunityNGO`,
    `ageImmunityNGOCLM`, `isCompactOperator_ageImmunityNGOCLM`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2109_03206

/-! ### 1. Age-Immunity $L^1$ Space, Operators, Survival Propagator, and Explicit Inverse -/

section Operators

/-- Banach state space $X = L^1([0, \bar a] \times [0, 1], \mathbb{R})$ of age-immunity
population densities. -/
abbrev AgeImmunityL1 (aBar : ℝ) : Type := RectL1 0 aBar 0 1

/-- Linearized birth operator
$(B\phi)(a, w) = \beta(w)\left(\int_0^1 \nu(\omega)\int_0^{\bar a}
\phi(\xi, \omega)\,\mathrm{d}\xi\,\mathrm{d}\omega\right)\bar s(a, w)$
of the age-immunity epidemic model. -/
noncomputable def ageImmunityBirthOp (aBar : ℝ) (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (a w : ℝ) : ℝ :=
  β w * (∫ ω in (0 : ℝ)..1, ν ω * ∫ ξ in (0 : ℝ)..aBar, φ ξ ω) * sBar a w

/-- Definitional expansion of `ageImmunityBirthOp`. -/
theorem ageImmunityBirthOp_def (aBar : ℝ) (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) :
    ageImmunityBirthOp aBar β ν sBar φ =
      fun a w ↦ β w * (∫ ω in (0 : ℝ)..1, ν ω * ∫ ξ in (0 : ℝ)..aBar, φ ξ ω) * sBar a w := by
  rfl

@[simp, grind =]
theorem ageImmunityBirthOp_apply (aBar : ℝ) (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (a w : ℝ) :
    ageImmunityBirthOp aBar β ν sBar φ a w =
      β w * (∫ ω in (0 : ℝ)..1, ν ω * ∫ ξ in (0 : ℝ)..aBar, φ ξ ω) * sBar a w := by rfl

/-- Vanishing of `ageImmunityBirthOp` on the zero density. -/
theorem ageImmunityBirthOp_zero (aBar : ℝ) (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ) (a w : ℝ) :
    ageImmunityBirthOp aBar β ν sBar 0 a w = 0 := by
  simp [ageImmunityBirthOp_apply]

/-- Linearized aging-and-mortality operator
$(M\phi)(a, w) = \partial_a\phi(a, w) + [\mu(a) + \gamma]\phi(a, w)$
of the age-immunity epidemic model. -/
noncomputable def ageImmunityMortalityOp (μ : ℝ → ℝ) (γ : ℝ)
    (φ : ℝ → ℝ → ℝ) (a w : ℝ) : ℝ :=
  deriv (fun a' ↦ φ a' w) a + (μ a + γ) * φ a w

/-- Definitional expansion of `ageImmunityMortalityOp`. -/
theorem ageImmunityMortalityOp_def (μ : ℝ → ℝ) (γ : ℝ) (φ : ℝ → ℝ → ℝ) :
    ageImmunityMortalityOp μ γ φ =
      fun a w ↦ deriv (fun a' ↦ φ a' w) a + (μ a + γ) * φ a w := by rfl

@[simp, grind =]
theorem ageImmunityMortalityOp_apply (μ : ℝ → ℝ) (γ : ℝ) (φ : ℝ → ℝ → ℝ) (a w : ℝ) :
    ageImmunityMortalityOp μ γ φ a w =
      deriv (fun a' ↦ φ a' w) a + (μ a + γ) * φ a w := by rfl

/-- Vanishing of `ageImmunityMortalityOp` on the zero density. -/
theorem ageImmunityMortalityOp_zero (μ : ℝ → ℝ) (γ a w : ℝ) :
    ageImmunityMortalityOp μ γ 0 a w = 0 := by
  simp [ageImmunityMortalityOp_apply]

/-- Operator domain $D(M)$ of `ageImmunityMortalityOp` on $[0, \bar a] \times [0, 1]$,
requiring integrability of $\phi$ and $\partial_a\phi$ on `rectDomain 0 aBar 0 1`,
differentiability in age $a$, and the homogeneous boundary conditions $\phi(0, w) = 0$ and
$\phi(a, 1) = 0$. -/
def InAgeImmunityDomain (aBar : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  IntegrableOn (Function.uncurry φ) (rectDomain 0 aBar 0 1) volume ∧
    (∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1, DifferentiableAt ℝ (fun a' ↦ φ a' w) a) ∧
    IntegrableOn (fun z : ℝ × ℝ ↦ deriv (fun a' ↦ φ a' z.2) z.1)
      (rectDomain 0 aBar 0 1) volume ∧
    (∀ w ∈ Icc 0 1, φ 0 w = 0) ∧
    (∀ a ∈ Icc 0 aBar, φ a 1 = 0)

/-- Definitional expansion of `InAgeImmunityDomain`. -/
theorem inAgeImmunityDomain_def (aBar : ℝ) (φ : ℝ → ℝ → ℝ) :
    InAgeImmunityDomain aBar φ =
      (IntegrableOn (Function.uncurry φ) (rectDomain 0 aBar 0 1) volume ∧
        (∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1, DifferentiableAt ℝ (fun a' ↦ φ a' w) a) ∧
        IntegrableOn (fun z : ℝ × ℝ ↦ deriv (fun a' ↦ φ a' z.2) z.1)
          (rectDomain 0 aBar 0 1) volume ∧
        (∀ w ∈ Icc 0 1, φ 0 w = 0) ∧
        (∀ a ∈ Icc 0 aBar, φ a 1 = 0)) := by rfl

@[simp, grind =]
theorem inAgeImmunityDomain_iff {aBar : ℝ} {φ : ℝ → ℝ → ℝ} :
    InAgeImmunityDomain aBar φ ↔
      IntegrableOn (Function.uncurry φ) (rectDomain 0 aBar 0 1) volume ∧
        (∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1, DifferentiableAt ℝ (fun a' ↦ φ a' w) a) ∧
        IntegrableOn (fun z : ℝ × ℝ ↦ deriv (fun a' ↦ φ a' z.2) z.1)
          (rectDomain 0 aBar 0 1) volume ∧
        (∀ w ∈ Icc 0 1, φ 0 w = 0) ∧
        (∀ a ∈ Icc 0 aBar, φ a 1 = 0) := by rfl

/-- The zero density belongs to `InAgeImmunityDomain`. -/
theorem inAgeImmunityDomain_zero (aBar : ℝ) : InAgeImmunityDomain aBar 0 := by
  refine ⟨integrableOn_zero, fun _ _ _ _ ↦ differentiableAt_const 0, ?_, by simp, by simp⟩
  have hzero : (fun z : ℝ × ℝ ↦ deriv (fun a' ↦ (0 : ℝ → ℝ → ℝ) a' z.2) z.1) = 0 := by
    ext z; simp
  rw [hzero]; exact integrableOn_zero

/-- Survival propagator
$T(a, \xi) = \exp\left(-\int_\xi^a [\mu(\sigma) + \gamma]\,\mathrm{d}\sigma\right)$
solving $\partial_a T(a, \xi) = -[\mu(a) + \gamma] T(a, \xi)$ with $T(\xi, \xi) = 1$. -/
noncomputable def ageImmunityPropagator (μ : ℝ → ℝ) (γ a ξ : ℝ) : ℝ :=
  Real.exp (-∫ σ in ξ..a, (μ σ + γ))

/-- Definitional expansion of `ageImmunityPropagator`. -/
theorem ageImmunityPropagator_def (μ : ℝ → ℝ) (γ a ξ : ℝ) :
    ageImmunityPropagator μ γ a ξ = Real.exp (-∫ σ in ξ..a, (μ σ + γ)) := by rfl

@[simp, grind =]
theorem ageImmunityPropagator_apply (μ : ℝ → ℝ) (γ a ξ : ℝ) :
    ageImmunityPropagator μ γ a ξ = Real.exp (-∫ σ in ξ..a, (μ σ + γ)) := by rfl

/-- Diagonal identity $T(\xi, \xi) = 1$ for the survival propagator. -/
theorem ageImmunityPropagator_self (μ : ℝ → ℝ) (γ ξ : ℝ) :
    ageImmunityPropagator μ γ ξ ξ = 1 := by
  simp

/-- Strict positivity of the survival propagator $T(a, \xi) > 0$. -/
theorem ageImmunityPropagator_pos (μ : ℝ → ℝ) (γ a ξ : ℝ) :
    0 < ageImmunityPropagator μ γ a ξ :=
  Real.exp_pos _

/-- When $\xi \le a$ and $\mu(\sigma) + \gamma \ge 0$ on $[\xi, a]$, the survival propagator
satisfies $T(a, \xi) \le 1$. -/
theorem ageImmunityPropagator_le_one {μ : ℝ → ℝ} {γ a ξ : ℝ}
    (hξa : ξ ≤ a) (hμγ : ∀ σ ∈ Icc ξ a, 0 ≤ μ σ + γ) :
    ageImmunityPropagator μ γ a ξ ≤ 1 := by
  rw [ageImmunityPropagator_def, Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hξa hμγ

private lemma stronglyMeasurableAtFilter_of_eventually_intervalIntegrable
    {f : ℝ → ℝ} {c a : ℝ} (hf : ∀ᶠ a' in 𝓝 a, IntervalIntegrable f volume c a') :
    StronglyMeasurableAtFilter f (𝓝 a) := by
  obtain ⟨δ, hδ_pos, hδ_int⟩ := Metric.eventually_nhds_iff.mp hf
  have hδ2 : 0 < δ / 2 := half_pos hδ_pos
  have hminus : IntervalIntegrable f volume c (a - δ / 2) :=
    hδ_int (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ2]; linarith)
  have hplus : IntervalIntegrable f volume c (a + δ / 2) :=
    hδ_int (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ2]; linarith)
  have hIcc : IntervalIntegrable f volume (a - δ / 2) (a + δ / 2) := hminus.symm.trans hplus
  have hOn : IntegrableOn f (Ioo (a - δ / 2) (a + δ / 2)) volume :=
    hIcc.1.mono_set Ioo_subset_Ioc_self
  exact ⟨Ioo (a - δ / 2) (a + δ / 2), Ioo_mem_nhds (by linarith) (by linarith),
    hOn.aestronglyMeasurable⟩

/-- Age derivative $\partial_a T(a, \xi) = -[\mu(a) + \gamma] T(a, \xi)$ of the survival
propagator. -/
theorem hasDerivAt_ageImmunityPropagator_fst {μ : ℝ → ℝ} {γ a ξ : ℝ}
    (hμ : ContinuousAt μ a) (hμ_nhds : ∀ᶠ a' in 𝓝 a, IntervalIntegrable μ volume ξ a') :
    HasDerivAt (fun a' ↦ ageImmunityPropagator μ γ a' ξ)
      (-(μ a + γ) * ageImmunityPropagator μ γ a ξ) a := by
  have hint' : IntervalIntegrable (fun σ ↦ μ σ + γ) volume ξ a :=
    hμ_nhds.self_of_nhds.add intervalIntegrable_const
  have hcont : ContinuousAt (fun σ ↦ μ σ + γ) a := hμ.add continuousAt_const
  obtain ⟨s, hs, hmeas_s⟩ := stronglyMeasurableAtFilter_of_eventually_intervalIntegrable hμ_nhds
  have hmeas : StronglyMeasurableAtFilter (fun σ ↦ μ σ + γ) (𝓝 a) :=
    ⟨s, hs, hmeas_s.add aestronglyMeasurable_const⟩
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint' hmeas hcont
  simpa [ageImmunityPropagator_def, mul_comm] using hFTC.neg.exp

/-- Semigroup factorization $T(a, \xi) = T(a, 0) / T(\xi, 0)$ when $\mu$ is integrable on
$[0, a]$ and $[0, \xi]$. -/
theorem ageImmunityPropagator_eq_div {μ : ℝ → ℝ} {γ a ξ : ℝ}
    (ha : IntervalIntegrable μ volume 0 a) (hξ : IntervalIntegrable μ volume 0 ξ) :
    ageImmunityPropagator μ γ a ξ =
      ageImmunityPropagator μ γ a 0 / ageImmunityPropagator μ γ ξ 0 := by
  have ha' : IntervalIntegrable (fun σ ↦ μ σ + γ) volume 0 a :=
    ha.add intervalIntegrable_const
  have hξ' : IntervalIntegrable (fun σ ↦ μ σ + γ) volume 0 ξ :=
    hξ.add intervalIntegrable_const
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hξ' (hξ'.symm.trans ha')
  rw [ageImmunityPropagator_def, ageImmunityPropagator_def, ageImmunityPropagator_def,
    ← Real.exp_sub]
  congr 1
  linarith

/-- Explicit inverse mortality operator
$(M^{-1}\psi)(a, w) = \int_0^a T(a, \xi)\psi(\xi, w)\,\mathrm{d}\xi$
solving $M\phi = \psi$ with $\phi(0, w) = 0$. -/
noncomputable def ageImmunityMortalityInv (μ : ℝ → ℝ) (γ : ℝ)
    (ψ : ℝ → ℝ → ℝ) (a w : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..a, ageImmunityPropagator μ γ a ξ * ψ ξ w

/-- Definitional expansion of `ageImmunityMortalityInv`. -/
theorem ageImmunityMortalityInv_def (μ : ℝ → ℝ) (γ : ℝ) (ψ : ℝ → ℝ → ℝ) :
    ageImmunityMortalityInv μ γ ψ =
      fun a w ↦ ∫ ξ in (0 : ℝ)..a, ageImmunityPropagator μ γ a ξ * ψ ξ w := by rfl

@[simp, grind =]
theorem ageImmunityMortalityInv_apply (μ : ℝ → ℝ) (γ : ℝ) (ψ : ℝ → ℝ → ℝ) (a w : ℝ) :
    ageImmunityMortalityInv μ γ ψ a w =
      ∫ ξ in (0 : ℝ)..a, ageImmunityPropagator μ γ a ξ * ψ ξ w := by rfl

/-- Boundary evaluation $(M^{-1}\psi)(0, w) = 0$ at age $a = 0$. -/
theorem ageImmunityMortalityInv_zero_age (μ : ℝ → ℝ) (γ : ℝ) (ψ : ℝ → ℝ → ℝ) (w : ℝ) :
    ageImmunityMortalityInv μ γ ψ 0 w = 0 := by
  simp

/-- Boundary preservation at $w = 1$: if $\psi(\xi, w) = 0$ along the slice $w$, then
$(M^{-1}\psi)(a, w) = 0$. -/
theorem ageImmunityMortalityInv_eq_zero_of_slice {μ : ℝ → ℝ} {γ a w : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : ∀ ξ, ψ ξ w = 0) :
    ageImmunityMortalityInv μ γ ψ a w = 0 := by
  simp [hψ]

/-- Continuity of $a' \mapsto T(a', 0)$ on `uIcc 0 b` when $\mu$ is interval integrable. -/
theorem continuousOn_ageImmunityPropagator_zero {μ : ℝ → ℝ} {γ b : ℝ}
    (hμ : IntervalIntegrable μ volume 0 b) :
    ContinuousOn (fun a' ↦ ageImmunityPropagator μ γ a' 0) (uIcc 0 b) := by
  have hprim : ContinuousOn (fun a' ↦ ∫ σ in (0 : ℝ)..a', (μ σ + γ)) (uIcc 0 b) :=
    intervalIntegral.continuousOn_primitive_interval' (hμ.add intervalIntegrable_const)
      left_mem_uIcc
  exact Real.continuous_exp.comp_continuousOn' hprim.neg

/-- Age differentiation of the explicit inverse
$(M^{-1}\psi)(a, w) = \int_0^a T(a, \xi)\psi(\xi, w)\,\mathrm{d}\xi$:
$\partial_a (M^{-1}\psi)(a, w) = -[\mu(a) + \gamma](M^{-1}\psi)(a, w) + \psi(a, w)$. -/
theorem hasDerivAt_ageImmunityMortalityInv_age {μ : ℝ → ℝ} {γ a w : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hμ_cont : ContinuousAt μ a)
    (hμ_nhds : ∀ᶠ a' in 𝓝 a, IntervalIntegrable μ volume 0 a')
    (hψ_cont : ContinuousAt (fun ξ ↦ ψ ξ w) a)
    (hψ_nhds : ∀ᶠ a' in 𝓝 a, IntervalIntegrable (fun ξ ↦ ψ ξ w) volume 0 a') :
    HasDerivAt (fun a' ↦ ageImmunityMortalityInv μ γ ψ a' w)
      (-(μ a + γ) * ageImmunityMortalityInv μ γ ψ a w + ψ a w) a := by
  have hμ0 : IntervalIntegrable μ volume 0 a := hμ_nhds.self_of_nhds
  let E : ℝ → ℝ := fun a' ↦ ageImmunityPropagator μ γ a' 0
  let g : ℝ → ℝ := fun ξ ↦ (E ξ)⁻¹ * ψ ξ w
  have hE_ne : ∀ ξ, E ξ ≠ 0 := fun ξ ↦ (ageImmunityPropagator_pos μ γ ξ 0).ne'
  obtain ⟨δ, hδ_pos, hδ_int⟩ := Metric.eventually_nhds_iff.mp hμ_nhds
  have hδ2 : 0 < δ / 2 := half_pos hδ_pos
  have hμ_minus : IntervalIntegrable μ volume 0 (a - δ / 2) :=
    hδ_int (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ2]; linarith)
  have hμ_plus : IntervalIntegrable μ volume 0 (a + δ / 2) :=
    hδ_int (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ2]; linarith)
  have hE_cont_Icc : ContinuousOn E (Icc (a - δ / 2) (a + δ / 2)) := by
    refine ((continuousOn_ageImmunityPropagator_zero hμ_minus).union_of_isClosed
      (continuousOn_ageImmunityPropagator_zero hμ_plus) isClosed_uIcc isClosed_uIcc).mono
      fun x hx ↦ ?_
    rcases le_total 0 x with hx0 | hx0
    · exact Or.inr (by rw [uIcc_of_le (hx0.trans hx.2)]; exact ⟨hx0, hx.2⟩)
    · exact Or.inl (by rw [uIcc_of_ge (hx.1.trans hx0)]; exact ⟨hx.1, hx0⟩)
  have hg_cont : ContinuousAt g a :=
    (ContinuousAt.inv₀ (hE_cont_Icc.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
      (hE_ne a)).mul hψ_cont
  have hg_nhds : ∀ᶠ a' in 𝓝 a, IntervalIntegrable g volume 0 a' := by
    filter_upwards [hμ_nhds, hψ_nhds] with a' hμa' hψa'
    exact hψa'.continuousOn_mul
      ((continuousOn_ageImmunityPropagator_zero hμa').inv₀ fun ξ _ ↦ hE_ne ξ)
  have hprod_ev : (fun a' ↦ ageImmunityMortalityInv μ γ ψ a' w) =ᶠ[𝓝 a]
      fun a' ↦ E a' * ∫ ξ in (0 : ℝ)..a', g ξ := by
    filter_upwards [hμ_nhds, hg_nhds] with a' hμa' _
    rw [ageImmunityMortalityInv_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
    have hξ0 : IntervalIntegrable μ volume 0 ξ :=
      hμa'.mono_set (uIcc_subset_uIcc left_mem_uIcc (Ioc_subset_Icc_self hξ))
    rw [ageImmunityPropagator_eq_div hμa' hξ0]; dsimp only [E, g]; ring
  have hint_deriv : HasDerivAt (fun a' ↦ ∫ ξ in (0 : ℝ)..a', g ξ) (g a) a :=
    intervalIntegral.integral_hasDerivAt_right hg_nhds.self_of_nhds
      (stronglyMeasurableAtFilter_of_eventually_intervalIntegrable hg_nhds) hg_cont
  refine (((hasDerivAt_ageImmunityPropagator_fst hμ_cont hμ_nhds).mul
      hint_deriv).congr_of_eventuallyEq hprod_ev).congr_deriv ?_
  have hinv_cancel : E a * g a = ψ a w := by
    dsimp only [g]; rw [← mul_assoc, mul_inv_cancel₀ (hE_ne a), one_mul]
  have hMInv_eq : E a * ∫ ξ in (0 : ℝ)..a, g ξ = ageImmunityMortalityInv μ γ ψ a w := by
    rw [ageImmunityMortalityInv_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
    have hξ0 : IntervalIntegrable μ volume 0 ξ :=
      hμ0.mono_set (uIcc_subset_uIcc left_mem_uIcc (Ioc_subset_Icc_self hξ))
    rw [ageImmunityPropagator_eq_div hμ0 hξ0]; dsimp only [E, g]; ring
  rw [← hinv_cancel, ← hMInv_eq]; ring

/-- Right-inversion identity $M(M^{-1}\psi)(a, w) = \psi(a, w)$. -/
theorem ageImmunityMortalityOp_mortalityInv_eq {μ : ℝ → ℝ} {γ a w : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hμ_cont : ContinuousAt μ a)
    (hμ_nhds : ∀ᶠ a' in 𝓝 a, IntervalIntegrable μ volume 0 a')
    (hψ_cont : ContinuousAt (fun ξ ↦ ψ ξ w) a)
    (hψ_nhds : ∀ᶠ a' in 𝓝 a, IntervalIntegrable (fun ξ ↦ ψ ξ w) volume 0 a') :
    ageImmunityMortalityOp μ γ (ageImmunityMortalityInv μ γ ψ) a w = ψ a w := by
  rw [ageImmunityMortalityOp_apply,
    (hasDerivAt_ageImmunityMortalityInv_age hμ_cont hμ_nhds hψ_cont hψ_nhds).deriv]
  ring

/-- Infectivity functional
$k(\psi) = \int_0^1 \nu(\omega)\int_0^{\bar a}
(M^{-1}\psi)(\xi, \omega)\,\mathrm{d}\xi\,\mathrm{d}\omega$
measuring total secondary infectivity generated by $\psi$ (`\eqref{k}`). -/
noncomputable def ageImmunityInfectivityFunctional (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (ν : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ ω in (0 : ℝ)..1, ν ω * ∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ ψ ξ ω

/-- Definitional expansion of `ageImmunityInfectivityFunctional`. -/
theorem ageImmunityInfectivityFunctional_def (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (ν : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    ageImmunityInfectivityFunctional aBar μ γ ν ψ =
      ∫ ω in (0 : ℝ)..1, ν ω * ∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ ψ ξ ω := by
  rfl

@[simp, grind =]
theorem ageImmunityInfectivityFunctional_zero (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (ν : ℝ → ℝ) :
    ageImmunityInfectivityFunctional aBar μ γ ν 0 = 0 := by
  simp [ageImmunityInfectivityFunctional_def]

/-- Scalar homogeneity of `ageImmunityInfectivityFunctional`. -/
theorem ageImmunityInfectivityFunctional_const_mul (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (ν : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ → ℝ) :
    ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ c * ψ a w) =
      c * ageImmunityInfectivityFunctional aBar μ γ ν ψ := by
  simp only [ageImmunityInfectivityFunctional_def, ageImmunityMortalityInv_apply]
  have h1 : ∀ ξ ω,
      (∫ b in (0 : ℝ)..ξ, ageImmunityPropagator μ γ ξ b * (c * ψ b ω)) =
        c * ∫ b in (0 : ℝ)..ξ, ageImmunityPropagator μ γ ξ b * ψ b ω := fun ξ ω ↦ by
    simp_rw [mul_left_comm (ageImmunityPropagator μ γ ξ _) c (ψ _ ω)]
    exact intervalIntegral.integral_const_mul c _
  simp_rw [h1, intervalIntegral.integral_const_mul]
  have h2 : ∀ ω,
      ν ω * (c * ∫ ξ in (0 : ℝ)..aBar, ∫ b in (0 : ℝ)..ξ,
        ageImmunityPropagator μ γ ξ b * ψ b ω) =
        c * (ν ω * ∫ ξ in (0 : ℝ)..aBar, ∫ b in (0 : ℝ)..ξ,
          ageImmunityPropagator μ γ ξ b * ψ b ω) := fun ω ↦ by ring
  simp_rw [h2, intervalIntegral.integral_const_mul]

/-- Next-generation operator
$(BM^{-1}\psi)(a, w) = \beta(w)\bar s(a, w) k(\psi)$
of Section 5.3 (`\label{s_ai_ngo}`). -/
noncomputable def ageImmunityNGO (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (a w : ℝ) : ℝ :=
  β w * sBar a w * ageImmunityInfectivityFunctional aBar μ γ ν ψ

/-- Definitional expansion of `ageImmunityNGO`. -/
theorem ageImmunityNGO_def (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    ageImmunityNGO aBar μ γ β ν sBar ψ =
      fun a w ↦ β w * sBar a w * ageImmunityInfectivityFunctional aBar μ γ ν ψ := by rfl

@[simp, grind =]
theorem ageImmunityNGO_apply (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (a w : ℝ) :
    ageImmunityNGO aBar μ γ β ν sBar ψ a w =
      β w * sBar a w * ageImmunityInfectivityFunctional aBar μ γ ν ψ := by rfl

/-- Factorization $(BM^{-1}\psi)(a, w) = (B(M^{-1}\psi))(a, w)$. -/
theorem ageImmunityNGO_eq_birthOp_mortalityInv (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (a w : ℝ) :
    ageImmunityNGO aBar μ γ β ν sBar ψ a w =
      ageImmunityBirthOp aBar β ν sBar (ageImmunityMortalityInv μ γ ψ) a w := by
  simp [ageImmunityNGO_apply, ageImmunityBirthOp_apply, ageImmunityInfectivityFunctional_def]; ring

/-- Positivity of the age-immunity next-generation operator: when $\bar a \ge 0$, $\beta(w) \ge 0$,
$\bar s(a, w) \ge 0$, $\nu \ge 0$ on $[0, 1]$, and $\psi \ge 0$ on $[0, \bar a] \times [0, 1]$,
$(BM^{-1}\psi)(a, w) \ge 0$. -/
theorem ageImmunityNGO_nonneg {aBar a w : ℝ} {μ β ν : ℝ → ℝ} {γ : ℝ}
    {sBar ψ : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hβ : 0 ≤ β w) (hsBar : 0 ≤ sBar a w)
    (hν : ∀ ω ∈ Icc 0 1, 0 ≤ ν ω)
    (hψ : ∀ ξ ∈ Icc 0 aBar, ∀ ω ∈ Icc 0 1, 0 ≤ ψ ξ ω) :
    0 ≤ ageImmunityNGO aBar μ γ β ν sBar ψ a w := by
  rw [ageImmunityNGO_apply, ageImmunityInfectivityFunctional_def]
  refine mul_nonneg (mul_nonneg hβ hsBar) (intervalIntegral.integral_nonneg zero_le_one fun ω hω ↦
    mul_nonneg (hν ω hω) (intervalIntegral.integral_nonneg haBar fun ξ hξ ↦ ?_))
  rw [ageImmunityMortalityInv_apply]
  exact intervalIntegral.integral_nonneg hξ.1 fun b hb ↦
    mul_nonneg (ageImmunityPropagator_pos μ γ ξ b).le (hψ b ⟨hb.1, hb.2.trans hξ.2⟩ ω hω)

/-- Integrability of `ψ : AgeImmunityL1 aBar` on `rectDomain 0 aBar 0 1`. -/
theorem integrableOn_ageImmunityL1 {aBar : ℝ} (ψ : AgeImmunityL1 aBar) :
    IntegrableOn (fun z : ℝ × ℝ ↦ ψ z) (rectDomain 0 aBar 0 1) volume := by
  have h1 : Integrable (fun z : ℝ × ℝ ↦ ψ z) (rectMeasure 0 aBar 0 1) :=
    memLp_one_iff_integrable.mp (Lp.memLp ψ)
  conv at h1 => arg 2; rw [rectMeasure_def]
  exact h1

/-- Norm identity `‖ψ‖ = ∫ z in rectDomain 0 aBar 0 1, |ψ z|` on `AgeImmunityL1 aBar`. -/
theorem norm_ageImmunityL1_eq_setIntegral {aBar : ℝ} (ψ : AgeImmunityL1 aBar) :
    ‖ψ‖ = ∫ z in rectDomain 0 aBar 0 1, |ψ z| := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable ψ)]
  conv_lhs => arg 1; arg 1; rw [rectMeasure_def]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_ageImmunityL1 ψ),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]

private lemma continuousOn_ageImmunityPropagator_snd {aBar : ℝ} {μ : ℝ → ℝ} {γ ξ : ℝ}
    (haBar : 0 ≤ aBar) (hμ_int : IntervalIntegrable μ volume 0 aBar) (hξ : ξ ∈ Icc 0 aBar) :
    ContinuousOn (fun b ↦ ageImmunityPropagator μ γ ξ b) (Icc 0 aBar) := by
  rw [← uIcc_of_le haBar] at hξ ⊢
  have heq : (fun b ↦ ageImmunityPropagator μ γ ξ b) =
      fun b ↦ Real.exp (∫ σ in ξ..b, (μ σ + γ)) := by
    ext b; rw [ageImmunityPropagator_def, intervalIntegral.integral_symm, neg_neg]
  rw [heq]
  exact Real.continuous_exp.comp_continuousOn'
    (intervalIntegral.continuousOn_primitive_interval' (hμ_int.add intervalIntegrable_const) hξ)

private lemma abs_nu_mul_integral_mortalityInv_le {aBar C Mν : ℝ} {μ ν : ℝ → ℝ} {γ : ℝ}
    (haBar : 0 ≤ aBar) (hC : 0 ≤ C) (hMν : 0 ≤ Mν)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hT : ∀ ξ ∈ Icc 0 aBar, ∀ b ∈ Icc 0 aBar, |ageImmunityPropagator μ γ ξ b| ≤ C)
    {ω : ℝ} (hνω : |ν ω| ≤ Mν) {φ : ℝ → ℝ} (hφω : IntegrableOn φ (Icc 0 aBar) volume) :
    |ν ω * ∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ (fun a _ ↦ φ a) ξ ω| ≤
      C * aBar * Mν * ∫ b in Icc 0 aBar, |φ b| := by
  have hφω_ii : IntervalIntegrable (fun b ↦ |φ b|) volume 0 aBar := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haBar]
    exact IntegrableOn.mono_set hφω.norm Ioc_subset_Icc_self
  have hinner_pt : ∀ ξ ∈ Icc 0 aBar,
      |ageImmunityMortalityInv μ γ (fun a _ ↦ φ a) ξ ω| ≤ C * ∫ b in Icc 0 aBar, |φ b| := by
    intro ξ hξ; rw [ageImmunityMortalityInv_apply]
    have hsub_ii : IntervalIntegrable (fun b ↦ |φ b|) volume 0 ξ :=
      hφω_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le haBar]; exact hξ))
    have habs_le : |∫ b in (0 : ℝ)..ξ, ageImmunityPropagator μ γ ξ b * φ b| ≤
        ∫ b in (0 : ℝ)..ξ, C * |φ b| := by
      refine (intervalIntegral.abs_integral_le_integral_abs hξ.1).trans
        (intervalIntegral.integral_mono_on hξ.1 ?_ (hsub_ii.const_mul C) fun b hb ↦ ?_)
      · have hT_on : ContinuousOn (fun b ↦ |ageImmunityPropagator μ γ ξ b|) (uIcc 0 ξ) :=
          (continuousOn_ageImmunityPropagator_snd haBar hμ_int hξ).norm.mono
            (by rw [uIcc_of_le hξ.1]; exact Icc_subset_Icc_right hξ.2)
        simpa [abs_mul] using hsub_ii.continuousOn_mul hT_on
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hT ξ hξ b ⟨hb.1, hb.2.trans hξ.2⟩) (abs_nonneg _)
    calc
      |∫ b in (0 : ℝ)..ξ, ageImmunityPropagator μ γ ξ b * φ b| ≤
          ∫ b in (0 : ℝ)..ξ, C * |φ b| := habs_le
      _ ≤ ∫ b in (0 : ℝ)..aBar, C * |φ b| :=
          intervalIntegral.integral_mono_interval le_rfl hξ.1 hξ.2
            (Filter.Eventually.of_forall fun _ ↦ by positivity) (hφω_ii.const_mul C)
      _ = C * ∫ b in Icc 0 aBar, |φ b| := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le haBar,
            setIntegral_congr_set Ioc_ae_eq_Icc]
  have hξ_int : |∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ (fun a _ ↦ φ a) ξ ω| ≤
      C * aBar * ∫ b in Icc 0 aBar, |φ b| := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := aBar)
      (f := fun ξ ↦ ageImmunityMortalityInv μ γ (fun a _ ↦ φ a) ξ ω)
      (C := C * ∫ b in Icc 0 aBar, |φ b|) fun ξ hξ ↦ by
        rw [uIoc_of_le haBar] at hξ
        simpa [Real.norm_eq_abs] using hinner_pt ξ (Ioc_subset_Icc_self hξ)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg haBar] at h1; linarith [mul_comm C aBar]
  rw [abs_mul]
  calc
    |ν ω| * |∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ (fun a _ ↦ φ a) ξ ω| ≤
        Mν * (C * aBar * ∫ b in Icc 0 aBar, |φ b|) :=
      mul_le_mul hνω hξ_int (abs_nonneg _) hMν
    _ = C * aBar * Mν * ∫ b in Icc 0 aBar, |φ b| := by ring

/-- Upper bound $|k(\psi)| \le C \bar a M_\nu \|\psi\|_X$ from lines 601–607 whenever
$\mu \in L^1([0, \bar a])$, $|T(\xi, b)| \le C$ on $[0, \bar a]^2$, and $|\nu(\omega)| \le M_\nu$
a.e. on $[0, 1]$. -/
theorem abs_ageImmunityInfectivityFunctional_le {aBar C Mν : ℝ} {μ ν : ℝ → ℝ} {γ : ℝ}
    (haBar : 0 ≤ aBar) (hC : 0 ≤ C) (hMν : 0 ≤ Mν)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hT : ∀ ξ ∈ Icc 0 aBar, ∀ b ∈ Icc 0 aBar, |ageImmunityPropagator μ γ ξ b| ≤ C)
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (ψ : AgeImmunityL1 aBar) :
    |ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ ψ (a, w))| ≤
      C * aBar * Mν * ‖ψ‖ := by
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ ψ z)
      ((volume.restrict (Icc 0 aBar)).prod (volume.restrict (Icc 0 1))) := by
    rw [Measure.prod_restrict]
    simpa only [IntegrableOn, rectDomain_def, Measure.volume_eq_prod] using
      integrableOn_ageImmunityL1 ψ
  have h_ae_bound : ∀ᵐ ω ∂(volume.restrict (Ioc 0 1)),
      |ν ω * ∫ ξ in (0 : ℝ)..aBar,
        ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω| ≤
      C * aBar * Mν * ∫ b in Icc 0 aBar, |ψ (b, ω)| := by
    have hae_ioc := ae_restrict_of_ae_restrict_of_subset (s := uIoc (0 : ℝ) 1)
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
      (hν.and (Integrable.prod_left_ae hint_prod))
    rw [uIoc_of_le zero_le_one] at hae_ioc
    filter_upwards [hae_ioc] with ω ⟨hνω, hψω⟩
    exact abs_nu_mul_integral_mortalityInv_le haBar hC hMν hμ_int hT hνω hψω
  rw [ageImmunityInfectivityFunctional_def, intervalIntegral.integral_of_le zero_le_one]
  calc
    ‖∫ ω in Ioc 0 1, ν ω * ∫ ξ in (0 : ℝ)..aBar,
        ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω‖ ≤
        ∫ ω in Ioc 0 1, C * aBar * Mν * ∫ b in Icc 0 aBar, |ψ (b, ω)| :=
      norm_integral_le_of_norm_le
        ((IntegrableOn.mono_set (Integrable.integral_prod_right hint_prod.norm)
          Ioc_subset_Icc_self).const_mul _)
        h_ae_bound
    _ = C * aBar * Mν * ∫ ω in Icc 0 1, ∫ b in Icc 0 aBar, |ψ (b, ω)| := by
        rw [integral_const_mul, setIntegral_congr_set Ioc_ae_eq_Icc]
    _ = C * aBar * Mν * ‖ψ‖ := by
        rw [norm_ageImmunityL1_eq_setIntegral, rectDomain_def, Measure.volume_eq_prod,
          ← Measure.prod_restrict]
        simp_rw [← Real.norm_eq_abs]
        rw [integral_prod_symm _ hint_prod.norm]

end Operators

/-! ### 2. Continuity of Translation in $L^q(\mathbb{R}^n)$ (Lemma `\ref{lemmaconv}`) -/

section TranslationContinuity

open scoped Pointwise

/-- **Lemma `\ref{lemmaconv}`**: For any $G \in L^q(E)$ with $1 \le q < \infty$ on a
finite-dimensional real normed space $E$ equipped with a regular right-invariant locally finite
Borel measure $\mu$ (in particular $\mathbb{R}^n$ with any norm and Lebesgue measure),
$\lim_{h \to 0} \|\tau_h G - G\|_q = 0$. -/
theorem tendsto_eLpNorm_translate_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [μ.Regular] [μ.IsAddRightInvariant]
    {q : ℝ} (hq : 1 ≤ q) {G : E → F} (hG : MemLp G (ENNReal.ofReal q) μ) :
    Tendsto (fun h : E ↦ eLpNorm (fun x ↦ G (x + h) - G x) (ENNReal.ofReal q) μ)
      (𝓝 0) (𝓝 0) := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp_ne_top : p ≠ ∞ := ENNReal.coe_ne_top
  have hp_one : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq
  have hp_toReal : p.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) zero_lt_one
  have hδ_ne_top : δ ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have h3δ : δ + δ + δ ≤ ε := by
    have h1 : δ ≤ ε / 3 := min_le_left _ _
    calc
      δ + δ + δ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h1 h1) h1
      _ = ε := ENNReal.add_thirds ε
  obtain ⟨g, hg_supp, hg_approx, hg_cont, hg_mem⟩ :=
    hG.exists_hasCompactSupport_eLpNorm_sub_le hp_ne_top hδ_pos.ne'
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  let S : Set E := tsupport g + Metric.closedBall (0 : E) 1
  have hS_cpt : IsCompact S := hg_supp.isCompact.add (isCompact_closedBall 0 1)
  have hS_meas : MeasurableSet S := hS_cpt.measurableSet
  have hμS_lt : μ S < ∞ := hS_cpt.measure_lt_top
  let M : ℝ := (μ S).toReal ^ (1 / q)
  have hM_pos : 0 < M + 1 := by positivity
  let η : ℝ := δ.toReal / (M + 1)
  have hη_pos : 0 < η := div_pos (ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top) hM_pos
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨r, hr_pos, hr_bound⟩ := hg_uc η hη_pos
  have h_nhds : Metric.ball (0 : E) (min r 1) ∈ 𝓝 (0 : E) :=
    Metric.ball_mem_nhds 0 (lt_min hr_pos zero_lt_one)
  filter_upwards [h_nhds] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt_r : ‖h‖ < r := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_le_one : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_right _ _)).le
  have hshift_eq : eLpNorm (fun x ↦ G (x + h) - g (x + h)) p μ = eLpNorm (G - g) p μ := by
    have hmap : Measure.map (fun x : E ↦ x + h) μ = μ := map_add_right_eq_self μ h
    have hmeas_map : AEStronglyMeasurable (G - g) (Measure.map (fun x : E ↦ x + h) μ) := by
      rw [hmap]; exact (hG.sub hg_mem).aestronglyMeasurable
    calc
      eLpNorm (fun x ↦ G (x + h) - g (x + h)) p μ =
          eLpNorm ((G - g) ∘ fun x : E ↦ x + h) p μ := rfl
      _ = eLpNorm (G - g) p (Measure.map (fun x : E ↦ x + h) μ) :=
          (eLpNorm_map_measure hmeas_map (measurable_add_const h).aemeasurable).symm
      _ = eLpNorm (G - g) p μ := by rw [hmap]
  have hg_diff_le : eLpNorm (fun x ↦ g (x + h) - g x) p μ ≤ δ := by
    have hsupp_sub : ∀ x ∉ S, g (x + h) - g x = 0 := by
      intro x hxS
      have hx_not : x ∉ tsupport g := fun hxt ↦
        hxS ⟨x, hxt, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩
      have hxh_not : x + h ∉ tsupport g := fun hxht ↦ by
        apply hxS
        refine ⟨x + h, hxht, -h, ?_, add_neg_cancel_right x h⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
        exact hh_le_one
      rw [image_eq_zero_of_notMem_tsupport hxh_not, image_eq_zero_of_notMem_tsupport hx_not,
        sub_zero]
    have hpt : ∀ x : E, ‖g (x + h) - g x‖ ≤ ‖S.indicator (fun _ : E ↦ η) x‖ := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hη_pos.le, ← dist_eq_norm]
        exact (hr_bound (a := x + h) (b := x) (by simpa [dist_eq_norm] using hh_lt_r)).le
      · simp [hsupp_sub x hx, Set.indicator_of_notMem hx]
    have hmono : eLpNorm (fun x ↦ g (x + h) - g x) p μ ≤
        eLpNorm (S.indicator (fun _ : E ↦ η)) p μ :=
      eLpNorm_mono (by fun_prop) hpt
    have hind := eLpNorm_indicator_const_le (μ := μ) (p := p) (c := η) hS_meas.nullMeasurableSet
    have hnorm_η : ‖η‖ₑ = ENNReal.ofReal η := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hη_pos]
    rw [hnorm_η, hp_toReal] at hind
    have hpow : (μ S) ^ (1 / q) = ENNReal.ofReal M := by
      dsimp only [M]
      rw [← ENNReal.ofReal_toReal hμS_lt.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
      simp [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [hpow, ← ENNReal.ofReal_mul hη_pos.le] at hind
    have hηM : η * M ≤ δ.toReal := by
      dsimp only [η]
      calc
        δ.toReal / (M + 1) * M ≤ δ.toReal / (M + 1) * (M + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (div_nonneg ENNReal.toReal_nonneg hM_pos.le)
        _ = δ.toReal := div_mul_cancel₀ _ hM_pos.ne'
    exact (hmono.trans hind).trans
      ((ENNReal.ofReal_le_ofReal hηM).trans_eq (ENNReal.ofReal_toReal hδ_ne_top))
  have hdecomp : (fun x : E ↦ G (x + h) - G x) =
      (fun x ↦ G (x + h) - g (x + h)) + ((fun x ↦ g (x + h) - g x) + (g - G)) := by
    ext x; dsimp; abel
  have hG_shift_mem : MemLp (fun x : E ↦ G (x + h) - g (x + h)) p μ := by
    rw [← memLp_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)]
    exact (hG.sub hg_mem).comp_measurePreserving
      ⟨measurable_add_const h, map_add_right_eq_self μ h⟩
  have hg_diff_mem : MemLp (fun x : E ↦ g (x + h) - g x) p μ :=
    (hg_mem.comp_measurePreserving
      ⟨measurable_add_const h, map_add_right_eq_self μ h⟩).sub hg_mem
  have h_aesm1 : AEStronglyMeasurable (fun x : E ↦ G (x + h) - g (x + h)) μ :=
    hG_shift_mem.aestronglyMeasurable
  have h_aesm2 : AEStronglyMeasurable (fun x : E ↦ g (x + h) - g x) μ :=
    hg_diff_mem.aestronglyMeasurable
  have h_aesm3 : AEStronglyMeasurable (g - G) μ := (hg_mem.sub hG).aestronglyMeasurable
  rw [hdecomp]
  calc
    eLpNorm ((fun x ↦ G (x + h) - g (x + h)) +
        ((fun x ↦ g (x + h) - g x) + (g - G))) p μ ≤
        eLpNorm (fun x ↦ G (x + h) - g (x + h)) p μ +
          eLpNorm ((fun x ↦ g (x + h) - g x) + (g - G)) p μ :=
      eLpNorm_add_le hp_one
    _ ≤ eLpNorm (fun x ↦ G (x + h) - g (x + h)) p μ +
          (eLpNorm (fun x ↦ g (x + h) - g x) p μ + eLpNorm (g - G) p μ) :=
      add_le_add le_rfl (eLpNorm_add_le hp_one)
    _ ≤ δ + (δ + δ) := by
      rw [hshift_eq, ← neg_sub G g, eLpNorm_neg]
      exact add_le_add hg_approx (add_le_add hg_diff_le hg_approx)
    _ = δ + δ + δ := (add_assoc _ _ _).symm
    _ ≤ ε := h3δ

/-- $L^1$ integral form of Lemma `\ref{lemmaconv}`: for any integrable $G \in L^1(E)$,
$\lim_{h \to 0} \int \|G(x + h) - G(x)\|\,\mathrm{d}\mu(x) = 0$. -/
theorem tendsto_integral_norm_translate_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [μ.Regular] [μ.IsAddRightInvariant]
    {G : E → F} (hG : Integrable G μ) :
    Tendsto (fun h : E ↦ ∫ x, ‖G (x + h) - G x‖ ∂μ) (𝓝 0) (𝓝 0) := by
  have hmem1 : MemLp G (ENNReal.ofReal 1) μ := by
    rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.mpr hG
  have ht := tendsto_eLpNorm_translate_zero le_rfl hmem1
  rw [ENNReal.ofReal_one] at ht
  have heq : (fun h : E ↦ eLpNorm (fun x ↦ G (x + h) - G x) 1 μ) =
      fun h : E ↦ ENNReal.ofReal (∫ x, ‖G (x + h) - G x‖ ∂μ) := by
    ext h
    have hint_h : Integrable (fun x ↦ G (x + h) - G x) μ := (hG.comp_add_right h).sub hG
    rw [eLpNorm_one_eq_lintegral_eNorm hint_h.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm hint_h]
  rw [heq, ENNReal.tendsto_nhds_zero] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))] with h hh
  have hle : ∫ x, ‖G (x + h) - G x‖ ∂μ ≤ ε / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  linarith

end TranslationContinuity

/-! ### 3. Uniform Translation Equicontinuity (`\eqref{cosadavedere}`) and Compactness of NGO -/

section Compactness

/-- Zero-extension of a function on $[0, \bar a] \times [0, 1]$ to
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def rectZeroExtend (aBar : ℝ) (f : ℝ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ := by
  classical
  exact if z ∈ rectDomain 0 aBar 0 1 then f z.1 z.2 else 0

/-- Definitional expansion of `rectZeroExtend`. -/
theorem rectZeroExtend_def (aBar : ℝ) (f : ℝ → ℝ → ℝ) :
    rectZeroExtend aBar f =
      fun z ↦ by classical exact if z ∈ rectDomain 0 aBar 0 1 then f z.1 z.2 else 0 := by rfl

@[simp, grind =]
theorem rectZeroExtend_apply (aBar : ℝ) (f : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :
    rectZeroExtend aBar f z =
      by classical exact if z ∈ rectDomain 0 aBar 0 1 then f z.1 z.2 else 0 := by rfl

/-- Zero-extension pulls out constant scalar factors. -/
theorem rectZeroExtend_mul_const (aBar : ℝ) (f : ℝ → ℝ → ℝ) (c : ℝ) (z : ℝ × ℝ) :
    rectZeroExtend aBar (fun a w ↦ f a w * c) z = rectZeroExtend aBar f z * c := by
  classical
  simp only [rectZeroExtend_apply]; split_ifs <;> ring

/-- Zero-extension of an `IntegrableOn` function on `rectDomain 0 aBar 0 1` is globally
`Integrable` on `ℝ × ℝ`. -/
theorem integrable_rectZeroExtend {aBar : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (rectDomain 0 aBar 0 1) volume) :
    Integrable (rectZeroExtend aBar f) volume := by
  classical
  have heq : rectZeroExtend aBar f = (rectDomain 0 aBar 0 1).indicator (Function.uncurry f) := by
    ext ⟨a, w⟩
    simp [rectZeroExtend_apply, Set.indicator_apply]
  rw [heq]
  exact hf.integrable_indicator (measurableSet_rectDomain 0 aBar 0 1)

private lemma integrableOn_beta_mul_sBar {aBar Mβ : ℝ} {β : ℝ → ℝ} {sBar : ℝ → ℝ → ℝ}
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume) :
    IntegrableOn (Function.uncurry (fun a w ↦ β w * sBar a w))
      (rectDomain 0 aBar 0 1) volume := by
  have hβ_meas_prod : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ β z.2)
      (volume.restrict (rectDomain 0 aBar 0 1)) := by
    rw [rectDomain_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hβ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hβ_ae_prod : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (rectDomain 0 aBar 0 1)),
      ‖β z.2 * sBar z.1 z.2‖ ≤ Mβ * ‖sBar z.1 z.2‖ := by
    rw [rectDomain_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hβ]
      with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  exact (hsBar.norm.const_mul Mβ).mono'
    (hβ_meas_prod.mul hsBar.aestronglyMeasurable) hβ_ae_prod

/-- Explicit uniform $L^1$ translation inequality (`\eqref{cosadavedere}`, lines 609–615) on
balls `‖ψ‖ ≤ m` in `AgeImmunityL1 aBar`. -/
theorem integral_norm_translate_ageImmunityNGO_le {aBar C Mν m : ℝ}
    {μ β ν : ℝ → ℝ} {γ : ℝ} {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hC : 0 ≤ C) (hMν : 0 ≤ Mν)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hT : ∀ ξ ∈ Icc 0 aBar, ∀ b ∈ Icc 0 aBar, |ageImmunityPropagator μ γ ξ b| ≤ C)
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (ψ : AgeImmunityL1 aBar) (hψ : ‖ψ‖ ≤ m) (h : ℝ × ℝ) :
    (∫ z : ℝ × ℝ,
      |rectZeroExtend aBar
        (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) (z + h) -
        rectZeroExtend aBar
        (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) z|) ≤
      C * aBar * Mν * m *
        ∫ z : ℝ × ℝ,
          |rectZeroExtend aBar (fun a w ↦ β w * sBar a w) (z + h) -
            rectZeroExtend aBar (fun a w ↦ β w * sBar a w) z| := by
  let κ : ℝ := ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ ψ (a, w))
  have hκ_le : |κ| ≤ C * aBar * Mν * m :=
    (abs_ageImmunityInfectivityFunctional_le haBar hC hMν hμ_int hT hν ψ).trans
      (mul_le_mul_of_nonneg_left hψ (by positivity))
  have hpt : ∀ z : ℝ × ℝ,
      |rectZeroExtend aBar
          (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) (z + h) -
          rectZeroExtend aBar
          (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) z| =
        |κ| * |rectZeroExtend aBar (fun a w ↦ β w * sBar a w) (z + h) -
          rectZeroExtend aBar (fun a w ↦ β w * sBar a w) z| := fun z ↦ by
    have h1 : ∀ z' : ℝ × ℝ,
        rectZeroExtend aBar (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) z' =
          rectZeroExtend aBar (fun a w ↦ β w * sBar a w) z' * κ := fun z' ↦ by
      simp [ageImmunityNGO_def, κ]
    rw [h1 (z + h), h1 z, ← sub_mul, abs_mul, mul_comm]
  simp_rw [hpt, integral_const_mul]
  exact mul_le_mul_of_nonneg_right hκ_le (integral_nonneg fun _ ↦ abs_nonneg _)

/-- **Uniform $L^1$ translation equicontinuity `\eqref{cosadavedere}`**: under the theorem
hypotheses $\beta, \nu \in L^\infty([0, 1])$, $\mu \in L^1_+([0, \bar a])$, $\gamma \ge 0$, and
$\bar s \in L^1([0, \bar a] \times [0, 1])$, the zero-extended NGO translates converge to zero
in $L^1(\mathbb{R}^2)$ as $(h_1, h_2) \to (0, 0)$ uniformly for $\|\psi\|_X \le m$. -/
theorem tendsto_uniform_translate_ageImmunityNGO {aBar Mβ Mν : ℝ}
    {μ β ν : ℝ → ℝ} {γ : ℝ} {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume)
    (m : ℝ) (hm : 0 ≤ m) :
    ∀ ε > 0, ∀ᶠ h : ℝ × ℝ in 𝓝 (0, 0), ∀ ψ : AgeImmunityL1 aBar, ‖ψ‖ ≤ m →
      (∫ z : ℝ × ℝ,
        |rectZeroExtend aBar
          (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) (z + h) -
          rectZeroExtend aBar
          (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) z|) < ε := by
  let C : ℝ := Real.exp (∫ σ in (0 : ℝ)..aBar, (μ σ + γ))
  have hC_pos : 0 < C := Real.exp_pos _
  have hμγ_int : IntervalIntegrable (fun σ ↦ μ σ + γ) volume 0 aBar :=
    hμ_int.add intervalIntegrable_const
  have hT_bound : ∀ ξ ∈ Icc 0 aBar, ∀ b ∈ Icc 0 aBar,
      |ageImmunityPropagator μ γ ξ b| ≤ C := by
    intro ξ hξ b hb
    rw [abs_of_pos (ageImmunityPropagator_pos μ γ ξ b), ageImmunityPropagator_def,
      Real.exp_le_exp]
    rcases le_or_gt b ξ with hbξ | hξb
    · have hnonpos : -∫ σ in b..ξ, (μ σ + γ) ≤ 0 :=
        neg_nonpos.mpr (intervalIntegral.integral_nonneg hbξ fun σ hσ ↦
          add_nonneg (hμ_nonneg σ ⟨hb.1.trans hσ.1, hσ.2.trans hξ.2⟩) hγ)
      have hnonneg : 0 ≤ ∫ σ in (0 : ℝ)..aBar, (μ σ + γ) :=
        intervalIntegral.integral_nonneg haBar fun σ hσ ↦ add_nonneg (hμ_nonneg σ hσ) hγ
      exact hnonpos.trans hnonneg
    · rw [intervalIntegral.integral_symm, neg_neg]
      exact intervalIntegral.integral_mono_interval hξ.1 hξb.le hb.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦
          add_nonneg (hμ_nonneg σ (Ioc_subset_Icc_self hσ)) hγ)
        hμγ_int
  have hinv : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  let G : ℝ × ℝ → ℝ := rectZeroExtend aBar (fun a w ↦ β w * sBar a w)
  have hG_int : Integrable G volume :=
    integrable_rectZeroExtend (integrableOn_beta_mul_sBar hβ_meas hβ hsBar)
  have hG_tendsto : Tendsto (fun h : ℝ × ℝ ↦ ∫ z : ℝ × ℝ, |G (z + h) - G z|)
      (𝓝 (0, 0)) (𝓝 0) := by
    rw [← Prod.zero_eq_mk]
    simpa only [Real.norm_eq_abs] using tendsto_integral_norm_translate_zero hG_int
  intro ε hε
  let H : ℝ := C * aBar * Mν * m
  have hH_nonneg : 0 ≤ H := by positivity
  have hH1_pos : 0 < H + 1 := by positivity
  rw [Metric.tendsto_nhds] at hG_tendsto
  filter_upwards [hG_tendsto (ε / (H + 1)) (div_pos hε hH1_pos)] with h hh ψ hψ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hh
  calc
    (∫ z : ℝ × ℝ,
      |rectZeroExtend aBar
        (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) (z + h) -
        rectZeroExtend aBar
        (ageImmunityNGO aBar μ γ β ν sBar (fun a w ↦ ψ (a, w))) z|) ≤
        H * ∫ z : ℝ × ℝ, |G (z + h) - G z| :=
      integral_norm_translate_ageImmunityNGO_le haBar hC_pos.le hMν
        hμ_int hT_bound hν ψ hψ h
    _ ≤ H * (ε / (H + 1)) := mul_le_mul_of_nonneg_left hh.le hH_nonneg
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hH1_pos]
      nlinarith

private lemma abs_ageImmunityPropagator_le_exp_integral {aBar : ℝ} {μ : ℝ → ℝ} {γ : ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    {ξ b : ℝ} (hξ : ξ ∈ Icc 0 aBar) (hb : b ∈ Icc 0 aBar) :
    |ageImmunityPropagator μ γ ξ b| ≤ Real.exp (∫ σ in (0 : ℝ)..aBar, (μ σ + γ)) := by
  have hμγ_int : IntervalIntegrable (fun σ ↦ μ σ + γ) volume 0 aBar :=
    hμ_int.add intervalIntegrable_const
  rw [abs_of_pos (ageImmunityPropagator_pos μ γ ξ b), ageImmunityPropagator_def,
    Real.exp_le_exp]
  rcases le_or_gt b ξ with hbξ | hξb
  · exact (neg_nonpos.mpr (intervalIntegral.integral_nonneg hbξ fun σ hσ ↦
      add_nonneg (hμ_nonneg σ ⟨hb.1.trans hσ.1, hσ.2.trans hξ.2⟩) hγ)).trans
      (intervalIntegral.integral_nonneg haBar fun σ hσ ↦ add_nonneg (hμ_nonneg σ hσ) hγ)
  · rw [intervalIntegral.integral_symm, neg_neg]
    exact intervalIntegral.integral_mono_interval hξ.1 hξb.le hb.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦
        add_nonneg (hμ_nonneg σ (Ioc_subset_Icc_self hσ)) hγ)
      hμγ_int

/-- Joint continuity of $(a, \xi) \mapsto T(a, \xi)$ on $[0, B]^2$ for $0 \le B$. -/
theorem continuousOn_ageImmunityPropagator_prod {B : ℝ} {μ : ℝ → ℝ} {γ : ℝ}
    (hB : 0 ≤ B) (hμ_int : IntervalIntegrable μ volume 0 B) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ageImmunityPropagator μ γ p.1 p.2) (Icc 0 B ×ˢ Icc 0 B) := by
  have hE_on : ContinuousOn (fun x ↦ ageImmunityPropagator μ γ x 0) (Icc 0 B) := by
    rw [← uIcc_of_le hB]; exact continuousOn_ageImmunityPropagator_zero hμ_int
  have hE_inv_on : ContinuousOn (fun x ↦ (ageImmunityPropagator μ γ x 0)⁻¹) (Icc 0 B) :=
    hE_on.inv₀ fun x _ ↦ (ageImmunityPropagator_pos μ γ x 0).ne'
  refine ((hE_on.comp continuous_fst.continuousOn (fun p (hp : p ∈ Icc 0 B ×ˢ Icc 0 B) ↦ hp.1)).mul
    (hE_inv_on.comp continuous_snd.continuousOn
      (fun p (hp : p ∈ Icc 0 B ×ˢ Icc 0 B) ↦ hp.2))).congr fun p hp ↦ ?_
  have h1 : IntervalIntegrable μ volume 0 p.1 :=
    hμ_int.mono_set (by rw [uIcc_of_le hB, uIcc_of_le hp.1.1]; exact Icc_subset_Icc_right hp.1.2)
  have h2 : IntervalIntegrable μ volume 0 p.2 :=
    hμ_int.mono_set (by rw [uIcc_of_le hB, uIcc_of_le hp.2.1]; exact Icc_subset_Icc_right hp.2.2)
  exact ageImmunityPropagator_eq_div (μ := μ) (γ := γ) h1 h2

/-- Continuity of $\xi \mapsto (M^{-1}\phi)(\xi, w)$ on $[0, B]$ for age-continuous $\phi$. -/
theorem continuousOn_ageImmunityMortalityInv_snd {B w : ℝ} {μ : ℝ → ℝ} {γ : ℝ}
    {φ : ℝ → ℝ → ℝ} (hB : 0 ≤ B) (hμ_int : IntervalIntegrable μ volume 0 B)
    (hφ_cont : ContinuousOn (fun a ↦ φ a w) (Icc 0 B)) :
    ContinuousOn (fun ξ ↦ ageImmunityMortalityInv μ γ φ ξ w) (Icc 0 B) := by
  have hE_on : ContinuousOn (fun ξ ↦ ageImmunityPropagator μ γ ξ 0) (uIcc 0 B) :=
    continuousOn_ageImmunityPropagator_zero hμ_int
  have hE_inv_on : ContinuousOn (fun b ↦ (ageImmunityPropagator μ γ b 0)⁻¹) (uIcc 0 B) :=
    hE_on.inv₀ fun b _ ↦ (ageImmunityPropagator_pos μ γ b 0).ne'
  have hg_ii : IntervalIntegrable (fun b ↦ (ageImmunityPropagator μ γ b 0)⁻¹ * φ b w)
      volume 0 B := by
    rw [← uIcc_of_le hB] at hφ_cont; exact (hE_inv_on.mul hφ_cont).intervalIntegrable
  have hprim_on := intervalIntegral.continuousOn_primitive_interval' hg_ii left_mem_uIcc
  have hprod_on : ContinuousOn (fun ξ ↦ ageImmunityPropagator μ γ ξ 0 *
      ∫ b in (0 : ℝ)..ξ, (ageImmunityPropagator μ γ b 0)⁻¹ * φ b w) (Icc 0 B) := by
    rw [← uIcc_of_le hB]; exact hE_on.mul hprim_on
  refine hprod_on.congr fun ξ hξ ↦ ?_
  dsimp only; rw [ageImmunityMortalityInv_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun b hb ↦ ?_)
  rw [uIoc_of_le hξ.1] at hb; have hb_icc := Ioc_subset_Icc_self hb
  have hξ0 : IntervalIntegrable μ volume 0 ξ :=
    hμ_int.mono_set (by rw [uIcc_of_le hB, uIcc_of_le hξ.1]; exact Icc_subset_Icc_right hξ.2)
  have hb0 : IntervalIntegrable μ volume 0 b :=
    hμ_int.mono_set (by
      rw [uIcc_of_le hB, uIcc_of_le hb_icc.1]; exact Icc_subset_Icc_right (hb_icc.2.trans hξ.2))
  rw [ageImmunityPropagator_eq_div (μ := μ) (γ := γ) hξ0 hb0]; ring

/-- Almost-everywhere congruence of `ageImmunityInfectivityFunctional` on
`rectMeasure 0 aBar 0 1`. -/
theorem ageImmunityInfectivityFunctional_congr_ae {aBar : ℝ} {μ ν : ℝ → ℝ} {γ : ℝ}
    {φ₁ φ₂ : ℝ × ℝ → ℝ} (haBar : 0 ≤ aBar)
    (hφ : φ₁ =ᵐ[rectMeasure 0 aBar 0 1] φ₂) :
    ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ φ₁ (a, w)) =
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ φ₂ (a, w)) := by
  rw [rectMeasure_def, rectDomain_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at hφ
  have hae : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)),
      ∀ᵐ b ∂(volume.restrict (Icc 0 aBar)), φ₁ (b, ω) = φ₂ (b, ω) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hφ)
  have hae_ioc := ae_restrict_of_ae_restrict_of_subset (s := uIoc (0 : ℝ) 1)
    (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) hae
  rw [ae_restrict_iff' measurableSet_uIoc] at hae_ioc
  rw [ageImmunityInfectivityFunctional_def, ageImmunityInfectivityFunctional_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae_ioc] with ω hω_slice hω_mem
  have hω_slice' := hω_slice hω_mem
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
  rw [uIoc_of_le haBar] at hξ; have hξ_icc := Ioc_subset_Icc_self hξ
  rw [ageImmunityMortalityInv_apply, ageImmunityMortalityInv_apply]
  have hb_ioc := ae_restrict_of_ae_restrict_of_subset (s := uIoc 0 ξ) (by
    rw [uIoc_of_le hξ_icc.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hξ_icc.2))
    hω_slice'
  rw [ae_restrict_iff' measurableSet_uIoc] at hb_ioc
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hb_ioc] with b hb hb_mem
  rw [hb hb_mem]

private lemma intervalIntegrable_outer_infectivity_of_bound {aBar C Mν : ℝ} {μ ν : ℝ → ℝ}
    {γ : ℝ} (haBar : 0 ≤ aBar) (hC : 0 ≤ C) (hMν : 0 ≤ Mν)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hT : ∀ ξ ∈ Icc 0 aBar, ∀ b ∈ Icc 0 aBar, |ageImmunityPropagator μ γ ξ b| ≤ C)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (ψ : AgeImmunityL1 aBar) :
    IntervalIntegrable (fun ω ↦ ν ω * ∫ ξ in (0 : ℝ)..aBar,
      ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let μA : Measure ℝ := volume.restrict (Icc 0 aBar)
  let μW : Measure ℝ := volume.restrict (Icc 0 1)
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ |ψ z|) (μA.prod μW) := by
    rw [Measure.prod_restrict]
    simpa only [IntegrableOn, rectDomain_def, Measure.volume_eq_prod, Real.norm_eq_abs] using
      (integrableOn_ageImmunityL1 ψ).norm
  have hslice_ae : ∀ᵐ ω ∂μW, IntegrableOn (fun b : ℝ ↦ ψ (b, ω)) (Icc 0 aBar) volume := by
    have hint_prod' : Integrable (fun z : ℝ × ℝ ↦ ψ z) (μA.prod μW) := by
      rw [Measure.prod_restrict]
      simpa only [IntegrableOn, rectDomain_def, Measure.volume_eq_prod] using
        integrableOn_ageImmunityL1 ψ
    exact Integrable.prod_left_ae hint_prod'
  have hE_on : ContinuousOn (fun x ↦ ageImmunityPropagator μ γ x 0) (Icc 0 aBar) := by
    rw [← uIcc_of_le haBar]; exact continuousOn_ageImmunityPropagator_zero hμ_int
  have hE_inv_on : ContinuousOn (fun x ↦ (ageImmunityPropagator μ γ x 0)⁻¹) (Icc 0 aBar) :=
    hE_on.inv₀ fun x _ ↦ (ageImmunityPropagator_pos μ γ x 0).ne'
  let K : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    ageImmunityPropagator μ γ q.1.2 0 * (ageImmunityPropagator μ γ q.2 0)⁻¹ *
      (if q.2 ≤ q.1.2 then (1 : ℝ) else 0) * ψ (q.2, q.1.1)
  have hK_aesm : AEStronglyMeasurable K ((μW.prod μA).prod μA) := by
    have hψ_prod : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ ψ z) (μA.prod μW) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← rectDomain_def, ← rectMeasure_def]
      exact Lp.aestronglyMeasurable ψ
    have hqmp : QuasiMeasurePreserving (fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.1))
        ((μW.prod μA).prod μA) (μA.prod μW) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_fst.prodMap
          (MeasurePreserving.id _).quasiMeasurePreserving)
    exact (((hE_on.aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)).mul
      ((hE_inv_on.aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd) |>.mul
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst.snd)
        measurable_const measurable_const).aestronglyMeasurable).mul
      (hψ_prod.comp_quasiMeasurePreserving hqmp)
  have hae_eq : (fun ω : ℝ ↦ ∫ ξ in Icc 0 aBar, ∫ b in Icc 0 aBar, K ((ω, ξ), b)) =ᵐ[μW]
      fun ω : ℝ ↦ ∫ ξ in (0 : ℝ)..aBar,
        ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω := by
    filter_upwards [hslice_ae] with ω hψω
    rw [intervalIntegral.integral_of_le haBar, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
    rw [ageImmunityMortalityInv_apply, intervalIntegral.integral_of_le hξ.1]
    have hint_K : IntegrableOn (fun b ↦ K ((ω, ξ), b)) (Icc 0 aBar) volume := by
      have h1 : IntegrableOn (fun b ↦ (ageImmunityPropagator μ γ ξ 0 *
          (ageImmunityPropagator μ γ b 0)⁻¹) * ψ (b, ω)) (Icc 0 aBar) volume :=
        hψω.continuousOn_mul (continuousOn_const.mul hE_inv_on) isCompact_Icc
      refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun b ↦ ?_)
      · exact (((continuousOn_const (c := ageImmunityPropagator μ γ ξ 0)).mul
          hE_inv_on).aestronglyMeasurable measurableSet_Icc |>.mul
          (Measurable.ite (measurableSet_le measurable_id measurable_const)
            measurable_const measurable_const).aestronglyMeasurable).mul hψω.aestronglyMeasurable
      · dsimp only [K]; split_ifs
        · simp
        · simp only [mul_zero, zero_mul, Real.norm_eq_abs, abs_zero]; positivity
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← Ioc_union_Ioc_eq_Ioc hξ.1 hξ.2,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_K.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hξ.2)))
        (hint_K.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hξ.1)))]
    have hzero : ∫ b in Ioc ξ aBar, K ((ω, ξ), b) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun b hb ↦ by simp [K, not_le.mpr hb.1]
    rw [hzero, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun b hb ↦ ?_
    have hb_icc : b ∈ Icc 0 aBar := ⟨hb.1.le, hb.2.trans hξ.2⟩
    have hξ0 : IntervalIntegrable μ volume 0 ξ :=
      hμ_int.mono_set (by
        rw [uIcc_of_le haBar, uIcc_of_le hξ.1]; exact Icc_subset_Icc_right hξ.2)
    have hb0 : IntervalIntegrable μ volume 0 b :=
      hμ_int.mono_set (by
        rw [uIcc_of_le haBar, uIcc_of_le hb_icc.1]; exact Icc_subset_Icc_right hb_icc.2)
    simp only [K, hb.2, ↓reduceIte, mul_one, ageImmunityPropagator_eq_div hξ0 hb0, div_eq_mul_inv]
  have hmeas_outer : AEStronglyMeasurable
      (fun ω : ℝ ↦ ν ω * ∫ ξ in (0 : ℝ)..aBar,
        ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω) μW :=
    hν_meas.mul (((hK_aesm.integral_prod_right').integral_prod_right').congr hae_eq)
  have hint_icc : IntegrableOn (fun ω : ℝ ↦ ν ω * ∫ ξ in (0 : ℝ)..aBar,
      ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω) (Icc 0 1) volume := by
    refine ((Integrable.integral_prod_right hint_prod).const_mul (C * aBar * Mν)).mono'
      hmeas_outer ?_
    filter_upwards [hν.and (Integrable.prod_left_ae hint_prod)] with ω ⟨hνω, hψω_abs⟩
    have hψω_ii : IntervalIntegrable (fun b ↦ |ψ (b, ω)|) volume 0 aBar := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haBar]
      exact IntegrableOn.mono_set hψω_abs Ioc_subset_Icc_self
    have hinner_pt : ∀ ξ ∈ Icc 0 aBar,
        |ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω| ≤
          C * ∫ b in Icc 0 aBar, |ψ (b, ω)| := by
      intro ξ hξ; rw [ageImmunityMortalityInv_apply]
      have hsub_ii : IntervalIntegrable (fun b ↦ |ψ (b, ω)|) volume 0 ξ :=
        hψω_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le haBar]; exact hξ))
      have habs_le : |∫ b in (0 : ℝ)..ξ, ageImmunityPropagator μ γ ξ b * ψ (b, ω)| ≤
          ∫ b in (0 : ℝ)..ξ, C * |ψ (b, ω)| := by
        refine (intervalIntegral.abs_integral_le_integral_abs hξ.1).trans ?_
        refine intervalIntegral.integral_mono_on hξ.1 ?_ (hsub_ii.const_mul C) fun b hb ↦ ?_
        · have hT_on : ContinuousOn (fun b ↦ |ageImmunityPropagator μ γ ξ b|) (uIcc 0 ξ) :=
            (continuousOn_ageImmunityPropagator_snd haBar hμ_int hξ).norm.mono
              (by rw [uIcc_of_le hξ.1]; exact Icc_subset_Icc_right hξ.2)
          simpa [abs_mul] using hsub_ii.continuousOn_mul hT_on
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hT ξ hξ b ⟨hb.1, hb.2.trans hξ.2⟩) (abs_nonneg _)
      calc
        |∫ b in (0 : ℝ)..ξ, ageImmunityPropagator μ γ ξ b * ψ (b, ω)| ≤
            ∫ b in (0 : ℝ)..ξ, C * |ψ (b, ω)| := habs_le
        _ ≤ ∫ b in (0 : ℝ)..aBar, C * |ψ (b, ω)| :=
            intervalIntegral.integral_mono_interval le_rfl hξ.1 hξ.2
              (Filter.Eventually.of_forall fun _ ↦ by positivity) (hψω_ii.const_mul C)
        _ = C * ∫ b in Icc 0 aBar, |ψ (b, ω)| := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le haBar,
              setIntegral_congr_set Ioc_ae_eq_Icc]
    have hξ_int : |∫ ξ in (0 : ℝ)..aBar,
        ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω| ≤
          C * aBar * ∫ b in Icc 0 aBar, |ψ (b, ω)| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := aBar)
        (f := fun ξ ↦ ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω)
        (C := C * ∫ b in Icc 0 aBar, |ψ (b, ω)|) fun ξ hξ ↦ by
          rw [uIoc_of_le haBar] at hξ
          simpa [Real.norm_eq_abs] using hinner_pt ξ (Ioc_subset_Icc_self hξ)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg haBar] at h1
      calc
        |∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω| ≤
            (C * ∫ b in Icc 0 aBar, |ψ (b, ω)|) * aBar := h1
        _ = C * aBar * ∫ b in Icc 0 aBar, |ψ (b, ω)| := by ring
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |ν ω| * |∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω| ≤
          Mν * (C * aBar * ∫ b in Icc 0 aBar, |ψ (b, ω)|) :=
        mul_le_mul hνω hξ_int (abs_nonneg _) hMν
      _ = C * aBar * Mν * ∫ b in Icc 0 aBar, |ψ (b, ω)| := by ring
  exact hint_icc.mono_set Ioc_subset_Icc_self

lemma ageImmunityInfectivityFunctional_add_L1 {aBar Mν : ℝ} {μ ν : ℝ → ℝ} {γ : ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (ψ₁ ψ₂ : AgeImmunityL1 aBar) :
    ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ (ψ₁ + ψ₂) (a, w)) =
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ ψ₁ (a, w)) +
        ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ ψ₂ (a, w)) := by
  rw [ageImmunityInfectivityFunctional_congr_ae haBar (Lp.coeFn_add ψ₁ ψ₂)]
  have hT : ∀ ξ ∈ Icc 0 aBar, ∀ b ∈ Icc 0 aBar,
      |ageImmunityPropagator μ γ ξ b| ≤ Real.exp (∫ σ in (0 : ℝ)..aBar, (μ σ + γ)) :=
    fun ξ hξ b hb ↦ abs_ageImmunityPropagator_le_exp_integral haBar hγ hμ_nonneg hμ_int hξ hb
  have hout₁ := intervalIntegrable_outer_infectivity_of_bound haBar (Real.exp_pos _).le hMν
    hμ_int hT hν_meas hν ψ₁
  have hout₂ := intervalIntegrable_outer_infectivity_of_bound haBar (Real.exp_pos _).le hMν
    hμ_int hT hν_meas hν ψ₂
  rw [ageImmunityInfectivityFunctional_def, ageImmunityInfectivityFunctional_def,
    ageImmunityInfectivityFunctional_def, ← intervalIntegral.integral_add hout₁ hout₂]
  have hs_of : ∀ ψ : AgeImmunityL1 aBar, ∀ᵐ ω ∂(volume.restrict (Icc 0 1)),
      IntegrableOn (fun b : ℝ ↦ ψ (b, ω)) (Icc 0 aBar) volume := by
    intro ψ; refine Integrable.prod_left_ae ?_
    rw [Measure.prod_restrict]
    simpa only [IntegrableOn, rectDomain_def, Measure.volume_eq_prod] using
      integrableOn_ageImmunityL1 ψ
  have hboth_ioc := ae_restrict_of_ae_restrict_of_subset (s := uIoc (0 : ℝ) 1)
    (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) ((hs_of ψ₁).and (hs_of ψ₂))
  rw [ae_restrict_iff' measurableSet_uIoc] at hboth_ioc
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hboth_ioc] with ω hω_both hω_mem
  obtain ⟨hψ₁ω, hψ₂ω⟩ := hω_both hω_mem
  have hii₁ : IntervalIntegrable (fun b ↦ ψ₁ (b, ω)) volume 0 aBar := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haBar]
    exact IntegrableOn.mono_set hψ₁ω Ioc_subset_Icc_self
  have hii₂ : IntervalIntegrable (fun b ↦ ψ₂ (b, ω)) volume 0 aBar := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haBar]
    exact IntegrableOn.mono_set hψ₂ω Ioc_subset_Icc_self
  have hmid_cont : ∀ ψ : AgeImmunityL1 aBar,
      IntervalIntegrable (fun b ↦ ψ (b, ω)) volume 0 aBar →
      ContinuousOn (fun ξ ↦ ageImmunityMortalityInv μ γ (fun a w ↦ ψ (a, w)) ξ ω) (Icc 0 aBar) := by
    intro ψ hψii
    have hE_on : ContinuousOn (fun ξ ↦ ageImmunityPropagator μ γ ξ 0) (uIcc 0 aBar) :=
      continuousOn_ageImmunityPropagator_zero hμ_int
    have hE_inv_on : ContinuousOn (fun b ↦ (ageImmunityPropagator μ γ b 0)⁻¹) (uIcc 0 aBar) :=
      hE_on.inv₀ fun b _ ↦ (ageImmunityPropagator_pos μ γ b 0).ne'
    have hprim_on := intervalIntegral.continuousOn_primitive_interval'
      (hψii.continuousOn_mul hE_inv_on) left_mem_uIcc
    have hprod_on : ContinuousOn (fun ξ ↦ ageImmunityPropagator μ γ ξ 0 *
        ∫ b in (0 : ℝ)..ξ, (ageImmunityPropagator μ γ b 0)⁻¹ * ψ (b, ω)) (Icc 0 aBar) := by
      rw [← uIcc_of_le haBar]; exact hE_on.mul hprim_on
    refine hprod_on.congr fun ξ hξ ↦ ?_
    dsimp only; rw [ageImmunityMortalityInv_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun b hb ↦ ?_)
    rw [uIoc_of_le hξ.1] at hb; have hb_icc := Ioc_subset_Icc_self hb
    have hξ0 : IntervalIntegrable μ volume 0 ξ :=
      hμ_int.mono_set (by rw [uIcc_of_le haBar, uIcc_of_le hξ.1]; exact Icc_subset_Icc_right hξ.2)
    have hb0 : IntervalIntegrable μ volume 0 b :=
      hμ_int.mono_set (by
        rw [uIcc_of_le haBar, uIcc_of_le hb_icc.1]
        exact Icc_subset_Icc_right (hb_icc.2.trans hξ.2))
    rw [ageImmunityPropagator_eq_div (μ := μ) (γ := γ) hξ0 hb0]; ring
  have houter_eq : (∫ ξ in (0 : ℝ)..aBar,
        ageImmunityMortalityInv μ γ (fun a w ↦ ψ₁ (a, w) + ψ₂ (a, w)) ξ ω) =
      (∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ (fun a w ↦ ψ₁ (a, w)) ξ ω) +
        (∫ ξ in (0 : ℝ)..aBar, ageImmunityMortalityInv μ γ (fun a w ↦ ψ₂ (a, w)) ξ ω) := by
    rw [← intervalIntegral.integral_add
      ((hmid_cont ψ₁ hii₁).mono (by rw [uIcc_of_le haBar])).intervalIntegrable
      ((hmid_cont ψ₂ hii₂).mono (by rw [uIcc_of_le haBar])).intervalIntegrable]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
    rw [uIoc_of_le haBar] at hξ; have hξ_icc := Ioc_subset_Icc_self hξ
    have hT_on : ContinuousOn (fun b ↦ ageImmunityPropagator μ γ ξ b) (uIcc 0 ξ) :=
      (continuousOn_ageImmunityPropagator_snd haBar hμ_int hξ_icc).mono
        (by rw [uIcc_of_le hξ_icc.1]; exact Icc_subset_Icc_right hξ_icc.2)
    have hsub₁ := hii₁.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le haBar]; exact hξ_icc))
    have hsub₂ := hii₂.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le haBar]; exact hξ_icc))
    simp only [ageImmunityMortalityInv_apply, mul_add]
    exact intervalIntegral.integral_add
      (hsub₁.continuousOn_mul hT_on) (hsub₂.continuousOn_mul hT_on)
  dsimp only [Pi.add_apply]; rw [houter_eq, mul_add]

/-- Bounded linear infectivity functional $k : X \toL[\mathbb{R}] \mathbb{R}$ on
$X = L^1([0, \bar a] \times [0, 1], \mathbb{R})$. -/
noncomputable def ageImmunityInfectivityCLM {aBar Mν : ℝ} {μ ν : ℝ → ℝ} {γ : ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν) :
    AgeImmunityL1 aBar →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ ψ (a, w))
      map_add' := ageImmunityInfectivityFunctional_add_L1 haBar hγ hMν hμ_nonneg hμ_int hν_meas hν
      map_smul' := fun c ψ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [ageImmunityInfectivityFunctional_congr_ae haBar (Lp.coeFn_smul c ψ)]
        exact ageImmunityInfectivityFunctional_const_mul aBar μ γ ν c _ }
    (Real.exp (∫ σ in (0 : ℝ)..aBar, (μ σ + γ)) * aBar * Mν)
    fun ψ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_ageImmunityInfectivityFunctional_le haBar (Real.exp_pos _).le hMν hμ_int
        (fun ξ hξ b hb ↦
          abs_ageImmunityPropagator_le_exp_integral haBar hγ hμ_nonneg hμ_int hξ hb) hν ψ

/-- Evaluation identity for `ageImmunityInfectivityCLM`. -/
@[simp, grind =]
theorem ageImmunityInfectivityCLM_apply {aBar Mν : ℝ} {μ ν : ℝ → ℝ} {γ : ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (ψ : AgeImmunityL1 aBar) :
    ageImmunityInfectivityCLM haBar hγ hMν hμ_nonneg hμ_int hν_meas hν ψ =
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ ψ (a, w)) := by rfl

/-- Operator norm bound $\|k\|_{X^*} \le \exp\left(\int_0^{\bar a} [\mu(\sigma) + \gamma]\,
\mathrm{d}\sigma\right) \bar a M_\nu$. -/
theorem norm_ageImmunityInfectivityCLM_le {aBar Mν : ℝ} {μ ν : ℝ → ℝ} {γ : ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν) :
    ‖ageImmunityInfectivityCLM haBar hγ hMν hμ_nonneg hμ_int hν_meas hν‖ ≤
      Real.exp (∫ σ in (0 : ℝ)..aBar, (μ σ + γ)) * aBar * Mν :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The rank-one range mode $(a, w) \mapsto \beta(w)\bar s(a, w)$ embedded as an element of
`AgeImmunityL1 aBar`. -/
noncomputable def ageImmunityModeL1 {aBar Mβ : ℝ} {β : ℝ → ℝ} {sBar : ℝ → ℝ → ℝ}
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume) :
    AgeImmunityL1 aBar :=
  (memLp_one_iff_integrable.mpr (by
    have hint := integrableOn_beta_mul_sBar hβ_meas hβ hsBar
    rw [IntegrableOn, ← rectMeasure_def] at hint; exact hint)).toLp
    (Function.uncurry (fun a w ↦ β w * sBar a w))

/-- Almost-everywhere equality between `ageImmunityModeL1` and `(a, w) ↦ β w * sBar a w` on
`rectDomain 0 aBar 0 1`. -/
theorem coeFn_ageImmunityModeL1 {aBar Mβ : ℝ} {β : ℝ → ℝ} {sBar : ℝ → ℝ → ℝ}
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume) :
    ageImmunityModeL1 hβ_meas hβ hsBar =ᵐ[rectMeasure 0 aBar 0 1]
      Function.uncurry (fun a w ↦ β w * sBar a w) :=
  MemLp.coeFn_toLp _

/-- Bounded next-generation operator $K = BM^{-1} : X \toL[\mathbb{R}] X$ on
$X = L^1([0, \bar a] \times [0, 1], \mathbb{R})$, given by $\psi \mapsto k(\psi)(\beta \bar s)$. -/
noncomputable def ageImmunityNGOCLM {aBar Mβ Mν : ℝ} {μ β ν : ℝ → ℝ} {γ : ℝ}
    {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume) :
    AgeImmunityL1 aBar →L[ℝ] AgeImmunityL1 aBar :=
  (ageImmunityInfectivityCLM haBar hγ hMν hμ_nonneg hμ_int hν_meas hν).smulRight
    (ageImmunityModeL1 hβ_meas hβ hsBar)

/-- Definitional expansion of `ageImmunityNGOCLM` as a rank-one `ContinuousLinearMap.smulRight`
operator. -/
theorem ageImmunityNGOCLM_def {aBar Mβ Mν : ℝ} {μ β ν : ℝ → ℝ} {γ : ℝ}
    {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume) :
    ageImmunityNGOCLM haBar hγ hMν hμ_nonneg hμ_int hβ_meas hβ hν_meas hν hsBar =
      (ageImmunityInfectivityCLM haBar hγ hMν hμ_nonneg hμ_int hν_meas hν).smulRight
        (ageImmunityModeL1 hβ_meas hβ hsBar) := by rfl

/-- Evaluation identity `(ageImmunityNGOCLM ... ψ) = k(ψ) • (β sBar)` in
`AgeImmunityL1 aBar`. -/
@[simp, grind =]
theorem ageImmunityNGOCLM_apply {aBar Mβ Mν : ℝ} {μ β ν : ℝ → ℝ} {γ : ℝ}
    {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume)
    (ψ : AgeImmunityL1 aBar) :
    ageImmunityNGOCLM haBar hγ hMν hμ_nonneg hμ_int hβ_meas hβ hν_meas hν hsBar ψ =
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ ψ (a, w)) •
        ageImmunityModeL1 hβ_meas hβ hsBar := by rfl

/-- **Compactness Theorem (Section 5.3, lines 589–617)**: when $\beta, \nu \in L^\infty([0, 1])$,
$\mu \in L^1_+([0, \bar a])$, $\gamma \ge 0$, and $\bar s \in L^1([0, \bar a] \times [0, 1])$,
the next-generation operator $BM^{-1} : X \toL[\mathbb{R}] X$ is a compact operator. -/
theorem isCompactOperator_ageImmunityNGOCLM {aBar Mβ Mν : ℝ} {μ β ν : ℝ → ℝ} {γ : ℝ}
    {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume) :
    IsCompactOperator
      (ageImmunityNGOCLM haBar hγ hMν hμ_nonneg hμ_int hβ_meas hβ hν_meas hν hsBar) :=
  (isCompactOperator_of_locallyCompactSpace_dom
    (ageImmunityInfectivityCLM haBar hγ hMν hμ_nonneg hμ_int hν_meas hν)).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ageImmunityModeL1 hβ_meas hβ hsBar))

end Compactness


end Papers.arxiv_2109_03206

end
