/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín A. Itzá-Ortiz, Raúl
   Villafuerte-Segura, Eduardo Alvarado-Santos, "Delay-dependent and delay-independent stability
   of Cournot duopoly model with tax evasion and time-delay", arXiv:2103.02719 (v1),
   https://arxiv.org/abs/2103.02719, DOI: https://doi.org/10.1016/j.cnsns.2020.105274. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayDifferential.HopfBifurcation
public import PaperLib.Analysis.ODE.DelayStability
public import Papers.arxiv_2103_02719.GeneralStability
public import Papers.arxiv_2103_02719.MarginalCostRegimes
public import Papers.arxiv_2103_02719.Model

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Analytic Hopf Bifurcation for the Delayed Cournot Duopoly

This module formalizes the nonlinear Hopf bifurcation clauses of Proposition `\ref{theorem_gral}`
(Section 3) and Theorem `\ref{Corollary_DelayDep}` Part 1 (Section 3.1) of Itzá-Ortiz,
Villafuerte-Segura, and Alvarado-Santos (`arXiv:2103.02719v1`) under standard Lean axioms:

1. **Characteristic matrix identification and local real-analyticity**:
   `Papers.«arxiv-2103.02719».det_discreteDelayCharMat_eq_delayCharQuasipoly` identifies
   `ODE.discreteDelayCharMat` with `ODE.delayCharQuasipoly` in dimension $4$, and
   `Papers.«arxiv-2103.02719».analyticAt_delayRHS_of_analyticAt` establishes local real-analyticity
   of the delayed Cournot gradient vector field `(x, x_τ) ↦ D.delayRHS p' F' c₁' c₂' x x_τ`.
2. **General nonlinear Hopf bifurcation (`\ref{theorem_gral}`)**:
   `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_of_delayRHS` and
   `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_duopoly` translate the equilibrium to the
   origin, verify simple imaginary root, Cooke–van den Driessche transversality, and integer
   harmonic non-resonance, and invoke `ODE.exists_hopf_periodic_branch_discreteDelay` to obtain a
   branch of non-constant $(2\pi/\omega)$-periodic $C^1$ solutions bifurcating from $(x^*, \tau_0)$.
3. **Assumption B delay-dependent regime (`\ref{Corollary_DelayDep}`, Part 1) and witness**:
   `Papers.«arxiv-2103.02719».analyticAt_delayRHS_assumptionB`,
   `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_assumptionB_regime1`,
   `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_assumptionB_of_largest_root`, and the
   unconditional parameter witness
   `Papers.«arxiv-2103.02719».hopf_periodic_branch_assumptionB_witness`.

## Main declarations

* `Papers.«arxiv-2103.02719».det_discreteDelayCharMat_eq_delayCharQuasipoly`
* `Papers.«arxiv-2103.02719».analyticAt_delayRHS_of_analyticAt`
* `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_of_delayRHS`
* `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_duopoly`
* `Papers.«arxiv-2103.02719».analyticAt_delayRHS_assumptionB`
* `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_assumptionB_regime1`
* `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_assumptionB_of_largest_root`
* `Papers.«arxiv-2103.02719».hopf_periodic_branch_assumptionB_witness`

## Source correspondence

- Source file: `arXivCNSNS.tex`:
  - Proposition `\ref{theorem_gral}` (lines 550–560):
    `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_of_delayRHS`,
    `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_duopoly`.
  - Theorem `\ref{Corollary_DelayDep}` Part 1 (lines 723–729):
    `Papers.«arxiv-2103.02719».analyticAt_delayRHS_assumptionB`,
    `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_assumptionB_regime1`,
    `Papers.«arxiv-2103.02719».exists_hopf_periodic_branch_assumptionB_of_largest_root`.
-/

public section

namespace Papers.arxiv_2103_02719

open Complex Matrix ODE Real

/-! ### 1. Characteristic Matrix Identification and Local Real-Analyticity -/

/-- In dimension $4$, the determinant of `ODE.discreteDelayCharMat A B τ z` coincides with
`ODE.delayCharQuasipoly A B τ z`. -/
theorem det_discreteDelayCharMat_eq_delayCharQuasipoly
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (τ : ℝ) (z : ℂ) :
    (ODE.discreteDelayCharMat A B τ z).det = ODE.delayCharQuasipoly A B τ z := by
  have hm : ODE.discreteDelayCharMat A B τ z = -(ODE.delayCharMatrix A B τ z) := by
    ext i j
    simp only [ODE.discreteDelayCharMat_def, ODE.delayCharMatrix_def, Matrix.neg_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
      Complex.coe_algebraMap, smul_eq_mul]
    ring
  rw [hm, Matrix.det_neg, ODE.delayCharQuasipoly_def, Fintype.card_fin]
  norm_num

/-- Local real-analyticity of the two-argument delayed Cournot gradient vector field
`(x, x_τ) ↦ D.delayRHS p' F' c₁' c₂' x x_τ` at a diagonal point `(x, x)`. -/
theorem analyticAt_delayRHS_of_analyticAt
    (D : Duopoly) (p' F' c₁' c₂' : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hp₀ : AnalyticAt ℝ D.invDemand (x 0 + x 1))
    (hp₁ : AnalyticAt ℝ p' (x 0 + x 1))
    (hF₁ : AnalyticAt ℝ F' (x 0 * D.invDemand (x 0 + x 1) - x 2))
    (hF₂ : AnalyticAt ℝ F' (x 1 * D.invDemand (x 0 + x 1) - x 3))
    (hc₁ : AnalyticAt ℝ c₁' (x 0))
    (hc₂ : AnalyticAt ℝ c₂' (x 1)) :
    AnalyticAt ℝ
      (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2) (x, x) := by
  let P₁ := ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)
  let P₂ := ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)
  let pr : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have hx₀ : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.1 0) (x, x) :=
    ((pr 0).comp P₁).analyticAt (x, x)
  have hx₁ : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.1 1) (x, x) :=
    ((pr 1).comp P₁).analyticAt (x, x)
  have hz₁ : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.1 2) (x, x) :=
    ((pr 2).comp P₁).analyticAt (x, x)
  have hz₂ : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.1 3) (x, x) :=
    ((pr 3).comp P₁).analyticAt (x, x)
  have hxτ₀ : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.2 0) (x, x) :=
    ((pr 0).comp P₂).analyticAt (x, x)
  have hy₁ : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.1 0 + v.1 1) (x, x) :=
    hx₀.add hx₁
  have hy₂ : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.2 0 + v.1 1) (x, x) :=
    hxτ₀.add hx₁
  have hp_inst := hp₀.comp_of_eq hy₁ rfl
  have hp'_inst := hp₁.comp_of_eq hy₁ rfl
  have hp_del := hp₀.comp_of_eq hy₂ rfl
  have hp'_del := hp₁.comp_of_eq hy₂ rfl
  have hF₁_comp := hF₁.comp_of_eq ((hx₀.mul hp_inst).sub hz₁) rfl
  have hF₂_comp := hF₂.comp_of_eq ((hx₁.mul hp_del).sub hz₂) rfl
  have hc₁_comp := hc₁.comp_of_eq hx₀ rfl
  have hc₂_comp := hc₂.comp_of_eq hx₁ rfl
  have hm₁ := (analyticAt_const (v := 1 - D.auditProb₁ * D.taxRate)).sub
    ((analyticAt_const (v := D.auditProb₁)).mul hF₁_comp)
  have hm₂ := (analyticAt_const (v := 1 - D.auditProb₂ * D.taxRate)).sub
    ((analyticAt_const (v := D.auditProb₂)).mul hF₂_comp)
  have h0 : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      D.delayRHS p' F' c₁' c₂' v.1 v.2 0) (x, x) := by
    simp only [Duopoly.delayRHS_zero, Duopoly.grad₁X_def]
    exact (analyticAt_const (v := D.speed₁)).mul
      ((hm₁.mul (hp_inst.add (hx₀.mul hp'_inst))).sub hc₁_comp)
  have h1 : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      D.delayRHS p' F' c₁' c₂' v.1 v.2 1) (x, x) := by
    simp only [Duopoly.delayRHS_one, Duopoly.grad₂X_def]
    exact (analyticAt_const (v := D.speed₂)).mul
      ((hm₂.mul (hp_del.add (hx₁.mul hp'_del))).sub hc₂_comp)
  have h2 : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      D.delayRHS p' F' c₁' c₂' v.1 v.2 2) (x, x) := by
    simp only [Duopoly.delayRHS_two, Duopoly.grad₁Z_def]
    exact (analyticAt_const (v := D.speed₃)).mul
      ((analyticAt_const (v := -(1 - D.auditProb₁) * D.taxRate)).add
        ((analyticAt_const (v := D.auditProb₁)).mul hF₁_comp))
  have h3 : AnalyticAt ℝ (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      D.delayRHS p' F' c₁' c₂' v.1 v.2 3) (x, x) := by
    simp only [Duopoly.delayRHS_three, Duopoly.grad₂Z_def]
    exact (analyticAt_const (v := D.speed₄)).mul
      ((analyticAt_const (v := -(1 - D.auditProb₂) * D.taxRate)).add
        ((analyticAt_const (v := D.auditProb₂)).mul hF₂_comp))
  refine AnalyticAt.pi fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### 2. Nonlinear Hopf Bifurcation for General Delayed Cournot Systems -/

/-- **Nonlinear Hopf bifurcation clause of Proposition `\ref{theorem_gral}`**: given an equilibrium
$x^*$ where the delayed Cournot vector field is real-analytic with Fréchet linearization
$(A, B)$, zero-delay Hurwitz stability holds, the characteristic quasi-polynomial agrees with
`cournotQuasipoly`, $\omega_0 > 0$ is a root of $P(\omega_0) = 0$ with $Q(\omega_0) \ne 0$,
transversality $\frac{d}{du}(\Phi(\sqrt{u})^2 + \Theta(\sqrt{u})^2 - Q(\sqrt{u}))|_{u=\omega_0^2}
> 0$ holds, and non-resonance $P(n\omega_0) \ne 0$ holds for all integers $n \ge 2$, there exists
a critical delay $\tau_0 \in (0, 2\pi/\omega_0)$ and a branch of genuine non-constant
$(2\pi/\omega)$-periodic $C^1$ solutions bifurcating from $(x^*, \tau_0)$. -/
theorem exists_hopf_periodic_branch_of_delayRHS
    (D : Duopoly) (p' F' c₁' c₂' : ℝ → ℝ) (x₀ : Fin 4 → ℝ)
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (α₀ α₁ β₀ β₁ a b c d ω₀ : ℝ)
    (heq : D.IsEquilibrium p' F' c₁' c₂' x₀)
    (han : AnalyticAt ℝ
      (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2) (x₀, x₀))
    (hderiv : HasFDerivAt
      (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2)
      ((Duopoly.mulVecCLM A).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) +
        (Duopoly.mulVecCLM B).comp (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)))
      (x₀, x₀))
    (h0 : (A + B).IsHurwitzStable)
    (hq : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly A B τ z = cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z)
    (hω : 0 < ω₀)
    (hP : cournotPoly α₀ α₁ β₀ β₁ a b c d ω₀ = 0)
    (hQ : cournotQ a b c d ω₀ ≠ 0)
    (htrans : 0 < deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) (ω₀ ^ 2))
    (hnonres : ∀ n : ℕ, 2 ≤ n → cournotPoly α₀ α₁ β₀ β₁ a b c d ((n : ℝ) * ω₀) ≠ 0) :
    ∃ τ₀ ∈ Set.Ioo 0 (2 * Real.pi / ω₀),
      ODE.delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
      ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (y : ℝ → Fin 4 → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic y (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, y t₁ ≠ y t₂) ∧
          (∀ t : ℝ, ‖y t - x₀‖ ≤ C * ε) ∧
          (∀ t : ℝ, HasDerivAt y (D.delayRHS p' F' c₁' c₂' (y t) (y (t - τ))) t) := by
  let G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    fun v ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2
  let N : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    fun p ↦ G (x₀ + p.1, x₀ + p.2) - A *ᵥ p.1 - B *ᵥ p.2
  have hN_zero : N (0, 0) = 0 := by
    simp only [N, G, add_zero, Matrix.mulVec_zero, sub_zero]
    exact (D.isEquilibrium_iff p' F' c₁' c₂' x₀).mp heq
  have hG_shift_an : AnalyticAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ G (x₀ + p.1, x₀ + p.2)) (0, 0) := by
    have hshift : AnalyticAt ℝ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ (x₀, x₀) + p) (0, 0) :=
      analyticAt_const.add analyticAt_id
    exact han.comp_of_eq hshift (add_zero (x₀, x₀))
  have hN_an : AnalyticAt ℝ N (0, 0) := by
    have hA_an : AnalyticAt ℝ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ A *ᵥ p.1) (0, 0) :=
      ((Duopoly.mulVecCLM A).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).analyticAt
        (0, 0)
    have hB_an : AnalyticAt ℝ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ B *ᵥ p.2) (0, 0) :=
      ((Duopoly.mulVecCLM B).comp (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).analyticAt
        (0, 0)
    exact (hG_shift_an.sub hA_an).sub hB_an
  have hN_deriv : fderiv ℝ N (0, 0) = 0 := by
    let L : (Fin 4 → ℝ) × (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      (Duopoly.mulVecCLM A).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) +
        (Duopoly.mulVecCLM B).comp (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))
    have hshift : HasFDerivAt (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ (x₀ + p.1, x₀ + p.2))
        (ContinuousLinearMap.id ℝ ((Fin 4 → ℝ) × (Fin 4 → ℝ))) (0, 0) := by
      have h1 : HasFDerivAt (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ x₀ + p.1)
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) (0, 0) := by
        simpa only [zero_add, ContinuousLinearMap.coe_fst'] using
          (hasFDerivAt_const x₀ (0, 0)).fun_add
            (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)).hasFDerivAt
      have h2 : HasFDerivAt (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ x₀ + p.2)
          (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) (0, 0) := by
        simpa only [zero_add, ContinuousLinearMap.coe_snd'] using
          (hasFDerivAt_const x₀ (0, 0)).fun_add
            (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)).hasFDerivAt
      have h12 := h1.prodMk h2
      convert h12 using 1
      ext p <;> rfl
    have hderiv' : HasFDerivAt G L (x₀ + (0 : Fin 4 → ℝ), x₀ + (0 : Fin 4 → ℝ)) := by
      simpa only [add_zero] using hderiv
    have hG_shift : HasFDerivAt
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ G (x₀ + p.1, x₀ + p.2)) L (0, 0) := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
        hderiv'.comp (0, 0) hshift
    have hN_eq : N = fun p ↦ G (x₀ + p.1, x₀ + p.2) - L p := by
      ext p i
      simp only [N, L, Pi.sub_apply, Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Duopoly.mulVecCLM_apply]
      ring
    have hN_fderiv : HasFDerivAt N (0 : (Fin 4 → ℝ) × (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (0, 0) := by
      rw [hN_eq]
      simpa only [sub_self] using hG_shift.fun_sub (L.hasFDerivAt (x := (0, 0)))
    exact hN_fderiv.fderiv
  have h0_st : ODE.IsDelayAsympStable A B 0 := (ODE.isDelayAsympStable_zero_iff A B).mpr h0
  have hq0_ne : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d 0 (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    rw [← hq 0 (Complex.I * (ω₀ : ℂ))]
    intro hz
    have hre := h0_st (Complex.I * (ω₀ : ℂ)) hz
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, lt_self_iff_false] at hre
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, _, _, hq_τ₀⟩ :=
    exists_delay_of_cournotPoly_eq_zero hω hP hQ hq0_ne
  have hchar_τ₀ : ODE.delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
    rwa [hq]
  have hroot : (ODE.discreteDelayCharMat A B τ₀ (Complex.I * (ω₀ : ℂ))).det = 0 := by
    rw [det_discreteDelayCharMat_eq_delayCharQuasipoly, hchar_τ₀]
  obtain ⟨hdz_ne, hcross_pos⟩ :=
    re_neg_div_cournotQuasipoly_pos_of_deriv_reducedPoly_pos hω hQ hq_τ₀ htrans
  have hdz_eq : deriv (fun z ↦ (ODE.discreteDelayCharMat A B τ₀ z).det) (Complex.I * (ω₀ : ℂ)) =
      (2 * (Complex.I * (ω₀ : ℂ)) - (α₁ : ℂ)) *
          ((Complex.I * (ω₀ : ℂ)) ^ 2 - (β₁ : ℂ) * (Complex.I * (ω₀ : ℂ)) + (β₀ : ℂ)) +
        ((Complex.I * (ω₀ : ℂ)) ^ 2 - (α₁ : ℂ) * (Complex.I * (ω₀ : ℂ)) + (α₀ : ℂ)) *
          (2 * (Complex.I * (ω₀ : ℂ)) - (β₁ : ℂ)) -
        (Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) * (-(τ₀ : ℂ)) *
            ((a : ℂ) * (Complex.I * (ω₀ : ℂ)) - (b : ℂ)) *
            ((c : ℂ) * (Complex.I * (ω₀ : ℂ)) - (d : ℂ)) +
          Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) * (a : ℂ) *
            ((c : ℂ) * (Complex.I * (ω₀ : ℂ)) - (d : ℂ)) +
          Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) *
            ((a : ℂ) * (Complex.I * (ω₀ : ℂ)) - (b : ℂ)) * (c : ℂ)) := by
    have hfn : (fun z ↦ (ODE.discreteDelayCharMat A B τ₀ z).det) =
        cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ₀ :=
      funext fun z ↦ (det_discreteDelayCharMat_eq_delayCharQuasipoly A B τ₀ z).trans (hq τ₀ z)
    rw [hfn]
    exact (hasDerivAt_cournotQuasipoly_z α₀ α₁ β₀ β₁ a b c d τ₀ (Complex.I * (ω₀ : ℂ))).deriv
  have hdτ_eq : deriv (fun τ ↦ (ODE.discreteDelayCharMat A B τ (Complex.I * (ω₀ : ℂ))).det) τ₀ =
      (Complex.I * (ω₀ : ℂ)) * Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) *
        ((a : ℂ) * (Complex.I * (ω₀ : ℂ)) - (b : ℂ)) *
        ((c : ℂ) * (Complex.I * (ω₀ : ℂ)) - (d : ℂ)) := by
    have hfn : (fun τ : ℝ ↦ (ODE.discreteDelayCharMat A B τ (Complex.I * (ω₀ : ℂ))).det) =
        fun τ : ℝ ↦ cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ (Complex.I * (ω₀ : ℂ)) :=
      funext fun τ ↦ (det_discreteDelayCharMat_eq_delayCharQuasipoly A B τ _).trans (hq τ _)
    rw [hfn]
    exact (hasDerivAt_cournotQuasipoly_tau α₀ α₁ β₀ β₁ a b c d τ₀ (Complex.I * (ω₀ : ℂ))).deriv
  have hsimple :
      deriv (fun z ↦ (ODE.discreteDelayCharMat A B τ₀ z).det) (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    rw [hdz_eq]
    exact hdz_ne
  have htrans' :
      (-(deriv (fun τ ↦ (ODE.discreteDelayCharMat A B τ (Complex.I * (ω₀ : ℂ))).det) τ₀) /
        deriv (fun z ↦ (ODE.discreteDelayCharMat A B τ₀ z).det) (Complex.I * (ω₀ : ℂ))).re ≠ 0 := by
    rw [hdτ_eq, hdz_eq, neg_div]
    exact hcross_pos.ne'
  have hnonres' : ∀ n : ℕ, n ≠ 1 →
      (ODE.discreteDelayCharMat A B τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0 := by
    intro n hn1
    rw [det_discreteDelayCharMat_eq_delayCharQuasipoly]
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa only [Nat.cast_zero, Complex.ofReal_zero, zero_mul, mul_zero] using
        ODE.isDelayAsympStable_zero_eval_zero_ne_zero h0_st τ₀
    · have hn2 : 2 ≤ n := by omega
      have harg : Complex.I * ((n : ℝ) * ω₀ : ℂ) = Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [harg, hq]
      intro hz
      exact hnonres n hn2 (cournotPoly_eq_zero_of_quasipoly_mul_I_eq_zero hz)
  obtain ⟨ε₀, hε₀, C, hC, hbranch⟩ :=
    ODE.exists_hopf_periodic_branch_discreteDelay A B hω N hN_an hN_zero hN_deriv
      hroot hsimple htrans' hnonres'
  refine ⟨τ₀, ⟨hτ₀_pos, hτ₀_lt⟩, hchar_τ₀, ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨τ, ω, x, hω_pos, hτ_bd, hω_bd, hper, hnc, hx_bd, hx_deriv⟩ := hbranch ε hε
  let y : ℝ → Fin 4 → ℝ := fun t ↦ x₀ + x t
  refine ⟨τ, ω, y, hω_pos, hτ_bd, hω_bd, fun t ↦ ?_, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp [y]
    rw [hper t]
  · obtain ⟨t₁, t₂, ht12⟩ := hnc
    exact ⟨t₁, t₂, fun h ↦ ht12 (add_left_cancel h)⟩
  · dsimp [y]
    rw [add_sub_cancel_left]
    exact hx_bd t
  · refine ((hasDerivAt_const t x₀).add (hx_deriv t)).congr_deriv ?_
    dsimp [N, G, y]
    abel

/-- Direct `Duopoly` specialization of `exists_hopf_periodic_branch_of_delayRHS` for Proposition
`\ref{theorem_gral}`, deriving Fréchet differentiability via `Duopoly.hasFDerivAt_delayRHS`,
quasi-polynomial factorization via `Duopoly.delayCharQuasipoly_duopoly_eq`, and real-analyticity
via `analyticAt_delayRHS_of_analyticAt`. -/
theorem exists_hopf_periodic_branch_duopoly
    (D : Duopoly) (p' F' c₁' c₂' : ℝ → ℝ) (x₀ : Fin 4 → ℝ)
    (p₂ F₁'' F₂'' c₁'' c₂'' ω₀ : ℝ)
    (heq : D.IsEquilibrium p' F' c₁' c₂' x₀)
    (han_p : AnalyticAt ℝ D.invDemand (x₀ 0 + x₀ 1))
    (han_p' : AnalyticAt ℝ p' (x₀ 0 + x₀ 1))
    (han_F₁ : AnalyticAt ℝ F' (x₀ 0 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 2))
    (han_F₂ : AnalyticAt ℝ F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3))
    (han_c₁ : AnalyticAt ℝ c₁' (x₀ 0))
    (han_c₂ : AnalyticAt ℝ c₂' (x₀ 1))
    (hp₀ : HasDerivAt D.invDemand (p' (x₀ 0 + x₀ 1)) (x₀ 0 + x₀ 1))
    (hp₁ : HasDerivAt p' p₂ (x₀ 0 + x₀ 1))
    (hF₁ : HasDerivAt F' F₁'' (x₀ 0 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 2))
    (hF₂ : HasDerivAt F' F₂'' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3))
    (hc₁ : HasDerivAt c₁' c₁'' (x₀ 0))
    (hc₂ : HasDerivAt c₂' c₂'' (x₀ 1))
    (h0 :
      let A := D.linMatA (x₀ 0) (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 0 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 2)) F₁''
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂'' c₁'' c₂''
      let B := D.linMatB (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂''
      (A + B).IsHurwitzStable)
    (hω : 0 < ω₀)
    (hP :
      let A := D.linMatA (x₀ 0) (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 0 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 2)) F₁''
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂'' c₁'' c₂''
      let B := D.linMatB (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂''
      cournotPoly (A 0 0 * A 2 2 - A 0 2 * A 2 0) (A 0 0 + A 2 2)
        (A 1 1 * A 3 3 - A 1 3 * A 3 1) (A 1 1 + A 3 3)
        (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
        (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ω₀ = 0)
    (hQ :
      let A := D.linMatA (x₀ 0) (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 0 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 2)) F₁''
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂'' c₁'' c₂''
      let B := D.linMatB (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂''
      cournotQ (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
        (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ω₀ ≠ 0)
    (htrans :
      let A := D.linMatA (x₀ 0) (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 0 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 2)) F₁''
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂'' c₁'' c₂''
      let B := D.linMatB (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂''
      0 < deriv (cournotReducedPoly (A 0 0 * A 2 2 - A 0 2 * A 2 0) (A 0 0 + A 2 2)
        (A 1 1 * A 3 3 - A 1 3 * A 3 1) (A 1 1 + A 3 3)
        (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
        (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3)) (ω₀ ^ 2))
    (hnonres :
      let A := D.linMatA (x₀ 0) (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 0 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 2)) F₁''
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂'' c₁'' c₂''
      let B := D.linMatB (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
        (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂''
      ∀ n : ℕ, 2 ≤ n →
        cournotPoly (A 0 0 * A 2 2 - A 0 2 * A 2 0) (A 0 0 + A 2 2)
          (A 1 1 * A 3 3 - A 1 3 * A 3 1) (A 1 1 + A 3 3)
          (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
          (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ((n : ℝ) * ω₀) ≠ 0) :
    let A := D.linMatA (x₀ 0) (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
      (F' (x₀ 0 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 2)) F₁''
      (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂'' c₁'' c₂''
    let B := D.linMatB (x₀ 1) (D.invDemand (x₀ 0 + x₀ 1)) (p' (x₀ 0 + x₀ 1)) p₂
      (F' (x₀ 1 * D.invDemand (x₀ 0 + x₀ 1) - x₀ 3)) F₂''
    ∃ τ₀ ∈ Set.Ioo 0 (2 * Real.pi / ω₀),
      ODE.delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
      ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (y : ℝ → Fin 4 → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic y (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, y t₁ ≠ y t₂) ∧
          (∀ t : ℝ, ‖y t - x₀‖ ≤ C * ε) ∧
          (∀ t : ℝ, HasDerivAt y (D.delayRHS p' F' c₁' c₂' (y t) (y (t - τ))) t) := by
  dsimp only
  let p₀ := D.invDemand (x₀ 0 + x₀ 1)
  let p₁ := p' (x₀ 0 + x₀ 1)
  let F₁' := F' (x₀ 0 * p₀ - x₀ 2)
  let F₂' := F' (x₀ 1 * p₀ - x₀ 3)
  let A := D.linMatA (x₀ 0) (x₀ 1) p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
  let B := D.linMatB (x₀ 1) p₀ p₁ p₂ F₂' F₂''
  exact exists_hopf_periodic_branch_of_delayRHS D p' F' c₁' c₂' x₀ A B
    (A 0 0 * A 2 2 - A 0 2 * A 2 0) (A 0 0 + A 2 2)
    (A 1 1 * A 3 3 - A 1 3 * A 3 1) (A 1 1 + A 3 3)
    (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
    (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ω₀
    heq
    (analyticAt_delayRHS_of_analyticAt D p' F' c₁' c₂' x₀ han_p han_p' han_F₁ han_F₂ han_c₁ han_c₂)
    (D.hasFDerivAt_delayRHS hp₀ hp₁ hF₁ hF₂ hc₁ hc₂)
    h0
    (D.delayCharQuasipoly_duopoly_eq (x₀ 0) (x₀ 1) p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'')
    hω hP hQ htrans hnonres

/-! ### 3. Nonlinear Hopf Bifurcation under Assumption B (`Corollary_DelayDep` Part 1) -/

/-- Local real-analyticity of the Assumption B delayed Cournot gradient vector field at its
equilibrium `Duopoly.assumptionBEq c₁ μ s σ q₁ q₂`. -/
theorem analyticAt_delayRHS_assumptionB {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc₁ : c₁ ≠ 0) (hμ : 1 + μ ≠ 0) (hσ : 1 - σ ≠ 0) :
    AnalyticAt ℝ
      (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        (Duopoly.assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).delayRHS
          (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ μ * c₁) v.1 v.2)
      (Duopoly.assumptionBEq c₁ μ s σ q₁ q₂, Duopoly.assumptionBEq c₁ μ s σ q₁ q₂) := by
  set D := Duopoly.assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
  set x := Duopoly.assumptionBEq c₁ μ s σ q₁ q₂
  have hy_eq : x 0 + x 1 = (1 - σ) / (c₁ * (1 + μ)) := by
    simp only [x, Duopoly.assumptionBEq_zero, Duopoly.assumptionBEq_one]
    field_simp [hc₁, hμ]
    ring
  have hy_ne : x 0 + x 1 ≠ 0 := by
    rw [hy_eq]
    exact div_ne_zero hσ (mul_ne_zero hc₁ hμ)
  have hp₀ : AnalyticAt ℝ D.invDemand (x 0 + x 1) := by
    have hfn : D.invDemand = fun y : ℝ ↦ y⁻¹ := by
      ext y
      simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_invDemand]
    rw [hfn]
    exact analyticAt_id.inv hy_ne
  have hp₁ : AnalyticAt ℝ (fun y : ℝ ↦ -(y ^ 2)⁻¹) (x 0 + x 1) :=
    ((analyticAt_id.pow 2).inv (pow_ne_zero 2 hy_ne)).neg
  have hF₁ : AnalyticAt ℝ (fun u : ℝ ↦ s * σ * u) (x 0 * D.invDemand (x 0 + x 1) - x 2) :=
    (analyticAt_const (v := s * σ)).mul analyticAt_id
  have hF₂ : AnalyticAt ℝ (fun u : ℝ ↦ s * σ * u) (x 1 * D.invDemand (x 0 + x 1) - x 3) :=
    (analyticAt_const (v := s * σ)).mul analyticAt_id
  exact analyticAt_delayRHS_of_analyticAt D (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u)
    (fun _ ↦ c₁) (fun _ ↦ μ * c₁) x hp₀ hp₁ hF₁ hF₂ analyticAt_const analyticAt_const

private lemma cournotQ_regime_pos {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ ω : ℝ}
    (hc₁ : 0 < c₁) (hμ : 0 < μ) (hs : 0 < s) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hω : ω ≠ 0) :
    0 < cournotQ (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
      (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω := by
  rw [cournotQ_def]
  have hσ_sub : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.ne'
  have hσ_sub' : -1 + σ ≠ 0 := by intro h; apply hσ_sub; linarith
  have hμ_add : 0 < μ + 1 := by linarith
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  rcases eq_or_ne μ 1 with rfl | hμ1
  · have ha_pos : 0 < regimeA c₁ 1 s σ q₁ k₁ := by
      rw [regimeA_def]
      have hnum : 0 < k₁ * ((1 * q₁ * s - 1 ^ 2 + 1) * σ + 1 ^ 2 - 1) * c₁ ^ 2 := by
        have hid : k₁ * ((1 * q₁ * s - 1 ^ 2 + 1) * σ + 1 ^ 2 - 1) * c₁ ^ 2 =
            k₁ * q₁ * s * σ * c₁ ^ 2 := by ring
        rw [hid]
        positivity
      exact div_pos hnum (sq_pos_of_ne_zero hσ_sub')
    have hc_pos : 0 < regimeC c₁ 1 s σ q₂ k₂ := by
      rw [regimeC_def]
      have hnum : 0 < k₂ * ((1 * q₂ * s + 1 ^ 2 - 1) * σ - 1 ^ 2 + 1) * c₁ ^ 2 := by
        have hid : k₂ * ((1 * q₂ * s + 1 ^ 2 - 1) * σ - 1 ^ 2 + 1) * c₁ ^ 2 =
            k₂ * q₂ * s * σ * c₁ ^ 2 := by ring
        rw [hid]
        positivity
      exact div_pos hnum (sq_pos_of_ne_zero hσ_sub')
    positivity
  · have hb_ne : regimeB c₁ μ s σ q₁ k₁ k₃ ≠ 0 := by
      rw [regimeB_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hμ1)) hμ_add.ne')
        hσ_sub'
    have hd_ne : regimeD c₁ μ s σ q₂ k₂ k₄ ≠ 0 := by
      rw [regimeD_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hμ1)) hμ_add.ne')
        hσ_sub
    have hb2 : 0 < regimeB c₁ μ s σ q₁ k₁ k₃ ^ 2 := sq_pos_of_ne_zero hb_ne
    have hd2 : 0 < regimeD c₁ μ s σ q₂ k₂ k₄ ^ 2 := sq_pos_of_ne_zero hd_ne
    positivity

/-- **Nonlinear Hopf bifurcation clause of Theorem `\ref{Corollary_DelayDep}` Part 1**: under
Assumption B with $\mu \in (0, 3 - 2\sqrt{2}) \cup (3 + 2\sqrt{2}, \infty)$ and positive model
parameters ($c_1, s, q_1, q_2, k_1, k_2, k_3, k_4 > 0$, $\sigma \in (0, 1)$), any positive crossing
frequency $\omega_0 > 0$ satisfying $P(\omega_0) = 0$, positive reduced-polynomial derivative at
$\omega_0^2$, and non-resonance $P(n\omega_0) \ne 0$ for $n \ge 2$ yields a critical delay
$\tau_0 \in (0, 2\pi/\omega_0)$ and a branch of non-constant $(2\pi/\omega)$-periodic $C^1$
solutions of the nonlinear delayed Cournot gradient system bifurcating from `Duopoly.assumptionBEq`.
-/
theorem exists_hopf_periodic_branch_assumptionB_regime1 {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ ω₀ : ℝ}
    (hc₁ : 0 < c₁)
    (hμ : μ ∈ Set.Ioo 0 (3 - 2 * Real.sqrt 2) ∪ Set.Ioi (3 + 2 * Real.sqrt 2))
    (hs : 0 < s) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hω : 0 < ω₀)
    (hP : cournotPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
      (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
      (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
      (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω₀ = 0)
    (htrans : 0 < deriv (cournotReducedPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃)
      (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃) (regimeBeta0 c₁ μ s σ q₂ k₂ k₄)
      (regimeBeta1 c₁ μ s σ q₂ k₂ k₄) (regimeA c₁ μ s σ q₁ k₁)
      (regimeB c₁ μ s σ q₁ k₁ k₃) (regimeC c₁ μ s σ q₂ k₂)
      (regimeD c₁ μ s σ q₂ k₂ k₄)) (ω₀ ^ 2))
    (hnonres : ∀ n : ℕ, 2 ≤ n →
      cournotPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
        (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
        (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
        (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ((n : ℝ) * ω₀) ≠ 0) :
    ∃ τ₀ ∈ Set.Ioo 0 (2 * Real.pi / ω₀),
      ODE.delayCharQuasipoly (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
        (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
      ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (y : ℝ → Fin 4 → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic y (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, y t₁ ≠ y t₂) ∧
          (∀ t : ℝ, ‖y t - Duopoly.assumptionBEq c₁ μ s σ q₁ q₂‖ ≤ C * ε) ∧
          (∀ t : ℝ, HasDerivAt y
            ((Duopoly.assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).delayRHS
              (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ μ * c₁)
              (y t) (y (t - τ))) t) := by
  have hμ_pos : 0 < μ := by
    rcases hμ with ⟨h0, _⟩ | hgt
    · exact h0
    · have hgt' : 3 + 2 * Real.sqrt 2 < μ := Set.mem_Ioi.mp hgt
      have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  have hμ_ne : 1 + μ ≠ 0 := by linarith
  have hσ_sub : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.ne'
  have hQ_pos := cournotQ_regime_pos hc₁ hμ_pos hs hσ0 hσ1 hq₁ hq₂ hk₁ hk₂ hk₃ hk₄ hω.ne'
  exact exists_hopf_periodic_branch_of_delayRHS
    (Duopoly.assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
    (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ μ * c₁)
    (Duopoly.assumptionBEq c₁ μ s σ q₁ q₂)
    (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
    (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
    (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
    (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
    (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
    (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω₀
    (Duopoly.isEquilibrium_assumptionBEq hc₁.ne' hμ_ne hσ_sub hs.ne' hq₁.ne' hq₂.ne')
    (analyticAt_delayRHS_assumptionB hc₁.ne' hμ_ne hσ_sub)
    (Duopoly.hasFDerivAt_assumptionB hc₁.ne' hμ_ne hσ_sub hs.ne' hq₁.ne' hq₂.ne')
    (isHurwitzStable_assumptionB_zero_delay hc₁ hμ_pos hs hσ0 hσ1 hq₁ hq₂ hk₁ hk₂ hk₃ hk₄)
    (delayCharQuasipoly_assumptionB_eq hc₁.ne' hμ_ne hσ_sub hq₁.ne' hq₂.ne')
    hω hP hQ_pos.ne' htrans hnonres

/-- Corollary of `exists_hopf_periodic_branch_assumptionB_regime1` when $\omega_0 > 0$ is the
largest positive root of the reduced quartic `cournotReducedPoly` (so no root exceeds
$\omega_0^2$, discharging non-resonance $P(n\omega_0) \ne 0$ for all $n \ge 2$ automatically). -/
theorem exists_hopf_periodic_branch_assumptionB_of_largest_root
    {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ ω₀ : ℝ}
    (hc₁ : 0 < c₁)
    (hμ : μ ∈ Set.Ioo 0 (3 - 2 * Real.sqrt 2) ∪ Set.Ioi (3 + 2 * Real.sqrt 2))
    (hs : 0 < s) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hω : 0 < ω₀)
    (hP : cournotPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
      (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
      (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
      (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω₀ = 0)
    (htrans : 0 < deriv (cournotReducedPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃)
      (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃) (regimeBeta0 c₁ μ s σ q₂ k₂ k₄)
      (regimeBeta1 c₁ μ s σ q₂ k₂ k₄) (regimeA c₁ μ s σ q₁ k₁)
      (regimeB c₁ μ s σ q₁ k₁ k₃) (regimeC c₁ μ s σ q₂ k₂)
      (regimeD c₁ μ s σ q₂ k₂ k₄)) (ω₀ ^ 2))
    (hlargest : ∀ u : ℝ, ω₀ ^ 2 < u →
      cournotReducedPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃)
        (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃) (regimeBeta0 c₁ μ s σ q₂ k₂ k₄)
        (regimeBeta1 c₁ μ s σ q₂ k₂ k₄) (regimeA c₁ μ s σ q₁ k₁)
        (regimeB c₁ μ s σ q₁ k₁ k₃) (regimeC c₁ μ s σ q₂ k₂)
        (regimeD c₁ μ s σ q₂ k₂ k₄) u ≠ 0) :
    ∃ τ₀ ∈ Set.Ioo 0 (2 * Real.pi / ω₀),
      ODE.delayCharQuasipoly (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
        (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
      ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (y : ℝ → Fin 4 → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic y (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, y t₁ ≠ y t₂) ∧
          (∀ t : ℝ, ‖y t - Duopoly.assumptionBEq c₁ μ s σ q₁ q₂‖ ≤ C * ε) ∧
          (∀ t : ℝ, HasDerivAt y
            ((Duopoly.assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).delayRHS
              (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ μ * c₁)
              (y t) (y (t - τ))) t) := by
  have hμ_pos : 0 < μ := by
    rcases hμ with ⟨h0, _⟩ | hgt
    · exact h0
    · have hgt' : 3 + 2 * Real.sqrt 2 < μ := Set.mem_Ioi.mp hgt
      have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  refine exists_hopf_periodic_branch_assumptionB_regime1
    hc₁ hμ hs hσ0 hσ1 hq₁ hq₂ hk₁ hk₂ hk₃ hk₄ hω hP htrans fun n hn ↦ ?_
  have hn_pos : 0 < (n : ℝ) * ω₀ := mul_pos (by exact_mod_cast (by omega : 0 < n)) hω
  have hQ_pos := cournotQ_regime_pos hc₁ hμ_pos hs hσ0 hσ1 hq₁ hq₂ hk₁ hk₂ hk₃ hk₄ hn_pos.ne'
  have hlt : ω₀ ^ 2 < ((n : ℝ) * ω₀) ^ 2 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_sq : (1 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
    calc ω₀ ^ 2 = 1 * ω₀ ^ 2 := (one_mul _).symm
      _ < (n : ℝ) ^ 2 * ω₀ ^ 2 := mul_lt_mul_of_pos_right hn_sq (sq_pos_of_pos hω)
      _ = ((n : ℝ) * ω₀) ^ 2 := by ring
  rw [cournotPoly_eq_Q_mul_reduced]
  exact mul_ne_zero hQ_pos.ne' (hlargest (((n : ℝ) * ω₀) ^ 2) hlt)

/-- Unconditional non-degenerate non-vacuity witness for
`exists_hopf_periodic_branch_assumptionB_of_largest_root` at the Section 4 benchmark parameters with
$\mu = 10$ ($c_1 = 1/10$, $s = 40$, $\sigma = 1/10$, $q_1 = q_2 = 1/2$, $k_1 = k_2 = k_3 = k_4 =
1$). -/
theorem hopf_periodic_branch_assumptionB_witness :
    ∃ (ω₀ τ₀ : ℝ), 0 < ω₀ ∧ τ₀ ∈ Set.Ioo 0 (2 * Real.pi / ω₀) ∧
      ODE.delayCharQuasipoly (Duopoly.linMatAB (1 / 10) 10 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1)
        (Duopoly.linMatBB (1 / 10) 10 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1)
        τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
      ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (y : ℝ → Fin 4 → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic y (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, y t₁ ≠ y t₂) ∧
          (∀ t : ℝ, ‖y t - Duopoly.assumptionBEq (1 / 10) 10 40 (1 / 10) (1 / 2) (1 / 2)‖ ≤
            C * ε) ∧
          (∀ t : ℝ, HasDerivAt y
            ((Duopoly.assumptionB (1 / 10) 10 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1).delayRHS
              (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
              (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ 10 * (1 / 10 : ℝ))
              (y t) (y (t - τ))) t) := by
  let α₀ := regimeAlpha0 (1 / 10) 10 40 (1 / 10) (1 / 2) 1 1
  let α₁ := regimeAlpha1 (1 / 10) 10 40 (1 / 10) (1 / 2) 1 1
  let β₀ := regimeBeta0 (1 / 10) 10 40 (1 / 10) (1 / 2) 1 1
  let β₁ := regimeBeta1 (1 / 10) 10 40 (1 / 10) (1 / 2) 1 1
  let a := regimeA (1 / 10) 10 40 (1 / 10) (1 / 2) 1
  let b := regimeB (1 / 10) 10 40 (1 / 10) (1 / 2) 1 1
  let c := regimeC (1 / 10) 10 40 (1 / 10) (1 / 2) 1
  let d := regimeD (1 / 10) 10 40 (1 / 10) (1 / 2) 1 1
  let G : ℝ → ℝ := cournotReducedPoly α₀ α₁ β₀ β₁ a b c d
  have hG_eq : ∀ u : ℝ, G u =
      u ^ 4 + 6920381 / 164025 * u ^ 3 + 8676697890071 / 47829690000 * u ^ 2 +
        64092494719 / 664301250 * u - 72634001 / 4100625 := fun u ↦ by
    simp only [G, cournotReducedPoly_def, α₀, α₁, β₀, β₁, a, b, c, d,
      regimeAlpha0_def, regimeAlpha1_def, regimeBeta0_def, regimeBeta1_def,
      regimeA_def, regimeB_def, regimeC_def, regimeD_def]
    ring
  have hG0 : G 0 < 0 := by rw [hG_eq]; norm_num
  have hG1 : 0 < G 1 := by rw [hG_eq]; norm_num
  have hG_cont : Continuous G := by
    change Continuous fun u ↦ cournotReducedPoly α₀ α₁ β₀ β₁ a b c d u
    simp only [cournotReducedPoly_def]
    fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_root⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hG_cont.continuousOn ⟨hG0.le, hG1.le⟩
  have hu₀_pos : 0 < u₀ := by
    refine lt_of_le_of_ne hu₀_mem.1 fun h0 ↦ ?_
    have hG0' : G u₀ < 0 := h0 ▸ hG0
    rw [hu₀_root] at hG0'
    exact lt_irrefl (0 : ℝ) hG0'
  let ω₀ : ℝ := Real.sqrt u₀
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr hu₀_pos
  have hω₀_sq : ω₀ ^ 2 = u₀ := Real.sq_sqrt hu₀_pos.le
  have hP : cournotPoly α₀ α₁ β₀ β₁ a b c d ω₀ = 0 := by
    rw [cournotPoly_eq_Q_mul_reduced, hω₀_sq]
    change cournotQ a b c d ω₀ * G u₀ = 0
    rw [hu₀_root, mul_zero]
  have hderiv_pos : ∀ u : ℝ, 0 ≤ u → 0 < deriv G u := fun u hu ↦ by
    rw [(hasDerivAt_cournotReducedPoly α₀ α₁ β₀ β₁ a b c d u).deriv]
    have hid : (2 * (u - α₀) + α₁ ^ 2) * ((u - β₀) ^ 2 + β₁ ^ 2 * u) +
          ((u - α₀) ^ 2 + α₁ ^ 2 * u) * (2 * (u - β₀) + β₁ ^ 2) -
          (c ^ 2 * (a ^ 2 * u + b ^ 2) + (c ^ 2 * u + d ^ 2) * a ^ 2) =
        4 * u ^ 3 + 3 * (6920381 / 164025) * u ^ 2 +
          2 * (8676697890071 / 47829690000) * u + 64092494719 / 664301250 := by
      dsimp [α₀, α₁, β₀, β₁, a, b, c, d, regimeAlpha0_def, regimeAlpha1_def,
        regimeBeta0_def, regimeBeta1_def, regimeA_def, regimeB_def, regimeC_def, regimeD_def]
      ring
    rw [hid]
    positivity
  have hG_mono : StrictMonoOn G (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hG_cont.continuousOn fun u hu ↦
      hderiv_pos u (Set.mem_Ioi.mp ((interior_Ici (a := (0 : ℝ))) ▸ hu)).le
  have hlargest : ∀ u : ℝ, ω₀ ^ 2 < u → G u ≠ 0 := fun u hu ↦ by
    rw [hω₀_sq] at hu
    have hlt : G u₀ < G u := hG_mono hu₀_pos.le (hu₀_pos.le.trans hu.le) hu
    rw [hu₀_root] at hlt
    exact hlt.ne'
  have hμ_mem : (10 : ℝ) ∈ Set.Ioo 0 (3 - 2 * Real.sqrt 2) ∪ Set.Ioi (3 + 2 * Real.sqrt 2) := by
    refine Or.inr ?_
    have hsqrt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    change 3 + 2 * Real.sqrt 2 < 10
    linarith
  obtain ⟨τ₀, hτ₀_mem, hchar, ε₀, hε₀, C, hC, hbranch⟩ :=
    exists_hopf_periodic_branch_assumptionB_of_largest_root
      (c₁ := 1 / 10) (μ := 10) (s := 40) (σ := 1 / 10) (q₁ := 1 / 2) (q₂ := 1 / 2)
      (k₁ := 1) (k₂ := 1) (k₃ := 1) (k₄ := 1) (ω₀ := ω₀)
      (by norm_num) hμ_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hω₀_pos hP
      (hω₀_sq ▸ hderiv_pos u₀ hu₀_pos.le) hlargest
  exact ⟨ω₀, τ₀, hω₀_pos, hτ₀_mem, hchar, ε₀, hε₀, C, hC, hbranch⟩

end Papers.arxiv_2103_02719

end
