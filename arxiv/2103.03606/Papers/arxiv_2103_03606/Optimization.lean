module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03606.ClarkeExpectation
public import Papers.arxiv_2103_03606.DanskinCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Unbiased Gradients and Expectation–Subdifferential Interchange (Theorem 2, `arXiv:2103.03606v1`)

This module formalizes **Theorem 2 / Custom Theorem 2** (`\label{thm:exchange_grad_exp_sm_app}`,
`\label{eq:integrable_condition_opt}`, `\label{eq:exchange_theorem_eq2_proof}`,
`optimization.tex:25-37`, `appendix.tex:507-521`) of Fatras, Séjourné, Courty, and Flamary,
*Unbalanced minibatch Optimal Transport; applications to Domain Adaptation* (`arXiv:2103.03606v1`,
Section 3.3 and Appendix B.2.2), under standard Lean axioms, for **all $\varepsilon \ge 0$** as well
as the entropic $\varepsilon > 0$ singleton corollaries, together with:

1. **Integrability & Lipschitz-envelope transfer lemmas** (`integrable_uotValue_of_bounded`,
   `integrable_unbalancedSinkhornDiv_of_bounded`, `abs_uotValue_comp_sub_le_of_cost_lipschitz`,
   `abs_unbalancedSinkhornDiv_comp_sub_le_of_cost_lipschitz`).
2. **Theorem 2 / Custom Theorem 2 on parameterized random cost matrices** for both
   $h = \mathrm{OT}_\phi^{\tau, \varepsilon}$ and $h = S_\phi^{\tau, \varepsilon}$ across all
   $\varepsilon \ge 0$, stated directly on the canonical `MeasureTheory.aumannIntegral`
   (`isClarkeRegularAt_neg_expected_uotValue_and_clarkeDirDeriv_eq`,
   `clarkeSubdiff_expected_uotValue_eq_aumannIntegral`,
   `clarkeSubdiff_expected_uotValue_eq_singleton_of_eps_pos`,
   `clarkeSubdiff_expected_unbalancedSinkhornDiv_eq_aumannIntegral`,
   `isClarkeRegularAt_and_clarkeSubdiff_expected_unbalancedSinkhornDiv_of_eps_pos`).
3. **Theorem 2 / Custom Theorem 2 instantiated directly on compactly supported random $m$-tuples**
   $X : \Omega \to \mathrm{Fin}\,m \to F$ and $Y : E \to \Omega \to \mathrm{Fin}\,m \to F$ under
   either cost-matrix Lipschitz envelopes (`\label{eq:integrable_condition_opt}`) or sample-level
   integrable Lipschitz envelopes via the Mean Value Theorem on convex compact supports
   (`clarkeSubdiff_expected_minibatchUOT_of_compactSupport`,
   `clarkeSubdiff_expected_minibatchSinkhorn_of_compactSupport`,
   `clarkeSubdiff_expected_minibatchUOT_of_sampleLipschitz`,
   `clarkeSubdiff_expected_minibatchSinkhorn_of_sampleLipschitz`).
4. **Formalization note counterexample** (`customTheorem2_sinkhorn_self_cost_counterexample`)
showing
   that for $h = S_\phi^{\tau, \varepsilon}$ ($\varepsilon > 0$), bounding only the cross-cost
   variation $\|C(X(\omega), Y_{\theta_1}(\omega)) - C(X(\omega), Y_{\theta_2}(\omega))\|$ in
   `\label{eq:integrable_condition_opt}` without controlling the self-cost variation
   $\|C(Y_{\theta_1}(\omega), Y_{\theta_1}(\omega)) - C(Y_{\theta_2}(\omega),
   Y_{\theta_2}(\omega))\|$ fails to keep the pointwise generalized gradient integrable (making
   both `MeasureTheory.aumannIntegral` and `aumannSubdiffIntegral` empty).
5. **Joint non-vacuity witness** (`theorem2_joint_nonvacuity_witness`) instantiating all hypotheses
   of Theorem 2 simultaneously on a non-Dirac probability space for $m = 2$, $\phi =
   \mathrm{klFun}$, $\tau = 1$, squared Euclidean cost, and both $\varepsilon = 0$ and
   $\varepsilon = 1$.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory NormedSpace ProbabilityTheory Real Set
  VariationalAnalysis
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise Pointwise Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Integrability and Lipschitz-Envelope Transfer (`appendix.tex:509-511, 520-521`) -/

section IntegrabilityAndLipschitz

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma uotPlanMassBound_nonneg {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) (hCM : ∀ i j, C i j ≤ M) :
    0 ≤ uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) := by
  obtain ⟨P, hP⟩ := nonempty_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC0
  exact (mem_uotAdmissiblePlanSet_iff.mp (mem_uotOptimalPlanSet_iff.mp hP).1).1.planTotalMass_nonneg
    |>.trans (uotOptimalPlan_totalMass_le hφ hτ hε hcoerc ha hb hC0 hCM hP)

/-- **Custom Theorem 2 (Finiteness / integrability of expected UOT under bounded costs)**
(`appendix.tex:515, 520-521`): on a finite measure space, if $C : \Omega \to \mathrm{Matrix}\;\iota
\;\kappa\;\mathbb{R}$ is AE strongly measurable and $\mu$-a.e. satisfies $0 \le C_{i, j}(\omega) \le
M$, then $\omega \mapsto \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\omega))$ is
$\mu$-integrable. -/
theorem integrable_uotValue_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Ω → Matrix ι κ ℝ} (hC_meas : AEStronglyMeasurable C μ)
    (hC_ae : ∀ᵐ ω ∂μ, (∀ i j, 0 ≤ C ω i j) ∧ (∀ i j, C ω i j ≤ M)) :
    Integrable (fun ω ↦ uotValue φ τ ε a b (C ω)) μ := by
  let clamp : Matrix ι κ ℝ → Matrix ι κ ℝ := fun D i j ↦ max 0 (D i j)
  have hclamp_cont : Continuous clamp :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.max ((continuous_apply j).comp (continuous_apply i))
  have hclamp_nonneg : ∀ D i j, 0 ≤ clamp D i j := fun D i j ↦ le_max_left 0 (D i j)
  have hcomp_cont : Continuous (fun D : Matrix ι κ ℝ ↦ uotValue φ τ ε a b (clamp D)) :=
    continuous_iff_continuousAt.mpr fun D ↦
      (isLocallyLipschitzAt_uotValue hφ hτ hε hcoerc ha hb (hclamp_nonneg D)).continuousAt.comp
        hclamp_cont.continuousAt
  have hmeas_clamp : AEStronglyMeasurable
      (fun ω ↦ uotValue φ τ ε a b (clamp (C ω))) μ :=
    hcomp_cont.comp_aestronglyMeasurable hC_meas
  have hmeas : AEStronglyMeasurable (fun ω ↦ uotValue φ τ ε a b (C ω)) μ :=
    hmeas_clamp.congr (hC_ae.mono fun ω hω ↦
      congrArg (uotValue φ τ ε a b) (Matrix.ext fun i j ↦ max_eq_right (hω.1 i j)))
  refine Integrable.of_bound hmeas
    (uotUpperBound φ τ M (vectorMass a) (vectorMass b))
    (hC_ae.mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_uotValue_le_uotUpperBound hφ hτ hε ha hb hω.1 hω.2

/-- **Custom Theorem 2 (Finiteness / integrability of expected Unbalanced Sinkhorn Divergence under
bounded costs)** (`appendix.tex:515, 520-521`). -/
theorem integrable_unbalancedSinkhornDiv_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C_xy : Ω → Matrix ι κ ℝ} (hC_xy_meas : AEStronglyMeasurable C_xy μ)
    (hC_xy_ae : ∀ᵐ ω ∂μ, (∀ i j, 0 ≤ C_xy ω i j) ∧ (∀ i j, C_xy ω i j ≤ M))
    {C_xx : Ω → Matrix ι ι ℝ} (hC_xx_meas : AEStronglyMeasurable C_xx μ)
    (hC_xx_ae : ∀ᵐ ω ∂μ, (∀ i i', 0 ≤ C_xx ω i i') ∧ (∀ i i', C_xx ω i i' ≤ M))
    {C_yy : Ω → Matrix κ κ ℝ} (hC_yy_meas : AEStronglyMeasurable C_yy μ)
    (hC_yy_ae : ∀ᵐ ω ∂μ, (∀ j j', 0 ≤ C_yy ω j j') ∧ (∀ j j', C_yy ω j j' ≤ M)) :
    Integrable (fun ω ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy ω) (C_xx ω) (C_yy ω)) μ := by
  have h1 := integrable_uotValue_of_bounded hφ hτ hε hcoerc ha hb hC_xy_meas hC_xy_ae
  have h2 := integrable_uotValue_of_bounded hφ hτ hε hcoerc ha ha hC_xx_meas hC_xx_ae
  have h3 := integrable_uotValue_of_bounded hφ hτ hε hcoerc hb hb hC_yy_meas hC_yy_ae
  have h4 : Integrable (fun _ : Ω ↦ (ε / 2) * (vectorMass a - vectorMass b) ^ 2) μ :=
    integrable_const _
  exact (((h1.sub (h2.const_mul (1 / 2))).sub (h3.const_mul (1 / 2))).add h4).congr
    (Eventually.of_forall fun ω ↦ by simp [unbalancedSinkhornDiv_def])

/-- **Custom Theorem 2 (Transfer of the Lipschitz bound `\label{eq:integrable_condition_opt}` from
$C$ to $\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C)$)** (`appendix.tex:509-511, 520`). -/
theorem abs_uotValue_comp_sub_le_of_cost_lipschitz
    {E Ω : Type*} [NormedAddCommGroup E]
    {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Ω → Matrix ι κ ℝ} {U : Set E} {K_U : Ω → ℝ}
    (hC0 : ∀ θ ∈ U, ∀ ω i j, 0 ≤ C θ ω i j)
    (hCM : ∀ θ ∈ U, ∀ ω i j, C θ ω i j ≤ M)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C θ₁ ω - C θ₂ ω‖ ≤ K_U ω * ‖θ₁ - θ₂‖)
    {θ₁ θ₂ : E} (hθ₁ : θ₁ ∈ U) (hθ₂ : θ₂ ∈ U) (ω : Ω) :
    |uotValue φ τ ε a b (C θ₁ ω) - uotValue φ τ ε a b (C θ₂ ω)| ≤
      (uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) * K_U ω) * ‖θ₁ - θ₂‖ := by
  have h1 := abs_uotValue_sub_le_uotPlanMassBound_mul_norm hφ hτ hε hcoerc ha hb
    (hC0 θ₁ hθ₁ ω) (hCM θ₁ hθ₁ ω) (hC0 θ₂ hθ₂ ω) (hCM θ₂ hθ₂ ω)
  have hL_nonneg := uotPlanMassBound_nonneg hφ hτ hε hcoerc ha hb (hC0 θ₁ hθ₁ ω) (hCM θ₁ hθ₁ ω)
  calc |uotValue φ τ ε a b (C θ₁ ω) - uotValue φ τ ε a b (C θ₂ ω)|
      ≤ uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) * ‖C θ₁ ω - C θ₂ ω‖ := h1
    _ ≤ uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) * (K_U ω * ‖θ₁ - θ₂‖) :=
        mul_le_mul_of_nonneg_left (hlip θ₁ hθ₁ θ₂ hθ₂ ω) hL_nonneg
    _ = (uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) * K_U ω) * ‖θ₁ - θ₂‖ := by ring

/-- **Custom Theorem 2 (Transfer of the Lipschitz bound `\label{eq:integrable_condition_opt}` to
$S_\phi^{\tau, \varepsilon}$)** (`appendix.tex:509-511, 520`). -/
theorem abs_unbalancedSinkhornDiv_comp_sub_le_of_cost_lipschitz
    {E Ω : Type*} [NormedAddCommGroup E]
    {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C_xy : E → Ω → Matrix ι κ ℝ} {C_xx : Ω → Matrix ι ι ℝ} {C_yy : E → Ω → Matrix κ κ ℝ}
    {U : Set E} {K_xy K_yy : Ω → ℝ}
    (hC0_xy : ∀ θ ∈ U, ∀ ω i j, 0 ≤ C_xy θ ω i j)
    (hCM_xy : ∀ θ ∈ U, ∀ ω i j, C_xy θ ω i j ≤ M)
    (hlip_xy : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C_xy θ₁ ω - C_xy θ₂ ω‖ ≤ K_xy ω * ‖θ₁ - θ₂‖)
    (hC0_yy : ∀ θ ∈ U, ∀ ω j j', 0 ≤ C_yy θ ω j j')
    (hCM_yy : ∀ θ ∈ U, ∀ ω j j', C_yy θ ω j j' ≤ M)
    (hlip_yy : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C_yy θ₁ ω - C_yy θ₂ ω‖ ≤ K_yy ω * ‖θ₁ - θ₂‖)
    {θ₁ θ₂ : E} (hθ₁ : θ₁ ∈ U) (hθ₂ : θ₂ ∈ U) (ω : Ω) :
    |unbalancedSinkhornDiv φ τ ε a b (C_xy θ₁ ω) (C_xx ω) (C_yy θ₁ ω) -
      unbalancedSinkhornDiv φ τ ε a b (C_xy θ₂ ω) (C_xx ω) (C_yy θ₂ ω)| ≤
      (uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) * K_xy ω +
        (1 / 2 : ℝ) * uotPlanMassBound φ τ ε M (vectorMass b) (vectorMass b) * K_yy ω) *
        ‖θ₁ - θ₂‖ := by
  have hdiff : unbalancedSinkhornDiv φ τ ε a b (C_xy θ₁ ω) (C_xx ω) (C_yy θ₁ ω) -
      unbalancedSinkhornDiv φ τ ε a b (C_xy θ₂ ω) (C_xx ω) (C_yy θ₂ ω) =
      (uotValue φ τ ε a b (C_xy θ₁ ω) - uotValue φ τ ε a b (C_xy θ₂ ω)) -
        (1 / 2 : ℝ) * (uotValue φ τ ε b b (C_yy θ₁ ω) -
          uotValue φ τ ε b b (C_yy θ₂ ω)) := by
    simp only [unbalancedSinkhornDiv_def]; ring
  rw [hdiff]
  have h1 := abs_uotValue_comp_sub_le_of_cost_lipschitz hφ hτ hε hcoerc ha hb
    hC0_xy hCM_xy hlip_xy hθ₁ hθ₂ ω
  have h2 := abs_uotValue_comp_sub_le_of_cost_lipschitz hφ hτ hε hcoerc hb hb
    hC0_yy hCM_yy hlip_yy hθ₁ hθ₂ ω
  calc |(uotValue φ τ ε a b (C_xy θ₁ ω) - uotValue φ τ ε a b (C_xy θ₂ ω)) -
        (1 / 2 : ℝ) * (uotValue φ τ ε b b (C_yy θ₁ ω) - uotValue φ τ ε b b (C_yy θ₂ ω))|
      ≤ |uotValue φ τ ε a b (C_xy θ₁ ω) - uotValue φ τ ε a b (C_xy θ₂ ω)| +
          |(1 / 2 : ℝ) * (uotValue φ τ ε b b (C_yy θ₁ ω) - uotValue φ τ ε b b (C_yy θ₂ ω))| :=
        abs_sub _ _
    _ = |uotValue φ τ ε a b (C_xy θ₁ ω) - uotValue φ τ ε a b (C_xy θ₂ ω)| +
          (1 / 2 : ℝ) * |uotValue φ τ ε b b (C_yy θ₁ ω) - uotValue φ τ ε b b (C_yy θ₂ ω)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) * K_xy ω +
          (1 / 2 : ℝ) * uotPlanMassBound φ τ ε M (vectorMass b) (vectorMass b) * K_yy ω) *
          ‖θ₁ - θ₂‖ := by linarith

end IntegrabilityAndLipschitz

/-! ### 2. Theorem 2 / Custom Theorem 2 for Parameterized Random Cost Matrices -/

section ParameterizedCostTheorem2

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Theorem 2 / Custom Theorem 2 (Directional Derivative & Clarke Regularity for Expected UOT,
all $\varepsilon \ge 0$, any normed space $E$)** (`\label{thm:exchange_grad_exp_sm_app}`,
`\label{eq:exchange_theorem_eq2_proof}`, `optimization.tex:25-37`, `appendix.tex:507-521`). -/
theorem isClarkeRegularAt_neg_expected_uotValue_and_clarkeDirDeriv_eq
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Ω → Matrix ι κ ℝ} {C' : Ω → E →L[ℝ] Matrix ι κ ℝ}
    {θ₀ : E} {U : Set E} {K_U : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K_U μ) (hK_nonneg : ∀ ω, 0 ≤ K_U ω)
    (hC_meas : ∀ θ ∈ U, AEStronglyMeasurable (C θ) μ)
    (hC0 : ∀ θ ∈ U, ∀ ω i j, 0 ≤ C θ ω i j)
    (hCM : ∀ θ ∈ U, ∀ ω i j, C θ ω i j ≤ M)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C θ₁ ω - C θ₂ ω‖ ≤ K_U ω * ‖θ₁ - θ₂‖)
    (hC_deriv : ∀ ω, HasStrictFDerivAt (fun θ ↦ C θ ω) (C' ω) θ₀) :
    (∀ θ ∈ U, Integrable (fun ω ↦ uotValue φ τ ε a b (C θ ω)) μ) ∧
      IsClarkeRegularAt (fun θ ↦ -∫ ω, uotValue φ τ ε a b (C θ ω) ∂μ) θ₀ ∧
      ∀ v : E,
        (clarkeDirDeriv (fun θ ↦ -∫ ω, uotValue φ τ ε a b (C θ ω) ∂μ) θ₀ v).toReal =
          ∫ ω, sSup ((fun P ↦ -transportPairing P (C' ω v)) ''
            uotOptimalPlanSet φ τ ε a b (C θ₀ ω)) ∂μ := by
  have hθ₀_U : θ₀ ∈ U := mem_of_mem_nhds hU
  have hint_pos : ∀ θ ∈ U, Integrable (fun ω ↦ uotValue φ τ ε a b (C θ ω)) μ :=
    fun θ hθ ↦ integrable_uotValue_of_bounded hφ hτ hε hcoerc ha hb (hC_meas θ hθ)
      (Eventually.of_forall fun ω ↦ ⟨hC0 θ hθ ω, hCM θ hθ ω⟩)
  let L_plan : ℝ := uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b)
  have hK_plan_nonneg : ∀ ω, 0 ≤ L_plan * K_U ω := fun ω ↦
    mul_nonneg (uotPlanMassBound_nonneg hφ hτ hε hcoerc ha hb (hC0 θ₀ hθ₀_U ω) (hCM θ₀ hθ₀_U ω))
      (hK_nonneg ω)
  have hlip_neg : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      |(-uotValue φ τ ε a b (C θ₁ ω)) - (-uotValue φ τ ε a b (C θ₂ ω))| ≤
        (L_plan * K_U ω) * ‖θ₁ - θ₂‖ := fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ by
    rw [show |(-uotValue φ τ ε a b (C θ₁ ω)) - (-uotValue φ τ ε a b (C θ₂ ω))| =
      |uotValue φ τ ε a b (C θ₁ ω) - uotValue φ τ ε a b (C θ₂ ω)| by rw [← abs_neg]; ring_nf]
    exact abs_uotValue_comp_sub_le_of_cost_lipschitz hφ hτ hε hcoerc ha hb hC0 hCM hlip hθ₁ hθ₂ ω
  have hreg_ω : ∀ ω, IsClarkeRegularAt (fun θ ↦ -uotValue φ τ ε a b (C θ ω)) θ₀ :=
    fun ω ↦ isClarkeRegularAt_neg_uotValue_comp hφ hτ hε hcoerc ha hb
      (hC_deriv ω) (hC0 θ₀ hθ₀_U ω)
  have hmain := isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq
    (f := fun θ ω ↦ -uotValue φ τ ε a b (C θ ω))
    hU (hK_int.const_mul L_plan) hK_plan_nonneg (fun θ hθ ↦ (hint_pos θ hθ).neg) hlip_neg hreg_ω
  have hfun_eq : (fun θ ↦ -∫ ω, uotValue φ τ ε a b (C θ ω) ∂μ) =
      fun θ ↦ ∫ ω, -uotValue φ τ ε a b (C θ ω) ∂μ := by
    ext θ; exact (integral_neg (fun ω ↦ uotValue φ τ ε a b (C θ ω))).symm
  refine ⟨hint_pos, hfun_eq ▸ hmain.1, fun v ↦ ?_⟩
  rw [hfun_eq, hmain.2 v]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    toReal_clarkeDirDeriv_neg_uotValue_comp hφ hτ hε hcoerc ha hb (hC_deriv ω) (hC0 θ₀ hθ₀_U ω) v)

/-- **Theorem 2 / Custom Theorem 2 for Expected UOT (`[FiniteDimensional ℝ E]`, all
$\varepsilon \ge 0$)** (`\label{thm:exchange_grad_exp_sm_app}`,
`\label{eq:exchange_theorem_eq2_proof}`, `optimization.tex:25-37`, `appendix.tex:507-521`):
Simultaneously proves integrability of $\mathrm{OT}_\phi^{\tau, \varepsilon}$, Clarke regularity of
the negative expected UOT loss, exact Aumann–Clarke subdifferential interchange
$\partial_\theta \mathbb{E}[\mathrm{OT}_\phi^{\tau, \varepsilon}] = \mathbb{E}[\partial_\theta
\mathrm{OT}_\phi^{\tau, \varepsilon}]$, and the Danskin closed-convex-hull characterization of each
pointwise generalized gradient. -/
theorem clarkeSubdiff_expected_uotValue_eq_aumannIntegral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Ω → Matrix ι κ ℝ} {C' : Ω → E →L[ℝ] Matrix ι κ ℝ}
    {θ₀ : E} {U : Set E} {K_U : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K_U μ) (hK_nonneg : ∀ ω, 0 ≤ K_U ω)
    (hC_meas : ∀ θ ∈ U, AEStronglyMeasurable (C θ) μ)
    (hC0 : ∀ θ ∈ U, ∀ ω i j, 0 ≤ C θ ω i j)
    (hCM : ∀ θ ∈ U, ∀ ω i j, C θ ω i j ≤ M)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C θ₁ ω - C θ₂ ω‖ ≤ K_U ω * ‖θ₁ - θ₂‖)
    (hC_deriv : ∀ ω, HasStrictFDerivAt (fun θ ↦ C θ ω) (C' ω) θ₀) :
    (∀ θ ∈ U, Integrable (fun ω ↦ uotValue φ τ ε a b (C θ ω)) μ) ∧
      IsClarkeRegularAt (fun θ ↦ -∫ ω, uotValue φ τ ε a b (C θ ω) ∂μ) θ₀ ∧
      clarkeSubdiff (fun θ ↦ ∫ ω, uotValue φ τ ε a b (C θ ω) ∂μ) θ₀ =
        MeasureTheory.aumannIntegral μ
          (fun ω ↦ clarkeSubdiff (fun θ ↦ uotValue φ τ ε a b (C θ ω)) θ₀) ∧
      ∀ ω, clarkeSubdiff (fun θ ↦ uotValue φ τ ε a b (C θ ω)) θ₀ =
        closure (convexHull ℝ ((fun P ↦ planCostPullbackCLM P (C' ω)) ''
          uotOptimalPlanSet φ τ ε a b (C θ₀ ω))) := by
  have hθ₀_U : θ₀ ∈ U := mem_of_mem_nhds hU
  have hint_pos : ∀ θ ∈ U, Integrable (fun ω ↦ uotValue φ τ ε a b (C θ ω)) μ :=
    fun θ hθ ↦ integrable_uotValue_of_bounded hφ hτ hε hcoerc ha hb (hC_meas θ hθ)
      (Eventually.of_forall fun ω ↦ ⟨hC0 θ hθ ω, hCM θ hθ ω⟩)
  let L_plan : ℝ := uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b)
  have hK_plan_nonneg : ∀ ω, 0 ≤ L_plan * K_U ω := fun ω ↦
    mul_nonneg (uotPlanMassBound_nonneg hφ hτ hε hcoerc ha hb (hC0 θ₀ hθ₀_U ω) (hCM θ₀ hθ₀_U ω))
      (hK_nonneg ω)
  have hlip_pos : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      |uotValue φ τ ε a b (C θ₁ ω) - uotValue φ τ ε a b (C θ₂ ω)| ≤
        (L_plan * K_U ω) * ‖θ₁ - θ₂‖ :=
    fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ abs_uotValue_comp_sub_le_of_cost_lipschitz hφ hτ hε hcoerc ha hb
      hC0 hCM hlip hθ₁ hθ₂ ω
  have hreg_neg : ∀ ω, IsClarkeRegularAt (fun θ ↦ -uotValue φ τ ε a b (C θ ω)) θ₀ :=
    fun ω ↦ isClarkeRegularAt_neg_uotValue_comp hφ hτ hε hcoerc ha hb
      (hC_deriv ω) (hC0 θ₀ hθ₀_U ω)
  have hexch := clarkeSubdiff_integral_eq_aumannIntegral_of_neg_clarkeRegular
    hU (hK_int.const_mul L_plan) hK_plan_nonneg hint_pos hlip_pos hreg_neg
  refine ⟨hint_pos, hexch.1, hexch.2, fun ω ↦ ?_⟩
  exact clarkeSubdiff_uotValue_comp_eq_closure_convexHull hφ hτ hε hcoerc ha hb
    (hC_deriv ω) (hC0 θ₀ hθ₀_U ω)

/-- **Theorem 2 / Custom Theorem 2 for Entropically Regularized Expected UOT ($\varepsilon > 0$,
any normed space $E$)** (`\label{thm:exchange_grad_exp_sm_app}`,
`\label{eq:exchange_theorem_eq2_proof}`, `optimization.tex:25-37`, `appendix.tex:507-521`). -/
theorem clarkeSubdiff_expected_uotValue_eq_singleton_of_eps_pos
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Ω → Matrix ι κ ℝ} {C' : Ω → E →L[ℝ] Matrix ι κ ℝ}
    {θ₀ : E} {U : Set E} {K_U : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K_U μ) (hK_nonneg : ∀ ω, 0 ≤ K_U ω)
    (hC_meas : ∀ θ ∈ U, AEStronglyMeasurable (C θ) μ)
    (hC0 : ∀ θ ∈ U, ∀ ω i j, 0 ≤ C θ ω i j)
    (hCM : ∀ θ ∈ U, ∀ ω i j, C θ ω i j ≤ M)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C θ₁ ω - C θ₂ ω‖ ≤ K_U ω * ‖θ₁ - θ₂‖)
    (hC_deriv : ∀ ω, HasStrictFDerivAt (fun θ ↦ C θ ω) (C' ω) θ₀)
    {P_star : Ω → Matrix ι κ ℝ}
    (hP_star : ∀ ω, P_star ω ∈ uotOptimalPlanSet φ τ ε a b (C θ₀ ω)) :
    (∀ v : E, Integrable (fun ω ↦ transportPairing (P_star ω) (C' ω v)) μ) ∧
      ∃ Ξ : E →L[ℝ] ℝ,
        (∀ v : E, Ξ v = ∫ ω, transportPairing (P_star ω) (C' ω v) ∂μ) ∧
        clarkeSubdiff (fun θ ↦ ∫ ω, uotValue φ τ ε a b (C θ ω) ∂μ) θ₀ = {Ξ} ∧
        clarkeSubdiff (fun θ ↦ -∫ ω, uotValue φ τ ε a b (C θ ω) ∂μ) θ₀ = {-Ξ} := by
  have hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε := Or.inr hε
  have hθ₀_U : θ₀ ∈ U := mem_of_mem_nhds hU
  have hint_pos : ∀ θ ∈ U, Integrable (fun ω ↦ uotValue φ τ ε a b (C θ ω)) μ :=
    fun θ hθ ↦ integrable_uotValue_of_bounded hφ hτ hε.le hcoerc ha hb (hC_meas θ hθ)
      (Eventually.of_forall fun ω ↦ ⟨hC0 θ hθ ω, hCM θ hθ ω⟩)
  let L_plan : ℝ := uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b)
  have hK_plan_nonneg : ∀ ω, 0 ≤ L_plan * K_U ω := fun ω ↦
    mul_nonneg (uotPlanMassBound_nonneg hφ hτ hε.le hcoerc ha hb (hC0 θ₀ hθ₀_U ω) (hCM θ₀ hθ₀_U ω))
      (hK_nonneg ω)
  have hlip_pos : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      |uotValue φ τ ε a b (C θ₁ ω) - uotValue φ τ ε a b (C θ₂ ω)| ≤
        (L_plan * K_U ω) * ‖θ₁ - θ₂‖ :=
    fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ abs_uotValue_comp_sub_le_of_cost_lipschitz hφ hτ hε.le hcoerc ha hb
      hC0 hCM hlip hθ₁ hθ₂ ω
  have hreg_pos : ∀ ω, IsClarkeRegularAt (fun θ ↦ uotValue φ τ ε a b (C θ ω)) θ₀ :=
    fun ω ↦ (isClarkeRegularAt_uotValue_comp_and_toReal_clarkeDirDeriv_eq_of_eps_pos
      hφ hτ hε ha hb (hC_deriv ω) (hC0 θ₀ hθ₀_U ω) (hP_star ω)).1
  have hsub_pos : ∀ ω, clarkeSubdiff (fun θ ↦ uotValue φ τ ε a b (C θ ω)) θ₀ =
      {planCostPullbackCLM (P_star ω) (C' ω)} :=
    fun ω ↦ clarkeSubdiff_uotValue_comp_eq_singleton_of_eps_pos
      hφ hτ hε ha hb (hC_deriv ω) (hC0 θ₀ hθ₀_U ω) (hP_star ω)
  obtain ⟨hint_ξ, Ξ, hΞ_apply, hsub_F, hsub_negF⟩ :=
    clarkeSubdiff_integral_eq_singleton_of_eq_singleton
      hU (hK_int.const_mul L_plan) hK_plan_nonneg hint_pos hlip_pos hreg_pos hsub_pos
  have hfun_neg : (fun θ ↦ -∫ ω, uotValue φ τ ε a b (C θ ω) ∂μ) =
      fun θ ↦ ∫ ω, -uotValue φ τ ε a b (C θ ω) ∂μ := by
    ext θ; exact (integral_neg (fun ω ↦ uotValue φ τ ε a b (C θ ω))).symm
  exact ⟨hint_ξ, Ξ, hΞ_apply, hsub_F, hfun_neg.symm ▸ hsub_negF⟩

/-- **Theorem 2 / Custom Theorem 2 for Expected Unbalanced Sinkhorn Divergence
(`[FiniteDimensional ℝ E]`, all $\varepsilon \ge 0$)** (`\label{thm:exchange_grad_exp_sm_app}`,
`\label{eq:exchange_theorem_eq2_proof}`, `optimization.tex:25-37`, `appendix.tex:507-521`). -/
theorem clarkeSubdiff_expected_unbalancedSinkhornDiv_eq_aumannIntegral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C_xy : E → Ω → Matrix ι κ ℝ} {C'_xy : Ω → E →L[ℝ] Matrix ι κ ℝ}
    {C_xx : Ω → Matrix ι ι ℝ}
    {C_yy : E → Ω → Matrix κ κ ℝ} {C'_yy : Ω → E →L[ℝ] Matrix κ κ ℝ}
    {θ₀ : E} {U : Set E} {K_xy K_yy : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀)
    (hK_xy_int : Integrable K_xy μ) (hK_xy_nonneg : ∀ ω, 0 ≤ K_xy ω)
    (hK_yy_int : Integrable K_yy μ) (hK_yy_nonneg : ∀ ω, 0 ≤ K_yy ω)
    (hC_xy_meas : ∀ θ ∈ U, AEStronglyMeasurable (C_xy θ) μ)
    (hC0_xy : ∀ θ ∈ U, ∀ ω i j, 0 ≤ C_xy θ ω i j)
    (hCM_xy : ∀ θ ∈ U, ∀ ω i j, C_xy θ ω i j ≤ M)
    (hlip_xy : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C_xy θ₁ ω - C_xy θ₂ ω‖ ≤ K_xy ω * ‖θ₁ - θ₂‖)
    (hC_xy_deriv : ∀ ω, HasStrictFDerivAt (fun θ ↦ C_xy θ ω) (C'_xy ω) θ₀)
    (hC_xx_meas : AEStronglyMeasurable C_xx μ)
    (hC0_xx : ∀ ω i i', 0 ≤ C_xx ω i i') (hCM_xx : ∀ ω i i', C_xx ω i i' ≤ M)
    (hC_yy_meas : ∀ θ ∈ U, AEStronglyMeasurable (C_yy θ) μ)
    (hC0_yy : ∀ θ ∈ U, ∀ ω j j', 0 ≤ C_yy θ ω j j')
    (hCM_yy : ∀ θ ∈ U, ∀ ω j j', C_yy θ ω j j' ≤ M)
    (hlip_yy : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C_yy θ₁ ω - C_yy θ₂ ω‖ ≤ K_yy ω * ‖θ₁ - θ₂‖)
    (hC_yy_deriv : ∀ ω, HasStrictFDerivAt (fun θ ↦ C_yy θ ω) (C'_yy ω) θ₀)
    (hzero_eps : ε = 0 → ∀ ω, ∀ᶠ θ in 𝓝 θ₀,
      (∀ i i', 0 ≤ C_xx ω i i') ∧ (∀ i, C_xx ω i i = 0) ∧
      (∀ j j', 0 ≤ C_yy θ ω j j') ∧ (∀ j, C_yy θ ω j j = 0)) :
    (∀ θ ∈ U, Integrable
      (fun ω ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) μ) ∧
      IsClarkeRegularAt
        (fun θ ↦ -∫ ω, unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω) ∂μ) θ₀ ∧
      clarkeSubdiff
        (fun θ ↦ ∫ ω, unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω) ∂μ) θ₀ =
        MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff
          (fun θ ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) θ₀) := by
  have hθ₀_U : θ₀ ∈ U := mem_of_mem_nhds hU
  have hint_S : ∀ θ ∈ U, Integrable
      (fun ω ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) μ :=
    fun θ hθ ↦ integrable_unbalancedSinkhornDiv_of_bounded hφ hτ hε hcoerc ha hb
      (hC_xy_meas θ hθ) (Eventually.of_forall fun ω ↦ ⟨hC0_xy θ hθ ω, hCM_xy θ hθ ω⟩)
      hC_xx_meas (Eventually.of_forall fun ω ↦ ⟨hC0_xx ω, hCM_xx ω⟩)
      (hC_yy_meas θ hθ) (Eventually.of_forall fun ω ↦ ⟨hC0_yy θ hθ ω, hCM_yy θ hθ ω⟩)
  let L_ab : ℝ := uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b)
  let L_bb : ℝ := uotPlanMassBound φ τ ε M (vectorMass b) (vectorMass b)
  let K_tot : Ω → ℝ := fun ω ↦ L_ab * K_xy ω + (1 / 2 : ℝ) * L_bb * K_yy ω
  have hK_tot_int : Integrable K_tot μ :=
    (hK_xy_int.const_mul L_ab).add (hK_yy_int.const_mul ((1 / 2 : ℝ) * L_bb))
  have hK_tot_nonneg : ∀ ω, 0 ≤ K_tot ω := fun ω ↦ by
    have hL_ab := uotPlanMassBound_nonneg hφ hτ hε hcoerc ha hb
      (hC0_xy θ₀ hθ₀_U ω) (hCM_xy θ₀ hθ₀_U ω)
    have hL_bb := uotPlanMassBound_nonneg hφ hτ hε hcoerc hb hb
      (hC0_yy θ₀ hθ₀_U ω) (hCM_yy θ₀ hθ₀_U ω)
    exact add_nonneg (mul_nonneg hL_ab (hK_xy_nonneg ω))
      (mul_nonneg (mul_nonneg (by norm_num) hL_bb) (hK_yy_nonneg ω))
  have hlip_S : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      |unbalancedSinkhornDiv φ τ ε a b (C_xy θ₁ ω) (C_xx ω) (C_yy θ₁ ω) -
        unbalancedSinkhornDiv φ τ ε a b (C_xy θ₂ ω) (C_xx ω) (C_yy θ₂ ω)| ≤
        K_tot ω * ‖θ₁ - θ₂‖ :=
    fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ abs_unbalancedSinkhornDiv_comp_sub_le_of_cost_lipschitz
      hφ hτ hε hcoerc ha hb hC0_xy hCM_xy hlip_xy hC0_yy hCM_yy hlip_yy hθ₁ hθ₂ ω
  have hreg_neg : ∀ ω, IsClarkeRegularAt
      (fun θ ↦ -unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) θ₀ := fun ω ↦
    isClarkeRegularAt_neg_unbalancedSinkhornDiv_comp hφ hτ hε hcoerc ha hb
      (hC_xy_deriv ω) (hC0_xy θ₀ hθ₀_U ω)
      (hasStrictFDerivAt_const (𝕜 := ℝ) (C_xx ω) θ₀) (hC0_xx ω)
      (hC_yy_deriv ω) (hC0_yy θ₀ hθ₀_U ω)
      (fun h0 ↦ hzero_eps h0 ω)
  have hexch := clarkeSubdiff_integral_eq_aumannIntegral_of_neg_clarkeRegular
    hU hK_tot_int hK_tot_nonneg hint_S hlip_S hreg_neg
  exact ⟨hint_S, hexch.1, hexch.2⟩

/-- **Theorem 2 / Custom Theorem 2 for Entropically Regularized Unbalanced Sinkhorn Divergence
($\varepsilon > 0$, any normed space $E$)** (`\label{thm:exchange_grad_exp_sm_app}`,
`\label{eq:exchange_theorem_eq2_proof}`, `optimization.tex:25-37`, `appendix.tex:501-521`). -/
theorem isClarkeRegularAt_and_clarkeSubdiff_expected_unbalancedSinkhornDiv_of_eps_pos
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C_xy : E → Ω → Matrix ι κ ℝ} {C'_xy : Ω → E →L[ℝ] Matrix ι κ ℝ}
    {C_xx : Ω → Matrix ι ι ℝ}
    {C_yy : E → Ω → Matrix κ κ ℝ} {C'_yy : Ω → E →L[ℝ] Matrix κ κ ℝ}
    {θ₀ : E} {U : Set E} {K_xy K_yy : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀)
    (hK_xy_int : Integrable K_xy μ) (hK_xy_nonneg : ∀ ω, 0 ≤ K_xy ω)
    (hK_yy_int : Integrable K_yy μ) (hK_yy_nonneg : ∀ ω, 0 ≤ K_yy ω)
    (hC_xy_meas : ∀ θ ∈ U, AEStronglyMeasurable (C_xy θ) μ)
    (hC0_xy : ∀ θ ∈ U, ∀ ω i j, 0 ≤ C_xy θ ω i j)
    (hCM_xy : ∀ θ ∈ U, ∀ ω i j, C_xy θ ω i j ≤ M)
    (hlip_xy : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C_xy θ₁ ω - C_xy θ₂ ω‖ ≤ K_xy ω * ‖θ₁ - θ₂‖)
    (hC_xy_deriv : ∀ ω, HasStrictFDerivAt (fun θ ↦ C_xy θ ω) (C'_xy ω) θ₀)
    (hC_xx_meas : AEStronglyMeasurable C_xx μ)
    (hC0_xx : ∀ ω i i', 0 ≤ C_xx ω i i') (hCM_xx : ∀ ω i i', C_xx ω i i' ≤ M)
    (hC_yy_meas : ∀ θ ∈ U, AEStronglyMeasurable (C_yy θ) μ)
    (hC0_yy : ∀ θ ∈ U, ∀ ω j j', 0 ≤ C_yy θ ω j j')
    (hCM_yy : ∀ θ ∈ U, ∀ ω j j', C_yy θ ω j j' ≤ M)
    (hlip_yy : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖C_yy θ₁ ω - C_yy θ₂ ω‖ ≤ K_yy ω * ‖θ₁ - θ₂‖)
    (hC_yy_deriv : ∀ ω, HasStrictFDerivAt (fun θ ↦ C_yy θ ω) (C'_yy ω) θ₀)
    {P_xy : Ω → Matrix ι κ ℝ}
    (hP_xy : ∀ ω, P_xy ω ∈ uotOptimalPlanSet φ τ ε a b (C_xy θ₀ ω))
    {P_xx : Ω → Matrix ι ι ℝ}
    (hP_xx : ∀ ω, P_xx ω ∈ uotOptimalPlanSet φ τ ε a a (C_xx ω))
    {P_yy : Ω → Matrix κ κ ℝ}
    (hP_yy : ∀ ω, P_yy ω ∈ uotOptimalPlanSet φ τ ε b b (C_yy θ₀ ω)) :
    (∀ θ ∈ U, Integrable
      (fun ω ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) μ) ∧
      IsClarkeRegularAt
        (fun θ ↦ -∫ ω, unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω) ∂μ) θ₀ ∧
      ∃ Ξ : E →L[ℝ] ℝ,
        (∀ v : E, Ξ v = ∫ ω,
          (transportPairing (P_xy ω) (C'_xy ω v) -
            (1 / 2 : ℝ) * transportPairing (P_yy ω) (C'_yy ω v)) ∂μ) ∧
        clarkeSubdiff
          (fun θ ↦ ∫ ω, unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω) ∂μ)
          θ₀ = {Ξ} ∧
        clarkeSubdiff
          (fun θ ↦ -∫ ω, unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω) ∂μ)
          θ₀ = {-Ξ} := by
  have hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε := Or.inr hε
  have hθ₀_U : θ₀ ∈ U := mem_of_mem_nhds hU
  have hint_S : ∀ θ ∈ U, Integrable
      (fun ω ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) μ :=
    fun θ hθ ↦ integrable_unbalancedSinkhornDiv_of_bounded hφ hτ hε.le hcoerc ha hb
      (hC_xy_meas θ hθ) (Eventually.of_forall fun ω ↦ ⟨hC0_xy θ hθ ω, hCM_xy θ hθ ω⟩)
      hC_xx_meas (Eventually.of_forall fun ω ↦ ⟨hC0_xx ω, hCM_xx ω⟩)
      (hC_yy_meas θ hθ) (Eventually.of_forall fun ω ↦ ⟨hC0_yy θ hθ ω, hCM_yy θ hθ ω⟩)
  let L_ab : ℝ := uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b)
  let L_bb : ℝ := uotPlanMassBound φ τ ε M (vectorMass b) (vectorMass b)
  let K_tot : Ω → ℝ := fun ω ↦ L_ab * K_xy ω + (1 / 2 : ℝ) * L_bb * K_yy ω
  have hK_tot_int : Integrable K_tot μ :=
    (hK_xy_int.const_mul L_ab).add (hK_yy_int.const_mul ((1 / 2 : ℝ) * L_bb))
  have hK_tot_nonneg : ∀ ω, 0 ≤ K_tot ω := fun ω ↦
    add_nonneg
      (mul_nonneg (uotPlanMassBound_nonneg hφ hτ hε.le hcoerc ha hb
        (hC0_xy θ₀ hθ₀_U ω) (hCM_xy θ₀ hθ₀_U ω)) (hK_xy_nonneg ω))
      (mul_nonneg (mul_nonneg (by norm_num) (uotPlanMassBound_nonneg hφ hτ hε.le hcoerc hb hb
        (hC0_yy θ₀ hθ₀_U ω) (hCM_yy θ₀ hθ₀_U ω))) (hK_yy_nonneg ω))
  have hlip_S : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      |unbalancedSinkhornDiv φ τ ε a b (C_xy θ₁ ω) (C_xx ω) (C_yy θ₁ ω) -
        unbalancedSinkhornDiv φ τ ε a b (C_xy θ₂ ω) (C_xx ω) (C_yy θ₂ ω)| ≤
        K_tot ω * ‖θ₁ - θ₂‖ :=
    fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ abs_unbalancedSinkhornDiv_comp_sub_le_of_cost_lipschitz
      hφ hτ hε.le hcoerc ha hb hC0_xy hCM_xy hlip_xy hC0_yy hCM_yy hlip_yy hθ₁ hθ₂ ω
  have hS_ω : ∀ ω,
      IsClarkeRegularAt
        (fun θ ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) θ₀ ∧
      IsClarkeRegularAt
        (fun θ ↦ -unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) θ₀ ∧
      clarkeSubdiff
        (fun θ ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω)) θ₀ =
        {planCostPullbackCLM (P_xy ω) (C'_xy ω) -
          (1 / 2 : ℝ) • planCostPullbackCLM (P_yy ω) (C'_yy ω)} := fun ω ↦ by
    have h := isClarkeRegularAt_unbalancedSinkhornDiv_comp_of_eps_pos
      hφ hτ hε ha hb (hC_xy_deriv ω) (hC0_xy θ₀ hθ₀_U ω)
      (hasStrictFDerivAt_const (𝕜 := ℝ) (C_xx ω) θ₀) (hC0_xx ω)
      (hC_yy_deriv ω) (hC0_yy θ₀ hθ₀_U ω)
      (hP_xy ω) (hP_xx ω) (hP_yy ω)
    rwa [planCostPullbackCLM_zero_right, smul_zero, sub_zero] at h
  have hlip_negS : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      |(-unbalancedSinkhornDiv φ τ ε a b (C_xy θ₁ ω) (C_xx ω) (C_yy θ₁ ω)) -
        (-unbalancedSinkhornDiv φ τ ε a b (C_xy θ₂ ω) (C_xx ω) (C_yy θ₂ ω))| ≤
        K_tot ω * ‖θ₁ - θ₂‖ := fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ by
    rw [show |(-unbalancedSinkhornDiv φ τ ε a b (C_xy θ₁ ω) (C_xx ω) (C_yy θ₁ ω)) -
        (-unbalancedSinkhornDiv φ τ ε a b (C_xy θ₂ ω) (C_xx ω) (C_yy θ₂ ω))| =
      |unbalancedSinkhornDiv φ τ ε a b (C_xy θ₁ ω) (C_xx ω) (C_yy θ₁ ω) -
        unbalancedSinkhornDiv φ τ ε a b (C_xy θ₂ ω) (C_xx ω) (C_yy θ₂ ω)| by
      rw [← abs_neg]; ring_nf]
    exact hlip_S θ₁ hθ₁ θ₂ hθ₂ ω
  have hreg_neg_int := (isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq
    (f := fun θ ω ↦ -unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω))
    hU hK_tot_int hK_tot_nonneg (fun θ hθ ↦ (hint_S θ hθ).neg) hlip_negS
    (fun ω ↦ (hS_ω ω).2.1)).1
  have hfun_neg :
      (fun θ ↦ -∫ ω, unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω) ∂μ) =
      fun θ ↦ ∫ ω, -unbalancedSinkhornDiv φ τ ε a b (C_xy θ ω) (C_xx ω) (C_yy θ ω) ∂μ := by
    ext θ; exact (integral_neg _).symm
  obtain ⟨_, Ξ, hΞ_apply, hsub_S, hsub_negS⟩ :=
    clarkeSubdiff_integral_eq_singleton_of_eq_singleton
      hU hK_tot_int hK_tot_nonneg hint_S hlip_S (fun ω ↦ (hS_ω ω).1) (fun ω ↦ (hS_ω ω).2.2)
  exact ⟨hint_S, hfun_neg ▸ hreg_neg_int, Ξ, hΞ_apply, hsub_S, hfun_neg.symm ▸ hsub_negS⟩

end ParameterizedCostTheorem2

/-! ### 3. Theorem 2 on Compactly Supported Random $m$-Tuples (`optimization.tex:25-36`) -/

section CompactSampleTuples

/-- Uniform upper bound and derivative norm bound for a $\mathbf{C}^1$ ground cost $c : F \to F \to
\mathbb{R}$ on a product of compact sets $K_1 \times K_2$ (`appendix.tex:520`). -/
theorem exists_cost_and_fderiv_bound_on_compact {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    {K₁ K₂ : Set F} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ∃ (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ K₁, ∀ y ∈ K₂, |c x y| ≤ M) ∧
      (∀ x ∈ K₁, ∀ y ∈ K₂, ‖fderiv ℝ (Function.uncurry c) (x, y)‖ ≤ L) := by
  have hprod : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  have hc_abs : Continuous (fun p : F × F ↦ |Function.uncurry c p|) :=
    continuous_abs.comp hc_diff.continuous
  have hdf_norm : Continuous (fun p : F × F ↦ ‖fderiv ℝ (Function.uncurry c) p‖) :=
    continuous_norm.comp (hc_diff.continuous_fderiv one_ne_zero)
  obtain ⟨M₀, hM₀⟩ := (hprod.image hc_abs).bddAbove
  obtain ⟨L₀, hL₀⟩ := (hprod.image hdf_norm).bddAbove
  refine ⟨max 0 M₀, max 0 L₀, le_max_left 0 M₀, le_max_left 0 L₀,
    fun x hx y hy ↦ (hM₀ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans (le_max_right 0 M₀),
    fun x hx y hy ↦ (hL₀ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans (le_max_right 0 L₀)⟩

private lemma aestronglyMeasurable_groundCostMatrix
    {ι κ Ω F₁ F₂ : Type*} [Finite ι] [Finite κ]
    [TopologicalSpace F₁] [TopologicalSpace F₂] [MeasurableSpace Ω]
    {μ : Measure Ω} {c : F₁ → F₂ → ℝ} (hc_cont : Continuous (Function.uncurry c))
    {X : Ω → ι → F₁} {Y : Ω → κ → F₂}
    (hX : ∀ i, AEStronglyMeasurable (fun ω ↦ X ω i) μ)
    (hY : ∀ j, AEStronglyMeasurable (fun ω ↦ Y ω j) μ) :
    AEStronglyMeasurable (fun ω ↦ groundCostMatrix c (X ω) (Y ω)) μ := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let unitMat : ι → κ → ℝ → Matrix ι κ ℝ :=
    fun i j r i' j' ↦ if i' = i ∧ j' = j then r else 0
  have hunit (i : ι) (j : κ) : Continuous (unitMat i j) :=
    continuous_pi fun i' ↦ continuous_pi fun j' ↦ by
      by_cases h : i' = i ∧ j' = j
      · simpa only [unitMat, ite_eq_left h] using continuous_id'
      · simpa only [unitMat, ite_eq_right h] using continuous_const
  have hsum : (fun ω ↦ groundCostMatrix c (X ω) (Y ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : κ, unitMat i j (c (X ω i) (Y ω j)) := by
    funext ω
    refine Matrix.ext fun i' j' ↦ ?_
    let ev : Matrix ι κ ℝ →+ ℝ :=
      { toFun := fun M : Matrix ι κ ℝ ↦ M i' j', map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have h1 : (∑ i : ι, ∑ j : κ, unitMat i j (c (X ω i) (Y ω j))) i' j' =
        ∑ i : ι, (∑ j : κ, unitMat i j (c (X ω i) (Y ω j))) i' j' :=
      map_sum ev (fun i : ι ↦ ∑ j : κ, unitMat i j (c (X ω i) (Y ω j))) Finset.univ
    have h2 (i : ι) :
        (∑ j : κ, unitMat i j (c (X ω i) (Y ω j))) i' j' =
          if i = i' then c (X ω i) (Y ω j') else 0 := by
      have h2' : (∑ j : κ, unitMat i j (c (X ω i) (Y ω j))) i' j' =
          ∑ j : κ, unitMat i j (c (X ω i) (Y ω j)) i' j' :=
        map_sum ev (fun j : κ ↦ unitMat i j (c (X ω i) (Y ω j))) Finset.univ
      dsimp only [unitMat] at h2'
      by_cases hi : i = i'
      · subst hi
        rw [ite_eq_left rfl, h2']
        simp [Finset.sum_ite_eq]
      · rw [ite_eq_right hi, h2']
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ hi h.1.symm)
    simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    exact (groundCostMatrix_apply c (X ω) (Y ω) i' j').trans h1.symm
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hunit i j).comp_aestronglyMeasurable (hc_cont.comp_aestronglyMeasurable
        ((hX i).prodMk (hY j)))

private lemma hasStrictFDerivAt_groundCostMatrix_cross
    {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    (X : Fin m → F) {Y : E → Fin m → F} {θ₀ : E}
    (hY : ∀ k, ContDiffAt ℝ 1 (fun θ ↦ Y θ k) θ₀) :
    HasStrictFDerivAt (fun θ ↦ groundCostMatrix c X (Y θ))
      (sampleCostDerivCLM (fun k ↦ fderiv ℝ (fun θ ↦ Y θ k) θ₀)
        (fun j k ↦ (fderiv ℝ (Function.uncurry c) (X j, Y θ₀ k)).comp
          (ContinuousLinearMap.inr ℝ F F))) θ₀ := by
  have hY_strict : ∀ k, HasStrictFDerivAt (fun θ ↦ Y θ k) (fderiv ℝ (fun θ ↦ Y θ k) θ₀) θ₀ :=
    fun k ↦ (hY k).hasStrictFDerivAt_fderiv one_ne_zero
  have hc_xy : ∀ j k, HasStrictFDerivAt (c (X j))
      ((fderiv ℝ (Function.uncurry c) (X j, Y θ₀ k)).comp (ContinuousLinearMap.inr ℝ F F))
      (Y θ₀ k) := fun j k ↦ by
    have hc_at := (hc_diff.contDiffAt (x := (X j, Y θ₀ k))).hasStrictFDerivAt_fderiv one_ne_zero
    have h1 := hc_at.comp (Y θ₀ k)
      ((hasStrictFDerivAt_const (𝕜 := ℝ) (X j) (Y θ₀ k)).prodMk (hasStrictFDerivAt_id (Y θ₀ k)))
    exact (by simpa [Function.comp_def] using h1 :
      HasStrictFDerivAt (c (X j)) _ (Y θ₀ k)).congr_fderiv (by ext v; simp)
  exact hasStrictFDerivAt_groundCostMatrix_sample hY_strict hc_xy

private noncomputable def selfCostDerivCLM
    {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F → F → ℝ) (Y : E → Fin m → F) (θ₀ : E) : E →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦
    (fderiv ℝ (Function.uncurry c) (Y θ₀ j, Y θ₀ k)).comp
      ((fderiv ℝ (fun θ ↦ Y θ j) θ₀).prod (fderiv ℝ (fun θ ↦ Y θ k) θ₀))

private lemma hasStrictFDerivAt_groundCostMatrix_self
    {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    {Y : E → Fin m → F} {θ₀ : E}
    (hY : ∀ k, ContDiffAt ℝ 1 (fun θ ↦ Y θ k) θ₀) :
    HasStrictFDerivAt (fun θ ↦ groundCostMatrix c (Y θ) (Y θ))
      (selfCostDerivCLM c Y θ₀) θ₀ := by
  have hY_strict : ∀ k, HasStrictFDerivAt (fun θ ↦ Y θ k) (fderiv ℝ (fun θ ↦ Y θ k) θ₀) θ₀ :=
    fun k ↦ (hY k).hasStrictFDerivAt_fderiv one_ne_zero
  rw [show (fun θ ↦ groundCostMatrix c (Y θ) (Y θ)) = fun θ j k ↦ c (Y θ j) (Y θ k) by
    ext θ j k; exact groundCostMatrix_apply c (Y θ) (Y θ) j k]
  exact hasStrictFDerivAt_pi.mpr fun j ↦ hasStrictFDerivAt_pi.mpr fun k ↦ by
    simpa [Function.comp_def, selfCostDerivCLM] using
      ((hc_diff.contDiffAt (x := (Y θ₀ j, Y θ₀ k))).hasStrictFDerivAt_fderiv one_ne_zero).comp
        θ₀ ((hY_strict j).prodMk (hY_strict k))

/-- **Theorem 2 / Custom Theorem 2 for Minibatch UOT on Compactly Supported Random $m$-Tuples**
(`\label{thm:exchange_grad_exp_sm_app}`, `\label{eq:integrable_condition_opt}`,
`\label{eq:exchange_theorem_eq2_proof}`, `optimization.tex:25-36`, `appendix.tex:507-521`):
For compactly supported random $m$-tuples $X(\omega) \in K_X^m$ and $Y_\theta(\omega) \in K_Y^m$ on
a probability space $(\Omega, \mu)$, a $\mathbf{C}^1$ nonnegative ground cost $c$, $\mathbf{C}^1$
parameterization $\theta \mapsto Y_\theta(\omega)$, and Eq. `\label{eq:integrable_condition_opt}`,
for **all $\varepsilon \ge 0$**:
1. $\omega \mapsto \mathrm{OT}_\phi^{\tau, \varepsilon}(\uu_m, \uu_m,
   C(X(\omega), Y_\theta(\omega)))$ has finite expectation for all $\theta \in U$;
2. $\theta \mapsto -\mathbb{E}[\mathrm{OT}_\phi^{\tau, \varepsilon}(\uu_m, \uu_m, C(X, Y_\theta))]$
   is Clarke regular at $\theta_0$;
3. $\partial_\theta \mathbb{E}[\mathrm{OT}_\phi^{\tau, \varepsilon}(\uu_m, \uu_m, C(X, Y_\theta))]
   = \mathbb{E}[\partial_\theta \mathrm{OT}_\phi^{\tau, \varepsilon}(\uu_m, \uu_m,
   C(X, Y_\theta))]$.
-/
theorem clarkeSubdiff_expected_minibatchUOT_of_compactSupport
    {m : ℕ} {E F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    (hc0 : ∀ x y, 0 ≤ c x y)
    {K_X K_Y : Set F} (hK_X : IsCompact K_X) (hK_Y : IsCompact K_Y)
    {X : Ω → Fin m → F} {Y : E → Ω → Fin m → F}
    {θ₀ : E} {U : Set E} (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hX_supp : ∀ ω j, X ω j ∈ K_X) (hY_supp : ∀ θ ∈ U, ∀ ω k, Y θ ω k ∈ K_Y)
    (hX_meas : ∀ j, AEStronglyMeasurable (fun ω ↦ X ω j) μ)
    (hY_meas : ∀ θ ∈ U, ∀ k, AEStronglyMeasurable (fun ω ↦ Y θ ω k) μ)
    (hY_diff : ∀ ω k, ContDiffAt ℝ 1 (fun θ ↦ Y θ ω k) θ₀)
    {K_U : Ω → ℝ} (hK_int : Integrable K_U μ) (hK_nonneg : ∀ ω, 0 ≤ K_U ω)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      ‖groundCostMatrix c (X ω) (Y θ₁ ω) - groundCostMatrix c (X ω) (Y θ₂ ω)‖ ≤
        K_U ω * ‖θ₁ - θ₂‖) :
    (∀ θ ∈ U, Integrable (fun ω ↦ uotValue φ τ ε (uniformWeight m) (uniformWeight m)
      (groundCostMatrix c (X ω) (Y θ ω))) μ) ∧
      IsClarkeRegularAt (fun θ ↦ -∫ ω, uotValue φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c (X ω) (Y θ ω)) ∂μ) θ₀ ∧
      clarkeSubdiff (fun θ ↦ ∫ ω, uotValue φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c (X ω) (Y θ ω)) ∂μ) θ₀ =
        MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff
          (fun θ ↦ uotValue φ τ ε (uniformWeight m) (uniformWeight m)
            (groundCostMatrix c (X ω) (Y θ ω))) θ₀) := by
  obtain ⟨M, _, _, _, hM_bd, _⟩ := exists_cost_and_fderiv_bound_on_compact hc_diff hK_X hK_Y
  have hres := clarkeSubdiff_expected_uotValue_eq_aumannIntegral
    (M := M) hφ hτ hε hcoerc (uniformWeight_nonneg m) (uniformWeight_nonneg m)
    (hU_open.mem_nhds hθ₀) hK_int hK_nonneg
    (fun θ hθ ↦ aestronglyMeasurable_groundCostMatrix hc_diff.continuous hX_meas (hY_meas θ hθ))
    (fun θ _ ω j k ↦ hc0 (X ω j) (Y θ ω k))
    (fun θ hθ ω j k ↦ (le_abs_self _).trans (hM_bd _ (hX_supp ω j) _ (hY_supp θ hθ ω k)))
    hlip
    (fun ω ↦ hasStrictFDerivAt_groundCostMatrix_cross hc_diff (X ω) (hY_diff ω))
  exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

/-- **Theorem 2 / Custom Theorem 2 for Minibatch Unbalanced Sinkhorn Divergence on Compactly
Supported Random $m$-Tuples** (`\label{thm:exchange_grad_exp_sm_app}`,
`\label{eq:exchange_theorem_eq2_proof}`, `optimization.tex:25-36`, `appendix.tex:507-521`):
Valid for **all $\varepsilon \ge 0$** under cross-cost Lipschitz envelope `K_U` and self-cost
Lipschitz envelope `K_YY` (see `customTheorem2_sinkhorn_self_cost_counterexample` for why `K_YY` is
mathematically necessary when $\varepsilon > 0$). -/
theorem clarkeSubdiff_expected_minibatchSinkhorn_of_compactSupport
    {m : ℕ} {E F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    (hc0 : ∀ x y, 0 ≤ c x y) (hcdiag : ∀ x, c x x = 0)
    {K_X K_Y : Set F} (hK_X : IsCompact K_X) (hK_Y : IsCompact K_Y)
    {X : Ω → Fin m → F} {Y : E → Ω → Fin m → F}
    {θ₀ : E} {U : Set E} (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hX_supp : ∀ ω j, X ω j ∈ K_X) (hY_supp : ∀ θ ∈ U, ∀ ω k, Y θ ω k ∈ K_Y)
    (hX_meas : ∀ j, AEStronglyMeasurable (fun ω ↦ X ω j) μ)
    (hY_meas : ∀ θ ∈ U, ∀ k, AEStronglyMeasurable (fun ω ↦ Y θ ω k) μ)
    (hY_diff : ∀ ω k, ContDiffAt ℝ 1 (fun θ ↦ Y θ ω k) θ₀)
    {K_U K_YY : Ω → ℝ}
    (hK_int : Integrable K_U μ) (hK_nonneg : ∀ ω, 0 ≤ K_U ω)
    (hK_YY_int : Integrable K_YY μ) (hK_YY_nonneg : ∀ ω, 0 ≤ K_YY ω)
    (hlip_xy : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      ‖groundCostMatrix c (X ω) (Y θ₁ ω) - groundCostMatrix c (X ω) (Y θ₂ ω)‖ ≤
        K_U ω * ‖θ₁ - θ₂‖)
    (hlip_yy : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω,
      ‖groundCostMatrix c (Y θ₁ ω) (Y θ₁ ω) - groundCostMatrix c (Y θ₂ ω) (Y θ₂ ω)‖ ≤
        K_YY ω * ‖θ₁ - θ₂‖) :
    (∀ θ ∈ U, Integrable (fun ω ↦ minibatchSinkhornKernel m φ τ ε c (X ω) (Y θ ω)) μ) ∧
      IsClarkeRegularAt
        (fun θ ↦ -∫ ω, minibatchSinkhornKernel m φ τ ε c (X ω) (Y θ ω) ∂μ) θ₀ ∧
      clarkeSubdiff (fun θ ↦ ∫ ω, minibatchSinkhornKernel m φ τ ε c (X ω) (Y θ ω) ∂μ) θ₀ =
        MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff
          (fun θ ↦ minibatchSinkhornKernel m φ τ ε c (X ω) (Y θ ω)) θ₀) := by
  obtain ⟨M_xy, _, _, _, hM_xy, _⟩ := exists_cost_and_fderiv_bound_on_compact hc_diff hK_X hK_Y
  obtain ⟨M_xx, _, _, _, hM_xx, _⟩ := exists_cost_and_fderiv_bound_on_compact hc_diff hK_X hK_X
  obtain ⟨M_yy, _, _, _, hM_yy, _⟩ := exists_cost_and_fderiv_bound_on_compact hc_diff hK_Y hK_Y
  let M : ℝ := max M_xy (max M_xx M_yy)
  have hres := clarkeSubdiff_expected_unbalancedSinkhornDiv_eq_aumannIntegral
    (M := M) hφ hτ hε hcoerc (uniformWeight_nonneg m) (uniformWeight_nonneg m)
    (hU_open.mem_nhds hθ₀) hK_int hK_nonneg hK_YY_int hK_YY_nonneg
    (fun θ hθ ↦ aestronglyMeasurable_groundCostMatrix hc_diff.continuous hX_meas (hY_meas θ hθ))
    (fun θ _ ω j k ↦ hc0 (X ω j) (Y θ ω k))
    (fun θ hθ ω j k ↦ ((le_abs_self _).trans (hM_xy _ (hX_supp ω j) _ (hY_supp θ hθ ω k))).trans
      (le_max_left _ _))
    hlip_xy
    (fun ω ↦ hasStrictFDerivAt_groundCostMatrix_cross hc_diff (X ω) (hY_diff ω))
    (aestronglyMeasurable_groundCostMatrix hc_diff.continuous hX_meas hX_meas)
    (fun ω i i' ↦ hc0 (X ω i) (X ω i'))
    (fun ω i i' ↦ ((le_abs_self _).trans (hM_xx _ (hX_supp ω i) _ (hX_supp ω i'))).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
    (fun θ hθ ↦ aestronglyMeasurable_groundCostMatrix hc_diff.continuous (hY_meas θ hθ)
      (hY_meas θ hθ))
    (fun θ _ ω j j' ↦ hc0 (Y θ ω j) (Y θ ω j'))
    (fun θ hθ ω j j' ↦ ((le_abs_self _).trans
      (hM_yy _ (hY_supp θ hθ ω j) _ (hY_supp θ hθ ω j'))).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    hlip_yy
    (fun ω ↦ hasStrictFDerivAt_groundCostMatrix_self hc_diff (hY_diff ω))
    (fun _ _ ↦ Eventually.of_forall fun θ ↦
      ⟨fun i i' ↦ hc0 _ _, fun i ↦ hcdiag _, fun j j' ↦ hc0 _ _, fun j ↦ hcdiag _⟩)
  simpa only [minibatchSinkhornKernel_apply] using hres

private lemma norm_groundCostMatrix_cross_sub_le_of_convex
    {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    {K_X K_Y : Set F} (hK_Y_conv : Convex ℝ K_Y)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hfderiv : ∀ x ∈ K_X, ∀ y ∈ K_Y, ‖fderiv ℝ (Function.uncurry c) (x, y)‖ ≤ L)
    {X Y₁ Y₂ : Fin m → F} (hX : ∀ j, X j ∈ K_X) (hY₁ : ∀ k, Y₁ k ∈ K_Y) (hY₂ : ∀ k, Y₂ k ∈ K_Y) :
    ‖groundCostMatrix c X Y₁ - groundCostMatrix c X Y₂‖ ≤ L * ‖Y₁ - Y₂‖ := by
  rw [Matrix.norm_le_iff (mul_nonneg hL0 (norm_nonneg _))]
  intro j k
  have hs_conv : Convex ℝ ({X j} ×ˢ K_Y) := (convex_singleton (X j)).prod hK_Y_conv
  have hdiff_on : ∀ p ∈ ({X j} : Set F) ×ˢ K_Y, DifferentiableAt ℝ (Function.uncurry c) p :=
    fun p _ ↦ (hc_diff.contDiffAt (x := p)).differentiableAt one_ne_zero
  have hbd_on : ∀ p ∈ ({X j} : Set F) ×ˢ K_Y, ‖fderiv ℝ (Function.uncurry c) p‖ ≤ L := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hx; subst hx
    exact hfderiv (X j) (hX j) y hy
  have hmvt := hs_conv.norm_image_sub_le_of_norm_fderiv_le
    (x := (X j, Y₂ k)) (y := (X j, Y₁ k)) hdiff_on hbd_on ⟨rfl, hY₂ k⟩ ⟨rfl, hY₁ k⟩
  have hnorm_pair : ‖((X j, Y₁ k) - (X j, Y₂ k))‖ = ‖Y₁ k - Y₂ k‖ := by
    change max ‖X j - X j‖ ‖Y₁ k - Y₂ k‖ = ‖Y₁ k - Y₂ k‖
    simp
  calc ‖(groundCostMatrix c X Y₁ - groundCostMatrix c X Y₂) j k‖
      = ‖Function.uncurry c (X j, Y₁ k) - Function.uncurry c (X j, Y₂ k)‖ := rfl
    _ ≤ L * ‖(X j, Y₁ k) - (X j, Y₂ k)‖ := hmvt
    _ = L * ‖Y₁ k - Y₂ k‖ := by rw [hnorm_pair]
    _ ≤ L * ‖Y₁ - Y₂‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y₁ - Y₂) k) hL0

private lemma norm_groundCostMatrix_self_sub_le_of_convex
    {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    {K_Y : Set F} (hK_Y_conv : Convex ℝ K_Y)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hfderiv : ∀ x ∈ K_Y, ∀ y ∈ K_Y, ‖fderiv ℝ (Function.uncurry c) (x, y)‖ ≤ L)
    {Y₁ Y₂ : Fin m → F} (hY₁ : ∀ k, Y₁ k ∈ K_Y) (hY₂ : ∀ k, Y₂ k ∈ K_Y) :
    ‖groundCostMatrix c Y₁ Y₁ - groundCostMatrix c Y₂ Y₂‖ ≤ L * ‖Y₁ - Y₂‖ := by
  rw [Matrix.norm_le_iff (mul_nonneg hL0 (norm_nonneg _))]
  intro j k
  have hs_conv : Convex ℝ (K_Y ×ˢ K_Y) := hK_Y_conv.prod hK_Y_conv
  have hdiff_on : ∀ p ∈ K_Y ×ˢ K_Y, DifferentiableAt ℝ (Function.uncurry c) p :=
    fun p _ ↦ (hc_diff.contDiffAt (x := p)).differentiableAt one_ne_zero
  have hbd_on : ∀ p ∈ K_Y ×ˢ K_Y, ‖fderiv ℝ (Function.uncurry c) p‖ ≤ L :=
    fun p hp ↦ hfderiv p.1 hp.1 p.2 hp.2
  have hmvt := hs_conv.norm_image_sub_le_of_norm_fderiv_le
    (x := (Y₂ j, Y₂ k)) (y := (Y₁ j, Y₁ k)) hdiff_on hbd_on ⟨hY₂ j, hY₂ k⟩ ⟨hY₁ j, hY₁ k⟩
  have hnorm_pair : ‖(Y₁ j, Y₁ k) - (Y₂ j, Y₂ k)‖ ≤ ‖Y₁ - Y₂‖ :=
    max_le (norm_le_pi_norm (Y₁ - Y₂) j) (norm_le_pi_norm (Y₁ - Y₂) k)
  calc ‖(groundCostMatrix c Y₁ Y₁ - groundCostMatrix c Y₂ Y₂) j k‖
      = ‖Function.uncurry c (Y₁ j, Y₁ k) - Function.uncurry c (Y₂ j, Y₂ k)‖ := rfl
    _ ≤ L * ‖(Y₁ j, Y₁ k) - (Y₂ j, Y₂ k)‖ := hmvt
    _ ≤ L * ‖Y₁ - Y₂‖ := mul_le_mul_of_nonneg_left hnorm_pair hL0

/-- **Theorem 2 for Minibatch UOT under Sample-Level Integrable Lipschitz Envelope**
(`optimization.tex:25-36`, `appendix.tex:507-521`):
When $K_Y$ is convex and compact and $\|Y_{\theta_1}(\omega) - Y_{\theta_2}(\omega)\| \le
L_U(\omega) \|\theta_1 - \theta_2\|$ with $L_U \in L^1(\mu)$, the Mean Value Theorem automatically
supplies the cost-matrix Lipschitz envelope `\label{eq:integrable_condition_opt}`. -/
theorem clarkeSubdiff_expected_minibatchUOT_of_sampleLipschitz
    {m : ℕ} {E F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    (hc0 : ∀ x y, 0 ≤ c x y)
    {K_X K_Y : Set F} (hK_X : IsCompact K_X) (hK_Y : IsCompact K_Y) (hK_Y_conv : Convex ℝ K_Y)
    {X : Ω → Fin m → F} {Y : E → Ω → Fin m → F}
    {θ₀ : E} {U : Set E} (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hX_supp : ∀ ω j, X ω j ∈ K_X) (hY_supp : ∀ θ ∈ U, ∀ ω k, Y θ ω k ∈ K_Y)
    (hX_meas : ∀ j, AEStronglyMeasurable (fun ω ↦ X ω j) μ)
    (hY_meas : ∀ θ ∈ U, ∀ k, AEStronglyMeasurable (fun ω ↦ Y θ ω k) μ)
    (hY_diff : ∀ ω k, ContDiffAt ℝ 1 (fun θ ↦ Y θ ω k) θ₀)
    {L_U : Ω → ℝ} (hL_int : Integrable L_U μ) (hL_nonneg : ∀ ω, 0 ≤ L_U ω)
    (hlip_Y : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖Y θ₁ ω - Y θ₂ ω‖ ≤ L_U ω * ‖θ₁ - θ₂‖) :
    (∀ θ ∈ U, Integrable (fun ω ↦ uotValue φ τ ε (uniformWeight m) (uniformWeight m)
      (groundCostMatrix c (X ω) (Y θ ω))) μ) ∧
      IsClarkeRegularAt (fun θ ↦ -∫ ω, uotValue φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c (X ω) (Y θ ω)) ∂μ) θ₀ ∧
      clarkeSubdiff (fun θ ↦ ∫ ω, uotValue φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c (X ω) (Y θ ω)) ∂μ) θ₀ =
        MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff
          (fun θ ↦ uotValue φ τ ε (uniformWeight m) (uniformWeight m)
            (groundCostMatrix c (X ω) (Y θ ω))) θ₀) := by
  obtain ⟨_, L_c, _, hLc0, _, hfderiv_xy⟩ :=
    exists_cost_and_fderiv_bound_on_compact hc_diff hK_X hK_Y
  refine clarkeSubdiff_expected_minibatchUOT_of_compactSupport hφ hτ hε hcoerc hc_diff hc0
    hK_X hK_Y hU_open hθ₀ hX_supp hY_supp hX_meas hY_meas hY_diff
    (hL_int.const_mul L_c) (fun ω ↦ mul_nonneg hLc0 (hL_nonneg ω))
    fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ ?_
  calc ‖groundCostMatrix c (X ω) (Y θ₁ ω) - groundCostMatrix c (X ω) (Y θ₂ ω)‖
      ≤ L_c * ‖Y θ₁ ω - Y θ₂ ω‖ :=
        norm_groundCostMatrix_cross_sub_le_of_convex hc_diff hK_Y_conv hLc0 hfderiv_xy
          (hX_supp ω) (hY_supp θ₁ hθ₁ ω) (hY_supp θ₂ hθ₂ ω)
    _ ≤ L_c * (L_U ω * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left (hlip_Y θ₁ hθ₁ θ₂ hθ₂ ω) hLc0
    _ = (L_c * L_U ω) * ‖θ₁ - θ₂‖ := by ring

/-- **Theorem 2 for Minibatch Unbalanced Sinkhorn Divergence under Sample-Level Integrable
Lipschitz Envelope** (`optimization.tex:25-36`, `appendix.tex:507-521`):
When $K_Y$ is convex and compact and $\|Y_{\theta_1}(\omega) - Y_{\theta_2}(\omega)\| \le
L_U(\omega) \|\theta_1 - \theta_2\|$ with $L_U \in L^1(\mu)$, the Mean Value Theorem automatically
derives **both** the cross-cost envelope $K_U$ and the self-cost envelope $K_{YY}$ for all
$\varepsilon \ge 0$. -/
theorem clarkeSubdiff_expected_minibatchSinkhorn_of_sampleLipschitz
    {m : ℕ} {E F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    (hc0 : ∀ x y, 0 ≤ c x y) (hcdiag : ∀ x, c x x = 0)
    {K_X K_Y : Set F} (hK_X : IsCompact K_X) (hK_Y : IsCompact K_Y) (hK_Y_conv : Convex ℝ K_Y)
    {X : Ω → Fin m → F} {Y : E → Ω → Fin m → F}
    {θ₀ : E} {U : Set E} (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hX_supp : ∀ ω j, X ω j ∈ K_X) (hY_supp : ∀ θ ∈ U, ∀ ω k, Y θ ω k ∈ K_Y)
    (hX_meas : ∀ j, AEStronglyMeasurable (fun ω ↦ X ω j) μ)
    (hY_meas : ∀ θ ∈ U, ∀ k, AEStronglyMeasurable (fun ω ↦ Y θ ω k) μ)
    (hY_diff : ∀ ω k, ContDiffAt ℝ 1 (fun θ ↦ Y θ ω k) θ₀)
    {L_U : Ω → ℝ} (hL_int : Integrable L_U μ) (hL_nonneg : ∀ ω, 0 ≤ L_U ω)
    (hlip_Y : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, ‖Y θ₁ ω - Y θ₂ ω‖ ≤ L_U ω * ‖θ₁ - θ₂‖) :
    (∀ θ ∈ U, Integrable (fun ω ↦ minibatchSinkhornKernel m φ τ ε c (X ω) (Y θ ω)) μ) ∧
      IsClarkeRegularAt
        (fun θ ↦ -∫ ω, minibatchSinkhornKernel m φ τ ε c (X ω) (Y θ ω) ∂μ) θ₀ ∧
      clarkeSubdiff (fun θ ↦ ∫ ω, minibatchSinkhornKernel m φ τ ε c (X ω) (Y θ ω) ∂μ) θ₀ =
        MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff
          (fun θ ↦ minibatchSinkhornKernel m φ τ ε c (X ω) (Y θ ω)) θ₀) := by
  obtain ⟨_, L_xy, _, hLxy0, _, hfderiv_xy⟩ :=
    exists_cost_and_fderiv_bound_on_compact hc_diff hK_X hK_Y
  obtain ⟨_, L_yy, _, hLyy0, _, hfderiv_yy⟩ :=
    exists_cost_and_fderiv_bound_on_compact hc_diff hK_Y hK_Y
  refine clarkeSubdiff_expected_minibatchSinkhorn_of_compactSupport hφ hτ hε hcoerc hc_diff hc0
    hcdiag hK_X hK_Y hU_open hθ₀ hX_supp hY_supp hX_meas hY_meas hY_diff
    (hL_int.const_mul L_xy) (fun ω ↦ mul_nonneg hLxy0 (hL_nonneg ω))
    (hL_int.const_mul L_yy) (fun ω ↦ mul_nonneg hLyy0 (hL_nonneg ω))
    (fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ ?_) (fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ ?_)
  · calc ‖groundCostMatrix c (X ω) (Y θ₁ ω) - groundCostMatrix c (X ω) (Y θ₂ ω)‖
        ≤ L_xy * ‖Y θ₁ ω - Y θ₂ ω‖ :=
          norm_groundCostMatrix_cross_sub_le_of_convex hc_diff hK_Y_conv hLxy0 hfderiv_xy
            (hX_supp ω) (hY_supp θ₁ hθ₁ ω) (hY_supp θ₂ hθ₂ ω)
      _ ≤ L_xy * (L_U ω * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left (hlip_Y θ₁ hθ₁ θ₂ hθ₂ ω) hLxy0
      _ = (L_xy * L_U ω) * ‖θ₁ - θ₂‖ := by ring
  · calc ‖groundCostMatrix c (Y θ₁ ω) (Y θ₁ ω) - groundCostMatrix c (Y θ₂ ω) (Y θ₂ ω)‖
        ≤ L_yy * ‖Y θ₁ ω - Y θ₂ ω‖ :=
          norm_groundCostMatrix_self_sub_le_of_convex hc_diff hK_Y_conv hLyy0 hfderiv_yy
            (hY_supp θ₁ hθ₁ ω) (hY_supp θ₂ hθ₂ ω)
      _ ≤ L_yy * (L_U ω * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left (hlip_Y θ₁ hθ₁ θ₂ hθ₂ ω) hLyy0
      _ = (L_yy * L_U ω) * ‖θ₁ - θ₂‖ := by ring

end CompactSampleTuples

/-! ### 4. Formalization Note Counterexample (`README.md#formalization-notes` Anchor for Custom
Theorem
2) -/

section SelfCostCounterexample

private lemma entry_pos_of_mem_uotOptimalPlanSet_klFun_one {m : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P ∈ uotOptimalPlanSet klFun 1 1 (uniformWeight m) (uniformWeight m) C)
    (i₀ j₀ : Fin m) : 0 < P i₀ j₀ := by
  have hu_pos : ∀ i : Fin m, 0 < uniformWeight m i := uniformWeight_pos hm
  have hu_nn : ∀ i : Fin m, 0 ≤ uniformWeight m i := uniformWeight_nonneg m
  have hP_nn : 0 ≤ P i₀ j₀ :=
    (mem_uotAdmissiblePlanSet_iff.mp (mem_uotOptimalPlanSet_iff.mp hP).1).1 i₀ j₀
  rcases eq_or_lt_of_le hP_nn with h0 | hpos
  · exfalso
    let u := uniformWeight m
    let w : ℝ := u i₀ * u j₀
    have hw_pos : 0 < w := mul_pos (hu_pos i₀) (hu_pos j₀)
    let E : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
    have hE_nn : NonnegPlan E := fun i j ↦ by dsimp only [E]; split_ifs <;> norm_num
    have hQ_adm : ∀ δ : ℝ, 0 ≤ δ → P + δ • E ∈ uotAdmissiblePlanSet klFun 1 1 u u :=
      fun δ hδ ↦ by
        rw [uotAdmissiblePlanSet_of_pos klFun 1 1 hu_pos hu_pos]
        exact fun i j ↦ add_nonneg (hP.1.1 i j) (mul_nonneg hδ (hE_nn i j))
    let f_rem : Matrix (Fin m) (Fin m) ℝ → ℝ := fun Q ↦ uotEnergy klFun 1 0 u u C Q
    have hf_cvx : ConvexOn ℝ (uotAdmissiblePlanSet klFun 1 1 u u) f_rem := by
      have hadm_sub : uotAdmissiblePlanSet klFun 1 1 u u ⊆ uotAdmissiblePlanSet klFun 1 0 u u := by
        rw [uotAdmissiblePlanSet_of_pos klFun 1 1 hu_pos hu_pos,
          uotAdmissiblePlanSet_of_pos klFun 1 0 hu_pos hu_pos]
      exact (convexOn_uotEnergy isEntropyGenerator_klFun zero_le_one le_rfl hu_nn hu_nn C).subset
        hadm_sub (convex_uotAdmissiblePlanSet klFun 1 1 u u)
    let S : ℝ := |f_rem (P + (1 : ℝ) • E) - f_rem P| + 2
    let δ : ℝ := min (1 / 2) (w * Real.exp (-S))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (mul_pos hw_pos (Real.exp_pos _))
    have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hrem_le : f_rem (P + δ • E) - f_rem P ≤ δ * (f_rem (P + (1 : ℝ) • E) - f_rem P) := by
      have hcomb : P + δ • E = (1 - δ) • P + δ • (P + (1 : ℝ) • E) := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hle := hf_cvx.2 hP.1 (hQ_adm 1 zero_le_one)
        (sub_nonneg.mpr hδ_lt_one.le) hδ_pos.le (sub_add_cancel 1 δ)
      rw [← hcomb] at hle; simp only [smul_eq_mul] at hle; linarith
    have hkl_diff : planKLDiv u u (P + δ • E) - planKLDiv u u P =
        δ * Real.log (δ / w) - δ := by
      rw [planKLDiv_def, planKLDiv_def, ← Finset.sum_sub_distrib]
      have hterm1 (i : Fin m) :
          (∑ j : Fin m, (klFun ((P + δ • E) i j / (u i * u j)) * (u i * u j) -
            klFun (P i j / (u i * u j)) * (u i * u j))) =
          if i = i₀ then δ * Real.log (δ / w) - δ else 0 := by
        by_cases hi : i = i₀
        · rw [ite_eq_left hi, hi]
          have hterm2 (j : Fin m) :
              klFun ((P + δ • E) i₀ j / (u i₀ * u j)) * (u i₀ * u j) -
                klFun (P i₀ j / (u i₀ * u j)) * (u i₀ * u j) =
              if j = j₀ then δ * Real.log (δ / w) - δ else 0 := by
            by_cases hj : j = j₀
            · rw [ite_eq_left hj, hj]
              change klFun ((P i₀ j₀ + δ * (if i₀ = i₀ ∧ j₀ = j₀ then 1 else 0)) / w) * w -
                klFun (P i₀ j₀ / w) * w = _
              rw [ite_eq_left ⟨rfl, rfl⟩, ← h0, zero_add, zero_div, klFun_zero, one_mul, mul_one,
                klFun_apply]
              field_simp [hw_pos.ne']; ring
            · rw [ite_eq_right hj]
              change klFun ((P i₀ j + δ * (if i₀ = i₀ ∧ j = j₀ then 1 else 0)) /
                (u i₀ * u j)) * (u i₀ * u j) - _ = 0
              rw [ite_eq_right (fun h ↦ hj h.2), mul_zero, add_zero, sub_self]
          simp_rw [hterm2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · rw [ite_eq_right hi]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          change klFun ((P i j + δ * (if i = i₀ ∧ j = j₀ then 1 else 0)) / (u i * u j)) *
            (u i * u j) - _ = 0
          rw [ite_eq_right (fun h ↦ hi h.1), mul_zero, add_zero, sub_self]
      simp_rw [← Finset.sum_sub_distrib, hterm1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have henergy_diff : uotEnergy klFun 1 1 u u C (P + δ • E) - uotEnergy klFun 1 1 u u C P =
        (f_rem (P + δ • E) - f_rem P) + (planKLDiv u u (P + δ • E) - planKLDiv u u P) := by
      simp only [f_rem, uotEnergy_def]; ring
    have hlog_le : Real.log (δ / w) ≤ -S := by
      have hδw : δ / w ≤ Real.exp (-S) := by
        rw [div_le_iff₀ hw_pos, mul_comm]; exact min_le_right _ _
      exact (Real.log_le_log (div_pos hδ_pos hw_pos) hδw).trans_eq (Real.log_exp (-S))
    have hlt_S : f_rem (P + (1 : ℝ) • E) - f_rem P ≤ S - 2 := by
      dsimp only [S]; linarith [le_abs_self (f_rem (P + (1 : ℝ) • E) - f_rem P)]
    have hneg : uotEnergy klFun 1 1 u u C (P + δ • E) - uotEnergy klFun 1 1 u u C P < 0 := by
      rw [henergy_diff, hkl_diff]
      have h1 : δ * (f_rem (P + (1 : ℝ) • E) - f_rem P) ≤ δ * (S - 2) :=
        mul_le_mul_of_nonneg_left hlt_S hδ_pos.le
      have h2 : δ * Real.log (δ / w) ≤ δ * (-S) :=
        mul_le_mul_of_nonneg_left hlog_le hδ_pos.le
      linarith
    have hmin : uotEnergy klFun 1 1 u u C P ≤ uotEnergy klFun 1 1 u u C (P + δ • E) :=
      hP.2 (hQ_adm δ hδ_pos.le)
    linarith
  · exact hpos

/-- **Formalization Note Counterexample (`README.md#formalization-notes` Anchor for Custom
Theorem 2)**:
In `arXiv:2103.03606v1`, Custom Theorem 2 (`appendix.tex:507-517`) states the integrable Lipschitz
condition Eq. `\label{eq:integrable_condition_opt}` solely on the cross-cost matrix
$\|C(X(\omega), Y_{\theta_1}(\omega)) - C(X(\omega), Y_{\theta_2}(\omega))\| \le
K_U(\omega)\|\theta_1 - \theta_2\|$, even when $h = S_\phi^{\tau, \varepsilon}$.
Here $m = 2$, $E = \mathbb{R}$, $F = \mathbb{R} \times \mathbb{R}$, $\Omega = \mathbb{N}$ with
geometric probability measure $\mu(\{n\}) = 2^{-(n+1)}$, $c(p, q) = \|p - q\|_2^2$,
$X_n \equiv (0, 0) \in K_X = \{(0, 0)\}$, and $Y_{\theta, n, 0} = (1, 0)$,
$Y_{\theta, n, 1} = (-\sin(4^n \theta), \cos(4^n \theta))$ on the compact unit circle $K_Y$:
1. Every standing and local hypothesis of Custom Theorem 2 holds on $U = \mathbb{R}$ at
   $\theta_0 = 0$ with $K_U \equiv 0 \in L^1(\mu)$, because $C(X_n, Y_{\theta, n})$ is identically
   the constant all-ones matrix;
2. $\omega \mapsto S_{\mathrm{klFun}}^{1, 1}(\uu_2, \uu_2, C(X(\omega), Y_\theta(\omega)), \dots)$
   is $\mu$-integrable for every $\theta \in \mathbb{R}$;
3. Yet at $\theta_0 = 0$, the unique pointwise generalized gradient $\xi_n \in
   \partial_\theta S_{\mathrm{klFun}}^{1, 1}(0)$ satisfies $\xi_n(1) = -(P^*_{0, 1} + P^*_{1, 0})
   4^n$ with $P^*_{0, 1} + P^*_{1, 0} > 0$, so $n \mapsto \xi_n(1)$ is **not** $\mu$-integrable and
   both `MeasureTheory.aumannIntegral` and `aumannSubdiffIntegral` are empty. -/
theorem customTheorem2_sinkhorn_self_cost_counterexample :
    let μ : Measure ℕ := Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n
    let c : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q ↦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
    let K_X : Set (ℝ × ℝ) := {(0, 0)}
    let K_Y : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
    let X : ℕ → Fin 2 → ℝ × ℝ := fun _ _ ↦ (0, 0)
    let Y : ℝ → ℕ → Fin 2 → ℝ × ℝ := fun θ n k ↦
      if k = 0 then (1, 0) else (-Real.sin ((4 : ℝ) ^ n * θ), Real.cos ((4 : ℝ) ^ n * θ))
    let f : ℝ → ℕ → ℝ := fun θ n ↦ minibatchSinkhornKernel 2 klFun 1 1 c (X n) (Y θ n)
    IsProbabilityMeasure μ ∧
      ContDiff ℝ 1 (Function.uncurry c) ∧
      (∀ p q, 0 ≤ c p q) ∧
      (∀ p q, c p q = c q p) ∧
      (∀ p, c p p = 0) ∧
      IsCompact K_X ∧
      IsCompact K_Y ∧
      (∀ n j, X n j ∈ K_X) ∧
      (∀ θ n k, Y θ n k ∈ K_Y) ∧
      (∀ n k, ContDiff ℝ 1 (fun θ ↦ Y θ n k)) ∧
      Integrable (fun _ : ℕ ↦ (0 : ℝ)) μ ∧
      (∀ θ₁ θ₂ : ℝ, ∀ n : ℕ,
        ‖groundCostMatrix c (X n) (Y θ₁ n) - groundCostMatrix c (X n) (Y θ₂ n)‖ ≤
          (0 : ℝ) * ‖θ₁ - θ₂‖) ∧
      (∀ θ : ℝ, Integrable (f θ) μ) ∧
      (∃ ξ : ℕ → ℝ →L[ℝ] ℝ,
        (∀ n, clarkeSubdiff (fun θ ↦ f θ n) 0 = {ξ n}) ∧
        ¬ Integrable (fun n ↦ ξ n 1) μ) ∧
      MeasureTheory.aumannIntegral μ (fun n ↦ clarkeSubdiff (fun θ ↦ f θ n) 0) = ∅ ∧
      aumannSubdiffIntegral f 0 μ = ∅ := by
  intro μ c K_X K_Y X Y f
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, pow_succ, ENNReal.tsum_mul_right]
    have htsum : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) = 2 := by simp [one_div]
    rw [htsum, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let _ : IsProbabilityMeasure μ := hprob
  have hc_diff : ContDiff ℝ 1 (Function.uncurry c) := by
    change ContDiff ℝ 1 (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2)
    fun_prop
  have hc0 : ∀ p q, 0 ≤ c p q := fun p q ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcsym : ∀ p q, c p q = c q p := fun p q ↦ by dsimp [c]; ring
  have hcdiag : ∀ p, c p p = 0 := fun p ↦ by dsimp [c]; ring
  have hKX : IsCompact K_X := isCompact_singleton
  have hKY : IsCompact K_Y := by
    refine (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
      (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    change max |p.1| |p.2| ≤ 1
    have hp_eq : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    have hp1 : |p.1| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2])
      zero_le_one)
    have hp2 : |p.2| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.1])
      zero_le_one)
    exact max_le hp1 hp2
  have hX_supp : ∀ n j, X n j ∈ K_X := fun _ _ ↦ rfl
  have hY_supp : ∀ θ n k, Y θ n k ∈ K_Y := fun θ n k ↦ by
    dsimp only [Y, K_Y]
    split_ifs
    · norm_num
    · rw [mem_ofPred_eq, neg_sq]
      exact Real.sin_sq_add_cos_sq ((4 : ℝ) ^ n * θ)
  have hY_diff : ∀ n k, ContDiff ℝ 1 (fun θ ↦ Y θ n k) := fun n k ↦ by
    dsimp only [Y]
    split_ifs
    · exact contDiff_const
    · fun_prop
  have hC_xy_one : ∀ θ n j k, groundCostMatrix c (X n) (Y θ n) j k = 1 := fun θ n j k ↦ by
    have hy : (Y θ n k).1 ^ 2 + (Y θ n k).2 ^ 2 = 1 := hY_supp θ n k
    rw [groundCostMatrix_apply]
    dsimp only [c, X]
    linarith
  have hlip_xy : ∀ θ₁ θ₂ : ℝ, ∀ n : ℕ,
      ‖groundCostMatrix c (X n) (Y θ₁ n) - groundCostMatrix c (X n) (Y θ₂ n)‖ ≤
        (0 : ℝ) * ‖θ₁ - θ₂‖ := fun θ₁ θ₂ n ↦ by
    have hsub : groundCostMatrix c (X n) (Y θ₁ n) - groundCostMatrix c (X n) (Y θ₂ n) = 0 := by
      ext j k
      change groundCostMatrix c (X n) (Y θ₁ n) j k - groundCostMatrix c (X n) (Y θ₂ n) j k = 0
      rw [hC_xy_one, hC_xy_one, sub_self]
    rw [hsub, norm_zero, zero_mul]
  have hf_int : ∀ θ : ℝ, Integrable (f θ) μ := fun θ ↦ by
    obtain ⟨M_xy, _, _, _, hM_xy, _⟩ := exists_cost_and_fderiv_bound_on_compact hc_diff hKX hKY
    obtain ⟨M_xx, _, _, _, hM_xx, _⟩ := exists_cost_and_fderiv_bound_on_compact hc_diff hKX hKX
    obtain ⟨M_yy, _, _, _, hM_yy, _⟩ := exists_cost_and_fderiv_bound_on_compact hc_diff hKY hKY
    let M : ℝ := max M_xy (max M_xx M_yy)
    have hint := integrable_unbalancedSinkhornDiv_of_bounded
      (μ := μ) (M := M) isEntropyGenerator_klFun zero_le_one zero_le_one (Or.inr zero_lt_one)
      (uniformWeight_nonneg 2) (uniformWeight_nonneg 2)
      AEStronglyMeasurable.of_discrete
      (Eventually.of_forall fun n ↦ ⟨fun j k ↦ hc0 _ _,
        fun j k ↦ ((le_abs_self _).trans (hM_xy _ (hX_supp n j) _ (hY_supp θ n k))).trans
          (le_max_left _ _)⟩)
      AEStronglyMeasurable.of_discrete
      (Eventually.of_forall fun n ↦ ⟨fun i i' ↦ hc0 _ _,
        fun i i' ↦ ((le_abs_self _).trans (hM_xx _ (hX_supp n i) _ (hX_supp n i'))).trans
          ((le_max_left _ _).trans (le_max_right _ _))⟩)
      AEStronglyMeasurable.of_discrete
      (Eventually.of_forall fun n ↦ ⟨fun j j' ↦ hc0 _ _,
        fun j j' ↦ ((le_abs_self _).trans (hM_yy _ (hY_supp θ n j) _ (hY_supp θ n j'))).trans
          ((le_max_right _ _).trans (le_max_right _ _))⟩)
    exact hint
  let C_xy0 : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let C_xx0 : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  let Y0_base : Fin 2 → ℝ × ℝ := fun k ↦ if k = 0 then (1, 0) else (0, 1)
  let C_yy0 : Matrix (Fin 2) (Fin 2) ℝ := groundCostMatrix c Y0_base Y0_base
  have hY0_eq : ∀ n : ℕ, Y 0 n = Y0_base := fun n ↦ by
    ext k <;> dsimp [Y, Y0_base] <;> split_ifs <;> simp
  have hu2 : ∀ i : Fin 2, 0 ≤ uniformWeight 2 i := uniformWeight_nonneg 2
  obtain ⟨P_xy, hP_xy, _⟩ := existsUnique_mem_uotOptimalPlanSet_of_eps_pos
    isEntropyGenerator_klFun zero_le_one zero_lt_one hu2 hu2 C_xy0
  obtain ⟨P_xx, hP_xx, _⟩ := existsUnique_mem_uotOptimalPlanSet_of_eps_pos
    isEntropyGenerator_klFun zero_le_one zero_lt_one hu2 hu2 C_xx0
  obtain ⟨P_yy, hP_yy, _⟩ := existsUnique_mem_uotOptimalPlanSet_of_eps_pos
    isEntropyGenerator_klFun zero_le_one zero_lt_one hu2 hu2 C_yy0
  have hP_yy_pos : 0 < P_yy 0 1 + P_yy 1 0 :=
    add_pos (entry_pos_of_mem_uotOptimalPlanSet_klFun_one (by norm_num) hP_yy 0 1)
      (entry_pos_of_mem_uotOptimalPlanSet_klFun_one (by norm_num) hP_yy 1 0)
  let D_yy : Fin 2 → Fin 2 → ℝ := fun j k ↦
    if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then 2 else 0
  let C'_yy : ℕ → ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := fun n ↦
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (((4 : ℝ) ^ n) * D_yy j k)
  have hC_yy_deriv : ∀ n : ℕ, HasStrictFDerivAt (fun θ ↦ groundCostMatrix c (Y θ n) (Y θ n))
      (C'_yy n) 0 := fun n ↦ by
    rw [show (fun θ ↦ groundCostMatrix c (Y θ n) (Y θ n)) =
        fun θ j k ↦ c (Y θ n j) (Y θ n k) by
      ext θ j k; exact groundCostMatrix_apply c (Y θ n) (Y θ n) j k]
    refine hasStrictFDerivAt_pi.mpr fun j ↦ hasStrictFDerivAt_pi.mpr fun k ↦ ?_
    have hlin : HasStrictDerivAt (fun θ : ℝ ↦ (4 : ℝ) ^ n * θ) ((4 : ℝ) ^ n) 0 := by
      simpa using (hasStrictDerivAt_id (0 : ℝ)).const_mul ((4 : ℝ) ^ n)
    have hdsin : HasStrictDerivAt (fun θ : ℝ ↦ 2 + 2 * Real.sin ((4 : ℝ) ^ n * θ))
        (2 * (4 : ℝ) ^ n) 0 := by
      have hcomp := (Real.hasStrictDerivAt_sin ((4 : ℝ) ^ n * 0)).comp (0 : ℝ) hlin
      exact ((hasStrictDerivAt_const (0 : ℝ) (2 : ℝ)).add (hcomp.const_mul 2)).congr_deriv
        (by simp [Real.cos_zero])
    have hsin01 : (fun θ : ℝ ↦ c (Y θ n 0) (Y θ n 1)) =
        fun θ ↦ 2 + 2 * Real.sin ((4 : ℝ) ^ n * θ) := by
      ext θ; dsimp only [c, Y]
      rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      linarith [Real.sin_sq_add_cos_sq ((4 : ℝ) ^ n * θ)]
    fin_cases j <;> fin_cases k
    · change HasStrictFDerivAt (fun θ : ℝ ↦ c (Y θ n 0) (Y θ n 0))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((4 : ℝ) ^ n * D_yy 0 0)) 0
      rw [show (fun θ : ℝ ↦ c (Y θ n 0) (Y θ n 0)) = fun _ ↦ 0 from funext fun _ ↦ hcdiag _]
      exact (hasStrictFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).congr_fderiv (by ext; simp [D_yy])
    · change HasStrictFDerivAt (fun θ : ℝ ↦ c (Y θ n 0) (Y θ n 1))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((4 : ℝ) ^ n * D_yy 0 1)) 0
      rw [hsin01]
      exact hdsin.hasStrictFDerivAt.congr_fderiv (by ext; simp [D_yy]; ring)
    · change HasStrictFDerivAt (fun θ : ℝ ↦ c (Y θ n 1) (Y θ n 0))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((4 : ℝ) ^ n * D_yy 1 0)) 0
      rw [show (fun θ : ℝ ↦ c (Y θ n 1) (Y θ n 0)) = fun θ ↦ c (Y θ n 0) (Y θ n 1) from
        funext fun θ ↦ hcsym _ _, hsin01]
      exact hdsin.hasStrictFDerivAt.congr_fderiv (by ext; simp [D_yy]; ring)
    · change HasStrictFDerivAt (fun θ : ℝ ↦ c (Y θ n 1) (Y θ n 1))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((4 : ℝ) ^ n * D_yy 1 1)) 0
      rw [show (fun θ : ℝ ↦ c (Y θ n 1) (Y θ n 1)) = fun _ ↦ 0 from funext fun _ ↦ hcdiag _]
      exact (hasStrictFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).congr_fderiv (by ext; simp [D_yy])
  let ξ : ℕ → ℝ →L[ℝ] ℝ := fun n ↦ -((1 / 2 : ℝ) • planCostPullbackCLM P_yy (C'_yy n))
  have hsub_n : ∀ n : ℕ, clarkeSubdiff (fun θ ↦ f θ n) 0 = {ξ n} := fun n ↦ by
    have hxy_const : (fun θ : ℝ ↦ groundCostMatrix c (X n) (Y θ n)) = fun _ ↦ C_xy0 := by
      ext θ j k; exact hC_xy_one θ n j k
    have hxy_0 : groundCostMatrix c (X n) (Y 0 n) = C_xy0 := congrFun hxy_const 0
    have hxx_const : groundCostMatrix c (X n) (X n) = C_xx0 := by
      ext i i'; simp [groundCostMatrix_apply, X, c, C_xx0]
    have hyy_0 : groundCostMatrix c (Y 0 n) (Y 0 n) = C_yy0 := by rw [hY0_eq n]
    have hS := (isClarkeRegularAt_unbalancedSinkhornDiv_comp_of_eps_pos
      isEntropyGenerator_klFun zero_le_one zero_lt_one hu2 hu2
      (hxy_const ▸ hasStrictFDerivAt_const (𝕜 := ℝ) C_xy0 (0 : ℝ))
      (fun j k ↦ by rw [hC_xy_one]; exact zero_le_one)
      (hasStrictFDerivAt_const (𝕜 := ℝ) (groundCostMatrix c (X n) (X n)) (0 : ℝ))
      (fun i i' ↦ hc0 _ _) (hC_yy_deriv n) (fun j j' ↦ hc0 _ _)
      (hxy_0.symm ▸ hP_xy) (hxx_const.symm ▸ hP_xx) (hyy_0.symm ▸ hP_yy)).2.2
    rw [planCostPullbackCLM_zero_right, planCostPullbackCLM_zero_right, smul_zero, sub_zero,
      zero_sub] at hS
    exact hS
  have hξ_val : ∀ n : ℕ, ξ n 1 = -(P_yy 0 1 + P_yy 1 0) * (4 : ℝ) ^ n := fun n ↦ by
    have hpair : planCostPullbackCLM P_yy (C'_yy n) 1 =
        (P_yy 0 1 + P_yy 1 0) * (2 * (4 : ℝ) ^ n) := by
      rw [planCostPullbackCLM_apply, transportPairing_def, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have h_entry (j k : Fin 2) : C'_yy n 1 j k = (4 : ℝ) ^ n * D_yy j k := by
        change ((ContinuousLinearMap.id ℝ ℝ).smulRight ((4 : ℝ) ^ n * D_yy j k)) 1 = _; simp
      rw [h_entry 0 0, h_entry 0 1, h_entry 1 0, h_entry 1 1]; dsimp only [D_yy]; norm_num; ring
    change -((1 / 2 : ℝ) * planCostPullbackCLM P_yy (C'_yy n) 1) = _; rw [hpair]; ring
  have hnot_int : ¬ Integrable (fun n : ℕ ↦ ξ n 1) μ := by
    intro hint
    have hsum : Summable (fun n : ℕ ↦ (((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal) * ‖ξ n 1‖) :=
      MeasureTheory.Integrable.summable_of_dirac (f := fun n : ℕ ↦ ξ n 1)
        (x := id) (c := fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) hint
    have hlim0 := hsum.tendsto_atTop_zero
    let c₀ : ℝ := (P_yy 0 1 + P_yy 1 0) / 2
    have hc₀_pos : 0 < c₀ := div_pos hP_yy_pos zero_lt_two
    have hge : ∀ n : ℕ, c₀ ≤ (((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal) * ‖ξ n 1‖ := fun n ↦ by
      have htoReal : ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
        rw [ENNReal.toReal_pow, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
      have hnorm : ‖ξ n 1‖ = (P_yy 0 1 + P_yy 1 0) * (4 : ℝ) ^ n := by
        rw [hξ_val n, Real.norm_eq_abs, neg_mul, abs_neg,
          abs_of_pos (mul_pos hP_yy_pos (by positivity))]
      rw [htoReal, hnorm]
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hid : ((1 / 2 : ℝ) ^ (n + 1)) * ((P_yy 0 1 + P_yy 1 0) * (4 : ℝ) ^ n) =
          c₀ * (2 : ℝ) ^ n := by
        dsimp only [c₀]
        rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        have h2n : ((1 / 2 : ℝ) ^ n) * ((2 : ℝ) ^ n) = 1 := by rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ n * (1 / 2) * ((P_yy 0 1 + P_yy 1 0) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n))
            = (((1 / 2 : ℝ) ^ n) * ((2 : ℝ) ^ n)) *
                ((P_yy 0 1 + P_yy 1 0) / 2 * (2 : ℝ) ^ n) := by ring
          _ = ((P_yy 0 1 + P_yy 1 0) / 2) * (2 : ℝ) ^ n := by rw [h2n, one_mul]
      rw [hid]; nlinarith
    linarith [ge_of_tendsto hlim0 (Eventually.of_forall hge)]
  have haum_empty : aumannSubdiffIntegral f 0 μ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro Ξ hΞ
    rcases mem_aumannSubdiffIntegral_iff.mp hΞ with ⟨η, hη_ae, hη_int, _⟩
    have hsingle : ∀ n : ℕ, μ {n} ≠ 0 := fun n ↦ by
      have hle_m : ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n ≤ μ :=
        Measure.le_sum (fun k : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (k + 1)) • Measure.dirac k) n
      have hge : ((1 / 2 : ℝ≥0∞) ^ (n + 1)) ≤ μ {n} := by
        simpa [smul_apply] using hle_m {n}
      exact ne_of_gt (lt_of_lt_of_le (ENNReal.pow_pos (by norm_num) _) hge)
    have hη_all : ∀ n : ℕ, η n = ξ n := fun n ↦ by
      by_contra hne
      have h0 : μ {k | η k ∉ clarkeSubdiff (fun θ ↦ f θ k) 0} = 0 := hη_ae
      have hsub : ({n} : Set ℕ) ⊆ {k | η k ∉ clarkeSubdiff (fun θ ↦ f θ k) 0} := by
        intro k hk
        rw [Set.mem_singleton_iff] at hk; subst hk
        rw [mem_ofPred_eq, hsub_n k, Set.mem_singleton_iff]
        exact hne
      exact hsingle n (measure_mono_null hsub h0)
    have hint1 := hη_int 1
    simp_rw [hη_all] at hint1
    exact hnot_int hint1
  have haum_can_empty :
      MeasureTheory.aumannIntegral μ (fun n ↦ clarkeSubdiff (fun θ ↦ f θ n) 0) = ∅ :=
    Set.eq_empty_of_subset
      ((aumannIntegral_clarkeSubdiff_subset_aumannSubdiffIntegral f 0 μ).trans haum_empty.subset)
      rfl
  exact ⟨hprob, hc_diff, hc0, hcsym, hcdiag, hKX, hKY, hX_supp, hY_supp, hY_diff,
    integrable_zero _ _ _, hlip_xy, hf_int, ⟨ξ, hsub_n, hnot_int⟩, haum_can_empty, haum_empty⟩

end SelfCostCounterexample

/-! ### 5. Joint Non-Vacuity Witness for Theorem 2 (`m = 2`, `ε = 0` and `ε = 1`) -/

section NonVacuityWitness

/-- **Joint Non-Vacuity Witness for Theorem 2 / Custom Theorem 2**:
Simultaneously instantiates all hypotheses and conclusions of Theorem 2 on a genuine non-Dirac
probability space $(\mathrm{Bool}, \frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}})$ for minibatch size $m = 2$, $E = F = \mathbb{R}$, squared
Euclidean cost $c(x, y) = (x - y)^2$, $\phi = \mathrm{klFun}$, $\tau = 1$, convex compact supports
$K_X = [-1, 1]$ and $K_Y = [-2, 2]$, and **both** the unregularized ($\varepsilon = 0$) and
entropically regularized ($\varepsilon = 1$) regimes for UOT and Unbalanced Sinkhorn Divergence. -/
theorem theorem2_joint_nonvacuity_witness :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let c : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2
    let X : Bool → Fin 2 → ℝ := fun b j ↦ if b then (j : ℝ) else -(j : ℝ)
    let Y : ℝ → Bool → Fin 2 → ℝ := fun θ b k ↦
      if b then θ + (k : ℝ) * (1 / 2) else θ - (k : ℝ) * (1 / 2)
    IsProbabilityMeasure μ ∧
      μ {false} = (1 / 2 : ℝ≥0∞) ∧
      μ {true} = (1 / 2 : ℝ≥0∞) ∧
      (∀ ε ∈ ({0, 1} : Set ℝ),
        (∀ θ ∈ Set.Ioo (-1 : ℝ) 1,
          Integrable (fun b ↦ uotValue klFun 1 ε (uniformWeight 2) (uniformWeight 2)
            (groundCostMatrix c (X b) (Y θ b))) μ ∧
          Integrable (fun b ↦ minibatchSinkhornKernel 2 klFun 1 ε c (X b) (Y θ b)) μ) ∧
        IsClarkeRegularAt (fun θ ↦ -∫ b, uotValue klFun 1 ε (uniformWeight 2) (uniformWeight 2)
          (groundCostMatrix c (X b) (Y θ b)) ∂μ) 0 ∧
        clarkeSubdiff (fun θ ↦ ∫ b, uotValue klFun 1 ε (uniformWeight 2) (uniformWeight 2)
          (groundCostMatrix c (X b) (Y θ b)) ∂μ) 0 =
          MeasureTheory.aumannIntegral μ (fun b ↦ clarkeSubdiff
            (fun θ ↦ uotValue klFun 1 ε (uniformWeight 2) (uniformWeight 2)
              (groundCostMatrix c (X b) (Y θ b))) 0) ∧
        IsClarkeRegularAt
          (fun θ ↦ -∫ b, minibatchSinkhornKernel 2 klFun 1 ε c (X b) (Y θ b) ∂μ) 0 ∧
        clarkeSubdiff (fun θ ↦ ∫ b, minibatchSinkhornKernel 2 klFun 1 ε c (X b) (Y θ b) ∂μ) 0 =
          MeasureTheory.aumannIntegral μ (fun b ↦ clarkeSubdiff
            (fun θ ↦ minibatchSinkhornKernel 2 klFun 1 ε c (X b) (Y θ b)) 0)) := by
  intro μ c X Y
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let _ : IsProbabilityMeasure μ := hprob
  have hfalse : μ {false} = (1 / 2 : ℝ≥0∞) := by simp [μ]
  have htrue : μ {true} = (1 / 2 : ℝ≥0∞) := by simp [μ]
  have hc_diff : ContDiff ℝ 1 (Function.uncurry c) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2); fun_prop
  have hc0 : ∀ x y, 0 ≤ c x y := fun x y ↦ sq_nonneg _
  have hcdiag : ∀ x, c x x = 0 := fun x ↦ by dsimp [c]; ring
  have hX_supp : ∀ b j, X b j ∈ Set.Icc (-1 : ℝ) 1 := fun b j ↦ by
    fin_cases b <;> fin_cases j <;> norm_num [X]
  have hY_supp : ∀ θ ∈ Set.Ioo (-1 : ℝ) 1, ∀ b k, Y θ b k ∈ Set.Icc (-2 : ℝ) 2 := by
    intro θ hθ b k
    rcases hθ with ⟨h1, h2⟩
    fin_cases b <;> fin_cases k <;> simp only [Y, Set.mem_Icc] <;> constructor <;> norm_num <;>
      linarith
  have hX_meas : ∀ j, AEStronglyMeasurable (fun b ↦ X b j) μ :=
    fun _ ↦ AEStronglyMeasurable.of_discrete
  have hY_meas : ∀ θ ∈ Set.Ioo (-1 : ℝ) 1, ∀ k, AEStronglyMeasurable (fun b ↦ Y θ b k) μ :=
    fun _ _ _ ↦ AEStronglyMeasurable.of_discrete
  have hY_diff : ∀ b k, ContDiffAt ℝ 1 (fun θ ↦ Y θ b k) 0 := fun b k ↦ by
    dsimp only [Y]; split_ifs <;> fun_prop
  have hlip_Y : ∀ θ₁ ∈ Set.Ioo (-1 : ℝ) 1, ∀ θ₂ ∈ Set.Ioo (-1 : ℝ) 1, ∀ b,
      ‖Y θ₁ b - Y θ₂ b‖ ≤ (1 : ℝ) * ‖θ₁ - θ₂‖ := fun θ₁ _ θ₂ _ b ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    have hdiff_eq : (Y θ₁ b - Y θ₂ b) k = θ₁ - θ₂ := by
      dsimp only [Pi.sub_apply, Y]; split_ifs <;> ring
    rw [hdiff_eq]
  refine ⟨hprob, hfalse, htrue, fun ε hε_set ↦ ?_⟩
  have hε0 : 0 ≤ ε := by
    rcases hε_set with rfl | rfl <;> norm_num
  have hcoerc : (0 < (1 : ℝ) ∧ 0 < recessionConstant klFun) ∨ 0 < ε :=
    Or.inl ⟨zero_lt_one, by rw [recessionConstant_klFun]; simp⟩
  have huot := clarkeSubdiff_expected_minibatchUOT_of_sampleLipschitz
    (μ := μ) isEntropyGenerator_klFun zero_le_one hε0 hcoerc hc_diff hc0
    isCompact_Icc isCompact_Icc (convex_Icc (-2 : ℝ) 2)
    isOpen_Ioo ⟨by norm_num, by norm_num⟩ hX_supp hY_supp hX_meas hY_meas hY_diff
    (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one) hlip_Y
  have hsink := clarkeSubdiff_expected_minibatchSinkhorn_of_sampleLipschitz
    (μ := μ) isEntropyGenerator_klFun zero_le_one hε0 hcoerc hc_diff hc0 hcdiag
    isCompact_Icc isCompact_Icc (convex_Icc (-2 : ℝ) 2)
    isOpen_Ioo ⟨by norm_num, by norm_num⟩ hX_supp hY_supp hX_meas hY_meas hY_diff
    (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one) hlip_Y
  exact ⟨fun θ hθ ↦ ⟨huot.1 θ hθ, hsink.1 θ hθ⟩, huot.2.1, huot.2.2, hsink.2.1, hsink.2.2⟩

end NonVacuityWitness

end Papers.arxiv_2103_03606
