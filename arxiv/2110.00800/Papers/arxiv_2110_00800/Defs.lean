module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Performative.Stability
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Problem Formulation, Controlled Markov SA, Path-Space Realization, and Assumptions

Core definitions, canonical path-space realization, and problem assumptions for Qiang Li and
Hoi-To Wai, *"State Dependent Performative Prediction with Stochastic Approximation"*
(`arXiv:2110.00800v1`):

1. **Controlled Markov kernel expectations and Algorithm 1**:
   - `sliceKernel`: frozen-parameter Markov transition kernel $\mathrm{P}_\theta(z, \cdot) =
     \mathrm{P}(\theta, z)$ from a joint controlled kernel `P : Kernel (E × Z) Z`.
   - `kernelExpect`: Markov transition expectation $(\mathrm{P} h)(z) = \int_Z h(z')\,
     \mathrm{d}(\mathrm{P}(z))(z')$.
   - `saStep`: one-step stochastic approximation update $\theta - \gamma \nabla \ell(\theta; z')$.
   - `IsControlledMarkovSA`: adapted coupled learner-agent process $(\theta_k, z_k)_{k \ge 0}$ on
     a filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_k)_{k \ge 0}, \mathbb{P})$
     driven by a controlled Markov kernel `P : Kernel (E × Z) Z`, conditional event-probability
     and real
     expectation disintegration theorems (`measure_inter_preimage_succ`, `integral_step_real`,
     `integral_inner_poisson_diff_eq_zero`), and unconditional Ionescu–Tulcea path-space
     realization (`exists_isControlledMarkovSA`).
2. **Assumptions 1–6 and 2'–3'**:
   - `IsStronglyConvexLoss`, `IsJointLipschitzGrad`,
     `IsLocallyBoundedGradNoise`, `IsPoissonSolution` and
     `IsFullPoissonSolution`,
     `IsSmoothPoissonKernel`,
     `Performative.IsEpsilonSensitive`, `HasLocallyBoundedPoisson`,
     `HasUniformlyBoundedPoisson`, and `IsUniformlyBoundedGradNoise`.
   - Unconditional derivation of the stochastic-gradient linear-growth bound in `\label{eq:corr}`
     from Assumptions 1, 2, and 3 (`norm_gradL_le_linear_growth`).

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.sliceKernel`, `Papers.arxiv_2110_00800.kernelExpect`,
  `Papers.arxiv_2110_00800.saStep`, `Papers.arxiv_2110_00800.IsControlledMarkovSA`,
  `Papers.arxiv_2110_00800.IsControlledMarkovSA.integral_step_real`,
  `Papers.arxiv_2110_00800.IsControlledMarkovSA.integral_inner_poisson_diff_eq_zero`,
  `Papers.arxiv_2110_00800.exists_isControlledMarkovSA`.
- `Papers.arxiv_2110_00800.IsStronglyConvexLoss`,
  `Papers.arxiv_2110_00800.IsJointLipschitzGrad`,
  `Papers.arxiv_2110_00800.IsLocallyBoundedGradNoise`,
  `Papers.arxiv_2110_00800.IsPoissonSolution`,
  `Papers.arxiv_2110_00800.IsFullPoissonSolution`,
  `Papers.arxiv_2110_00800.IsSmoothPoissonKernel`,
  `Papers.arxiv_2110_00800.HasLocallyBoundedPoisson`,
  `Papers.arxiv_2110_00800.HasUniformlyBoundedPoisson`,
  `Papers.arxiv_2110_00800.IsUniformlyBoundedGradNoise`,
  `Papers.arxiv_2110_00800.norm_gradL_le_linear_growth`.

## Source correspondence

- `main.tex`:
  - Lines 156–198, 206–270: `Performative.performativeRisk`, `Performative.IsPerformativeStable`,
    `sliceKernel`, `kernelExpect`, `saStep`, `IsControlledMarkovSA`,
    `exists_isControlledMarkovSA`.
  - Lines 333–408, 469–471: `Performative.decoupledRisk`,
    `Performative.decoupledGrad`, `IsStronglyConvexLoss`, `IsJointLipschitzGrad`,
    `IsLocallyBoundedGradNoise`, `IsPoissonSolution`, `IsFullPoissonSolution`,
    `IsSmoothPoissonKernel`, `Performative.IsEpsilonSensitive`, `norm_gradL_le_linear_growth`,
    `HasLocallyBoundedPoisson`, `HasUniformlyBoundedPoisson`, `IsUniformlyBoundedGradNoise`.

## Formalization Notes

- Lines 370–375: every proof in the paper invokes
  the Poisson equation solely on the diagonal $\theta' = \theta$ (`IsPoissonSolution`), whereas
  the off-diagonal quantifier $\forall \theta \ne \theta'$ on a two-argument $\widehat{\nabla \ell}
  (\theta'; z)$ (`IsFullPoissonSolution`) is over-constrained for nonlinear losses on adapted
  best-response chains; `IsFullPoissonSolution.isPoissonSolution` bridges both predicates.
- Lines 403–406: while the stochastic-gradient bound
  $\lVert \nabla \ell(\theta; z) \rVert \le \overline{L}(1 + \lVert \theta - \theta_{\mathrm{PS}}
  \rVert)$ follows unconditionally from Assumptions 1–3 (`norm_gradL_le_linear_growth`), the
  companion local bound on the Poisson equation solution $\widehat{\nabla \ell}$ does not follow
  from Assumptions 1–6 alone on unbounded state spaces without uniform mixing; it is recorded
  explicitly as `HasLocallyBoundedPoisson` (with counterexample in `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Markov transition expectations and controlled Markov SA dynamics -/

section MarkovSA

/-- Frozen-parameter Markov transition kernel `P_θ : Kernel Z Z` obtained from a controlled Markov
kernel `P : Kernel (E × Z) Z` by fixing the learner parameter `θ : E`. -/
def sliceKernel {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (P : Kernel (E × Z) Z) (θ : E) : Kernel Z Z :=
  P.comap (fun z ↦ (θ, z)) (measurable_const.prodMk measurable_id)

/-- Unapplied definitional unfolding of `sliceKernel`. -/
theorem sliceKernel_def {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (P : Kernel (E × Z) Z) (θ : E) :
    sliceKernel P θ = P.comap (fun z ↦ (θ, z)) (measurable_const.prodMk measurable_id) := by
  rfl

@[simp, grind =]
theorem sliceKernel_apply {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (P : Kernel (E × Z) Z) (θ : E) (z : Z) :
    sliceKernel P θ z = P (θ, z) := by
  simp [sliceKernel_def]

/-- Every parameter slice of a Markov kernel `P : Kernel (E × Z) Z` is a Markov kernel on `Z`. -/
instance instIsMarkovKernelSliceKernel {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (P : Kernel (E × Z) Z) [IsMarkovKernel P] (θ : E) :
    IsMarkovKernel (sliceKernel P θ) := by
  rw [sliceKernel_def]
  infer_instance

/-- **Markov transition expectation** `(κ h)(z) = ∫ z', h z' ∂(κ z)` of a vector-valued observable
`h : Z → F` under a transition kernel `κ : Kernel Z Z`. -/
def kernelExpect {Z F : Type*} [MeasurableSpace Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : Kernel Z Z) (h : Z → F) (z : Z) : F :=
  ∫ z', h z' ∂(κ z)

/-- Unapplied definitional unfolding of `kernelExpect`. -/
theorem kernelExpect_def {Z F : Type*} [MeasurableSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : Kernel Z Z) (h : Z → F) :
    kernelExpect κ h = fun z ↦ ∫ z', h z' ∂(κ z) := by rfl

@[simp, grind =]
theorem kernelExpect_apply {Z F : Type*} [MeasurableSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : Kernel Z Z) (h : Z → F) (z : Z) :
    kernelExpect κ h z = ∫ z', h z' ∂(κ z) := by rfl

/-- Pointwise norm bound on `kernelExpect κ h z` when `‖h z'‖ ≤ B` everywhere on a Markov kernel. -/
theorem norm_kernelExpect_le {Z F : Type*} [MeasurableSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : Kernel Z Z) [IsMarkovKernel κ] {h : Z → F} {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ z' : Z, ‖h z'‖ ≤ B) (z : Z) :
    ‖kernelExpect κ h z‖ ≤ B := by
  rw [kernelExpect_apply]
  by_cases hint : Integrable h (κ z)
  · calc
      ‖∫ z', h z' ∂(κ z)‖ ≤ ∫ z', ‖h z'‖ ∂(κ z) := norm_integral_le_integral_norm h
      _ ≤ ∫ _z', B ∂(κ z) := integral_mono hint.norm (integrable_const B) hh
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  · rw [integral_undef hint, norm_zero]
    exact hB

/-- Single-step **state-dependent stochastic approximation update**
`θ - γ • gradL θ z'` from Algorithm 1. -/
def saStep {E Z : Type*} [AddCommGroup E] [Module ℝ E]
    (gradL : E → Z → E) (γ : ℝ) (θ : E) (z' : Z) : E :=
  θ - γ • gradL θ z'

/-- Unapplied definitional unfolding of `saStep`. -/
theorem saStep_def {E Z : Type*} [AddCommGroup E] [Module ℝ E]
    (gradL : E → Z → E) (γ : ℝ) :
    saStep gradL γ = fun θ z' ↦ θ - γ • gradL θ z' := by rfl

@[simp, grind =]
theorem saStep_apply {E Z : Type*} [AddCommGroup E] [Module ℝ E]
    (gradL : E → Z → E) (γ : ℝ) (θ : E) (z' : Z) :
    saStep gradL γ θ z' = θ - γ • gradL θ z' := by rfl

/-- **Controlled Markov Stochastic Approximation process** (Algorithm 1, `\label{eq:sa}` and
`\label{eq:mkv_setting}`): an adapted sequence `(θ_k, z_k)_{k ≥ 0}` on a filtered probability space
`(Ω, mΩ, ℱ, P_Ω)` where `θ_{k+1} = θ_k - γ_{k+1} • gradL(θ_k, z_{k+1})` and conditionally on
`ℱ k`, the next agent sample `z_{k+1}` is drawn from `P (θ_k ω, z_k ω)`. -/
structure IsControlledMarkovSA {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [mZ : MeasurableSpace Z]
    (P_Ω : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (P : Kernel (E × Z) Z) (gradL : E → Z → E) (γ : ℕ → ℝ)
    (θ : ℕ → Ω → E) (z : ℕ → Ω → Z) : Prop where
  /-- Each learner iterate `θ k` is `ℱ k`-measurable. -/
  measurable_theta : ∀ k : ℕ, Measurable[ℱ k] (θ k)
  /-- Each learner iterate `θ k` is strongly `ℱ k`-measurable. -/
  stronglyMeasurable_theta : ∀ k : ℕ, StronglyMeasurable[ℱ k] (θ k)
  /-- Each agent sample `z k` is `ℱ k`-measurable. -/
  measurable_z : ∀ k : ℕ, Measurable[ℱ k] (z k)
  /-- Learner recursion `θ_{k+1} = θ_k - γ_{k+1} ∇ℓ(θ_k; z_{k+1})`. -/
  theta_succ : ∀ (k : ℕ) (ω : Ω),
    θ (k + 1) ω = saStep gradL (γ (k + 1)) (θ k ω) (z (k + 1) ω)
  /-- Controlled Markov disintegration: for every `k : ℕ` and every
  nonnegative `(ℱ k ×ˢ mZ)`-measurable test functional `φ : Ω × Z → ℝ≥0∞`, the expectation of
  `φ(ω, z_{k+1}(ω))` equals the iterated expectation against `P (θ_k ω, z_k ω)`. -/
  lintegral_step : ∀ (k : ℕ) (φ : Ω × Z → ℝ≥0∞),
    @Measurable (Ω × Z) ℝ≥0∞ ((ℱ k).prod mZ) _ φ →
    ∫⁻ ω, φ (ω, z (k + 1) ω) ∂P_Ω =
      ∫⁻ ω, (∫⁻ z', φ (ω, z') ∂(P (θ k ω, z k ω))) ∂P_Ω

/-- Conditional transition probability formula on `ℱ k`-measurable events: for `A ∈ ℱ k` and
measurable `C ⊆ Z`, `P_Ω (A ∩ z_{k+1} ⁻¹' C) = ∫⁻ ω in A, P (θ_k ω, z_k ω) C ∂P_Ω`. -/
theorem IsControlledMarkovSA.measure_inter_preimage_succ {Ω E Z : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {mZ : MeasurableSpace Z}
    {P_Ω : Measure Ω} {ℱ : Filtration ℕ mΩ} {P : Kernel (E × Z) Z}
    {gradL : E → Z → E} {γ : ℕ → ℝ} {θ : ℕ → Ω → E} {z : ℕ → Ω → Z}
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z) (k : ℕ)
    {A : Set Ω} (hA : MeasurableSet[ℱ k] A) {C : Set Z} (hC : MeasurableSet C) :
    P_Ω (A ∩ z (k + 1) ⁻¹' C) = ∫⁻ ω in A, P (θ k ω, z k ω) C ∂P_Ω := by
  let φ : Ω × Z → ℝ≥0∞ := (A ×ˢ C).indicator 1
  have hφ : Measurable[(ℱ k).prod mZ] φ :=
    Measurable.indicator (m := (ℱ k).prod mZ) measurable_const (hA.prod hC)
  have hstep := hSA.lintegral_step k φ hφ
  have hlhs : ∫⁻ ω, φ (ω, z (k + 1) ω) ∂P_Ω = P_Ω (A ∩ z (k + 1) ⁻¹' C) := by
    have hcomp : (fun ω ↦ φ (ω, z (k + 1) ω)) = (A ∩ z (k + 1) ⁻¹' C).indicator 1 := by
      ext ω
      by_cases hω : ω ∈ A <;> by_cases hz : z (k + 1) ω ∈ C <;> simp [φ, hω, hz]
    have hm : MeasurableSet (A ∩ z (k + 1) ⁻¹' C) :=
      (ℱ.le k A hA).inter (ℱ.le (k + 1) _ ((hSA.measurable_z (k + 1)) hC))
    rw [hcomp, lintegral_indicator_one hm]
  have hrhs : ∫⁻ ω, (∫⁻ z', φ (ω, z') ∂(P (θ k ω, z k ω))) ∂P_Ω =
      ∫⁻ ω in A, P (θ k ω, z k ω) C ∂P_Ω := by
    have hinner : ∀ ω : Ω, (∫⁻ z', φ (ω, z') ∂(P (θ k ω, z k ω))) =
        A.indicator (fun ω' ↦ P (θ k ω', z k ω') C) ω := fun ω ↦ by
      by_cases hω : ω ∈ A
      · have hfn : (fun z' ↦ φ (ω, z')) = C.indicator 1 := by
          ext z'; by_cases hz : z' ∈ C <;> simp [φ, hω, hz]
        rw [hfn, lintegral_indicator_one hC, indicator_of_mem hω]
      · simp [φ, hω]
    simp_rw [hinner]
    exact lintegral_indicator (ℱ.le k A hA) _
  rw [← hlhs, hstep, hrhs]

/-- Real Bochner-integral disintegration for `(ℱ k ×ˢ mZ)`-measurable observables under
`IsControlledMarkovSA`: if `ψ : Ω × Z → ℝ` is `(ℱ k ×ˢ mZ)`-measurable and dominated by an
integrable envelope `M : Ω → ℝ`, its expectation equals the iterated expectation against
`P (θ_k ω, z_k ω)`. -/
theorem IsControlledMarkovSA.integral_step_real {Ω E Z : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {mZ : MeasurableSpace Z}
    {P_Ω : Measure Ω} {ℱ : Filtration ℕ mΩ} {P : Kernel (E × Z) Z} [IsMarkovKernel P]
    {gradL : E → Z → E} {γ : ℕ → ℝ} {θ : ℕ → Ω → E} {z : ℕ → Ω → Z}
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z) (k : ℕ)
    {ψ : Ω × Z → ℝ} (hψ_meas : Measurable[(ℱ k).prod mZ] ψ)
    (hψ_bound : ∃ M : Ω → ℝ, Integrable M P_Ω ∧ (∀ ω, 0 ≤ M ω) ∧ ∀ ω z', |ψ (ω, z')| ≤ M ω) :
    ∫ ω, ψ (ω, z (k + 1) ω) ∂P_Ω =
      ∫ ω, (∫ z', ψ (ω, z') ∂(P (θ k ω, z k ω))) ∂P_Ω := by
  obtain ⟨M, hM_int, hM_nn, hM_bd⟩ := hψ_bound
  have hprod_le : (ℱ k).prod mZ ≤ mΩ.prod mZ :=
    sup_le_sup (MeasurableSpace.comap_mono (ℱ.le k)) le_rfl
  have hψ_m : Measurable ψ := hψ_meas.mono hprod_le le_rfl
  have hθ_m : Measurable (θ k) := (hSA.measurable_theta k).mono (ℱ.le k) le_rfl
  have hzk_m : Measurable (z k) := (hSA.measurable_z k).mono (ℱ.le k) le_rfl
  have hz_m : Measurable (z (k + 1)) := (hSA.measurable_z (k + 1)).mono (ℱ.le (k + 1)) le_rfl
  let κ : Kernel Ω Z := P.comap (fun ω ↦ (θ k ω, z k ω)) (hθ_m.prodMk hzk_m)
  let φ_pos : Ω × Z → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (ψ p)
  let φ_neg : Ω × Z → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (-ψ p)
  have hstep_pos := hSA.lintegral_step k φ_pos hψ_meas.ennreal_ofReal
  have hstep_neg := hSA.lintegral_step k φ_neg hψ_meas.neg.ennreal_ofReal
  have hint_lhs : Integrable (fun ω ↦ ψ (ω, z (k + 1) ω)) P_Ω :=
    hM_int.mono' (hψ_m.comp (measurable_id.prodMk hz_m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using hM_bd ω (z (k + 1) ω))
  have hint_slice : ∀ ω : Ω, Integrable (fun z' ↦ ψ (ω, z')) (P (θ k ω, z k ω)) := fun ω ↦
    (integrable_const (M ω)).mono'
      (hψ_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' ↦ by simpa only [Real.norm_eq_abs] using hM_bd ω z')
  let I_pos : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z', φ_pos (ω, z') ∂(P (θ k ω, z k ω))
  let I_neg : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z', φ_neg (ω, z') ∂(P (θ k ω, z k ω))
  have hI_pos_m : Measurable I_pos := by
    simpa [I_pos, κ] using (hψ_m.ennreal_ofReal).lintegral_kernel_prod_right' (κ := κ)
  have hI_neg_m : Measurable I_neg := by
    simpa [I_neg, κ] using (hψ_m.neg.ennreal_ofReal).lintegral_kernel_prod_right' (κ := κ)
  have hI_pos_le : ∀ ω, I_pos ω ≤ ENNReal.ofReal (M ω) := fun ω ↦
    (lintegral_mono fun z' ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (hM_bd ω z'))).trans_eq (by simp)
  have hI_neg_le : ∀ ω, I_neg ω ≤ ENNReal.ofReal (M ω) := fun ω ↦
    (lintegral_mono fun z' ↦ ENNReal.ofReal_le_ofReal
      ((neg_le_abs _).trans (hM_bd ω z'))).trans_eq (by simp)
  have hpos_int : Integrable (fun ω ↦ (I_pos ω).toReal) P_Ω := by
    refine hM_int.mono' hI_pos_m.ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hI_pos_le ω)).trans_eq
      (ENNReal.toReal_ofReal (hM_nn ω))
  have hneg_int : Integrable (fun ω ↦ (I_neg ω).toReal) P_Ω := by
    refine hM_int.mono' hI_neg_m.ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hI_neg_le ω)).trans_eq
      (ENNReal.toReal_ofReal (hM_nn ω))
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_lhs, hstep_pos, hstep_neg]
  simp_rw [fun ω ↦ integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_slice ω)]
  rw [integral_sub hpos_int hneg_int,
    integral_toReal hI_pos_m.aemeasurable (Filter.Eventually.of_forall fun ω ↦
      lt_of_le_of_lt (hI_pos_le ω) ENNReal.ofReal_lt_top),
    integral_toReal hI_neg_m.aemeasurable (Filter.Eventually.of_forall fun ω ↦
      lt_of_le_of_lt (hI_neg_le ω) ENNReal.ofReal_lt_top)]

/-- **Martingale-difference orthogonality of Poisson transition residuals** (core martingale step in
`\label{app:poisson}`, line 943): for any `ℱ k`-strongly measurable vector `u : Ω → E` and
jointly measurable observable `H : E × Z → E` whose norm on `(θ_k ω, z')` is dominated by `B ω`
with `‖u ω‖ * B ω` integrable, the inner product
`⟪u ω, H (θ k ω) (z (k + 1) ω) - kernelExpect (sliceKernel P (θ k ω)) (H (θ k ω)) (z k ω)⟫_ℝ`
has zero expectation. -/
theorem IsControlledMarkovSA.integral_inner_poisson_diff_eq_zero {Ω E Z : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] {mZ : MeasurableSpace Z}
    {P_Ω : Measure Ω} {ℱ : Filtration ℕ mΩ} {P : Kernel (E × Z) Z} [IsMarkovKernel P]
    {gradL : E → Z → E} {γ : ℕ → ℝ} {θ : ℕ → Ω → E} {z : ℕ → Ω → Z}
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z) (k : ℕ)
    {u : Ω → E} (hu : StronglyMeasurable[ℱ k] u)
    {H : E → Z → E} (hH : StronglyMeasurable (Function.uncurry H))
    {B : Ω → ℝ} (hB_nn : ∀ ω, 0 ≤ B ω) (hB : ∀ ω z', ‖H (θ k ω) z'‖ ≤ B ω)
    (hint_prod : Integrable (fun ω ↦ 2 * ‖u ω‖ * B ω) P_Ω) :
    ∫ ω, ⟪u ω, H (θ k ω) (z (k + 1) ω) -
        kernelExpect (sliceKernel P (θ k ω)) (H (θ k ω)) (z k ω)⟫_ℝ ∂P_Ω = 0 := by
  let PH : Ω → E := fun ω ↦ kernelExpect (sliceKernel P (θ k ω)) (H (θ k ω)) (z k ω)
  let ψ : Ω × Z → ℝ := fun p ↦ ⟪u p.1, H (θ k p.1) p.2 - PH p.1⟫_ℝ
  have hθ_m : Measurable[ℱ k] (θ k) := hSA.measurable_theta k
  have hz_m : Measurable[ℱ k] (z k) := hSA.measurable_z k
  have hPH_sm : StronglyMeasurable[ℱ k] PH := by
    have harg : StronglyMeasurable (fun r : (E × Z) × Z ↦ H r.1.1 r.2) :=
      hH.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
    have h1 : StronglyMeasurable (fun q : E × Z ↦ ∫ z', H q.1 z' ∂(P q)) :=
      harg.integral_kernel_prod_right'
    simpa [PH, kernelExpect_def, sliceKernel_apply, Function.comp_def] using
      h1.comp_measurable (hθ_m.prodMk hz_m)
  have hψ_meas : Measurable[(ℱ k).prod mZ] ψ := by
    have hfst : @Measurable (Ω × Z) Ω ((ℱ k).prod mZ) (ℱ k) Prod.fst :=
      @measurable_fst Ω Z (ℱ k) mZ
    have hsnd : @Measurable (Ω × Z) Z ((ℱ k).prod mZ) mZ Prod.snd :=
      @measurable_snd Ω Z (ℱ k) mZ
    have hu_p : StronglyMeasurable[(ℱ k).prod mZ] (fun p : Ω × Z ↦ u p.1) :=
      hu.comp_measurable hfst
    have hH_p : StronglyMeasurable[(ℱ k).prod mZ] (fun p : Ω × Z ↦ H (θ k p.1) p.2) :=
      hH.comp_measurable ((hθ_m.comp hfst).prodMk hsnd)
    have hPH_p : StronglyMeasurable[(ℱ k).prod mZ] (fun p : Ω × Z ↦ PH p.1) :=
      hPH_sm.comp_measurable hfst
    exact (hu_p.inner (hH_p.sub hPH_p)).measurable
  have hPH_norm : ∀ ω, ‖PH ω‖ ≤ B ω := fun ω ↦
    norm_kernelExpect_le (sliceKernel P (θ k ω)) (hB_nn ω) (hB ω) (z k ω)
  have hψ_bd : ∀ ω z', |ψ (ω, z')| ≤ 2 * ‖u ω‖ * B ω := fun ω z' ↦ by
    dsimp only [ψ]
    calc
      |⟪u ω, H (θ k ω) z' - PH ω⟫_ℝ| ≤ ‖u ω‖ * ‖H (θ k ω) z' - PH ω‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u ω‖ * (‖H (θ k ω) z'‖ + ‖PH ω‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖u ω‖ * (B ω + B ω) :=
          mul_le_mul_of_nonneg_left (add_le_add (hB ω z') (hPH_norm ω)) (norm_nonneg _)
      _ = 2 * ‖u ω‖ * B ω := by ring
  have hstep := hSA.integral_step_real k hψ_meas
    ⟨fun ω ↦ 2 * ‖u ω‖ * B ω, hint_prod, fun ω ↦ by positivity [hB_nn ω], hψ_bd⟩
  change ∫ ω, ψ (ω, z (k + 1) ω) ∂P_Ω = 0
  rw [hstep]
  have hzero_slice : ∀ ω : Ω, ∫ z', ψ (ω, z') ∂(P (θ k ω, z k ω)) = 0 := fun ω ↦ by
    have hint_H : Integrable (H (θ k ω)) (P (θ k ω, z k ω)) :=
      (integrable_const (B ω)).mono'
        (hH.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall (hB ω))
    have hint_diff : Integrable (fun z' ↦ H (θ k ω) z' - PH ω) (P (θ k ω, z k ω)) :=
      hint_H.sub (integrable_const _)
    have hcomm : ∫ z', ⟪u ω, H (θ k ω) z' - PH ω⟫_ℝ ∂(P (θ k ω, z k ω)) =
        ⟪u ω, ∫ z', (H (θ k ω) z' - PH ω) ∂(P (θ k ω, z k ω))⟫_ℝ := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ (u ω)).integral_comp_comm hint_diff
    dsimp only [ψ]
    rw [hcomm, integral_sub hint_H (integrable_const _), integral_const, probReal_univ, one_smul]
    simp [PH, kernelExpect_apply, sliceKernel_apply]
  simp [hzero_slice]

private def saThetaHist {E Z : Type*} [AddCommGroup E] [Module ℝ E]
    (gradL : E → Z → E) (γ : ℕ → ℝ) (θ₀ : E) :
    (k : ℕ) → ((i : Finset.Iic k) → (fun _ : ℕ ↦ Z) i) → E
  | 0 => fun _ ↦ θ₀
  | k + 1 => fun h ↦
      saStep gradL (γ (k + 1))
        (saThetaHist gradL γ θ₀ k (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Z) (Nat.le_succ k) h))
        (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩)

private def saZHist {Z : Type*} (z₀ : Z) :
    (k : ℕ) → ((i : Finset.Iic k) → (fun _ : ℕ ↦ Z) i) → Z
  | 0 => fun _ ↦ z₀
  | k + 1 => fun h ↦ h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩

private theorem stronglyMeasurable_saThetaHist {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {gradL : E → Z → E} (hgrad : StronglyMeasurable (Function.uncurry gradL))
    (γ : ℕ → ℝ) (θ₀ : E) : ∀ k : ℕ, StronglyMeasurable (saThetaHist gradL γ θ₀ k)
  | 0 => stronglyMeasurable_const
  | k + 1 => by
      have ih := stronglyMeasurable_saThetaHist hgrad γ θ₀ k
      have hθ := ih.comp_measurable (Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ ↦ Z)
        (Nat.le_succ k))
      have hz : Measurable fun h : (i : Finset.Iic (k + 1)) → (fun _ : ℕ ↦ Z) i ↦
          h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ := measurable_pi_apply _
      exact hθ.sub ((hgrad.comp_measurable (hθ.measurable.prodMk hz)).const_smul (γ (k + 1)))

private theorem measurable_saZHist {Z : Type*} [MeasurableSpace Z] (z₀ : Z) :
    ∀ k : ℕ, Measurable (saZHist z₀ k)
  | 0 => measurable_const
  | _ + 1 => measurable_pi_apply _

/-- **Canonical Ionescu–Tulcea path-space realization of Algorithm 1**: for any Borel normed
space `E`, measurable state space `Z`, controlled
Markov kernel `P : Kernel (E × Z) Z`, jointly strongly measurable sample gradient `gradL`, step
sizes `γ`, and initial state `(θ₀, z₀)`, the canonical trajectory space `Ω = ℕ → Z` equipped with
`Filtration.piLE` and `Kernel.trajMeasure` carries a probability measure `P_Ω` and adapted process
`(θ, z)` initialized at `(θ₀, z₀)` satisfying `IsControlledMarkovSA`. -/
theorem exists_isControlledMarkovSA {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [mZ : MeasurableSpace Z] (P : Kernel (E × Z) Z) [IsMarkovKernel P]
    {gradL : E → Z → E} (hgrad : StronglyMeasurable (Function.uncurry gradL))
    (γ : ℕ → ℝ) (θ₀ : E) (z₀ : Z) :
    ∃ (P_Ω : Measure (ℕ → Z)) (_ : IsProbabilityMeasure P_Ω)
      (θ : ℕ → (ℕ → Z) → E) (z : ℕ → (ℕ → Z) → Z),
      (∀ ω, θ 0 ω = θ₀) ∧ (∀ ω, z 0 ω = z₀) ∧
        IsControlledMarkovSA P_Ω Filtration.piLE P gradL γ θ z := by
  let κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → (fun _ : ℕ ↦ Z) i) Z := fun n ↦
    P.comap (fun h ↦ (saThetaHist gradL γ θ₀ n h, saZHist z₀ n h))
      ((stronglyMeasurable_saThetaHist hgrad γ θ₀ n).measurable.prodMk (measurable_saZHist z₀ n))
  let P_Ω : Measure (ℕ → Z) := Kernel.trajMeasure (Measure.dirac z₀) κ
  let θ : ℕ → (ℕ → Z) → E := fun k ω ↦
    saThetaHist gradL γ θ₀ k (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k ω)
  let z : ℕ → (ℕ → Z) → Z := fun k ω ↦
    saZHist z₀ k (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k ω)
  refine ⟨P_Ω, inferInstance, θ, z, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  have hfrestr_m : ∀ k : ℕ,
      @Measurable (ℕ → Z) ((i : Finset.Iic k) → (fun _ : ℕ ↦ Z) i) (Filtration.piLE k) _
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k) := fun k ↦ by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact comap_measurable _
  refine
    { measurable_theta := fun k ↦
        (stronglyMeasurable_saThetaHist hgrad γ θ₀ k).measurable.comp (hfrestr_m k)
      stronglyMeasurable_theta := fun k ↦
        (stronglyMeasurable_saThetaHist hgrad γ θ₀ k).comp_measurable (hfrestr_m k)
      measurable_z := fun k ↦ (measurable_saZHist z₀ k).comp (hfrestr_m k)
      theta_succ := fun k ω ↦ rfl
      lintegral_step := fun k φ hφ ↦ ?_ }
  let g : (ℕ → Z) × Z → ((i : Finset.Iic k) → (fun _ : ℕ ↦ Z) i) × Z :=
    Prod.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k) id
  have hle_comap :
      (Filtration.piLE (X := fun _ : ℕ ↦ Z) k).prod mZ ≤
        MeasurableSpace.comap g inferInstance := by
    refine sup_le ?_ ?_
    · rintro s ⟨A, hA, rfl⟩
      rw [Filtration.piLE_eq_comap_frestrictLe] at hA
      rcases hA with ⟨B, hB, rfl⟩
      exact ⟨B ×ˢ Set.univ, hB.prod MeasurableSet.univ, by ext ⟨ω, z'⟩; simp [g]⟩
    · rintro s ⟨C, hC, rfl⟩
      exact ⟨Set.univ ×ˢ C, MeasurableSet.univ.prod hC, by ext ⟨ω, z'⟩; simp [g]⟩
  have hφ_comap : @Measurable ((ℕ → Z) × Z) ℝ≥0∞ (MeasurableSpace.comap g inferInstance) _ φ :=
    hφ.mono hle_comap le_rfl
  obtain ⟨h, hh_m, rfl⟩ := hφ_comap.exists_eq_measurable_comp
  have hpair_m : Measurable (fun ω : ℕ → Z ↦
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k ω, ω (k + 1))) :=
    (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ Z) k).prodMk (measurable_pi_apply (k + 1))
  have hlhs : ∫⁻ ω, (h ∘ g) (ω, z (k + 1) ω) ∂P_Ω = ∫⁻ p, h p ∂(P_Ω.map (fun ω ↦
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k ω, ω (k + 1)))) := by
    rw [lintegral_map hh_m hpair_m]
    rfl
  rw [hlhs, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.lintegral_compProd hh_m]
  have hmap_k : ∫⁻ x, (∫⁻ z', h (x, z') ∂(κ k x))
      ∂(P_Ω.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k)) =
        ∫⁻ ω, (∫⁻ z', h (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k ω, z')
          ∂(κ k (Preorder.frestrictLe (π := fun _ : ℕ ↦ Z) k ω))) ∂P_Ω :=
    lintegral_map hh_m.lintegral_kernel_prod_right'
      (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ Z) k)
  rw [hmap_k]
  rfl

end MarkovSA

/-! ### 2. Problem Assumptions 1–6 and 2'–3' -/

section Assumptions

/-- **Assumption 1** (`\label{ass:strong}`, `main.tex:338-343`): each sample loss `θ ↦ ℓ θ z` is
`μ`-strongly convex (`0 < μ`) on `E` with Fréchet gradient `gradL · z`. -/
def IsStronglyConvexLoss {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (ℓ : E → Z → ℝ) (gradL : E → Z → E) : Prop :=
  0 < μ ∧ (∀ θ z, HasFDerivAt (fun θ' ↦ ℓ θ' z) (innerSL ℝ (gradL θ z)) θ) ∧
    ∀ z : Z, StrongConvexOn Set.univ μ (fun θ ↦ ℓ θ z)

theorem isStronglyConvexLoss_def {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (ℓ : E → Z → ℝ) (gradL : E → Z → E) :
    IsStronglyConvexLoss μ ℓ gradL ↔
      0 < μ ∧ (∀ θ z, HasFDerivAt (fun θ' ↦ ℓ θ' z) (innerSL ℝ (gradL θ z)) θ) ∧
        ∀ z : Z, StrongConvexOn Set.univ μ (fun θ ↦ ℓ θ z) := by rfl

@[simp, grind =]
theorem isStronglyConvexLoss_iff {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} {ℓ : E → Z → ℝ} {gradL : E → Z → E} :
    IsStronglyConvexLoss μ ℓ gradL ↔
      0 < μ ∧ (∀ θ z, HasFDerivAt (fun θ' ↦ ℓ θ' z) (innerSL ℝ (gradL θ z)) θ) ∧
        ∀ z : Z, StrongConvexOn Set.univ μ (fun θ ↦ ℓ θ z) := by rfl

/-- Supporting-hyperplane quadratic lower bound (`main.tex:341`) from `IsStronglyConvexLoss`:
`ℓ θ' z + ⟪gradL θ' z, θ - θ'⟫_ℝ + (μ / 2) * ‖θ' - θ‖ ^ 2 ≤ ℓ θ z`. -/
theorem IsStronglyConvexLoss.tangent_le {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {ℓ : E → Z → ℝ} {gradL : E → Z → E}
    (h : IsStronglyConvexLoss μ ℓ gradL) (θ θ' : E) (z : Z) :
    ℓ θ' z + ⟪gradL θ' z, θ - θ'⟫_ℝ + (μ / 2) * ‖θ' - θ‖ ^ 2 ≤ ℓ θ z := by
  let gz : E → E := fun x ↦ gradL x z
  have hf : HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (gz θ')) θ' := h.2.1 θ' z
  have h1 := (h.2.2 z).add_inner_add_half_le_of_hasFDerivAt hf θ
  rw [norm_sub_rev θ θ'] at h1
  linarith

/-- **Assumption 2** (`\label{ass:gradient}`, `main.tex:344-353`): joint `L`-Lipschitz continuity
`‖gradL θ z - gradL θ' z'‖ ≤ L * (‖θ - θ'‖ + dist z z')`. -/
def IsJointLipschitzGrad {E Z : Type*} [NormedAddCommGroup E] [PseudoMetricSpace Z]
    (L : ℝ) (gradL : E → Z → E) : Prop :=
  0 ≤ L ∧ ∀ (θ θ' : E) (z z' : Z), ‖gradL θ z - gradL θ' z'‖ ≤ L * (‖θ - θ'‖ + dist z z')

theorem isJointLipschitzGrad_def {E Z : Type*} [NormedAddCommGroup E] [PseudoMetricSpace Z]
    (L : ℝ) (gradL : E → Z → E) :
    IsJointLipschitzGrad L gradL ↔ 0 ≤ L ∧ ∀ (θ θ' : E) (z z' : Z),
      ‖gradL θ z - gradL θ' z'‖ ≤ L * (‖θ - θ'‖ + dist z z') := by rfl

@[simp, grind =]
theorem isJointLipschitzGrad_iff {E Z : Type*} [NormedAddCommGroup E] [PseudoMetricSpace Z]
    {L : ℝ} {gradL : E → Z → E} :
    IsJointLipschitzGrad L gradL ↔ 0 ≤ L ∧ ∀ (θ θ' : E) (z z' : Z),
      ‖gradL θ z - gradL θ' z'‖ ≤ L * (‖θ - θ'‖ + dist z z') := by rfl

/-- Parameter-Lipschitz specialization `‖gradL θ z - gradL θ' z‖ ≤ L * ‖θ - θ'‖` at fixed `z`. -/
theorem IsJointLipschitzGrad.norm_sub_left_le {E Z : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace Z] {L : ℝ} {gradL : E → Z → E} (h : IsJointLipschitzGrad L gradL)
    (θ θ' : E) (z : Z) : ‖gradL θ z - gradL θ' z‖ ≤ L * ‖θ - θ'‖ := by
  simpa using h.2 θ θ' z z

/-- Sample-Lipschitz specialization `‖gradL θ z - gradL θ z'‖ ≤ L * dist z z'` at fixed `θ`. -/
theorem IsJointLipschitzGrad.norm_sub_right_le {E Z : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace Z] {L : ℝ} {gradL : E → Z → E} (h : IsJointLipschitzGrad L gradL)
    (θ : E) (z z' : Z) : ‖gradL θ z - gradL θ z'‖ ≤ L * dist z z' := by
  simpa using h.2 θ θ z z'

/-- Combining `IsStronglyConvexLoss` and `IsJointLipschitzGrad` yields `TauCeti.HasLipschitzGrad L`
for each sample loss `θ ↦ ℓ θ z`. -/
theorem IsJointLipschitzGrad.hasLipschitzGrad {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [PseudoMetricSpace Z] {μ L : ℝ} {ℓ : E → Z → ℝ}
    {gradL : E → Z → E} (hconv : IsStronglyConvexLoss μ ℓ gradL)
    (hlip : IsJointLipschitzGrad L gradL) (z : Z) :
    TauCeti.HasLipschitzGrad L (fun θ ↦ ℓ θ z) (fun θ ↦ gradL θ z) :=
  ⟨hlip.1, fun θ ↦ hconv.2.1 θ z, fun θ θ' ↦ hlip.norm_sub_left_le θ θ' z⟩

/-- **Assumption 3** (`\label{ass:bounded}`, `main.tex:357-362`): linear-growth uniform bound on
the stochastic gradient oscillation around `∇f(θ; θ_PS)`:
`‖gradL θ z - decoupledGrad D gradL θ θ_ps‖ ≤ σ * (1 + ‖θ - θ_ps‖)`. -/
def IsLocallyBoundedGradNoise {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (σ : ℝ) (D : E → Measure Z) (gradL : E → Z → E) (θ_ps : E) : Prop :=
  0 ≤ σ ∧ ∀ (θ : E) (z : Z), ‖gradL θ z - decoupledGrad D gradL θ θ_ps‖ ≤ σ * (1 + ‖θ - θ_ps‖)

theorem isLocallyBoundedGradNoise_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (σ : ℝ) (D : E → Measure Z) (gradL : E → Z → E) (θ_ps : E) :
    IsLocallyBoundedGradNoise σ D gradL θ_ps ↔ 0 ≤ σ ∧ ∀ (θ : E) (z : Z),
      ‖gradL θ z - decoupledGrad D gradL θ θ_ps‖ ≤ σ * (1 + ‖θ - θ_ps‖) := by rfl

@[simp, grind =]
theorem isLocallyBoundedGradNoise_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {σ : ℝ} {D : E → Measure Z} {gradL : E → Z → E} {θ_ps : E} :
    IsLocallyBoundedGradNoise σ D gradL θ_ps ↔ 0 ≤ σ ∧ ∀ (θ : E) (z : Z),
      ‖gradL θ z - decoupledGrad D gradL θ θ_ps‖ ≤ σ * (1 + ‖θ - θ_ps‖) := by rfl

/-- **Unconditional stochastic-gradient linear-growth bound** (`\label{eq:corr}`, first inequality,
`main.tex:405`): under Assumptions 1, 2, 3 and performative stability of `θ_ps`, every
`L_bar ≥ σ + L` satisfies `‖gradL θ z‖ ≤ L_bar * (1 + ‖θ - θ_ps‖)` for all `θ : E` and `z : Z`. -/
theorem norm_gradL_le_linear_growth {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {μ L σ L_bar : ℝ} {D : E → Measure Z} {ℓ : E → Z → ℝ} {gradL : E → Z → E} {θ_ps : E}
    [IsProbabilityMeasure (D θ_ps)]
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps) (hps : IsPerformativeStable D ℓ θ_ps)
    (hintℓ : ∀ θ : E, Integrable (ℓ θ) (D θ_ps)) (hintg : ∀ θ : E, Integrable (gradL θ) (D θ_ps))
    (hLbar : σ + L ≤ L_bar) (θ : E) (z : Z) :
    ‖gradL θ z‖ ≤ L_bar * (1 + ‖θ - θ_ps‖) := by
  have hsc : StrongConvexOn Set.univ μ (fun θ' ↦ decoupledRisk D ℓ θ' θ_ps) := by
    simpa only [decoupledRisk_apply] using
      strongConvexOn_integral convex_univ hstrong.2.2 (fun x _ ↦ hintℓ x)
  have hsm := hasLipschitzGrad_decoupledRisk hlip.1 (hlip.hasLipschitzGrad hstrong) hintℓ hintg
  have hzero : decoupledGrad D gradL θ_ps θ_ps = 0 :=
    decoupledGrad_eq_zero_of_isPerformativeStable hstrong.1.le hsc (hsm.hasFDerivAt θ_ps) hps
  have hf_lip : ‖decoupledGrad D gradL θ θ_ps‖ ≤ L * ‖θ - θ_ps‖ := by
    simpa only [hzero, sub_zero] using hsm.lipschitz θ θ_ps
  calc
    ‖gradL θ z‖ = ‖(gradL θ z - decoupledGrad D gradL θ θ_ps) + decoupledGrad D gradL θ θ_ps‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖gradL θ z - decoupledGrad D gradL θ θ_ps‖ + ‖decoupledGrad D gradL θ θ_ps‖ :=
          norm_add_le _ _
    _ ≤ σ * (1 + ‖θ - θ_ps‖) + L * ‖θ - θ_ps‖ := add_le_add (hnoise.2 θ z) hf_lip
    _ ≤ (σ + L) * (1 + ‖θ - θ_ps‖) := by nlinarith [hlip.1, norm_nonneg (θ - θ_ps)]
    _ ≤ L_bar * (1 + ‖θ - θ_ps‖) := mul_le_mul_of_nonneg_right hLbar (by positivity)

/-- **Assumption 4 (diagonal Poisson equation)** (`\label{ass:poisson}`,
`main.tex:370-375, 925`): `hatGradL` is jointly strongly measurable and solves the controlled
Markov chain Poisson equation
`gradL θ z - decoupledGrad D gradL θ θ = hatGradL θ z - (P_θ hatGradL(θ))(z)`. -/
def IsPoissonSolution {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (D : E → Measure Z) (P : Kernel (E × Z) Z) (gradL hatGradL : E → Z → E) : Prop :=
  StronglyMeasurable (Function.uncurry hatGradL) ∧ ∀ (θ : E) (z : Z),
    gradL θ z - decoupledGrad D gradL θ θ =
      hatGradL θ z - kernelExpect (sliceKernel P θ) (hatGradL θ) z

theorem isPoissonSolution_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (D : E → Measure Z) (P : Kernel (E × Z) Z) (gradL hatGradL : E → Z → E) :
    IsPoissonSolution D P gradL hatGradL ↔ StronglyMeasurable (Function.uncurry hatGradL) ∧
      ∀ (θ : E) (z : Z), gradL θ z - decoupledGrad D gradL θ θ =
        hatGradL θ z - kernelExpect (sliceKernel P θ) (hatGradL θ) z := by rfl

@[simp, grind =]
theorem isPoissonSolution_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    {D : E → Measure Z} {P : Kernel (E × Z) Z} {gradL hatGradL : E → Z → E} :
    IsPoissonSolution D P gradL hatGradL ↔ StronglyMeasurable (Function.uncurry hatGradL) ∧
      ∀ (θ : E) (z : Z), gradL θ z - decoupledGrad D gradL θ θ =
        hatGradL θ z - kernelExpect (sliceKernel P θ) (hatGradL θ) z := by rfl

/-- Literal off-diagonal Poisson equation (`\label{eq:poisson}`, `main.tex:373`):
`gradL θ' z - decoupledGrad D gradL θ' θ = hatGradL θ' z - (P_θ hatGradL(θ'))(z)` for all
`θ, θ' : E` and `z : Z`. -/
def IsFullPoissonSolution {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (D : E → Measure Z) (P : Kernel (E × Z) Z) (gradL hatGradL : E → Z → E) : Prop :=
  StronglyMeasurable (Function.uncurry hatGradL) ∧ ∀ (θ θ' : E) (z : Z),
    gradL θ' z - decoupledGrad D gradL θ' θ =
      hatGradL θ' z - kernelExpect (sliceKernel P θ) (hatGradL θ') z

theorem isFullPoissonSolution_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (D : E → Measure Z) (P : Kernel (E × Z) Z) (gradL hatGradL : E → Z → E) :
    IsFullPoissonSolution D P gradL hatGradL ↔ StronglyMeasurable (Function.uncurry hatGradL) ∧
      ∀ (θ θ' : E) (z : Z), gradL θ' z - decoupledGrad D gradL θ' θ =
        hatGradL θ' z - kernelExpect (sliceKernel P θ) (hatGradL θ') z := by rfl

@[simp, grind =]
theorem isFullPoissonSolution_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    {D : E → Measure Z} {P : Kernel (E × Z) Z} {gradL hatGradL : E → Z → E} :
    IsFullPoissonSolution D P gradL hatGradL ↔ StronglyMeasurable (Function.uncurry hatGradL) ∧
      ∀ (θ θ' : E) (z : Z), gradL θ' z - decoupledGrad D gradL θ' θ =
        hatGradL θ' z - kernelExpect (sliceKernel P θ) (hatGradL θ') z := by rfl

/-- Every `IsFullPoissonSolution` restricts on the diagonal `θ' = θ` to `IsPoissonSolution`. -/
theorem IsFullPoissonSolution.isPoissonSolution {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z]
    {D : E → Measure Z} {P : Kernel (E × Z) Z} {gradL hatGradL : E → Z → E}
    (h : IsFullPoissonSolution D P gradL hatGradL) : IsPoissonSolution D P gradL hatGradL :=
  ⟨h.1, fun θ z ↦ h.2 θ θ z⟩

/-- **Assumption 5** (`\label{ass:poisson_bound}`,
`main.tex:376-381`): uniform parameter-Lipschitz smoothness of `P_θ hatGradL(θ)`:
`‖kernelExpect (sliceKernel P θ) (hatGradL θ) z - kernelExpect (sliceKernel P θ') (hatGradL θ') z‖`
`≤ L_PH * ‖θ - θ'‖`. -/
def IsSmoothPoissonKernel {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (L_PH : ℝ) (P : Kernel (E × Z) Z) (hatGradL : E → Z → E) : Prop :=
  0 ≤ L_PH ∧ ∀ (θ θ' : E) (z : Z),
    ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z -
        kernelExpect (sliceKernel P θ') (hatGradL θ') z‖ ≤ L_PH * ‖θ - θ'‖

theorem isSmoothPoissonKernel_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (L_PH : ℝ) (P : Kernel (E × Z) Z) (hatGradL : E → Z → E) :
    IsSmoothPoissonKernel L_PH P hatGradL ↔ 0 ≤ L_PH ∧ ∀ (θ θ' : E) (z : Z),
      ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z -
          kernelExpect (sliceKernel P θ') (hatGradL θ') z‖ ≤ L_PH * ‖θ - θ'‖ := by rfl

@[simp, grind =]
theorem isSmoothPoissonKernel_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    {L_PH : ℝ} {P : Kernel (E × Z) Z} {hatGradL : E → Z → E} :
    IsSmoothPoissonKernel L_PH P hatGradL ↔ 0 ≤ L_PH ∧ ∀ (θ θ' : E) (z : Z),
      ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z -
          kernelExpect (sliceKernel P θ') (hatGradL θ') z‖ ≤ L_PH * ‖θ - θ'‖ := by rfl

/-- **Local linear-growth bound on the Poisson equation solution** (`\label{eq:corr}`, second
inequality, `main.tex:405`): `0 < L_hat` and
`max ‖hatGradL θ z‖ ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤ L_hat * (1 + ‖θ - θ_ps‖)`
for all `θ : E` and `z : Z`. -/
def HasLocallyBoundedPoisson {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (L_hat : ℝ) (P : Kernel (E × Z) Z) (hatGradL : E → Z → E) (θ_ps : E) : Prop :=
  0 < L_hat ∧ ∀ (θ : E) (z : Z),
    max ‖hatGradL θ z‖ ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤ L_hat * (1 + ‖θ - θ_ps‖)

theorem hasLocallyBoundedPoisson_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (L_hat : ℝ) (P : Kernel (E × Z) Z) (hatGradL : E → Z → E) (θ_ps : E) :
    HasLocallyBoundedPoisson L_hat P hatGradL θ_ps ↔ 0 < L_hat ∧ ∀ (θ : E) (z : Z),
      max ‖hatGradL θ z‖ ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤
        L_hat * (1 + ‖θ - θ_ps‖) := by rfl

@[simp, grind =]
theorem hasLocallyBoundedPoisson_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    {L_hat : ℝ} {P : Kernel (E × Z) Z} {hatGradL : E → Z → E} {θ_ps : E} :
    HasLocallyBoundedPoisson L_hat P hatGradL θ_ps ↔ 0 < L_hat ∧ ∀ (θ : E) (z : Z),
      max ‖hatGradL θ z‖ ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤
        L_hat * (1 + ‖θ - θ_ps‖) := by rfl

/-- Pointwise bound on `‖hatGradL θ z‖` from `HasLocallyBoundedPoisson`. -/
theorem HasLocallyBoundedPoisson.norm_hatGradL_le {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z]
    {L_hat : ℝ} {P : Kernel (E × Z) Z} {hatGradL : E → Z → E} {θ_ps : E}
    (h : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps) (θ : E) (z : Z) :
    ‖hatGradL θ z‖ ≤ L_hat * (1 + ‖θ - θ_ps‖) := (le_max_left _ _).trans (h.2 θ z)

/-- Pointwise bound on `‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖` from
`HasLocallyBoundedPoisson`. -/
theorem HasLocallyBoundedPoisson.norm_kernelExpect_le {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z]
    {L_hat : ℝ} {P : Kernel (E × Z) Z} {hatGradL : E → Z → E} {θ_ps : E}
    (h : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps) (θ : E) (z : Z) :
    ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤ L_hat * (1 + ‖θ - θ_ps‖) :=
  (le_max_right _ _).trans (h.2 θ z)

/-- **Uniform norm bound on the Poisson equation solution** (`0 ≤ L_hat`) for non-convex biased
Markovian SA. -/
def HasUniformlyBoundedPoisson {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (L_hat : ℝ) (P : Kernel (E × Z) Z) (hatGradL : E → Z → E) : Prop :=
  0 ≤ L_hat ∧ ∀ (θ : E) (z : Z),
    max ‖hatGradL θ z‖ ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤ L_hat

theorem hasUniformlyBoundedPoisson_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    (L_hat : ℝ) (P : Kernel (E × Z) Z) (hatGradL : E → Z → E) :
    HasUniformlyBoundedPoisson L_hat P hatGradL ↔ 0 ≤ L_hat ∧ ∀ (θ : E) (z : Z),
      max ‖hatGradL θ z‖ ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤ L_hat := by rfl

@[simp, grind =]
theorem hasUniformlyBoundedPoisson_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    {L_hat : ℝ} {P : Kernel (E × Z) Z} {hatGradL : E → Z → E} :
    HasUniformlyBoundedPoisson L_hat P hatGradL ↔ 0 ≤ L_hat ∧ ∀ (θ : E) (z : Z),
      max ‖hatGradL θ z‖ ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤ L_hat := by rfl

/-- Pointwise bound on `‖hatGradL θ z‖` from `HasUniformlyBoundedPoisson`. -/
theorem HasUniformlyBoundedPoisson.norm_hatGradL_le {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z]
    {L_hat : ℝ} {P : Kernel (E × Z) Z} {hatGradL : E → Z → E}
    (h : HasUniformlyBoundedPoisson L_hat P hatGradL) (θ : E) (z : Z) :
    ‖hatGradL θ z‖ ≤ L_hat := (le_max_left _ _).trans (h.2 θ z)

/-- Pointwise bound on `‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖` from
`HasUniformlyBoundedPoisson`. -/
theorem HasUniformlyBoundedPoisson.norm_kernelExpect_le {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z]
    {L_hat : ℝ} {P : Kernel (E × Z) Z} {hatGradL : E → Z → E}
    (h : HasUniformlyBoundedPoisson L_hat P hatGradL) (θ : E) (z : Z) :
    ‖kernelExpect (sliceKernel P θ) (hatGradL θ) z‖ ≤ L_hat :=
  (le_max_right _ _).trans (h.2 θ z)

/-- **Assumption 3'** (`\label{ass:threeprime}`, `main.tex:469-471`) for non-convex performative
learning: uniform oscillation bound `‖gradL θ z - decoupledGrad D gradL θ θ‖ ≤ σ` for all
`θ : E` and `z : Z`. -/
def IsUniformlyBoundedGradNoise {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (σ : ℝ) (D : E → Measure Z) (gradL : E → Z → E) : Prop :=
  0 ≤ σ ∧ ∀ (θ : E) (z : Z), ‖gradL θ z - decoupledGrad D gradL θ θ‖ ≤ σ

theorem isUniformlyBoundedGradNoise_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (σ : ℝ) (D : E → Measure Z) (gradL : E → Z → E) :
    IsUniformlyBoundedGradNoise σ D gradL ↔
      0 ≤ σ ∧ ∀ (θ : E) (z : Z), ‖gradL θ z - decoupledGrad D gradL θ θ‖ ≤ σ := by rfl

@[simp, grind =]
theorem isUniformlyBoundedGradNoise_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {σ : ℝ} {D : E → Measure Z} {gradL : E → Z → E} :
    IsUniformlyBoundedGradNoise σ D gradL ↔
      0 ≤ σ ∧ ∀ (θ : E) (z : Z), ‖gradL θ z - decoupledGrad D gradL θ θ‖ ≤ σ := by rfl

end Assumptions

end Papers.arxiv_2110_00800
end
