module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "A structure-preserving surrogate model for the closure of the moment
   system of the Boltzmann equation using convex deep neural networks", arXiv:2106.09445 (v1),
   https://arxiv.org/abs/2106.09445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09445.InputConvexNet
public import Papers.arxiv_2106_09445.KershawRealizability
public import Papers.arxiv_2106_09445.MinimalEntropy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Multiplier Reconstruction, Sampling Algorithms, Rescaling, and Normalized Entropy

This module formalizes under standard Lean axioms Sections 3.2–3.3 (lines 525–601, excluding
commented draft blocks) of `main.tex` (`arXiv:2106.09445v1`),
re-exporting `Papers.arxiv-2106.09445.KershawRealizability` (normalized/reduced moment spaces and
1D Kershaw bounds).

## Main declarations

* **Multiplier reconstruction, Algorithms 1–2 & boundary blowup**:
  `Papers.arxiv_2106_09445.alpha0Recons`,
  `Papers.arxiv_2106_09445.extendMultiplier`,
  `Papers.arxiv_2106_09445.alpha0Recons_eq_iff`,
  `Papers.arxiv_2106_09445.algSamplingUniformMap`,
  `Papers.arxiv_2106_09445.algSamplingUniformMap_spec`,
  `Papers.arxiv_2106_09445.algSamplingUniformAlphaMap`,
  `Papers.arxiv_2106_09445.algSamplingUniformAlphaMap_spec`,
  `Papers.arxiv_2106_09445.isCompact_image_gradient_mbDualPotential_closedBall`,
  `Papers.arxiv_2106_09445.norm_mbOptimalMultiplier_unbounded_near_boundary`,
  `Papers.arxiv_2106_09445.tendsto_norm_mbOptimalMultiplier_atTop_of_tendsto_frontier`.
* **Inference rescaling & normalized kinetic entropy erratum + repair**:
  `Papers.arxiv_2106_09445.ofLp_zero_pos_of_mem_mbRealizableSet`,
  `Papers.arxiv_2106_09445.mem_mbRealizableSet_normalize_iff`,
  `Papers.arxiv_2106_09445.mem_interior_mbRealizableSet_normalize_iff`,
  `Papers.arxiv_2106_09445.isMaxOn_mbDualObjective_rescaling_iff`,
  `Papers.arxiv_2106_09445.mbOptimalMultiplier_rescaling`,
  `Papers.arxiv_2106_09445.mbMinEntropy_rescaling`,
  `Papers.arxiv_2106_09445.neuralRescaledMultiplier`,
  `Papers.arxiv_2106_09445.neuralRescaledMultiplier_moment_zero`,
  `Papers.arxiv_2106_09445.normalizedKineticEntropyPointwise`,
  `Papers.arxiv_2106_09445.normalizedKineticEntropyIntegral`,
  `Papers.arxiv_2106_09445.normalizedKineticEntropyIntegral_smul`,
  `Papers.arxiv_2106_09445.not_strictConvexOn_normalizedKineticEntropyIntegral`,
  `Papers.arxiv_2106_09445.not_convexOn_normalizedKineticEntropyPointwise`,
  `Papers.arxiv_2106_09445.not_convexOn_normalizedKineticEntropyIntegral`,
  `Papers.arxiv_2106_09445.fixedMassDensitySlice`,
  `Papers.arxiv_2106_09445.convexOn_normalizedKineticEntropyIntegral_fixedMass`,
  `Papers.arxiv_2106_09445.normalizedKineticEntropyIntegral_convex_lt_of_not_ae_eq`,
  `Papers.arxiv_2106_09445.strictConvexOn_normalizedKineticEntropyIntegral_unitMass`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`, lines 525–601):
* `\label{eq_alpha0_recons}`, `\label{alg_samplingUniformAlpha}`
  (lines 525–576): `alpha0Recons`, `extendMultiplier`, `alpha0Recons_eq_iff`,
  `algSamplingUniformMap`, `algSamplingUniformAlphaMap`,
  `norm_mbOptimalMultiplier_unbounded_near_boundary`.
* Section 3.3 (lines 581–601): `mbOptimalMultiplier_rescaling`, `mbMinEntropy_rescaling`,
  `isMaxOn_mbDualObjective_rescaling_iff`, `neuralRescaledMultiplier`,
  `normalizedKineticEntropyPointwise`, `normalizedKineticEntropyIntegral`, counterexamples and
  fixed-mass repair.

## Formalization Notes

* Normalized kinetic entropy convexity (lines 598–600 of `arXiv:2106.09445v1`): the source claims
  $\overline{\eta}(f) = \eta(f / \langle f \rangle)$ is still a strictly convex function. In fact,
  positive scaling $f \mapsto c f$ makes $\int_M \overline{\eta}(f)\,d\mu$ scale-invariant
  (`normalizedKineticEntropyIntegral_smul`, refuting `StrictConvexOn`), and both the pointwise
  and integral functionals fail even plain convexity on the cone of positive integrable functions
  (`not_convexOn_normalizedKineticEntropyPointwise`,
  `not_convexOn_normalizedKineticEntropyIntegral`). Convexity (strict modulo $\mu$-a.e. equality)
  is restored on fixed-mass slices $\langle f \rangle = u_0 > 0$
  (`strictConvexOn_normalizedKineticEntropyIntegral_unitMass`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2106_09445

/-! ### 3. Zeroth-Multiplier Reconstruction, Sampling Algorithms, and Boundary Blowup -/

section MultiplierReconstructionAndSampling

variable {V : Type*} [MeasurableSpace V] {N : ℕ}

/-- Zeroth Lagrange multiplier reconstruction:
$\alpha_0(\alpha^r) = -\ln \langle \exp(\alpha^r \cdot m^r) \rangle$. -/
def alpha0Recons (μ : Measure V) (M : Set V) (mr : V → EuclideanSpace ℝ (Fin N))
    (αr : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -Real.log (∫ v in M, Real.exp ⟪αr, mr v⟫_ℝ ∂μ)

/-- Definitional unfolding of `alpha0Recons`. -/
theorem alpha0Recons_def (μ : Measure V) (M : Set V) (mr : V → EuclideanSpace ℝ (Fin N))
    (αr : EuclideanSpace ℝ (Fin N)) :
    alpha0Recons μ M mr αr = -Real.log (∫ v in M, Real.exp ⟪αr, mr v⟫_ℝ ∂μ) :=
  rfl

/-- Pointwise evaluation equation for `alpha0Recons`. -/
@[simp, grind =]
theorem alpha0Recons_apply (μ : Measure V) (M : Set V) (mr : V → EuclideanSpace ℝ (Fin N))
    (αr : EuclideanSpace ℝ (Fin N)) :
    alpha0Recons μ M mr αr = -Real.log (∫ v in M, Real.exp ⟪αr, mr v⟫_ℝ ∂μ) :=
  rfl

/-- Assemble a full multiplier $\alpha = (\alpha_0, \alpha^r) \in \mathbb{R}^{N+1}$ from
`α₀` and reduced multiplier `αr`. -/
def extendMultiplier (α₀ : ℝ) (αr : EuclideanSpace ℝ (Fin N)) : MomentSpace N :=
  extendReducedMoment α₀ αr

/-- Definitional unfolding of `extendMultiplier`. -/
theorem extendMultiplier_def (α₀ : ℝ) (αr : EuclideanSpace ℝ (Fin N)) :
    extendMultiplier α₀ αr = extendReducedMoment α₀ αr :=
  rfl

/-- Evaluation equation for `extendMultiplier`. -/
@[simp, grind =]
theorem extendMultiplier_apply (α₀ : ℝ) (αr : EuclideanSpace ℝ (Fin N)) :
    extendMultiplier α₀ αr = extendReducedMoment α₀ αr :=
  rfl

/-- Inner product splitting for extended multipliers and normalized basis vectors:
$\langle (\alpha_0, \alpha^r), (1, m^r) \rangle = \alpha_0 + \langle \alpha^r, m^r \rangle$. -/
theorem inner_extendMultiplier_extendReducedMoment (α₀ : ℝ)
    (αr mr_v : EuclideanSpace ℝ (Fin N)) :
    ⟪extendMultiplier α₀ αr, extendReducedMoment 1 mr_v⟫_ℝ = α₀ + ⟪αr, mr_v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_succ]
  simp [star_trivial]

private lemma measure_pos_of_span_top [TopologicalSpace V] {μ : Measure V} {M : Set V}
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hspan : Submodule.span ℝ (m '' M) = ⊤) :
    0 < μ M := by
  have hM_ne : M.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hsp : (⊤ : Submodule ℝ (MomentSpace N)) = ⊥ := by
      rw [← hspan, h, image_empty, Submodule.span_empty]
    have h0 : (EuclideanSpace.single 0 (1 : ℝ) : MomentSpace N) = 0 := by
      rw [← Submodule.mem_bot ℝ, ← hsp]; exact Submodule.mem_top
    have h1 := congrArg (fun w : MomentSpace N ↦ w.ofLp 0) h0
    simp at h1
  simpa only [univ_inter] using hpos univ isOpen_univ (by simpa only [univ_inter] using hM_ne)

omit [MeasurableSpace V] in
private lemma continuousOn_extendReducedMoment [TopologicalSpace V] {M : Set V}
    {m : V → MomentSpace N} {mr : V → EuclideanSpace ℝ (Fin N)}
    (hmr : ContinuousOn mr M) (hm_eq : ∀ v ∈ M, m v = extendReducedMoment 1 (mr v)) :
    ContinuousOn m M :=
  ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 fun i ↦ by
      induction i using Fin.cases with
      | zero => exact continuousOn_const
      | succ j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hmr)).congr
    hm_eq

private lemma integral_exp_reduced_pos [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hμ_pos : 0 < μ M)
    {mr : V → EuclideanSpace ℝ (Fin N)} (hmr : ContinuousOn mr M)
    (αr : EuclideanSpace ℝ (Fin N)) :
    0 < ∫ v in M, Real.exp ⟪αr, mr v⟫_ℝ ∂μ := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have hint : IntegrableOn (fun v ↦ Real.exp ⟪αr, mr v⟫_ℝ) M μ :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.inner hmr)).integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  have hsupp : Function.support (fun v ↦ Real.exp ⟪αr, mr v⟫_ℝ) = univ :=
    Function.support_eq_univ fun v ↦ (Real.exp_pos _).ne'
  rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun v ↦ (Real.exp_pos _).le) hint, hsupp, Measure.restrict_apply_univ]
  exact hμ_pos

/-- **Zeroth-multiplier normalization characterization**: when
`m v = (1, mr v)` on `M` and `0 < μ M`, the reconstructed density has unit zeroth moment
$\langle \exp((\alpha_0, \alpha^r) \cdot m) \rangle = 1$ iff $\alpha_0 = \alpha_0(\alpha^r)$. -/
theorem alpha0Recons_eq_iff [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hμ_pos : 0 < μ M)
    {m : V → MomentSpace N} {mr : V → EuclideanSpace ℝ (Fin N)}
    (hmr : ContinuousOn mr M) (hm_eq : ∀ v ∈ M, m v = extendReducedMoment 1 (mr v))
    (α₀ : ℝ) (αr : EuclideanSpace ℝ (Fin N)) :
    (momentVec μ M m (mbReconstructedDensity m (extendMultiplier α₀ αr))).ofLp 0 = 1 ↔
      α₀ = alpha0Recons μ M mr αr := by
  have hm := continuousOn_extendReducedMoment hmr hm_eq
  have hsmul := integrableOn_mbReconstructed_smul (μ := μ) hM hM_meas hm (extendMultiplier α₀ αr)
  rw [momentVec_ofLp_eq hsmul 0]
  have hcongr : (∫ v in M, (m v).ofLp 0 * mbReconstructedDensity m (extendMultiplier α₀ αr) v ∂μ) =
      Real.exp α₀ * ∫ v in M, Real.exp ⟪αr, mr v⟫_ℝ ∂μ := by
    have hfun : EqOn
        (fun v ↦ (m v).ofLp 0 * mbReconstructedDensity m (extendMultiplier α₀ αr) v)
        (fun v ↦ Real.exp α₀ * Real.exp ⟪αr, mr v⟫_ℝ) M := fun v hv ↦ by
      dsimp only
      rw [mbReconstructedDensity_apply, hm_eq v hv, extendReducedMoment_ofLp_zero, one_mul,
        inner_extendMultiplier_extendReducedMoment, Real.exp_add]
    rw [setIntegral_congr_fun hM_meas hfun, integral_const_mul]
  have hI_pos := integral_exp_reduced_pos hM hM_meas hμ_pos hmr αr
  rw [hcongr, alpha0Recons_apply]
  constructor
  · intro h1
    have hexp : Real.exp α₀ = (∫ v in M, Real.exp ⟪αr, mr v⟫_ℝ ∂μ)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [← Real.log_exp α₀, hexp, Real.log_inv]
  · intro hα
    rw [hα, Real.exp_neg, Real.exp_log hI_pos, inv_mul_cancel₀ hI_pos.ne']

/-- **Algorithm 1** map sending a normalized interior moment `u`
to the training triple `(u, α_u(u), h(u))`. -/
def algSamplingUniformMap (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) : MomentSpace N × MomentSpace N × ℝ :=
  (u, mbOptimalMultiplier μ M m u, mbMinEntropy μ M m u)

/-- Definitional unfolding of `algSamplingUniformMap`. -/
theorem algSamplingUniformMap_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) :
    algSamplingUniformMap μ M m u = (u, mbOptimalMultiplier μ M m u, mbMinEntropy μ M m u) :=
  rfl

/-- **Algorithm 1 soundness specification**: for any
`u ∈ mbNormRealizableSet μ M m ∩ interior (mbRealizableSet μ M m)`, the output `(u, α, h)`
satisfies exact moment consistency, dual optimality, primal minimal-entropy attainment, and
zeroth-multiplier reconstruction `α₀ = alpha0Recons μ M mr (reduceMoment α)`. -/
theorem algSamplingUniformMap_spec [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} {mr : V → EuclideanSpace ℝ (Fin N)}
    (hmr : ContinuousOn mr M) (hm_eq : ∀ v ∈ M, m v = extendReducedMoment 1 (mr v))
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu_norm : u ∈ mbNormRealizableSet μ M m)
    (hu_int : u ∈ interior (mbRealizableSet μ M m)) :
    let out := algSamplingUniformMap μ M m u
    out.1.ofLp 0 = 1 ∧
    momentVec μ M m (mbReconstructedDensity m out.2.1) = out.1 ∧
    IsMaxOn (mbDualObjective μ M m out.1) univ out.2.1 ∧
    out.2.2 = ∫ v in M, mbEntropy (mbReconstructedDensity m out.2.1 v) ∂μ ∧
    out.2.1.ofLp 0 = alpha0Recons μ M mr (reduceMoment out.2.1) := by
  have hm := continuousOn_extendReducedMoment hmr hm_eq
  have hμ_pos := measure_pos_of_span_top hpos hspan
  have hmom := momentVec_mbReconstructedDensity_mbOptimalMultiplier (μ := μ)
    hM hM_meas hpos hm hspan hu_int
  have hmax := isMaxOn_mbDualObjective_mbOptimalMultiplier (μ := μ)
    hM hM_meas hpos hm hspan hu_int
  have hent := mbMinEntropy_eq_integral (μ := μ) hM hM_meas hpos hm hspan hu_int
  have hα0 : (mbOptimalMultiplier μ M m u).ofLp 0 =
      alpha0Recons μ M mr (reduceMoment (mbOptimalMultiplier μ M m u)) := by
    have hrecons : extendMultiplier ((mbOptimalMultiplier μ M m u).ofLp 0)
        (reduceMoment (mbOptimalMultiplier μ M m u)) = mbOptimalMultiplier μ M m u :=
      extendReducedMoment_reduceMoment _
    rw [← alpha0Recons_eq_iff hM hM_meas hμ_pos hmr hm_eq, hrecons, hmom]
    exact hu_norm.2
  exact ⟨hu_norm.2, hmom, hmax, hent, hα0⟩

/-- **Algorithm 2** map sending a reduced multiplier `αr`
directly to `(u, α, h)` via `α₀ = alpha0Recons μ M mr αr` and moment forward evaluation. -/
def algSamplingUniformAlphaMap (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) :
    MomentSpace N × MomentSpace N × ℝ :=
  let α := extendMultiplier (alpha0Recons μ M mr αr) αr
  let u := momentVec μ M m (mbReconstructedDensity m α)
  (u, α, mbMinEntropy μ M m u)

/-- Definitional unfolding of `algSamplingUniformAlphaMap`. -/
theorem algSamplingUniformAlphaMap_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) :
    algSamplingUniformAlphaMap μ M m mr αr =
      let α := extendMultiplier (alpha0Recons μ M mr αr) αr
      let u := momentVec μ M m (mbReconstructedDensity m α)
      (u, α, mbMinEntropy μ M m u) :=
  rfl

/-- **Algorithm 2 soundness specification**: for every reduced
multiplier `αr : EuclideanSpace ℝ (Fin N)`, `algSamplingUniformAlphaMap` produces a normalized
interior moment `u ∈ mbNormRealizableSet μ M m ∩ interior (mbRealizableSet μ M m)` whose
optimal multiplier is `α = extendMultiplier (alpha0Recons μ M mr αr) αr` and whose minimal
entropy equals `⟪α, u⟫ - h_*(α) = ∫_M η(f_α) dμ`. -/
theorem algSamplingUniformAlphaMap_spec [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} {mr : V → EuclideanSpace ℝ (Fin N)}
    (hmr : ContinuousOn mr M) (hm_eq : ∀ v ∈ M, m v = extendReducedMoment 1 (mr v))
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (αr : EuclideanSpace ℝ (Fin N)) :
    let out := algSamplingUniformAlphaMap μ M m mr αr
    out.1 ∈ mbNormRealizableSet μ M m ∧
    out.1 ∈ interior (mbRealizableSet μ M m) ∧
    mbOptimalMultiplier μ M m out.1 = out.2.1 ∧
    IsMaxOn (mbDualObjective μ M m out.1) univ out.2.1 ∧
    out.2.2 = ⟪out.2.1, out.1⟫_ℝ - mbDualPotential μ M m out.2.1 ∧
    out.2.2 = ∫ v in M, mbEntropy (mbReconstructedDensity m out.2.1 v) ∂μ := by
  have hm := continuousOn_extendReducedMoment hmr hm_eq
  have hμ_pos := measure_pos_of_span_top hpos hspan
  dsimp only [algSamplingUniformAlphaMap]
  set α := extendMultiplier (alpha0Recons μ M mr αr) αr
  set u := momentVec μ M m (mbReconstructedDensity m α)
  have hu_grad : u = gradient (mbDualPotential μ M m) α :=
    (gradient_mbDualPotential (μ := μ) hM hM_meas hm α).symm
  have hu_int : u ∈ interior (mbRealizableSet μ M m) := by
    rw [← range_gradient_mbDualPotential_eq_interior_mbRealizableSet (μ := μ)
      hM hM_meas hpos hm hspan, hu_grad]
    exact mem_range_self α
  have hu0 : u.ofLp 0 = 1 :=
    (alpha0Recons_eq_iff hM hM_meas hμ_pos hmr hm_eq (alpha0Recons μ M mr αr) αr).2 rfl
  have hu_norm : u ∈ mbNormRealizableSet μ M m := ⟨interior_subset hu_int, hu0⟩
  have hopt : mbOptimalMultiplier μ M m u = α := by
    rw [hu_grad]
    exact mbOptimalMultiplier_gradient_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan α
  have hmax : IsMaxOn (mbDualObjective μ M m u) univ α := by
    rw [← hopt]
    exact isMaxOn_mbDualObjective_mbOptimalMultiplier (μ := μ) hM hM_meas hpos hm hspan hu_int
  have hdual : mbMinEntropy μ M m u = ⟪α, u⟫_ℝ - mbDualPotential μ M m α := by
    rw [← hopt]
    exact mbMinEntropy_eq_dual (μ := μ) hM hM_meas hpos hm hspan hu_int
  have hint : mbMinEntropy μ M m u =
      ∫ v in M, mbEntropy (mbReconstructedDensity m α v) ∂μ := by
    rw [← hopt]
    exact mbMinEntropy_eq_integral (μ := μ) hM hM_meas hpos hm hspan hu_int
  exact ⟨hu_norm, hu_int, hopt, hmax, hdual, hint⟩

/-- Compactness of the moment image of every closed multiplier ball under $\nabla h_*$, lying
strictly inside $\mathrm{int}(\mathcal{R})$. -/
theorem isCompact_image_gradient_mbDualPotential_closedBall [TopologicalSpace V]
    [OpensMeasurableSpace V] {μ : Measure V} {M : Set V} (hM : IsCompact M)
    (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (R : ℝ) :
    IsCompact (gradient (mbDualPotential μ M m) '' Metric.closedBall 0 R) ∧
      gradient (mbDualPotential μ M m) '' Metric.closedBall 0 R ⊆
        interior (mbRealizableSet μ M m) := by
  have hcont : Continuous (gradient (mbDualPotential μ M m)) := by
    have hcd : ContDiff ℝ 1 (mbDualPotential μ M m) :=
      (contDiff_mbDualPotential (μ := μ) hM hM_meas hm).of_le (by norm_num)
    change Continuous fun α ↦
      (InnerProductSpace.toDual ℝ (MomentSpace N)).symm (fderiv ℝ (mbDualPotential μ M m) α)
    exact (InnerProductSpace.toDual ℝ (MomentSpace N)).symm.continuous.comp
      (hcd.continuous_fderiv (by simp))
  refine ⟨(isCompact_closedBall (0 : MomentSpace N) R).image hcont, ?_⟩
  rw [← range_gradient_mbDualPotential_eq_interior_mbRealizableSet (μ := μ)
    hM hM_meas hpos hm hspan]
  exact image_subset_range _ _

/-- **Multiplier norm blowup near the realizability boundary**: for every multiplier radius `R`
and every boundary point `u_b ∈ frontier (mbRealizableSet μ M m)`, there is an open neighborhood
of `u_b` on whose interior intersection `‖mbOptimalMultiplier μ M m u‖ > R`. -/
theorem norm_mbOptimalMultiplier_unbounded_near_boundary [TopologicalSpace V]
    [OpensMeasurableSpace V] {μ : Measure V} {M : Set V} (hM : IsCompact M)
    (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    (R : ℝ) {u_b : MomentSpace N} (hu_b : u_b ∈ frontier (mbRealizableSet μ M m)) :
    ∃ U ∈ 𝓝 u_b, ∀ u ∈ U ∩ interior (mbRealizableSet μ M m),
      R < ‖mbOptimalMultiplier μ M m u‖ := by
  obtain ⟨hK_comp, hK_sub⟩ :=
    isCompact_image_gradient_mbDualPotential_closedBall hM hM_meas hpos hm hspan R
  set K := gradient (mbDualPotential μ M m) '' Metric.closedBall 0 R
  have hu_not_int : u_b ∉ interior (mbRealizableSet μ M m) := hu_b.2
  have hu_not_K : u_b ∉ K := fun h ↦ hu_not_int (hK_sub h)
  refine ⟨Kᶜ, hK_comp.isClosed.isOpen_compl.mem_nhds hu_not_K, fun u ⟨hu_nK, hu_int⟩ ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hmem_ball : mbOptimalMultiplier μ M m u ∈ Metric.closedBall (0 : MomentSpace N) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hle
  have hu_eq : gradient (mbDualPotential μ M m) (mbOptimalMultiplier μ M m u) = u := by
    rw [gradient_mbDualPotential (μ := μ) hM hM_meas hm]
    exact momentVec_mbReconstructedDensity_mbOptimalMultiplier (μ := μ)
      hM hM_meas hpos hm hspan hu_int
  exact hu_nK ⟨mbOptimalMultiplier μ M m u, hmem_ball, hu_eq⟩

/-- Sequential form of boundary multiplier blowup: any sequence of interior moments converging
to `u_b ∈ frontier (mbRealizableSet μ M m)` has `‖mbOptimalMultiplier μ M m (u n)‖ → ∞`. -/
theorem tendsto_norm_mbOptimalMultiplier_atTop_of_tendsto_frontier [TopologicalSpace V]
    [OpensMeasurableSpace V] {μ : Measure V} {M : Set V} (hM : IsCompact M)
    (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u_b : MomentSpace N} (hu_b : u_b ∈ frontier (mbRealizableSet μ M m))
    {u : ℕ → MomentSpace N} (hu_int : ∀ n, u n ∈ interior (mbRealizableSet μ M m))
    (hu_tend : Tendsto u atTop (𝓝 u_b)) :
    Tendsto (fun n ↦ ‖mbOptimalMultiplier μ M m (u n)‖) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro R
  obtain ⟨U, hU_nhds, hU_gt⟩ :=
    norm_mbOptimalMultiplier_unbounded_near_boundary hM hM_meas hpos hm hspan R hu_b
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hu_tend hU_nhds)
  exact ⟨N₀, fun n hn ↦ (hU_gt (u n) ⟨hN₀ n hn, hu_int n⟩).le⟩

end MultiplierReconstructionAndSampling

/-! ### 4. Section 3.3 Inference Rescaling and Normalized Kinetic Entropy -/

section InferenceRescalingAndNormalizedEntropy

variable {V : Type*} [MeasurableSpace V] {N : ℕ}

/-- Every realizable moment `u ∈ mbRealizableSet μ M m` has strictly positive zeroth coordinate
`0 < u.ofLp 0` when `(m v).ofLp 0 = 1` on `M` and `0 < μ M`. -/
theorem ofLp_zero_pos_of_mem_mbRealizableSet {μ : Measure V} {M : Set V}
    (hM_meas : MeasurableSet M) (hμ_pos : 0 < μ M) {m : V → MomentSpace N}
    (hm₀ : ∀ v ∈ M, (m v).ofLp 0 = 1) {u : MomentSpace N} (hu : u ∈ mbRealizableSet μ M m) :
    0 < u.ofLp 0 := by
  rcases hu with ⟨g, _, hg_pos, hg_smul, hg_int, _, rfl⟩
  rw [momentVec_ofLp_eq hg_smul 0]
  have hcongr : (∫ v in M, (m v).ofLp 0 * g v ∂μ) = ∫ v in M, g v ∂μ :=
    setIntegral_congr_fun hM_meas fun v hv ↦ by rw [hm₀ v hv, one_mul]
  rw [hcongr, integral_pos_iff_support_of_nonneg_ae _ hg_int]
  · calc (0 : ENNReal) < μ M := hμ_pos
      _ = (μ.restrict M) M := by rw [Measure.restrict_apply hM_meas, inter_self]
      _ ≤ (μ.restrict M) (Function.support g) :=
        measure_mono fun v hv ↦ ne_of_gt (hg_pos v hv)
  · filter_upwards [ae_restrict_mem hM_meas] with v hv
    exact (hg_pos v hv).le

private lemma smul_mem_mbRealizableSet_iff {μ : Measure V} {M : Set V} {m : V → MomentSpace N}
    {c : ℝ} (hc : 0 < c) (u : MomentSpace N) :
    c • u ∈ mbRealizableSet μ M m ↔ u ∈ mbRealizableSet μ M m := by
  have hpos_smul : ∀ (k : ℝ), 0 < k → ∀ w ∈ mbRealizableSet μ M m,
      k • w ∈ mbRealizableSet μ M m := by
    rintro k hk w ⟨g, hg_meas, hg_pos, hg_smul, hg_int, hg_ent, rfl⟩
    refine ⟨fun v ↦ k * g v, hg_meas.const_mul k, fun v hv ↦ mul_pos hk (hg_pos v hv), ?_,
      hg_int.const_mul k, ?_, ?_⟩
    · have heq : (fun v ↦ (k * g v) • m v) = fun v ↦ k • (g v • m v) :=
        funext fun v ↦ mul_smul k (g v) (m v)
      rw [heq]; exact hg_smul.smul k
    · have heq : (fun v ↦ mbEntropy (k * g v)) =
          fun v ↦ (k * Real.log k) * g v + k * mbEntropy (g v) := by
        ext v
        by_cases hgv : 0 < g v
        · simp only [mbEntropy_def, Real.log_mul hk.ne' hgv.ne']
          ring
        · have hle : g v ≤ 0 := not_lt.1 hgv
          by_cases hz : g v = 0
          · simp [hz, mbEntropy_def]
          · have hlt : g v < 0 := lt_of_le_of_ne hle hz
            simp only [mbEntropy_def]
            have h1 : Real.log (k * g v) = Real.log k + Real.log (g v) := by
              rw [← Real.log_abs, abs_mul, abs_of_pos hk, Real.log_mul hk.ne'
                (abs_ne_zero.2 hlt.ne), Real.log_abs]
            rw [h1]; ring
      rw [heq]
      exact (hg_int.const_mul _).add (hg_ent.const_mul k)
    · rw [momentVec_def, momentVec_def, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [mul_smul]
  refine ⟨fun h ↦ ?_, hpos_smul c hc u⟩
  have hinv := hpos_smul c⁻¹ (inv_pos.2 hc) (c • u) h
  simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hinv

/-- Realizability invariance under normalization: when `0 < u.ofLp 0`,
`normalizeMoment u ∈ mbRealizableSet μ M m ↔ u ∈ mbRealizableSet μ M m`. -/
theorem mem_mbRealizableSet_normalize_iff {μ : Measure V} {M : Set V} {m : V → MomentSpace N}
    {u : MomentSpace N} (hu₀ : 0 < u.ofLp 0) :
    normalizeMoment u ∈ mbRealizableSet μ M m ↔ u ∈ mbRealizableSet μ M m :=
  smul_mem_mbRealizableSet_iff (inv_pos.2 hu₀) u

/-- Interior realizability invariance under normalization: when `0 < u.ofLp 0`,
`normalizeMoment u ∈ interior (mbRealizableSet μ M m) ↔ u ∈ interior (mbRealizableSet μ M m)`. -/
theorem mem_interior_mbRealizableSet_normalize_iff {μ : Measure V} {M : Set V}
    {m : V → MomentSpace N} {u : MomentSpace N} (hu₀ : 0 < u.ofLp 0) :
    normalizeMoment u ∈ interior (mbRealizableSet μ M m) ↔
      u ∈ interior (mbRealizableSet μ M m) := by
  let h : MomentSpace N ≃ₜ MomentSpace N :=
    Homeomorph.smulOfNeZero (u.ofLp 0)⁻¹ (inv_ne_zero hu₀.ne')
  have hpre : h ⁻¹' mbRealizableSet μ M m = mbRealizableSet μ M m := by
    ext w
    exact smul_mem_mbRealizableSet_iff (inv_pos.2 hu₀) w
  have hint := h.preimage_interior (mbRealizableSet μ M m)
  rw [hpre] at hint
  exact Set.ext_iff.1 hint u

private lemma inner_single_zero (c : ℝ) (w : MomentSpace N) :
    ⟪(EuclideanSpace.single 0 c : MomentSpace N), w⟫_ℝ = c * w.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin (N + 1))]
  · simp [EuclideanSpace.single, star_trivial, mul_comm]
  · intro i _ hi
    simp [EuclideanSpace.single, hi]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- **Dual objective rescaling equivalence** (Section 3.3): when $m_0(v) = 1$ on $M$ and
$u_0 > 0$, $\alpha = \overline{\alpha} + e_0 \ln u_0$ maximizes `mbDualObjective μ M m u` iff
$\overline{\alpha}$ maximizes `mbDualObjective μ M m (normalizeMoment u)`. -/
theorem isMaxOn_mbDualObjective_rescaling_iff {μ : Measure V} {M : Set V}
    (hM_meas : MeasurableSet M) {m : V → MomentSpace N} (hm₀ : ∀ v ∈ M, (m v).ofLp 0 = 1)
    {u : MomentSpace N} (hu₀ : 0 < u.ofLp 0) (α_bar : MomentSpace N) :
    IsMaxOn (mbDualObjective μ M m u) univ
        (α_bar + EuclideanSpace.single 0 (Real.log (u.ofLp 0))) ↔
      IsMaxOn (mbDualObjective μ M m (normalizeMoment u)) univ α_bar := by
  let e₀ : MomentSpace N := EuclideanSpace.single 0 (Real.log (u.ofLp 0))
  have hpot : ∀ β : MomentSpace N,
      mbDualPotential μ M m (β + e₀) = u.ofLp 0 * mbDualPotential μ M m β := fun β ↦ by
    rw [mbDualPotential_apply, mbDualPotential_apply, ← integral_const_mul]
    refine setIntegral_congr_fun hM_meas fun v hv ↦ ?_
    rw [inner_add_left, inner_single_zero, hm₀ v hv, mul_one,
      Real.exp_add, Real.exp_log hu₀, mul_comm]
  have hobj : ∀ β : MomentSpace N,
      mbDualObjective μ M m u (β + e₀) =
        u.ofLp 0 * mbDualObjective μ M m (normalizeMoment u) β +
          u.ofLp 0 * Real.log (u.ofLp 0) := fun β ↦ by
    have hsm : u = u.ofLp 0 • normalizeMoment u := by
      rw [normalizeMoment_def, smul_smul, mul_inv_cancel₀ hu₀.ne', one_smul]
    simp only [mbDualObjective_apply, hpot β, inner_add_left]
    rw [inner_single_zero]
    conv_lhs => lhs; lhs; rw [hsm, inner_smul_right]
    ring
  constructor
  · intro hmax β _
    have hle : mbDualObjective μ M m u (β + e₀) ≤ mbDualObjective μ M m u (α_bar + e₀) :=
      hmax (mem_univ (β + e₀))
    rw [hobj β, hobj α_bar] at hle
    exact le_of_mul_le_mul_left (by linarith) hu₀
  · intro hmax β _
    have hβ : β = (β - e₀) + e₀ := by abel
    change mbDualObjective μ M m u β ≤ mbDualObjective μ M m u (α_bar + e₀)
    rw [hβ, hobj (β - e₀), hobj α_bar]
    have hle : mbDualObjective μ M m (normalizeMoment u) (β - e₀) ≤
        mbDualObjective μ M m (normalizeMoment u) α_bar := hmax (mem_univ (β - e₀))
    have hmul := mul_le_mul_of_nonneg_left hle hu₀.le
    linarith

/-- **Section 3.3 optimal multiplier rescaling identity**:
$\alpha_u(u) = \alpha_u(\overline{u}) + e_0 \ln u_0$. -/
theorem mbOptimalMultiplier_rescaling [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M) (hm₀ : ∀ v ∈ M, (m v).ofLp 0 = 1)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    mbOptimalMultiplier μ M m u =
      mbOptimalMultiplier μ M m (normalizeMoment u) +
        EuclideanSpace.single 0 (Real.log (u.ofLp 0)) := by
  have hμ_pos := measure_pos_of_span_top hpos hspan
  have hu₀ : 0 < u.ofLp 0 :=
    ofLp_zero_pos_of_mem_mbRealizableSet hM_meas hμ_pos hm₀ (interior_subset hu)
  have hu_bar_int : normalizeMoment u ∈ interior (mbRealizableSet μ M m) :=
    (mem_interior_mbRealizableSet_normalize_iff hu₀).2 hu
  have hmax_bar := isMaxOn_mbDualObjective_mbOptimalMultiplier (μ := μ)
    hM hM_meas hpos hm hspan hu_bar_int
  have hmax_u := (isMaxOn_mbDualObjective_rescaling_iff hM_meas hm₀ hu₀ _).2 hmax_bar
  exact (eq_mbOptimalMultiplier_of_isMaxOn_mbDualObjective (μ := μ)
    hM hM_meas hpos hm hspan hu hmax_u).symm

/-- **Section 3.3 minimal-entropy rescaling identity**:
$h(u) = u_0\,h(\overline{u}) + u_0 \ln u_0$. -/
theorem mbMinEntropy_rescaling [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M) (hm₀ : ∀ v ∈ M, (m v).ofLp 0 = 1)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    mbMinEntropy μ M m u =
      u.ofLp 0 * mbMinEntropy μ M m (normalizeMoment u) +
        u.ofLp 0 * Real.log (u.ofLp 0) := by
  have hμ_pos := measure_pos_of_span_top hpos hspan
  have hu₀ : 0 < u.ofLp 0 :=
    ofLp_zero_pos_of_mem_mbRealizableSet hM_meas hμ_pos hm₀ (interior_subset hu)
  have hu_bar_int : normalizeMoment u ∈ interior (mbRealizableSet μ M m) :=
    (mem_interior_mbRealizableSet_normalize_iff hu₀).2 hu
  rw [mbMinEntropy_eq_dual (μ := μ) hM hM_meas hpos hm hspan hu,
    mbMinEntropy_eq_dual (μ := μ) hM hM_meas hpos hm hspan hu_bar_int]
  set α_bar := mbOptimalMultiplier μ M m (normalizeMoment u)
  let e₀ : MomentSpace N := EuclideanSpace.single 0 (Real.log (u.ofLp 0))
  rw [mbOptimalMultiplier_rescaling hM hM_meas hpos hm hm₀ hspan hu]
  have hpot : mbDualPotential μ M m (α_bar + e₀) = u.ofLp 0 * mbDualPotential μ M m α_bar := by
    rw [mbDualPotential_apply, mbDualPotential_apply, ← integral_const_mul]
    refine setIntegral_congr_fun hM_meas fun v hv ↦ ?_
    rw [inner_add_left, inner_single_zero, hm₀ v hv, mul_one,
      Real.exp_add, Real.exp_log hu₀, mul_comm]
  have hsm : u = u.ofLp 0 • normalizeMoment u := by
    rw [normalizeMoment_def, smul_smul, mul_inv_cancel₀ hu₀.ne', one_smul]
  have hinner : ⟪α_bar + e₀, u⟫_ℝ =
      u.ofLp 0 * ⟪α_bar, normalizeMoment u⟫_ℝ + u.ofLp 0 * Real.log (u.ofLp 0) := by
    rw [inner_add_left, inner_single_zero]
    conv_lhs => lhs; rw [hsm, inner_smul_right]
    ring
  rw [hpot, hinner]
  ring

/-- Neural inference rescaled multiplier map (Section 3.3):
$\alpha_\theta(u) = (\alpha_0(\nabla h_\theta(\overline{u}^r)) + \ln u_0,
\nabla h_\theta(\overline{u}^r))$. -/
def neuralRescaledMultiplier (μ : Measure V) (M : Set V) (mr : V → EuclideanSpace ℝ (Fin N))
    (hθ : EuclideanSpace ℝ (Fin N) → ℝ) (u : MomentSpace N) : MomentSpace N :=
  let αr := gradient hθ (reduceMoment (normalizeMoment u))
  extendMultiplier (alpha0Recons μ M mr αr + Real.log (u.ofLp 0)) αr

/-- Definitional unfolding of `neuralRescaledMultiplier`. -/
theorem neuralRescaledMultiplier_def (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (hθ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : MomentSpace N) :
    neuralRescaledMultiplier μ M mr hθ u =
      let αr := gradient hθ (reduceMoment (normalizeMoment u))
      extendMultiplier (alpha0Recons μ M mr αr + Real.log (u.ofLp 0)) αr :=
  rfl

/-- Evaluation equation for `neuralRescaledMultiplier`. -/
@[simp, grind =]
theorem neuralRescaledMultiplier_apply (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (hθ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : MomentSpace N) :
    neuralRescaledMultiplier μ M mr hθ u =
      let αr := gradient hθ (reduceMoment (normalizeMoment u))
      extendMultiplier (alpha0Recons μ M mr αr + Real.log (u.ofLp 0)) αr :=
  rfl

/-- **Exact zeroth-moment consistency of `neuralRescaledMultiplier`**: for any `hθ` and any
`u` with `0 < u.ofLp 0`, the reconstructed density reproduces `u.ofLp 0` identically. -/
theorem neuralRescaledMultiplier_moment_zero [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hμ_pos : 0 < μ M)
    {m : V → MomentSpace N} {mr : V → EuclideanSpace ℝ (Fin N)}
    (hmr : ContinuousOn mr M) (hm_eq : ∀ v ∈ M, m v = extendReducedMoment 1 (mr v))
    (hθ : EuclideanSpace ℝ (Fin N) → ℝ) {u : MomentSpace N} (hu₀ : 0 < u.ofLp 0) :
    (momentVec μ M m
      (mbReconstructedDensity m (neuralRescaledMultiplier μ M mr hθ u))).ofLp 0 = u.ofLp 0 := by
  have hm := continuousOn_extendReducedMoment hmr hm_eq
  let αr := gradient hθ (reduceMoment (normalizeMoment u))
  have hsmul := integrableOn_mbReconstructed_smul (μ := μ) hM hM_meas hm
    (neuralRescaledMultiplier μ M mr hθ u)
  rw [momentVec_ofLp_eq hsmul 0]
  have hfun : EqOn
      (fun v ↦ (m v).ofLp 0 *
        mbReconstructedDensity m (neuralRescaledMultiplier μ M mr hθ u) v)
      (fun v ↦ u.ofLp 0 * (Real.exp (alpha0Recons μ M mr αr) * Real.exp ⟪αr, mr v⟫_ℝ)) M :=
    fun v hv ↦ by
      dsimp only
      rw [mbReconstructedDensity_apply, hm_eq v hv, extendReducedMoment_ofLp_zero, one_mul,
        neuralRescaledMultiplier_apply, inner_extendMultiplier_extendReducedMoment,
        Real.exp_add, Real.exp_add, Real.exp_log hu₀]
      ring
  have hI_pos := integral_exp_reduced_pos hM hM_meas hμ_pos hmr αr
  rw [setIntegral_congr_fun hM_meas hfun, integral_const_mul, integral_const_mul,
    alpha0Recons_apply, Real.exp_neg, Real.exp_log hI_pos, inv_mul_cancel₀ hI_pos.ne', mul_one]

/-- Pointwise normalized kinetic entropy $\overline{\eta}(f)(v) = \eta(f(v) / \langle f \rangle)$
from Section 3.3 (line 598 of `arXiv:2106.09445v1`). -/
def normalizedKineticEntropyPointwise (μ : Measure V) (M : Set V) (f : V → ℝ) (v : V) : ℝ :=
  mbEntropy (f v / velAvg μ M f)

/-- Definitional unfolding of `normalizedKineticEntropyPointwise`. -/
theorem normalizedKineticEntropyPointwise_def (μ : Measure V) (M : Set V) (f : V → ℝ) :
    normalizedKineticEntropyPointwise μ M f = fun v ↦ mbEntropy (f v / velAvg μ M f) :=
  rfl

/-- Evaluation equation for `normalizedKineticEntropyPointwise`. -/
@[simp, grind =]
theorem normalizedKineticEntropyPointwise_apply (μ : Measure V) (M : Set V) (f : V → ℝ)
    (v : V) :
    normalizedKineticEntropyPointwise μ M f v = mbEntropy (f v / velAvg μ M f) :=
  rfl

/-- Integrated normalized kinetic entropy $\langle \overline{\eta}(f) \rangle =
\int_M \eta(f(v) / \langle f \rangle)\,d\mu(v)$. -/
def normalizedKineticEntropyIntegral (μ : Measure V) (M : Set V) (f : V → ℝ) : ℝ :=
  velAvg μ M (normalizedKineticEntropyPointwise μ M f)

/-- Definitional unfolding of `normalizedKineticEntropyIntegral`. -/
theorem normalizedKineticEntropyIntegral_def (μ : Measure V) (M : Set V) (f : V → ℝ) :
    normalizedKineticEntropyIntegral μ M f =
      ∫ v in M, mbEntropy (f v / velAvg μ M f) ∂μ :=
  rfl

/-- Positive homogeneity of degree `0` for `normalizedKineticEntropyIntegral`: for every `c > 0`,
scaling `f ↦ c * f` leaves `normalizedKineticEntropyIntegral` unchanged (refuting strict
convexity on positive cones). -/
theorem normalizedKineticEntropyIntegral_smul (μ : Measure V) (M : Set V) {c : ℝ} (hc : 0 < c)
    (f : V → ℝ) :
    normalizedKineticEntropyIntegral μ M (fun v ↦ c * f v) =
      normalizedKineticEntropyIntegral μ M f := by
  simp only [normalizedKineticEntropyIntegral_def, velAvg_apply, integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [mul_div_mul_left _ _ hc.ne']

/-- **Source erratum refutation 1 (Section 3.3, lines 598–600)**: `normalizedKineticEntropyIntegral`
is NOT `StrictConvexOn` the cone of positive integrable functions on `[-1, 1]`, because `f₁ ≡ 1`
and `f₂ ≡ 2` have the exact same normalized entropy value `-1` along the whole segment. -/
theorem not_strictConvexOn_normalizedKineticEntropyIntegral :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let S : Set (ℝ → ℝ) :=
      {f | Measurable f ∧ (∀ v ∈ M, 0 < f v) ∧ IntegrableOn f M volume}
    ¬ StrictConvexOn ℝ S (normalizedKineticEntropyIntegral volume M) := by
  intro M S hsc
  let f₁ : ℝ → ℝ := fun _ ↦ 1
  let f₂ : ℝ → ℝ := fun _ ↦ 2
  have hf₁ : f₁ ∈ S := ⟨measurable_const, fun _ _ ↦ zero_lt_one,
    integrableOn_const isCompact_Icc.measure_lt_top.ne⟩
  have hf₂ : f₂ ∈ S := ⟨measurable_const, fun _ _ ↦ by norm_num,
    integrableOn_const isCompact_Icc.measure_lt_top.ne⟩
  have hne : f₁ ≠ f₂ := fun h ↦ by have := congrFun h 0; norm_num [f₁, f₂] at this
  have hlt := hsc.2 hf₁ hf₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ = fun v ↦ (3 / 2 : ℝ) * f₁ v := by
    ext v; simp [f₁, f₂]; norm_num
  have hf2_eq : f₂ = fun v ↦ 2 * f₁ v := by ext v; simp [f₁, f₂]
  rw [hmid, hf2_eq, normalizedKineticEntropyIntegral_smul volume M (by norm_num) f₁,
    normalizedKineticEntropyIntegral_smul volume M (by norm_num) f₁] at hlt
  simp only [smul_eq_mul] at hlt
  linarith

private lemma log_two_bounds : (3 / 5 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have h_lo : (3 / 5 : ℝ) < Real.log 2 := by
    have h1 := Real.add_one_lt_exp (show (-1 / 5 : ℝ) ≠ 0 by norm_num)
    have hinv : Real.exp (1 / 5 : ℝ) < 5 / 4 := by
      have h1' : (4 / 5 : ℝ) < Real.exp (-1 / 5 : ℝ) := by linarith
      rw [show (1 / 5 : ℝ) = -(-1 / 5 : ℝ) by ring, Real.exp_neg,
        inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      nlinarith
    have h3 : Real.exp (3 / 5 : ℝ) < 2 := by
      have hexp3 : Real.exp (3 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp3]
      calc Real.exp (1 / 5 : ℝ) ^ 3 < (5 / 4 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ hinv (Real.exp_pos _).le (by norm_num)
        _ < 2 := by norm_num
    rwa [Real.lt_log_iff_exp_lt (by norm_num)]
  have h_hi : Real.log 2 < 1 := by
    have h1 := Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have hexp2 : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp2]
      have h1' : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by linarith
      nlinarith
    rwa [Real.log_lt_iff_lt_exp (by norm_num)]
  exact ⟨h_lo, h_hi⟩

private lemma mbEntropy_half_lt : mbEntropy (1 / 2 : ℝ) < -(4 / 5 : ℝ) := by
  have hlog := log_two_bounds.1
  rw [mbEntropy_def, one_div, Real.log_inv]
  linarith

private lemma mbEntropy_one_div_51_gt : -(7 / 51 : ℝ) < mbEntropy (1 / 51 : ℝ) := by
  have hlog2 := log_two_bounds.2
  have hlog51 : Real.log 51 ≤ 6 * Real.log 2 := by
    calc Real.log (51 : ℝ) ≤ Real.log ((2 : ℝ) ^ 6) :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 6 * Real.log 2 := by rw [Real.log_pow]; norm_num
  rw [mbEntropy_def, one_div, Real.log_inv]
  linarith

private lemma mbEntropy_ge_neg_one {x : ℝ} (hx : 0 < x) : -1 ≤ mbEntropy x := by
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hmul : x * (1 - x⁻¹) ≤ x * Real.log x := mul_le_mul_of_nonneg_left hlog hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hmul
  rw [mbEntropy_def]
  linarith

private lemma step_velAvg_Icc (a b : ℝ) :
    velAvg volume (Set.Icc (-1 : ℝ) 1) (fun v ↦ if v < 0 then a else b) = a + b := by
  let f : ℝ → ℝ := fun v ↦ if v < 0 then a else b
  have hf_int : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := max |a| |b|)).mono'
      (Measurable.ite (measurableSet_Iio (a := (0 : ℝ))) measurable_const
        measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by dsimp only [f]; split_ifs <;> simp [Real.norm_eq_abs])
  have hunion : Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc 0 1 = Set.Ioc (-1 : ℝ) 1 :=
    Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have hdisj : Disjoint (Set.Ioc (-1 : ℝ) 0) (Set.Ioc (0 : ℝ) 1) :=
    Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_lt.2 hx1.2 hx2.1
  have hsub1 : Set.Ioc (-1 : ℝ) 0 ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun _ hx ↦ ⟨hx.1.le, hx.2.trans (by norm_num)⟩
  have hsub2 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  rw [velAvg_apply, integral_Icc_eq_integral_Ioc, ← hunion,
    setIntegral_union hdisj measurableSet_Ioc (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)]
  have hl : (∫ v in Set.Ioc (-1 : ℝ) 0, f v ∂volume) = a := by
    have hae : ∀ᵐ v ∂(volume.restrict (Set.Ioc (-1 : ℝ) 0)), f v = a := by
      have h0 : (volume.restrict (Set.Ioc (-1 : ℝ) 0)) {0} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
      have hne0 : ∀ᵐ v ∂(volume.restrict (Set.Ioc (-1 : ℝ) 0)), v ≠ 0 := by
        rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]; exact h0
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne0] with v hv hv0
      simp [f, lt_of_le_of_ne hv.2 hv0]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
      (by norm_num)]
    norm_num
  have hr : (∫ v in Set.Ioc (0 : ℝ) 1, f v ∂volume) = b := by
    have hc : EqOn f (fun _ ↦ b) (Set.Ioc (0 : ℝ) 1) := fun v hv ↦ by
      simp [f, not_lt.2 hv.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  rw [hl, hr]

/-- **Source erratum refutation 2 (Section 3.3, lines 598–600)**: even pointwise at $v_0 = -1/2$,
`normalizedKineticEntropyPointwise` is NOT `ConvexOn` the cone of positive integrable functions
on `[-1, 1]`. -/
theorem not_convexOn_normalizedKineticEntropyPointwise :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let S : Set (ℝ → ℝ) :=
      {f | Measurable f ∧ (∀ v ∈ M, 0 < f v) ∧ IntegrableOn f M volume}
    ¬ ConvexOn ℝ S (fun f ↦ normalizedKineticEntropyPointwise volume M f (-1 / 2)) := by
  intro M S hconv
  let f₁ : ℝ → ℝ := fun v ↦ if v < 0 then 1 else 99
  let f₂ : ℝ → ℝ := fun v ↦ if v < 0 then 1 else 1
  have hS : ∀ a b : ℝ, 0 < a → 0 < b → (fun v ↦ if v < 0 then a else b) ∈ S :=
    fun a b ha hb ↦ by
      refine ⟨Measurable.ite (measurableSet_Iio (a := (0 : ℝ))) measurable_const measurable_const,
        fun v _ ↦ by dsimp only; split_ifs <;> assumption, ?_⟩
      refine (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := max a b)).mono'
        (Measurable.ite (measurableSet_Iio (a := (0 : ℝ))) measurable_const
          measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by
          split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos, ha, hb])
  have hle := hconv.2 (hS 1 99 (by norm_num) (by norm_num)) (hS 1 1 (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ = fun v ↦ if v < 0 then (1 : ℝ) else 50 := by
    ext v; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂]
    split_ifs <;> norm_num
  rw [hmid] at hle
  simp only [normalizedKineticEntropyPointwise_apply, smul_eq_mul] at hle
  rw [step_velAvg_Icc 1 50, step_velAvg_Icc 1 99, step_velAvg_Icc 1 1] at hle
  have h_mid : (if (-1 / 2 : ℝ) < 0 then (1 : ℝ) else 50) / (1 + 50) = 1 / 51 := by norm_num
  have h_1 : (if (-1 / 2 : ℝ) < 0 then (1 : ℝ) else 99) / (1 + 99) = 1 / 100 := by norm_num
  have h_2 : (if (-1 / 2 : ℝ) < 0 then (1 : ℝ) else 1) / (1 + 1) = 1 / 2 := by norm_num
  rw [h_mid, h_1, h_2] at hle
  have h100 : mbEntropy (1 / 100 : ℝ) < 0 := by
    rw [mbEntropy_def]
    have hlog : Real.log (1 / 100 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    nlinarith
  have h_l := mbEntropy_one_div_51_gt
  have h_r := mbEntropy_half_lt
  linarith

/-- **Source erratum refutation 3 (Section 3.3, lines 598–600)**: `normalizedKineticEntropyIntegral`
fails even plain `ConvexOn` on the cone of positive integrable functions on `[-1, 1]`. -/
theorem not_convexOn_normalizedKineticEntropyIntegral :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let S : Set (ℝ → ℝ) :=
      {f | Measurable f ∧ (∀ v ∈ M, 0 < f v) ∧ IntegrableOn f M volume}
    ¬ ConvexOn ℝ S (normalizedKineticEntropyIntegral volume M) := by
  intro M S hconv
  let f₁ : ℝ → ℝ := fun v ↦ if v < 0 then 1 else 99
  let f₂ : ℝ → ℝ := fun v ↦ if v < 0 then 1 else 1
  have hS : ∀ a b : ℝ, 0 < a → 0 < b → (fun v ↦ if v < 0 then a else b) ∈ S :=
    fun a b ha hb ↦ by
      refine ⟨Measurable.ite (measurableSet_Iio (a := (0 : ℝ))) measurable_const measurable_const,
        fun v _ ↦ by dsimp only; split_ifs <;> assumption, ?_⟩
      refine (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := max a b)).mono'
        (Measurable.ite (measurableSet_Iio (a := (0 : ℝ))) measurable_const
          measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by
          split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos, ha, hb])
  have hle := hconv.2 (hS 1 99 (by norm_num) (by norm_num)) (hS 1 1 (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ = fun v ↦ if v < 0 then (1 : ℝ) else 50 := by
    ext v; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂]
    split_ifs <;> norm_num
  rw [hmid] at hle
  have hint_step : ∀ a b : ℝ,
      normalizedKineticEntropyIntegral volume M (fun v ↦ if v < 0 then a else b) =
        mbEntropy (a / (a + b)) + mbEntropy (b / (a + b)) := fun a b ↦ by
    rw [normalizedKineticEntropyIntegral_def, step_velAvg_Icc]
    have hcomp : ∀ v : ℝ, mbEntropy ((if v < 0 then a else b) / (a + b)) =
        if v < 0 then mbEntropy (a / (a + b)) else mbEntropy (b / (a + b)) := fun v ↦ by
      split_ifs <;> rfl
    rw [integral_congr_ae (Eventually.of_forall hcomp), ← velAvg_apply, step_velAvg_Icc]
  have hI1 : normalizedKineticEntropyIntegral volume M f₁ =
      mbEntropy (1 / 100 : ℝ) + mbEntropy (99 / 100 : ℝ) := by
    dsimp only [f₁]; rw [hint_step 1 99]; norm_num
  have hI2 : normalizedKineticEntropyIntegral volume M f₂ =
      mbEntropy (1 / 2 : ℝ) + mbEntropy (1 / 2 : ℝ) := by
    dsimp only [f₂]; rw [hint_step 1 1]; norm_num
  have hImid : normalizedKineticEntropyIntegral volume M (fun v ↦ if v < 0 then 1 else 50) =
      mbEntropy (1 / 51 : ℝ) + mbEntropy (50 / 51 : ℝ) := by
    rw [hint_step 1 50]; norm_num
  rw [hImid, hI1, hI2] at hle
  have h99 : mbEntropy (99 / 100 : ℝ) < -(99 / 100 : ℝ) := by
    rw [mbEntropy_def]
    have hlog := Real.log_neg (by norm_num : (0 : ℝ) < 99 / 100) (by norm_num)
    nlinarith
  have h1 : mbEntropy (1 / 100 : ℝ) < -(1 / 100 : ℝ) := by
    rw [mbEntropy_def]
    have hlog := Real.log_neg (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    nlinarith
  have h50 : -1 ≤ mbEntropy (50 / 51 : ℝ) := mbEntropy_ge_neg_one (by norm_num)
  have h_l := mbEntropy_one_div_51_gt
  have h_r := mbEntropy_half_lt
  simp only [smul_eq_mul] at hle
  linarith

/-- Fixed-mass slice of positive densities with prescribed moment-zero `u₀ > 0` and finite
normalized entropy integral. -/
def fixedMassDensitySlice (μ : Measure V) (M : Set V) (u₀ : ℝ) : Set (V → ℝ) :=
  {f | Measurable f ∧ (∀ v ∈ M, 0 < f v) ∧ IntegrableOn f M μ ∧
    IntegrableOn (fun v ↦ mbEntropy (f v / u₀)) M μ ∧ velAvg μ M f = u₀}

/-- **Fixed-mass convexity repair (Section 3.3)**: on any fixed-mass slice
`fixedMassDensitySlice μ M u₀` (`u₀ > 0`), `normalizedKineticEntropyIntegral μ M` is `ConvexOn`. -/
theorem convexOn_normalizedKineticEntropyIntegral_fixedMass
    {μ : Measure V} {M : Set V} (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ConvexOn ℝ (fixedMassDensitySlice μ M u₀) (normalizedKineticEntropyIntegral μ M) := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have hconv_slice : Convex ℝ (fixedMassDensitySlice μ M u₀) := by
    rintro f₁ ⟨hm₁, hp₁, hi₁, he₁, hmass₁⟩ f₂ ⟨hm₂, hp₂, hi₂, he₂, hmass₂⟩ a b ha hb hab
    have hp_mid : ∀ v ∈ M, 0 < a * f₁ v + b * f₂ v := fun v hv ↦ by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        simpa [ha0, hb1] using hp₂ v hv
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        linarith [mul_pos ha_pos (hp₁ v hv), mul_nonneg hb (hp₂ v hv).le]
    have hm_mid : Measurable (a • f₁ + b • f₂) := (hm₁.const_smul a).add (hm₂.const_smul b)
    have hi_mid : IntegrableOn (a • f₁ + b • f₂) M μ := (hi₁.smul a).add (hi₂.smul b)
    have hmass_mid : velAvg μ M (a • f₁ + b • f₂) = u₀ := by
      change ∫ v in M, (a * f₁ v + b * f₂ v) ∂μ = u₀
      rw [integral_add (f := fun v ↦ a * f₁ v) (g := fun v ↦ b * f₂ v)
          (hi₁.const_mul a) (hi₂.const_mul b),
        integral_const_mul, integral_const_mul]
      change a * velAvg μ M f₁ + b * velAvg μ M f₂ = u₀
      rw [hmass₁, hmass₂, ← add_mul, hab, one_mul]
    have he_mid : IntegrableOn (fun v ↦ mbEntropy ((a • f₁ + b • f₂) v / u₀)) M μ := by
      have hmeas_ent : AEStronglyMeasurable
          (fun v ↦ mbEntropy ((a • f₁ + b • f₂) v / u₀)) (μ.restrict M) :=
        (((hm_mid.div_const u₀).mul (Real.measurable_log.comp (hm_mid.div_const u₀))).sub
          (hm_mid.div_const u₀)).aestronglyMeasurable
      have hdom : IntegrableOn
          (fun v ↦ (1 : ℝ) + |a * mbEntropy (f₁ v / u₀) + b * mbEntropy (f₂ v / u₀)|) M μ :=
        (integrableOn_const hfin).add ((he₁.const_mul a).add (he₂.const_mul b)).abs
      refine hdom.mono' hmeas_ent ?_
      filter_upwards [ae_restrict_mem hM_meas] with v hv
      have h_low : -1 ≤ mbEntropy ((a • f₁ + b • f₂) v / u₀) :=
        mbEntropy_ge_neg_one (div_pos (hp_mid v hv) hu₀)
      have h_upp : mbEntropy ((a • f₁ + b • f₂) v / u₀) ≤
          a * mbEntropy (f₁ v / u₀) + b * mbEntropy (f₂ v / u₀) := by
        have hpt := strictConvexOn_mbEntropy.convexOn.2
          (show f₁ v / u₀ ∈ Set.Ioi (0 : ℝ) from div_pos (hp₁ v hv) hu₀)
          (show f₂ v / u₀ ∈ Set.Ioi (0 : ℝ) from div_pos (hp₂ v hv) hu₀) ha hb hab
        simp only [smul_eq_mul] at hpt
        have hdiv : a * (f₁ v / u₀) + b * (f₂ v / u₀) = (a • f₁ + b • f₂) v / u₀ := by
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rwa [hdiv] at hpt
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [abs_nonneg (a * mbEntropy (f₁ v / u₀) + b * mbEntropy (f₂ v / u₀))],
        h_upp.trans ((le_abs_self _).trans (by linarith))⟩
    exact ⟨hm_mid, fun v hv ↦ hp_mid v hv, hi_mid, he_mid, hmass_mid⟩
  refine ⟨hconv_slice, fun f₁ hf₁ f₂ hf₂ a b ha hb hab ↦ ?_⟩
  have hmid_mem := hconv_slice hf₁ hf₂ ha hb hab
  rcases hf₁ with ⟨_, hp₁, _, he₁, hmass₁⟩
  rcases hf₂ with ⟨_, hp₂, _, he₂, hmass₂⟩
  rcases hmid_mem with ⟨_, _, _, he_mid, hmass_mid⟩
  rw [normalizedKineticEntropyIntegral_def, normalizedKineticEntropyIntegral_def,
    normalizedKineticEntropyIntegral_def, hmass₁, hmass₂, hmass_mid]
  have hle_pt : ∀ v ∈ M, mbEntropy ((a • f₁ + b • f₂) v / u₀) ≤
      a * mbEntropy (f₁ v / u₀) + b * mbEntropy (f₂ v / u₀) := fun v hv ↦ by
    have hpt := strictConvexOn_mbEntropy.convexOn.2
      (show f₁ v / u₀ ∈ Set.Ioi (0 : ℝ) from div_pos (hp₁ v hv) hu₀)
      (show f₂ v / u₀ ∈ Set.Ioi (0 : ℝ) from div_pos (hp₂ v hv) hu₀) ha hb hab
    simp only [smul_eq_mul] at hpt
    have hdiv : a * (f₁ v / u₀) + b * (f₂ v / u₀) = (a • f₁ + b • f₂) v / u₀ := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [hdiv] at hpt
  have hsum_int : IntegrableOn
      (fun v ↦ a * mbEntropy (f₁ v / u₀) + b * mbEntropy (f₂ v / u₀)) M μ :=
    (he₁.const_mul a).add (he₂.const_mul b)
  have hint_le := setIntegral_mono_on he_mid hsum_int hM_meas hle_pt
  rw [integral_add (f := fun v ↦ a * mbEntropy (f₁ v / u₀))
      (g := fun v ↦ b * mbEntropy (f₂ v / u₀)) (he₁.const_mul a) (he₂.const_mul b),
    integral_const_mul, integral_const_mul] at hint_le
  simpa only [smul_eq_mul] using hint_le

/-- **Fixed-mass strict convexity modulo $\mu$-a.e. equality**: on `fixedMassDensitySlice μ M u₀`,
any two densities that are not $\mu$-a.e. equal on `M` satisfy the strict Jensen inequality for
`normalizedKineticEntropyIntegral`. -/
theorem normalizedKineticEntropyIntegral_convex_lt_of_not_ae_eq
    {μ : Measure V} {M : Set V} (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {u₀ : ℝ} (hu₀ : 0 < u₀)
    {f₁ f₂ : V → ℝ} (hf₁ : f₁ ∈ fixedMassDensitySlice μ M u₀)
    (hf₂ : f₂ ∈ fixedMassDensitySlice μ M u₀)
    (hnae : ¬ (f₁ =ᵐ[μ.restrict M] f₂))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    normalizedKineticEntropyIntegral μ M (a • f₁ + b • f₂) <
      a * normalizedKineticEntropyIntegral μ M f₁ +
        b * normalizedKineticEntropyIntegral μ M f₂ := by
  have hmid_mem := (convexOn_normalizedKineticEntropyIntegral_fixedMass hM_meas hu₀).1
    hf₁ hf₂ ha.le hb.le hab
  rcases hf₁ with ⟨_, hp₁, _, he₁, hmass₁⟩
  rcases hf₂ with ⟨_, hp₂, _, he₂, hmass₂⟩
  rcases hmid_mem with ⟨_, _, _, he_mid, hmass_mid⟩
  rw [normalizedKineticEntropyIntegral_def, normalizedKineticEntropyIntegral_def,
    normalizedKineticEntropyIntegral_def, hmass₁, hmass₂, hmass_mid]
  let φ : V → ℝ := fun v ↦
    a * mbEntropy (f₁ v / u₀) + b * mbEntropy (f₂ v / u₀) -
      mbEntropy ((a • f₁ + b • f₂) v / u₀)
  have hφ_int : IntegrableOn φ M μ :=
    ((he₁.const_mul a).add (he₂.const_mul b)).sub he_mid
  have hφ_nn : 0 ≤ᵐ[μ.restrict M] φ := by
    filter_upwards [ae_restrict_mem hM_meas] with v hv
    have hpt := strictConvexOn_mbEntropy.convexOn.2
      (show f₁ v / u₀ ∈ Set.Ioi (0 : ℝ) from div_pos (hp₁ v hv) hu₀)
      (show f₂ v / u₀ ∈ Set.Ioi (0 : ℝ) from div_pos (hp₂ v hv) hu₀) ha.le hb.le hab
    simp only [smul_eq_mul] at hpt
    have hdiv : a * (f₁ v / u₀) + b * (f₂ v / u₀) = (a • f₁ + b • f₂) v / u₀ := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiv] at hpt
    exact sub_nonneg.2 hpt
  have hsupp_pos : 0 < (μ.restrict M) (Function.support φ) := by
    by_contra h0
    have hzero : (μ.restrict M) (Function.support φ) = 0 := le_antisymm (not_lt.1 h0) bot_le
    have hφ_zero : φ =ᵐ[μ.restrict M] 0 := by
      rw [EventuallyEq, ae_iff]
      convert hzero using 2
      ext v
      simp [Function.mem_support]
    have hae : f₁ =ᵐ[μ.restrict M] f₂ := by
      filter_upwards [ae_restrict_mem hM_meas, hφ_zero] with v hv hφv
      by_contra hne_v
      have hdiv_ne : f₁ v / u₀ ≠ f₂ v / u₀ := fun h ↦ hne_v (div_left_inj₀ hu₀.ne' |>.1 h)
      have hlt := strictConvexOn_mbEntropy.2
        (show f₁ v / u₀ ∈ Set.Ioi (0 : ℝ) from div_pos (hp₁ v hv) hu₀)
        (show f₂ v / u₀ ∈ Set.Ioi (0 : ℝ) from div_pos (hp₂ v hv) hu₀) hdiv_ne ha hb hab
      simp only [smul_eq_mul] at hlt
      have hdiv : a * (f₁ v / u₀) + b * (f₂ v / u₀) = (a • f₁ + b • f₂) v / u₀ := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdiv] at hlt
      have hpos_φ : 0 < φ v := sub_pos.2 hlt
      rw [Pi.zero_apply] at hφv
      linarith
    exact hnae hae
  have hpos_int : 0 < ∫ v in M, φ v ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hφ_nn hφ_int).2 hsupp_pos
  have hid : (∫ v in M, φ v ∂μ) =
      (a * ∫ v in M, mbEntropy (f₁ v / u₀) ∂μ + b * ∫ v in M, mbEntropy (f₂ v / u₀) ∂μ) -
        ∫ v in M, mbEntropy ((a • f₁ + b • f₂) v / u₀) ∂μ := by
    dsimp only [φ]
    rw [integral_sub (f := fun v ↦ a * mbEntropy (f₁ v / u₀) + b * mbEntropy (f₂ v / u₀))
        (g := fun v ↦ mbEntropy ((a • f₁ + b • f₂) v / u₀))
        ((he₁.const_mul a).add (he₂.const_mul b)) he_mid,
      integral_add (f := fun v ↦ a * mbEntropy (f₁ v / u₀))
        (g := fun v ↦ b * mbEntropy (f₂ v / u₀)) (he₁.const_mul a) (he₂.const_mul b),
      integral_const_mul, integral_const_mul]
  linarith

/-- **Unit-mass slice convexity repair (Section 3.3)**: on `fixedMassDensitySlice μ M 1`
(normalized densities with $\langle f \rangle = 1$), `normalizedKineticEntropyIntegral μ M` is
convex and strictly convex modulo $\mu$-a.e. equality on `M`. -/
theorem strictConvexOn_normalizedKineticEntropyIntegral_unitMass
    {μ : Measure V} {M : Set V} (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)] :
    ConvexOn ℝ (fixedMassDensitySlice μ M 1) (normalizedKineticEntropyIntegral μ M) ∧
    ∀ ⦃f₁ f₂ : V → ℝ⦄, f₁ ∈ fixedMassDensitySlice μ M 1 → f₂ ∈ fixedMassDensitySlice μ M 1 →
      ¬ (f₁ =ᵐ[μ.restrict M] f₂) → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
        normalizedKineticEntropyIntegral μ M (a • f₁ + b • f₂) <
          a * normalizedKineticEntropyIntegral μ M f₁ +
            b * normalizedKineticEntropyIntegral μ M f₂ :=
  ⟨convexOn_normalizedKineticEntropyIntegral_fixedMass hM_meas zero_lt_one,
    fun _ _ hf₁ hf₂ hnae _ _ ha hb hab ↦
      normalizedKineticEntropyIntegral_convex_lt_of_not_ae_eq hM_meas zero_lt_one
        hf₁ hf₂ hnae ha hb hab⟩

end InferenceRescalingAndNormalizedEntropy

end Papers.arxiv_2106_09445

end
