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

public import Papers.arxiv_2106_09445.FriedrichsHyperbolicity
public import Papers.arxiv_2106_09445.MomentDual

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $M_N$ Flux Potentials, Hessians, Hyperbolicity, Dissipation, and Source Erratum

This module formalizes under standard Lean axioms the structural properties of the closed $M_N$
moment system (`\label{eq_momentRT_lhS}` and lines 268–276) of Section 2
of `main.tex` (`arXiv:2106.09445v1`), building on
`Papers.arxiv-2106.09445.MomentDual` and `Papers.arxiv-2106.09445.FriedrichsHyperbolicity`.

## Main declarations

* **Directional flux potentials, Hessians, duality inversion & hyperbolicity**:
  `Papers.arxiv_2106_09445.mbFluxPotential`,
  `Papers.arxiv_2106_09445.mbMomentFlux`,
  `Papers.arxiv_2106_09445.mbEntropyFlux`,
  `Papers.arxiv_2106_09445.contDiff_mbFluxPotential`,
  `Papers.arxiv_2106_09445.hasGradientAt_mbFluxPotential`,
  `Papers.arxiv_2106_09445.isSymm_hessianMatrix_mbFluxPotential_std`,
  `Papers.arxiv_2106_09445.posDef_hessianMatrix_mbDualPotential_std`,
  `Papers.arxiv_2106_09445.hessianMatrix_mbMinEntropy_eq_inv`,
  `Papers.arxiv_2106_09445.posDef_hessianMatrix_mbMinEntropy_std`,
  `Papers.arxiv_2106_09445.differentiableAt_mbOptimalMultiplier`,
  `Papers.arxiv_2106_09445.hasFDerivAt_mbMomentFlux`,
  `Papers.arxiv_2106_09445.toMatrix_fderiv_mbMomentFlux`,
  `Papers.arxiv_2106_09445.hasFDerivAt_sum_smul_mbMomentFlux`,
  `Papers.arxiv_2106_09445.toMatrix_fderiv_sum_smul_mbMomentFlux`,
  `Papers.arxiv_2106_09445.mbMomentFlux_hyperbolic`.
* **$M_N$ system conservation, entropy dissipation & H-theorem**:
  `Papers.arxiv_2106_09445.IsMNMomentSol`,
  `Papers.arxiv_2106_09445.mn_component_conservation`,
  `Papers.arxiv_2106_09445.mn_vector_conservation`,
  `Papers.arxiv_2106_09445.mn_local_entropy_dissipation`,
  `Papers.arxiv_2106_09445.mn_linearBoltzmannOp_dissipation`,
  `Papers.arxiv_2106_09445.mn_local_entropy_dissipation_linearBoltzmannOp_nonpos`,
  `Papers.arxiv_2106_09445.mn_hTheorem`.
* **Source erratum & spanning witness**:
  `Papers.arxiv_2106_09445.m1_rhs_ne_zero`,
  `Papers.arxiv_2106_09445.m1_rhs_mbReconstructed_ne_zero`,
  `Papers.arxiv_2106_09445.monomialBasis`,
  `Papers.arxiv_2106_09445.span_image_monomialBasis_Icc`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`, lines 268–276):
* `\label{eq_momentRT_lhS}`: `IsMNMomentSol`, `mn_component_conservation`,
  `mn_vector_conservation`, `m1_rhs_ne_zero`, `m1_rhs_mbReconstructed_ne_zero`.
* Symmetric hyperbolicity, entropy–entropy-flux pair, dissipation & H-theorem:
  `mbFluxPotential`, `mbMomentFlux`, `mbEntropyFlux`, `isSymm_hessianMatrix_mbFluxPotential_std`,
  `posDef_hessianMatrix_mbDualPotential_std`, `hessianMatrix_mbMinEntropy_eq_inv`,
  `posDef_hessianMatrix_mbMinEntropy_std`, `hasFDerivAt_mbMomentFlux`,
  `toMatrix_fderiv_sum_smul_mbMomentFlux`, `mbMomentFlux_hyperbolic`,
  `mn_local_entropy_dissipation`, `mn_linearBoltzmannOp_dissipation`,
  `mn_local_entropy_dissipation_linearBoltzmannOp_nonpos`, `mn_hTheorem`.

## Formalization Notes

* `\label{eq_momentRT_lhS}` (line 270 of `arXiv:2106.09445v1`): the source states that if one
  moment basis function $m_i(v)$ is a collision invariant, then the entire vector moment system
  satisfies $\partial_t u + \nabla_x \cdot \langle v m f_u \rangle = 0$. In fact, collision
  invariance of $m_i$ annihilates only the $i$-th component $\langle m_i Q(f_u) \rangle = 0$,
  while other components $\langle m_j Q(f_u) \rangle$ need not vanish. Formalized faithfully in
  `mn_component_conservation` and `mn_vector_conservation`, with the explicit 1D $M_1$
  isotropic-scattering counterexamples `m1_rhs_ne_zero` and `m1_rhs_mbReconstructed_ne_zero`
  (using the strictly positive minimal-entropy density $f_u(\mu) = \exp(\mu)$) on $[-1, 1]$.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_09445

section FluxAndHessian

variable {d N : ℕ}

/-- Directional flux potential $j_{*,k}(\alpha) = \langle v_k \eta_*(\alpha \cdot m) \rangle
= \int_M v_k \exp\langle \alpha, m(v) \rangle\,d\mu(v)$. -/
def mbFluxPotential (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (k : Fin d) (α : MomentSpace N) : ℝ :=
  ∫ v in M, v.ofLp k * Real.exp ⟪α, m v⟫_ℝ ∂μ

theorem mbFluxPotential_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (k : Fin d) :
    mbFluxPotential μ M m k = fun α ↦ ∫ v in M, v.ofLp k * Real.exp ⟪α, m v⟫_ℝ ∂μ := rfl

@[simp, grind =]
theorem mbFluxPotential_apply (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (k : Fin d) (α : MomentSpace N) :
    mbFluxPotential μ M m k α = ∫ v in M, v.ofLp k * Real.exp ⟪α, m v⟫_ℝ ∂μ := rfl

/-- $M_N$ directional moment flux $F_k(u) = \langle v_k m f_u \rangle$. -/
def mbMomentFlux (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (k : Fin d) (u : MomentSpace N) : MomentSpace N :=
  momentVec μ M (fun v ↦ v.ofLp k • m v) (mbReconstructedDensity m (mbOptimalMultiplier μ M m u))

theorem mbMomentFlux_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (k : Fin d) (u : MomentSpace N) :
    mbMomentFlux μ M m k u =
      ∫ v in M, v.ofLp k • mbReconstructedDensity m (mbOptimalMultiplier μ M m u) v • m v ∂μ := by
  simp only [mbMomentFlux, momentVec_def]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  exact smul_comm _ _ _

/-- $M_N$ directional entropy flux $j_k(u) = \langle v_k \eta(f_u) \rangle$. -/
def mbEntropyFlux (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (k : Fin d) (u : MomentSpace N) : ℝ :=
  velAvg μ M (fun v ↦ v.ofLp k *
    mbEntropy (mbReconstructedDensity m (mbOptimalMultiplier μ M m u) v))

theorem mbEntropyFlux_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (k : Fin d) (u : MomentSpace N) :
    mbEntropyFlux μ M m k u =
      ∫ v in M, v.ofLp k *
        mbEntropy (mbReconstructedDensity m (mbOptimalMultiplier μ M m u) v) ∂μ :=
  rfl

private lemma hasFDerivAt_vel_exp_inner (k : Fin d) (v : EuclideanSpace ℝ (Fin d))
    (w : MomentSpace N) (x : MomentSpace N) :
    HasFDerivAt (fun z ↦ v.ofLp k * Real.exp ⟪z, w⟫_ℝ)
      ((v.ofLp k * Real.exp ⟪x, w⟫_ℝ) • innerSL ℝ w) x := by
  have hlin : HasFDerivAt (fun z ↦ ⟪z, w⟫_ℝ) (innerSL ℝ w) x := by
    have heq : (fun z ↦ ⟪z, w⟫_ℝ) = ⇑(innerSL ℝ w) := by
      ext z; rw [innerSL_apply_apply, real_inner_comm]
    exact heq ▸ (innerSL ℝ w).hasFDerivAt
  have hexp := ((Real.hasDerivAt_exp ⟪x, w⟫_ℝ).comp_hasFDerivAt x hlin).const_mul (v.ofLp k)
  simpa only [Function.comp_def, smul_smul] using hexp

private def fluxExpTaylor (k : Fin d) (v : EuclideanSpace ℝ (Fin d)) (w x : MomentSpace N) :
    FormalMultilinearSeries ℝ (MomentSpace N) ℝ :=
  fun i ↦ (v.ofLp k * Real.exp ⟪x, w⟫_ℝ) •
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ)).compContinuousLinearMap
      (fun _ ↦ innerSL ℝ w)

private lemma hasFTaylorSeriesUpToOn_fluxExp (k : Fin d) (v : EuclideanSpace ℝ (Fin d))
    (w : MomentSpace N) (s : Set (MomentSpace N)) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x ↦ v.ofLp k * Real.exp ⟪x, w⟫_ℝ)
      (fluxExpTaylor k v w) s := by
  constructor
  · intro x _; simp [fluxExpTaylor]
  · intro i _ x _
    let Mᵢ : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ MomentSpace N) ℝ :=
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ)).compContinuousLinearMap
        (fun _ ↦ innerSL ℝ w)
    have hcurry : (fluxExpTaylor k v w x i.succ).curryLeft =
        ((v.ofLp k * Real.exp ⟪x, w⟫_ℝ) • innerSL ℝ w).smulRight Mᵢ := by
      ext z m
      simp only [ContinuousMultilinearMap.curryLeft_apply, fluxExpTaylor, smul_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Mᵢ]
      ring
    rw [hcurry]
    exact ((hasFDerivAt_vel_exp_inner k v w x).smul_const Mᵢ).hasFDerivWithinAt
  · intro i _
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.inner continuous_const))).continuousOn.smul continuousOn_const

/-- `mbFluxPotential μ M m k` is $C^\infty$ on $\mathbb{R}^{N+1}$. -/
theorem contDiff_mbFluxPotential {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M) (k : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (mbFluxPotential μ M m k) := by
  rw [contDiff_iff_contDiffAt]
  intro α₀
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  obtain ⟨R, hR⟩ := hM.exists_bound_of_continuousOn hm
  obtain ⟨Rv, hRv⟩ := hM.exists_bound_of_continuousOn
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn
  let R' : ℝ := max R 0
  let Rv' : ℝ := max Rv 0
  have hR' : ∀ v ∈ M, ‖m v‖ ≤ R' := fun v hv ↦ (hR v hv).trans (le_max_left R 0)
  have hRv' : ∀ v ∈ M, |v.ofLp k| ≤ Rv' := fun v hv ↦ by
    have hb := hRv v hv
    change ‖v.ofLp k‖ ≤ Rv at hb
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left Rv 0)
  let B : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i _ ↦ Rv' * Real.exp ((‖α₀‖ + 1) * R') * R' ^ i
  have htaylor : HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
      (fun α ↦ ∫ v in M, v.ofLp k * Real.exp ⟪α, m v⟫_ℝ ∂μ)
      (fun α i ↦ ∫ v in M, fluxExpTaylor k v (m v) α i ∂μ) (ball α₀ 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ.restrict M)
      (F := fun α v ↦ v.ofLp k * Real.exp ⟪α, m v⟫_ℝ)
      (p := fun α v ↦ fluxExpTaylor k v (m v) α)
      (bound := B) isOpen_ball ?_ ?_ ?_ ?_
    · intro α _ i _
      let Φ := ContinuousMultilinearMap.compContinuousLinearMapLRight
        (E := fun _ : Fin i ↦ MomentSpace N)
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ))
      have hcont : ContinuousOn (fun v ↦ fluxExpTaylor k v (m v) α i) M :=
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm))).smul
          (Φ.coe_continuous.comp_continuousOn
            (continuousOn_pi.2 fun _ ↦ (innerSL ℝ).continuous.comp_continuousOn hm))
      exact hcont.aestronglyMeasurable_of_subset_isCompact hM hM_meas Subset.rfl
    · refine ae_restrict_of_forall_mem hM_meas fun v hv α hα i _ ↦ ?_
      have hα_norm : ‖α‖ ≤ ‖α₀‖ + 1 := by
        have hdist : ‖α - α₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hα
        have htri := norm_add_le (α - α₀) α₀
        rw [sub_add_cancel] at htri
        linarith
      have hinner_le : ⟪α, m v⟫_ℝ ≤ (‖α₀‖ + 1) * R' :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hα_norm (hR' v hv) (norm_nonneg _) (by positivity)))
      have hml_le :
          ‖(ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ)).compContinuousLinearMap
            (fun _ ↦ innerSL ℝ (m v))‖ ≤ R' ^ i :=
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (by simpa [ContinuousMultilinearMap.norm_mkPiRing, innerSL_apply_norm] using
            pow_le_pow_left₀ (norm_nonneg _) (hR' v hv) i)
      dsimp only [fluxExpTaylor, B]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle_val : |v.ofLp k| * Real.exp ⟪α, m v⟫_ℝ *
            ‖(ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ)).compContinuousLinearMap
              (fun _ ↦ innerSL ℝ (m v))‖
          ≤ Rv' * Real.exp ((‖α₀‖ + 1) * R') * R' ^ i :=
        mul_le_mul (mul_le_mul (hRv' v hv) (Real.exp_le_exp.2 hinner_le)
          (Real.exp_pos _).le (by positivity)) hml_le (norm_nonneg _) (by positivity)
      exact hle_val
    · intro i _; exact integrableOn_const hfin
    · exact Eventually.of_forall fun v ↦ hasFTaylorSeriesUpToOn_fluxExp k v (m v) (ball α₀ 1)
  exact (show ContDiffOn ℝ (⊤ : ℕ∞) (mbFluxPotential μ M m k) (ball α₀ 1) from
    (mbFluxPotential_def μ M m k).symm ▸ htaylor.contDiffOn).contDiffAt
    (Metric.ball_mem_nhds α₀ zero_lt_one)

/-- Gradient of the directional flux potential $\nabla_\alpha j_{*,k}(\alpha) =
\langle v_k m f_\alpha \rangle$. -/
theorem hasGradientAt_mbFluxPotential {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (k : Fin d) (α : MomentSpace N) :
    HasGradientAt (mbFluxPotential μ M m k)
      (momentVec μ M (fun v ↦ v.ofLp k • m v) (mbReconstructedDensity m α)) α := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  rw [hasGradientAt_iff_hasFDerivAt]
  have hm_snd : ContinuousOn
      (fun p : MomentSpace N × EuclideanSpace ℝ (Fin d) ↦ m p.2) (univ ×ˢ M) :=
    hm.comp continuousOn_snd fun _ hp ↦ hp.2
  have hF₁ : ContinuousOn
      (fun p : MomentSpace N × EuclideanSpace ℝ (Fin d) ↦ p.2.ofLp k * Real.exp ⟪p.1, m p.2⟫_ℝ)
      (univ ×ˢ M) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn.comp continuousOn_snd
      (fun _ hp ↦ hp.2 : ∀ p ∈ univ ×ˢ M, p.2 ∈ M)).mul
      (Real.continuous_exp.comp_continuousOn (continuous_fst.continuousOn.inner hm_snd))
  have hF₂ : ∀ v ∈ M, DifferentiableOn ℝ (fun z : MomentSpace N ↦ v.ofLp k * Real.exp ⟪z, m v⟫_ℝ)
      univ := fun v _ z _ ↦
    (hasFDerivAt_vel_exp_inner k v (m v) z).differentiableAt.differentiableWithinAt
  have hfd_eq : ∀ (z : MomentSpace N) (v : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (fun y ↦ v.ofLp k * Real.exp ⟪y, m v⟫_ℝ) z =
        (v.ofLp k * Real.exp ⟪z, m v⟫_ℝ) • innerSL ℝ (m v) := fun z v ↦
    (hasFDerivAt_vel_exp_inner k v (m v) z).fderiv
  have hF₃ : ContinuousOn
      (fun p : MomentSpace N × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y ↦ p.2.ofLp k * Real.exp ⟪y, m p.2⟫_ℝ) p.1) (univ ×ˢ M) :=
    (hF₁.smul ((innerSL ℝ).continuous.comp_continuousOn hm_snd)).congr fun p _ ↦ hfd_eq p.1 p.2
  have hres := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ)
    (F := fun z v ↦ v.ofLp k * Real.exp ⟪z, m v⟫_ℝ) (x₀ := α) (u := univ) Filter.univ_mem
    hM hM_meas hfin Subset.rfl hF₁ hF₂ hF₃
  have hcomm := (toDual ℝ (MomentSpace N)).toLinearIsometry.integral_comp_comm
    (μ := μ.restrict M) (fun v ↦ mbReconstructedDensity m α v • (v.ofLp k • m v))
  have hmap : ∀ v, (toDual ℝ (MomentSpace N)) (mbReconstructedDensity m α v • (v.ofLp k • m v)) =
      (v.ofLp k * Real.exp ⟪α, m v⟫_ℝ) • innerSL ℝ (m v) := fun v ↦ by
    rw [map_smul, map_smul, smul_smul, mul_comm]; rfl
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, hmap] at hcomm
  rw [momentVec_def]
  rw [← hcomm]
  simpa only [mbFluxPotential_def, hfd_eq] using hres

/-- Symmetry of the flux Hessian matrix $J_k(\alpha) = D^2 j_{*,k}(\alpha)$. -/
theorem isSymm_hessianMatrix_mbFluxPotential_std {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (k : Fin d) (α : MomentSpace N) :
    (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin (N + 1)) ℝ)
      (mbFluxPotential μ M m k) α).IsSymm :=
  TauCeti.hessianMatrix_transpose (EuclideanSpace.basisFun (Fin (N + 1)) ℝ)
    ((contDiff_mbFluxPotential hM hM_meas hm k).contDiffAt.of_le (by norm_num))

/-- **Second-order Hessian positivity of $h_*$**: under compact support, positive open measure,
and spanning moment basis $m$, the Hessian matrix $D^2 h_*(\alpha)$ in the standard orthonormal
basis is symmetric positive-definite for every $\alpha \in \mathbb{R}^{N+1}$. -/
theorem posDef_hessianMatrix_mbDualPotential_std {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (α : MomentSpace N) :
    (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin (N + 1)) ℝ)
      (mbDualPotential μ M m) α).PosDef := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
  have hsymm : (TauCeti.hessianMatrix b (mbDualPotential μ M m) α).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2 (TauCeti.hessianMatrix_transpose b
      ((contDiff_mbDualPotential hM hM_meas hm).contDiffAt.of_le (by norm_num)))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let ξ : MomentSpace N := WithLp.toLp 2 x
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    apply hx
    ext i
    have hi := congrArg (fun z : MomentSpace N ↦ z.ofLp i) h0
    simpa [ξ] using hi
  have hξ_coords : ∀ i : Fin (N + 1), ξ.ofLp i = x i := fun _ ↦ rfl
  have hgrad_fn : gradient (mbDualPotential μ M m) =
      fun β ↦ ∫ v in M, Real.exp ⟪β, m v⟫_ℝ • m v ∂μ :=
    funext fun β ↦ by
      rw [gradient_mbDualPotential hM hM_meas hm β, momentVec_def]
      rfl
  have hder_dir : HasDerivAt (fun t : ℝ ↦ ⟪gradient (mbDualPotential μ M m) (α + t • ξ), ξ⟫_ℝ)
      (∫ v in M, ⟪m v, ξ⟫_ℝ ^ 2 * Real.exp ⟪α, m v⟫_ℝ ∂μ) 0 := by
    have heq_fn : (fun t : ℝ ↦ ⟪gradient (mbDualPotential μ M m) (α + t • ξ), ξ⟫_ℝ) =
        fun t : ℝ ↦ ∫ v in M, Real.exp ⟪α + t • ξ, m v⟫_ℝ * ⟪m v, ξ⟫_ℝ ∂μ := by
      ext t
      rw [hgrad_fn]
      have hInt_m : IntegrableOn (fun v ↦ Real.exp ⟪α + t • ξ, m v⟫_ℝ • m v) M μ :=
        integrableOn_mbReconstructed_smul hM hM_meas hm (α + t • ξ)
      have hcomm := (innerSL ℝ ξ).integral_comp_comm hInt_m
      have heq_inner : ⟪∫ v in M, Real.exp ⟪α + t • ξ, m v⟫_ℝ • m v ∂μ, ξ⟫_ℝ =
          (innerSL ℝ ξ) (∫ v in M, Real.exp ⟪α + t • ξ, m v⟫_ℝ • m v ∂μ) :=
        real_inner_comm _ _
      rw [heq_inner, ← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm ξ (m v), mul_comm]
    rw [heq_fn]
    have hm_snd : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ m p.2) (univ ×ˢ M) :=
      hm.comp continuousOn_snd fun _ hp ↦ hp.2
    have hF₁ : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp ⟪α + p.1 • ξ, m p.2⟫_ℝ * ⟪m p.2, ξ⟫_ℝ)
        (univ ×ˢ M) :=
      (Real.continuous_exp.comp_continuousOn
        ((continuous_const.add (continuous_fst.smul continuous_const)).continuousOn.inner
          hm_snd)).mul
        (hm_snd.inner continuousOn_const)
    have hF_deriv : ∀ τ : ℝ, ∀ v : EuclideanSpace ℝ (Fin d),
        HasDerivAt (fun r : ℝ ↦ Real.exp ⟪α + r • ξ, m v⟫_ℝ * ⟪m v, ξ⟫_ℝ)
          (⟪m v, ξ⟫_ℝ ^ 2 * Real.exp ⟪α + τ • ξ, m v⟫_ℝ) τ := fun τ v ↦ by
      have hin : HasDerivAt (fun r : ℝ ↦ ⟪α + r • ξ, m v⟫_ℝ) ⟪ξ, m v⟫_ℝ τ := by
        have : (fun r : ℝ ↦ ⟪α + r • ξ, m v⟫_ℝ) = fun r ↦ ⟪α, m v⟫_ℝ + r * ⟪ξ, m v⟫_ℝ := by
          ext r; rw [inner_add_left, real_inner_smul_left]
        rw [this]
        simpa using ((hasDerivAt_id τ).mul_const ⟪ξ, m v⟫_ℝ).const_add ⟪α, m v⟫_ℝ
      have hexp := ((Real.hasDerivAt_exp _).comp τ hin).mul_const ⟪m v, ξ⟫_ℝ
      have hcomm : ⟪ξ, m v⟫_ℝ = ⟪m v, ξ⟫_ℝ := real_inner_comm _ _
      rw [hcomm] at hexp
      simpa only [Function.comp_def, sq, mul_assoc, mul_comm (⟪m v, ξ⟫_ℝ)] using hexp
    have hF_diff : ∀ v ∈ M, DifferentiableOn ℝ
        (fun r : ℝ ↦ Real.exp ⟪α + r • ξ, m v⟫_ℝ * ⟪m v, ξ⟫_ℝ) univ := fun v _ τ _ ↦
      (hF_deriv τ v).differentiableAt.differentiableWithinAt
    have hfd_eq : ∀ (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fun r : ℝ ↦ Real.exp ⟪α + r • ξ, m v⟫_ℝ * ⟪m v, ξ⟫_ℝ) τ =
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (⟪m v, ξ⟫_ℝ ^ 2 * Real.exp ⟪α + τ • ξ, m v⟫_ℝ) := fun τ v ↦
      (hF_deriv τ v).hasFDerivAt.fderiv
    have hF₃ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun r : ℝ ↦ Real.exp ⟪α + r • ξ, m p.2⟫_ℝ * ⟪m p.2, ξ⟫_ℝ) p.1)
        (univ ×ˢ M) := by
      have hsc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ⟪m p.2, ξ⟫_ℝ ^ 2 * Real.exp ⟪α + p.1 • ξ, m p.2⟫_ℝ) (univ ×ˢ M) :=
        ((hm_snd.inner continuousOn_const).pow 2).mul
          (Real.continuous_exp.comp_continuousOn
            ((continuous_const.add (continuous_fst.smul continuous_const)).continuousOn.inner
              hm_snd))
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hsc).congr
        fun p _ ↦ hfd_eq p.1 p.2
    have hfd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ)
      (F := fun r v ↦ Real.exp ⟪α + r • ξ, m v⟫_ℝ * ⟪m v, ξ⟫_ℝ) (x₀ := 0) (u := univ)
      Filter.univ_mem hM hM_meas hfin Subset.rfl hF₁ hF_diff hF₃
    have hInt_der : IntegrableOn (fun v ↦ ⟪m v, ξ⟫_ℝ ^ 2 * Real.exp ⟪α, m v⟫_ℝ) M μ :=
      (((hm.inner continuousOn_const).pow 2).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.inner hm))).integrableOn_of_subset_isCompact
        hM hM_meas Subset.rfl hfin
    let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
    have hcomm := L.integral_comp_comm hInt_der
    have hval : (∫ v in M, fderiv ℝ (fun r ↦ Real.exp ⟪α + r • ξ, m v⟫_ℝ * ⟪m v, ξ⟫_ℝ) 0 ∂μ)
        (1 : ℝ) = ∫ v in M, ⟪m v, ξ⟫_ℝ ^ 2 * Real.exp ⟪α, m v⟫_ℝ ∂μ := by
      have heq : (∫ v in M, fderiv ℝ (fun r ↦ Real.exp ⟪α + r • ξ, m v⟫_ℝ * ⟪m v, ξ⟫_ℝ) 0 ∂μ) =
          ∫ v in M, L (⟪m v, ξ⟫_ℝ ^ 2 * Real.exp ⟪α, m v⟫_ℝ) ∂μ := by
        refine setIntegral_congr_fun hM_meas fun v _ ↦ ?_
        rw [hfd_eq 0 v]
        simp only [zero_smul, add_zero]
        rfl
      rw [heq, hcomm]
      simp [L]
    simpa only [hval] using hfd.hasDerivAt
  have hder_hess : HasDerivAt (fun t : ℝ ↦ ⟪gradient (mbDualPotential μ M m) (α + t • ξ), ξ⟫_ℝ)
      ⟪TauCeti.hessianOperator (mbDualPotential μ M m) α ξ, ξ⟫_ℝ 0 := by
    have hstr :=
      ((contDiff_mbDualPotential (μ := μ) hM hM_meas hm).contDiffAt (x := α) |>.of_le
        (by norm_num)).hasStrictFDerivAt_gradient
    have hpath : HasDerivAt (fun t : ℝ ↦ α + t • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add α
    have hfd_at : HasFDerivAt (gradient (mbDualPotential μ M m))
        (TauCeti.hessianOperator (mbDualPotential μ M m) α) (α + (0 : ℝ) • ξ) := by
      simpa only [zero_smul, add_zero] using hstr.hasFDerivAt
    have hcomp := HasDerivAt.inner (𝕜 := ℝ)
      (hfd_at.comp_hasDerivAt 0 hpath) (hasDerivAt_const (0 : ℝ) ξ)
    simpa only [Function.comp_def, zero_smul, add_zero, inner_zero_right, zero_add] using hcomp
  have hquad_eq : ⟪TauCeti.hessianOperator (mbDualPotential μ M m) α ξ, ξ⟫_ℝ =
      ∫ v in M, ⟪m v, ξ⟫_ℝ ^ 2 * Real.exp ⟪α, m v⟫_ℝ ∂μ :=
    hder_hess.unique hder_dir
  have hmat_eq : star x ⬝ᵥ (TauCeti.hessianMatrix b (mbDualPotential μ M m) α *ᵥ x) =
      ⟪TauCeti.hessianOperator (mbDualPotential μ M m) α ξ, ξ⟫_ℝ := by
    have hmul_coord : ∀ i : Fin (N + 1),
        (TauCeti.hessianMatrix b (mbDualPotential μ M m) α *ᵥ x) i =
          (TauCeti.hessianOperator (mbDualPotential μ M m) α ξ).ofLp i := fun i ↦ by
      have hrepr : ⇑(b.toBasis.repr (TauCeti.hessianOperator (mbDualPotential μ M m) α ξ)) =
          TauCeti.hessianMatrix b (mbDualPotential μ M m) α *ᵥ ⇑(b.toBasis.repr ξ) := by
        rw [TauCeti.hessianMatrix_def]
        exact (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
          (TauCeti.hessianOperator (mbDualPotential μ M m) α).toLinearMap ξ).symm
      have hb_ξ : ⇑(b.toBasis.repr ξ) = x := by
        ext j; rw [b.coe_toBasis_repr_apply]; simp [b, ξ]
      rw [hb_ξ] at hrepr
      have hhi := congrFun hrepr i
      rw [b.coe_toBasis_repr_apply] at hhi
      simpa [b] using hhi.symm
    rw [star_trivial, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_trivial, hξ_coords i, hmul_coord i, mul_comm]
  change 0 < star x ⬝ᵥ (TauCeti.hessianMatrix b (mbDualPotential μ M m) α *ᵥ x)
  rw [hmat_eq, hquad_eq]
  have hdiff : ∃ v₀ ∈ M, ⟪m v₀, ξ⟫_ℝ ≠ 0 := by
    by_contra h
    push Not at h
    have hker : m '' M ⊆ LinearMap.ker (innerₗ (MomentSpace N) ξ) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, innerₗ_apply_apply, real_inner_comm]
      exact h v hv
    have htop := Submodule.span_le.2 hker
    rw [hspan] at htop
    have hzero : ⟪ξ, ξ⟫_ℝ = 0 := by
      have := htop (Submodule.mem_top : ξ ∈ (⊤ : Submodule ℝ (MomentSpace N)))
      rwa [LinearMap.mem_ker, innerₗ_apply_apply] at this
    exact hξ_ne (inner_self_eq_zero.1 hzero)
  obtain ⟨v₀, hv₀M, hv₀_ne⟩ := hdiff
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪m v, ξ⟫_ℝ ^ 2 * Real.exp ⟪α, m v⟫_ℝ
  have hφ_cont : ContinuousOn φ M :=
    ((hm.inner continuousOn_const).pow 2).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm))
  have hφ_int : IntegrableOn φ M μ :=
    hφ_cont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  have hφ_pos : 0 < φ v₀ := mul_pos (sq_pos_of_ne_zero hv₀_ne) (Real.exp_pos _)
  obtain ⟨U, hU_open, hv₀U, hU_sub⟩ :=
    mem_nhdsWithin.1 ((hφ_cont v₀ hv₀M).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hφ_pos))
  have hsupp_pos : 0 < (μ.restrict M) (Function.support φ) := by
    calc (0 : ENNReal) < μ (U ∩ M) := hpos U hU_open ⟨v₀, hv₀U, hv₀M⟩
      _ = (μ.restrict M) (U ∩ M) := by
          rw [Measure.restrict_apply (hU_open.measurableSet.inter hM_meas), inter_assoc, inter_self]
      _ ≤ (μ.restrict M) (Function.support φ) := measure_mono fun v hv ↦ ne_of_gt (hU_sub hv)
  exact (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun v ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hφ_int).2
    hsupp_pos

private lemma hessianOperator_mbDualPotential_coercive
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (α : MomentSpace N) :
    ∃ c > 0, ∀ v : MomentSpace N,
      c * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (mbDualPotential μ M m) α v, v⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
  have hpd := posDef_hessianMatrix_mbDualPotential_std hM hM_meas hpos hm hspan α
  have hHerm : (TauCeti.hessianMatrix b (mbDualPotential μ M m) α).IsHermitian := hpd.isHermitian
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hHerm.eigenvalues Finset.univ_nonempty
  let c := hHerm.eigenvalues i₀
  have hc_pos : 0 < c := hpd.eigenvalues_pos i₀
  refine ⟨c, hc_pos, fun v ↦ ?_⟩
  let x : Fin (N + 1) → ℝ := fun i ↦ v.ofLp i
  have hmul_coord : ∀ i : Fin (N + 1),
      (TauCeti.hessianMatrix b (mbDualPotential μ M m) α *ᵥ x) i =
        (TauCeti.hessianOperator (mbDualPotential μ M m) α v).ofLp i := fun i ↦ by
    have hrepr : ⇑(b.toBasis.repr (TauCeti.hessianOperator (mbDualPotential μ M m) α v)) =
        TauCeti.hessianMatrix b (mbDualPotential μ M m) α *ᵥ ⇑(b.toBasis.repr v) := by
      rw [TauCeti.hessianMatrix_def]
      exact (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
        (TauCeti.hessianOperator (mbDualPotential μ M m) α).toLinearMap v).symm
    have hb_v : ⇑(b.toBasis.repr v) = x := by
      ext j; rw [b.coe_toBasis_repr_apply]; simp [b, x]
    rw [hb_v] at hrepr
    have hhi := congrFun hrepr i
    rw [b.coe_toBasis_repr_apply] at hhi
    simpa [b] using hhi.symm
  have hx_eq : ⟪TauCeti.hessianOperator (mbDualPotential μ M m) α v, v⟫_ℝ =
      star x ⬝ᵥ (TauCeti.hessianMatrix b (mbDualPotential μ M m) α *ᵥ x) := by
    rw [star_trivial, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_trivial, hmul_coord i, mul_comm]
  let A := TauCeti.hessianMatrix b (mbDualPotential μ M m) α
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := hHerm.eigenvectorUnitary
  have hU_spec : A = U * Matrix.diagonal hHerm.eigenvalues * star U := by
    simpa [A, U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using
      hHerm.spectral_theorem
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hspec : (A - c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)).PosSemidef := by
    have hdiff_mat : A - c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) =
        U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i - c) * star U := by
      conv_lhs => rw [hU_spec]
      have hdiag : Matrix.diagonal (fun i ↦ hHerm.eigenvalues i - c) =
          Matrix.diagonal hHerm.eigenvalues - c • (1 : Matrix _ _ ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUU]
    rw [hdiff_mat]
    have hHerm_diff :
        (U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i - c) * star U).IsHermitian := by
      have hc1 : (c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)).IsHermitian := by
        ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [← hdiff_mat]
      exact hHerm.sub hc1
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm_diff fun y ↦ ?_
    have hcalc : star y ⬝ᵥ
        ((U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i - c) * star U) *ᵥ y) =
        ∑ i : Fin (N + 1), (hHerm.eigenvalues i - c) * (Uᵀ *ᵥ y) i ^ 2 := by
      have heq1 : star y ⬝ᵥ
          ((U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i - c) * star U) *ᵥ y) =
          (y ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i ↦ hHerm.eigenvalues i - c) *ᵥ (Uᵀ *ᵥ y)) := by
        rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [heq1, ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    change 0 ≤ star y ⬝ᵥ ((U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i - c) * star U) *ᵥ y)
    rw [hcalc]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.2 (hi₀ i (Finset.mem_univ i))) (sq_nonneg _)
  have hnonneg := hspec.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at hnonneg
  have hnorm : ‖v‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, x, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hx_eq, hnorm]
  exact hnonneg

/-- **Hessian inversion for $h$ and $h_*$**: for $u \in \mathrm{int}(\mathcal{R})$ with
$\alpha = \alpha_u(u)$, $D^2 h(u) = (D^2 h_*(\alpha))^{-1}$. -/
theorem hessianMatrix_mbMinEntropy_eq_inv {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
    TauCeti.hessianMatrix b (mbMinEntropy μ M m) u =
      (TauCeti.hessianMatrix b (mbDualPotential μ M m) (mbOptimalMultiplier μ M m u))⁻¹ := by
  let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
  let α := mbOptimalMultiplier μ M m u
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  obtain ⟨c, hc_pos, hcoerc⟩ := hessianOperator_mbDualPotential_coercive hM hM_meas hpos hm hspan α
  let e := TauCeti.continuousLinearEquivOfCoercive hc_pos hcoerc
  have hgrad_str : HasStrictFDerivAt (gradient (mbDualPotential μ M m))
      (e : MomentSpace N →L[ℝ] MomentSpace N) α := by
    simpa only [e, TauCeti.coe_continuousLinearEquivOfCoercive] using
      ((contDiff_mbDualPotential hM hM_meas hm).contDiffAt.of_le
        (by norm_num)).hasStrictFDerivAt_gradient
  have hu_range : u ∈ range (gradient (mbDualPotential μ M m)) := by
    rwa [range_gradient_mbDualPotential_eq_interior_mbRealizableSet (μ := μ)
      hM hM_meas hpos hm hspan]
  obtain ⟨α₀, rfl⟩ := hu_range
  have hα_eq : α = α₀ := by
    dsimp only [α]
    exact mbOptimalMultiplier_gradient_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan α₀
  rw [hα_eq] at hgrad_str
  have he_at := hsc.hessianMatrix_fenchelConjugate_eq_inv b hdiff (e := e) hgrad_str
  change TauCeti.hessianMatrix b (fun z ↦ (TauCeti.fenchelConjugate (innerₗ (MomentSpace N))
    (fun w ↦ (mbDualPotential μ M m w : EReal)) z).toReal) (gradient (mbDualPotential μ M m) α₀) =
    (TauCeti.hessianMatrix b (mbDualPotential μ M m) α)⁻¹
  rw [hα_eq]
  exact he_at

/-- **Positive definiteness of $D^2 h(u)$**: for $u \in \mathrm{int}(\mathcal{R})$, the Hessian
matrix of `mbMinEntropy` in the standard orthonormal basis is symmetric positive-definite. -/
theorem posDef_hessianMatrix_mbMinEntropy_std {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin (N + 1)) ℝ)
      (mbMinEntropy μ M m) u).PosDef := by
  rw [hessianMatrix_mbMinEntropy_eq_inv hM hM_meas hpos hm hspan hu]
  exact (posDef_hessianMatrix_mbDualPotential_std hM hM_meas hpos hm hspan
    (mbOptimalMultiplier μ M m u)).inv

/-- **Second-order Legendre derivative**: on $\mathrm{int}(\mathcal{R})$, the optimal Lagrange
multiplier $\alpha_u = \nabla h$ is Fréchet differentiable. -/
theorem differentiableAt_mbOptimalMultiplier {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    DifferentiableAt ℝ (mbOptimalMultiplier μ M m) u := by
  let α := mbOptimalMultiplier μ M m u
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  obtain ⟨c, hc_pos, hcoerc⟩ := hessianOperator_mbDualPotential_coercive hM hM_meas hpos hm hspan α
  let e := TauCeti.continuousLinearEquivOfCoercive hc_pos hcoerc
  have hgrad_str : HasStrictFDerivAt (gradient (mbDualPotential μ M m))
      (e : MomentSpace N →L[ℝ] MomentSpace N) α := by
    simpa only [e, TauCeti.coe_continuousLinearEquivOfCoercive] using
      ((contDiff_mbDualPotential hM hM_meas hm).contDiffAt.of_le
        (by norm_num)).hasStrictFDerivAt_gradient
  have hu_range : u ∈ range (gradient (mbDualPotential μ M m)) := by
    rwa [range_gradient_mbDualPotential_eq_interior_mbRealizableSet (μ := μ)
      hM hM_meas hpos hm hspan]
  obtain ⟨α₀, rfl⟩ := hu_range
  have hα_eq : α = α₀ := by
    dsimp only [α]
    exact mbOptimalMultiplier_gradient_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan α₀
  rw [hα_eq] at hgrad_str
  have hstr := hgrad_str.to_local_left_inverse (Eventually.of_forall
    (hsc.gradient_fenchelConjugate_gradient hdiff))
  exact hstr.hasFDerivAt.differentiableAt

/-- Fréchet derivative of the `k`-th $M_N$ moment flux `mbMomentFlux μ M m k` at
`u ∈ interior (mbRealizableSet μ M m)`: the composition
`D² j_{*,k}(α_u(u)) ∘ D² h(u)`. -/
theorem hasFDerivAt_mbMomentFlux {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    (k : Fin d) {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    HasFDerivAt (mbMomentFlux μ M m k)
      ((TauCeti.hessianOperator (mbFluxPotential μ M m k)
        (mbOptimalMultiplier μ M m u)).comp
        (TauCeti.hessianOperator (mbMinEntropy μ M m) u)) u := by
  have heq : mbMomentFlux μ M m k =
      (gradient (mbFluxPotential μ M m k)) ∘ (mbOptimalMultiplier μ M m) :=
    funext fun w ↦ (hasGradientAt_mbFluxPotential (μ := μ) hM hM_meas hm k _).gradient.symm
  rw [heq]
  have h1 : HasFDerivAt (gradient (mbFluxPotential μ M m k))
      (TauCeti.hessianOperator (mbFluxPotential μ M m k)
        (mbOptimalMultiplier μ M m u))
      (mbOptimalMultiplier μ M m u) :=
    (((contDiff_mbFluxPotential hM hM_meas hm k).contDiffAt.of_le
      (by norm_num)).hasStrictFDerivAt_gradient).hasFDerivAt
  have h2 : HasFDerivAt (mbOptimalMultiplier μ M m)
      (TauCeti.hessianOperator (mbMinEntropy μ M m) u) u := by
    have hd := (differentiableAt_mbOptimalMultiplier hM hM_meas hpos hm hspan hu).hasFDerivAt
    rwa [mbOptimalMultiplier_def, TauCeti.fderiv_gradient] at hd
  exact h1.comp u h2

/-- Standard-basis Jacobian matrix of `mbMomentFlux μ M m k` at
`u ∈ interior (mbRealizableSet μ M m)` equals `J_k(α_u(u)) * D² h(u)`. -/
theorem toMatrix_fderiv_mbMomentFlux {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    (k : Fin d) {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
    LinearMap.toMatrix b.toBasis b.toBasis
        (fderiv ℝ (mbMomentFlux μ M m k) u).toLinearMap =
      TauCeti.hessianMatrix b (mbFluxPotential μ M m k) (mbOptimalMultiplier μ M m u) *
        TauCeti.hessianMatrix b (mbMinEntropy μ M m) u := by
  intro b
  rw [(hasFDerivAt_mbMomentFlux hM hM_meas hpos hm hspan k hu).fderiv,
    TauCeti.hessianMatrix_def, TauCeti.hessianMatrix_def,
    ← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis]
  rfl

/-- Fréchet derivative of any directional $M_N$ flux combination
`w ↦ ∑ k : Fin d, c k • mbMomentFlux μ M m k w` at `u ∈ interior (mbRealizableSet μ M m)`. -/
theorem hasFDerivAt_sum_smul_mbMomentFlux {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    (c : Fin d → ℝ) {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    HasFDerivAt (fun w ↦ ∑ k : Fin d, c k • mbMomentFlux μ M m k w)
      (∑ k : Fin d, c k •
        ((TauCeti.hessianOperator (mbFluxPotential μ M m k)
          (mbOptimalMultiplier μ M m u)).comp
          (TauCeti.hessianOperator (mbMinEntropy μ M m) u))) u :=
  HasFDerivAt.fun_sum fun k _ ↦
    (hasFDerivAt_mbMomentFlux hM hM_meas hpos hm hspan k hu).const_smul (c k)

/-- Standard-basis Jacobian matrix of the directional $M_N$ flux combination
`w ↦ ∑ k : Fin d, c k • mbMomentFlux μ M m k w` at `u ∈ interior (mbRealizableSet μ M m)` factors
as `(∑ k, c k • J_k(α_u(u))) * D² h(u)`. -/
theorem toMatrix_fderiv_sum_smul_mbMomentFlux {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    (c : Fin d → ℝ) {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
    LinearMap.toMatrix b.toBasis b.toBasis
        (fderiv ℝ (fun w ↦ ∑ k : Fin d, c k • mbMomentFlux μ M m k w) u).toLinearMap =
      (∑ k : Fin d, c k •
        TauCeti.hessianMatrix b (mbFluxPotential μ M m k) (mbOptimalMultiplier μ M m u)) *
        TauCeti.hessianMatrix b (mbMinEntropy μ M m) u := by
  intro b
  rw [(hasFDerivAt_sum_smul_mbMomentFlux hM hM_meas hpos hm hspan c hu).fderiv, Finset.sum_mul]
  have hlin : (∑ k : Fin d, c k •
      ((TauCeti.hessianOperator (mbFluxPotential μ M m k)
        (mbOptimalMultiplier μ M m u)).comp
        (TauCeti.hessianOperator (mbMinEntropy μ M m) u))).toLinearMap =
      ∑ k : Fin d, c k •
        ((TauCeti.hessianOperator (mbFluxPotential μ M m k)
          (mbOptimalMultiplier μ M m u)).toLinearMap.comp
          (TauCeti.hessianOperator (mbMinEntropy μ M m) u).toLinearMap) := by
    ext v; simp
  rw [hlin, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    TauCeti.hessianMatrix_def, TauCeti.hessianMatrix_def, Matrix.smul_mul]

/-- **Symmetric hyperbolicity (Friedrichs symmetrizability) of the $M_N$ moment closure**: at any
interior realizable moment `u ∈ interior (mbRealizableSet μ M m)` and direction `c : Fin d → ℝ`,
both the conservative flux Jacobian `A = D_u (∑ k, c_k F_k(u))` and the dual multiplier-variable
quasilinear matrix `(D² h_*(α_u(u)))⁻¹ * J` are similar over `ℝ` to real diagonal matrices, and
every complex spectrum element or eigenvector of `A` has imaginary part `0`. -/
theorem mbMomentFlux_hyperbolic {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    (c : Fin d → ℝ) {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
    let α := mbOptimalMultiplier μ M m u
    let J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      ∑ k : Fin d, c k • TauCeti.hessianMatrix b (mbFluxPotential μ M m k) α
    let A := LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (fun w ↦ ∑ k : Fin d, c k • mbMomentFlux μ M m k w) u).toLinearMap
    (∃ (P : (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)ˣ) (eig : Fin (N + 1) → ℝ),
      (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)⁻¹ * A * P = Matrix.diagonal eig) ∧
    (∃ (P : (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)ˣ) (eig : Fin (N + 1) → ℝ),
      (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)⁻¹ *
        ((TauCeti.hessianMatrix b (mbDualPotential μ M m) α)⁻¹ * J) * P =
          Matrix.diagonal eig) ∧
    (∀ μ₀ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ₀.im = 0) ∧
    (∀ (μ₀ : ℂ) (v : Fin (N + 1) → ℂ), v ≠ 0 →
      (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ₀ • v → μ₀.im = 0) := by
  intro b α J A
  let H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := TauCeti.hessianMatrix b (mbMinEntropy μ M m) u
  let Hstar : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    TauCeti.hessianMatrix b (mbDualPotential μ M m) α
  have hA_eq : A = J * H := toMatrix_fderiv_sum_smul_mbMomentFlux hM hM_meas hpos hm hspan c hu
  have hJ_symm : J.IsSymm := by
    ext i j
    simp only [J, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym_k := isSymm_hessianMatrix_mbFluxPotential_std (μ := μ) hM hM_meas hm k α
    have hij := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ ↦ M j i) hsym_k.eq
    rw [Matrix.transpose_apply] at hij
    rw [hij]
  have hH_pd : H.PosDef := posDef_hessianMatrix_mbMinEntropy_std hM hM_meas hpos hm hspan hu
  have hHstar_pd : Hstar.PosDef :=
    posDef_hessianMatrix_mbDualPotential_std hM hM_meas hpos hm hspan α
  rw [hA_eq]
  exact ⟨exists_real_diagonalization_mul hJ_symm hH_pd,
    exists_real_diagonalization_inv_mul hJ_symm hHstar_pd,
    fun μ₀ hμ₀ ↦ im_eq_zero_of_mem_spectrum_complex_mul hJ_symm hH_pd hμ₀,
    fun μ₀ v hv heig ↦ im_eq_zero_of_eigenvector_complex_mul hJ_symm hH_pd hv heig⟩

end FluxAndHessian

section MNSystemAndErratum

variable {d N : ℕ}

/-- Classical solution of the closed $M_N$ moment system:
$\partial_t u(t,x) + \sum_k \partial_{x_k}\langle v_k m f_u \rangle = \langle m Q(f_u) \rangle$. -/
def IsMNMomentSol (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : Set ℝ) (X M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N) : Prop :=
  ∀ t ∈ T, ∀ x ∈ X,
    u t x ∈ interior (mbRealizableSet μ M m) ∧
    (∀ i : Fin (N + 1),
      DifferentiableAt ℝ (fun τ ↦ (u τ x).ofLp i) t ∧
      (∀ k : Fin d, DifferentiableAt ℝ (fun y ↦
        (mbMomentFlux μ M m k (u t y)).ofLp i) x) ∧
      deriv (fun τ ↦ (u τ x).ofLp i) t +
        ∑ k : Fin d, (gradient (fun y ↦
          (mbMomentFlux μ M m k (u t y)).ofLp i) x).ofLp k =
          (momentVec μ M m (Q (mbReconstructedDensity m
            (mbOptimalMultiplier μ M m (u t x))))).ofLp i)

/-- **Componentwise conservation of $M_N$** (faithful repair of `\label{eq_momentRT_lhS}`):
if the $i$-th moment basis function $m_i$ is a collision invariant of $Q$, then the $i$-th
equation of the $M_N$ moment system is a local conservation law with zero collision source. -/
theorem mn_component_conservation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N}
    {dom : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsMNMomentSol μ T X M m Q u)
    {i : Fin (N + 1)}
    (hinv : IsCollisionInvariant μ M dom Q (fun v ↦ (m v).ofLp i))
    (hdom : ∀ t ∈ T, ∀ x ∈ X,
      mbReconstructedDensity m (mbOptimalMultiplier μ M m (u t x)) ∈ dom)
    (hInt : ∀ t ∈ T, ∀ x ∈ X, IntegrableOn
      (fun v ↦ Q (mbReconstructedDensity m (mbOptimalMultiplier μ M m (u t x))) v • m v) M μ) :
    ∀ t ∈ T, ∀ x ∈ X,
      deriv (fun τ ↦ (u τ x).ofLp i) t +
        ∑ k : Fin d, (gradient (fun y ↦
          (mbMomentFlux μ M m k (u t y)).ofLp i) x).ofLp k = 0 := by
  intro t ht x hx
  have heq := (hu t ht x hx).2 i |>.2.2
  rw [heq, momentVec_ofLp_eq (hInt t ht x hx) i]
  simpa only [velAvg_def] using hinv _ (hdom t ht x hx)

/-- **Full vector conservation** when every component $m_i$ is a collision invariant. -/
theorem mn_vector_conservation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N}
    {dom : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsMNMomentSol μ T X M m Q u)
    (hinv : ∀ i : Fin (N + 1), IsCollisionInvariant μ M dom Q (fun v ↦ (m v).ofLp i))
    (hdom : ∀ t ∈ T, ∀ x ∈ X,
      mbReconstructedDensity m (mbOptimalMultiplier μ M m (u t x)) ∈ dom)
    (hInt : ∀ t ∈ T, ∀ x ∈ X, IntegrableOn
      (fun v ↦ Q (mbReconstructedDensity m (mbOptimalMultiplier μ M m (u t x))) v • m v) M μ) :
    ∀ t ∈ T, ∀ x ∈ X, ∀ i : Fin (N + 1),
      deriv (fun τ ↦ (u τ x).ofLp i) t +
        ∑ k : Fin d, (gradient (fun y ↦
          (mbMomentFlux μ M m k (u t y)).ofLp i) x).ofLp k = 0 :=
  fun t ht x hx i ↦ mn_component_conservation hu (hinv i) hdom hInt t ht x hx

/-- **Semi-discrete $M_N$ local entropy dissipation law**: along any classical $M_N$ solution
$u(t,x) \in \mathrm{int}(\mathcal{R})$, the entropy $h(u)$ and entropy flux
$j_k(u) = \langle v_k \eta(f_u) \rangle$ satisfy
$\partial_t h(u) + \sum_k \partial_{x_k} j_k(u) =
\langle \alpha_u(u) \cdot m \, Q(f_u) \rangle$. -/
theorem mn_local_entropy_dissipation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {T : Set ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsMNMomentSol μ T X M m Q u)
    (hu_t : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hu_x : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun y ↦ u t y) x)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T) (hx : x ∈ X)
    (hIntQ : IntegrableOn
      (fun v ↦ Q (mbReconstructedDensity m (mbOptimalMultiplier μ M m (u t x))) v • m v) M μ) :
    deriv (fun τ ↦ mbMinEntropy μ M m (u τ x)) t +
      ∑ k : Fin d, (gradient (fun y ↦ mbEntropyFlux μ M m k (u t y)) x).ofLp k =
        velAvg μ M (fun v ↦ ⟪mbOptimalMultiplier μ M m (u t x), m v⟫_ℝ *
          Q (mbReconstructedDensity m (mbOptimalMultiplier μ M m (u t x))) v) := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have hu_int : u t x ∈ interior (mbRealizableSet μ M m) := (hu t ht x hx).1
  set α := mbOptimalMultiplier μ M m (u t x)
  have hdt_h : HasDerivAt (fun τ ↦ mbMinEntropy μ M m (u τ x))
      ⟪α, deriv (fun τ ↦ u τ x) t⟫_ℝ t := by
    have hgh := (hasGradientAt_mbMinEntropy hM hM_meas hpos hm hspan hu_int).hasFDerivAt
    have hd_u := (hu_t t ht x hx).hasDerivAt
    have hcomp := hgh.comp_hasDerivAt t hd_u
    simpa only [Function.comp_def, toDual_apply_apply] using hcomp
  have hflux_eq : ∀ k : Fin d, ∀ w : MomentSpace N,
      mbEntropyFlux μ M m k w =
        ⟪mbOptimalMultiplier μ M m w, mbMomentFlux μ M m k w⟫_ℝ -
          mbFluxPotential μ M m k (mbOptimalMultiplier μ M m w) := by
    intro k w
    set β := mbOptimalMultiplier μ M m w
    have hcont1 : ContinuousOn (fun v : EuclideanSpace ℝ (Fin d) ↦
        v.ofLp k * (⟪β, m v⟫_ℝ * mbReconstructedDensity m β v)) M :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn).mul
        ((continuousOn_const.inner hm).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)))
    have hcont2 : ContinuousOn (fun v : EuclideanSpace ℝ (Fin d) ↦
        v.ofLp k * Real.exp ⟪β, m v⟫_ℝ) M :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm))
    have hInt1 := hcont1.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
    have hInt2 := hcont2.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
    have hInt_flux : IntegrableOn (fun v ↦ v.ofLp k • mbReconstructedDensity m β v • m v) M μ := by
      have hcf : ContinuousOn (fun v : EuclideanSpace ℝ (Fin d) ↦
          v.ofLp k • mbReconstructedDensity m β v • m v) M :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn).smul
          ((Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)).smul hm)
      exact hcf.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
    have hcomm := (innerSL ℝ β).integral_comp_comm hInt_flux
    have hinner_flux : ⟪β, mbMomentFlux μ M m k w⟫_ℝ =
        ∫ v in M, v.ofLp k * (⟪β, m v⟫_ℝ * mbReconstructedDensity m β v) ∂μ := by
      rw [mbMomentFlux_def]
      change (innerSL ℝ β) (∫ v in M, v.ofLp k • mbReconstructedDensity m β v • m v ∂μ) = _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_smul_right]
      ring
    have hpt : (fun v : EuclideanSpace ℝ (Fin d) ↦
        v.ofLp k * mbEntropy (mbReconstructedDensity m β v)) =
        fun v ↦ v.ofLp k * (⟪β, m v⟫_ℝ * mbReconstructedDensity m β v) -
          v.ofLp k * Real.exp ⟪β, m v⟫_ℝ := by
      ext v
      simp only [mbEntropy_def, mbReconstructedDensity_apply, Real.log_exp]
      ring
    rw [mbEntropyFlux_def, hpt, integral_sub hInt1 hInt2, ← hinner_flux, mbFluxPotential_apply]
  have hdx_flux : ∀ k : Fin d,
      DifferentiableAt ℝ (fun y ↦ mbMomentFlux μ M m k (u t y)) x := by
    intro k
    have hcomp : (fun y ↦ mbMomentFlux μ M m k (u t y)) =
        (fun z ↦ gradient (mbFluxPotential μ M m k) z) ∘
          (fun y ↦ mbOptimalMultiplier μ M m (u t y)) :=
      funext fun y ↦ (hasGradientAt_mbFluxPotential (μ := μ) hM hM_meas hm k _).gradient.symm
    rw [hcomp]
    have hd1 := hu_x t ht x hx
    have hd2 := differentiableAt_mbOptimalMultiplier (μ := μ) hM hM_meas hpos hm hspan hu_int
    have hgrad_f : DifferentiableAt ℝ (gradient (mbFluxPotential μ M m k)) α := by
      have hc2 :=
        (((contDiff_mbFluxPotential (μ := μ) hM hM_meas hm k).contDiffAt (x := α)).of_le
          (by norm_num)).hasStrictFDerivAt_gradient
      exact hc2.hasFDerivAt.differentiableAt
    exact hgrad_f.comp x (hd2.comp x hd1)
  have hflux_comp : ∀ k : Fin d,
      HasFDerivAt (fun y ↦ mbEntropyFlux μ M m k (u t y))
        ((toDual ℝ (MomentSpace N) α).comp
          (fderiv ℝ (fun y ↦ mbMomentFlux μ M m k (u t y)) x)) x := by
    intro k
    have heq_fn : (fun y ↦ mbEntropyFlux μ M m k (u t y)) =
        fun y ↦ ⟪mbOptimalMultiplier μ M m (u t y), mbMomentFlux μ M m k (u t y)⟫_ℝ -
          mbFluxPotential μ M m k (mbOptimalMultiplier μ M m (u t y)) :=
      funext fun y ↦ hflux_eq k (u t y)
    rw [heq_fn]
    have hdα : DifferentiableAt ℝ (fun y ↦ mbOptimalMultiplier μ M m (u t y)) x :=
      (differentiableAt_mbOptimalMultiplier hM hM_meas hpos hm hspan hu_int).comp x
        (hu_x t ht x hx)
    have hinner := HasFDerivAt.inner (𝕜 := ℝ) hdα.hasFDerivAt (hdx_flux k).hasFDerivAt
    have hpot := ((hasGradientAt_mbFluxPotential (μ := μ) hM hM_meas hm k α).hasFDerivAt).comp x
      hdα.hasFDerivAt
    have hsub := hinner.sub hpot
    refine hsub.congr_fderiv ?_
    ext ξ
    have hsym : ⟪fderiv ℝ (fun y ↦ mbOptimalMultiplier μ M m (u t y)) x ξ,
        mbMomentFlux μ M m k (u t x)⟫_ℝ =
        ⟪mbMomentFlux μ M m k (u t x),
          fderiv ℝ (fun y ↦ mbOptimalMultiplier μ M m (u t y)) x ξ⟫_ℝ :=
      real_inner_comm _ _
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      toDual_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    change (⟪α, fderiv ℝ (fun y ↦ mbMomentFlux μ M m k (u t y)) x ξ⟫_ℝ +
        ⟪fderiv ℝ (fun y ↦ mbOptimalMultiplier μ M m (u t y)) x ξ,
          mbMomentFlux μ M m k (u t x)⟫_ℝ) -
        ⟪mbMomentFlux μ M m k (u t x),
          fderiv ℝ (fun y ↦ mbOptimalMultiplier μ M m (u t y)) x ξ⟫_ℝ =
      ⟪α, fderiv ℝ (fun y ↦ mbMomentFlux μ M m k (u t y)) x ξ⟫_ℝ
    linarith
  have hgrad_flux : ∀ k : Fin d,
      (gradient (fun y ↦ mbEntropyFlux μ M m k (u t y)) x).ofLp k =
        ⟪α, WithLp.toLp 2 (fun i : Fin (N + 1) ↦
          (gradient (fun y ↦ (mbMomentFlux μ M m k (u t y)).ofLp i) x).ofLp k)⟫_ℝ := by
    intro k
    have hev : (gradient (fun y ↦ mbEntropyFlux μ M m k (u t y)) x).ofLp k =
        fderiv ℝ (fun y ↦ mbEntropyFlux μ M m k (u t y)) x (EuclideanSpace.single k 1) := by
      have hid : ⟪gradient (fun y ↦ mbEntropyFlux μ M m k (u t y)) x,
          EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ mbEntropyFlux μ M m k (u t y)) x (EuclideanSpace.single k 1) := by
        rw [← toDual_apply_apply, toDual_gradient]
      rw [EuclideanSpace.inner_single_right] at hid
      simpa using hid
    rw [hev, (hflux_comp k).fderiv]
    simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
    have hcoord : ∀ i : Fin (N + 1),
        (fderiv ℝ (fun y ↦ mbMomentFlux μ M m k (u t y)) x (EuclideanSpace.single k 1)).ofLp i =
          (gradient (fun y ↦ (mbMomentFlux μ M m k (u t y)).ofLp i) x).ofLp k := by
      intro i
      have hfd_i : HasFDerivAt (fun y ↦ (mbMomentFlux μ M m k (u t y)).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (fderiv ℝ (fun y ↦ mbMomentFlux μ M m k (u t y)) x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hdx_flux k).hasFDerivAt
      have hid : ⟪gradient (fun y ↦ (mbMomentFlux μ M m k (u t y)).ofLp i) x,
          EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ (mbMomentFlux μ M m k (u t y)).ofLp i) x
            (EuclideanSpace.single k 1) := by
        rw [← toDual_apply_apply, toDual_gradient]
      rw [EuclideanSpace.inner_single_right, hfd_i.fderiv] at hid
      simpa using hid.symm
    have heq_vec : fderiv ℝ (fun y ↦ mbMomentFlux μ M m k (u t y)) x (EuclideanSpace.single k 1) =
        WithLp.toLp 2 (fun i : Fin (N + 1) ↦
          (gradient (fun y ↦ (mbMomentFlux μ M m k (u t y)).ofLp i) x).ofLp k) := by
      ext i; exact hcoord i
    rw [heq_vec]
  rw [hdt_h.deriv]
  simp_rw [hgrad_flux]
  rw [← inner_sum]
  have hsum_vec : deriv (fun τ ↦ u τ x) t +
      ∑ k : Fin d, WithLp.toLp 2 (fun i : Fin (N + 1) ↦
        (gradient (fun y ↦ (mbMomentFlux μ M m k (u t y)).ofLp i) x).ofLp k) =
      momentVec μ M m (Q (mbReconstructedDensity m α)) := by
    ext i
    have hi_dt : (deriv (fun τ ↦ u τ x) t).ofLp i = deriv (fun τ ↦ (u τ x).ofLp i) t := by
      have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hu_t t ht x hx).hasDerivAt).deriv
      simpa [Function.comp_def] using hfd.symm
    rw [WithLp.ofLp_add, Pi.add_apply, hi_dt, WithLp.ofLp_sum]
    simp only [Finset.sum_apply]
    exact (hu t ht x hx).2 i |>.2.2
  rw [← inner_add_right, hsum_vec, velAvg_def, inner_momentVec hIntQ α]

/-- **Linear Boltzmann $M_N$ entropy dissipation**: when $Q = Q_{\mathrm{lin}}(B)$ with
nonnegative symmetric kernel $B$,
$\langle \alpha_u(u)\cdot m\,Q_{\mathrm{lin}}(f_u) \rangle \le 0$. -/
theorem mn_linearBoltzmannOp_dissipation {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cont : ContinuousOn (fun p ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_nonneg : ∀ vStar ∈ M, ∀ v ∈ M, 0 ≤ B vStar v)
    (α : MomentSpace N) :
    velAvg μ M (fun v ↦ ⟪α, m v⟫_ℝ *
      linearBoltzmannOp μ M B (mbReconstructedDensity m α) v) ≤ 0 := by
  have hfin_prod : (μ.prod μ) (M ×ˢ M) ≠ ⊤ := by
    rw [Measure.prod_prod]
    have hM_fin : μ M ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
    exact ENNReal.mul_ne_top hM_fin hM_fin
  have hlog : ∀ v, mbEntropyDeriv (mbReconstructedDensity m α v) = ⟪α, m v⟫_ℝ := fun v ↦ by
    simp [mbEntropyDeriv_def, mbReconstructedDensity_apply, Real.log_exp]
  simp_rw [← hlog]
  refine velAvg_mul_linearBoltzmannOp_nonpos M hM_meas hB_sym hB_nonneg
    strictMonoOn_mbEntropyDeriv.monotoneOn
    (fun z ⟨v, _, hv⟩ ↦ hv ▸ mbReconstructedDensity_pos m α v) ?_
  have hg_cont : ContinuousOn (mbReconstructedDensity m α) M :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mbEntropyDeriv (mbReconstructedDensity m α p.2) *
        (B p.1 p.2 * (mbReconstructedDensity m α p.1 - mbReconstructedDensity m α p.2)))
      (M ×ˢ M) :=
    ((continuousOn_mbEntropyDeriv.comp hg_cont fun v _ ↦
      mbReconstructedDensity_pos m α v).comp continuousOn_snd
        (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M)).mul
      (hB_cont.mul ((hg_cont.comp continuousOn_fst
        (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M)).sub
        (hg_cont.comp continuousOn_snd
          (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M))))
  exact hcont.integrableOn_of_subset_isCompact (hM.prod hM) (hM_meas.prod hM_meas)
    Subset.rfl hfin_prod

/-- **Complete semi-discrete $M_N$ local entropy dissipation inequality** (Section 2, line 274)
for solutions coupled to `linearBoltzmannOp`:
$\partial_t h(u(t, x)) + \sum_k \partial_{x_k} j_k(u(t, x)) \le 0$. -/
theorem mn_local_entropy_dissipation_linearBoltzmannOp_nonpos
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cont : ContinuousOn (fun p ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_nonneg : ∀ vStar ∈ M, ∀ v ∈ M, 0 ≤ B vStar v)
    {T : Set ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsMNMomentSol μ T X M m (linearBoltzmannOp μ M B) u)
    (hu_t : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hu_x : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun y ↦ u t y) x)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T) (hx : x ∈ X) :
    deriv (fun τ ↦ mbMinEntropy μ M m (u τ x)) t +
      ∑ k : Fin d, (gradient (fun y ↦ mbEntropyFlux μ M m k (u t y)) x).ofLp k ≤ 0 := by
  have hfin_prod : (μ.prod μ) (M ×ˢ M) ≠ ⊤ := by
    rw [Measure.prod_prod]
    have hM_fin : μ M ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
    exact ENNReal.mul_ne_top hM_fin hM_fin
  set f := mbReconstructedDensity m (mbOptimalMultiplier μ M m (u t x))
  have hf_cont : ContinuousOn f M :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)
  have hH_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (B p.2 p.1 * (f p.2 - f p.1)) • m p.1) (M ×ˢ M) := by
    have hB_swap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B p.2 p.1) (M ×ˢ M) :=
      hB_cont.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    exact (hB_swap.mul ((hf_cont.comp continuousOn_snd
      (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M)).sub
      (hf_cont.comp continuousOn_fst (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M)))).smul
      (hm.comp continuousOn_fst (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M))
  have hH_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (B p.2 p.1 * (f p.2 - f p.1)) • m p.1) ((μ.restrict M).prod (μ.restrict M)) := by
    rw [Measure.prod_restrict]
    exact hH_cont.integrableOn_of_subset_isCompact (hM.prod hM) (hM_meas.prod hM_meas)
      Subset.rfl hfin_prod
  have hIntQ : IntegrableOn (fun v ↦ linearBoltzmannOp μ M B f v • m v) M μ := by
    refine (hH_int.integral_prod_left).congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [integral_smul_const, linearBoltzmannOp_apply]
  rw [mn_local_entropy_dissipation hM hM_meas hpos hm hspan hu hu_t hu_x ht hx hIntQ]
  exact mn_linearBoltzmannOp_dissipation hM hM_meas hm hB_cont hB_sym hB_nonneg
    (mbOptimalMultiplier μ M m (u t x))

/-- **$M_N$ H-theorem**: for `linearBoltzmannOp` with strictly positive continuous symmetric
kernel `B` on compact `M` where `μ` charges nonempty open sets, the $M_N$ dissipation vanishes iff
$Q(f_u) = 0$ on $M$, iff $\alpha_u(u)\cdot m(v)$ is constant on $M$ (so $f_u$ is constant). -/
theorem mn_hTheorem {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    (hM_ne : M.Nonempty) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cont : ContinuousOn (fun p ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_pos : ∀ vStar ∈ M, ∀ v ∈ M, 0 < B vStar v)
    (α : MomentSpace N) :
    (velAvg μ M (fun v ↦ ⟪α, m v⟫_ℝ *
      linearBoltzmannOp μ M B (mbReconstructedDensity m α) v) = 0 ↔
      ∀ v ∈ M, linearBoltzmannOp μ M B (mbReconstructedDensity m α) v = 0) ∧
    ((∀ v ∈ M, linearBoltzmannOp μ M B (mbReconstructedDensity m α) v = 0) ↔
      ∃ c ∈ Set.Ioi (0 : ℝ), ∀ v ∈ M, mbReconstructedDensity m α v = c) := by
  have hlog : ∀ v, mbEntropyDeriv (mbReconstructedDensity m α v) = ⟪α, m v⟫_ℝ := fun v ↦ by
    simp [mbEntropyDeriv_def, mbReconstructedDensity_apply, Real.log_exp]
  simp_rw [← hlog]
  exact linearBoltzmannOp_hTheorem M hM hM_meas hM_ne hpos hB_cont hB_sym hB_pos
    continuousOn_mbEntropyDeriv strictMonoOn_mbEntropyDeriv
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm))
    (fun z ⟨v, _, hv⟩ ↦ hv ▸ mbReconstructedDensity_pos m α v)

/-- **Explicit source erratum counterexample**:
in 1D $M_1$ with monomial basis $m(\mu) = (1, \mu)$ on $M = [-1, 1]$ and isotropic-scattering
collision operator $Q(f)(\mu) = \frac{1}{2}\int_{-1}^1 f - f(\mu)$, $m_0(\mu) = 1$ is a
collision invariant, yet for $f(\mu) = \mu$, $\langle m_1 Q(f) \rangle = -\frac{2}{3} \ne 0$. -/
theorem m1_rhs_ne_zero :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let Q := linearBoltzmannOp (volume : Measure ℝ) M B
    let m : ℝ → MomentSpace 1 := fun v ↦ WithLp.toLp 2 ![1, v]
    IsCollisionInvariant (volume : Measure ℝ) M
      {g : ℝ → ℝ | ContinuousOn g M} Q (fun v ↦ (m v).ofLp 0) ∧
    velAvg (volume : Measure ℝ) M (fun v ↦ (m v).ofLp 1 * Q (fun w ↦ w) v) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hsym : ∀ vStar v : ℝ, (1 / 2 : ℝ) = 1 / 2 := fun _ _ ↦ rfl
    simpa using const_one_isCollisionInvariant_linearBoltzmannOp_continuousOn
      (V := ℝ) (μ := volume) (Set.Icc (-1 : ℝ) 1) isCompact_Icc measurableSet_Icc
      (B := fun _ _ ↦ 1 / 2) continuousOn_const hsym
  · have hQ : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
        linearBoltzmannOp (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ 1 / 2)
          (fun w ↦ w) v = -v := by
      intro v _
      rw [linearBoltzmannOp_apply]
      have hsub : (fun vStar : ℝ ↦ (1 / 2 : ℝ) * (vStar - v)) =
          fun vStar ↦ (1 / 2 : ℝ) * vStar - (1 / 2 : ℝ) * v := by
        ext vStar; ring
      have h1 : IntegrableOn (fun vStar : ℝ ↦ (1 / 2 : ℝ) * vStar) (Set.Icc (-1 : ℝ) 1) volume :=
        (continuousOn_const.mul continuousOn_id).integrableOn_Icc
      have h2 : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) * v) (Set.Icc (-1 : ℝ) 1) volume :=
        continuousOn_const.integrableOn_Icc
      rw [hsub, integral_sub h1 h2, integral_const_mul]
      have hint_id : (∫ vStar in Set.Icc (-1 : ℝ) 1, vStar ∂volume) = 0 := by
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
        norm_num
      have hint_c : (∫ _ in Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) * v ∂volume) = v := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc]
        norm_num
        ring
      rw [hint_id, hint_c]
      ring
    have hval : velAvg (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1)
        (fun v ↦ (WithLp.toLp 2 ![1, v] : MomentSpace 1).ofLp 1 *
          linearBoltzmannOp (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ 1 / 2)
            (fun w ↦ w) v) = -(2 / 3 : ℝ) := by
      rw [velAvg_def]
      have hcongr : (∫ v in Set.Icc (-1 : ℝ) 1,
          (WithLp.toLp 2 ![1, v] : MomentSpace 1).ofLp 1 *
            linearBoltzmannOp (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ 1 / 2)
              (fun w ↦ w) v ∂volume) =
          ∫ v in Set.Icc (-1 : ℝ) 1, -(v ^ 2) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
        rw [hQ v hv]
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [hcongr, integral_neg, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
      norm_num
    rw [hval]
    norm_num

/-- **Positive Maxwell–Boltzmann $M_1$ counterexample**:
in 1D $M_1$ with monomial basis $m(\mu) = (1, \mu)$ on $M = [-1, 1]$ and isotropic-scattering
collision operator $Q(f)(\mu) = \frac{1}{2}\int_{-1}^1 f - f(\mu)$, $m_0(\mu) = 1$ is a
collision invariant, yet for the strictly positive $M_1$ minimal-entropy density
$f_u(\mu) = \exp(\mu)$ (`α₀ = (0, 1)`), $\langle m_1 Q(f_u) \rangle = -2 e^{-1} \ne 0$. -/
theorem m1_rhs_mbReconstructed_ne_zero :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let Q := linearBoltzmannOp (volume : Measure ℝ) M B
    let m : ℝ → MomentSpace 1 := fun v ↦ WithLp.toLp 2 ![1, v]
    let α₀ : MomentSpace 1 := WithLp.toLp 2 ![0, 1]
    let fu := mbReconstructedDensity m α₀
    IsCollisionInvariant (volume : Measure ℝ) M
      {g : ℝ → ℝ | ContinuousOn g M} Q (fun v ↦ (m v).ofLp 0) ∧
    (∀ v ∈ M, 0 < fu v) ∧
    velAvg (volume : Measure ℝ) M (fun v ↦ (m v).ofLp 1 * Q fu v) = -(2 * Real.exp (-1)) ∧
    velAvg (volume : Measure ℝ) M (fun v ↦ (m v).ofLp 1 * Q fu v) ≠ 0 := by
  dsimp only
  have hfu : ∀ v : ℝ,
      mbReconstructedDensity (fun w ↦ (WithLp.toLp 2 ![1, w] : MomentSpace 1))
        (WithLp.toLp 2 ![0, 1]) v = Real.exp v := fun v ↦ by
    rw [mbReconstructedDensity_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp
  let C : ℝ := (1 / 2 : ℝ) * ∫ vStar in Set.Icc (-1 : ℝ) 1, Real.exp vStar ∂volume
  have hQ : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      linearBoltzmannOp (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ 1 / 2)
        (mbReconstructedDensity (fun w ↦ (WithLp.toLp 2 ![1, w] : MomentSpace 1))
          (WithLp.toLp 2 ![0, 1])) v = C - Real.exp v := fun v _ ↦ by
    rw [linearBoltzmannOp_apply]
    have hcongr : (fun vStar : ℝ ↦ (1 / 2 : ℝ) *
        (mbReconstructedDensity (fun w ↦ (WithLp.toLp 2 ![1, w] : MomentSpace 1))
          (WithLp.toLp 2 ![0, 1]) vStar -
        mbReconstructedDensity (fun w ↦ (WithLp.toLp 2 ![1, w] : MomentSpace 1))
          (WithLp.toLp 2 ![0, 1]) v)) =
        fun vStar ↦ (1 / 2 : ℝ) * Real.exp vStar - (1 / 2 : ℝ) * Real.exp v := by
      ext vStar; rw [hfu vStar, hfu v]; ring
    have h1 : IntegrableOn (fun vStar : ℝ ↦ (1 / 2 : ℝ) * Real.exp vStar)
        (Set.Icc (-1 : ℝ) 1) volume :=
      (continuousOn_const.mul Real.continuous_exp.continuousOn).integrableOn_Icc
    have h2 : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) * Real.exp v)
        (Set.Icc (-1 : ℝ) 1) volume := continuousOn_const.integrableOn_Icc
    have hint_c : (∫ _ in Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) * Real.exp v ∂volume) =
        Real.exp v := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc]
      norm_num
      ring
    rw [setIntegral_congr_fun measurableSet_Icc fun vStar _ ↦ congrFun hcongr vStar,
      integral_sub h1 h2, integral_const_mul, hint_c]
  have hval : velAvg (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1)
      (fun v ↦ (WithLp.toLp 2 ![1, v] : MomentSpace 1).ofLp 1 *
        linearBoltzmannOp (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ 1 / 2)
          (mbReconstructedDensity (fun w ↦ (WithLp.toLp 2 ![1, w] : MomentSpace 1))
            (WithLp.toLp 2 ![0, 1])) v) = -(2 * Real.exp (-1)) := by
    rw [velAvg_def]
    have hcongr2 : (∫ v in Set.Icc (-1 : ℝ) 1,
        (WithLp.toLp 2 ![1, v] : MomentSpace 1).ofLp 1 *
          linearBoltzmannOp (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ 1 / 2)
            (mbReconstructedDensity (fun w ↦ (WithLp.toLp 2 ![1, w] : MomentSpace 1))
              (WithLp.toLp 2 ![0, 1])) v ∂volume) =
        ∫ v in Set.Icc (-1 : ℝ) 1, (C * v - v * Real.exp v) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
      rw [hQ v hv]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hi1 : IntegrableOn (fun v : ℝ ↦ C * v) (Set.Icc (-1 : ℝ) 1) volume :=
      (continuousOn_const.mul continuousOn_id).integrableOn_Icc
    have hi2 : IntegrableOn (fun v : ℝ ↦ v * Real.exp v) (Set.Icc (-1 : ℝ) 1) volume :=
      (continuousOn_id.mul Real.continuous_exp.continuousOn).integrableOn_Icc
    have hint1 : (∫ v in Set.Icc (-1 : ℝ) 1, C * v ∂volume) = 0 := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
      norm_num
    have hint2 : (∫ v in Set.Icc (-1 : ℝ) 1, v * Real.exp v ∂volume) = 2 * Real.exp (-1) := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hderiv : ∀ v ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ (x - 1) * Real.exp x) (v * Real.exp v) v := fun v _ ↦ by
        have hd := ((hasDerivAt_id v).sub_const 1).mul (Real.hasDerivAt_exp v)
        refine hd.congr_deriv ?_
        simp only [id_eq]
        ring
      have hint_ab := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuousOn_id.mul Real.continuous_exp.continuousOn).intervalIntegrable
      rw [hint_ab]
      ring
    rw [hcongr2, integral_sub hi1 hi2, hint1, hint2, zero_sub]
  refine ⟨?_, fun v _ ↦ mbReconstructedDensity_pos _ _ v, hval, ?_⟩
  · have hsym : ∀ vStar v : ℝ, (1 / 2 : ℝ) = 1 / 2 := fun _ _ ↦ rfl
    simpa using const_one_isCollisionInvariant_linearBoltzmannOp_continuousOn
      (V := ℝ) (μ := volume) (Set.Icc (-1 : ℝ) 1) isCompact_Icc measurableSet_Icc
      (B := fun _ _ ↦ 1 / 2) continuousOn_const hsym
  · rw [hval]
    exact neg_ne_zero.2 (mul_pos two_pos (Real.exp_pos (-1))).ne'

end MNSystemAndErratum

section MonomialWitness

/-- Standard 1D monomial basis $m(v) = (1, v, v^2, \dots, v^N)$ in `MomentSpace N`. -/
def monomialBasis (N : ℕ) (v : ℝ) : MomentSpace N :=
  WithLp.toLp 2 (fun i : Fin (N + 1) ↦ v ^ (i : ℕ))

@[simp, grind =]
theorem monomialBasis_ofLp (N : ℕ) (v : ℝ) (i : Fin (N + 1)) :
    (monomialBasis N v).ofLp i = v ^ (i : ℕ) := rfl

/-- The monomial basis `monomialBasis N` spans `MomentSpace N` on `[-1, 1]`. -/
theorem span_image_monomialBasis_Icc (N : ℕ) :
    Submodule.span ℝ (monomialBasis N '' Set.Icc (-1 : ℝ) 1) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  by_contra hw_nmem
  let S := Submodule.span ℝ (monomialBasis N '' Set.Icc (-1 : ℝ) 1)
  have hw_q : Submodule.Quotient.mk (p := S) w ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℝ (V := MomentSpace N ⧸ S) hw_q
  let φ : Module.Dual ℝ (MomentSpace N) := ψ.comp S.mkQ
  have hφ_ker : ∀ u ∈ S, φ u = 0 := fun u hu ↦ by
    change ψ (Submodule.Quotient.mk (p := S) u) = 0
    rw [(Submodule.Quotient.mk_eq_zero S).2 hu, map_zero]
  have hφ_ne : φ w ≠ 0 := hψ
  let P : Polynomial ℝ :=
    ∑ i : Fin (N + 1), Polynomial.C (φ (EuclideanSpace.single i 1)) * Polynomial.X ^ (i : ℕ)
  have hP_eval : ∀ v : ℝ, P.eval v = φ (monomialBasis N v) := fun v ↦ by
    have hbasis : monomialBasis N v =
        ∑ i : Fin (N + 1), (v ^ (i : ℕ)) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      rw [WithLp.ofLp_sum]
      simp only [monomialBasis_ofLp, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, PiLp.ofLp_single]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hbasis, map_sum]
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_smul, smul_eq_mul, mul_comm]
  have hP_roots : ∀ v ∈ Set.Icc (-1 : ℝ) 1, P.eval v = 0 := fun v hv ↦ by
    rw [hP_eval]
    exact hφ_ker _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ N := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun i _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.isLt)
    let pts : Fin (N + 1) → ℝ := fun k ↦ (-1 : ℝ) + 2 * (k : ℝ) / ((N + 1 : ℕ) : ℝ)
    have hpts_inj : Function.Injective pts := fun a b hab ↦ by
      have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have : (a : ℝ) = (b : ℝ) := by
        dsimp only [pts] at hab
        have h' : 2 * (a : ℝ) / ((N + 1 : ℕ) : ℝ) =
            2 * (b : ℝ) / ((N + 1 : ℕ) : ℝ) := by linarith
        exact mul_left_cancel₀ (by norm_num) ((div_left_inj₀ hden.ne').1 h')
      exact Fin.ext (Nat.cast_injective this)
    have hpts_sub : (Finset.univ.image pts : Finset ℝ) ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      refine hP_roots _ ⟨?_, ?_⟩
      · have : 0 ≤ 2 * (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
        dsimp only [pts]; linarith
      · have hk_le : ((k : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.2 k.isLt.le
        have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        have hdiv : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).2 hk_le
        have : 2 * (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 2 := by
          calc 2 * (k : ℝ) / ((N + 1 : ℕ) : ℝ) = 2 * ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) := by ring
            _ ≤ 2 * 1 := by linarith
            _ = 2 := by norm_num
        dsimp only [pts]; linarith
    have hcard := Finset.card_le_card hpts_sub
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin] at hcard
    have hroots := (Polynomial.card_roots' P).trans hdeg
    have hle := (Multiset.toFinset_card_le P.roots).trans hroots
    omega
  apply hφ_ne
  have hw_eq : w = ∑ i : Fin (N + 1), (w.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hw_eq, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  have hcoeff : P.coeff (i : ℕ) = φ (EuclideanSpace.single i 1) := by
    change Polynomial.lcoeff ℝ (i : ℕ) P = _
    dsimp only [P]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Fin.val_inj.ne.2 hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hP_zero, Polynomial.coeff_zero] at hcoeff
  rw [← hcoeff, mul_zero]

end MonomialWitness

end Papers.arxiv_2106_09445

end
