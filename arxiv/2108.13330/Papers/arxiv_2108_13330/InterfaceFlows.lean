module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, Christina Jones, Jillian
   Reale, Svetlana Tlupova, "A Novel Regularization for Higher Accuracy in the Solution of 3D
   Stokes Flow", arXiv:2108.13330v2, https://arxiv.org/abs/2108.13330v2, DOI:
   https://doi.org/10.2140/involve.2022.15.515. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StokesBoundaryIntegral.CapillaryTraction
public import PaperLib.Analysis.StokesBoundaryIntegral.LayerPotentials
public import Papers.arxiv_2108_13330.RegularizedStresslet
public import Papers.arxiv_2108_13330.TestSurfaces

import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Analysis.StokesBoundaryIntegral.ExteriorSomigliana
import Papers.arxiv_2108_13330.DoubleLayerOperator

/-!
# Subtracted Double-Layer Representation, Benchmark Surfaces, and Interface Flows

This module formalizes the remaining analytical results from Sections 2, 3, and 4 of J. Thomas
Beale, Christina Jones, Jillian Reale, and Svetlana Tlupova, *"A Novel Regularization for Higher
Accuracy in the Solution of 3D Stokes Flow"*
(`Higher_regularization_revised.tex`):

1. **Subtracted double-layer identity and total error model (Section 2, Eqs. (4), (8))**:
   - `subtractedDoubleLayer_eq_exactDoubleLayer_frontier`,
     `subtractedDoubleLayer_eq_exactDoubleLayer`, `exists_closest_frontier_mem`, and
     `subtractedDoubleLayer_eq_exactDoubleLayer_closest`: exact subtracted stresslet identity on
     and off $\partial\Omega$ using a boundary subtraction point $x_0 \in \partial\Omega$ (such as
     the closest boundary point to $y$).
   - `totalRegularizationDiscretizationErrorBound`,
     `totalRegularizationDiscretizationErrorBound_proportional`,
     `exists_regDoubleLayerSubtracted_new_totalError_le`, and
     `exists_regDoubleLayerSubtracted_orig_totalError_le`: total regularization plus
     discretization error bound $\epsilon_w \le C_1\delta^5 + C_2 h^2 e^{-c_0(\delta/h)^2}$ and its
     instantiation against `exists_regDoubleLayerSubtracted_{new,orig}_error_le_pow_five` for
     $\delta = \kappa h$.
2. **Benchmark surface specializations (Sections 3–4, Eqs. (16a)–(16c))**:
   - `exists_regDoubleLayerSubtracted_new_error_le_pow_five_unitSphere`,
     `exists_regDoubleLayerSubtracted_new_error_le_pow_five_standardEllipsoid`,
     `exists_regDoubleLayerSubtracted_new_error_le_pow_five_molecule` (and `_orig_`
     counterparts): instantiation of the on-surface $O(\delta^5)$ regularization error bound on all
     three Section 4 surfaces (unit sphere, ellipsoid $a=1, b=0.6, c=0.4$, and four-atom
     molecular surface).
3. **Sum of single and double layer jump test (Section 4.1, Eqs. (17)–(19))**:
   - `pointForceStrength`, `pointForceSingularityPoint`, `pointForceInteriorVel`,
     `pointForceInteriorStress`, `jumpLayerSum`, and `pointForceJumpLayerSum_frontier_eq_half`:
     proves that for the point-force Stokeslet inside $\Omega$ (with $\mathbf{b} = (1, 0, 0)$ at
     $\mathbf{y}_0 = (2, 0, 0)$) and zero exterior flow, $\mathbf{y}_0 \notin \overline{\Omega}$
     for all three Section 4 surfaces and the jump integral sum on $\partial\Omega$ equals the
     exact boundary average $\frac{1}{2}\mathbf{u}^-(\mathbf{x}_0)$, together with discrete
     pointwise, $\max$, and $L_2$ error norms (`discreteL2ErrorNorm_le_discreteMaxErrorNorm`).
4. **Two-viscosity capillary interface BIE and successive approximation (Section 4.2,
   Eqs. (20)–(23))**:
   - `twoViscosityCapillaryBIE_frontier`, `twoViscosityCapillaryBIE_subtracted_frontier`,
     `twoViscosityCapillaryBIE_bealeParams` ($\mu_0 = 1, \mu_1 = 2, \lambda = 2$, surface tension
     $\gamma(x) = 1 + x_1^2$), using a $C^1$ local unit-normal extension $\nu_{\mathrm{ext}}$
     near $\partial\Omega$ so that `normalArithmeticMeanCurvature` is uncollapsed (witnessed on
     `unitSphereDomain` by `unitSphereOutwardNormalExt` and
     `inner_capillaryTractionJump_unitSphere_bealeSurfaceTension`), boundary continuity of the
     layer potentials and successive iterates, exact Picard difference identity
     `twoViscositySuccessiveIterate_sub_succ`, unconditional convex-domain double-layer bound
     `norm_stokesDoubleLayerPotential_le_of_convex`,
     `twoViscositySuccessiveIterate_geometric_bound`, `twoViscositySuccessiveIterate_convex_bound`,
     and grid-refinement bounds (`gridRefinementError_bound_of_order`,
     `discreteMaxErrorNorm_gridRefinementDiff_le`, `discreteL2ErrorNorm_gridRefinementDiff_le`).

## Source correspondence

* `Higher_regularization_revised.tex`:
  - Section 2 (Eqs. (4), (8)):
    `subtractedDoubleLayer_eq_exactDoubleLayer_frontier`,
    `subtractedDoubleLayer_eq_exactDoubleLayer`,
    `exists_closest_frontier_mem`,
    `subtractedDoubleLayer_eq_exactDoubleLayer_closest`,
    `totalRegularizationDiscretizationErrorBound`,
    `totalRegularizationDiscretizationErrorBound_proportional`,
    `exists_regDoubleLayerSubtracted_new_totalError_le`,
    `exists_regDoubleLayerSubtracted_orig_totalError_le`.
  - Section 3 & 4 (Eqs. (16a)–(16c)):
    `exists_regDoubleLayerSubtracted_new_error_le_pow_five_unitSphere`,
    `exists_regDoubleLayerSubtracted_new_error_le_pow_five_standardEllipsoid`,
    `exists_regDoubleLayerSubtracted_new_error_le_pow_five_molecule`,
    `exists_regDoubleLayerSubtracted_orig_error_le_pow_five_unitSphere`,
    `exists_regDoubleLayerSubtracted_orig_error_le_pow_five_standardEllipsoid`,
    `exists_regDoubleLayerSubtracted_orig_error_le_pow_five_molecule`.
  - Section 4.1 (Eqs. (17)–(19)):
    `pointForceStrength`, `pointForceSingularityPoint`, `pointForceInteriorVel`,
    `pointForceInteriorStress`, `pointForceSingularityPoint_notMem_closure_unitSphere`,
    `pointForceSingularityPoint_notMem_closure_standardEllipsoid`,
    `pointForceSingularityPoint_notMem_closure_molecule`, `jumpLayerSum`,
    `pointForceJumpLayerSum_frontier_eq_half`, `pointForceJumpLayerSum_unitSphere_eq_half`,
    `pointForceJumpLayerSum_standardEllipsoid_eq_half`,
    `pointForceJumpLayerSum_molecule_eq_half`, `pointwiseVectorError`, `discreteMaxErrorNorm`,
    `discreteL2ErrorNorm`, `discreteL2ErrorNorm_le_discreteMaxErrorNorm`.
  - Section 4.2 (Eqs. (20)–(23)):
    `bealeInterfaceViscExt`, `bealeInterfaceViscInt`, `bealeInterfaceViscRatio`,
    `bealeSurfaceTension`, `unitSphereOutwardNormalExt`, `capillaryTractionJump_unitSphere_radial`,
    `inner_capillaryTractionJump_unitSphere_bealeSurfaceTension`,
    `twoViscosityCapillaryBIE_frontier`, `twoViscosityCapillaryBIE_subtracted_frontier`,
    `twoViscosityCapillaryBIE_bealeParams`, `twoViscositySuccessiveIterate`,
    `continuousOn_twoViscositySuccessiveIterate`, `twoViscositySuccessiveIterate_sub_succ`,
    `twoViscosityIterationError`, `twoViscositySuccessiveIterate_geometric_bound`,
    `twoViscositySuccessiveIterate_convex_bound`, `twoViscositySuccessiveIterate_unitSphere_bound`,
    `twoViscositySuccessiveIterate_standardEllipsoid_bound`, `gridRefinementDiff`,
    `gridRefinementError_bound_of_order`, `discreteMaxErrorNorm_gridRefinementDiff_le`,
    `discreteL2ErrorNorm_gridRefinementDiff_le` (relying on boundary continuity and
    `norm_stokesDoubleLayerPotential_le_of_convex` from `DoubleLayerOperator.lean`).

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_13330

/-! ### Section 2: Subtracted Double-Layer Representation and Total Error Estimate -/

/-- **Subtracted double-layer identity on the boundary (Eq. (4))**:
for any bounded $C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$, continuous density
$q : \partial\Omega \to \mathbb{R}^3$, and boundary point $x_0 \in \partial\Omega$ (where the
solid-angle weight is $\chi(x_0) = 4\pi$),
$$\mathcal{D}_\Omega[q](x_0)
  = \frac{1}{8\pi}\int_{\partial\Omega} T_{ijk}(x_0, x)[q_j(x) - q_j(x_0)] n_k(x)\,dS(x)
    + \frac{1}{2} q(x_0).$$ -/
theorem subtractedDoubleLayer_eq_exactDoubleLayer_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω))
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    stokesDoubleLayerPotential Ω q x₀ =
      (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
        ∫ x, ∑ j : Fin 3,
          ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x - q x₀).ofLp j
          ∂(euclideanSurfaceMeasure Ω)) +
        (1 / 2 : ℝ) • q x₀ := by
  have h := hΩ.stokesDoubleLayerPotential_frontier_eq_sub hq hx₀
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) h
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    stokesDoubleLayerPotential_ofLp_apply] using hi

private lemma stokesDoubleLayerPotential_sub_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q₁ q₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq₁ : ContinuousOn q₁ (frontier Ω)) (hq₂ : ContinuousOn q₂ (frontier Ω))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayerPotential Ω (q₁ - q₂) y =
      stokesDoubleLayerPotential Ω q₁ y - stokesDoubleLayerPotential Ω q₂ y := by
  have h1 := fun i j ↦ integrable_stokesDoubleLayer_mul hΩ hq₁ y i j
  have h2 := fun i j ↦ integrable_stokesDoubleLayer_mul hΩ hq₂.neg y i j
  rw [sub_eq_add_neg, stokesDoubleLayerPotential_add h1 h2,
    show -q₂ = (-1 : ℝ) • q₂ by ext x i; simp, stokesDoubleLayerPotential_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- **Subtracted double-layer identity at an arbitrary evaluation point (Eq. (4))**:
for any bounded $C^{2,0}$ domain
$\Omega \subset \mathbb{R}^3$, continuous boundary density $q : \partial\Omega \to \mathbb{R}^3$,
boundary subtraction point $x_0 \in \partial\Omega$, and evaluation point $y \in \mathbb{R}^3$,
$$\mathcal{D}_\Omega[q](y)
  = \frac{1}{8\pi}\int_{\partial\Omega} T_{ijk}(y, x)[q_j(x) - q_j(x_0)] n_k(x)\,dS(x)
    + \frac{1}{8\pi}\chi(y)\,q(x_0),$$
where $\chi(y) = 8\pi$ for $y \in \Omega$, $\chi(y) = 4\pi$ for $y \in \partial\Omega$, and
$\chi(y) = 0$ for $y \notin \overline{\Omega}$. -/
theorem subtractedDoubleLayer_eq_exactDoubleLayer
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω))
    {x₀ : EuclideanSpace ℝ (Fin 3)} (_hx₀ : x₀ ∈ frontier Ω)
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayerPotential Ω q y =
      (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
        ∫ x, ∑ j : Fin 3,
          ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x - q x₀).ofLp j
          ∂(euclideanSurfaceMeasure Ω)) +
        (stokesSolidAngleWeight Ω y / (8 * Real.pi)) • q x₀ := by
  let q₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ q x₀
  have hsub := stokesDoubleLayerPotential_sub_continuousOn hΩ hq
    (continuousOn_const (c := q x₀)) y
  have hconst := hΩ.stokesDoubleLayerPotential_eq_sub (q := q₀) continuousOn_const y
  have hconst_zero : stokesDoubleLayerPotential Ω (fun x ↦ q₀ x - q₀ y) y = 0 := by
    simp only [q₀, sub_self]
    exact stokesDoubleLayerPotential_zero Ω y
  have hsum : stokesDoubleLayerPotential Ω q y =
      stokesDoubleLayerPotential Ω (q - q₀) y +
        (stokesSolidAngleWeight Ω y / (8 * Real.pi)) • q x₀ := by
    have hq₀ : stokesDoubleLayerPotential Ω q₀ y =
        (stokesSolidAngleWeight Ω y / (8 * Real.pi)) • q x₀ := by
      simpa only [hconst_zero, zero_add, q₀] using hconst
    rw [hsub, hq₀, sub_add_cancel]
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) hsum
  simpa only [PiLp.add_apply, Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    stokesDoubleLayerPotential_ofLp_apply, q₀] using hi

/-- Existence of a closest boundary point $x_0 \in \partial\Omega$ to any evaluation point
$y \in \mathbb{R}^3$ for a bounded $C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$. -/
theorem exists_closest_frontier_mem
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ∃ x₀ ∈ frontier Ω, ∀ x ∈ frontier Ω, dist y x₀ ≤ dist y x := by
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hne : (frontier Ω).Nonempty := by
    obtain ⟨R, hR⟩ := hΩ.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have hu : ‖u‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [u]
    let z : EuclideanSpace ℝ (Fin 3) := (|R| + 1) • u
    have hz_not_ball : z ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [mem_ball_zero_iff, not_lt, norm_smul, Real.norm_eq_abs, hu, mul_one,
        abs_of_nonneg (by positivity)]
      exact (le_abs_self R).trans (by linarith)
    have hz_not_mem : z ∉ Ω := fun hz ↦ hz_not_ball (hR hz)
    by_contra hfr_empty
    rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
    have hcl_eq : closure Ω = Ω := by
      have h1 : frontier Ω = closure Ω \ interior Ω := rfl
      rw [hΩ.isOpen.interior_eq, hfr_empty] at h1
      exact subset_antisymm (sdiff_eq_empty.mp h1.symm) subset_closure
    have hclopen : IsClopen Ω := ⟨hcl_eq ▸ isClosed_closure, hΩ.isOpen⟩
    rcases isClopen_iff.mp hclopen with h0 | h1
    · exact hΩ.nonempty.ne_empty h0
    · exact hz_not_mem (h1 ▸ Set.mem_univ z)
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  exact ⟨x₀, hx₀, fun x hx ↦ hmin hx⟩

/-- **Subtracted double-layer identity at a closest boundary point (Eq. (4))**:
for every $y \in \mathbb{R}^3$, there exists a closest boundary point
$x_0 \in \partial\Omega$ such that `subtractedDoubleLayer_eq_exactDoubleLayer` holds with $x_0$. -/
theorem subtractedDoubleLayer_eq_exactDoubleLayer_closest
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω)) (y : EuclideanSpace ℝ (Fin 3)) :
    ∃ x₀ ∈ frontier Ω, (∀ x ∈ frontier Ω, dist y x₀ ≤ dist y x) ∧
      stokesDoubleLayerPotential Ω q y =
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x - q x₀).ofLp j
            ∂(euclideanSurfaceMeasure Ω)) +
          (stokesSolidAngleWeight Ω y / (8 * Real.pi)) • q x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_closest_frontier_mem hΩ y
  exact ⟨x₀, hx₀, hmin, subtractedDoubleLayer_eq_exactDoubleLayer hΩ hq hx₀ y⟩

/-- **Total regularization and discretization error bound (Eq. (8))**:
if the regularization error satisfies $\|w_\delta - w\| \le C_1 \delta^5$ and the surface
quadrature error satisfies $\|w_{\delta, h} - w_\delta\| \le C_2 h^2 e^{-c_0(\delta/h)^2}$, then
$$\|w_{\delta, h} - w\| \le C_1 \delta^5 + C_2 h^2 e^{-c_0(\delta/h)^2}.$$ -/
theorem totalRegularizationDiscretizationErrorBound
    {E : Type*} [SeminormedAddCommGroup E]
    {wExact wReg wDisc : E} {C₁ C₂ c₀ δ h : ℝ}
    (hreg : ‖wReg - wExact‖ ≤ C₁ * δ ^ 5)
    (hdisc : ‖wDisc - wReg‖ ≤ C₂ * h ^ 2 * Real.exp (-c₀ * (δ / h) ^ 2)) :
    ‖wDisc - wExact‖ ≤ C₁ * δ ^ 5 + C₂ * h ^ 2 * Real.exp (-c₀ * (δ / h) ^ 2) := by
  linarith [norm_sub_le_norm_sub_add_norm_sub wDisc wReg wExact]

/-- **Proportional scaling $\delta = \kappa h$ in Eq. (8)**: when $\delta = \kappa h$ with $h > 0$,
the error bound simplifies to $C_1 \kappa^5 h^5 + C_2 h^2 e^{-c_0 \kappa^2}$. -/
theorem totalRegularizationDiscretizationErrorBound_proportional
    {E : Type*} [SeminormedAddCommGroup E]
    {wExact wReg wDisc : E} {C₁ C₂ c₀ κ h : ℝ} (hh : 0 < h)
    (hreg : ‖wReg - wExact‖ ≤ C₁ * (κ * h) ^ 5)
    (hdisc : ‖wDisc - wReg‖ ≤ C₂ * h ^ 2 * Real.exp (-c₀ * ((κ * h) / h) ^ 2)) :
    ‖wDisc - wExact‖ ≤ C₁ * κ ^ 5 * h ^ 5 + C₂ * h ^ 2 * Real.exp (-c₀ * κ ^ 2) := by
  have h1 := totalRegularizationDiscretizationErrorBound hreg hdisc
  have hdiv : κ * h / h = κ := mul_div_cancel_right₀ κ hh.ne'
  rw [hdiv, mul_pow] at h1
  linarith

/-- **Instantiated total error bound for the new smoothing factor `stokesSurfaceSmoothingNew`
(Eq. (8))**: combines the unconditionally proved $O(\delta^5)$
regularization error bound (`exists_regDoubleLayerSubtracted_new_error_le_pow_five`) with a
discretization error bound for $\delta = \kappa h$ ($0 < \kappa$). -/
theorem exists_regDoubleLayerSubtracted_new_totalError_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 5 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω)
    {κ C₂ c₀ : ℝ} (hκ : 0 < κ)
    {wDisc : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hdisc : ∀ h ∈ Ioc (0 : ℝ) κ⁻¹,
      ‖wDisc h - regDoubleLayerSubtracted stokesSurfaceSmoothingNew (κ * h) Ω q x₀ x₀‖ ≤
        C₂ * h ^ 2 * Real.exp (-c₀ * κ ^ 2)) :
    ∃ C₁ > 0, ∀ h ∈ Ioc (0 : ℝ) κ⁻¹,
      ‖wDisc h - stokesDoubleLayerPotential Ω q x₀‖ ≤
        C₁ * κ ^ 5 * h ^ 5 + C₂ * h ^ 2 * Real.exp (-c₀ * κ ^ 2) := by
  obtain ⟨C₁, hC₁, hreg⟩ := exists_regDoubleLayerSubtracted_new_error_le_pow_five hΩ hq hx₀
  refine ⟨C₁, hC₁, fun h hh ↦ ?_⟩
  have hδ_pos : 0 < κ * h := mul_pos hκ hh.1
  have hδ_le : κ * h ≤ 1 := by
    calc κ * h ≤ κ * κ⁻¹ := mul_le_mul_of_nonneg_left hh.2 hκ.le
      _ = 1 := mul_inv_cancel₀ hκ.ne'
  have hreg_h := hreg (κ * h) ⟨hδ_pos, hδ_le⟩
  rw [← stokesDoubleLayerPotential_def Ω q x₀] at hreg_h
  have hdiv : (κ * h) / h = κ := mul_div_cancel_right₀ κ hh.1.ne'
  have hdisc_h :
      ‖wDisc h - regDoubleLayerSubtracted stokesSurfaceSmoothingNew (κ * h) Ω q x₀ x₀‖ ≤
        C₂ * h ^ 2 * Real.exp (-c₀ * ((κ * h) / h) ^ 2) := by
    rw [hdiv]; exact hdisc h hh
  exact totalRegularizationDiscretizationErrorBound_proportional hh.1 hreg_h hdisc_h

/-- **Instantiated total error bound for `stokesSurfaceSmoothingOrig` (Eq. (8))**: combines
`exists_regDoubleLayerSubtracted_orig_error_le_pow_five` with a
discretization error bound for $\delta = \kappa h$ ($0 < \kappa$). -/
theorem exists_regDoubleLayerSubtracted_orig_totalError_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 5 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω)
    {κ C₂ c₀ : ℝ} (hκ : 0 < κ)
    {wDisc : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hdisc : ∀ h ∈ Ioc (0 : ℝ) κ⁻¹,
      ‖wDisc h - regDoubleLayerSubtracted stokesSurfaceSmoothingOrig (κ * h) Ω q x₀ x₀‖ ≤
        C₂ * h ^ 2 * Real.exp (-c₀ * κ ^ 2)) :
    ∃ C₁ > 0, ∀ h ∈ Ioc (0 : ℝ) κ⁻¹,
      ‖wDisc h - stokesDoubleLayerPotential Ω q x₀‖ ≤
        C₁ * κ ^ 5 * h ^ 5 + C₂ * h ^ 2 * Real.exp (-c₀ * κ ^ 2) := by
  obtain ⟨C₁, hC₁, hreg⟩ := exists_regDoubleLayerSubtracted_orig_error_le_pow_five hΩ hq hx₀
  refine ⟨C₁, hC₁, fun h hh ↦ ?_⟩
  have hδ_pos : 0 < κ * h := mul_pos hκ hh.1
  have hδ_le : κ * h ≤ 1 := by
    calc κ * h ≤ κ * κ⁻¹ := mul_le_mul_of_nonneg_left hh.2 hκ.le
      _ = 1 := mul_inv_cancel₀ hκ.ne'
  have hreg_h := hreg (κ * h) ⟨hδ_pos, hδ_le⟩
  rw [← stokesDoubleLayerPotential_def Ω q x₀] at hreg_h
  have hdiv : (κ * h) / h = κ := mul_div_cancel_right₀ κ hh.1.ne'
  have hdisc_h :
      ‖wDisc h - regDoubleLayerSubtracted stokesSurfaceSmoothingOrig (κ * h) Ω q x₀ x₀‖ ≤
        C₂ * h ^ 2 * Real.exp (-c₀ * ((κ * h) / h) ^ 2) := by
    rw [hdiv]; exact hdisc h hh
  exact totalRegularizationDiscretizationErrorBound_proportional hh.1 hreg_h hdisc_h

/-! ### Section 3 & 4: On-Surface $O(\delta^5)$ Convergence on the Three Benchmark Surfaces -/

/-- On-surface $O(\delta^5)$ accuracy of `stokesSurfaceSmoothingNew` on the unit sphere
(Section 4, Eq. (16a)). -/
theorem exists_regDoubleLayerSubtracted_new_error_le_pow_five_unitSphere
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier unitSphereDomain) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted stokesSurfaceSmoothingNew δ unitSphereDomain q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal unitSphereDomain x⟫_ℝ *
              (q x).ofLp j ∂(euclideanSurfaceMeasure unitSphereDomain))‖ ≤ C * δ ^ 5 :=
  exists_regDoubleLayerSubtracted_new_error_le_pow_five
    (isBoundedCkHolderDomain_unitSphereDomain 5 (by norm_num)) hq hx₀

/-- On-surface $O(\delta^5)$ accuracy of `stokesSurfaceSmoothingNew` on the standard ellipsoid
$x_1^2 + x_2^2/(0.6)^2 + x_3^2/(0.4)^2 = 1$ (Section 4, Eq. (16b)). -/
theorem exists_regDoubleLayerSubtracted_new_error_le_pow_five_standardEllipsoid
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier standardEllipsoidDomain) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted stokesSurfaceSmoothingNew δ standardEllipsoidDomain q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal standardEllipsoidDomain x⟫_ℝ *
              (q x).ofLp j ∂(euclideanSurfaceMeasure standardEllipsoidDomain))‖ ≤ C * δ ^ 5 :=
  exists_regDoubleLayerSubtracted_new_error_le_pow_five
    (isBoundedCkHolderDomain_standardEllipsoidDomain 5 (by norm_num)) hq hx₀

/-- On-surface $O(\delta^5)$ accuracy of `stokesSurfaceSmoothingNew` on the four-atom molecular
surface (Section 4, Eq. (16c)). -/
theorem exists_regDoubleLayerSubtracted_new_error_le_pow_five_molecule
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier moleculeDomain) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted stokesSurfaceSmoothingNew δ moleculeDomain q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal moleculeDomain x⟫_ℝ *
              (q x).ofLp j ∂(euclideanSurfaceMeasure moleculeDomain))‖ ≤ C * δ ^ 5 :=
  exists_regDoubleLayerSubtracted_new_error_le_pow_five
    (isBoundedCkHolderDomain_moleculeDomain 5 (by norm_num)) hq hx₀

/-- On-surface $O(\delta^5)$ accuracy of `stokesSurfaceSmoothingOrig` on the unit sphere. -/
theorem exists_regDoubleLayerSubtracted_orig_error_le_pow_five_unitSphere
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier unitSphereDomain) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted stokesSurfaceSmoothingOrig δ unitSphereDomain q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal unitSphereDomain x⟫_ℝ *
              (q x).ofLp j ∂(euclideanSurfaceMeasure unitSphereDomain))‖ ≤ C * δ ^ 5 :=
  exists_regDoubleLayerSubtracted_orig_error_le_pow_five
    (isBoundedCkHolderDomain_unitSphereDomain 5 (by norm_num)) hq hx₀

/-- On-surface $O(\delta^5)$ accuracy of `stokesSurfaceSmoothingOrig` on the standard ellipsoid. -/
theorem exists_regDoubleLayerSubtracted_orig_error_le_pow_five_standardEllipsoid
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier standardEllipsoidDomain) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted stokesSurfaceSmoothingOrig δ standardEllipsoidDomain q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal standardEllipsoidDomain x⟫_ℝ *
              (q x).ofLp j ∂(euclideanSurfaceMeasure standardEllipsoidDomain))‖ ≤ C * δ ^ 5 :=
  exists_regDoubleLayerSubtracted_orig_error_le_pow_five
    (isBoundedCkHolderDomain_standardEllipsoidDomain 5 (by norm_num)) hq hx₀

/-- On-surface $O(\delta^5)$ accuracy of `stokesSurfaceSmoothingOrig` on the four-atom molecular
surface. -/
theorem exists_regDoubleLayerSubtracted_orig_error_le_pow_five_molecule
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier moleculeDomain) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted stokesSurfaceSmoothingOrig δ moleculeDomain q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal moleculeDomain x⟫_ℝ *
              (q x).ofLp j ∂(euclideanSurfaceMeasure moleculeDomain))‖ ≤ C * δ ^ 5 :=
  exists_regDoubleLayerSubtracted_orig_error_le_pow_five
    (isBoundedCkHolderDomain_moleculeDomain 5 (by norm_num)) hq hx₀

/-! ### Section 4.1: Sum of Single and Double Layer Jump Test (Eq. (17)) -/

/-- Point-force strength $\mathbf{b} = (1, 0, 0)$ in Section 4.1 (cf. Eq. (18)). -/
def pointForceStrength : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Point-force singularity location $\mathbf{y}_0 = (2, 0, 0)$ in Section 4.1
(cf. Eq. (18)). -/
def pointForceSingularityPoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2, 0, 0]

/-- Exact interior point-force Stokeslet velocity $\mathbf{u}^-(\mathbf{y}) =
\frac{1}{8\pi} S(\mathbf{y}, \mathbf{y}_0)\mathbf{b}$ (Eq. (18)). -/
def pointForceInteriorVel (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  stokesletVel 3 1 pointForceStrength (y - pointForceSingularityPoint)

/-- Exact interior point-force Cauchy stress tensor $\sigma^-_{ik}(\mathbf{y}) =
\frac{1}{8\pi} T_{ijk}(\mathbf{y}, \mathbf{y}_0) b_j$ (Eq. (19)). -/
def pointForceInteriorStress (y : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) : ℝ :=
  newtonianCauchyStress 1 pointForceInteriorVel
    (fun w ↦ stokesletPress 3 pointForceStrength (w - pointForceSingularityPoint)) y i k

/-- `pointForceSingularityPoint = (2, 0, 0)` lies strictly outside `closure unitSphereDomain`. -/
theorem pointForceSingularityPoint_notMem_closure_unitSphere :
    pointForceSingularityPoint ∉ closure unitSphereDomain := by
  rw [unitSphereDomain_eq_ball, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero,
    mem_closedBall_zero_iff, not_le]
  have hnorm : ‖pointForceSingularityPoint‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pointForceSingularityPoint, Fin.sum_univ_three]
    norm_num
  nlinarith [norm_nonneg pointForceSingularityPoint]

/-- `pointForceSingularityPoint = (2, 0, 0)` lies strictly outside
`closure standardEllipsoidDomain`. -/
theorem pointForceSingularityPoint_notMem_closure_standardEllipsoid :
    pointForceSingularityPoint ∉ closure standardEllipsoidDomain := by
  have hsub : standardEllipsoidDomain ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) := by
    intro x hx
    simp only [standardEllipsoidDomain_def, Set.mem_ofPred_eq, ellipsoidLevelSet_eq_div_sq] at hx
    rw [mem_ball_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ (x.ofLp 0) ^ 2 / 1 ^ 2 + (x.ofLp 1) ^ 2 / (3 / 5 : ℝ) ^ 2 +
        (x.ofLp 2) ^ 2 / (2 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : ‖x.ofLp 0‖ ^ 2 ≤ (x.ofLp 0) ^ 2 / 1 ^ 2 := by simp
      have h1 : ‖x.ofLp 1‖ ^ 2 ≤ (x.ofLp 1) ^ 2 / (3 / 5 : ℝ) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        have hm := div_mul_cancel₀ (x.ofLp 1 ^ 2) (by norm_num : ((3 / 5 : ℝ) ^ 2) ≠ 0)
        nlinarith [sq_nonneg (x.ofLp 1)]
      have h2 : ‖x.ofLp 2‖ ^ 2 ≤ (x.ofLp 2) ^ 2 / (2 / 5 : ℝ) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        have hm := div_mul_cancel₀ (x.ofLp 2 ^ 2) (by norm_num : ((2 / 5 : ℝ) ^ 2) ≠ 0)
        nlinarith [sq_nonneg (x.ofLp 2)]
      linarith
    have hlt : ‖x‖ ^ 2 < (3 / 2 : ℝ) ^ 2 := by linarith
    nlinarith [norm_nonneg x]
  intro hmem
  have hcl := closure_mono hsub hmem
  rw [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num), mem_closedBall_zero_iff] at hcl
  have hnorm : ‖pointForceSingularityPoint‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pointForceSingularityPoint, Fin.sum_univ_three]
    norm_num
  nlinarith [norm_nonneg pointForceSingularityPoint]

/-- `pointForceSingularityPoint = (2, 0, 0)` lies strictly outside `closure moleculeDomain`. -/
theorem pointForceSingularityPoint_notMem_closure_molecule :
    pointForceSingularityPoint ∉ closure moleculeDomain := by
  have hsub : closure moleculeDomain ⊆ {x | 0 ≤ moleculeLevelSet x} := by
    rw [moleculeDomain_def]
    exact (isClosed_le continuous_const contDiff_moleculeLevelSet.continuous).closure_subset_iff.mpr
      fun _ hx ↦ le_of_lt hx
  intro hmem
  have h0 : 0 ≤ moleculeLevelSet pointForceSingularityPoint := hsub hmem
  rw [moleculeLevelSet_def] at h0
  have hpt_sq : ‖pointForceSingularityPoint‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pointForceSingularityPoint, Fin.sum_univ_three]
    norm_num
  have hpt_norm : ‖pointForceSingularityPoint‖ = 2 := by
    nlinarith [norm_nonneg pointForceSingularityPoint]
  have hterm : ∀ j : Fin 4,
      Real.exp (-‖pointForceSingularityPoint - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2) <
        1 / 10 := by
    intro j
    have hcj_sq : ‖moleculeCenter j‖ ^ 2 < 1 := by
      rw [norm_sq_moleculeCenter]
      norm_num
    have hcj : ‖moleculeCenter j‖ ≤ 1 := by
      nlinarith [norm_nonneg (moleculeCenter j)]
    have hdist : 1 ≤ ‖pointForceSingularityPoint - moleculeCenter j‖ := by
      have htri := norm_sub_norm_le pointForceSingularityPoint (moleculeCenter j)
      linarith
    have hsq_j : 1 ≤ ‖pointForceSingularityPoint - moleculeCenter j‖ ^ 2 := by nlinarith
    have hexp_arg : -‖pointForceSingularityPoint - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2 ≤
        -4 := by
      have hm := div_mul_cancel₀ (-‖pointForceSingularityPoint - moleculeCenter j‖ ^ 2)
        (by norm_num : ((1 / 2 : ℝ) ^ 2) ≠ 0)
      linarith
    have hexp_le :
        Real.exp (-‖pointForceSingularityPoint - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2) ≤
          Real.exp (-4) := Real.exp_le_exp.mpr hexp_arg
    have he4 : Real.exp (-4 : ℝ) < 1 / 10 := by
      have hpos : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
      have h1 : (10 : ℝ) < Real.exp 4 := by
        have h11 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
          Nat.factorial_succ] at h11
        norm_num at h11
        linarith
      rw [Real.exp_neg, inv_lt_comm₀ hpos (by norm_num)]
      linarith
    exact hexp_le.trans_lt he4
  have hsum : ∑ j : Fin 4,
      Real.exp (-‖pointForceSingularityPoint - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2) <
        4 * (1 / 10 : ℝ) := by
    simp only [Fin.sum_univ_four]
    linarith [hterm 0, hterm 1, hterm 2, hterm 3]
  linarith

/-- Sum of single-layer and double-layer jump potentials (Eq. (17)):
$$u^{\mathrm{jump}}(\mathbf{y})
  = -\frac{1}{8\pi}\int_{\partial\Omega} S_{ij}(\mathbf{y}, \mathbf{x})
      [f]_j(\mathbf{x})\,dS(\mathbf{x})
    - \frac{1}{8\pi}\int_{\partial\Omega} T_{ijk}(\mathbf{y}, \mathbf{x})
      [u]_j(\mathbf{x}) n_k(\mathbf{x})\,dS(\mathbf{x}).$$ -/
def jumpLayerSum (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (fJump uJump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -stokesSingleLayerPotential Ω fJump y - stokesDoubleLayerPotential Ω uJump y

/-- **Exact boundary average identity for the Section 4.1 jump test (Eqs. (17)–(19))**:
for any bounded $C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$ such that
$\mathbf{y}_0 = (2, 0, 0) \notin \overline{\Omega}$, with interior point-force Stokeslet flow
$(\mathbf{u}^-, p^-)$ (`pointForceInteriorVel`) and zero exterior flow $\mathbf{u}^+ = 0, p^+ = 0$,
evaluating `jumpLayerSum` at any boundary point $\mathbf{x}_0 \in \partial\Omega$ yields the exact
average $\frac{1}{2}(\mathbf{u}^+(\mathbf{x}_0) + \mathbf{u}^-(\mathbf{x}_0)) =
\frac{1}{2}\mathbf{u}^-(\mathbf{x}_0)$. -/
theorem pointForceJumpLayerSum_frontier_eq_half
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hy₀ : pointForceSingularityPoint ∉ closure Ω)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    let uNeg := pointForceInteriorVel
    let pNeg := fun w ↦ stokesletPress 3 pointForceStrength (w - pointForceSingularityPoint)
    let fNeg := newtonianCauchyTraction 1 uNeg pNeg (domainOutwardUnitNormal Ω)
    jumpLayerSum Ω (-fNeg) (-uNeg) x₀ = (1 / 2 : ℝ) • uNeg x₀ := by
  intro uNeg pNeg fNeg
  have hU_open : IsOpen ({pointForceSingularityPoint}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    isClosed_singleton.isOpen_compl
  have hcl_sub : closure Ω ⊆ ({pointForceSingularityPoint}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun x hx hmem ↦ hy₀ (mem_singleton_iff.mp hmem ▸ hx)
  have hu_stokes : IsHomogeneousStokesOn ({pointForceSingularityPoint}ᶜ) 1 uNeg pNeg :=
    isHomogeneousStokesOn_stokeslet_sub zero_lt_one
      pointForceStrength pointForceSingularityPoint
  have hp_cd : ContDiffOn ℝ 1 pNeg ({pointForceSingularityPoint}ᶜ) :=
    contDiffOn_stokesletPress_sub pointForceStrength pointForceSingularityPoint
  have hj := hΩ.somigliana_jump_frontier zero_lt_one hU_open hcl_sub isOpen_univ (subset_univ _)
    hu_stokes hp_cd
    (u_pos := fun _ ↦ 0) (p_pos := fun _ ↦ 0)
    (by
      simpa [isHomogeneousStokesOn_def] using
        isClassicalStokesSolutionOn_const_force Set.univ 1
          (0 : EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)))
    contDiffOn_const
    ⟨1, zero_lt_one, fun x _ ↦ ⟨by simp, fun i k ↦ by simp [newtonianCauchyStress_def]⟩⟩
    hx₀
  dsimp only at hj
  have hfJump : newtonianCauchyTraction 1 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      (fun _ ↦ (0 : ℝ)) (domainOutwardUnitNormal Ω) - fNeg = -fNeg := by
    ext x i
    simp [newtonianCauchyTraction_ofLp_apply, newtonianCauchyStress_def]
  have huJump : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3))) - uNeg =
      -uNeg := by
    ext x i; simp
  rw [hfJump, huJump] at hj
  dsimp only [jumpLayerSum]
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) hj
  simpa only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    inv_one, neg_one_mul, add_zero] using hi

/-- Section 4.1 jump test identity on the unit sphere (Eqs. (16a), (17)). -/
theorem pointForceJumpLayerSum_unitSphere_eq_half
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier unitSphereDomain) :
    let uNeg := pointForceInteriorVel
    let pNeg := fun w ↦ stokesletPress 3 pointForceStrength (w - pointForceSingularityPoint)
    let fNeg := newtonianCauchyTraction 1 uNeg pNeg (domainOutwardUnitNormal unitSphereDomain)
    jumpLayerSum unitSphereDomain (-fNeg) (-uNeg) x₀ = (1 / 2 : ℝ) • uNeg x₀ :=
  pointForceJumpLayerSum_frontier_eq_half
    (isBoundedCkHolderDomain_unitSphereDomain 2 (by norm_num))
    pointForceSingularityPoint_notMem_closure_unitSphere hx₀

/-- Section 4.1 jump test identity on the standard ellipsoid (Eqs. (16b), (17)). -/
theorem pointForceJumpLayerSum_standardEllipsoid_eq_half
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier standardEllipsoidDomain) :
    let uNeg := pointForceInteriorVel
    let pNeg := fun w ↦ stokesletPress 3 pointForceStrength (w - pointForceSingularityPoint)
    let fNeg := newtonianCauchyTraction 1 uNeg pNeg
      (domainOutwardUnitNormal standardEllipsoidDomain)
    jumpLayerSum standardEllipsoidDomain (-fNeg) (-uNeg) x₀ = (1 / 2 : ℝ) • uNeg x₀ :=
  pointForceJumpLayerSum_frontier_eq_half
    (isBoundedCkHolderDomain_standardEllipsoidDomain 2 (by norm_num))
    pointForceSingularityPoint_notMem_closure_standardEllipsoid hx₀

/-- Section 4.1 jump test identity on the four-atom molecular surface (Eqs. (16c), (17)). -/
theorem pointForceJumpLayerSum_molecule_eq_half
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier moleculeDomain) :
    let uNeg := pointForceInteriorVel
    let pNeg := fun w ↦ stokesletPress 3 pointForceStrength (w - pointForceSingularityPoint)
    let fNeg := newtonianCauchyTraction 1 uNeg pNeg (domainOutwardUnitNormal moleculeDomain)
    jumpLayerSum moleculeDomain (-fNeg) (-uNeg) x₀ = (1 / 2 : ℝ) • uNeg x₀ :=
  pointForceJumpLayerSum_frontier_eq_half
    (isBoundedCkHolderDomain_moleculeDomain 2 (by norm_num))
    pointForceSingularityPoint_notMem_closure_molecule hx₀

/-- Pointwise Euclidean error $e(\mathbf{x}) = \|\mathbf{u}^{\mathrm{computed}}(\mathbf{x}) -
\mathbf{u}^{\mathrm{exact}}(\mathbf{x})\|$ in Section 4.1. -/
def pointwiseVectorError
    (uComp uExact : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖uComp x - uExact x‖

/-- Discrete $\max$ error norm $\|e\|_\infty = \max_{1 \le k \le n} |e(\mathbf{x}_k)|$ over
evaluation points (`Finset.sup'` over nonempty `Fin n`). -/
def discreteMaxErrorNorm {n : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (e : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ |e (pts k)|

/-- Discrete $L_2$ error norm
$\|e\|_2 = \left(\frac{1}{n}\sum_{k=1}^n e(\mathbf{x}_k)^2\right)^{1/2}$ in Section 4.1. -/
def discreteL2ErrorNorm {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (e : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ((∑ k : Fin n, (e (pts k)) ^ 2) / (n : ℝ)) ^ (1 / 2 : ℝ)

/-- Every evaluation point satisfies $|e(\mathbf{x}_k)| \le \|e\|_\infty$. -/
theorem abs_le_discreteMaxErrorNorm {n : ℕ} [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (e : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin n) :
    |e (pts k)| ≤ discreteMaxErrorNorm pts e :=
  Finset.le_sup' (fun j : Fin n ↦ |e (pts j)|) (Finset.mem_univ k)

/-- Nonnegativity of `discreteMaxErrorNorm`. -/
theorem discreteMaxErrorNorm_nonneg {n : ℕ} [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (e : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ discreteMaxErrorNorm pts e :=
  (abs_nonneg _).trans (abs_le_discreteMaxErrorNorm pts e 0)

/-- The discrete $L_2$ norm is bounded above by the discrete $\max$ norm:
$\|e\|_2 \le \|e\|_\infty$. -/
theorem discreteL2ErrorNorm_le_discreteMaxErrorNorm {n : ℕ} [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (e : EuclideanSpace ℝ (Fin 3) → ℝ) :
    discreteL2ErrorNorm pts e ≤ discreteMaxErrorNorm pts e := by
  dsimp only [discreteL2ErrorNorm]
  set M := discreteMaxErrorNorm pts e
  have hM : 0 ≤ M := discreteMaxErrorNorm_nonneg pts e
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum : ∑ k : Fin n, (e (pts k)) ^ 2 ≤ (n : ℝ) * M ^ 2 := by
    calc ∑ k : Fin n, (e (pts k)) ^ 2
        ≤ ∑ _k : Fin n, M ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq₀ (abs_nonneg _) hM |>.mpr (abs_le_discreteMaxErrorNorm pts e k)
      _ = (n : ℝ) * M ^ 2 := by simp
  have hdiv : (∑ k : Fin n, (e (pts k)) ^ 2) / (n : ℝ) ≤ M ^ 2 := by
    rw [div_le_iff₀ hn]
    linarith
  calc ((∑ k : Fin n, (e (pts k)) ^ 2) / (n : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (M ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
    _ = M := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM]
      norm_num

/-! ### Section 4.2: Two-Viscosity Capillary Interface BIE and Successive Approximation -/

/-- Exterior fluid viscosity $\mu_0 = 1$ in the Section 4.2 numerical tests. -/
def bealeInterfaceViscExt : ℝ := 1

/-- Interior fluid viscosity $\mu_1 = 2$ in the Section 4.2 numerical tests. -/
def bealeInterfaceViscInt : ℝ := 2

/-- Viscosity ratio $\lambda = \mu_1 / \mu_0 = 2$ in the Section 4.2 numerical tests. -/
def bealeInterfaceViscRatio : ℝ := bealeInterfaceViscInt / bealeInterfaceViscExt

/-- Verification that `bealeInterfaceViscRatio = 2`. -/
@[simp, grind =]
theorem bealeInterfaceViscRatio_eq : bealeInterfaceViscRatio = 2 := by
  norm_num [bealeInterfaceViscRatio, bealeInterfaceViscInt, bealeInterfaceViscExt]

/-- Variable interfacial surface tension $\gamma(\mathbf{x}) = 1 + x_1^2$ in Section 4.2. -/
def bealeSurfaceTension (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + (x.ofLp 0) ^ 2

/-- Definitional unfolding of `bealeSurfaceTension`. -/
theorem bealeSurfaceTension_def (x : EuclideanSpace ℝ (Fin 3)) :
    bealeSurfaceTension x = 1 + (x.ofLp 0) ^ 2 := (rfl)

/-- `bealeSurfaceTension` is $C^\infty$ smooth on $\mathbb{R}^3$. -/
theorem contDiff_bealeSurfaceTension : ContDiff ℝ ∞ bealeSurfaceTension :=
  contDiff_const.add (((EuclideanSpace.proj (0 : Fin 3)).contDiff (𝕜 := ℝ)).pow 2)

/-- `bealeSurfaceTension` is strictly positive everywhere on $\mathbb{R}^3$. -/
theorem bealeSurfaceTension_pos (x : EuclideanSpace ℝ (Fin 3)) :
    0 < bealeSurfaceTension x := by
  dsimp only [bealeSurfaceTension]
  positivity

/-- Smooth radial outward unit-normal extension $\nu_{\mathrm{ext}}(\mathbf{z}) =
\mathbf{z} / \|\mathbf{z}\|$ on $\mathbb{R}^3 \setminus \{0\}$ for `unitSphereDomain`.
Unlike `domainOutwardUnitNormal unitSphereDomain` (which vanishes off $\partial\Omega$),
$\nu_{\mathrm{ext}}$ is $C^1$ on an open neighborhood of $\partial\Omega$ so
`normalArithmeticMeanCurvature νExt` computes the exact mean curvature $H = 1$. -/
def unitSphereOutwardNormalExt (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖z‖⁻¹ • z

/-- `unitSphereOutwardNormalExt` is $C^1$ on the open neighborhood $\mathbb{R}^3 \setminus \{0\}$
of $\partial(\mathrm{unitSphereDomain})$. -/
theorem contDiffOn_unitSphereOutwardNormalExt :
    ContDiffOn ℝ 1 unitSphereOutwardNormalExt ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) := by
  intro z hz
  have hz' : z ≠ 0 := hz
  have hnorm : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖) z :=
    contDiffAt_norm ℝ hz'
  have hinv : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖⁻¹) z :=
    hnorm.inv (norm_ne_zero_iff.mpr hz')
  exact (hinv.smul contDiffAt_id).contDiffWithinAt

/-- Every point on $\partial(\mathrm{unitSphereDomain})$ avoids the origin. -/
theorem frontier_unitSphereDomain_subset_compl_zero :
    frontier unitSphereDomain ⊆ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) := by
  intro x hx
  rw [frontier_unitSphereDomain, mem_ofPred_eq, unitSphereLevelSet_def] at hx
  have hnorm : ‖x‖ ^ 2 = 1 := sub_eq_zero.mp hx
  have hx0 : x ≠ 0 := by
    intro hzero
    simp [hzero] at hnorm
  exact hx0

/-- `unitSphereOutwardNormalExt` agrees with `domainOutwardUnitNormal unitSphereDomain` on
$\partial(\mathrm{unitSphereDomain})$. -/
theorem unitSphereOutwardNormalExt_eq_frontier {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier unitSphereDomain) :
    unitSphereOutwardNormalExt x = domainOutwardUnitNormal unitSphereDomain x := by
  have hx_fr := hx
  rw [frontier_unitSphereDomain, mem_ofPred_eq, unitSphereLevelSet_def] at hx
  have hnorm_sq : ‖x‖ ^ 2 = 1 := sub_eq_zero.mp hx
  have hnorm : ‖x‖ = 1 := by
    nlinarith [norm_nonneg x]
  rw [domainOutwardUnitNormal_unitSphereDomain hx_fr, unitSphereOutwardNormalExt, hnorm,
    inv_one, one_smul]

/-- Explicit evaluation of `capillaryTractionJump unitSphereOutwardNormalExt γ` on the unit sphere,
confirming $H = 1$ and the non-vanishing normal jump $2\gamma(\mathbf{x})\mathbf{x}$. -/
theorem capillaryTractionJump_unitSphere_radial (γ : EuclideanSpace ℝ (Fin 3) → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier unitSphereDomain) :
    capillaryTractionJump unitSphereOutwardNormalExt γ x =
      (2 * γ x) • x - surfaceGradAlongNormal unitSphereOutwardNormalExt γ x := by
  have hx_fr := hx
  rw [frontier_unitSphereDomain, mem_ofPred_eq, unitSphereLevelSet_def] at hx
  have hnorm_sq : ‖x‖ ^ 2 = 1 := sub_eq_zero.mp hx
  have hnorm : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have hH : normalArithmeticMeanCurvature unitSphereOutwardNormalExt x = 1 := by
    have hfun : unitSphereOutwardNormalExt =
        fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z - 0‖⁻¹ • (z - 0) := by
      ext z i
      simp [unitSphereOutwardNormalExt]
    rw [hfun]
    simpa [sub_zero, inv_one] using
      normalArithmeticMeanCurvature_radial_sphere 0 zero_lt_one (by simpa using hnorm)
  rw [capillaryTractionJump_def, hH, mul_one]
  rw [unitSphereOutwardNormalExt_eq_frontier hx_fr, domainOutwardUnitNormal_unitSphereDomain hx_fr]

/-- Non-vacuity of the normal capillary pressure jump on `unitSphereDomain` with Beale et al.'s
surface tension `bealeSurfaceTension`: the normal component of
`capillaryTractionJump unitSphereOutwardNormalExt bealeSurfaceTension` is at least $2$. -/
theorem inner_capillaryTractionJump_unitSphere_bealeSurfaceTension
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier unitSphereDomain) :
    2 ≤ ⟪capillaryTractionJump unitSphereOutwardNormalExt bealeSurfaceTension x,
      domainOutwardUnitNormal unitSphereDomain x⟫_ℝ := by
  have hx_fr := hx
  rw [frontier_unitSphereDomain, mem_ofPred_eq, unitSphereLevelSet_def] at hx
  have hnorm_sq : ‖x‖ ^ 2 = 1 := sub_eq_zero.mp hx
  have hnorm : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have hν_norm : ‖unitSphereOutwardNormalExt x‖ = 1 := by
    rw [unitSphereOutwardNormalExt_eq_frontier hx_fr,
      domainOutwardUnitNormal_unitSphereDomain hx_fr, hnorm]
  have hgrad_perp :
      ⟪surfaceGradAlongNormal unitSphereOutwardNormalExt bealeSurfaceTension x, x⟫_ℝ = 0 := by
    have h0 := inner_surfaceGradAlongNormal_normal bealeSurfaceTension hν_norm
    rwa [unitSphereOutwardNormalExt_eq_frontier hx_fr,
      domainOutwardUnitNormal_unitSphereDomain hx_fr] at h0
  rw [capillaryTractionJump_unitSphere_radial bealeSurfaceTension hx_fr,
    domainOutwardUnitNormal_unitSphereDomain hx_fr, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hnorm_sq, mul_one, hgrad_perp, sub_zero, conj_trivial]
  have hγ : 1 ≤ bealeSurfaceTension x := by
    rw [bealeSurfaceTension_def]
    linarith [sq_nonneg (x.ofLp 0)]
  linarith

/-- **Two-viscosity capillary interface boundary integral equation (Eq. (20))**: for a bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$, viscosities
$\mu_0, \mu_1 > 0$, viscosity ratio $\lambda = \mu_1 / \mu_0$, interior Stokes flow $(u^-, p^-)$
with viscosity $\mu_1$, decaying exterior Stokes flow $(u^+, p^+)$ with viscosity $\mu_0$,
continuous interfacial velocity $u^+ = u^-$ on $\partial\Omega$, a $C^1$ local unit-normal
extension $\nu_{\mathrm{ext}}$ on an open neighborhood $U_{\mathrm{bdry}} \supseteq \partial\Omega$
agreeing with `domainOutwardUnitNormal Ω` on $\partial\Omega$, and capillary traction jump
$f^+ - f^- = [f] = 2\gamma H \mathbf{n} - \nabla_S\gamma$ on $\partial\Omega$:
$$(\lambda + 1)\,u^-(\mathbf{x}_0)
  = -\frac{2}{\mu_0}\,\mathcal{S}_\Omega[2\gamma H\mathbf{n} - \nabla_S\gamma](\mathbf{x}_0)
    + 2(\lambda - 1)\,\mathcal{D}_\Omega[u^-](\mathbf{x}_0)$$
at every interface point $\mathbf{x}_0 \in \partial\Omega$. -/
theorem twoViscosityCapillaryBIE_frontier
    {Ω U_neg U_pos U_bdry : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hU_neg : IsOpen U_neg) (hU_neg_sub : closure Ω ⊆ U_neg)
    (hU_pos : IsOpen U_pos) (hU_pos_sub : Ωᶜ ⊆ U_pos)
    {νExt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (_hU_bdry : IsOpen U_bdry) (_hfrontier_sub : frontier Ω ⊆ U_bdry)
    (_hνExt_diff : ContDiffOn ℝ 1 νExt U_bdry)
    (_hνExt_eq : ∀ x ∈ frontier Ω, νExt x = domainOutwardUnitNormal Ω x)
    {u_neg u_pos : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p_neg p_pos : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_neg : IsHomogeneousStokesOn U_neg μ₁ u_neg p_neg) (hp_neg : ContDiffOn ℝ 1 p_neg U_neg)
    (hu_pos : IsHomogeneousStokesOn U_pos μ₀ u_pos p_pos) (hp_pos : ContDiffOn ℝ 1 p_pos U_pos)
    (hdecay : ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      ‖u_pos x‖ ≤ C / ‖x‖ ∧
        ∀ i k : Fin 3, |newtonianCauchyStress μ₀ u_pos p_pos x i k| ≤ C / ‖x‖ ^ 2)
    (hvel_cont : ∀ x ∈ frontier Ω, u_pos x = u_neg x)
    {γ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcapillary : ∀ x ∈ frontier Ω,
      newtonianCauchyTraction μ₀ u_pos p_pos (domainOutwardUnitNormal Ω) x -
        newtonianCauchyTraction μ₁ u_neg p_neg (domainOutwardUnitNormal Ω) x =
        capillaryTractionJump νExt γ x)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    let lam : ℝ := μ₁ / μ₀
    (lam + 1) • u_neg x₀ =
      -(2 / μ₀) • stokesSingleLayerPotential Ω (capillaryTractionJump νExt γ) x₀ +
      (2 * (lam - 1)) • stokesDoubleLayerPotential Ω u_neg x₀ := by
  intro lam
  have hbie := hΩ.twoFluidInterface_integral_eq hμ₀ hμ₁ hU_neg hU_neg_sub hU_pos hU_pos_sub
    hu_neg hp_neg hu_pos hp_pos hdecay hvel_cont hx₀
  have hS_eq : stokesSingleLayerPotential Ω
      (newtonianCauchyTraction μ₀ u_pos p_pos (domainOutwardUnitNormal Ω) -
        newtonianCauchyTraction μ₁ u_neg p_neg (domainOutwardUnitNormal Ω)) x₀ =
      stokesSingleLayerPotential Ω (capillaryTractionJump νExt γ) x₀ := by
    ext i
    simp only [stokesSingleLayerPotential_ofLp_apply]
    congr 1
    rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    simp [hcapillary x hx]
  simpa only [hS_eq] using hbie

/-- **Subtracted form of the two-viscosity capillary interface BIE on $\partial\Omega$**:
rewriting $2\,\mathcal{D}_\Omega[u^-](\mathbf{x}_0) =
2\,\mathcal{D}^{\mathrm{sub}}_\Omega[u^-](\mathbf{x}_0) + u^-(\mathbf{x}_0)$ via Eq. (4) rearranges
Eq. (20) into the desingularized equation
$$2\,u^-(\mathbf{x}_0)
  = -\frac{2}{\mu_0}\,\mathcal{S}_\Omega[2\gamma H\mathbf{n} - \nabla_S\gamma](\mathbf{x}_0)
    + 2(\lambda - 1)\,\mathcal{D}^{\mathrm{sub}}_\Omega[u^-](\mathbf{x}_0),$$
ready for $O(\delta^5)$ regularization via `regDoubleLayerSubtracted stokesSurfaceSmoothingNew`. -/
theorem twoViscosityCapillaryBIE_subtracted_frontier
    {Ω U_neg U_pos U_bdry : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hU_neg : IsOpen U_neg) (hU_neg_sub : closure Ω ⊆ U_neg)
    (hU_pos : IsOpen U_pos) (hU_pos_sub : Ωᶜ ⊆ U_pos)
    {νExt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (_hU_bdry : IsOpen U_bdry) (_hfrontier_sub : frontier Ω ⊆ U_bdry)
    (_hνExt_diff : ContDiffOn ℝ 1 νExt U_bdry)
    (_hνExt_eq : ∀ x ∈ frontier Ω, νExt x = domainOutwardUnitNormal Ω x)
    {u_neg u_pos : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p_neg p_pos : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_neg : IsHomogeneousStokesOn U_neg μ₁ u_neg p_neg) (hp_neg : ContDiffOn ℝ 1 p_neg U_neg)
    (hu_pos : IsHomogeneousStokesOn U_pos μ₀ u_pos p_pos) (hp_pos : ContDiffOn ℝ 1 p_pos U_pos)
    (hdecay : ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      ‖u_pos x‖ ≤ C / ‖x‖ ∧
        ∀ i k : Fin 3, |newtonianCauchyStress μ₀ u_pos p_pos x i k| ≤ C / ‖x‖ ^ 2)
    (hvel_cont : ∀ x ∈ frontier Ω, u_pos x = u_neg x)
    {γ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcapillary : ∀ x ∈ frontier Ω,
      newtonianCauchyTraction μ₀ u_pos p_pos (domainOutwardUnitNormal Ω) x -
        newtonianCauchyTraction μ₁ u_neg p_neg (domainOutwardUnitNormal Ω) x =
        capillaryTractionJump νExt γ x)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    let lam : ℝ := μ₁ / μ₀
    (2 : ℝ) • u_neg x₀ =
      -(2 / μ₀) • stokesSingleLayerPotential Ω (capillaryTractionJump νExt γ) x₀ +
      (2 * (lam - 1)) • (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
        ∫ x, ∑ j : Fin 3,
          ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ *
            (u_neg x - u_neg x₀).ofLp j ∂(euclideanSurfaceMeasure Ω)) := by
  intro lam
  have hbie := twoViscosityCapillaryBIE_frontier hΩ hμ₀ hμ₁ hU_neg hU_neg_sub hU_pos hU_pos_sub
    _hU_bdry _hfrontier_sub _hνExt_diff _hνExt_eq hu_neg hp_neg hu_pos hp_pos hdecay hvel_cont
    hcapillary hx₀
  have hu_cont : ContinuousOn u_neg (frontier Ω) :=
    (isHomogeneousStokesOn_iff.mp hu_neg).contDiffOn_vel.continuousOn.mono
      (frontier_subset_closure.trans hU_neg_sub)
  have hsub := subtractedDoubleLayer_eq_exactDoubleLayer_frontier hΩ hu_cont hx₀
  ext i
  have hi_bie := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) hbie
  have hi_sub := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) hsub
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi_bie hi_sub ⊢
  rw [hi_sub] at hi_bie
  dsimp [lam] at hi_bie ⊢
  linarith

/-- **Specialization of Eq. (20) to the Section 4.2 numerical test parameters**:
$\mu_0 = 1$, $\mu_1 = 2$ ($\lambda = 2$), and $\gamma(\mathbf{x}) = 1 + x_1^2$:
$$3\,u^-(\mathbf{x}_0)
  = -2\,\mathcal{S}_\Omega[2(1 + x_1^2) H \mathbf{n} - \nabla_S(1 + x_1^2)](\mathbf{x}_0)
    + 2\,\mathcal{D}_\Omega[u^-](\mathbf{x}_0).$$ -/
theorem twoViscosityCapillaryBIE_bealeParams
    {Ω U_neg U_pos U_bdry : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hU_neg : IsOpen U_neg) (hU_neg_sub : closure Ω ⊆ U_neg)
    (hU_pos : IsOpen U_pos) (hU_pos_sub : Ωᶜ ⊆ U_pos)
    {νExt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (_hU_bdry : IsOpen U_bdry) (_hfrontier_sub : frontier Ω ⊆ U_bdry)
    (_hνExt_diff : ContDiffOn ℝ 1 νExt U_bdry)
    (_hνExt_eq : ∀ x ∈ frontier Ω, νExt x = domainOutwardUnitNormal Ω x)
    {u_neg u_pos : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p_neg p_pos : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_neg : IsHomogeneousStokesOn U_neg bealeInterfaceViscInt u_neg p_neg)
    (hp_neg : ContDiffOn ℝ 1 p_neg U_neg)
    (hu_pos : IsHomogeneousStokesOn U_pos bealeInterfaceViscExt u_pos p_pos)
    (hp_pos : ContDiffOn ℝ 1 p_pos U_pos)
    (hdecay : ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      ‖u_pos x‖ ≤ C / ‖x‖ ∧
        ∀ i k : Fin 3,
          |newtonianCauchyStress bealeInterfaceViscExt u_pos p_pos x i k| ≤ C / ‖x‖ ^ 2)
    (hvel_cont : ∀ x ∈ frontier Ω, u_pos x = u_neg x)
    (hcapillary : ∀ x ∈ frontier Ω,
      newtonianCauchyTraction bealeInterfaceViscExt u_pos p_pos (domainOutwardUnitNormal Ω) x -
        newtonianCauchyTraction bealeInterfaceViscInt u_neg p_neg (domainOutwardUnitNormal Ω) x =
        capillaryTractionJump νExt bealeSurfaceTension x)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    (3 : ℝ) • u_neg x₀ =
      (-2 : ℝ) • stokesSingleLayerPotential Ω
        (capillaryTractionJump νExt bealeSurfaceTension) x₀ +
      (2 : ℝ) • stokesDoubleLayerPotential Ω u_neg x₀ := by
  have h := twoViscosityCapillaryBIE_frontier hΩ
    (by norm_num [bealeInterfaceViscExt] : 0 < bealeInterfaceViscExt)
    (by norm_num [bealeInterfaceViscInt] : 0 < bealeInterfaceViscInt)
    hU_neg hU_neg_sub hU_pos hU_pos_sub _hU_bdry _hfrontier_sub _hνExt_diff _hνExt_eq
    hu_neg hp_neg hu_pos hp_pos hdecay hvel_cont hcapillary hx₀
  dsimp only at h
  norm_num [bealeInterfaceViscExt, bealeInterfaceViscInt] at h
  simpa only [neg_smul] using h

/-- Successive approximation (Picard iteration) $\mathbf{u}^N$ for Eq. (20) (Eq. (21))
starting from $\mathbf{u}^0 = \mathbf{0}$:
$$(\lambda + 1)\,\mathbf{u}^N(\mathbf{x}_0)
  = -\frac{2}{\mu_0}\,\mathcal{S}_\Omega[f_{\mathrm{jump}}](\mathbf{x}_0)
    + 2(\lambda - 1)\,\mathcal{D}_\Omega[\mathbf{u}^{N-1}](\mathbf{x}_0).$$ -/
def twoViscositySuccessiveIterate
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ₀ μ₁ : ℝ)
    (fJump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0, _ => 0
  | N + 1, x₀ =>
      let lam := μ₁ / μ₀
      (lam + 1)⁻¹ •
        (-(2 / μ₀) • stokesSingleLayerPotential Ω fJump x₀ +
          (2 * (lam - 1)) • stokesDoubleLayerPotential Ω
            (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump N) x₀)

/-- Every Picard iterate `twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump N` is continuous on
$\partial\Omega$ whenever $\Omega$ is a bounded $C^{2,0}$ domain and $f_{\mathrm{jump}}$ is
continuous on $\partial\Omega$. -/
theorem continuousOn_twoViscositySuccessiveIterate
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (μ₀ μ₁ : ℝ)
    {fJump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn fJump (frontier Ω)) (N : ℕ) :
    ContinuousOn (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump N) (frontier Ω) := by
  induction N with
  | zero =>
      exact continuousOn_const
  | succ N ih =>
      dsimp only [twoViscositySuccessiveIterate]
      exact (((continuousOn_stokesSingleLayerPotential_frontier hΩ hf).const_smul
        (-(2 / μ₀))).add
        ((continuousOn_stokesDoubleLayerPotential_frontier hΩ ih).const_smul
          (2 * (μ₁ / μ₀ - 1)))).const_smul (μ₁ / μ₀ + 1)⁻¹

/-- **Exact Picard difference identity for `twoViscositySuccessiveIterate` (Eq. (21))**:
for any bounded $C^{2,0}$ domain $\Omega$, continuous jump density $f_{\mathrm{jump}}$ on
$\partial\Omega$, and $N \in \mathbb{N}$, the inhomogeneous single-layer term cancels between
steps $N + 2$ and $N + 1$, giving
$$\mathbf{u}^{N+2}(\mathbf{x}_0) - \mathbf{u}^{N+1}(\mathbf{x}_0)
  = \frac{2(\lambda - 1)}{\lambda + 1}\,
    \mathcal{D}_\Omega[\mathbf{u}^{N+1} - \mathbf{u}^N](\mathbf{x}_0).$$ -/
theorem twoViscositySuccessiveIterate_sub_succ
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (μ₀ μ₁ : ℝ)
    {fJump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn fJump (frontier Ω)) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump (N + 2) x₀ -
      twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump (N + 1) x₀ =
      ((2 * (μ₁ / μ₀ - 1)) / (μ₁ / μ₀ + 1)) •
        stokesDoubleLayerPotential Ω
          (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump (N + 1) -
            twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump N) x₀ := by
  have hc1 := continuousOn_twoViscositySuccessiveIterate hΩ μ₀ μ₁ hf (N + 1)
  have hc0 := continuousOn_twoViscositySuccessiveIterate hΩ μ₀ μ₁ hf N
  have hsub := stokesDoubleLayerPotential_sub_continuousOn hΩ hc1 hc0 x₀
  change (μ₁ / μ₀ + 1)⁻¹ • (-(2 / μ₀) • stokesSingleLayerPotential Ω fJump x₀ +
      (2 * (μ₁ / μ₀ - 1)) • stokesDoubleLayerPotential Ω
        (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump (N + 1)) x₀) -
    (μ₁ / μ₀ + 1)⁻¹ • (-(2 / μ₀) • stokesSingleLayerPotential Ω fJump x₀ +
      (2 * (μ₁ / μ₀ - 1)) • stokesDoubleLayerPotential Ω
        (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump N) x₀) = _
  rw [hsub]
  simp only [smul_add, smul_sub, smul_smul]
  have hcoeff :
      (μ₁ / μ₀ + 1)⁻¹ * (2 * (μ₁ / μ₀ - 1)) = (2 * (μ₁ / μ₀ - 1)) / (μ₁ / μ₀ + 1) := by
    ring
  rw [hcoeff]
  abel

/-- Iteration error $e^{N+1} = \max_{1 \le k \le n} \|\mathbf{u}^{N+1}(\mathbf{x}_k) -
\mathbf{u}^N(\mathbf{x}_k)\|$ (with $0$-based step index `N`, matching $e^N$ in
Eq. (22) for 1-based step $N \ge 1$). -/
def twoViscosityIterationError {n : ℕ} [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (uSeq : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (N : ℕ) : ℝ :=
  discreteMaxErrorNorm pts fun x ↦ ‖uSeq (N + 1) x - uSeq N x‖

/-- **Geometric decay of successive-approximation iteration error (Eq. (22))**: for any bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$, viscosities $\mu_0, \mu_1 > 0$ ($\lambda =
\mu_1 / \mu_0$), and continuous boundary jump density $f_{\mathrm{jump}}$ on $\partial\Omega$,
if the double-layer operator satisfies the boundary $L^\infty$ bound
$\|\mathcal{D}_\Omega[v](x_0)\| \le M_D \sup_{\partial\Omega} \|v\|$ and
$\|\mathbf{u}^1(x)\| \le M_0$ on $\partial\Omega$, then for every $N \in \mathbb{N}$:
1. Pointwise along $\partial\Omega$:
   $\|\mathbf{u}^{N+1}(x_0) - \mathbf{u}^N(x_0)\| \le q^N M_0$ with
   $q = \frac{2|\lambda - 1|}{\lambda + 1} M_D$;
2. For any boundary evaluation grid `pts : Fin n → ∂Ω`, the iteration error Eq. (22) satisfies
   `twoViscosityIterationError pts (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump) N ≤ q ^ N * M₀`. -/
theorem twoViscositySuccessiveIterate_geometric_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    {fJump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn fJump (frontier Ω))
    {M_D M₀ : ℝ} (hM_D : 0 ≤ M_D) (hM₀ : 0 ≤ M₀)
    (hD_bd : ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn v (frontier Ω) → ∀ C ≥ 0, (∀ x ∈ frontier Ω, ‖v x‖ ≤ C) →
        ∀ x₀ ∈ frontier Ω, ‖stokesDoubleLayerPotential Ω v x₀‖ ≤ M_D * C)
    (hinit : ∀ x ∈ frontier Ω, ‖twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump 1 x‖ ≤ M₀)
    {n : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (hpts : ∀ k : Fin n, pts k ∈ frontier Ω) (N : ℕ) :
    let q : ℝ := (2 * |μ₁ / μ₀ - 1| / (μ₁ / μ₀ + 1)) * M_D
    (∀ x₀ ∈ frontier Ω,
      ‖twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump (N + 1) x₀ -
        twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump N x₀‖ ≤ q ^ N * M₀) ∧
    twoViscosityIterationError pts
      (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump) N ≤ q ^ N * M₀ := by
  intro q
  have hlam_pos : 0 < μ₁ / μ₀ := div_pos hμ₁ hμ₀
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    positivity
  have hpt : ∀ m : ℕ, ∀ x₀ ∈ frontier Ω,
      ‖twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump (m + 1) x₀ -
        twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump m x₀‖ ≤ q ^ m * M₀ := by
    intro m
    induction m with
    | zero =>
        intro x₀ hx₀
        simpa [twoViscositySuccessiveIterate] using hinit x₀ hx₀
    | succ m ih =>
        intro x₀ hx₀
        rw [twoViscositySuccessiveIterate_sub_succ hΩ μ₀ μ₁ hf m x₀, norm_smul, Real.norm_eq_abs]
        have hc1 := continuousOn_twoViscositySuccessiveIterate hΩ μ₀ μ₁ hf (m + 1)
        have hc0 := continuousOn_twoViscositySuccessiveIterate hΩ μ₀ μ₁ hf m
        have hD := hD_bd _ (hc1.sub hc0) (q ^ m * M₀) (by positivity) ih x₀ hx₀
        have habs_coeff : |2 * (μ₁ / μ₀ - 1) / (μ₁ / μ₀ + 1)| =
            2 * |μ₁ / μ₀ - 1| / (μ₁ / μ₀ + 1) := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by linarith : 0 < μ₁ / μ₀ + 1)]
        calc |2 * (μ₁ / μ₀ - 1) / (μ₁ / μ₀ + 1)| *
              ‖stokesDoubleLayerPotential Ω
                (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump (m + 1) -
                  twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump m) x₀‖
            ≤ (2 * |μ₁ / μ₀ - 1| / (μ₁ / μ₀ + 1)) * (M_D * (q ^ m * M₀)) := by
              rw [habs_coeff]
              exact mul_le_mul_of_nonneg_left hD (by positivity)
          _ = q ^ (m + 1) * M₀ := by dsimp only [q]; rw [pow_succ']; ring
  refine ⟨hpt N, ?_⟩
  dsimp only [twoViscosityIterationError, discreteMaxErrorNorm]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hpt N (pts k) (hpts k)

/-- **Unconditional convex-domain contraction bound for `twoViscositySuccessiveIterate`
(Eq. (22))**: on any bounded $C^{2,0}$ convex domain
$\Omega \subset \mathbb{R}^3$ (such as `unitSphereDomain` or `standardEllipsoidDomain`),
no operator-norm hypothesis is required: `norm_stokesDoubleLayerPotential_le_of_convex`
unconditionally supplies $M_D = 3 / 2$, giving geometric decay with factor
$q = \frac{3|\lambda - 1|}{\lambda + 1}$ (strictly $< 1$ whenever
$\frac{1}{2}\mu_0 < \mu_1 < 2\mu_0$). -/
theorem twoViscositySuccessiveIterate_convex_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hconv : Convex ℝ Ω) {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    {fJump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn fJump (frontier Ω))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hinit : ∀ x ∈ frontier Ω, ‖twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump 1 x‖ ≤ M₀)
    {n : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (hpts : ∀ k : Fin n, pts k ∈ frontier Ω) (N : ℕ) :
    let q : ℝ := 3 * |μ₁ / μ₀ - 1| / (μ₁ / μ₀ + 1)
    (∀ x₀ ∈ frontier Ω,
      ‖twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump (N + 1) x₀ -
        twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump N x₀‖ ≤ q ^ N * M₀) ∧
    twoViscosityIterationError pts
      (twoViscositySuccessiveIterate Ω μ₀ μ₁ fJump) N ≤ q ^ N * M₀ := by
  have h := twoViscositySuccessiveIterate_geometric_bound hΩ hμ₀ hμ₁ hf
    (M_D := 3 / 2) (by norm_num) hM₀
    (fun v hv C hC hv_bd x₀ hx₀ ↦
      norm_stokesDoubleLayerPotential_le_of_convex hΩ hconv hv hC hv_bd hx₀)
    hinit pts hpts N
  simpa only [show (2 * |μ₁ / μ₀ - 1| / (μ₁ / μ₀ + 1)) * (3 / 2 : ℝ) =
    3 * |μ₁ / μ₀ - 1| / (μ₁ / μ₀ + 1) by ring] using h

/-- Unconditional convex-domain Picard iteration bound specialized to `unitSphereDomain`. -/
theorem twoViscositySuccessiveIterate_unitSphere_bound
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    {fJump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn fJump (frontier unitSphereDomain))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hinit : ∀ x ∈ frontier unitSphereDomain,
      ‖twoViscositySuccessiveIterate unitSphereDomain μ₀ μ₁ fJump 1 x‖ ≤ M₀)
    {n : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (hpts : ∀ k : Fin n, pts k ∈ frontier unitSphereDomain) (N : ℕ) :
    let q : ℝ := 3 * |μ₁ / μ₀ - 1| / (μ₁ / μ₀ + 1)
    twoViscosityIterationError pts
      (twoViscositySuccessiveIterate unitSphereDomain μ₀ μ₁ fJump) N ≤ q ^ N * M₀ :=
  (twoViscositySuccessiveIterate_convex_bound
    (isBoundedCkHolderDomain_unitSphereDomain 2 (by norm_num))
    convex_unitSphereDomain hμ₀ hμ₁ hf hM₀ hinit pts hpts N).2

/-- Unconditional convex-domain Picard iteration bound specialized to `standardEllipsoidDomain`. -/
theorem twoViscositySuccessiveIterate_standardEllipsoid_bound
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    {fJump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn fJump (frontier standardEllipsoidDomain))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hinit : ∀ x ∈ frontier standardEllipsoidDomain,
      ‖twoViscositySuccessiveIterate standardEllipsoidDomain μ₀ μ₁ fJump 1 x‖ ≤ M₀)
    {n : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (hpts : ∀ k : Fin n, pts k ∈ frontier standardEllipsoidDomain) (N : ℕ) :
    let q : ℝ := 3 * |μ₁ / μ₀ - 1| / (μ₁ / μ₀ + 1)
    twoViscosityIterationError pts
      (twoViscositySuccessiveIterate standardEllipsoidDomain μ₀ μ₁ fJump) N ≤ q ^ N * M₀ :=
  (twoViscositySuccessiveIterate_convex_bound
    (isBoundedCkHolderDomain_standardEllipsoidDomain 2 (by norm_num))
    convex_standardEllipsoidDomain hμ₀ hμ₁ hf hM₀ hinit pts hpts N).2

/-- Grid-refinement difference $e_h(\mathbf{x}) = \mathbf{u}_h(\mathbf{x}) -
\mathbf{u}_{h/2}(\mathbf{x})$ (Eq. (23)). -/
def gridRefinementDiff
    (uH uHalf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  uH x - uHalf x

/-- **Grid-refinement error bound of convergence order $p$ (Eq. (23))**:
if $\|\mathbf{u}_h(\mathbf{x}) - \mathbf{u}(\mathbf{x})\| \le C h^p$ and
$\|\mathbf{u}_{h/2}(\mathbf{x}) - \mathbf{u}(\mathbf{x})\| \le C (h/2)^p$ with $h \ge 0$,
then $\|e_h(\mathbf{x})\| \le (1 + 2^{-p}) C h^p$ (in particular $O(h^5)$ for $p = 5$). -/
theorem gridRefinementError_bound_of_order
    {uH uHalf uExact : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {C h p : ℝ} (hh : 0 ≤ h)
    (hh_err : ‖uH x - uExact x‖ ≤ C * h ^ p)
    (hhalf_err : ‖uHalf x - uExact x‖ ≤ C * (h / 2) ^ p) :
    ‖gridRefinementDiff uH uHalf x‖ ≤ (1 + (2 : ℝ)⁻¹ ^ p) * C * h ^ p := by
  dsimp only [gridRefinementDiff]
  have htri : ‖uH x - uHalf x‖ ≤ ‖uH x - uExact x‖ + ‖uHalf x - uExact x‖ := by
    rw [norm_sub_rev (uHalf x) (uExact x)]
    exact norm_sub_le_norm_sub_add_norm_sub (uH x) (uExact x) (uHalf x)
  have hdiv : (h / 2) ^ p = (2 : ℝ)⁻¹ ^ p * h ^ p := by
    rw [div_eq_mul_inv, mul_comm h, Real.mul_rpow (by positivity) hh]
  calc ‖uH x - uHalf x‖
      ≤ ‖uH x - uExact x‖ + ‖uHalf x - uExact x‖ := htri
    _ ≤ C * h ^ p + C * (h / 2) ^ p := add_le_add hh_err hhalf_err
    _ = (1 + (2 : ℝ)⁻¹ ^ p) * C * h ^ p := by rw [hdiv]; ring

/-- Discrete $\max$-norm grid-refinement error bound for Table 2 (Eq. (23)). -/
theorem discreteMaxErrorNorm_gridRefinementDiff_le
    {n : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    {uH uHalf uExact : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {C h p : ℝ} (hh : 0 ≤ h)
    (hh_err : ∀ k : Fin n, ‖uH (pts k) - uExact (pts k)‖ ≤ C * h ^ p)
    (hhalf_err : ∀ k : Fin n, ‖uHalf (pts k) - uExact (pts k)‖ ≤ C * (h / 2) ^ p) :
    discreteMaxErrorNorm pts (fun x ↦ ‖gridRefinementDiff uH uHalf x‖) ≤
      (1 + (2 : ℝ)⁻¹ ^ p) * C * h ^ p := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact gridRefinementError_bound_of_order hh (hh_err k) (hhalf_err k)

/-- Discrete $L_2$-norm grid-refinement error bound for Table 2 (Eq. (23)). -/
theorem discreteL2ErrorNorm_gridRefinementDiff_le
    {n : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    {uH uHalf uExact : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {C h p : ℝ} (hh : 0 ≤ h)
    (hh_err : ∀ k : Fin n, ‖uH (pts k) - uExact (pts k)‖ ≤ C * h ^ p)
    (hhalf_err : ∀ k : Fin n, ‖uHalf (pts k) - uExact (pts k)‖ ≤ C * (h / 2) ^ p) :
    discreteL2ErrorNorm pts (fun x ↦ ‖gridRefinementDiff uH uHalf x‖) ≤
      (1 + (2 : ℝ)⁻¹ ^ p) * C * h ^ p :=
  (discreteL2ErrorNorm_le_discreteMaxErrorNorm pts _).trans
    (discreteMaxErrorNorm_gridRefinementDiff_le pts hh hh_err hhalf_err)

end Papers.arxiv_2108_13330
end
