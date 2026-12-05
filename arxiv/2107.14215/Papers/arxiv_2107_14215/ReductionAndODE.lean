module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Pan Shi, Julian Adamek,
   Martin Kunz, Peter Wittwer, "A new nonlinear instability for scalar fields", arXiv:2107.14215
   (v2), https://arxiv.org/abs/2107.14215, DOI: https://doi.org/10.1103/PhysRevD.105.L021304.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14215.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Spherical Symmetry Reduction, Separable Ansatz, and Curvature ODE First Integrals

This module proves the partial differential equation (PDE) symmetries, spherical reduction,
separable quadratic ansatz, Newtonian potential conservation laws, and quadrature identities from
Section "Mathematical results" (``, `Blowup-PRL/main.tex:239-288`) of
*A new non-linear instability for scalar fields* (`arXiv:2107.14215v2`).

## Main declarations

* `Papers.arxiv_2107_14215.secondTimeDeriv_eq_zero_at_critical_point`,
  `Papers.arxiv_2107_14215.spatialGradient_eq_zero_of_initial_critical_point`,
  `Papers.arxiv_2107_14215.eq_zero_at_stationary_critical_point`, and
  `Papers.arxiv_2107_14215.eq_zero_at_initial_critical_point`: at any spatial critical point
  $x_* \in V$ where $\vec{\nabla}_x \Pi(\tau, x_*) = 0$, a solution of `` on
  $U \times V$ satisfies $\partial_\tau^2 \Pi(\tau, x_*) = 0$; moreover, for any $C^3$ solution on
  an open convex time interval $U$ and open neighborhood $V \ni x_*$, vanishing of both
  $\vec{\nabla}_x \Pi(\tau_0, x_*)$ and $\vec{\nabla}_x (\partial_\tau \Pi)(\tau_0, x_*)$ at
  $\tau_0 \in U$ forces $x_*$ to remain a spatial critical point on all of $U$ via Gr\"onwall's
  inequality (`Blowup-PRL/main.tex:251-252, 306`, Footnote 2).
* `Papers.arxiv_2107_14215.spatialGradient_sphericallySymmetricField_center` and
  `Papers.arxiv_2107_14215.norm_spatialGradient_sq_sphericallySymmetricField`: a spherically
  symmetric profile with $\partial_r \pi(\tau, 0) = 0$ preserves $\vec{\nabla}_x \Pi(\tau, x_*) = 0$
  and satisfies $\|\vec{\nabla}_x \Pi(\tau, x)\|^2 = (\partial_r \pi(\tau, \|x - x_*\|))^2$
  (`Blowup-PRL/main.tex:251-255`).
* `Papers.arxiv_2107_14215.satisfiesQuadraticGradientPDEOn_sphericallySymmetricField_iff` and
  `Papers.arxiv_2107_14215.satisfiesQuadraticGradientPDE_sphericallySymmetricField_iff`:
  equivalence between the $(d+1)$-dimensional PDE `` and the $(1+1)$-dimensional
  radial PDE `` under spherical symmetry (`Blowup-PRL/main.tex:245-255`).
* `Papers.arxiv_2107_14215.satisfiesRadialQuadraticPDEOn_neg_iff`,
  `Papers.arxiv_2107_14215.satisfiesRadialQuadraticPDEOn_rescale_iff`, and global counterparts:
  sign-reversal symmetry $(\alpha, \pi) \mapsto (-\alpha, -\pi)$ exchanging local minima and local
  maxima, and unit rescaling $\hat{\pi} = \alpha \pi$ reducing $\alpha \ne 0$ to $\alpha = 1$
  (`Blowup-PRL/main.tex:256-262`).
* `Papers.arxiv_2107_14215.quadraticRadialAnsatz_satisfiesRadialQuadraticPDEOn_iff` and
  `Papers.arxiv_2107_14215.quadraticRadialAnsatz_satisfiesRadialQuadraticPDE_iff`: separation of
  variables showing $\pi_s(\tau, r) = \kappa(\tau) r^2$ (``) solves
  $\partial_\tau^2 \pi_s = (\partial_r \pi_s)^2$ if and only if $\kappa''(\tau) = 4 \kappa(\tau)^2$
  (``, `Blowup-PRL/main.tex:263-275`).
* `Papers.arxiv_2107_14215.deriv_curvaturePotential`,
  `Papers.arxiv_2107_14215.deriv_curvatureMechanicalEnergy_eq_zero`, and
  `Papers.arxiv_2107_14215.curvature_first_integral`: the Newtonian force relation
  $V'(x) = -F(x) = -4 x^2$, differential energy identity
  $\frac{1}{2} \frac{d}{d\tau}(\kappa'(\tau)^2) = \frac{4}{3} \frac{d}{d\tau}(\kappa(\tau)^3)$,
  and conserved first integral $\kappa'(\tau)^2 = \kappa'(0)^2 + \frac{8}{3} \kappa(\tau)^3 -
  \frac{8}{3} \kappa(0)^3$ (`Blowup-PRL/main.tex:276-283`).
* `Papers.arxiv_2107_14215.curvature_deriv_pos_and_strictMono` and
  `Papers.arxiv_2107_14215.curvature_quadrature_eq`: strict monotonicity of $\kappa(\tau)$ for
  positive initial data and the quadrature formula
  $\int_{\kappa(0)}^{\kappa(\tau)} \frac{d\kappa}{\sqrt{C + \frac{8}{3} \kappa^3}} = \tau$
  (`Blowup-PRL/main.tex:276-288`).

## Source correspondence

* Section "Mathematical results" (``, `Blowup-PRL/main.tex:239-288`):
  * Critical point persistence & spherical symmetry (``, ``,
    `Blowup-PRL/main.tex:245-255`, Footnote 2) -> `secondTimeDeriv_eq_zero_at_critical_point`,
    `spatialGradient_eq_zero_of_initial_critical_point`,
    `eq_zero_at_stationary_critical_point`, `eq_zero_at_initial_critical_point`,
    `spatialGradient_sphericallySymmetricField_center`,
    `norm_spatialGradient_sq_sphericallySymmetricField`,
    `satisfiesQuadraticGradientPDEOn_sphericallySymmetricField_iff`,
    `satisfiesQuadraticGradientPDE_sphericallySymmetricField_iff`
  * Sign symmetry & rescaling (`Blowup-PRL/main.tex:256-262`) ->
    `satisfiesRadialQuadraticPDEOn_neg_iff`, `satisfiesRadialQuadraticPDEOn_rescale_iff`,
    `satisfiesRadialQuadraticPDE_neg_iff`, `satisfiesRadialQuadraticPDE_rescale_iff`
  * Quadratic ansatz & curvature ODE (``, ``,
    `Blowup-PRL/main.tex:263-275`) -> `radialDeriv_quadraticRadialAnsatz`,
    `secondRadialDeriv_quadraticRadialAnsatz`,
    `quadraticRadialAnsatz_satisfiesRadialQuadraticPDEOn_iff`,
    `quadraticRadialAnsatz_satisfiesRadialQuadraticPDE_iff`
  * First integral & quadrature (`Blowup-PRL/main.tex:276-288`) -> `deriv_curvaturePotential`,
    `deriv_curvatureMechanicalEnergy_eq_zero`, `curvature_first_integral`,
    `curvature_deriv_pos_and_strictMono`, `curvature_quadrature_eq`
-/

public section

namespace Papers.arxiv_2107_14215

open MeasureTheory Set Filter
open scoped ContDiff Real InnerProductSpace Topology

/-! ### Critical Point Stationarity and Spherical Symmetry Reduction -/

/-- At any spatial critical point $x_* \in V$ where $\vec{\nabla}_x \Pi(\tau, x_*) = 0$, a solution
of `` on $U \times V$ satisfies $\partial_\tau^2 \Pi(\tau, x_*) = 0$
(`Blowup-PRL/main.tex:251-252`). -/
theorem secondTimeDeriv_eq_zero_at_critical_point {d : ℕ} {α : ℝ}
    {Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set ℝ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hPDE : SatisfiesQuadraticGradientPDEOn α Pi U V)
    {τ : ℝ} (hτ : τ ∈ U) {xStar : EuclideanSpace ℝ (Fin d)} (hxV : xStar ∈ V)
    (hcrit : spatialGradient Pi τ xStar = 0) :
    secondTimeDeriv Pi τ xStar = 0 := by
  rw [satisfiesQuadraticGradientPDEOn_iff] at hPDE
  rw [hPDE τ hτ xStar hxV, hcrit, norm_zero]
  ring

/-- If $x_* \in V$ remains a spatial critical point throughout an open convex time interval
$U$ and $\Pi(\tau_0, x_*) = \partial_\tau \Pi(\tau_0, x_*) = 0$ at an initial time $\tau_0 \in U$,
then $\Pi(\tau, x_*) = 0$ for all $\tau \in U$ (`Blowup-PRL/main.tex:251-252, 306`, Footnote 2). -/
theorem eq_zero_at_stationary_critical_point {d : ℕ} {α : ℝ}
    {Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set ℝ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hPDE : SatisfiesQuadraticGradientPDEOn α Pi U V)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxV : xStar ∈ V)
    (hdiff1 : DifferentiableOn ℝ (fun t : ℝ ↦ Pi (t, xStar)) U)
    (hdiff2 : DifferentiableOn ℝ (fun t : ℝ ↦ deriv (fun s : ℝ ↦ Pi (s, xStar)) t) U)
    (hcrit : ∀ τ ∈ U, spatialGradient Pi τ xStar = 0)
    {τ0 : ℝ} (hτ0 : τ0 ∈ U) (h0 : Pi (τ0, xStar) = 0) (hd0 : timeDeriv Pi τ0 xStar = 0)
    {τ : ℝ} (hτ : τ ∈ U) :
    Pi (τ, xStar) = 0 := by
  have h2 : ∀ t ∈ U, deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ Pi (u, xStar)) s) t = 0 := by
    intro t ht
    have hstep := secondTimeDeriv_eq_zero_at_critical_point hPDE ht hxV (hcrit t ht)
    rwa [secondTimeDeriv_apply, iteratedDeriv_succ, iteratedDeriv_one] at hstep
  have hd : ∀ t ∈ U, deriv (fun s : ℝ ↦ Pi (s, xStar)) t = 0 := by
    intro t ht
    have hconst := hU.is_const_of_deriv_eq_zero hconv.isPreconnected hdiff2 h2 ht hτ0
    rw [timeDeriv_apply] at hd0
    rw [hconst, hd0]
  have hconst0 := hU.is_const_of_deriv_eq_zero hconv.isPreconnected hdiff1 hd hτ hτ0
  rw [hconst0, h0]

/-- Continuous linear map extracting the spatial gradient in `EuclideanSpace ℝ (Fin d)` from
a spacetime Fr\'echet derivative on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def gradSliceCLM (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (φ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
      map_add' := fun φ ψ ↦ by simp [ContinuousLinearMap.add_comp]
      map_smul' := fun c φ ↦ by simp [ContinuousLinearMap.smul_comp] }
    1 fun φ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map, one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun v ↦ ?_
      calc
        ‖φ (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)) v)‖ ≤
            ‖φ‖ * ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)) v‖ :=
          φ.le_opNorm _
        _ = ‖φ‖ * ‖v‖ := by simp

private lemma gradSliceCLM_apply {d : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    gradSliceCLM d φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (φ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
  rfl

private lemma gradSliceCLM_inner {d : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradSliceCLM d φ) v = φ ((0 : ℝ), v) := by
  rw [gradSliceCLM_apply, InnerProductSpace.toDual_symm_apply]
  simp

private lemma timeDeriv_eq_fderiv {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f (t, y)) :
    timeDeriv f t y = fderiv ℝ f (t, y) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) := by
  rw [timeDeriv_apply]
  have hline : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact (hf.hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma hasFDerivAt_prod_const_left {d : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (t, z))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y := by
  let inr := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (t, z)) =
      fun z : EuclideanSpace ℝ (Fin d) ↦ (t, (0 : EuclideanSpace ℝ (Fin d))) + inr z := by
    ext z <;> simp [inr]
  rw [heq]
  exact inr.hasFDerivAt.const_add (t, (0 : EuclideanSpace ℝ (Fin d)))

private lemma spatialGradient_eq_gradSliceCLM {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (t, y)) :
    spatialGradient f t y = gradSliceCLM d (fderiv ℝ f (t, y)) := by
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ f (t, z))
      (gradSliceCLM d (fderiv ℝ f (t, y))) y := by
    rw [gradSliceCLM_apply]
    exact (hf.hasFDerivAt.comp y (hasFDerivAt_prod_const_left t y)).hasGradientAt
  rw [spatialGradient_apply, hgrad.gradient]

private lemma gronwall_second_order_zero_fwd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' g'' : ℝ → E} {M : ℝ → ℝ} {a b : ℝ} (hb : a ≤ b)
    (hgC : ContinuousOn g (Icc a b)) (hg'C : ContinuousOn g' (Icc a b))
    (hMC : ContinuousOn M (Icc a b))
    (hg : ∀ t ∈ Ico a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Ico a b, HasDerivAt g' (g'' t) t)
    (hbound : ∀ t ∈ Ico a b, ‖g'' t‖ ≤ M t * ‖g t‖)
    (ha : g a = 0) (ha' : g' a = 0) : g b = 0 := by
  let F : ℝ → E × E := fun t ↦ (g t, g' t)
  let F' : ℝ → E × E := fun t ↦ (g' t, g'' t)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hMC
  let K : ℝ := max 1 B
  have hF0 : F a = 0 := Prod.ext ha ha'
  have hF_deriv : ∀ s ∈ Ico a b, HasDerivAt F (F' s) s := fun s hs ↦ (hg s hs).prodMk (hg' s hs)
  have hFz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (hgC.prodMk hg'C) (fun s hs ↦ (hF_deriv s hs).hasDerivWithinAt)
    hF0 (fun s hs ↦ ?_) b ⟨hb, le_rfl⟩
  · exact congrArg Prod.fst hFz
  · have hMs : M s ≤ B := by
      have h0 := hB s (Ico_subset_Icc_self hs)
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h0)
    have h1 : ‖g' s‖ ≤ K * ‖F s‖ := by
      calc
        ‖g' s‖ ≤ ‖F s‖ := le_max_right _ _
        _ = 1 * ‖F s‖ := (one_mul _).symm
        _ ≤ K * ‖F s‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 : ‖g'' s‖ ≤ K * ‖F s‖ := by
      calc
        ‖g'' s‖ ≤ M s * ‖g s‖ := hbound s hs
        _ ≤ B * ‖g s‖ := mul_le_mul_of_nonneg_right hMs (norm_nonneg _)
        _ ≤ B * ‖F s‖ := by
            have hB0 : 0 ≤ B :=
              (abs_nonneg (M a)).trans (by simpa [Real.norm_eq_abs] using hB a ⟨le_rfl, hb⟩)
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) hB0
        _ ≤ K * ‖F s‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    exact max_le h1 h2

private lemma gronwall_second_order_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' g'' : ℝ → E} {M : ℝ → ℝ} {U : Set ℝ} (hconv : Convex ℝ U)
    (hgC : ContinuousOn g U) (hg'C : ContinuousOn g' U) (hMC : ContinuousOn M U)
    (hg : ∀ t ∈ U, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ U, HasDerivAt g' (g'' t) t)
    (hbound : ∀ t ∈ U, ‖g'' t‖ ≤ M t * ‖g t‖)
    {τ0 : ℝ} (hτ0 : τ0 ∈ U) (hg0 : g τ0 = 0) (hg'0 : g' τ0 = 0)
    {τ : ℝ} (hτ : τ ∈ U) : g τ = 0 := by
  by_cases hle : τ0 ≤ τ
  · have hIcc : Icc τ0 τ ⊆ U := hconv.ordConnected.out hτ0 hτ
    exact gronwall_second_order_zero_fwd hle (hgC.mono hIcc) (hg'C.mono hIcc) (hMC.mono hIcc)
      (fun t ht ↦ hg t (hIcc (Ico_subset_Icc_self ht)))
      (fun t ht ↦ hg' t (hIcc (Ico_subset_Icc_self ht)))
      (fun t ht ↦ hbound t (hIcc (Ico_subset_Icc_self ht))) hg0 hg'0
  · have hlt : τ < τ0 := lt_of_not_ge hle
    have hIcc : Icc τ τ0 ⊆ U := hconv.ordConnected.out hτ hτ0
    have hmap : MapsTo (fun t : ℝ ↦ -t) (Icc (-τ0) (-τ)) U := by
      intro t ht
      exact hIcc ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcont : ContinuousOn (fun t : ℝ ↦ -t) (Icc (-τ0) (-τ)) := continuous_neg.continuousOn
    have hrev := gronwall_second_order_zero_fwd (a := -τ0) (b := -τ) (by linarith : -τ0 ≤ -τ)
      (g := fun t ↦ g (-t)) (g' := fun t ↦ -(g' (-t))) (g'' := fun t ↦ g'' (-t))
      (M := fun t ↦ M (-t))
      (hgC.comp hcont hmap) (hg'C.comp hcont hmap).neg (hMC.comp hcont hmap)
      (fun t ht ↦ by
        simpa [Function.comp_def, smul_neg, neg_one_smul] using
          (hg (-t) (hmap (Ico_subset_Icc_self ht))).scomp t (hasDerivAt_neg t))
      (fun t ht ↦ by
        have h0 := ((hg' (-t) (hmap (Ico_subset_Icc_self ht))).scomp t (hasDerivAt_neg t)).neg
        rw [show (fun x : ℝ ↦ -g' (-x)) = -(g' ∘ fun x : ℝ ↦ -x) from rfl]
        simpa [smul_neg, neg_one_smul] using h0)
      (fun t ht ↦ hbound (-t) (hmap (Ico_subset_Icc_self ht)))
      (by simpa using hg0) (by simpa using hg'0)
    simpa using hrev

private lemma spatialGradient_timeDeriv_eq {d : ℕ}
    {Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set ℝ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hC3 : ContDiffOn ℝ 3 Pi (U ×ˢ V))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxV : xStar ∈ V) {t : ℝ} (htU : t ∈ U) :
    let dtVec : ℝ × EuclideanSpace ℝ (Fin d) := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
    let P1 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ fderiv ℝ Pi p dtVec
    HasDerivAt (fun s : ℝ ↦ gradSliceCLM d (fderiv ℝ Pi (s, xStar)))
      (gradSliceCLM d (fderiv ℝ P1 (t, xStar))) t := by
  let E := EuclideanSpace ℝ (Fin d)
  let dtVec : ℝ × E := ((1 : ℝ), (0 : E))
  let P1 : ℝ × E → ℝ := fun p ↦ fderiv ℝ Pi p dtVec
  have hW : IsOpen (U ×ˢ V) := hU.prod hV
  have hmem : U ×ˢ V ∈ 𝓝 (t, xStar) := hW.mem_nhds ⟨htU, hxV⟩
  have hfPi : ContDiffOn ℝ 2 (fderiv ℝ Pi) (U ×ˢ V) := hC3.fderiv_of_isOpen hW (by norm_num)
  have hfPi_diff : DifferentiableAt ℝ (fderiv ℝ Pi) (t, xStar) :=
    (hfPi.differentiableOn (by simp)).differentiableAt hmem
  have hline : HasDerivAt (fun s : ℝ ↦ (s, xStar)) dtVec t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t xStar)
  have h0 : HasDerivAt (fun s : ℝ ↦ gradSliceCLM d (fderiv ℝ Pi (s, xStar)))
      (gradSliceCLM d (fderiv ℝ (fderiv ℝ Pi) (t, xStar) dtVec)) t :=
    (gradSliceCLM d).hasFDerivAt.comp_hasDerivAt t (hfPi_diff.hasFDerivAt.comp_hasDerivAt t hline)
  have heq : gradSliceCLM d (fderiv ℝ (fderiv ℝ Pi) (t, xStar) dtVec) =
      gradSliceCLM d (fderiv ℝ P1 (t, xStar)) := by
    apply ext_inner_right ℝ
    intro v
    have hsymm : IsSymmSndFDerivAt ℝ Pi (t, xStar) :=
      ((hC3.of_le (m := 2) (by norm_num)).contDiffAt hmem).isSymmSndFDerivAt (by simp)
    have hP1deriv : fderiv ℝ P1 (t, xStar) ((0 : ℝ), v) =
        fderiv ℝ (fderiv ℝ Pi) (t, xStar) ((0 : ℝ), v) dtVec := by
      have hcomp : P1 = (ContinuousLinearMap.apply ℝ ℝ dtVec) ∘ (fderiv ℝ Pi) := rfl
      rw [hcomp, fderiv_comp (t, xStar) (ContinuousLinearMap.apply ℝ ℝ dtVec).differentiableAt
        hfPi_diff]
      simp
    rw [gradSliceCLM_inner, gradSliceCLM_inner, hP1deriv]
    exact hsymm.eq dtVec ((0 : ℝ), v)
  rwa [heq] at h0

private lemma secondDeriv_spatialGradient_bound {d : ℕ} {α : ℝ}
    {Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set ℝ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V)
    (hPDE : SatisfiesQuadraticGradientPDEOn α Pi U V)
    (hC3 : ContDiffOn ℝ 3 Pi (U ×ˢ V))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxV : xStar ∈ V) {t : ℝ} (htU : t ∈ U) :
    let E := EuclideanSpace ℝ (Fin d)
    let dtVec : ℝ × E := ((1 : ℝ), (0 : E))
    let P1 : ℝ × E → ℝ := fun p ↦ fderiv ℝ Pi p dtVec
    let G : ℝ × E → E := fun p ↦ gradSliceCLM d (fderiv ℝ Pi p)
    let g'' := gradSliceCLM d (fderiv ℝ (fderiv ℝ P1) (t, xStar) dtVec)
    ‖g''‖ ≤ 2 * |α| * ‖(fderiv ℝ G (t, xStar)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ *
      ‖G (t, xStar)‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let inr := ContinuousLinearMap.inr ℝ ℝ E
  let dtVec : ℝ × E := ((1 : ℝ), (0 : E))
  let P1 : ℝ × E → ℝ := fun p ↦ fderiv ℝ Pi p dtVec
  let G : ℝ × E → E := fun p ↦ gradSliceCLM d (fderiv ℝ Pi p)
  let g'' := gradSliceCLM d (fderiv ℝ (fderiv ℝ P1) (t, xStar) dtVec)
  have hW : IsOpen (U ×ˢ V) := hU.prod hV
  have hPiDiffAt : ∀ p ∈ U ×ˢ V, DifferentiableAt ℝ Pi p := fun p hp ↦
    (hC3.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hp)
  have hfPi : ContDiffOn ℝ 2 (fderiv ℝ Pi) (U ×ˢ V) := hC3.fderiv_of_isOpen hW (by norm_num)
  have hP1 : ContDiffOn ℝ 2 P1 (U ×ˢ V) := hfPi.clm_apply contDiffOn_const
  have hP1DiffAt : ∀ p ∈ U ×ˢ V, DifferentiableAt ℝ P1 p := fun p hp ↦
    (hP1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hp)
  have hfP1 : ContDiffOn ℝ 1 (fderiv ℝ P1) (U ×ˢ V) := hP1.fderiv_of_isOpen hW (by norm_num)
  have hG : ContDiffOn ℝ 2 G (U ×ˢ V) := (gradSliceCLM d).contDiff.comp_contDiffOn hfPi
  have hGDiff : DifferentiableAt ℝ G (t, xStar) :=
    (hG.differentiableOn (by simp)).differentiableAt (hW.mem_nhds ⟨htU, hxV⟩)
  have hslice : HasFDerivAt (fun z : E ↦ G (t, z)) ((fderiv ℝ G (t, xStar)).comp inr) xStar :=
    hGDiff.hasFDerivAt.comp xStar (hasFDerivAt_prod_const_left t xStar)
  have hP2eq : ∀ y ∈ V, secondTimeDeriv Pi t y = fderiv ℝ P1 (t, y) dtVec := by
    intro y hy
    rw [secondTimeDeriv_apply, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun s : ℝ ↦ Pi (s, y)) =ᶠ[𝓝 t] fun s : ℝ ↦ P1 (s, y) := by
      filter_upwards [hU.mem_nhds htU] with s hs
      rw [← timeDeriv_apply, timeDeriv_eq_fderiv (hPiDiffAt (s, y) ⟨hs, hy⟩)]
    have hline : HasDerivAt (fun s : ℝ ↦ (s, y)) dtVec t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hp1d : HasDerivAt (fun s : ℝ ↦ P1 (s, y)) (fderiv ℝ P1 (t, y) dtVec) t := by
      simpa [Function.comp_def] using
        (hP1DiffAt (t, y) ⟨htU, hy⟩).hasFDerivAt.comp_hasDerivAt t hline
    exact (hp1d.congr_of_eventuallyEq hfun).deriv
  have hinner : ∀ v : E, inner ℝ g'' v =
      2 * α * inner ℝ ((fderiv ℝ G (t, xStar)).comp inr v) (G (t, xStar)) := by
    intro v
    have hsymm : IsSymmSndFDerivAt ℝ P1 (t, xStar) :=
      (hP1.contDiffAt (hW.mem_nhds ⟨htU, hxV⟩)).isSymmSndFDerivAt (by simp)
    have hP2_eq : (fun z : E ↦ fderiv ℝ P1 (t, z) dtVec) =ᶠ[𝓝 xStar]
        fun z : E ↦ α * inner ℝ (G (t, z)) (G (t, z)) := by
      filter_upwards [hV.mem_nhds hxV] with z hz
      rw [← hP2eq z hz, (satisfiesQuadraticGradientPDEOn_iff α Pi U V).mp hPDE t htU z hz,
        spatialGradient_eq_gradSliceCLM (hPiDiffAt (t, z) ⟨htU, hz⟩), real_inner_self_eq_norm_sq]
    have hP2_fderiv : HasFDerivAt (fun z : E ↦ fderiv ℝ P1 (t, z) dtVec)
        ((ContinuousLinearMap.apply ℝ ℝ dtVec).comp
          ((fderiv ℝ (fderiv ℝ P1) (t, xStar)).comp inr)) xStar := by
      have hfP1_at : DifferentiableAt ℝ (fderiv ℝ P1) (t, xStar) :=
        (hfP1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds ⟨htU, hxV⟩)
      have h1 : HasFDerivAt (fun z : E ↦ fderiv ℝ P1 (t, z))
          ((fderiv ℝ (fderiv ℝ P1) (t, xStar)).comp inr) xStar :=
        hfP1_at.hasFDerivAt.comp xStar (hasFDerivAt_prod_const_left t xStar)
      exact (ContinuousLinearMap.apply ℝ ℝ dtVec).hasFDerivAt.comp xStar h1
    have hrhs_fderiv : HasFDerivAt (fun z : E ↦ α * inner ℝ (G (t, z)) (G (t, z)))
        (α • ((innerSL ℝ (G (t, xStar))).comp ((fderiv ℝ G (t, xStar)).comp inr) +
          (innerSL ℝ (G (t, xStar))).comp ((fderiv ℝ G (t, xStar)).comp inr))) xStar := by
      refine (hslice.inner ℝ hslice).const_mul α |>.congr_fderiv ?_
      ext w
      simp [real_inner_comm]
      ring
    have heval := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ v)
      ((hP2_fderiv.congr_of_eventuallyEq hP2_eq.symm).unique hrhs_fderiv)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, inr,
      ContinuousLinearMap.inr_apply] at heval
    rw [gradSliceCLM_inner, hsymm.eq dtVec ((0 : ℝ), v), heval]
    simp [inr, real_inner_comm]
    ring
  have hsq : ‖g''‖ ^ 2 ≤
      (2 * |α| * ‖(fderiv ℝ G (t, xStar)).comp inr‖ * ‖G (t, xStar)‖) * ‖g''‖ := by
    calc
      ‖g''‖ ^ 2 = inner ℝ g'' g'' := (real_inner_self_eq_norm_sq _).symm
      _ = 2 * α * inner ℝ ((fderiv ℝ G (t, xStar)).comp inr g'') (G (t, xStar)) := hinner g''
      _ ≤ |2 * α * inner ℝ ((fderiv ℝ G (t, xStar)).comp inr g'') (G (t, xStar))| := le_abs_self _
      _ = 2 * |α| * |inner ℝ ((fderiv ℝ G (t, xStar)).comp inr g'') (G (t, xStar))| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * |α| * (‖(fderiv ℝ G (t, xStar)).comp inr g''‖ * ‖G (t, xStar)‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * |α| * (‖(fderiv ℝ G (t, xStar)).comp inr‖ * ‖g''‖ * ‖G (t, xStar)‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = (2 * |α| * ‖(fderiv ℝ G (t, xStar)).comp inr‖ * ‖G (t, xStar)‖) * ‖g''‖ := by ring
  by_cases hz : ‖g''‖ = 0
  · change ‖g''‖ ≤ _
    rw [hz]
    positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

/-- **Persistence of spatial critical points (`Blowup-PRL/main.tex:251-252`, Footnote 2)**:
for any $C^3$ solution $\Pi$ of `` on $U \times V$, where $U \subseteq \mathbb{R}$
is an open convex time interval and $V \subseteq \mathbb{R}^d$ is an open spatial neighborhood of
$x_*$, if $x_*$ is initially a critical point of both $\Pi$ and $\partial_\tau \Pi$ at time
$\tau_0 \in U$, i.e. $\vec{\nabla}_x \Pi(\tau_0, x_*) = 0$ and
$\vec{\nabla}_x (\partial_\tau \Pi)(\tau_0, x_*) = 0$, then $x_*$ remains a spatial critical point
$\vec{\nabla}_x \Pi(\tau, x_*) = 0$ for all $\tau \in U$. -/
theorem spatialGradient_eq_zero_of_initial_critical_point {d : ℕ} {α : ℝ}
    {Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set ℝ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hV : IsOpen V)
    (hPDE : SatisfiesQuadraticGradientPDEOn α Pi U V)
    (hC3 : ContDiffOn ℝ 3 Pi (U ×ˢ V))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxV : xStar ∈ V) {τ0 : ℝ} (hτ0 : τ0 ∈ U)
    (hgrad0 : spatialGradient Pi τ0 xStar = 0)
    (hdgrad0 : spatialGradient (fun p ↦ timeDeriv Pi p.1 p.2) τ0 xStar = 0)
    {τ : ℝ} (hτ : τ ∈ U) :
    spatialGradient Pi τ xStar = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let inr := ContinuousLinearMap.inr ℝ ℝ E
  let dtVec : ℝ × E := ((1 : ℝ), (0 : E))
  have hW : IsOpen (U ×ˢ V) := hU.prod hV
  have hPiDiffAt : ∀ p ∈ U ×ˢ V, DifferentiableAt ℝ Pi p := fun p hp ↦
    (hC3.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hp)
  have hfPi : ContDiffOn ℝ 2 (fderiv ℝ Pi) (U ×ˢ V) := hC3.fderiv_of_isOpen hW (by norm_num)
  let P1 : ℝ × E → ℝ := fun p ↦ fderiv ℝ Pi p dtVec
  have hP1 : ContDiffOn ℝ 2 P1 (U ×ˢ V) := hfPi.clm_apply contDiffOn_const
  have hP1DiffAt : DifferentiableAt ℝ P1 (τ0, xStar) :=
    (hP1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds ⟨hτ0, hxV⟩)
  have hfP1 : ContDiffOn ℝ 1 (fderiv ℝ P1) (U ×ˢ V) := hP1.fderiv_of_isOpen hW (by norm_num)
  let G : ℝ × E → E := fun p ↦ gradSliceCLM d (fderiv ℝ Pi p)
  have hG : ContDiffOn ℝ 2 G (U ×ˢ V) := (gradSliceCLM d).contDiff.comp_contDiffOn hfPi
  have hfG : ContDiffOn ℝ 1 (fderiv ℝ G) (U ×ˢ V) := hG.fderiv_of_isOpen hW (by norm_num)
  let g : ℝ → E := fun t ↦ G (t, xStar)
  let g' : ℝ → E := fun t ↦ gradSliceCLM d (fderiv ℝ P1 (t, xStar))
  let g'' : ℝ → E := fun t ↦ gradSliceCLM d (fderiv ℝ (fderiv ℝ P1) (t, xStar) dtVec)
  let M : ℝ → ℝ := fun t ↦ 2 * |α| * ‖(fderiv ℝ G (t, xStar)).comp inr‖
  have hline_maps : MapsTo (fun t : ℝ ↦ (t, xStar)) U (U ×ˢ V) := fun t ht ↦ ⟨ht, hxV⟩
  have hline_cont : ContinuousOn (fun t : ℝ ↦ (t, xStar)) U :=
    continuousOn_id.prodMk continuousOn_const
  have hgC : ContinuousOn g U := hG.continuousOn.comp hline_cont hline_maps
  have hg'C : ContinuousOn g' U :=
    (gradSliceCLM d).continuous.comp_continuousOn (hfP1.continuousOn.comp hline_cont hline_maps)
  have hMC : ContinuousOn M U := continuousOn_const.mul
    (((hfG.continuousOn.comp hline_cont hline_maps).clm_comp continuousOn_const).norm)
  have hg'_deriv : ∀ t ∈ U, HasDerivAt g' (g'' t) t := fun t ht ↦
    (gradSliceCLM d).hasFDerivAt.comp_hasDerivAt t
      (((hfP1.differentiableOn (by simp)).differentiableAt
        (hW.mem_nhds ⟨ht, hxV⟩)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t xStar)))
  have hg0 : g τ0 = 0 := by
    dsimp [g, G]
    rwa [← spatialGradient_eq_gradSliceCLM (hPiDiffAt (τ0, xStar) ⟨hτ0, hxV⟩)]
  have hg'0 : g' τ0 = 0 := by
    change gradSliceCLM d (fderiv ℝ P1 (τ0, xStar)) = 0
    have hP1ev : (fun z : E ↦ timeDeriv Pi τ0 z) =ᶠ[𝓝 xStar] fun z : E ↦ P1 (τ0, z) := by
      filter_upwards [hV.mem_nhds hxV] with z hz
      exact timeDeriv_eq_fderiv (hPiDiffAt (τ0, z) ⟨hτ0, hz⟩)
    have hP1grad : HasGradientAt (fun z : E ↦ P1 (τ0, z))
        (gradSliceCLM d (fderiv ℝ P1 (τ0, xStar))) xStar := by
      rw [gradSliceCLM_apply]
      exact (hP1DiffAt.hasFDerivAt.comp xStar (hasFDerivAt_prod_const_left τ0 xStar)).hasGradientAt
    have hgrad_eq : gradSliceCLM d (fderiv ℝ P1 (τ0, xStar)) =
        spatialGradient (fun p ↦ timeDeriv Pi p.1 p.2) τ0 xStar := by
      rw [spatialGradient_apply, (hP1grad.congr_of_eventuallyEq hP1ev).gradient]
    rwa [hgrad_eq]
  have hgτ := gronwall_second_order_zero hconv hgC hg'C hMC
    (fun t ht ↦ spatialGradient_timeDeriv_eq hU hV hC3 hxV ht) hg'_deriv
    (fun t ht ↦ secondDeriv_spatialGradient_bound hU hV hPDE hC3 hxV ht) hτ0 hg0 hg'0 hτ
  rw [spatialGradient_eq_gradSliceCLM (hPiDiffAt (τ, xStar) ⟨hτ, hxV⟩)]
  exact hgτ

/-- Combining critical-point persistence (`spatialGradient_eq_zero_of_initial_critical_point`)
with `eq_zero_at_stationary_critical_point`: for any $C^3$ solution $\Pi$ of `` on
$U \times V$ ($U$ open convex, $V$ open containing $x_*$), if $\Pi(\tau_0, x_*) = 0$,
$\partial_\tau \Pi(\tau_0, x_*) = 0$, $\vec{\nabla}_x \Pi(\tau_0, x_*) = 0$, and
$\vec{\nabla}_x (\partial_\tau \Pi)(\tau_0, x_*) = 0$ at initial time $\tau_0 \in U$, then
$\Pi(\tau, x_*) = 0$ for all $\tau \in U$ (`Blowup-PRL/main.tex:251-252, 306`, Footnote 2). -/
theorem eq_zero_at_initial_critical_point {d : ℕ} {α : ℝ}
    {Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set ℝ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hV : IsOpen V)
    (hPDE : SatisfiesQuadraticGradientPDEOn α Pi U V)
    (hC3 : ContDiffOn ℝ 3 Pi (U ×ˢ V))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxV : xStar ∈ V) {τ0 : ℝ} (hτ0 : τ0 ∈ U)
    (h0 : Pi (τ0, xStar) = 0) (hd0 : timeDeriv Pi τ0 xStar = 0)
    (hgrad0 : spatialGradient Pi τ0 xStar = 0)
    (hdgrad0 : spatialGradient (fun p ↦ timeDeriv Pi p.1 p.2) τ0 xStar = 0)
    {τ : ℝ} (hτ : τ ∈ U) :
    Pi (τ, xStar) = 0 := by
  have hline : ContDiffOn ℝ 3 (fun t : ℝ ↦ Pi (t, xStar)) U :=
    hC3.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, hxV⟩)
  have hdiff1 : DifferentiableOn ℝ (fun t : ℝ ↦ Pi (t, xStar)) U :=
    hline.differentiableOn (by simp)
  have hdiff2 : DifferentiableOn ℝ (fun t : ℝ ↦ deriv (fun s : ℝ ↦ Pi (s, xStar)) t) U := by
    have hfd : ContDiffOn ℝ 2 (fderiv ℝ (fun t : ℝ ↦ Pi (t, xStar))) U :=
      hline.fderiv_of_isOpen hU (by norm_num)
    have hd : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ Pi (s, xStar)) t) =
        fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ Pi (s, xStar)) t 1 := by
      ext t; rw [fderiv_apply_one_eq_deriv]
    rw [hd]
    exact (hfd.clm_apply contDiffOn_const).differentiableOn (by simp)
  exact eq_zero_at_stationary_critical_point hU hconv hPDE hxV hdiff1 hdiff2
    (fun t ht ↦ spatialGradient_eq_zero_of_initial_critical_point hU hconv hV hPDE hC3 hxV hτ0
      hgrad0 hdgrad0 ht)
    hτ0 h0 hd0 hτ

/-- Helper computing `HasGradientAt` for a radial profile $\Pi(\tau, x) = \pi(\tau, \|x - x_*\|)$
away from the center $x \ne x_*$. -/
private lemma hasGradientAt_sphericallySymmetricField_ne {d : ℕ}
    (xStar : EuclideanSpace ℝ (Fin d)) (pi : ℝ × ℝ → ℝ) (τ : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ xStar)
    (hpi : DifferentiableAt ℝ (fun r : ℝ ↦ pi (τ, r)) ‖x - xStar‖) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ sphericallySymmetricField xStar pi (τ, y))
      ((radialDeriv pi τ ‖x - xStar‖ * ‖x - xStar‖⁻¹) • (x - xStar)) x := by
  have hx0 : x - xStar ≠ 0 := sub_ne_zero.mpr hx
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xStar‖)
      (‖x - xStar‖⁻¹ • innerSL ℝ (x - xStar)) x := by
    simpa [Function.comp_def] using
      (TauCeti.hasFDerivAt_norm_of_ne hx0).comp x ((hasFDerivAt_id x).sub_const xStar)
  have hcomp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ sphericallySymmetricField xStar pi (τ, y))
      (radialDeriv pi τ ‖x - xStar‖ • (‖x - xStar‖⁻¹ • innerSL ℝ (x - xStar))) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ sphericallySymmetricField xStar pi (τ, y)) =
        fun y : EuclideanSpace ℝ (Fin d) ↦ pi (τ, ‖y - xStar‖) := by
      ext y; exact sphericallySymmetricField_apply xStar pi τ y
    rw [hfun, radialDeriv_apply]
    simpa [Function.comp_def] using hpi.hasDerivAt.comp_hasFDerivAt x hnorm
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, mul_assoc]

/-- Helper computing `HasGradientAt` at the symmetry center $x = x_*$ when
$\partial_r \pi(\tau, 0) = 0$. -/
private lemma hasGradientAt_sphericallySymmetricField_center {d : ℕ}
    (xStar : EuclideanSpace ℝ (Fin d)) (pi : ℝ × ℝ → ℝ) (τ : ℝ)
    (hpi0 : DifferentiableAt ℝ (fun r : ℝ ↦ pi (τ, r)) 0)
    (hdr0 : radialDeriv pi τ 0 = 0) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ sphericallySymmetricField xStar pi (τ, y)) 0 xStar := by
  rw [hasGradientAt_iff_isLittleO, ← Asymptotics.isLittleO_norm_right]
  have hd : HasDerivAt (fun r : ℝ ↦ pi (τ, r)) 0 0 := by
    have h0 := hpi0.hasDerivAt
    rwa [← radialDeriv_apply, hdr0] at h0
  have hlo : (fun r : ℝ ↦ pi (τ, r) - pi (τ, 0)) =o[𝓝 0] (fun r : ℝ ↦ r) := by
    simpa using hd.isLittleO
  have htend : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xStar‖) (𝓝 xStar) (𝓝 0) := by
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xStar‖) xStar :=
      (continuous_id.sub continuous_const).norm.continuousAt
    simpa using hcont.tendsto
  have hcomp := hlo.comp_tendsto htend
  refine hcomp.congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp [sphericallySymmetricField_apply]

/-- At the symmetry center $x_*$, a radial profile with $\partial_r \pi(\tau, 0) = 0$ satisfies
$\vec{\nabla}_x \Pi(\tau, x_*) = 0$ for all $\tau$ (`Blowup-PRL/main.tex:251-253`). -/
theorem spatialGradient_sphericallySymmetricField_center {d : ℕ}
    (xStar : EuclideanSpace ℝ (Fin d)) (pi : ℝ × ℝ → ℝ) (τ : ℝ)
    (hpi0 : DifferentiableAt ℝ (fun r : ℝ ↦ pi (τ, r)) 0)
    (hdr0 : radialDeriv pi τ 0 = 0) :
    spatialGradient (sphericallySymmetricField xStar pi) τ xStar = 0 := by
  rw [spatialGradient_apply]
  exact (hasGradientAt_sphericallySymmetricField_center xStar pi τ hpi0 hdr0).gradient

/-- Pointwise form of `norm_spatialGradient_sq_sphericallySymmetricField` at a single time `τ`. -/
private lemma norm_spatialGradient_sq_sphericallySymmetricField_at {d : ℕ}
    (xStar : EuclideanSpace ℝ (Fin d)) (pi : ℝ × ℝ → ℝ) (τ : ℝ)
    (hpi : ∀ r : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ pi (τ, s)) r)
    (hdr0 : radialDeriv pi τ 0 = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖spatialGradient (sphericallySymmetricField xStar pi) τ x‖ ^ 2 =
      radialDeriv pi τ ‖x - xStar‖ ^ 2 := by
  by_cases hx : x = xStar
  · rw [hx, spatialGradient_sphericallySymmetricField_center xStar pi τ (hpi 0) hdr0,
      norm_zero, sub_self, norm_zero, hdr0]
  · have hgrad := (hasGradientAt_sphericallySymmetricField_ne xStar pi τ hx
      (hpi ‖x - xStar‖)).gradient
    rw [spatialGradient_apply, hgrad, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_norm, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)),
      mul_one, sq_abs]

/-- Everywhere on $\mathbb{R}^d$, the squared Euclidean gradient norm of a spherically symmetric
field $\Pi(\tau, x) = \pi(\tau, \|x - x_*\|)$ with $\partial_r \pi(\tau, 0) = 0$ equals
$[\partial_r \pi(\tau, \|x - x_*\|)]^2$ (`Blowup-PRL/main.tex:252-255`). -/
theorem norm_spatialGradient_sq_sphericallySymmetricField {d : ℕ}
    (xStar : EuclideanSpace ℝ (Fin d)) (pi : ℝ × ℝ → ℝ)
    (hpi : ∀ τ r : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ pi (τ, s)) r)
    (hdr0 : ∀ τ : ℝ, radialDeriv pi τ 0 = 0)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖spatialGradient (sphericallySymmetricField xStar pi) τ x‖ ^ 2 =
      radialDeriv pi τ ‖x - xStar‖ ^ 2 :=
  norm_spatialGradient_sq_sphericallySymmetricField_at xStar pi τ (hpi τ) (hdr0 τ) x

/-- **Domain-local spherical symmetry reduction (`` $\leftrightarrow$
``)**: for a spherically symmetric field $\Pi(\tau, x) = \pi(\tau, \|x - x_*\|)$
on $U \times \mathbb{R}^d$ ($d \ge 1$) with $\partial_r \pi(\tau, 0) = 0$ for $\tau \in U$, $\Pi$
solves $\partial_\tau^2 \Pi = \alpha \|\vec{\nabla}_x \Pi\|^2$ on $U \times \mathbb{R}^d$ if and
only if $\pi$ solves the radial PDE
$\partial_\tau^2 \pi(\tau, r) = \alpha [\partial_r \pi(\tau, r)]^2$ on $U \times [0, \infty)$
(`Blowup-PRL/main.tex:245-255`). -/
theorem satisfiesQuadraticGradientPDEOn_sphericallySymmetricField_iff
    {d : ℕ} [Nonempty (Fin d)] {α : ℝ}
    (xStar : EuclideanSpace ℝ (Fin d)) (pi : ℝ × ℝ → ℝ) (U : Set ℝ)
    (hpi : ∀ τ ∈ U, ∀ r : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ pi (τ, s)) r)
    (hdr0 : ∀ τ ∈ U, radialDeriv pi τ 0 = 0) :
    SatisfiesQuadraticGradientPDEOn α (sphericallySymmetricField xStar pi) U univ ↔
      SatisfiesRadialQuadraticPDEOn α pi U (Ici 0) := by
  rw [satisfiesQuadraticGradientPDEOn_iff, satisfiesRadialQuadraticPDEOn_iff]
  constructor
  · intro hPDE τ hτ r hr
    obtain ⟨i0⟩ := ‹Nonempty (Fin d)›
    let x : EuclideanSpace ℝ (Fin d) := xStar + r • EuclideanSpace.single i0 (1 : ℝ)
    have hnorm : ‖x - xStar‖ = r := by
      simp [x, norm_smul, abs_of_nonneg hr]
    have hpt := hPDE τ hτ x (mem_univ x)
    rw [norm_spatialGradient_sq_sphericallySymmetricField_at xStar pi τ (hpi τ hτ) (hdr0 τ hτ) x]
      at hpt
    simpa [secondTimeDeriv_apply, sphericallySymmetricField_apply, hnorm] using hpt
  · intro hrad τ hτ x _
    rw [norm_spatialGradient_sq_sphericallySymmetricField_at xStar pi τ (hpi τ hτ) (hdr0 τ hτ) x]
    simpa [secondTimeDeriv_apply, sphericallySymmetricField_apply] using
      hrad τ hτ ‖x - xStar‖ (norm_nonneg _)

/-- **Global spherical symmetry reduction (`` $\leftrightarrow$ ``)**:
for a spherically symmetric field $\Pi(\tau, x) = \pi(\tau, \|x - x_*\|)$ on
$\mathbb{R} \times \mathbb{R}^d$ ($d \ge 1$) with $\partial_r \pi(\tau, 0) = 0$, $\Pi$ solves the
$(d+1)$-dimensional PDE $\partial_\tau^2 \Pi = \alpha \|\vec{\nabla}_x \Pi\|^2$ if and only if
$\pi$ solves the $(1+1)$-dimensional radial PDE
$\partial_\tau^2 \pi(\tau, r) = \alpha [\partial_r \pi(\tau, r)]^2$ for all $r \ge 0$
(`Blowup-PRL/main.tex:245-255`). -/
theorem satisfiesQuadraticGradientPDE_sphericallySymmetricField_iff {d : ℕ} [Nonempty (Fin d)]
    {α : ℝ} (xStar : EuclideanSpace ℝ (Fin d)) (pi : ℝ × ℝ → ℝ)
    (hpi : ∀ τ r : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ pi (τ, s)) r)
    (hdr0 : ∀ τ : ℝ, radialDeriv pi τ 0 = 0) :
    SatisfiesQuadraticGradientPDE α (sphericallySymmetricField xStar pi) ↔
      ∀ τ r : ℝ, 0 ≤ r → secondTimeDeriv pi τ r = α * radialDeriv pi τ r ^ 2 := by
  rw [← satisfiesQuadraticGradientPDEOn_univ,
    satisfiesQuadraticGradientPDEOn_sphericallySymmetricField_iff xStar pi univ
      (fun τ _ r ↦ hpi τ r) (fun τ _ ↦ hdr0 τ),
    satisfiesRadialQuadraticPDEOn_iff]
  simp

/-! ### Sign Symmetry and Unit Rescaling of the Radial PDE (``) -/

/-- Domain-local sign-reversal symmetry of ``: on $U \times R$, $\pi$ solves
$\partial_\tau^2 \pi = \alpha (\partial_r \pi)^2$ if and only if $-\pi$ solves
$\partial_\tau^2 (-\pi) = (-\alpha) (\partial_r (-\pi))^2$ (`Blowup-PRL/main.tex:256-260`). -/
theorem satisfiesRadialQuadraticPDEOn_neg_iff (α : ℝ) (pi : ℝ × ℝ → ℝ) (U R : Set ℝ) :
    SatisfiesRadialQuadraticPDEOn α pi U R ↔
      SatisfiesRadialQuadraticPDEOn (-α) (-pi) U R := by
  have hneg : ∀ τ r : ℝ, secondTimeDeriv (-pi) τ r = -secondTimeDeriv pi τ r ∧
      radialDeriv (-pi) τ r = -radialDeriv pi τ r := by
    intro τ r
    constructor
    · simp only [secondTimeDeriv_apply, Pi.neg_apply]
      exact iteratedDeriv_neg 2 (fun t : ℝ ↦ pi (t, r)) τ
    · simp only [radialDeriv_apply, Pi.neg_apply]
      exact deriv.neg
  simp only [satisfiesRadialQuadraticPDEOn_iff]
  constructor <;> intro h τ hτ r hr <;> obtain ⟨h2, h1⟩ := hneg τ r <;> have hτr := h τ hτ r hr
  · rw [h2, h1, hτr]
    ring
  · rw [h2, h1] at hτr
    linarith [show -α * (-radialDeriv pi τ r) ^ 2 = -(α * radialDeriv pi τ r ^ 2) by ring]

/-- Sign-reversal symmetry of ``: $\pi$ solves
$\partial_\tau^2 \pi = \alpha (\partial_r \pi)^2$ if and only if $-\pi$ solves
$\partial_\tau^2 (-\pi) = (-\alpha) (\partial_r (-\pi))^2$, mapping local minima
($\partial_r^2 \pi > 0$) for $\alpha > 0$ to local maxima ($\partial_r^2 (-\pi) < 0$) for
$-\alpha < 0$ (`Blowup-PRL/main.tex:256-260`). -/
theorem satisfiesRadialQuadraticPDE_neg_iff (α : ℝ) (pi : ℝ × ℝ → ℝ) :
    SatisfiesRadialQuadraticPDE α pi ↔ SatisfiesRadialQuadraticPDE (-α) (-pi) := by
  rw [← satisfiesRadialQuadraticPDEOn_univ, ← satisfiesRadialQuadraticPDEOn_univ]
  exact satisfiesRadialQuadraticPDEOn_neg_iff α pi univ univ

/-- Domain-local unit rescaling of ``: for any nonzero coupling $\alpha \ne 0$,
$\pi$ solves $\partial_\tau^2 \pi = \alpha (\partial_r \pi)^2$ on $U \times R$ if and only if
the rescaled field $\hat{\pi}(\tau, r) = \alpha \pi(\tau, r)$ solves the normalized equation
$\partial_\tau^2 \hat{\pi} =
  (\partial_r \hat{\pi})^2$ on $U \times R$ (`Blowup-PRL/main.tex:262`). -/
theorem satisfiesRadialQuadraticPDEOn_rescale_iff {α : ℝ} (hα : α ≠ 0) (pi : ℝ × ℝ → ℝ)
    (U R : Set ℝ) :
    SatisfiesRadialQuadraticPDEOn α pi U R ↔
      SatisfiesRadialQuadraticPDEOn 1 (fun p : ℝ × ℝ ↦ α * pi p) U R := by
  have hscale : ∀ τ r : ℝ,
      secondTimeDeriv (fun p ↦ α * pi p) τ r = α * secondTimeDeriv pi τ r ∧
      radialDeriv (fun p ↦ α * pi p) τ r = α * radialDeriv pi τ r := by
    intro τ r
    constructor
    · simp only [secondTimeDeriv_apply]
      exact iteratedDeriv_const_mul_field α (fun t : ℝ ↦ pi (t, r))
    · simp only [radialDeriv_apply, deriv_const_mul_field]
  simp only [satisfiesRadialQuadraticPDEOn_iff, one_mul]
  constructor <;> intro h τ hτ r hr <;> obtain ⟨h2, h1⟩ := hscale τ r <;> have hτr := h τ hτ r hr
  · rw [h2, h1, hτr]
    ring
  · rw [h2, h1] at hτr
    have hmul : α * secondTimeDeriv pi τ r = α * (α * radialDeriv pi τ r ^ 2) := by
      calc
        α * secondTimeDeriv pi τ r = (α * radialDeriv pi τ r) ^ 2 := hτr
        _ = α * (α * radialDeriv pi τ r ^ 2) := by ring
    exact mul_left_cancel₀ hα hmul

/-- Unit rescaling of ``: for any nonzero coupling $\alpha \ne 0$, $\pi$ solves
$\partial_\tau^2 \pi = \alpha (\partial_r \pi)^2$ if and only if the rescaled field
$\hat{\pi}(\tau, r) = \alpha \pi(\tau, r)$ solves the normalized equation
$\partial_\tau^2 \hat{\pi} = (\partial_r \hat{\pi})^2$ (`Blowup-PRL/main.tex:262`). -/
theorem satisfiesRadialQuadraticPDE_rescale_iff {α : ℝ} (hα : α ≠ 0) (pi : ℝ × ℝ → ℝ) :
    SatisfiesRadialQuadraticPDE α pi ↔
      SatisfiesRadialQuadraticPDE 1 (fun p : ℝ × ℝ ↦ α * pi p) := by
  rw [← satisfiesRadialQuadraticPDEOn_univ, ← satisfiesRadialQuadraticPDEOn_univ]
  exact satisfiesRadialQuadraticPDEOn_rescale_iff hα pi univ univ

/-! ### Quadratic Radial Ansatz (``) and Curvature ODE (``) -/

/-- First radial derivative of the separable quadratic ansatz $\pi_s(\tau, r) = \kappa(\tau) r^2$:
$\partial_r \pi_s(\tau, r) = 2 \kappa(\tau) r$ (`Blowup-PRL/main.tex:264-271`). -/
theorem radialDeriv_quadraticRadialAnsatz (κ : ℝ → ℝ) (τ r : ℝ) :
    radialDeriv (quadraticRadialAnsatz κ) τ r = 2 * κ τ * r := by
  rw [radialDeriv_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ quadraticRadialAnsatz κ (τ, s)) (2 * κ τ * r) r := by
    simpa [quadraticRadialAnsatz_apply, mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_pow 2 r).const_mul (κ τ))
  exact hd.deriv

/-- Second radial derivative (radial curvature) of $\pi_s(\tau, r) = \kappa(\tau) r^2$:
$\partial_r^2 \pi_s(\tau, r) = 2 \kappa(\tau)$, confirming that $2 \kappa(\tau)$ is the radial
curvature of $\pi_s$ (`Blowup-PRL/main.tex:268`). -/
theorem secondRadialDeriv_quadraticRadialAnsatz (κ : ℝ → ℝ) (τ r : ℝ) :
    secondRadialDeriv (quadraticRadialAnsatz κ) τ r = 2 * κ τ := by
  rw [secondRadialDeriv_apply, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun s : ℝ ↦ quadraticRadialAnsatz κ (τ, s)) = fun s : ℝ ↦ 2 * κ τ * s := by
    ext s
    rw [← radialDeriv_apply]
    exact radialDeriv_quadraticRadialAnsatz κ τ s
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * κ τ * s) (2 * κ τ) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * κ τ)
  exact hd.deriv

/-- Second time derivative of the separable quadratic ansatz $\pi_s(\tau, r) = \kappa(\tau) r^2$:
$\partial_\tau^2 \pi_s(\tau, r) = \kappa''(\tau) r^2$ (`Blowup-PRL/main.tex:264-271`). -/
theorem secondTimeDeriv_quadraticRadialAnsatz (κ : ℝ → ℝ) (τ r : ℝ) :
    secondTimeDeriv (quadraticRadialAnsatz κ) τ r = iteratedDeriv 2 κ τ * r ^ 2 := by
  simp only [secondTimeDeriv_apply, quadraticRadialAnsatz_apply]
  have h1 : (fun t : ℝ ↦ κ t * r ^ 2) = fun t : ℝ ↦ r ^ 2 * κ t := by
    ext t; ring
  rw [h1, iteratedDeriv_const_mul_field (r ^ 2) κ, mul_comm]

/-- **Domain-local separation of variables (`` $\leftrightarrow$
``)**: the quadratic radial ansatz $\pi_s(\tau, r) = \kappa(\tau) r^2$ satisfies
the normalized radial PDE $\partial_\tau^2 \pi_s = (\partial_r \pi_s)^2$ on $U \times [0, \infty)$
if and only if $\kappa$ satisfies the ordinary differential equation
$\partial_\tau^2 \kappa(\tau) = 4 [\kappa(\tau)]^2$ on $U$ (`Blowup-PRL/main.tex:263-271`). -/
theorem quadraticRadialAnsatz_satisfiesRadialQuadraticPDEOn_iff (κ : ℝ → ℝ) (U : Set ℝ) :
    SatisfiesRadialQuadraticPDEOn 1 (quadraticRadialAnsatz κ) U (Ici 0) ↔
      SatisfiesCurvatureODEOn κ U := by
  simp only [satisfiesRadialQuadraticPDEOn_iff, satisfiesCurvatureODEOn_iff,
    secondTimeDeriv_quadraticRadialAnsatz, radialDeriv_quadraticRadialAnsatz, one_mul]
  constructor
  · intro h τ hτ
    have h1 := h τ hτ 1 (by norm_num)
    linarith [show (2 * κ τ * 1) ^ 2 = 4 * κ τ ^ 2 by ring]
  · intro h τ hτ r _
    rw [h τ hτ]
    ring

/-- **Separation of variables (`` $\leftrightarrow$ ``)**:
the quadratic radial ansatz $\pi_s(\tau, r) = \kappa(\tau) r^2$ satisfies the normalized radial
PDE $\partial_\tau^2 \pi_s = (\partial_r \pi_s)^2$ for all $(\tau, r) \in \mathbb{R}^2$ if and
only if $\kappa$ satisfies the ordinary differential equation $\partial_\tau^2 \kappa(\tau) =
4 [\kappa(\tau)]^2$ for all $\tau \in \mathbb{R}$ (`Blowup-PRL/main.tex:263-271`). -/
theorem quadraticRadialAnsatz_satisfiesRadialQuadraticPDE_iff (κ : ℝ → ℝ) :
    SatisfiesRadialQuadraticPDE 1 (quadraticRadialAnsatz κ) ↔ SatisfiesCurvatureODE κ := by
  simp only [satisfiesRadialQuadraticPDE_iff, satisfiesCurvatureODE_iff,
    secondTimeDeriv_quadraticRadialAnsatz, radialDeriv_quadraticRadialAnsatz, one_mul]
  constructor
  · intro h τ
    have h1 := h τ 1
    linarith [show (2 * κ τ * 1) ^ 2 = 4 * κ τ ^ 2 by ring]
  · intro h τ r
    rw [h τ]
    ring

/-- Initial conditions $\kappa(\tau_0)$ and $\kappa'(\tau_0)$ are recovered from the initial radial
curvature of $\pi_s(\tau_0, r) = \kappa(\tau_0) r^2$ and $\partial_\tau \pi_s(\tau_0, r) =
\kappa'(\tau_0) r^2$ via $\kappa(\tau_0) = \frac{1}{2} \partial_r^2 \pi_s(\tau_0, 0)$ and
$\kappa'(\tau_0) = \frac{1}{2} \partial_r^2 (\partial_\tau \pi_s)(\tau_0, 0)$
(`Blowup-PRL/main.tex:273-275`). -/
theorem initial_curvature_from_radial_derivatives (κ : ℝ → ℝ) (τ0 : ℝ) :
    κ τ0 = secondRadialDeriv (quadraticRadialAnsatz κ) τ0 0 / 2 ∧
      deriv κ τ0 =
        secondRadialDeriv
          (fun p : ℝ × ℝ ↦ timeDeriv (quadraticRadialAnsatz κ) p.1 p.2) τ0 0 / 2 := by
  refine ⟨by simp, ?_⟩
  have htd : (fun p : ℝ × ℝ ↦ timeDeriv (quadraticRadialAnsatz κ) p.1 p.2) =
      quadraticRadialAnsatz (deriv κ) := by
    ext ⟨t, s⟩
    simp only [timeDeriv_apply, quadraticRadialAnsatz_apply]
    have hfun : (fun u : ℝ ↦ κ u * s ^ 2) = fun u : ℝ ↦ s ^ 2 * κ u := by ext u; ring
    rw [hfun, deriv_const_mul_field, mul_comm]
  rw [htd, secondRadialDeriv_quadraticRadialAnsatz]
  ring

/-! ### Newtonian Potential, First Integral, Monotonicity,
  and Quadrature (`Blowup-PRL/main.tex:276-288`) -/

/-- Derivative of the cubic Newtonian potential $V(x) = -\frac{4}{3} x^3$ equals minus the force:
$V'(x) = -F(x) = -4 x^2$ (`Blowup-PRL/main.tex:276`). -/
theorem deriv_curvaturePotential (x : ℝ) :
    deriv curvaturePotential x = -curvatureForce x := by
  have hd : HasDerivAt curvaturePotential (-curvatureForce x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(4 / 3 : ℝ) * y ^ 3) (-(4 / 3 : ℝ) * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul (-(4 / 3 : ℝ))
    convert h1 using 1
    · ext y; simp only [curvaturePotential_apply]
    · simp only [curvatureForce_apply]; ring
  exact hd.deriv

/-- **Differential first integral (`Blowup-PRL/main.tex:278`)**:
along any $C^2$ solution of $\kappa''(\tau) = 4 \kappa(\tau)^2$ on an open interval $U$,
$\frac{1}{2} \frac{d}{d\tau}(\kappa'(\tau)^2) = \frac{4}{3} \frac{d}{d\tau}(\kappa(\tau)^3)$,
equivalently the mechanical energy
$E(\tau) = \frac{1}{2} \kappa'(\tau)^2 - \frac{4}{3} \kappa(\tau)^3$ has zero derivative
(`Blowup-PRL/main.tex:276-279`). -/
theorem deriv_curvatureMechanicalEnergy_eq_zero {κ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hODE : SatisfiesCurvatureODEOn κ U)
    (hdiff1 : DifferentiableOn ℝ κ U)
    (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    {τ : ℝ} (hτ : τ ∈ U) :
    deriv (curvatureMechanicalEnergy κ) τ = 0 := by
  rw [satisfiesCurvatureODEOn_iff] at hODE
  have hκ : HasDerivAt κ (deriv κ τ) τ := (hdiff1.differentiableAt (hU.mem_nhds hτ)).hasDerivAt
  have hdκ : HasDerivAt (deriv κ) (4 * κ τ ^ 2) τ := by
    have h0 := (hdiff2.differentiableAt (hU.mem_nhds hτ)).hasDerivAt
    have heq := hODE τ hτ
    rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
    rwa [heq] at h0
  have hkin : HasDerivAt (fun t : ℝ ↦ 1 / 2 * deriv κ t ^ 2)
      (1 / 2 * (2 * deriv κ τ * (4 * κ τ ^ 2))) τ := by
    simpa [mul_assoc] using (hdκ.pow 2).const_mul (1 / 2 : ℝ)
  have hpot : HasDerivAt (fun t : ℝ ↦ 4 / 3 * κ t ^ 3)
      (4 / 3 * (3 * κ τ ^ 2 * deriv κ τ)) τ := by
    simpa [mul_assoc] using (hκ.pow 3).const_mul (4 / 3 : ℝ)
  have hE : HasDerivAt (curvatureMechanicalEnergy κ)
      (1 / 2 * (2 * deriv κ τ * (4 * κ τ ^ 2)) - 4 / 3 * (3 * κ τ ^ 2 * deriv κ τ)) τ := by
    have hfun : curvatureMechanicalEnergy κ =
        fun t : ℝ ↦ 1 / 2 * deriv κ t ^ 2 - 4 / 3 * κ t ^ 3 :=
      funext (curvatureMechanicalEnergy_apply κ)
    rw [hfun]
    exact hkin.sub hpot
  rw [hE.deriv]
  ring

/-- **Integrated first integral / energy conservation (`Blowup-PRL/main.tex:282`)**:
for any $C^2$ solution of $\kappa''(\tau) = 4 \kappa(\tau)^2$ on an open interval $U$ containing $0$
and $\tau$,
$$\kappa'(\tau)^2 = \kappa'(0)^2 + \frac{8}{3} \kappa(\tau)^3 - \frac{8}{3} \kappa(0)^3
  = C + \frac{8}{3} \kappa(\tau)^3,$$
where $C = \kappa'(0)^2 - \frac{8}{3} \kappa(0)^3$ (`Blowup-PRL/main.tex:280-283, 289`). -/
theorem curvature_first_integral {κ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hODE : SatisfiesCurvatureODEOn κ U)
    (hdiff1 : DifferentiableOn ℝ κ U)
    (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (h0 : (0 : ℝ) ∈ U) {τ : ℝ} (hτ : τ ∈ U) :
    deriv κ τ ^ 2 = curvatureEnergyConstant (κ 0) (deriv κ 0) + 8 / 3 * κ τ ^ 3 := by
  have hEdiff : DifferentiableOn ℝ (curvatureMechanicalEnergy κ) U := by
    have hfun : curvatureMechanicalEnergy κ =
        fun t : ℝ ↦ 1 / 2 * deriv κ t ^ 2 - 4 / 3 * κ t ^ 3 :=
      funext (curvatureMechanicalEnergy_apply κ)
    rw [hfun]
    intro t ht
    exact (((hdiff2 t ht).pow 2).const_mul (1 / 2 : ℝ)).sub
      (((hdiff1 t ht).pow 3).const_mul (4 / 3 : ℝ))
  have hconst : curvatureMechanicalEnergy κ τ = curvatureMechanicalEnergy κ 0 :=
    hU.is_const_of_deriv_eq_zero hconv.isPreconnected hEdiff
      (fun t ht ↦ deriv_curvatureMechanicalEnergy_eq_zero hU hODE hdiff1 hdiff2 ht) hτ h0
  simp only [curvatureMechanicalEnergy_apply, curvatureEnergyConstant_apply] at hconst ⊢
  linarith

/-- Along any solution of $\kappa'' = 4 \kappa^2$ on a convex set $U$ containing $0$,
$\kappa'$ is monotone nondecreasing on $U$, and if $\kappa'(0) > 0$, then
$\kappa'(\tau) > 0$ for all $\tau \in U \cap [0, \infty)$ and $\kappa$ is strictly increasing on
$U \cap [0, \infty)$ (`Blowup-PRL/main.tex:276-277`). -/
theorem curvature_deriv_pos_and_strictMono {κ : ℝ → ℝ} {U : Set ℝ}
    (hconv : Convex ℝ U)
    (hODE : SatisfiesCurvatureODEOn κ U)
    (hdiff1 : DifferentiableOn ℝ κ U)
    (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (h0 : (0 : ℝ) ∈ U) (hd0 : 0 < deriv κ 0) :
    (∀ τ ∈ U, 0 ≤ τ → 0 < deriv κ τ) ∧ StrictMonoOn κ (U ∩ Ici 0) := by
  rw [satisfiesCurvatureODEOn_iff] at hODE
  have hdmono : MonotoneOn (deriv κ) U := by
    refine monotoneOn_of_deriv_nonneg hconv hdiff2.continuousOn
      (hdiff2.mono interior_subset) (fun t ht ↦ ?_)
    have heq := hODE t (interior_subset ht)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
    rw [heq]
    positivity
  have hpos : ∀ τ ∈ U, 0 ≤ τ → 0 < deriv κ τ := by
    intro τ hτ hτ0
    exact lt_of_lt_of_le hd0 (hdmono h0 hτ hτ0)
  have hsm : StrictMonoOn κ (U ∩ Ici 0) := by
    refine strictMonoOn_of_deriv_pos (hconv.inter (convex_Ici 0))
      (hdiff1.mono inter_subset_left).continuousOn fun t ht ↦ ?_
    have ht' : t ∈ U ∩ Ici 0 := interior_subset ht
    exact hpos t ht'.1 ht'.2
  exact ⟨hpos, hsm⟩

/-- **Second integration / quadrature identity (`Blowup-PRL/main.tex:287`)**:
for any $C^2$ solution $\kappa$ of $\kappa'' = 4 \kappa^2$ on an open interval
$U \supseteq [0, \tau]$ ($\tau \ge 0$) with $\kappa'(0) > 0$,
$$\int_{\kappa(0)}^{\kappa(\tau)} \frac{d\kappa}{\sqrt{C + \frac{8}{3}\kappa^3}} = \tau.$$ -/
theorem curvature_quadrature_eq {κ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hODE : SatisfiesCurvatureODEOn κ U)
    (hdiff1 : DifferentiableOn ℝ κ U)
    (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hIcc : Icc 0 τ ⊆ U)
    (hd0 : 0 < deriv κ 0) :
    (∫ u in κ 0..κ τ, 1 / Real.sqrt (curvatureEnergyConstant (κ 0) (deriv κ 0) + 8 / 3 * u ^ 3)) =
      τ := by
  have h0U : (0 : ℝ) ∈ U := hIcc ⟨le_rfl, hτ0⟩
  obtain ⟨hdpos, _⟩ := curvature_deriv_pos_and_strictMono hconv hODE hdiff1 hdiff2 h0U hd0
  have hIcc' : uIcc 0 τ ⊆ U := by simpa [uIcc_of_le hτ0] using hIcc
  have hchain : ∀ t ∈ uIcc 0 τ,
      (1 / Real.sqrt (curvatureEnergyConstant (κ 0) (deriv κ 0) + 8 / 3 * κ t ^ 3)) *
        deriv κ t = 1 := by
    intro t ht
    have htU : t ∈ U := hIcc' ht
    have ht0 : 0 ≤ t := (uIcc_of_le hτ0 ▸ ht).1
    have hdt_pos : 0 < deriv κ t := hdpos t htU ht0
    have hE := curvature_first_integral hU hconv hODE hdiff1 hdiff2 h0U htU
    rw [← hE, Real.sqrt_sq hdt_pos.le, one_div_mul_cancel hdt_pos.ne']
  have hcomp' := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := τ) (f := κ) (f' := deriv κ)
    (g := fun u : ℝ ↦
      1 / Real.sqrt (curvatureEnergyConstant (κ 0) (deriv κ 0) + 8 / 3 * u ^ 3))
    (fun t ht ↦ (hdiff1.differentiableAt (hU.mem_nhds (hIcc' ht))).hasDerivAt)
    (hdiff2.continuousOn.mono hIcc')
    (by
      rintro _ ⟨t, ht, rfl⟩
      have htU : t ∈ U := hIcc' ht
      have ht0 : 0 ≤ t := (uIcc_of_le hτ0 ▸ ht).1
      have hdt_pos : 0 < deriv κ t := hdpos t htU ht0
      have hE := curvature_first_integral hU hconv hODE hdiff1 hdiff2 h0U htU
      have hpos_rad :
          0 < curvatureEnergyConstant (κ 0) (deriv κ 0) + 8 / 3 * κ t ^ 3 := by
        rw [← hE]
        positivity
      exact ContinuousAt.continuousWithinAt
        (continuousAt_const.div (Continuous.continuousAt (by fun_prop))
          (Real.sqrt_pos.mpr hpos_rad).ne'))
  rw [← hcomp']
  have hcongr : (∫ t in (0 : ℝ)..τ,
      ((fun u : ℝ ↦ 1 / Real.sqrt (curvatureEnergyConstant (κ 0) (deriv κ 0) + 8 / 3 * u ^ 3)) ∘
        κ) t * deriv κ t) = ∫ _ in (0 : ℝ)..τ, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ hchain t ht
  rw [hcongr]
  simp

end Papers.arxiv_2107_14215
