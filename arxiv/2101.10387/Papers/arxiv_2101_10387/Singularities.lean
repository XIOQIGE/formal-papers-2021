module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.Surface.PlanarFoliation
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Papers.arxiv_2101_10387.AngleFields

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Card

/-!
# Singularity Classification, Winding Index, and Mildly Degenerate Portraits

Anisotropy--shear map $(\phi, \psi)$, nondegenerate right-handed and left-handed singularities on
the isotropic set $I$, local $C^1$ chart and isolation via the Inverse Function Theorem, foliation
winding index $\pm 1/2$ on small physical circles, $1$-pronged vs.\ $3$-pronged radial separatrix
classification, confocal-parabola and $3$-prong first integrals, vertical-reflection conjugacy
on the canonical $1$- and $3$-prong portraits, and mildly degenerate tangential contour models.

## Main declarations

* `Papers.arxiv_2101_10387.phiPsiMap`, `Papers.arxiv_2101_10387.gradPhi`,
  `Papers.arxiv_2101_10387.gradPsi`, `Papers.arxiv_2101_10387.singularityJacobianDet`,
  `Papers.arxiv_2101_10387.IsNondegenerateSingularity`,
  `Papers.arxiv_2101_10387.IsRightHandedSingularity`,
  `Papers.arxiv_2101_10387.IsLeftHandedSingularity`.
* `Papers.arxiv_2101_10387.phiPsiFDerivEquiv`,
  `Papers.arxiv_2101_10387.exists_localChart_of_isNondegenerateSingularity`,
  `Papers.arxiv_2101_10387.exists_isolated_nhds_of_isNondegenerateSingularity`,
  `Papers.arxiv_2101_10387.exists_phiPsi_circle_lift`.
* `Papers.arxiv_2101_10387.exists_physical_circle_lift_of_isRightHandedSingularity`,
  `Papers.arxiv_2101_10387.exists_physical_circle_lift_of_isLeftHandedSingularity`,
  `Papers.arxiv_2101_10387.exists_radial_direction_of_isRightHandedSingularity`,
  `Papers.arxiv_2101_10387.exists_three_radial_directions_of_isLeftHandedSingularity`,
  `Papers.arxiv_2101_10387.ncard_rightHandedProngSet`,
  `Papers.arxiv_2101_10387.ncard_leftHandedProngSet`,
  `Papers.arxiv_2101_10387.rightHandedFirstIntegral`,
  `Papers.arxiv_2101_10387.leftHandedFirstIntegral`,
  `Papers.arxiv_2101_10387.deriv_rightHandedFirstIntegral_reflect_along_thetaMinus`,
  `Papers.arxiv_2101_10387.deriv_leftHandedFirstIntegral_reflect_along_thetaMinus`,
  `Papers.arxiv_2101_10387.exists_halfAngleLift_linear`.
* `Papers.arxiv_2101_10387.tangentialRightModel`,
  `Papers.arxiv_2101_10387.tangentialLeftModel`,
  `Papers.arxiv_2101_10387.tangentialNoncrossingModel`,
  `Papers.arxiv_2101_10387.tangentialModels_nonvanishing_gradients_at_zero`.

## Source correspondence

Corresponds to `optimize_stretching_012531.tex`
(`arXiv:2101.10387v1`): Section 4 (``, lines 558--654) and Appendix E
(``, lines 1581--1654), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_10387

open EuclideanGeometry Filter Real Set Topology TopologicalSpace
open scoped ContDiff EuclideanGeometry InnerProductSpace Real

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]; ring

private lemma norm_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
  rw [← norm_sq_fin_two, Real.sqrt_sq (norm_nonneg u)]

private lemma planarPoint_eq_smul_add_smul (x y : ℝ) :
    planarPoint x y = x • planarPoint 1 0 + y • planarPoint 0 1 := by apply planar_ext <;> simp

private lemma vec_eq_smul_add_smul (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • planarPoint 1 0 + v 1 • planarPoint 0 1 := by apply planar_ext <;> simp

private lemma continuous_planar_of_coords {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun α ↦ planarPoint (f α) (g α)) :=
  continuous_planarPoint.comp (hf.prodMk hg)

private lemma continuous_unitDir : Continuous unitDir := by
  rw [funext unitDir_def]; exact continuous_planar_of_coords continuous_cos continuous_sin

/-! ### Section 1: Anisotropy–Shear Map, Gradients, and Nondegenerate Singularities -/

section PhiPsiAndPredicates
section
variable (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))

/-- Planar anisotropy--shear map $p \mapsto (\phi(p), \psi(p))$. -/
noncomputable def phiPsiMap : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (stretchingPhi F p) (stretchingPsi F p)

/-- Definitional unfolding of `phiPsiMap`. -/
theorem phiPsiMap_def : phiPsiMap F p = planarPoint (stretchingPhi F p) (stretchingPsi F p) := by
  rfl

/-- First coordinate of `phiPsiMap F p`. -/
@[simp, grind =] theorem phiPsiMap_apply_zero : phiPsiMap F p 0 = stretchingPhi F p := by
  simp [phiPsiMap_def]

/-- Second coordinate of `phiPsiMap F p`. -/
@[simp, grind =] theorem phiPsiMap_apply_one : phiPsiMap F p 1 = stretchingPsi F p := by
  simp [phiPsiMap_def]

/-- Euclidean gradient $\nabla \phi(p) = (\partial_x \phi(p), \partial_y \phi(p))$. -/
noncomputable def gradPhi : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (fderiv ℝ (stretchingPhi F) p (planarPoint 1 0))
    (fderiv ℝ (stretchingPhi F) p (planarPoint 0 1))

/-- Definitional unfolding of `gradPhi`. -/
theorem gradPhi_def : gradPhi F p = planarPoint (fderiv ℝ (stretchingPhi F) p (planarPoint 1 0))
    (fderiv ℝ (stretchingPhi F) p (planarPoint 0 1)) := by rfl

/-- First coordinate of `gradPhi F p`. -/
@[simp, grind =] theorem gradPhi_apply_zero :
    gradPhi F p 0 = fderiv ℝ (stretchingPhi F) p (planarPoint 1 0) := by simp [gradPhi_def]

/-- Second coordinate of `gradPhi F p`. -/
@[simp, grind =] theorem gradPhi_apply_one :
    gradPhi F p 1 = fderiv ℝ (stretchingPhi F) p (planarPoint 0 1) := by simp [gradPhi_def]

/-- Euclidean gradient $\nabla \psi(p) = (\partial_x \psi(p), \partial_y \psi(p))$. -/
noncomputable def gradPsi : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (fderiv ℝ (stretchingPsi F) p (planarPoint 1 0))
    (fderiv ℝ (stretchingPsi F) p (planarPoint 0 1))

/-- Definitional unfolding of `gradPsi`. -/
theorem gradPsi_def : gradPsi F p = planarPoint (fderiv ℝ (stretchingPsi F) p (planarPoint 1 0))
    (fderiv ℝ (stretchingPsi F) p (planarPoint 0 1)) := by rfl

/-- First coordinate of `gradPsi F p`. -/
@[simp, grind =] theorem gradPsi_apply_zero :
    gradPsi F p 0 = fderiv ℝ (stretchingPsi F) p (planarPoint 1 0) := by simp [gradPsi_def]

/-- Second coordinate of `gradPsi F p`. -/
@[simp, grind =] theorem gradPsi_apply_one :
    gradPsi F p 1 = fderiv ℝ (stretchingPsi F) p (planarPoint 0 1) := by simp [gradPsi_def]

/-- Singularity Jacobian determinant $\det \frac{\partial(\phi,\psi)}{\partial(x,y)}\big|_p$. -/
noncomputable def singularityJacobianDet : ℝ :=
  gradPhi F p 0 * gradPsi F p 1 - gradPhi F p 1 * gradPsi F p 0

/-- Definitional unfolding of `singularityJacobianDet`. -/
theorem singularityJacobianDet_def : singularityJacobianDet F p =
    gradPhi F p 0 * gradPsi F p 1 - gradPhi F p 1 * gradPsi F p 0 := by rfl

/-- Directional derivative of `stretchingPhi F` at `p` as inner product with `gradPhi F p`. -/
theorem fderiv_stretchingPhi_apply (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (stretchingPhi F) p v = ⟪gradPhi F p, v⟫_ℝ := by
  conv_lhs => rw [vec_eq_smul_add_smul v]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_fin_two, gradPhi_apply_zero,
    gradPhi_apply_one]; ring

/-- Directional derivative of `stretchingPsi F` at `p` as inner product with `gradPsi F p`. -/
theorem fderiv_stretchingPsi_apply (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (stretchingPsi F) p v = ⟪gradPsi F p, v⟫_ℝ := by
  conv_lhs => rw [vec_eq_smul_add_smul v]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_fin_two, gradPsi_apply_zero,
    gradPsi_apply_one]; ring
end

/-- Under `ContDiffOn ℝ 2 F Ω`, `phiPsiMap F` is $C^1$-smooth on `Ω`. -/
theorem contDiffOn_phiPsiMap {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (phiPsiMap F) Ω := by
  refine (((contDiffOn_stretchingPhi hF).smul (contDiffOn_const (c := planarPoint 1 0))).add
    ((contDiffOn_stretchingPsi hF).smul (contDiffOn_const (c := planarPoint 0 1)))).congr
    fun p _ ↦ by rw [phiPsiMap_def, planarPoint_eq_smul_add_smul]; rfl

/-- Characterization of `isotropicSet Ω F` as the zero set of `phiPsiMap F` in `Ω`. -/
theorem mem_isotropicSet_iff_phiPsiMap_eq_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ isotropicSet Ω F ↔ p ∈ Ω ∧ phiPsiMap F p = 0 := by
  rw [mem_isotropicSet_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨hφ, hψ⟩ ↦ planar_ext (by simp [hφ]) (by simp [hψ]),
    fun h0 ↦ ⟨by simpa using congrArg (· 0) h0, by simpa using congrArg (· 1) h0⟩⟩

/-- Characterization of `remainingSet Ω F` via `phiPsiMap F p ≠ 0`. -/
theorem mem_remainingSet_iff_phiPsiMap_ne_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ remainingSet Ω F ↔ p ∈ Ω ∧ phiPsiMap F p ≠ 0 := by
  rw [remainingSet_def, Set.mem_sdiff, mem_isotropicSet_iff_phiPsiMap_eq_zero]; tauto

private lemma hasFDerivAt_phiPsiMap_of_differentiableAt
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ (stretchingPhi F) p) (hψ : DifferentiableAt ℝ (stretchingPsi F) p) :
    HasFDerivAt (phiPsiMap F) ((fderiv ℝ (stretchingPhi F) p).smulRight (planarPoint 1 0) +
      (fderiv ℝ (stretchingPsi F) p).smulRight (planarPoint 0 1)) p := by
  rw [show phiPsiMap F = fun q ↦ stretchingPhi F q • planarPoint 1 0 +
      stretchingPsi F q • planarPoint 0 1 from
    funext fun q ↦ by rw [phiPsiMap_def, planarPoint_eq_smul_add_smul]]
  exact (hφ.hasFDerivAt.smul_const _).add (hψ.hasFDerivAt.smul_const _)

/-- Fréchet derivative of `phiPsiMap F` at `p` expressed via `gradPhi` and `gradPsi`. -/
theorem fderiv_phiPsiMap_apply {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ (stretchingPhi F) p)
    (hψ : DifferentiableAt ℝ (stretchingPsi F) p) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (phiPsiMap F) p v = planarPoint ⟪gradPhi F p, v⟫_ℝ ⟪gradPsi F p, v⟫_ℝ := by
  rw [(hasFDerivAt_phiPsiMap_of_differentiableAt hφ hψ).fderiv]
  apply planar_ext <;> simp [fderiv_stretchingPhi_apply, fderiv_stretchingPsi_apply]

/-- Linear determinant of `fderiv ℝ (phiPsiMap F) p` equals `singularityJacobianDet F p`. -/
theorem det_fderiv_phiPsiMap_eq_singularityJacobianDet
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ (stretchingPhi F) p) (hψ : DifferentiableAt ℝ (stretchingPsi F) p) :
    LinearMap.det (fderiv ℝ (phiPsiMap F) p).toLinearMap = singularityJacobianDet F p := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = planarPoint 1 0 := by apply planar_ext <;> simp [b]
  have hb1 : b 1 = planarPoint 0 1 := by apply planar_ext <;> simp [b]
  have hrepr : ∀ (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), b.repr w i = w i := fun _ _ ↦ by
    simp [b]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, hb0, hb1,
    fderiv_phiPsiMap_apply hφ hψ, planarPoint_apply_zero, planarPoint_apply_one, inner_fin_two,
    singularityJacobianDet_def]; ring

section
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
  (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))

/-- A point $p \in I$ is a **nondegenerate singularity** if $\det D(\phi, \psi)(p) \ne 0$. -/
def IsNondegenerateSingularity : Prop := p ∈ isotropicSet Ω F ∧ singularityJacobianDet F p ≠ 0

/-- Definitional unfolding of `IsNondegenerateSingularity`. -/
theorem isNondegenerateSingularity_def : IsNondegenerateSingularity Ω F p =
    (p ∈ isotropicSet Ω F ∧ singularityJacobianDet F p ≠ 0) := by rfl

/-- Characterization of `IsNondegenerateSingularity`. -/
@[simp, grind =] theorem isNondegenerateSingularity_iff : IsNondegenerateSingularity Ω F p ↔
    p ∈ isotropicSet Ω F ∧ singularityJacobianDet F p ≠ 0 := by rfl

/-- A point $p \in I$ is a **right-handed singularity** ($1$-pronged) if
$\det D(\phi, \psi)(p) > 0$. -/
def IsRightHandedSingularity : Prop := p ∈ isotropicSet Ω F ∧ 0 < singularityJacobianDet F p

/-- Definitional unfolding of `IsRightHandedSingularity`. -/
theorem isRightHandedSingularity_def : IsRightHandedSingularity Ω F p =
    (p ∈ isotropicSet Ω F ∧ 0 < singularityJacobianDet F p) := by rfl

/-- Characterization of `IsRightHandedSingularity`. -/
@[simp, grind =] theorem isRightHandedSingularity_iff : IsRightHandedSingularity Ω F p ↔
    p ∈ isotropicSet Ω F ∧ 0 < singularityJacobianDet F p := by rfl

/-- A point $p \in I$ is a **left-handed singularity** ($3$-pronged) if
$\det D(\phi, \psi)(p) < 0$. -/
def IsLeftHandedSingularity : Prop := p ∈ isotropicSet Ω F ∧ singularityJacobianDet F p < 0

/-- Definitional unfolding of `IsLeftHandedSingularity`. -/
theorem isLeftHandedSingularity_def : IsLeftHandedSingularity Ω F p =
    (p ∈ isotropicSet Ω F ∧ singularityJacobianDet F p < 0) := by rfl

/-- Characterization of `IsLeftHandedSingularity`. -/
@[simp, grind =] theorem isLeftHandedSingularity_iff : IsLeftHandedSingularity Ω F p ↔
    p ∈ isotropicSet Ω F ∧ singularityJacobianDet F p < 0 := by rfl

/-- Every nondegenerate singularity is either right-handed or left-handed. -/
theorem isNondegenerateSingularity_iff_rightHanded_or_leftHanded :
    IsNondegenerateSingularity Ω F p ↔
      IsRightHandedSingularity Ω F p ∨ IsLeftHandedSingularity Ω F p := by
  simp only [isNondegenerateSingularity_iff, isRightHandedSingularity_iff,
    isLeftHandedSingularity_iff, ne_iff_lt_or_gt]; tauto

/-- Right-handed and left-handed singularities are mutually exclusive. -/
theorem not_rightHanded_and_leftHanded :
    ¬ (IsRightHandedSingularity Ω F p ∧ IsLeftHandedSingularity Ω F p) := by
  rintro ⟨⟨_, hpos⟩, ⟨_, hneg⟩⟩; linarith
end
end PhiPsiAndPredicates

/-! ### Section 2: Geometric Consequences and Local $C^1$ Chart (Inverse Function Theorem) -/

section NondegeneracyConsequences
section
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}

/-- Nondegeneracy precludes $\nabla \phi(p) = 0$. -/
theorem gradPhi_ne_zero_of_isNondegenerateSingularity (hp : IsNondegenerateSingularity Ω F p) :
    gradPhi F p ≠ 0 := fun h0 ↦ hp.2 <| by
  rw [singularityJacobianDet_def, show gradPhi F p 0 = 0 by simp [h0],
    show gradPhi F p 1 = 0 by simp [h0]]; ring

/-- Nondegeneracy precludes $\nabla \psi(p) = 0$. -/
theorem gradPsi_ne_zero_of_isNondegenerateSingularity (hp : IsNondegenerateSingularity Ω F p) :
    gradPsi F p ≠ 0 := fun h0 ↦ hp.2 <| by
  rw [singularityJacobianDet_def, show gradPsi F p 0 = 0 by simp [h0],
    show gradPsi F p 1 = 0 by simp [h0]]; ring

/-- Nondegeneracy precludes $p$ being a critical point of $\phi$. -/
theorem fderiv_stretchingPhi_ne_zero_of_isNondegenerateSingularity
    (hp : IsNondegenerateSingularity Ω F p) : fderiv ℝ (stretchingPhi F) p ≠ 0 := fun h0 ↦
  gradPhi_ne_zero_of_isNondegenerateSingularity hp (planar_ext (by simp [h0]) (by simp [h0]))

/-- Nondegeneracy precludes $p$ being a critical point of $\psi$. -/
theorem fderiv_stretchingPsi_ne_zero_of_isNondegenerateSingularity
    (hp : IsNondegenerateSingularity Ω F p) : fderiv ℝ (stretchingPsi F) p ≠ 0 := fun h0 ↦
  gradPsi_ne_zero_of_isNondegenerateSingularity hp (planar_ext (by simp [h0]) (by simp [h0]))

/-- Nondegeneracy precludes $\phi$ having a local extremum at $p$. -/
theorem not_isLocalExtr_stretchingPhi_of_isNondegenerateSingularity
    (hp : IsNondegenerateSingularity Ω F p) : ¬ IsLocalExtr (stretchingPhi F) p :=
  fun hextr ↦ fderiv_stretchingPhi_ne_zero_of_isNondegenerateSingularity hp hextr.fderiv_eq_zero

/-- Nondegeneracy precludes $\psi$ having a local extremum at $p$. -/
theorem not_isLocalExtr_stretchingPsi_of_isNondegenerateSingularity
    (hp : IsNondegenerateSingularity Ω F p) : ¬ IsLocalExtr (stretchingPsi F) p :=
  fun hextr ↦ fderiv_stretchingPsi_ne_zero_of_isNondegenerateSingularity hp hextr.fderiv_eq_zero

/-- Nondegeneracy precludes $\phi$ being constant on a neighborhood of $p$. -/
theorem not_eventuallyEq_const_stretchingPhi_of_isNondegenerateSingularity
    (hp : IsNondegenerateSingularity Ω F p) (c : ℝ) :
    ¬ (stretchingPhi F =ᶠ[𝓝 p] Function.const _ c) := fun hc ↦
  not_isLocalExtr_stretchingPhi_of_isNondegenerateSingularity hp <| Or.inl <| by
    filter_upwards [hc] with q hq; rw [hq, hc.eq_of_nhds]; exact le_rfl

/-- Nondegeneracy precludes $\psi$ being constant on a neighborhood of $p$. -/
theorem not_eventuallyEq_const_stretchingPsi_of_isNondegenerateSingularity
    (hp : IsNondegenerateSingularity Ω F p) (c : ℝ) :
    ¬ (stretchingPsi F =ᶠ[𝓝 p] Function.const _ c) := fun hc ↦
  not_isLocalExtr_stretchingPsi_of_isNondegenerateSingularity hp <| Or.inl <| by
    filter_upwards [hc] with q hq; rw [hq, hc.eq_of_nhds]; exact le_rfl

/-- Transverse intersection at a nondegenerate singularity: $\nabla \phi(p)$ and $\nabla \psi(p)$
are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_gradPhi_gradPsi (hp : IsNondegenerateSingularity Ω F p) :
    LinearIndependent ℝ ![gradPhi F p, gradPsi F p] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have h0 : c 0 * gradPhi F p 0 + c 1 * gradPsi F p 0 = 0 := by simpa using congrArg (· 0) hc
  have h1 : c 0 * gradPhi F p 1 + c 1 * gradPsi F p 1 = 0 := by simpa using congrArg (· 1) hc
  have hc0 : c 0 * singularityJacobianDet F p = 0 := by
    rw [singularityJacobianDet_def]; linear_combination gradPsi F p 1 * h0 - gradPsi F p 0 * h1
  have hc1 : c 1 * singularityJacobianDet F p = 0 := by
    rw [singularityJacobianDet_def]; linear_combination -gradPhi F p 1 * h0 + gradPhi F p 0 * h1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hp.2
  · exact (mul_eq_zero.mp hc1).resolve_right hp.2
end

/-- Explicit Cramer continuous linear equivalence inverting `fderiv ℝ (phiPsiMap F) p` whenever
`singularityJacobianDet F p ≠ 0`. -/
noncomputable def phiPsiFDerivEquiv (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (hdet : singularityJacobianDet F p ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ planarPoint ⟪gradPhi F p, v⟫_ℝ ⟪gradPsi F p, v⟫_ℝ
      map_add' := fun u v ↦ by apply planar_ext <;> simp [inner_add_right]
      map_smul' := fun c v ↦ by apply planar_ext <;> simp [inner_smul_right]
      invFun := fun w ↦ (singularityJacobianDet F p)⁻¹ • planarPoint
        (gradPsi F p 1 * w 0 - gradPhi F p 1 * w 1) (-gradPsi F p 0 * w 0 + gradPhi F p 0 * w 1)
      left_inv := fun v ↦ by
        apply planar_ext <;> simp only [inner_fin_two, planarPoint_apply_zero,
          planarPoint_apply_one, PiLp.smul_apply, smul_eq_mul] <;>
          rw [inv_mul_eq_div, div_eq_iff hdet, singularityJacobianDet_def] <;> ring
      right_inv := fun w ↦ by
        apply planar_ext <;> simp only [inner_fin_two, planarPoint_apply_zero,
          planarPoint_apply_one, PiLp.smul_apply, smul_eq_mul]
        · calc _ = (singularityJacobianDet F p)⁻¹ *
              ((gradPhi F p 0 * gradPsi F p 1 - gradPhi F p 1 * gradPsi F p 0) * w 0) := by ring
            _ = w 0 := by rw [← singularityJacobianDet_def, inv_mul_cancel_left₀ hdet]
        · calc _ = (singularityJacobianDet F p)⁻¹ *
              ((gradPhi F p 0 * gradPsi F p 1 - gradPhi F p 1 * gradPsi F p 0) * w 1) := by ring
            _ = w 1 := by rw [← singularityJacobianDet_def, inv_mul_cancel_left₀ hdet] }

/-- Forward evaluation of `phiPsiFDerivEquiv`. -/
@[simp, grind =] theorem phiPsiFDerivEquiv_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (hdet : singularityJacobianDet F p ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    phiPsiFDerivEquiv F p hdet v = planarPoint ⟪gradPhi F p, v⟫_ℝ ⟪gradPsi F p, v⟫_ℝ := by rfl

section
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}

/-- At a nondegenerate singularity of a $C^2$ map `F`, `phiPsiMap F` has invertible Fréchet
derivative `phiPsiFDerivEquiv F p hp.2`. -/
theorem hasFDerivAt_phiPsiMap_of_isNondegenerateSingularity (hF : ContDiffOn ℝ 2 F Ω)
    (hp : IsNondegenerateSingularity Ω F p) :
    HasFDerivAt (phiPsiMap F)
      (phiPsiFDerivEquiv F p ((isNondegenerateSingularity_iff Ω F p).mp hp).2 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) p := by
  have hpΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 p :=
    Ω.isOpen.mem_nhds ((isNondegenerateSingularity_iff Ω F p).mp hp).1.1
  have hφ := ((contDiffOn_stretchingPhi hF).contDiffAt hpΩ).differentiableAt one_ne_zero
  have hψ := ((contDiffOn_stretchingPsi hF).contDiffAt hpΩ).differentiableAt one_ne_zero
  refine (hasFDerivAt_phiPsiMap_of_differentiableAt hφ hψ).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [fderiv_stretchingPhi_apply, fderiv_stretchingPsi_apply]

/-- **Local $C^1$ $(\phi, \psi)$-chart theorem**: around any nondegenerate singularity $p \in I$
of a $C^2$ planar map `F`, `phiPsiMap F` restricts to an `OpenPartialHomeomorph` inside `Ω`
mapping `p` to `0` with $C^1$-smooth inverse on its target. -/
theorem exists_localChart_of_isNondegenerateSingularity (hF : ContDiffOn ℝ 2 F Ω)
    (hp : IsNondegenerateSingularity Ω F p) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      p ∈ e.source ∧ e.source ⊆ Ω ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target ∧
        (∀ q ∈ e.source, e q = phiPsiMap F q) ∧ ContDiffOn ℝ 1 e.symm e.target := by
  have hf : ContDiffAt ℝ 1 (phiPsiMap F) p :=
    (contDiffOn_phiPsiMap hF).contDiffAt (Ω.isOpen.mem_nhds hp.1.1)
  have hf' := hasFDerivAt_phiPsiMap_of_isNondegenerateSingularity hF hp
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  have hni : (1 : ℕ∞ω) ≠ ∞ := by decide
  let e₀ := hf.toOpenPartialHomeomorph (phiPsiMap F) hf' hn
  let e₁ := e₀.restrContDiff ℝ 1 hni
  let e := e₁.restrOpen (Ω : Set (EuclideanSpace ℝ (Fin 2))) Ω.isOpen
  have hp0 : phiPsiMap F p = 0 := ((mem_isotropicSet_iff_phiPsiMap_eq_zero Ω F p).mp hp.1).2
  have hleft : e₀.symm (e₀ p) = p := e₀.left_inv (hf.mem_toOpenPartialHomeomorph_source hf' hn)
  have hsymm_at : ContDiffAt ℝ 1 e₀.symm (e₀ p) :=
    e₀.contDiffAt_symm (hf.image_mem_toOpenPartialHomeomorph_target hf' hn)
      (by rw [hleft]; exact hf') (by rw [hleft]; exact hf)
  have hp_src : p ∈ e.source :=
    ⟨⟨hf.mem_toOpenPartialHomeomorph_source hf' hn, hf, hsymm_at⟩, hp.1.1⟩
  refine ⟨e, hp_src, inter_subset_right, ?_, fun _ _ ↦ rfl,
    (e₀.contDiffOn_restrContDiff_target ℝ hni).mono (by
      rw [show e.target = e₁.target ∩ e₁.symm ⁻¹' (Ω : Set _) from rfl]; exact inter_subset_left)⟩
  simpa [e, e₁, e₀, hp0] using e.mapsTo hp_src

/-- Every nondegenerate singularity $p \in I$ is an isolated point of `isotropicSet Ω F`. -/
theorem exists_isolated_nhds_of_isNondegenerateSingularity (hF : ContDiffOn ℝ 2 F Ω)
    (hp : IsNondegenerateSingularity Ω F p) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧ U ∩ isotropicSet Ω F = {p} ∧ U \ {p} ⊆ remainingSet Ω F := by
  rcases exists_localChart_of_isNondegenerateSingularity hF hp with ⟨e, hp_src, hsub, _, he_eq, _⟩
  have hiso : e.source ∩ isotropicSet Ω F = {p} := Set.ext fun q ↦
    ⟨fun ⟨hq_src, hq_iso⟩ ↦ e.injOn hq_src hp_src <| by
      rw [he_eq q hq_src, he_eq p hp_src, ((mem_isotropicSet_iff_phiPsiMap_eq_zero Ω F q).mp
        hq_iso).2, ((mem_isotropicSet_iff_phiPsiMap_eq_zero Ω F p).mp hp.1).2],
      fun hqp ↦ (mem_singleton_iff.mp hqp) ▸ ⟨hp_src, hp.1⟩⟩
  exact ⟨e.source, e.open_source, hp_src, hsub, hiso, fun q ⟨hq_src, hqp⟩ ↦
    ⟨hsub hq_src, fun hq_iso ↦ hqp (mem_singleton_iff.mp (hiso ▸ ⟨hq_src, hq_iso⟩))⟩⟩

/-- **Small $(\phi, \psi)$-disk lift**: around any nondegenerate singularity $p \in I$ of a $C^2$
planar map `F`, there exist `r > 0` and a $C^1$ right-inverse `g` of `phiPsiMap F` on
`Metric.closedBall 0 r` with `g 0 = p` sending nonzero points into `remainingSet Ω F`. -/
theorem exists_phiPsi_circle_lift (hF : ContDiffOn ℝ 2 F Ω)
    (hp : IsNondegenerateSingularity Ω F p) :
    ∃ (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < r ∧ ContDiffOn ℝ 1 g (Metric.closedBall 0 r) ∧ g 0 = p ∧
        ∀ w ∈ Metric.closedBall 0 r,
          g w ∈ Ω ∧ phiPsiMap F (g w) = w ∧ (w ≠ 0 → g w ∈ remainingSet Ω F) := by
  rcases exists_localChart_of_isNondegenerateSingularity hF hp with
    ⟨e, hp_src, hsub, h0_tgt, he_eq, hsymm⟩
  rcases Metric.nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds h0_tgt) with ⟨r, hr, hball⟩
  have hep : e p = 0 := by
    rw [he_eq p hp_src, ((mem_isotropicSet_iff_phiPsiMap_eq_zero Ω F p).mp hp.1).2]
  refine ⟨r, e.symm, hr, hsymm.mono hball, by rw [← hep, e.left_inv hp_src], fun w hw ↦ ?_⟩
  have hgw_src : e.symm w ∈ e.source := e.map_target (hball hw)
  have hgw_eq : phiPsiMap F (e.symm w) = w := by rw [← he_eq _ hgw_src, e.right_inv (hball hw)]
  exact ⟨hsub hgw_src, hgw_eq, fun hw0 ↦
    (mem_remainingSet_iff_phiPsiMap_ne_zero Ω F _).mpr ⟨hsub hgw_src, hgw_eq.symm ▸ hw0⟩⟩
end
end NondegeneracyConsequences

/-! ### Section 3: Winding Index $\pm 1/2$, $1$- vs.\ $3$-Prong Classification, and Conjugacy -/

section WindingAndProngs

private def HasAngleLiftWithShift (U : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) : Prop :=
  ∃ Φ : ℝ → ℝ, Continuous Φ ∧ (∀ α, unitDir (Φ α) = ‖U α‖⁻¹ • U α) ∧ (∀ α, Φ (α + 2 * π) - Φ α = Δ)

private lemma hasAngleLiftWithShift_of_inner_pos {U V : ℝ → EuclideanSpace ℝ (Fin 2)} {Δ : ℝ}
    (hU_cont : Continuous U) (hV_cont : Continuous V) (hU_per : ∀ α, U (α + 2 * π) = U α)
    (hV_per : ∀ α, V (α + 2 * π) = V α) (hinner : ∀ α, 0 < ⟪U α, V α⟫_ℝ)
    (hV : HasAngleLiftWithShift V Δ) : HasAngleLiftWithShift U Δ := by
  rcases hV with ⟨Φ, hΦ_cont, hΦ_dir, hΦ_shift⟩
  let z : ℝ → ℂ := fun α ↦ (⟪U α, V α⟫_ℝ : ℂ) + ((U α 1 * V α 0 - U α 0 * V α 1 : ℝ) : ℂ) * .I
  have hc := fun (W : ℝ → EuclideanSpace ℝ (Fin 2)) (hW : Continuous W) (i : Fin 2) ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hW
  have hz_cont : Continuous z := (Complex.continuous_ofReal.comp (hU_cont.inner hV_cont)).add
    ((Complex.continuous_ofReal.comp (((hc U hU_cont 1).mul (hc V hV_cont 0)).sub
      ((hc U hU_cont 0).mul (hc V hV_cont 1)))).mul continuous_const)
  have hz_slit : ∀ α, z α ∈ Complex.slitPlane := fun α ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [z] using hinner α))
  let δ : ℝ → ℝ := fun α ↦ Complex.arg (z α)
  have hδ_cont : Continuous δ := continuous_iff_continuousAt.mpr fun α ↦
    (Complex.continuousAt_arg (hz_slit α)).comp hz_cont.continuousAt
  refine ⟨fun α ↦ Φ α + δ α, hΦ_cont.add hδ_cont, fun α ↦ ?_,
    fun α ↦ by dsimp only [δ, z]; rw [hU_per, hV_per]; linarith [hΦ_shift α]⟩
  have hUn : 0 < ‖U α‖ := norm_pos_iff.mpr fun h0 ↦ by simpa [h0] using (hinner α).ne'
  have hVn : 0 < ‖V α‖ := norm_pos_iff.mpr fun h0 ↦ by simpa [h0] using (hinner α).ne'
  have hznorm : ‖z α‖ = ‖U α‖ * ‖V α‖ := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I, inner_fin_two, norm_fin_two (U α),
      norm_fin_two (V α), ← sqrt_mul (by positivity)]; congr 1; ring
  have hVc0 : V α 0 = ‖V α‖ * cos (Φ α) :=
    (inv_mul_eq_iff_eq_mul₀ hVn.ne').mp (by simpa using (congrArg (· 0) (hΦ_dir α)).symm)
  have hVc1 : V α 1 = ‖V α‖ * sin (Φ α) :=
    (inv_mul_eq_iff_eq_mul₀ hVn.ne').mp (by simpa using (congrArg (· 1) (hΦ_dir α)).symm)
  have hcosδ : cos (δ α) = (U α 0 * cos (Φ α) + U α 1 * sin (Φ α)) / ‖U α‖ := by
    rw [Complex.cos_arg (Complex.slitPlane_ne_zero (hz_slit α)), hznorm]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, inner_fin_two, hVc0, hVc1]
    field_simp [hUn.ne', hVn.ne']
  have hsinδ : sin (δ α) = (U α 1 * cos (Φ α) - U α 0 * sin (Φ α)) / ‖U α‖ := by
    rw [Complex.sin_arg, hznorm]
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, hVc0, hVc1]
    field_simp [hUn.ne', hVn.ne']
  apply planar_ext <;> simp only [unitDir_apply_zero, unitDir_apply_one, cos_add, sin_add, hcosδ,
    hsinδ, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div] <;> field_simp [hUn.ne']
  · linear_combination U α 0 * cos_sq_add_sin_sq (Φ α)
  · linear_combination U α 1 * cos_sq_add_sin_sq (Φ α)

private lemma hasAngleLiftWithShift_shearLoop {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) :
    HasAngleLiftWithShift (fun α ↦ planarPoint (cos α + t * sin α) (s * sin α)) (s * (2 * π)) := by
  let S : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun τ α ↦ planarPoint (cos α + τ * sin α) (s * sin α)
  have hS_cont : ∀ τ, Continuous (S τ) := fun _ ↦ continuous_planar_of_coords
    (continuous_cos.add (continuous_const.mul continuous_sin)) (continuous_const.mul continuous_sin)
  have hS_per : ∀ τ α, S τ (α + 2 * π) = S τ α := fun _ _ ↦ by
    apply planar_ext <;> simp [S, cos_add_two_pi, sin_add_two_pi]
  have hbase : HasAngleLiftWithShift (S 0) (s * (2 * π)) := by
    refine ⟨fun α ↦ s * α, continuous_const.mul continuous_id, fun α ↦ ?_, fun α ↦ by ring⟩
    have hn : ‖S 0 α‖ = 1 := by rw [norm_fin_two]; simp [S, mul_pow, hs, cos_sq_add_sin_sq]
    rw [hn, inv_one, one_smul]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> (apply planar_ext <;> simp [S])
  let N : ℕ := Nat.ceil |t| + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let η : ℝ := t / N
  have hη_abs : |η| ≤ 1 := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_one_of_le₀ ((Nat.le_ceil |t|).trans (by exact_mod_cast Nat.le_succ _)) hN_pos.le
  have hstep : ∀ k : ℕ, HasAngleLiftWithShift (S (k * η)) (s * (2 * π)) := fun k ↦ by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      refine hasAngleLiftWithShift_of_inner_pos (hS_cont _) (hS_cont _) (hS_per _) (hS_per _)
        (fun α ↦ ?_) ih
      rw [inner_fin_two]; simp only [S, planarPoint_apply_zero, planarPoint_apply_one,
        Nat.cast_add, Nat.cast_one]
      set u : ℝ := cos α + k * η * sin α
      rw [show (cos α + (k + 1) * η * sin α) * u + s * sin α * (s * sin α) =
          (u + η / 2 * sin α) ^ 2 + (1 - η ^ 2 / 4) * sin α ^ 2 by
        linear_combination sin α ^ 2 * hs]
      have h1 : η ^ 2 ≤ 1 := by nlinarith [abs_le.mp hη_abs]
      by_cases hy : sin α = 0
      · have hu2 : u ^ 2 = 1 := by
          have hcs := cos_sq_add_sin_sq α
          rw [hy, zero_pow two_ne_zero, add_zero] at hcs
          simp only [u, hy, mul_zero, add_zero]; linarith
        rw [hy]; linarith
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (u + η / 2 * sin α)]
  change HasAngleLiftWithShift (S t) (s * (2 * π))
  rw [← mul_div_cancel₀ t hN_pos.ne']; exact hstep N

private lemma hasAngleLiftWithShift_linear {a00 a01 a10 a11 : ℝ}
    {J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hJ : ∀ v, J v = planarPoint (a00 * v 0 + a01 * v 1) (a10 * v 0 + a11 * v 1))
    (hdet : a00 * a11 - a01 * a10 ≠ 0) {s : ℝ} (hs : s ^ 2 = 1)
    (hsdet : 0 < s * (a00 * a11 - a01 * a10)) :
    HasAngleLiftWithShift (fun α ↦ J (unitDir α)) (s * (2 * π)) := by
  have hcol : a00 ≠ 0 ∨ a10 ≠ 0 := by by_contra h; push Not at h; exact hdet (by simp [h.1, h.2])
  set r₀ : ℝ := √(a00 ^ 2 + a10 ^ 2)
  have hr₀ : 0 < r₀ := sqrt_pos.mpr (by rcases hcol with h | h <;> positivity)
  have hr₀_sq : r₀ ^ 2 = a00 ^ 2 + a10 ^ 2 := sq_sqrt (by positivity)
  set β : ℝ := atan2HalfOpen a10 a00
  have hcos : cos β = a00 / r₀ := cos_atan2HalfOpen hcol
  have hsin : sin β = a10 / r₀ := sin_atan2HalfOpen a10 a00
  set b : ℝ := (a00 * a01 + a10 * a11) / r₀
  set d : ℝ := (a00 * a11 - a01 * a10) / r₀
  let W : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ planarPoint (r₀ * cos α + b * sin α) (d * sin α)
  let S : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ planarPoint (cos α + b / r₀ * sin α) (s * sin α)
  have hW_cont : Continuous W := continuous_planar_of_coords
    ((continuous_const.mul continuous_cos).add (continuous_const.mul continuous_sin))
    (continuous_const.mul continuous_sin)
  have hS_cont : Continuous S := continuous_planar_of_coords
    (continuous_cos.add (continuous_const.mul continuous_sin)) (continuous_const.mul continuous_sin)
  have hW_per : ∀ α, W (α + 2 * π) = W α := fun _ ↦ by
    apply planar_ext <;> simp [W, cos_add_two_pi, sin_add_two_pi]
  have hS_per : ∀ α, S (α + 2 * π) = S α := fun _ ↦ by
    apply planar_ext <;> simp [S, cos_add_two_pi, sin_add_two_pi]
  have hsd : 0 < s * d := by rw [show s * d = s * (a00 * a11 - a01 * a10) / r₀ by ring]; positivity
  have hW_lift : HasAngleLiftWithShift W (s * (2 * π)) := by
    refine hasAngleLiftWithShift_of_inner_pos hW_cont hS_cont hW_per hS_per (fun α ↦ ?_)
      (hasAngleLiftWithShift_shearLoop hs (b / r₀))
    rw [inner_fin_two]; simp only [W, S, planarPoint_apply_zero, planarPoint_apply_one]
    set u : ℝ := cos α + b / r₀ * sin α
    have hru : r₀ * cos α + b * sin α = r₀ * u := by simp only [u]; field_simp [hr₀.ne']
    rw [hru, show d * sin α * (s * sin α) = (s * d) * sin α ^ 2 by ring,
      show r₀ * u * u = r₀ * u ^ 2 by ring]
    by_cases hy : sin α = 0
    · have hu2 : u ^ 2 = 1 := by
        have hcs := cos_sq_add_sin_sq α
        rw [hy, zero_pow two_ne_zero, add_zero] at hcs
        simp only [u, hy, mul_zero, add_zero]; linarith
      rw [hy, hu2]; positivity
    · have hy2 : 0 < sin α ^ 2 := sq_pos_of_ne_zero hy
      positivity
  rcases hW_lift with ⟨Φ, hΦ_cont, hΦ_dir, hΦ_shift⟩
  have hrot : ∀ α, J (unitDir α) = planarRot β (W α) := fun α ↦ by
    rw [hJ]; apply planar_ext <;> simp only [planarPoint_apply_zero, planarPoint_apply_one,
      planarRot_apply_zero, planarRot_apply_one, W, unitDir_apply_zero, unitDir_apply_one,
      hcos, hsin, b, d] <;> field_simp [hr₀.ne'] <;> rw [hr₀_sq] <;> ring
  refine ⟨fun α ↦ β + Φ α, continuous_const.add hΦ_cont, fun α ↦ ?_,
    fun α ↦ by linarith [hΦ_shift α]⟩
  dsimp only; rw [hrot α, LinearIsometryEquiv.norm_map, unitDir_add, hΦ_dir α, map_smul]

private lemma exists_physical_circle_lift_signed {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 2 F Ω) (hp : IsNondegenerateSingularity Ω F p) {s : ℝ}
    (hs : s ^ 2 = 1) (hsdet : 0 < s * singularityJacobianDet F p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, (∀ α : ℝ, p + ε • unitDir α ∈ remainingSet Ω F) ∧
      ∃ Θp Θm : ℝ → ℝ, Continuous Θp ∧ Continuous Θm ∧
        (∀ α, unitDir (2 * Θp α) = unitDir (2 * thetaPlus F (p + ε • unitDir α))) ∧
        (∀ α, unitDir (2 * Θm α) = unitDir (2 * thetaMinus F (p + ε • unitDir α))) ∧
        (∀ α, Θp (α + 2 * π) - Θp α = s * π) ∧ (∀ α, Θm (α + 2 * π) - Θm α = s * π) := by
  obtain ⟨J, hJ_apply, hf'⟩ : ∃ J : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, J v = planarPoint ⟪gradPhi F p, v⟫_ℝ ⟪gradPsi F p, v⟫_ℝ) ∧
        HasFDerivAt (phiPsiMap F) (J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) p :=
    ⟨phiPsiFDerivEquiv F p hp.2, phiPsiFDerivEquiv_apply F p hp.2,
      hasFDerivAt_phiPsiMap_of_isNondegenerateSingularity hF hp⟩
  let Jinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := J.symm
  let Jfwd : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := J
  have hf'_fwd : HasFDerivAt (phiPsiMap F) Jfwd p := hf'
  have hp0 : phiPsiMap F p = 0 := ((mem_isotropicSet_iff_phiPsiMap_eq_zero Ω F p).mp hp.1).2
  set c : ℝ := (‖Jinv‖ + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hJ_lb : ∀ α : ℝ, c ≤ ‖J (unitDir α)‖ := fun α ↦
    (inv_le_iff_one_le_mul₀' (by positivity)).mpr <|
      calc (1 : ℝ) = ‖Jinv (J (unitDir α))‖ := by simp [Jinv, norm_unitDir]
        _ ≤ ‖Jinv‖ * ‖J (unitDir α)‖ := Jinv.le_opNorm _
        _ ≤ (‖Jinv‖ + 1) * ‖J (unitDir α)‖ := by gcongr; linarith
  set c₁ : ℝ := c ^ 2 / (2 * (‖Jfwd‖ + 1))
  rcases Metric.eventually_nhds_iff.mp (hf'_fwd.isLittleO.bound (by positivity : 0 < c₁)) with
    ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases Metric.isOpen_iff.mp Ω.isOpen p hp.1.1 with ⟨δ₂, hδ₂_pos, hδ₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ p + ε • unitDir α
  have hγ_cont : Continuous γ := continuous_const.add (continuous_unitDir.const_smul ε)
  have hγ_Ω : ∀ α, γ α ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := fun α ↦ hδ₂ <| by
    rw [Metric.mem_ball, dist_eq_norm, show γ α - p = ε • unitDir α from add_sub_cancel_left _ _,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, norm_unitDir, mul_one]
    exact hε_lt.trans_le (min_le_right _ _)
  have hinner : ∀ α, 0 < ⟪phiPsiMap F (γ α), J (unitDir α)⟫_ℝ := fun α ↦ by
    set h := ε • unitDir α
    have hh_norm : ‖h‖ = ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, norm_unitDir, mul_one]
    have hdist : dist (p + h) p < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, hh_norm]; exact hε_lt.trans_le (min_le_left _ _)
    have herr : ‖phiPsiMap F (p + h) - Jfwd h‖ ≤ c₁ * ε := by
      have hb := hδ₁ hdist; rw [add_sub_cancel_left, hp0, sub_zero, hh_norm] at hb; exact hb
    let r := phiPsiMap F (p + h) - Jfwd h
    have hsplit : phiPsiMap F (γ α) = ε • J (unitDir α) + r := by
      change phiPsiMap F (p + h) = ε • Jfwd (unitDir α) + (phiPsiMap F (p + h) - Jfwd h)
      rw [← map_smul]; exact (add_sub_cancel _ _).symm
    rw [hsplit, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hcs : |⟪r, J (unitDir α)⟫_ℝ| ≤ c₁ * ε * ‖Jfwd‖ :=
      (abs_real_inner_le_norm _ _).trans <| mul_le_mul herr
        (by simpa [Jfwd, norm_unitDir] using Jfwd.le_opNorm (unitDir α))
        (norm_nonneg _) (by positivity)
    have hcs_lt : c₁ * ε * ‖Jfwd‖ < ε * c ^ 2 := by
      simp only [c₁]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε_pos (sq_pos_of_pos hc_pos), norm_nonneg Jfwd]
    linarith [(abs_le.mp hcs).1,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le (hJ_lb α) 2) hε_pos.le]
  have hγ_rem : ∀ α, γ α ∈ remainingSet Ω F := fun α ↦
    (mem_remainingSet_iff_phiPsiMap_ne_zero Ω F (γ α)).mpr
      ⟨hγ_Ω α, fun h0 ↦ by simpa [h0] using (hinner α).ne'⟩
  have hJ_lin : ∀ v, J v = planarPoint (gradPhi F p 0 * v 0 + gradPhi F p 1 * v 1)
      (gradPsi F p 0 * v 0 + gradPsi F p 1 * v 1) := fun v ↦ by
    rw [hJ_apply, inner_fin_two, inner_fin_two]
  rcases hasAngleLiftWithShift_of_inner_pos
      ((contDiffOn_phiPsiMap hF).continuousOn.comp_continuous hγ_cont hγ_Ω)
      (J.continuous.comp continuous_unitDir) (fun α ↦ by simp [γ, unitDir_add_two_pi])
      (fun α ↦ by simp [unitDir_add_two_pi]) hinner
      (hasAngleLiftWithShift_linear hJ_lin (singularityJacobianDet_def F p ▸ hp.2) hs
        (singularityJacobianDet_def F p ▸ hsdet)) with ⟨Φ, hΦ_cont, hΦ_dir, hΦ_shift⟩
  refine ⟨hγ_rem, fun α ↦ Φ α / 2, fun α ↦ Φ α / 2 + π / 2, hΦ_cont.div_const 2,
    (hΦ_cont.div_const 2).add continuous_const, fun α ↦ ?_, fun α ↦ ?_,
    fun α ↦ by linarith [hΦ_shift α], fun α ↦ by linarith [hΦ_shift α]⟩
  · rw [mul_div_cancel₀ _ two_ne_zero, hΦ_dir α, Function.comp_apply,
      unitDir_two_mul_thetaPlus_eq (hγ_rem α), norm_fin_two,
      phiPsiMap_apply_zero, phiPsiMap_apply_one, phiPsiMap_def]
  · rw [show 2 * (Φ α / 2 + π / 2) = Φ α + π by ring, unitDir_two_mul_thetaMinus,
      show unitDir (Φ α + π) = -unitDir (Φ α) by apply planar_ext <;> simp,
      hΦ_dir α, Function.comp_apply, unitDir_two_mul_thetaPlus_eq (hγ_rem α), norm_fin_two,
      phiPsiMap_apply_zero, phiPsiMap_apply_one, phiPsiMap_def]

/-- **Physical-circle winding index $+1/2$ for right-handed singularities**: small circles
$\gamma_\varepsilon(\alpha) = p + \varepsilon\,\mathrm{unitDir}(\alpha)$ lie in $\Omega_0$ and both
$\theta^+$ and $\theta^-$ admit continuous angle lifts increasing by $+\pi$ per revolution. -/
theorem exists_physical_circle_lift_of_isRightHandedSingularity
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 2 F Ω) (hp : IsRightHandedSingularity Ω F p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, (∀ α : ℝ, p + ε • unitDir α ∈ remainingSet Ω F) ∧
      ∃ Θp Θm : ℝ → ℝ, Continuous Θp ∧ Continuous Θm ∧
        (∀ α, unitDir (2 * Θp α) = unitDir (2 * thetaPlus F (p + ε • unitDir α))) ∧
        (∀ α, unitDir (2 * Θm α) = unitDir (2 * thetaMinus F (p + ε • unitDir α))) ∧
        (∀ α, Θp (α + 2 * π) - Θp α = π) ∧ (∀ α, Θm (α + 2 * π) - Θm α = π) := by
  simpa using exists_physical_circle_lift_signed hF ⟨hp.1, hp.2.ne'⟩
    (s := 1) (by ring) (by linarith [hp.2])

/-- **Physical-circle winding index $-1/2$ for left-handed singularities**: small circles
$\gamma_\varepsilon(\alpha) = p + \varepsilon\,\mathrm{unitDir}(\alpha)$ lie in $\Omega_0$ and both
$\theta^+$ and $\theta^-$ admit continuous angle lifts decreasing by $-\pi$ per revolution. -/
theorem exists_physical_circle_lift_of_isLeftHandedSingularity
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 2 F Ω) (hp : IsLeftHandedSingularity Ω F p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, (∀ α : ℝ, p + ε • unitDir α ∈ remainingSet Ω F) ∧
      ∃ Θp Θm : ℝ → ℝ, Continuous Θp ∧ Continuous Θm ∧
        (∀ α, unitDir (2 * Θp α) = unitDir (2 * thetaPlus F (p + ε • unitDir α))) ∧
        (∀ α, unitDir (2 * Θm α) = unitDir (2 * thetaMinus F (p + ε • unitDir α))) ∧
        (∀ α, Θp (α + 2 * π) - Θp α = -π) ∧ (∀ α, Θm (α + 2 * π) - Θm α = -π) := by
  simpa using exists_physical_circle_lift_signed hF ⟨hp.1, hp.2.ne⟩
    (s := -1) (by ring) (by linarith [hp.2])

/-- Continuous half-angle lift with winding shift `s * π` along `α ↦ J (unitDir α)` for a
nondegenerate linear $(\phi, \psi)$-map with `s^2 = 1` and `0 < s * (a00 * a11 - a01 * a10)`. -/
theorem exists_halfAngleLift_linear {a00 a01 a10 a11 s : ℝ}
    (hdet : a00 * a11 - a01 * a10 ≠ 0) (hs : s ^ 2 = 1)
    (hsdet : 0 < s * (a00 * a11 - a01 * a10)) :
    ∃ Θ : ℝ → ℝ, Continuous Θ ∧
      (∀ α, unitDir (2 * Θ α) =
        ‖planarPoint (a00 * cos α + a01 * sin α) (a10 * cos α + a11 * sin α)‖⁻¹ •
          planarPoint (a00 * cos α + a01 * sin α) (a10 * cos α + a11 * sin α)) ∧
      (∀ α, Θ (α + 2 * π) - Θ α = s * π) := by
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    planarPoint (a00 * v 0 + a01 * v 1) (a10 * v 0 + a11 * v 1)
  rcases hasAngleLiftWithShift_linear (J := J) (fun _ ↦ rfl) hdet hs hsdet with
    ⟨Φ, hΦ_c, hΦ_d, hΦ_s⟩
  refine ⟨fun α ↦ Φ α / 2, hΦ_c.div_const 2, fun α ↦ ?_, fun α ↦ by linarith [hΦ_s α]⟩
  rw [mul_div_cancel₀ _ two_ne_zero]; simpa [J] using hΦ_d α

private lemma unitDir_two_mul_half_atan2_sin_cos (θ : ℝ) :
    unitDir (2 * (atan2HalfOpen (sin θ) (cos θ) / 2)) = unitDir θ := by
  have hne : cos θ ≠ 0 ∨ sin θ ≠ 0 := by
    by_contra h; push Not at h; have hcs := cos_sq_add_sin_sq θ; rw [h.1, h.2] at hcs
    norm_num at hcs
  rw [mul_div_cancel₀ _ two_ne_zero, unitDir_atan2HalfOpen hne, cos_sq_add_sin_sq, sqrt_one,
    inv_one, one_smul, ← unitDir_def]

private lemma unitDir_eq_unitDir_iff {θ₁ θ₂ : ℝ} :
    unitDir θ₁ = unitDir θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = k * (2 * π) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hcos : cos (θ₁ - θ₂) = 1 := by
      rw [← inner_unitDir_unitDir, h, real_inner_self_eq_norm_sq, norm_unitDir, one_pow]
    rcases (cos_eq_one_iff (θ₁ - θ₂)).mp hcos with ⟨k, hk⟩; exact ⟨k, hk.symm⟩
  · rw [show θ₁ = θ₂ + k * (2 * π) by linarith]; exact unitDir_periodic.int_mul k θ₂

private lemma exists_radial_angle_of_pi_shift {Θ : ℝ → ℝ} (hΘ : Continuous Θ)
    (hshift : ∀ α, Θ (α + 2 * π) - Θ α = π) :
    ∃ α ∈ Ico 0 (2 * π), unitDir (2 * Θ α) = unitDir (2 * α) := by
  let g : ℝ → ℝ := fun α ↦ Θ α - α
  have hg_cont : Continuous g := hΘ.sub continuous_id
  have hg2 : g (2 * π) = g 0 - π := by
    have h := hshift 0; rw [zero_add] at h; simp only [g]; linarith
  set k : ℤ := Int.floor (g 0 / π)
  have hlo : (k : ℝ) * π ≤ g 0 := (le_div_iff₀ pi_pos).mp (Int.floor_le _)
  have hhi : g 0 < ((k : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)
  have hlt : g (2 * π) < (k : ℝ) * π := by linarith
  obtain ⟨α, ⟨hα0, hα2⟩, hαeq⟩ :=
    intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * π) hg_cont.continuousOn ⟨hlt.le, hlo⟩
  have hne : α ≠ 2 * π := fun h ↦ by rw [← h, hαeq] at hlt; exact hlt.false
  refine ⟨α, ⟨hα0, lt_of_le_of_ne hα2 hne⟩, ?_⟩
  rw [unitDir_eq_unitDir_iff]
  exact ⟨k, by dsimp [g] at hαeq; linarith⟩

private lemma exists_three_radial_angles_of_neg_pi_shift {Θ : ℝ → ℝ} (hΘ : Continuous Θ)
    (hshift : ∀ α, Θ (α + 2 * π) - Θ α = -π) :
    ∃ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ ∧ α₁ < α₂ ∧ α₂ < α₃ ∧ α₃ < 2 * π ∧
      unitDir (2 * Θ α₁) = unitDir (2 * α₁) ∧
      unitDir (2 * Θ α₂) = unitDir (2 * α₂) ∧
      unitDir (2 * Θ α₃) = unitDir (2 * α₃) := by
  let g : ℝ → ℝ := fun α ↦ Θ α - α
  have hg_cont : Continuous g := hΘ.sub continuous_id
  have hg2 : g (2 * π) = g 0 - 3 * π := by
    have h := hshift 0; rw [zero_add] at h; simp only [g]; linarith
  set k : ℤ := Int.floor (g 0 / π)
  have hlo : (k : ℝ) * π ≤ g 0 := (le_div_iff₀ pi_pos).mp (Int.floor_le _)
  have hhi : g 0 < ((k : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)
  have hlt2 : g (2 * π) < ((k : ℝ) - 2) * π := by linarith
  have hlt1 : g (2 * π) < ((k : ℝ) - 1) * π := by linarith [pi_pos]
  have hlt0 : g (2 * π) < (k : ℝ) * π := by linarith [pi_pos]
  obtain ⟨α₁, ⟨hα₁0, hα₁2⟩, hα₁eq⟩ :=
    intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * π) hg_cont.continuousOn ⟨hlt0.le, hlo⟩
  have hα₁_lt : α₁ < 2 * π :=
    lt_of_le_of_ne hα₁2 fun h ↦ by rw [← h, hα₁eq] at hlt0; exact hlt0.false
  obtain ⟨α₂, ⟨hα₂1, hα₂2⟩, hα₂eq⟩ :=
    intermediate_value_Icc' hα₁_lt.le hg_cont.continuousOn
      ⟨hlt1.le, by rw [hα₁eq]; linarith [pi_pos]⟩
  have hα₂_lt : α₂ < 2 * π :=
    lt_of_le_of_ne hα₂2 fun h ↦ by rw [← h, hα₂eq] at hlt1; exact hlt1.false
  have hα₁_lt_α₂ : α₁ < α₂ :=
    lt_of_le_of_ne hα₂1 fun h ↦ by rw [← h, hα₁eq] at hα₂eq; linarith [pi_pos]
  obtain ⟨α₃, ⟨hα₃2, hα₃3⟩, hα₃eq⟩ :=
    intermediate_value_Icc' hα₂_lt.le hg_cont.continuousOn
      ⟨hlt2.le, by rw [hα₂eq]; linarith [pi_pos]⟩
  have hα₃_lt : α₃ < 2 * π :=
    lt_of_le_of_ne hα₃3 fun h ↦ by rw [← h, hα₃eq] at hlt2; exact hlt2.false
  have hα₂_lt_α₃ : α₂ < α₃ :=
    lt_of_le_of_ne hα₃2 fun h ↦ by rw [← h, hα₂eq] at hα₃eq; linarith [pi_pos]
  refine ⟨α₁, α₂, α₃, hα₁0, hα₁_lt_α₂, hα₂_lt_α₃, hα₃_lt, ?_, ?_, ?_⟩
  · rw [unitDir_eq_unitDir_iff]; exact ⟨k, by dsimp [g] at hα₁eq; linarith⟩
  · rw [unitDir_eq_unitDir_iff]; exact ⟨k - 1, by push_cast; dsimp [g] at hα₂eq; linarith⟩
  · rw [unitDir_eq_unitDir_iff]; exact ⟨k - 2, by push_cast; dsimp [g] at hα₃eq; linarith⟩

/-- **Nonlinear small-circle radial separatrix theorem (right-handed, $1$-prong)**: around any
`C²` right-handed singularity `p`, every sufficiently small circle `p + ε • unitDir α` lies in
`remainingSet Ω F` and admits at least one radial angle `α ∈ [0, 2π)` for both `thetaPlus` and
`thetaMinus`. -/
theorem exists_radial_direction_of_isRightHandedSingularity
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 2 F Ω) (hp : IsRightHandedSingularity Ω F p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      (∀ α : ℝ, p + ε • unitDir α ∈ remainingSet Ω F) ∧
      (∃ α ∈ Ico 0 (2 * π),
        unitDir (2 * thetaPlus F (p + ε • unitDir α)) = unitDir (2 * α)) ∧
      (∃ α ∈ Ico 0 (2 * π),
        unitDir (2 * thetaMinus F (p + ε • unitDir α)) = unitDir (2 * α)) := by
  obtain ⟨ε₀, hε₀, hcirc⟩ := exists_physical_circle_lift_of_isRightHandedSingularity hF hp
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rcases hcirc ε hε with ⟨hrem, Θp, Θm, hΘp_c, hΘm_c, hΘp_d, hΘm_d, hΘp_s, hΘm_s⟩
  obtain ⟨αp, hαp_I, hαp_eq⟩ := exists_radial_angle_of_pi_shift hΘp_c hΘp_s
  obtain ⟨αm, hαm_I, hαm_eq⟩ := exists_radial_angle_of_pi_shift hΘm_c hΘm_s
  exact ⟨hrem, ⟨αp, hαp_I, (hΘp_d αp).symm.trans hαp_eq⟩,
    ⟨αm, hαm_I, (hΘm_d αm).symm.trans hαm_eq⟩⟩

/-- **Nonlinear small-circle radial separatrix theorem (left-handed, $3$-prong)**: around any
`C²` left-handed singularity `p`, every sufficiently small circle `p + ε • unitDir α` lies in
`remainingSet Ω F` and admits at least three distinct radial angles `0 ≤ α₁ < α₂ < α₃ < 2π` for
both `thetaPlus` and `thetaMinus`. -/
theorem exists_three_radial_directions_of_isLeftHandedSingularity
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 2 F Ω) (hp : IsLeftHandedSingularity Ω F p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      (∀ α : ℝ, p + ε • unitDir α ∈ remainingSet Ω F) ∧
      (∃ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ ∧ α₁ < α₂ ∧ α₂ < α₃ ∧ α₃ < 2 * π ∧
        unitDir (2 * thetaPlus F (p + ε • unitDir α₁)) = unitDir (2 * α₁) ∧
        unitDir (2 * thetaPlus F (p + ε • unitDir α₂)) = unitDir (2 * α₂) ∧
        unitDir (2 * thetaPlus F (p + ε • unitDir α₃)) = unitDir (2 * α₃)) ∧
      (∃ β₁ β₂ β₃ : ℝ, 0 ≤ β₁ ∧ β₁ < β₂ ∧ β₂ < β₃ ∧ β₃ < 2 * π ∧
        unitDir (2 * thetaMinus F (p + ε • unitDir β₁)) = unitDir (2 * β₁) ∧
        unitDir (2 * thetaMinus F (p + ε • unitDir β₂)) = unitDir (2 * β₂) ∧
        unitDir (2 * thetaMinus F (p + ε • unitDir β₃)) = unitDir (2 * β₃)) := by
  obtain ⟨ε₀, hε₀, hcirc⟩ := exists_physical_circle_lift_of_isLeftHandedSingularity hF hp
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rcases hcirc ε hε with ⟨hrem, Θp, Θm, hΘp_c, hΘm_c, hΘp_d, hΘm_d, hΘp_s, hΘm_s⟩
  obtain ⟨α₁, α₂, α₃, h1, h2, h3, h4, hp1, hp2, hp3⟩ :=
    exists_three_radial_angles_of_neg_pi_shift hΘp_c hΘp_s
  obtain ⟨β₁, β₂, β₃, g1, g2, g3, g4, hm1, hm2, hm3⟩ :=
    exists_three_radial_angles_of_neg_pi_shift hΘm_c hΘm_s
  exact ⟨hrem, ⟨α₁, α₂, α₃, h1, h2, h3, h4,
      (hΘp_d α₁).symm.trans hp1, (hΘp_d α₂).symm.trans hp2, (hΘp_d α₃).symm.trans hp3⟩,
    ⟨β₁, β₂, β₃, g1, g2, g3, g4,
      (hΘm_d β₁).symm.trans hm1, (hΘm_d β₂).symm.trans hm2, (hΘm_d β₃).symm.trans hm3⟩⟩

/-- Radial separatrix angles in $[-\pi, \pi)$ for the tilted right-handed linear $(\phi, \psi)$
model $(\phi, \psi)(r\,\mathrm{unitDir}(\alpha)) = r\,\mathrm{unitDir}(\alpha - \beta)$. -/
def rightHandedProngSet (β : ℝ) : Set ℝ :=
  {α ∈ Ico (-π) π | unitDir (2 * (atan2HalfOpen (sin (α - β)) (cos (α - β)) / 2)) = unitDir (2 * α)}

/-- Definitional unfolding of `rightHandedProngSet`. -/
theorem rightHandedProngSet_def (β : ℝ) : rightHandedProngSet β = {α ∈ Ico (-π) π |
    unitDir (2 * (atan2HalfOpen (sin (α - β)) (cos (α - β)) / 2)) = unitDir (2 * α)} := by rfl

/-- Radial separatrix angles in $[-\pi, \pi)$ for the tilted left-handed linear $(\phi, \psi)$
model $(\phi, \psi)(r\,\mathrm{unitDir}(\alpha)) =
r\,(\cos(\alpha - \beta), -\sin(\alpha - \beta))$. -/
def leftHandedProngSet (β : ℝ) : Set ℝ :=
  {α ∈ Ico (-π) π |
    unitDir (2 * (atan2HalfOpen (-sin (α - β)) (cos (α - β)) / 2)) = unitDir (2 * α)}

/-- Definitional unfolding of `leftHandedProngSet`. -/
theorem leftHandedProngSet_def (β : ℝ) : leftHandedProngSet β = {α ∈ Ico (-π) π |
    unitDir (2 * (atan2HalfOpen (-sin (α - β)) (cos (α - β)) / 2)) = unitDir (2 * α)} := by rfl

/-- **$1$-prong theorem (right-handed)**: for any tilt angle `β`, `rightHandedProngSet β` is a
singleton (`∃! α, α ∈ rightHandedProngSet β`). -/
theorem existsUnique_mem_rightHandedProngSet (β : ℝ) : ∃! α : ℝ, α ∈ rightHandedProngSet β := by
  have h2pi : 0 < 2 * π := by positivity
  set k₀ : ℤ := Int.floor ((-β + π) / (2 * π))
  set α₀ : ℝ := -β - k₀ * (2 * π) with hα₀
  have hlo : (k₀ : ℝ) * (2 * π) ≤ -β + π := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : -β + π < ((k₀ : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have hmem₀ : α₀ ∈ Ico (-π) π := ⟨by linarith, by linarith⟩
  refine ⟨α₀, ⟨hmem₀, ?_⟩, fun α ⟨hαI, hαeq⟩ ↦ ?_⟩
  · rw [unitDir_two_mul_half_atan2_sin_cos, unitDir_eq_unitDir_iff]; exact ⟨k₀, by rw [hα₀]; ring⟩
  · rw [unitDir_two_mul_half_atan2_sin_cos, unitDir_eq_unitDir_iff] at hαeq
    rcases hαeq with ⟨k, hk⟩
    have hdiff : (k - k₀ : ℤ) * (2 * π) = α₀ - α := by push_cast; linarith
    have habs : |(k - k₀ : ℤ) * (2 * π)| < 1 * (2 * π) := by
      rw [hdiff, abs_lt]; exact ⟨by linarith [hmem₀.1, hαI.2], by linarith [hmem₀.2, hαI.1]⟩
    rw [abs_mul, abs_of_pos h2pi, mul_lt_mul_iff_left₀ h2pi, ← Int.cast_abs, ← Int.cast_one,
      Int.cast_lt] at habs
    linarith [show (0 : ℝ) = α₀ - α by simpa [Int.abs_lt_one_iff.mp habs] using hdiff]

/-- Cardinality of `rightHandedProngSet β` equals `1`. -/
theorem ncard_rightHandedProngSet (β : ℝ) : (rightHandedProngSet β).ncard = 1 := by
  rcases existsUnique_mem_rightHandedProngSet β with ⟨α₀, hmem, huniq⟩
  rw [show rightHandedProngSet β = {α₀} from Set.ext fun α ↦ ⟨huniq α, fun h ↦ h.symm ▸ hmem⟩,
    ncard_singleton]

/-- At tilt `β = 0`, the unique maximizing radial prong is `0`, while the unique minimizing radial
prong in $[-\pi, \pi)$ is the opposite ray `-π`. -/
theorem rightHandedProngSet_zero :
    rightHandedProngSet 0 = {0} ∧ {α ∈ Ico (-π) π |
      -unitDir (2 * (atan2HalfOpen (sin α) (cos α) / 2)) = unitDir (2 * α)} = {-π} := by
  constructor
  · rcases existsUnique_mem_rightHandedProngSet 0 with ⟨α₀, _, huniq⟩
    have h0 : (0 : ℝ) ∈ rightHandedProngSet 0 :=
      ⟨⟨by linarith [pi_pos], pi_pos⟩,
        by rw [sub_zero, unitDir_two_mul_half_atan2_sin_cos, mul_zero]⟩
    exact Set.ext fun α ↦ ⟨fun h ↦ (huniq 0 h0).symm ▸ huniq α h, fun h ↦ h.symm ▸ h0⟩
  · ext α
    change (α ∈ Ico (-π) π ∧ -unitDir (2 * (atan2HalfOpen (sin α) (cos α) / 2)) = unitDir (2 * α)) ↔
      α = -π
    rw [unitDir_two_mul_half_atan2_sin_cos,
      show -unitDir α = unitDir (α + π) by apply planar_ext <;> simp, unitDir_eq_unitDir_iff]
    refine ⟨fun ⟨⟨h1, h2⟩, k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hk1 : ((0 : ℤ) : ℝ) < k := by push_cast; nlinarith [pi_pos]
      have hk2 : (k : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; nlinarith [pi_pos]
      have hkz : k = 1 := by have := Int.cast_lt.mp hk1; have := Int.cast_le.mp hk2; omega
      subst hkz; push_cast at hk; linarith
    · subst h; exact ⟨⟨le_rfl, by linarith [pi_pos]⟩, ⟨1, by push_cast; ring⟩⟩

private lemma triple_angle_eq_set (γ : ℝ) :
    let k₀ : ℤ := Int.floor ((γ / 3 + π) / (2 * π / 3))
    let α₀ : ℝ := γ / 3 - k₀ * (2 * π / 3)
    α₀ ∈ Ico (-π) (-π / 3) ∧ {α ∈ Ico (-π) π | ∃ k : ℤ, γ - 3 * α = k * (2 * π)} =
      {α₀, α₀ + 2 * π / 3, α₀ + 4 * π / 3} := by
  have hp3 : 0 < 2 * π / 3 := by positivity
  set k₀ : ℤ := Int.floor ((γ / 3 + π) / (2 * π / 3))
  set α₀ : ℝ := γ / 3 - k₀ * (2 * π / 3) with hα₀
  have hlo : (k₀ : ℝ) * (2 * π / 3) ≤ γ / 3 + π := (le_div_iff₀ hp3).mp (Int.floor_le _)
  have hhi : γ / 3 + π < ((k₀ : ℝ) + 1) * (2 * π / 3) :=
    (div_lt_iff₀ hp3).mp (Int.lt_floor_add_one _)
  refine ⟨⟨by linarith, by linarith⟩, Set.ext fun α ↦ ?_⟩
  change (α ∈ Ico (-π) π ∧ ∃ k : ℤ, γ - 3 * α = k * (2 * π)) ↔
    α = α₀ ∨ α = α₀ + 2 * π / 3 ∨ α = α₀ + 4 * π / 3
  refine ⟨fun ⟨⟨h1, h2⟩, k, hk⟩ ↦ ?_, ?_⟩
  · set m : ℤ := k₀ - k with hm
    have hαm : α = α₀ + m * (2 * π / 3) := by rw [hα₀, hm]; push_cast; linarith
    have hm1 : ((-1 : ℤ) : ℝ) < m := by push_cast; nlinarith [pi_pos]
    have hm2 : (m : ℝ) < ((3 : ℤ) : ℝ) := by push_cast; nlinarith [pi_pos]
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by
      have := Int.cast_lt.mp hm1; have := Int.cast_lt.mp hm2; omega
    rcases hm_cases with hm0 | hm0 | hm0 <;> rw [hαm, hm0] <;> push_cast <;>
      [exact Or.inl (by ring); exact Or.inr (Or.inl (by ring)); exact Or.inr (Or.inr (by ring))]
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨by linarith, by linarith [pi_pos]⟩, ⟨k₀, by rw [hα₀]; ring⟩⟩
    · exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ⟨k₀ - 1, by rw [hα₀]; push_cast; ring⟩⟩
    · exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ⟨k₀ - 2, by rw [hα₀]; push_cast; ring⟩⟩

/-- **$3$-prong theorem (left-handed)**: for any tilt angle `β`, `leftHandedProngSet β` has
cardinality `3` (`(leftHandedProngSet β).ncard = 3`). -/
theorem ncard_leftHandedProngSet (β : ℝ) : (leftHandedProngSet β).ncard = 3 := by
  have htri := (triple_angle_eq_set β).2
  have hset : leftHandedProngSet β = {α ∈ Ico (-π) π | ∃ k : ℤ, β - 3 * α = k * (2 * π)} := by
    ext α; rw [leftHandedProngSet_def]
    change (α ∈ Ico (-π) π ∧ _) ↔ (α ∈ Ico (-π) π ∧ _); refine and_congr_right fun _ ↦ ?_
    rw [show -sin (α - β) = sin (β - α) by rw [← sin_neg]; ring_nf,
      show cos (α - β) = cos (β - α) by rw [← cos_neg]; ring_nf,
      unitDir_two_mul_half_atan2_sin_cos, unitDir_eq_unitDir_iff]
    exact exists_congr fun k ↦ by rw [show β - α - 2 * α = β - 3 * α by ring]
  rw [hset, htri, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_singleton]
  · simp only [mem_singleton_iff]; linarith [pi_pos]
  · simp only [mem_insert_iff, mem_singleton_iff]; push Not
    exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- At tilt `β = 0`, the three maximizing radial prongs are `{-2π/3, 0, 2π/3}`, while the three
minimizing radial prongs in $[-\pi, \pi)$ are the opposite rays `{-π, -π/3, π/3}`. -/
theorem leftHandedProngSet_zero :
    leftHandedProngSet 0 = {-2 * π / 3, 0, 2 * π / 3} ∧ {α ∈ Ico (-π) π |
      -unitDir (2 * (atan2HalfOpen (-sin α) (cos α) / 2)) = unitDir (2 * α)} =
      {-π, -π / 3, π / 3} := by
  have hfl0 : Int.floor (((0 : ℝ) / 3 + π) / (2 * π / 3)) = 1 := by
    rw [show ((0 : ℝ) / 3 + π) / (2 * π / 3) = 3 / 2 by field_simp [pi_ne_zero]; ring]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl1 : Int.floor ((π / 3 + π) / (2 * π / 3)) = 2 := by
    rw [show (π / 3 + π) / (2 * π / 3) = 2 by field_simp [pi_ne_zero]; ring]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor
  · have htri := (triple_angle_eq_set 0).2; rw [hfl0] at htri; push_cast at htri
    ext α; rw [leftHandedProngSet_def]
    change (α ∈ Ico (-π) π ∧ _) ↔ α = -2 * π / 3 ∨ α = 0 ∨ α = 2 * π / 3
    rw [sub_zero, show -sin α = sin (-α) from (sin_neg α).symm,
      show cos α = cos (-α) from (cos_neg α).symm, unitDir_two_mul_half_atan2_sin_cos,
      unitDir_eq_unitDir_iff, show (∃ k : ℤ, -α - 2 * α = k * (2 * π)) ↔
        (∃ k : ℤ, (0 : ℝ) - 3 * α = k * (2 * π)) from
        exists_congr fun k ↦ by rw [show -α - 2 * α = (0 : ℝ) - 3 * α by ring]]
    refine (Set.ext_iff.mp htri α).trans ?_; simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl | rfl) <;>
      [exact Or.inl (by ring); exact Or.inr (Or.inl (by ring)); exact Or.inr (Or.inr (by ring))],
      by rintro (rfl | rfl | rfl) <;>
      [exact Or.inl (by ring); exact Or.inr (Or.inl (by ring)); exact Or.inr (Or.inr (by ring))]⟩
  · have htri := (triple_angle_eq_set π).2; rw [hfl1] at htri; push_cast at htri
    ext α; change (α ∈ Ico (-π) π ∧ _) ↔ α = -π ∨ α = -π / 3 ∨ α = π / 3
    rw [show -sin α = sin (-α) from (sin_neg α).symm, show cos α = cos (-α) from (cos_neg α).symm,
      unitDir_two_mul_half_atan2_sin_cos,
      show -unitDir (-α) = unitDir (-α + π) by apply planar_ext <;> simp, unitDir_eq_unitDir_iff,
      show (∃ k : ℤ, -α + π - 2 * α = k * (2 * π)) ↔ (∃ k : ℤ, π - 3 * α = k * (2 * π)) from
        exists_congr fun k ↦ by rw [show -α + π - 2 * α = π - 3 * α by ring]]
    refine (Set.ext_iff.mp htri α).trans ?_; simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl | rfl) <;>
      [exact Or.inl (by ring); exact Or.inr (Or.inl (by ring)); exact Or.inr (Or.inr (by ring))],
      by rintro (rfl | rfl | rfl) <;>
      [exact Or.inl (by ring); exact Or.inr (Or.inl (by ring)); exact Or.inr (Or.inr (by ring))]⟩

/-- Confocal-parabola first integral $\sqrt{x^2 + y^2} - x$ of the canonical $1$-pronged
right-handed singularity portrait, defined via `Dynamics.planarSpinePotential`. -/
noncomputable def rightHandedFirstIntegral (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Dynamics.planarSpinePotential (EuclideanGeometry.planarMeasurableEquiv p)

/-- Equivalence with the canonical `PaperLib` spine potential
`Dynamics.planarSpinePotential`. -/
theorem rightHandedFirstIntegral_eq_planarSpinePotential (p : EuclideanSpace ℝ (Fin 2)) :
    rightHandedFirstIntegral p =
      Dynamics.planarSpinePotential (EuclideanGeometry.planarMeasurableEquiv p) := by rfl

/-- Definitional unfolding of `rightHandedFirstIntegral`. -/
theorem rightHandedFirstIntegral_def (p : EuclideanSpace ℝ (Fin 2)) :
    rightHandedFirstIntegral p = ‖p‖ - p 0 := by
  rw [rightHandedFirstIntegral_eq_planarSpinePotential, Dynamics.planarSpinePotential_def,
    EuclideanGeometry.planarMeasurableEquiv_apply, norm_fin_two]

/-- Level sets of `rightHandedFirstIntegral` coincide with leaves of
`Dynamics.planarOneProngFoliation`. -/
theorem rightHandedFirstIntegral_eq_iff_mem_planarOneProngLeaf {p q : EuclideanSpace ℝ (Fin 2)} :
    rightHandedFirstIntegral q = rightHandedFirstIntegral p ↔
      EuclideanGeometry.planarMeasurableEquiv q ∈
        Dynamics.planarOneProngFoliation.leaf (EuclideanGeometry.planarMeasurableEquiv p) := by
  rw [Dynamics.planarOneProngFoliation_leaf, Set.mem_ofPred_eq]
  rfl

/-- Single-valued $3$-prong first integral $(x^2 + y^2)^{3/2} - (x^3 - 3 x y^2)$ of the canonical
left-handed singularity portrait. -/
noncomputable def leftHandedFirstIntegral (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖p‖ ^ 3 - (p 0 ^ 3 - 3 * p 0 * p 1 ^ 2)

/-- Definitional unfolding of `leftHandedFirstIntegral`. -/
theorem leftHandedFirstIntegral_def (p : EuclideanSpace ℝ (Fin 2)) :
    leftHandedFirstIntegral p = ‖p‖ ^ 3 - (p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) := by rfl

private lemma hasDerivAt_norm_line {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖p + t • unitDir θ‖) ((p 0 * cos θ + p 1 * sin θ) / ‖p‖) 0 := by
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [show (fun t : ℝ ↦ ‖p + t • unitDir θ‖) = fun t ↦
      √((p 0 + t * cos θ) ^ 2 + (p 1 + t * sin θ) ^ 2) by ext t; rw [norm_fin_two]; simp]
  have hx : HasDerivAt (fun t : ℝ ↦ p 0 + t * cos θ) (cos θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (cos θ) |>.const_add (p 0)
  have hy : HasDerivAt (fun t : ℝ ↦ p 1 + t * sin θ) (sin θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (sin θ) |>.const_add (p 1)
  have hsq : HasDerivAt (fun t : ℝ ↦ (p 0 + t * cos θ) ^ 2 + (p 1 + t * sin θ) ^ 2)
      (2 * (p 0 * cos θ + p 1 * sin θ)) 0 := by
    convert (hx.pow 2).add (hy.pow 2) using 1
    simp; ring
  have hnz : (p 0 + 0 * cos θ) ^ 2 + (p 1 + 0 * sin θ) ^ 2 ≠ 0 := by
    simp only [zero_mul, add_zero, ← norm_sq_fin_two]; positivity
  convert hsq.sqrt hnz using 1
  simp only [zero_mul, add_zero]
  rw [← norm_fin_two]; field_simp [hr.ne']

/-- Directional derivative of `rightHandedFirstIntegral` along `unitDir θ` vanishes whenever
`p ≠ 0` and `unitDir (2 * θ) = ‖p‖⁻¹ • p`. -/
theorem deriv_rightHandedFirstIntegral_along_thetaPlus {p : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hp : p ≠ 0) (hθ : unitDir (2 * θ) = ‖p‖⁻¹ • p) :
    deriv (fun t : ℝ ↦ rightHandedFirstIntegral (p + t • unitDir θ)) 0 = 0 := by
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hp0 : p 0 = ‖p‖ * cos (2 * θ) :=
    (inv_mul_eq_iff_eq_mul₀ hr.ne').mp (by simpa using (congrArg (· 0) hθ).symm)
  have hp1 : p 1 = ‖p‖ * sin (2 * θ) :=
    (inv_mul_eq_iff_eq_mul₀ hr.ne').mp (by simpa using (congrArg (· 1) hθ).symm)
  have hx : HasDerivAt (fun t : ℝ ↦ p 0 + t * cos θ) (cos θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (cos θ) |>.const_add (p 0)
  refine HasDerivAt.deriv ?_
  rw [show (fun t : ℝ ↦ rightHandedFirstIntegral (p + t • unitDir θ)) =
      fun t ↦ ‖p + t • unitDir θ‖ - (p 0 + t * cos θ) by
    ext t; rw [rightHandedFirstIntegral_def]; simp]
  convert (hasDerivAt_norm_line hp θ).sub hx using 1
  symm; rw [hp0, hp1, cos_two_mul', sin_two_mul]; field_simp [hr.ne']
  linear_combination cos θ * cos_sq_add_sin_sq θ

/-- Directional derivative of `leftHandedFirstIntegral` along `unitDir θ` vanishes whenever
`p ≠ 0` and `unitDir (2 * θ) = ‖p‖⁻¹ • planarPoint (p 0) (-p 1)`. -/
theorem deriv_leftHandedFirstIntegral_along_thetaPlus {p : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hp : p ≠ 0) (hθ : unitDir (2 * θ) = ‖p‖⁻¹ • planarPoint (p 0) (-p 1)) :
    deriv (fun t : ℝ ↦ leftHandedFirstIntegral (p + t • unitDir θ)) 0 = 0 := by
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hp0 : p 0 = ‖p‖ * cos (2 * θ) :=
    (inv_mul_eq_iff_eq_mul₀ hr.ne').mp (by simpa using (congrArg (· 0) hθ).symm)
  have hp1 : p 1 = -‖p‖ * sin (2 * θ) := by
    have h := congrArg (· 1) hθ
    simp only [unitDir_apply_one, PiLp.smul_apply, planarPoint_apply_one, smul_eq_mul] at h
    linarith [(inv_mul_eq_iff_eq_mul₀ hr.ne').mp h.symm]
  have hx : HasDerivAt (fun t : ℝ ↦ p 0 + t * cos θ) (cos θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (cos θ) |>.const_add (p 0)
  have hy : HasDerivAt (fun t : ℝ ↦ p 1 + t * sin θ) (sin θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (sin θ) |>.const_add (p 1)
  refine HasDerivAt.deriv ?_
  rw [show (fun t : ℝ ↦ leftHandedFirstIntegral (p + t • unitDir θ)) = fun t ↦
      ‖p + t • unitDir θ‖ ^ 3 - ((p 0 + t * cos θ) ^ 3 - 3 * (p 0 + t * cos θ) *
        (p 1 + t * sin θ) ^ 2) by ext t; rw [leftHandedFirstIntegral_def]; simp]
  convert ((hasDerivAt_norm_line hp θ).pow 3).sub
    ((hx.pow 3).sub ((hx.const_mul 3).mul (hy.pow 2))) using 1
  symm; simp only [Pi.pow_apply, zero_mul, add_zero, zero_smul]
  rw [hp0, hp1, cos_two_mul', sin_two_mul]; field_simp [hr.ne']
  linear_combination -3 * ‖p‖ ^ 2 * cos θ * (cos θ ^ 2 - 3 * sin θ ^ 2) * cos_sq_add_sin_sq θ

/-- **Vertical-reflection conjugacy ($1$-prong portrait)**: reflecting `rightHandedFirstIntegral`
across the vertical line $x = 0$ via `(x, y) ↦ (-x, y)` produces a first integral whose
directional derivative vanishes along any complementary orthogonal angle `θ` satisfying
`unitDir (2 * θ) = -(‖p‖⁻¹ • p)`. -/
theorem deriv_rightHandedFirstIntegral_reflect_along_thetaMinus
    {p : EuclideanSpace ℝ (Fin 2)} {θ : ℝ} (hp : p ≠ 0)
    (hθ : unitDir (2 * θ) = -(‖p‖⁻¹ • p)) :
    deriv (fun t : ℝ ↦ rightHandedFirstIntegral
      (planarPoint (-(p + t • unitDir θ) 0) ((p + t • unitDir θ) 1))) 0 = 0 := by
  set q : EuclideanSpace ℝ (Fin 2) := planarPoint (-p 0) (p 1)
  have hq : q ≠ 0 := fun h0 ↦ hp <| planar_ext
    (by simpa [q, neg_eq_zero] using congrArg (· 0) h0)
    (by simpa [q] using congrArg (· 1) h0)
  have hqnorm : ‖q‖ = ‖p‖ := by rw [norm_fin_two, norm_fin_two]; simp [q]
  have hqdir : unitDir (2 * (π - θ)) = ‖q‖⁻¹ • q := by
    have h0 := congrArg (· 0) hθ
    have h1 := congrArg (· 1) hθ
    simp only [unitDir_apply_zero, unitDir_apply_one, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul] at h0 h1
    apply planar_ext
    · rw [unitDir_apply_zero, show 2 * (π - θ) = -(2 * θ) + 2 * π by ring, cos_add_two_pi,
        cos_neg, h0]
      simp [q, hqnorm]
    · rw [unitDir_apply_one, show 2 * (π - θ) = -(2 * θ) + 2 * π by ring, sin_add_two_pi,
        sin_neg, h1]
      simp [q, hqnorm]
  have hfun : (fun t : ℝ ↦ rightHandedFirstIntegral
        (planarPoint (-(p + t • unitDir θ) 0) ((p + t • unitDir θ) 1))) =
      fun t : ℝ ↦ rightHandedFirstIntegral (q + t • unitDir (π - θ)) := by
    ext t; congr 1; apply planar_ext <;> simp [q, cos_pi_sub, sin_pi_sub]; ring
  rw [hfun]
  exact deriv_rightHandedFirstIntegral_along_thetaPlus hq hqdir

/-- **Vertical-reflection conjugacy ($3$-prong portrait)**: reflecting `leftHandedFirstIntegral`
across the vertical line $x = 0$ via `(x, y) ↦ (-x, y)` produces a first integral whose
directional derivative vanishes along any complementary orthogonal angle `θ` satisfying
`unitDir (2 * θ) = -(‖p‖⁻¹ • planarPoint (p 0) (-p 1))`. -/
theorem deriv_leftHandedFirstIntegral_reflect_along_thetaMinus
    {p : EuclideanSpace ℝ (Fin 2)} {θ : ℝ} (hp : p ≠ 0)
    (hθ : unitDir (2 * θ) = -(‖p‖⁻¹ • planarPoint (p 0) (-p 1))) :
    deriv (fun t : ℝ ↦ leftHandedFirstIntegral
      (planarPoint (-(p + t • unitDir θ) 0) ((p + t • unitDir θ) 1))) 0 = 0 := by
  set q : EuclideanSpace ℝ (Fin 2) := planarPoint (-p 0) (p 1)
  have hq : q ≠ 0 := fun h0 ↦ hp <| planar_ext
    (by simpa [q, neg_eq_zero] using congrArg (· 0) h0)
    (by simpa [q] using congrArg (· 1) h0)
  have hqnorm : ‖q‖ = ‖p‖ := by rw [norm_fin_two, norm_fin_two]; simp [q]
  have hqdir : unitDir (2 * (π - θ)) = ‖q‖⁻¹ • planarPoint (q 0) (-q 1) := by
    have h0 := congrArg (· 0) hθ
    have h1 := congrArg (· 1) hθ
    simp only [unitDir_apply_zero, unitDir_apply_one, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, planarPoint_apply_zero, planarPoint_apply_one] at h0 h1
    apply planar_ext
    · rw [unitDir_apply_zero, show 2 * (π - θ) = -(2 * θ) + 2 * π by ring, cos_add_two_pi,
        cos_neg, h0]
      simp [q, hqnorm]
    · rw [unitDir_apply_one, show 2 * (π - θ) = -(2 * θ) + 2 * π by ring, sin_add_two_pi,
        sin_neg, h1]
      simp [q, hqnorm]
  have hfun : (fun t : ℝ ↦ leftHandedFirstIntegral
        (planarPoint (-(p + t • unitDir θ) 0) ((p + t • unitDir θ) 1))) =
      fun t : ℝ ↦ leftHandedFirstIntegral (q + t • unitDir (π - θ)) := by
    ext t; congr 1; apply planar_ext <;> simp [q, cos_pi_sub, sin_pi_sub]; ring
  rw [hfun]
  exact deriv_leftHandedFirstIntegral_along_thetaPlus hq hqdir

end WindingAndProngs

/-! ### Section 4: Mildly Degenerate Tangential Contour Models (Appendix E) -/

section TangentialModels

/-- Crossing right-handed mildly degenerate $(\phi, \psi)$-model $(x, y^3 - x)$ at the origin,
whose smooth $1$-dimensional zero contours $\{x = 0\}$ and $\{x = y^3\}$ meet tangentially with
nonvanishing gradients and $\det D(\phi, \psi)(0) = 0$. -/
def tangentialRightModel (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0) (p 1 ^ 3 - p 0)

/-- Definitional unfolding of `tangentialRightModel`. -/
theorem tangentialRightModel_def (p : EuclideanSpace ℝ (Fin 2)) :
    tangentialRightModel p = planarPoint (p 0) (p 1 ^ 3 - p 0) := by rfl

/-- Crossing left-handed mildly degenerate $(\phi, \psi)$-model $(x, x - y^3)$ at the origin. -/
def tangentialLeftModel (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0) (p 0 - p 1 ^ 3)

/-- Definitional unfolding of `tangentialLeftModel`. -/
theorem tangentialLeftModel_def (p : EuclideanSpace ℝ (Fin 2)) :
    tangentialLeftModel p = planarPoint (p 0) (p 0 - p 1 ^ 3) := by rfl

/-- Noncrossing mildly degenerate $(\phi, \psi)$-model $(x, y^2 - x)$ at the origin, satisfying
$0 \le \phi(p) + \psi(p)$ everywhere with tangent zero contours $\{x = 0\}$ and $\{x = y^2\}$. -/
def tangentialNoncrossingModel (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0) (p 1 ^ 2 - p 0)

/-- Definitional unfolding of `tangentialNoncrossingModel`. -/
theorem tangentialNoncrossingModel_def (p : EuclideanSpace ℝ (Fin 2)) :
    tangentialNoncrossingModel p = planarPoint (p 0) (p 1 ^ 2 - p 0) := by rfl

private lemma hasFDerivAt_tangential_pow (k : ℕ) (hk : 2 ≤ k) (s : ℝ) :
    let M := fun p : EuclideanSpace ℝ (Fin 2) ↦ planarPoint (p 0) (s * (p 1 ^ k - p 0))
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (innerSL ℝ (planarPoint 1 0)).smulRight (planarPoint 1 (-s))
    HasFDerivAt M L (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro M L
  let p0 : EuclideanSpace ℝ (Fin 2) := 0
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (planarPoint 1 0)
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (planarPoint 0 1)
  have hpr0 : ∀ p : EuclideanSpace ℝ (Fin 2), pr0 p = p 0 := fun p ↦ by simp [pr0, inner_fin_two]
  have hpr1 : ∀ p : EuclideanSpace ℝ (Fin 2), pr1 p = p 1 := fun p ↦ by simp [pr1, inner_fin_two]
  have hpsi : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ s * (p 1 ^ k - p 0))
      ((-s) • pr0) p0 := by
    have hzero : (0 : ℝ) ^ (k - 1) = 0 := zero_pow (by omega)
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ s * (p 1 ^ k - p 0)) =
        fun p ↦ s * ((pr1 p) ^ k - pr0 p) by ext p; rw [hpr0, hpr1]]
    exact ((((pr1.hasFDerivAt (x := p0)).pow k).sub pr0.hasFDerivAt).const_mul s).congr_fderiv
      (by ext v; simp [p0, hpr1 0, hzero])
  have hf : HasFDerivAt M ((pr0.smulRight (planarPoint 1 0)) +
      ((-s) • pr0).smulRight (planarPoint 0 1)) p0 := by
    rw [show M = fun p ↦ pr0 p • planarPoint 1 0 + (s * (p 1 ^ k - p 0)) • planarPoint 0 1 from
      funext fun p ↦ by rw [hpr0]; exact planarPoint_eq_smul_add_smul _ _]
    exact ((pr0.hasFDerivAt (x := p0)).smul_const (planarPoint 1 0)).add
      (hpsi.smul_const (planarPoint 0 1))
  exact hf.congr_fderiv (by ext v i; fin_cases i <;> simp [L, pr0, inner_fin_two]; ring)

private lemma det_fderiv_tangential_pow (k : ℕ) (hk : 2 ≤ k) (s : ℝ) :
    LinearMap.det (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      planarPoint (p 0) (s * (p 1 ^ k - p 0))) (0 : EuclideanSpace ℝ (Fin 2))).toLinearMap = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hrepr : ∀ w : EuclideanSpace ℝ (Fin 2), b.repr w 0 = w 0 ∧ b.repr w 1 = w 1 :=
    fun w ↦ ⟨by simp [b], by simp [b]⟩
  have hb10 : (b 1) 0 = 0 := by simp [b]
  rw [(hasFDerivAt_tangential_pow k hk s).fderiv, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hrepr, inner_fin_two, hb10]

private lemma fderiv_tangential_pow_e0 (k : ℕ) (hk : 2 ≤ k) (s : ℝ) :
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ planarPoint (p 0) (s * (p 1 ^ k - p 0)))
      0 (planarPoint 1 0) = planarPoint 1 (-s) := by
  rw [(hasFDerivAt_tangential_pow k hk s).fderiv]
  have hnorm : ‖planarPoint 1 0‖ ^ 2 = 1 := by rw [norm_sq_fin_two]; simp
  change ⟪planarPoint 1 0, planarPoint 1 0⟫_ℝ • planarPoint 1 (-s) = planarPoint 1 (-s)
  rw [real_inner_self_eq_norm_sq, hnorm, one_smul]

/-- All three mildly degenerate tangential models have zero Jacobian determinant at `0`. -/
theorem tangentialModels_degenerate_at_zero :
    LinearMap.det (fderiv ℝ tangentialRightModel 0).toLinearMap = 0 ∧
      LinearMap.det (fderiv ℝ tangentialLeftModel 0).toLinearMap = 0 ∧
      LinearMap.det (fderiv ℝ tangentialNoncrossingModel 0).toLinearMap = 0 :=
  ⟨by rw [show tangentialRightModel = fun p ↦ planarPoint (p 0) (1 * (p 1 ^ 3 - p 0)) by
        ext p i; simp [tangentialRightModel_def]]; exact det_fderiv_tangential_pow 3 (by decide) 1,
   by rw [show tangentialLeftModel = fun p ↦ planarPoint (p 0) ((-1) * (p 1 ^ 3 - p 0)) by
        funext p; apply planar_ext <;> simp [tangentialLeftModel_def]]
      exact det_fderiv_tangential_pow 3 (by decide) (-1),
   by rw [show tangentialNoncrossingModel = fun p ↦ planarPoint (p 0) (1 * (p 1 ^ 2 - p 0)) by
        ext p i; simp [tangentialNoncrossingModel_def]]
      exact det_fderiv_tangential_pow 2 (by decide) 1⟩

/-- All three mildly degenerate tangential models have nonvanishing tangent gradients along `(1, 0)`
at the origin. -/
theorem tangentialModels_nonvanishing_gradients_at_zero :
    fderiv ℝ tangentialRightModel 0 (planarPoint 1 0) = planarPoint 1 (-1) ∧
      fderiv ℝ tangentialLeftModel 0 (planarPoint 1 0) = planarPoint 1 1 ∧
      fderiv ℝ tangentialNoncrossingModel 0 (planarPoint 1 0) = planarPoint 1 (-1) :=
  ⟨by rw [show tangentialRightModel = fun p ↦ planarPoint (p 0) (1 * (p 1 ^ 3 - p 0)) by
        ext p i; simp [tangentialRightModel_def]]
      exact fderiv_tangential_pow_e0 3 (by decide) 1,
   by rw [show tangentialLeftModel = fun p ↦ planarPoint (p 0) ((-1) * (p 1 ^ 3 - p 0)) by
        funext p; apply planar_ext <;> simp [tangentialLeftModel_def]]
      simpa using fderiv_tangential_pow_e0 3 (by decide) (-1),
   by rw [show tangentialNoncrossingModel = fun p ↦ planarPoint (p 0) (1 * (p 1 ^ 2 - p 0)) by
        ext p i; simp [tangentialNoncrossingModel_def]]
      exact fderiv_tangential_pow_e0 2 (by decide) 1⟩

private lemma exists_lift_tangential_cubic {r s : ℝ} (hr : 0 < r) (hs : s ^ 2 = 1) :
    let M := fun p : EuclideanSpace ℝ (Fin 2) ↦ planarPoint (p 0) (s * (p 1 ^ 3 - p 0))
    (∀ α : ℝ, M (r • unitDir α) ≠ 0) ∧ ∃ Θ : ℝ → ℝ, Continuous Θ ∧
      (∀ α, unitDir (2 * Θ α) = ‖M (r • unitDir α)‖⁻¹ • M (r • unitDir α)) ∧
      (∀ α, Θ (α + 2 * π) - Θ α = s * π) := by
  intro M
  let U : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ M (r • unitDir α)
  let U₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ planarPoint (r * cos α) (s * (r * sin α) ^ 3)
  let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ planarPoint (cos α) (s * sin α)
  have hinner₀ : ∀ α, 0 < ⟪U₀ α, V α⟫_ℝ := fun α ↦ by
    rw [inner_fin_two]; simp only [U₀, V, planarPoint_apply_zero, planarPoint_apply_one]
    rw [show r * cos α * cos α + s * (r * sin α) ^ 3 * (s * sin α) =
        r * cos α ^ 2 + r ^ 3 * sin α ^ 4 by linear_combination r ^ 3 * sin α ^ 4 * hs]
    by_cases hc : cos α = 0
    · have hs2 : sin α ^ 2 = 1 := by have hcs := cos_sq_add_sin_sq α; rw [hc] at hcs; linarith
      have hs4 : sin α ^ 4 = 1 := by nlinarith
      rw [hc, hs4]; positivity
    · have hc2 : 0 < cos α ^ 2 := sq_pos_of_ne_zero hc
      positivity
  have hinner₁ : ∀ α, 0 < ⟪U α, U₀ α⟫_ℝ := fun α ↦ by
    rw [inner_fin_two]; simp only [U, U₀, M, planarPoint_apply_zero, planarPoint_apply_one,
      PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one]
    rw [show r * cos α * (r * cos α) + s * ((r * sin α) ^ 3 - r * cos α) * (s * (r * sin α) ^ 3) =
        (r * cos α - (r * sin α) ^ 3 / 2) ^ 2 + (3 / 4 : ℝ) * ((r * sin α) ^ 3) ^ 2 by
      linear_combination ((r * sin α) ^ 6 - r * cos α * (r * sin α) ^ 3) * hs]
    by_cases hc : cos α = 0
    · have hs2 : sin α ^ 2 = 1 := by have hcs := cos_sq_add_sin_sq α; rw [hc] at hcs; linarith
      have hpos : 0 < ((r * sin α) ^ 3) ^ 2 := by
        rw [show ((r * sin α) ^ 3) ^ 2 = r ^ 6 * (sin α ^ 2) ^ 3 by ring, hs2]; positivity
      positivity
    · by_cases hs0 : sin α = 0
      · have hpos : 0 < (r * cos α) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hr.ne' hc)
        simpa [hs0] using hpos
      · have hpos : 0 < ((r * sin α) ^ 3) ^ 2 := by positivity
        positivity
  have hU_cont : Continuous U := by
    rw [show U = fun α ↦ planarPoint (r * cos α) (s * ((r * sin α) ^ 3 - r * cos α)) by
      ext α i; fin_cases i <;> simp [U, M]]
    exact continuous_planar_of_coords (continuous_const.mul continuous_cos)
      (continuous_const.mul (((continuous_const.mul continuous_sin).pow 3).sub
        (continuous_const.mul continuous_cos)))
  have hU₀_cont : Continuous U₀ :=
    continuous_planar_of_coords (continuous_const.mul continuous_cos)
      (continuous_const.mul ((continuous_const.mul continuous_sin).pow 3))
  have hV_cont : Continuous V :=
    continuous_planar_of_coords continuous_cos (continuous_const.mul continuous_sin)
  have hU₀_lift := hasAngleLiftWithShift_of_inner_pos hU₀_cont hV_cont
    (fun α ↦ by apply planar_ext <;> simp [U₀, cos_add_two_pi, sin_add_two_pi])
    (fun α ↦ by apply planar_ext <;> simp [V, cos_add_two_pi, sin_add_two_pi])
    hinner₀ (by simpa [V] using hasAngleLiftWithShift_shearLoop hs 0)
  rcases hasAngleLiftWithShift_of_inner_pos hU_cont hU₀_cont
      (fun α ↦ by simp [U, unitDir_add_two_pi])
      (fun α ↦ by apply planar_ext <;> simp [U₀, cos_add_two_pi, sin_add_two_pi])
      hinner₁ hU₀_lift with ⟨Φ, hΦ_cont, hΦ_dir, hΦ_shift⟩
  exact ⟨fun α h0 ↦ by simpa [U, h0] using (hinner₁ α).ne',
    ⟨fun α ↦ Φ α / 2, hΦ_cont.div_const 2,
      fun α ↦ by rw [mul_div_cancel₀ _ two_ne_zero, hΦ_dir α], fun α ↦ by linarith [hΦ_shift α]⟩⟩

/-- **Crossing right-handed tangential portrait (`(x, y³ - x)`)**: on any circle
`r • unitDir α` (`r > 0`), `tangentialRightModel` is nowhere zero and its principal angle admits
a continuous lift increasing by `+\pi` per revolution (winding index `+1/2`). -/
theorem exists_lift_tangentialRightModel {r : ℝ} (hr : 0 < r) :
    (∀ α : ℝ, tangentialRightModel (r • unitDir α) ≠ 0) ∧ ∃ Θ : ℝ → ℝ, Continuous Θ ∧
      (∀ α, unitDir (2 * Θ α) =
        ‖tangentialRightModel (r • unitDir α)‖⁻¹ • tangentialRightModel (r • unitDir α)) ∧
      (∀ α, Θ (α + 2 * π) - Θ α = π) := by
  rw [show tangentialRightModel = fun p ↦ planarPoint (p 0) (1 * (p 1 ^ 3 - p 0)) by
    ext p i; simp [tangentialRightModel_def]]
  simpa using exists_lift_tangential_cubic hr (s := 1) (by ring)

/-- **Crossing left-handed tangential portrait (`(x, x - y³)`)**: on any circle `r • unitDir α`
(`r > 0`), `tangentialLeftModel` is nowhere zero and its principal angle admits a continuous lift
decreasing by `-\pi` per revolution (winding index `-1/2`). -/
theorem exists_lift_tangentialLeftModel {r : ℝ} (hr : 0 < r) :
    (∀ α : ℝ, tangentialLeftModel (r • unitDir α) ≠ 0) ∧ ∃ Θ : ℝ → ℝ, Continuous Θ ∧
      (∀ α, unitDir (2 * Θ α) =
        ‖tangentialLeftModel (r • unitDir α)‖⁻¹ • tangentialLeftModel (r • unitDir α)) ∧
      (∀ α, Θ (α + 2 * π) - Θ α = -π) := by
  rw [show tangentialLeftModel = fun p ↦ planarPoint (p 0) ((-1) * (p 1 ^ 3 - p 0)) by
    funext p; apply planar_ext <;> simp [tangentialLeftModel_def]]
  simpa using exists_lift_tangential_cubic hr (s := -1) (by ring)

/-- **Noncrossing tangential portrait (`(x, y² - x)`)**: $\phi + \psi = y^2 \ge 0$ everywhere, and
on any circle `r • unitDir α` (`r > 0`), `tangentialNoncrossingModel` is nowhere zero and admits a
$2\pi$-periodic continuous angle lift `Θ : ℝ → [-π/8, 3π/8]` with zero net winding
(`Θ (α + 2π) - Θ α = 0`). -/
theorem exists_lift_tangentialNoncrossingModel {r : ℝ} (hr : 0 < r) :
    (∀ p, 0 ≤ tangentialNoncrossingModel p 0 + tangentialNoncrossingModel p 1) ∧
      (∀ α : ℝ, tangentialNoncrossingModel (r • unitDir α) ≠ 0) ∧
      ∃ Θ : ℝ → ℝ, Continuous Θ ∧ (∀ α, Θ α ∈ Icc (-π / 8) (3 * π / 8)) ∧
        (∀ α, unitDir (2 * Θ α) = ‖tangentialNoncrossingModel (r • unitDir α)‖⁻¹ •
          tangentialNoncrossingModel (r • unitDir α)) ∧ (∀ α, Θ (α + 2 * π) - Θ α = 0) := by
  let U : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ tangentialNoncrossingModel (r • unitDir α)
  let u : ℝ → ℝ := fun α ↦ (r * sin α) ^ 2
  let v : ℝ → ℝ := fun α ↦ (r * sin α) ^ 2 - 2 * (r * cos α)
  let R : ℝ → ℝ := fun α ↦ √(u α ^ 2 + v α ^ 2)
  have hu_nonneg : ∀ α, 0 ≤ u α := fun α ↦ sq_nonneg _
  have huv_eq : ∀ α, u α ^ 2 + v α ^ 2 = 2 * ‖U α‖ ^ 2 := fun α ↦ by
    rw [norm_sq_fin_two]
    simp only [U, u, v, tangentialNoncrossingModel_def, planarPoint_apply_zero,
      planarPoint_apply_one, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one]
    ring
  have hsum_pos : ∀ α, 0 < u α ^ 2 + v α ^ 2 := fun α ↦ by
    by_cases hs : sin α = 0
    · have hc2 : cos α ^ 2 = 1 := by have hcs := cos_sq_add_sin_sq α; rw [hs] at hcs; linarith
      have hv2 : v α ^ 2 = 4 * r ^ 2 := by
        dsimp only [v]; rw [hs, mul_zero, zero_pow two_ne_zero, zero_sub]
        linear_combination 4 * r ^ 2 * hc2
      rw [hv2]; positivity
    · have hu_pos : 0 < u α := sq_pos_of_ne_zero (mul_ne_zero hr.ne' hs)
      positivity
  have hR_pos : ∀ α, 0 < R α := fun α ↦ sqrt_pos.mpr (hsum_pos α)
  have hR_eq : ∀ α, R α = √2 * ‖U α‖ := fun α ↦ by
    rw [show R α = √(u α ^ 2 + v α ^ 2) from rfl, huv_eq, sqrt_mul zero_le_two,
      sqrt_sq (norm_nonneg _)]
  have hUnorm_pos : ∀ α, 0 < ‖U α‖ := fun α ↦ by
    rw [norm_pos_iff]; intro h0
    have hsq : 0 < 2 * ‖U α‖ ^ 2 := huv_eq α ▸ hsum_pos α
    simp [h0] at hsq
  have hu_cont : Continuous u := (continuous_const.mul continuous_sin).pow 2
  have hv_cont : Continuous v :=
    ((continuous_const.mul continuous_sin).pow 2).sub
      ((continuous_const.mul continuous_cos).const_mul 2)
  have hR_cont : Continuous R := (hu_cont.pow 2 |>.add (hv_cont.pow 2)).sqrt
  let Φ : ℝ → ℝ := fun α ↦ π / 4 + arcsin (v α / R α)
  have hΦ_cont : Continuous Φ := continuous_const.add
    (continuous_arcsin.comp (hv_cont.div hR_cont fun α ↦ (hR_pos α).ne'))
  refine ⟨fun p ↦ by simp [tangentialNoncrossingModel_def, sq_nonneg],
    fun α h0 ↦ (hUnorm_pos α).ne' (by simp [U, h0]),
    ⟨fun α ↦ Φ α / 2, hΦ_cont.div_const 2, fun α ↦ ⟨by
      have h1 := neg_pi_div_two_le_arcsin (v α / R α); dsimp only [Φ]; linarith, by
      have h2 := arcsin_le_pi_div_two (v α / R α); dsimp only [Φ]; linarith⟩, fun α ↦ ?_,
      fun α ↦ by
        have hper : u (α + 2 * π) = u α ∧ v (α + 2 * π) = v α :=
          ⟨by simp [u, sin_add_two_pi], by simp [v, sin_add_two_pi, cos_add_two_pi]⟩
        dsimp only [Φ, R]; rw [hper.1, hper.2, sub_self]⟩⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  have hcos_arc : cos (arcsin (v α / R α)) = u α / R α := by
    rw [cos_arcsin, div_pow]
    have hsub : 1 - v α ^ 2 / R α ^ 2 = (u α / R α) ^ 2 := by
      have hR2 : R α ^ 2 = u α ^ 2 + v α ^ 2 := sq_sqrt (hsum_pos α).le
      rw [div_pow, hR2]; field_simp [(hsum_pos α).ne']; ring
    rw [hsub, sqrt_sq (div_nonneg (hu_nonneg α) (hR_pos α).le)]
  have hv_le : |v α| ≤ R α := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith [sq_nonneg (u α)])
  have hsin_arc : sin (arcsin (v α / R α)) = v α / R α := sin_arcsin
    ((le_div_iff₀ (hR_pos α)).mpr (by linarith [(abs_le.mp hv_le).1]))
    ((div_le_iff₀ (hR_pos α)).mpr (by linarith [(abs_le.mp hv_le).2]))
  have hU0 : u α - v α = 2 * U α 0 := by
    simp only [U, u, v, tangentialNoncrossingModel_def, planarPoint_apply_zero,
      PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero]; ring
  have hU1 : u α + v α = 2 * U α 1 := by
    simp only [U, u, v, tangentialNoncrossingModel_def, planarPoint_apply_one,
      PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one]; ring
  have hcos : cos (Φ α) = U α 0 / ‖U α‖ := by
    dsimp only [Φ]
    rw [cos_add, cos_pi_div_four, sin_pi_div_four, hcos_arc, hsin_arc, hR_eq]
    have hs2 : √2 ≠ 0 := by positivity
    calc √2 / 2 * (u α / (√2 * ‖U α‖)) - √2 / 2 * (v α / (√2 * ‖U α‖))
        = (u α - v α) / (2 * ‖U α‖) := by field_simp [hs2, (hUnorm_pos α).ne']
      _ = U α 0 / ‖U α‖ := by rw [hU0]; ring
  have hsin : sin (Φ α) = U α 1 / ‖U α‖ := by
    dsimp only [Φ]
    rw [sin_add, sin_pi_div_four, cos_pi_div_four, hcos_arc, hsin_arc, hR_eq]
    have hs2 : √2 ≠ 0 := by positivity
    calc √2 / 2 * (u α / (√2 * ‖U α‖)) + √2 / 2 * (v α / (√2 * ‖U α‖))
        = (u α + v α) / (2 * ‖U α‖) := by field_simp [hs2, (hUnorm_pos α).ne']
      _ = U α 1 / ‖U α‖ := by rw [hU1]; ring
  change unitDir (Φ α) = ‖U α‖⁻¹ • U α; apply planar_ext <;> simp [hcos, hsin, inv_mul_eq_div]
end TangentialModels

end Papers.arxiv_2101_10387

end
