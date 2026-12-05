module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun,
   "Relativistic BGK model for massless particles in the FLRW spacetime", arXiv:2104.13405,
   https://arxiv.org/abs/2104.13405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RobertsonWalker.Spacetime
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2104_13405.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FLRW Spacetime Geometry, Macroscopic Moments, and Friedmann ODE

This module formalizes the geometry of the flat Friedmann–Lemaître–Robertson–Walker (FLRW)
spacetime `ds² = -dt² + R(t)² |dx|²` (`c = 1`, `m = 0`), its canonical generalized
Robertson–Walker (GRW) Lorentzian warped-product structure, its Levi-Civita Christoffel symbols,
massless four-momenta, macroscopic fluid moments and Landau–Lifshitz decomposition, and the
radiation-dominated Friedmann ODE for Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun, *Relativistic BGK
model for massless particles in the FLRW spacetime* (`arXiv:2104.13405v1`), under standard Lean
axioms.

## Main declarations

* **Metric matrix, determinant, and bilinear form**:
  `Papers.arxiv_2104_13405.flrwMetricMatrix_mul_flrwInvMetricMatrix`,
  `Papers.arxiv_2104_13405.flrwInvMetricMatrix_mul_flrwMetricMatrix`,
  `Papers.arxiv_2104_13405.flrwMetricMatrix_inv`,
  `Papers.arxiv_2104_13405.det_flrwMetricMatrix`,
  `Papers.arxiv_2104_13405.sqrt_neg_det_flrwMetricMatrix`,
  `Papers.arxiv_2104_13405.flrwMetric_isSymm`,
  `Papers.arxiv_2104_13405.toMatrix₂_flrwMetric`,
  `Papers.arxiv_2104_13405.flrwMetric_nondegenerate`.
* **Canonical Lorentzian GRW spacetime carrier**:
  `Papers.arxiv_2104_13405.flatSpatialMetric`,
  `Papers.arxiv_2104_13405.flrwSpacetimeMetric`,
  `Papers.arxiv_2104_13405.signature_flrwSpacetimeMetric`,
  `Papers.arxiv_2104_13405.isLorentzianMetric_flrwSpacetimeMetric`,
  `Papers.arxiv_2104_13405.flrwTimeOrientation`,
  `Papers.arxiv_2104_13405.splitFourVector`,
  `Papers.arxiv_2104_13405.flrwTangentEquiv`,
  `Papers.arxiv_2104_13405.flrwSpacetimeMetric_eq_flrwMetric`,
  `Papers.arxiv_2104_13405.flrwMetric_eq_flrwSpacetimeMetric`,
  `Papers.arxiv_2104_13405.isFutureTimelikeVector_landauLifshitzVelocity`,
  `Papers.arxiv_2104_13405.isLightlikeVector_contravariantFourMomentum`,
  `Papers.arxiv_2104_13405.isFutureCausalVector_contravariantFourMomentum`,
  `Papers.arxiv_2104_13405.flrwTimeDomain`,
  `Papers.arxiv_2104_13405.flrwScaleFactorSpacetimeMetric`,
  `Papers.arxiv_2104_13405.flrwScaleFactorTimeOrientation`,
  `Papers.arxiv_2104_13405.flrwScaleFactor_spacetime_witness`.
* **FLRW Levi-Civita Christoffel symbols**:
  `Papers.arxiv_2104_13405.flrwChristoffel`,
  `Papers.arxiv_2104_13405.flrwChristoffel_def`, and all 8 coordinate component lemmas.
* **Massless four-momentum and mass shell**:
  `Papers.arxiv_2104_13405.covariantFourMomentum_smul_sq`,
  `Papers.arxiv_2104_13405.flrwMetric_contravariantFourMomentum`,
  `Papers.arxiv_2104_13405.invMetric_covariantFourMomentum`.
* **Macroscopic moments and Landau–Lifshitz decomposition**:
  `Papers.arxiv_2104_13405.flrwMetric_landauLifshitzVelocity`,
  `Papers.arxiv_2104_13405.particleFourFlow`,
  `Papers.arxiv_2104_13405.energyMomentumTensor`,
  `Papers.arxiv_2104_13405.particleNumberDensity`,
  `Papers.arxiv_2104_13405.internalEnergyPerParticle`,
  `Papers.arxiv_2104_13405.isotropicPressure`,
  `Papers.arxiv_2104_13405.particleFourFlow_eq_smul`,
  `Papers.arxiv_2104_13405.landauLifshitzVelocity_eq_smul_integral`,
  `Papers.arxiv_2104_13405.isotropicPressure_eq`,
  `Papers.arxiv_2104_13405.internalEnergyPerParticle_eq`,
  `Papers.arxiv_2104_13405.three_mul_isotropicPressure_eq`,
  `Papers.arxiv_2104_13405.energyMomentumTensor_eq_landauLifshitz`.
* **Friedmann equations and scale factor uniqueness**:
  `Papers.arxiv_2104_13405.friedmann_radiation_identity`,
  `Papers.arxiv_2104_13405.friedmann_radiation_identity_of_kinetic`,
  `Papers.arxiv_2104_13405.friedmann_radiation_ode_of_kinetic`,
  `Papers.arxiv_2104_13405.flrwScaleFactor_pos`,
  `Papers.arxiv_2104_13405.hasDerivAt_flrwScaleFactor`,
  `Papers.arxiv_2104_13405.hasDerivAt_deriv_flrwScaleFactor`,
  `Papers.arxiv_2104_13405.flrwScaleFactor_friedmann_ode`,
  `Papers.arxiv_2104_13405.eq_flrwScaleFactor_of_friedmann_ode`.
-/

public section

namespace Papers.arxiv_2104_13405

open MeasureTheory
open scoped ContDiff Manifold Matrix

private theorem zero_ne_succ (i : Fin 3) : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm

private theorem succ_ne_succ {i j : Fin 3} (h : i ≠ j) :
    i.succ ≠ j.succ := fun e ↦ h (Fin.succ_inj.mp e)

/-! ### FLRW Metric Matrix, Determinant, Inverse, and Bilinear Form -/

/-- Right inverse relation `η_{αβ} η^{βγ} = δ_α^γ` for `R ≠ 0`. -/
theorem flrwMetricMatrix_mul_flrwInvMetricMatrix {R : ℝ} (hR : R ≠ 0) :
    flrwMetricMatrix R * flrwInvMetricMatrix R = 1 := by
  rw [flrwMetricMatrix_def, flrwInvMetricMatrix_def, Matrix.diagonal_mul_diagonal]
  ext α β
  by_cases h : α = β
  · subst h; refine Fin.cases ?_ (fun i ↦ ?_) α <;> simp [pow_ne_zero 2 hR]
  · simp [h]

/-- Left inverse relation `η^{αβ} η_{βγ} = δ^α_γ` for `R ≠ 0`. -/
theorem flrwInvMetricMatrix_mul_flrwMetricMatrix {R : ℝ} (hR : R ≠ 0) :
    flrwInvMetricMatrix R * flrwMetricMatrix R = 1 := by
  rw [flrwMetricMatrix_def, flrwInvMetricMatrix_def, Matrix.diagonal_mul_diagonal]
  ext α β
  by_cases h : α = β
  · subst h; refine Fin.cases ?_ (fun i ↦ ?_) α <;> simp [pow_ne_zero 2 hR]
  · simp [h]

/-- Matrix inverse of `flrwMetricMatrix R` equals `flrwInvMetricMatrix R` when `R ≠ 0`. -/
theorem flrwMetricMatrix_inv {R : ℝ} (hR : R ≠ 0) :
    (flrwMetricMatrix R)⁻¹ = flrwInvMetricMatrix R :=
  Matrix.inv_eq_right_inv (flrwMetricMatrix_mul_flrwInvMetricMatrix hR)

/-- Determinant of the covariant FLRW metric matrix: `det η = - R⁶`. -/
theorem det_flrwMetricMatrix (R : ℝ) : (flrwMetricMatrix R).det = -(R ^ 6) := by
  rw [flrwMetricMatrix_def, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_three]
  ring

/-- Volume-element factor `√(- det η) = R³` for `0 ≤ R`. -/
theorem sqrt_neg_det_flrwMetricMatrix {R : ℝ} (hR : 0 ≤ R) :
    Real.sqrt (-(flrwMetricMatrix R).det) = R ^ 3 := by
  rw [det_flrwMetricMatrix, neg_neg, show R ^ 6 = (R ^ 3) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg hR 3)]

/-- The FLRW metric bilinear form is symmetric at every spacetime point `x`. -/
theorem flrwMetric_isSymm (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (flrwMetric R x).toBilinForm.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro u v
  simp only [ContinuousLinearMap.toBilinForm_apply, flrwMetric_apply]
  congr 1
  · ring
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Gram matrix of `flrwMetric R x` in `stdBasis4` equals `flrwMetricMatrix (R (x 0))`. -/
theorem toMatrix₂_flrwMetric (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    LinearMap.toMatrix₂ stdBasis4 stdBasis4 (flrwMetric R x).toBilinForm =
      flrwMetricMatrix (R (x 0)) := by
  ext α β
  rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, flrwMetric_apply,
    stdBasis4_apply, stdBasis4_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β
  · simp
  · simp [zero_ne_succ]
  · simp [Fin.succ_ne_zero]
  · simp only [PiLp.single_apply, Fin.succ_inj, zero_ne_succ, ↓reduceIte, mul_zero, neg_zero,
      zero_add]
    have hsum : (∑ k : Fin 3, (if k = i then (1 : ℝ) else 0) * if k = j then 1 else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    by_cases hij : i = j <;> simp [hij]

/-- The FLRW metric bilinear form is nondegenerate wherever `R (x 0) ≠ 0`. -/
theorem flrwMetric_nondegenerate {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} (hR : R (x 0) ≠ 0) :
    (flrwMetric R x).toBilinForm.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero stdBasis4]
  change (LinearMap.toMatrix₂ stdBasis4 stdBasis4 (flrwMetric R x).toBilinForm).det ≠ 0
  rw [toMatrix₂_flrwMetric, det_flrwMetricMatrix]
  exact neg_ne_zero.mpr (pow_ne_zero 6 hR)

/-! ### Canonical GRW Lorentzian Spacetime Carrier and Coordinate Comparison -/

/-- Standard flat Euclidean Riemannian metric on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
noncomputable def flatSpatialMetric :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (EuclideanSpace ℝ (Fin 3))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) y) :=
  (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top

/-- Definitional unfolding of `flatSpatialMetric`. -/
theorem flatSpatialMetric_def :
    flatSpatialMetric =
      (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top := rfl

/-- Inner product evaluation of `flatSpatialMetric` on spatial tangent vectors. -/
@[simp, grind =]
theorem flatSpatialMetric_inner (y : EuclideanSpace ℝ (Fin 3))
    (u w : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) y) :
    flatSpatialMetric.inner y u w =
      ∑ i : Fin 3, NormedSpace.fromTangentSpace y u i * NormedSpace.fromTangentSpace y w i := by
  rw [flatSpatialMetric_def, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  have h : (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).inner y u w =
      inner ℝ (NormedSpace.fromTangentSpace y u) (NormedSpace.fromTangentSpace y w) := rfl
  rw [h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Canonical flat FLRW warped-product spacetime metric
`g = -dt² + R(t)² |dx|²` on `U × EuclideanSpace ℝ (Fin 3)` via
`TauCeti.Manifold.grwWarpedMetric`. -/
@[expose]
noncomputable def flrwSpacetimeMetric (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))))
      (M := U × EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.Manifold.grwWarpedMetric U R hR_smooth hR_pos flatSpatialMetric

/-- Definitional unfolding of `flrwSpacetimeMetric`. -/
theorem flrwSpacetimeMetric_def (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t) :
    flrwSpacetimeMetric U R hR_smooth hR_pos =
      TauCeti.Manifold.grwWarpedMetric U R hR_smooth hR_pos flatSpatialMetric := rfl

/-- Pointwise evaluation of `flrwSpacetimeMetric`. -/
@[simp, grind =]
theorem flrwSpacetimeMetric_apply (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)
    (q : U × EuclideanSpace ℝ (Fin 3))
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) q) :
    flrwSpacetimeMetric U R hR_smooth hR_pos q v w =
      -(NormedSpace.fromTangentSpace q.1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1
            (TauCeti.Manifold.tangentSpaceProdEquiv q v).1) *
        NormedSpace.fromTangentSpace q.1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1
            (TauCeti.Manifold.tangentSpaceProdEquiv q w).1)) +
        R q.1 ^ 2 * ∑ i : Fin 3,
          NormedSpace.fromTangentSpace q.2
            (TauCeti.Manifold.tangentSpaceProdEquiv q v).2 i *
          NormedSpace.fromTangentSpace q.2
            (TauCeti.Manifold.tangentSpaceProdEquiv q w).2 i := by
  rw [flrwSpacetimeMetric_def, TauCeti.Manifold.grwWarpedMetric_apply, flatSpatialMetric_inner]

/-- Pointwise metric signature `(3, 1)` (i.e. `(-, +, +, +)`) of `flrwSpacetimeMetric`. -/
@[simp, grind =]
theorem signature_flrwSpacetimeMetric (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)
    (q : U × EuclideanSpace ℝ (Fin 3)) :
    (flrwSpacetimeMetric U R hR_smooth hR_pos).signature q = (3, 1) := by
  rw [flrwSpacetimeMetric_def, TauCeti.Manifold.signature_grwWarpedMetric,
    finrank_euclideanSpace_fin]

/-- The flat FLRW warped-product metric is a smooth Lorentzian metric of spatial dimension `3`. -/
theorem isLorentzianMetric_flrwSpacetimeMetric (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t) :
    TauCeti.Manifold.IsLorentzianMetric 3 (flrwSpacetimeMetric U R hR_smooth hR_pos) := by
  rw [flrwSpacetimeMetric_def]
  simpa only [finrank_euclideanSpace_fin] using
    TauCeti.Manifold.isLorentzianMetric_grwWarpedMetric U R hR_smooth hR_pos flatSpatialMetric

/-- Canonical future time orientation on `(U × EuclideanSpace ℝ (Fin 3), flrwSpacetimeMetric ...)`
generated by the comoving unit timelike vector field `∂_t = grwUnitTimeField`. -/
@[expose]
noncomputable def flrwTimeOrientation (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t) :
    TauCeti.Manifold.TimeOrientation (flrwSpacetimeMetric U R hR_smooth hR_pos) where
  timeField :=
    { toFun := TauCeti.Manifold.grwUnitTimeField
        (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U (EuclideanSpace ℝ (Fin 3))
      contMDiff_toFun := TauCeti.Manifold.contMDiff_grwUnitTimeField U }
  timelike q := by
    change flrwSpacetimeMetric U R hR_smooth hR_pos q
      (TauCeti.Manifold.grwUnitTimeField
        (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U (EuclideanSpace ℝ (Fin 3)) q)
      (TauCeti.Manifold.grwUnitTimeField
        (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U (EuclideanSpace ℝ (Fin 3)) q) < 0
    rw [flrwSpacetimeMetric_def, TauCeti.Manifold.grwWarpedMetric_grwUnitTimeField_self]
    norm_num

/-- Pointwise evaluation of `flrwTimeOrientation` as `grwUnitTimeField`. -/
@[simp, grind =]
theorem flrwTimeOrientation_apply (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)
    (q : U × EuclideanSpace ℝ (Fin 3)) :
    flrwTimeOrientation U R hR_smooth hR_pos q =
      TauCeti.Manifold.grwUnitTimeField
        (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U (EuclideanSpace ℝ (Fin 3)) q :=
  rfl

/-- Canonical coordinate splitting `u ↦ (u 0, (u 1, u 2, u 3))` identifying
`EuclideanSpace ℝ (Fin 4)` with `ℝ × EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
noncomputable def splitFourVector :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun u := (u 0, WithLp.toLp 2 (fun i : Fin 3 ↦ u i.succ))
  invFun v := WithLp.toLp 2 (Fin.cons v.1 (fun i : Fin 3 ↦ v.2 i))
  left_inv u := by ext α; refine Fin.cases rfl (fun i ↦ rfl) α
  right_inv v := by ext <;> rfl
  map_add' u w := by ext <;> rfl
  map_smul' c u := by ext <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Temporal component of `splitFourVector`. -/
@[simp, grind =]
theorem splitFourVector_apply_fst (u : EuclideanSpace ℝ (Fin 4)) :
    (splitFourVector u).1 = u 0 := rfl

/-- Spatial component of `splitFourVector`. -/
@[simp, grind =]
theorem splitFourVector_apply_snd (u : EuclideanSpace ℝ (Fin 4)) :
    (splitFourVector u).2 = WithLp.toLp 2 (fun i : Fin 3 ↦ u i.succ) := rfl

/-- Temporal component of `splitFourVector.symm`. -/
@[simp, grind =]
theorem splitFourVector_symm_apply_zero (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    splitFourVector.symm v 0 = v.1 := rfl

/-- Spatial components of `splitFourVector.symm`. -/
@[simp, grind =]
theorem splitFourVector_symm_apply_succ (v : ℝ × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    splitFourVector.symm v i.succ = v.2 i := rfl

/-- Canonical continuous linear equivalence identifying coordinate 4-vectors in
`EuclideanSpace ℝ (Fin 4)` with tangent vectors to `U × EuclideanSpace ℝ (Fin 3)` at `q`. -/
@[expose]
noncomputable def flrwTangentEquiv (U : TopologicalSpace.Opens ℝ)
    (q : U × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) q :=
  splitFourVector.trans
    ((((NormedSpace.fromTangentSpace q.1.1).symm.trans
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1).symm).prodCongr
      (NormedSpace.fromTangentSpace q.2).symm).trans
      (TauCeti.Manifold.tangentSpaceProdEquiv q).symm)

private theorem flrwTangentEquiv_timeCoord (U : TopologicalSpace.Opens ℝ)
    (q : U × EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    NormedSpace.fromTangentSpace q.1.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q (flrwTangentEquiv U q u)).1) = u 0 := by
  dsimp only [flrwTangentEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem flrwTangentEquiv_spaceCoord (U : TopologicalSpace.Opens ℝ)
    (q : U × EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    NormedSpace.fromTangentSpace q.2
      (TauCeti.Manifold.tangentSpaceProdEquiv q (flrwTangentEquiv U q u)).2 =
      WithLp.toLp 2 (fun i : Fin 3 ↦ u i.succ) := by
  dsimp only [flrwTangentEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Under `flrwTangentEquiv`, `landauLifshitzVelocity` maps to `flrwTimeOrientation` (`∂_t`). -/
theorem flrwTangentEquiv_landauLifshitzVelocity (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)
    (q : U × EuclideanSpace ℝ (Fin 3)) :
    flrwTangentEquiv U q landauLifshitzVelocity =
      flrwTimeOrientation U R hR_smooth hR_pos q := by
  apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
  rw [flrwTimeOrientation_apply, TauCeti.Manifold.tangentSpaceProdEquiv_grwUnitTimeField]
  ext
  · apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1).injective
    apply (NormedSpace.fromTangentSpace q.1.1).injective
    rw [flrwTangentEquiv_timeCoord, landauLifshitzVelocity_zero,
      TauCeti.Manifold.fromTangentSpace_openRealUnitField]
  · apply (NormedSpace.fromTangentSpace q.2).injective
    rw [flrwTangentEquiv_spaceCoord, map_zero]
    rfl

/-- Coordinate evaluation of `flrwSpacetimeMetric` under `flrwTangentEquiv`. -/
theorem flrwSpacetimeMetric_flrwTangentEquiv (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)
    (q : U × EuclideanSpace ℝ (Fin 3)) (u w : EuclideanSpace ℝ (Fin 4)) :
    flrwSpacetimeMetric U R hR_smooth hR_pos q
        (flrwTangentEquiv U q u) (flrwTangentEquiv U q w) =
      -(u 0 * w 0) + R q.1 ^ 2 * ∑ i : Fin 3, u i.succ * w i.succ := by
  rw [flrwSpacetimeMetric_apply, flrwTangentEquiv_timeCoord, flrwTangentEquiv_timeCoord,
    flrwTangentEquiv_spaceCoord, flrwTangentEquiv_spaceCoord]

/-- Coordinate comparison theorem: `flrwSpacetimeMetric` (`grwWarpedMetric`) on
`U × EuclideanSpace ℝ (Fin 3)` evaluates identically to `flrwMetric` under the canonical
splitting `(x 0, fun i ↦ x i.succ)`. -/
theorem flrwSpacetimeMetric_eq_flrwMetric (U : TopologicalSpace.Opens ℝ)
    {R_ext : ℝ → ℝ} {R : U → ℝ} (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R)
    (hR_pos : ∀ t : U, 0 < R t) (hR_eq : ∀ t : U, R_ext t.1 = R t)
    (q : U × EuclideanSpace ℝ (Fin 3)) (u w : EuclideanSpace ℝ (Fin 4)) :
    flrwSpacetimeMetric U R hR_smooth hR_pos q
        (flrwTangentEquiv U q u) (flrwTangentEquiv U q w) =
      flrwMetric R_ext (splitFourVector.symm (q.1.1, q.2)) u w := by
  rw [flrwSpacetimeMetric_flrwTangentEquiv, flrwMetric_apply, splitFourVector_symm_apply_zero,
    hR_eq q.1]

/-- Coordinate comparison theorem from `EuclideanSpace ℝ (Fin 4)` with `x 0 ∈ U`: `flrwMetric`
evaluates identically to `flrwSpacetimeMetric` at `(⟨x 0, hx⟩, fun i ↦ x i.succ)`. -/
theorem flrwMetric_eq_flrwSpacetimeMetric (U : TopologicalSpace.Opens ℝ)
    {R_ext : ℝ → ℝ} {R : U → ℝ} (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R)
    (hR_pos : ∀ t : U, 0 < R t) (hR_eq : ∀ t : U, R_ext t.1 = R t)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x 0 ∈ U) (u w : EuclideanSpace ℝ (Fin 4)) :
    let q : U × EuclideanSpace ℝ (Fin 3) :=
      (⟨x 0, hx⟩, WithLp.toLp 2 (fun i : Fin 3 ↦ x i.succ))
    flrwMetric R_ext x u w =
      flrwSpacetimeMetric U R hR_smooth hR_pos q
        (flrwTangentEquiv U q u) (flrwTangentEquiv U q w) := by
  intro q
  rw [flrwSpacetimeMetric_flrwTangentEquiv, flrwMetric_apply, hR_eq ⟨x 0, hx⟩]

/-- The Landau–Lifshitz four-velocity is unit timelike: `g_x(U, U) = -1`. -/
theorem flrwMetric_landauLifshitzVelocity (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwMetric R x landauLifshitzVelocity landauLifshitzVelocity = -1 := by
  simp [flrwMetric_apply]

/-- `landauLifshitzVelocity` is a future-directed unit timelike vector (`IsFutureTimelikeVector`)
with respect to `flrwSpacetimeMetric` and `flrwTimeOrientation`. -/
theorem isFutureTimelikeVector_landauLifshitzVelocity (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)
    (q : U × EuclideanSpace ℝ (Fin 3)) :
    TauCeti.Manifold.IsFutureTimelikeVector (flrwTimeOrientation U R hR_smooth hR_pos) q
      (flrwTangentEquiv U q landauLifshitzVelocity) := by
  rw [flrwTangentEquiv_landauLifshitzVelocity]
  exact (flrwTimeOrientation U R hR_smooth hR_pos).isFutureTimelikeVector_self q

/-- For `p ≠ 0`, `contravariantFourMomentum (R q.1) p` is a lightlike (null) tangent vector
(`IsLightlikeVector`) for `flrwSpacetimeMetric`. -/
theorem isLightlikeVector_contravariantFourMomentum (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)
    (q : U × EuclideanSpace ℝ (Fin 3)) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    TauCeti.Manifold.IsLightlikeVector (flrwSpacetimeMetric U R hR_smooth hR_pos) q
      (flrwTangentEquiv U q (contravariantFourMomentum (R q.1) p)) := by
  rw [TauCeti.Manifold.isLightlikeVector_iff]
  refine ⟨?_, ?_⟩
  · rw [flrwSpacetimeMetric_flrwTangentEquiv]
    simp only [contravariantFourMomentum_zero, contravariantFourMomentum_succ]
    have hnorm : (∑ i : Fin 3, p i * p i) = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ (sq (p i)).symm
    rw [hnorm]
    ring
  · intro hzero
    have h4 : contravariantFourMomentum (R q.1) p = 0 :=
      (flrwTangentEquiv U q).injective (hzero.trans (map_zero _).symm)
    have hp0 : p = 0 := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i.succ) h4
      simpa using hi
    exact hp hp0

/-- For `p ≠ 0`, `contravariantFourMomentum (R q.1) p` is future-pointing causal
(`IsFutureCausalVector`) with respect to `flrwTimeOrientation`. -/
theorem isFutureCausalVector_contravariantFourMomentum (U : TopologicalSpace.Opens ℝ)
    (R : U → ℝ) (hR_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ R) (hR_pos : ∀ t : U, 0 < R t)
    (q : U × EuclideanSpace ℝ (Fin 3)) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    TauCeti.Manifold.IsFutureCausalVector (flrwTimeOrientation U R hR_smooth hR_pos) q
      (flrwTangentEquiv U q (contravariantFourMomentum (R q.1) p)) := by
  have hlight := isLightlikeVector_contravariantFourMomentum U R hR_smooth hR_pos q hp
  rw [TauCeti.Manifold.isLightlikeVector_iff] at hlight
  rw [TauCeti.Manifold.isFutureCausalVector_iff]
  refine ⟨hlight.1.le, ?_⟩
  rw [← flrwTangentEquiv_landauLifshitzVelocity U R hR_smooth hR_pos q,
    flrwSpacetimeMetric_flrwTangentEquiv]
  simp only [landauLifshitzVelocity_zero, one_mul, contravariantFourMomentum_zero,
    landauLifshitzVelocity_succ, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
  exact neg_neg_of_pos (mul_pos (hR_pos q.1) (norm_pos_iff.mpr hp))

/-! ### FLRW Levi-Civita Christoffel Symbols -/

/-- FLRW Levi-Civita Christoffel symbols `Γ^α_{βγ}` in `stdBasis4`, defined via
`TauCeti.Manifold.christoffelSecondKind`. -/
@[expose]
noncomputable def flrwChristoffel (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (α β γ : Fin 4) : ℝ :=
  stdBasis4.repr
    (TauCeti.Manifold.christoffelSecondKind (flrwMetric R) x (stdBasis4 β) (stdBasis4 γ)) α

/-- Definitional unfolding of `flrwChristoffel`. -/
theorem flrwChristoffel_def (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (α β γ : Fin 4) :
    flrwChristoffel R x α β γ =
      stdBasis4.repr
        (TauCeti.Manifold.christoffelSecondKind (flrwMetric R) x (stdBasis4 β) (stdBasis4 γ)) α :=
  rfl

private theorem hasFDerivAt_coord0_comp {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {g' : ℝ}
    (hg : HasDerivAt g g' (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x := by
  have hcomp := hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

private theorem hasFDerivAt_flrwMetric {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR' : HasDerivAt R R' (x 0)) :
    HasFDerivAt (flrwMetric R)
      (((2 * R (x 0) * R') • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
        (∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i.succ).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) i.succ))) x := by
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    inferInstance
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    inferInstance
  have hsq : HasDerivAt (fun t ↦ R t ^ 2) (2 * R (x 0) * R') (x 0) := by
    simpa [pow_one, mul_comm, mul_assoc] using hR'.fun_pow 2
  have hsmul := (hasFDerivAt_coord0_comp hsq).smul_const
    (∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i.succ).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) i.succ))
  have hconst := hsmul.const_add (-((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))))
  exact hconst.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)

private theorem fderiv_flrwMetric_basis {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR' : HasDerivAt R R' (x 0)) (μ ν ρ : Fin 4) :
    fderiv ℝ (flrwMetric R) x (stdBasis4 μ) (stdBasis4 ν) (stdBasis4 ρ) =
      2 * R (x 0) * R' * (if μ = 0 then (1 : ℝ) else 0) *
        ∑ i : Fin 3, (if ν = i.succ then (1 : ℝ) else 0) * (if ρ = i.succ then 1 else 0) := by
  rw [(hasFDerivAt_flrwMetric hR').fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, sum_apply, stdBasis4_apply, PiLp.single_apply]
  congr 1
  · by_cases hμ : μ = 0 <;> simp [hμ, eq_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [eq_comm]

private theorem flrwChristoffel_eq {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (_hR' : HasDerivAt R R' (x 0)) (α β γ : Fin 4) :
    flrwChristoffel R x α β γ =
      2⁻¹ * ∑ l : Fin 4, flrwInvMetricMatrix (R (x 0)) α l *
        (fderiv ℝ (flrwMetric R) x (stdBasis4 β) (stdBasis4 γ) (stdBasis4 l) +
          fderiv ℝ (flrwMetric R) x (stdBasis4 γ) (stdBasis4 β) (stdBasis4 l) -
          fderiv ℝ (flrwMetric R) x (stdBasis4 l) (stdBasis4 β) (stdBasis4 γ)) := by
  rw [flrwChristoffel_def,
    TauCeti.Manifold.repr_christoffelSecondKind (flrwMetric_isSymm R x)
      (flrwMetric_nondegenerate hR) stdBasis4 β γ α,
    toMatrix₂_flrwMetric, flrwMetricMatrix_inv hR]

/-- Nonzero temporal-spatial-spatial Christoffel symbol `Γ^0_{ij} = R R' δ_{ij}`. -/
theorem flrwChristoffel_zero_succ_succ {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (i j : Fin 3) :
    flrwChristoffel R x 0 i.succ j.succ = if i = j then R (x 0) * R' else 0 := by
  rw [flrwChristoffel_eq hR hR', Fin.sum_univ_succ]
  simp only [flrwInvMetricMatrix_zero_zero, flrwInvMetricMatrix_apply_ne _ (zero_ne_succ _),
    zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [fderiv_flrwMetric_basis hR']
  simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_mul, zero_add, zero_sub, Fin.succ_inj]
  have hsum : (∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * if j = k then 1 else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [eq_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  by_cases hij : i = j <;> simp [hij]; ring

/-- Nonzero spatial-spatial-temporal Christoffel symbol `Γ^i_{j0} = (R' / R) δ^i_j`. -/
theorem flrwChristoffel_succ_succ_zero {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (i j : Fin 3) :
    flrwChristoffel R x i.succ j.succ 0 = if i = j then R' / R (x 0) else 0 := by
  rw [flrwChristoffel_eq hR hR', Fin.sum_univ_succ]
  simp only [flrwInvMetricMatrix_apply_ne _ (Fin.succ_ne_zero i), zero_mul, zero_add]
  rw [Finset.sum_eq_single i]
  · simp_rw [flrwInvMetricMatrix_succ_succ, fderiv_flrwMetric_basis hR']
    simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_mul, Fin.succ_inj, zero_add, sub_zero]
    have hsum : (∑ k : Fin 3, (if j = k then (1 : ℝ) else 0) * if i = k then 1 else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [eq_comm]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp; field_simp
    · simp [hij]
  · intro k _ hk; rw [flrwInvMetricMatrix_apply_ne _ (succ_ne_succ hk.symm), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Nonzero spatial-temporal-spatial Christoffel symbol `Γ^i_{0j} = (R' / R) δ^i_j`. -/
theorem flrwChristoffel_succ_zero_succ {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (i j : Fin 3) :
    flrwChristoffel R x i.succ 0 j.succ = if i = j then R' / R (x 0) else 0 := by
  rw [flrwChristoffel_def,
    TauCeti.Manifold.christoffelSecondKind_comm
      (Filter.Eventually.of_forall (flrwMetric_isSymm R)) (stdBasis4 0) (stdBasis4 j.succ)]
  exact flrwChristoffel_succ_succ_zero hR hR' i j

/-- Vanishing Christoffel symbol `Γ^0_{00} = 0`. -/
theorem flrwChristoffel_zero_zero_zero {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) : flrwChristoffel R x 0 0 0 = 0 := by
  rw [flrwChristoffel_eq hR hR', Fin.sum_univ_succ]; simp_rw [fderiv_flrwMetric_basis hR']
  simp [zero_ne_succ]

/-- Vanishing Christoffel symbol `Γ^0_{0i} = 0`. -/
theorem flrwChristoffel_zero_zero_succ {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (i : Fin 3) :
    flrwChristoffel R x 0 0 i.succ = 0 := by
  rw [flrwChristoffel_eq hR hR', Fin.sum_univ_succ]; simp_rw [fderiv_flrwMetric_basis hR']
  simp [zero_ne_succ]

/-- Vanishing Christoffel symbol `Γ^0_{i0} = 0`. -/
theorem flrwChristoffel_zero_succ_zero {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (i : Fin 3) :
    flrwChristoffel R x 0 i.succ 0 = 0 := by
  rw [flrwChristoffel_eq hR hR', Fin.sum_univ_succ]; simp_rw [fderiv_flrwMetric_basis hR']
  simp [zero_ne_succ]

/-- Vanishing Christoffel symbol `Γ^i_{00} = 0`. -/
theorem flrwChristoffel_succ_zero_zero {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (i : Fin 3) :
    flrwChristoffel R x i.succ 0 0 = 0 := by
  rw [flrwChristoffel_eq hR hR', Fin.sum_univ_succ]; simp_rw [fderiv_flrwMetric_basis hR']
  simp [zero_ne_succ]

/-- Vanishing Christoffel symbol `Γ^i_{jk} = 0`. -/
theorem flrwChristoffel_succ_succ_succ {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (i j k : Fin 3) :
    flrwChristoffel R x i.succ j.succ k.succ = 0 := by
  rw [flrwChristoffel_eq hR hR', Fin.sum_univ_succ]; simp_rw [fderiv_flrwMetric_basis hR']
  simp [Fin.succ_ne_zero]

/-! ### Massless Four-Momentum and Mass Shell -/

/-- Under `v = R² p` (`0 < R`), `covariantFourMomentum R v = covariantFourMomentumOfContra R p`. -/
theorem covariantFourMomentum_smul_sq {R : ℝ} (hR : 0 < R) (p : EuclideanSpace ℝ (Fin 3)) :
    covariantFourMomentum R (R ^ 2 • p) = covariantFourMomentumOfContra R p := by
  ext α
  refine Fin.cases ?_ (fun i ↦ by simp) α
  simp only [covariantFourMomentum_zero, covariantFourMomentumOfContra_zero, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)]
  field_simp [hR.ne']

/-- Contravariant mass-shell nullity (`m = 0`): `g_x(p, p) = 0`. -/
theorem flrwMetric_contravariantFourMomentum (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (p : EuclideanSpace ℝ (Fin 3)) :
    flrwMetric R x (contravariantFourMomentum (R (x 0)) p)
      (contravariantFourMomentum (R (x 0)) p) = 0 := by
  rw [flrwMetric_apply]
  simp only [contravariantFourMomentum_zero, contravariantFourMomentum_succ]
  have hnorm : (∑ i : Fin 3, p i * p i) = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ (sq (p i)).symm
  rw [hnorm]; ring

/-- Covariant mass-shell nullity (`m = 0`): `η^{αβ} v_α v_β = 0` for `R ≠ 0`. -/
theorem invMetric_covariantFourMomentum {R : ℝ} (hR : R ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ α : Fin 4, ∑ β : Fin 4,
      flrwInvMetricMatrix R α β * covariantFourMomentum R v α *
        covariantFourMomentum R v β = 0 := by
  rw [Fin.sum_univ_succ]
  have hzero : (∑ β : Fin 4, flrwInvMetricMatrix R 0 β *
      covariantFourMomentum R v 0 * covariantFourMomentum R v β) = -((R ^ 2)⁻¹ * ‖v‖ ^ 2) := by
    rw [Fin.sum_univ_succ]; simp [flrwInvMetricMatrix_apply_ne _ (zero_ne_succ _)]; ring
  have hsucc : ∀ i : Fin 3, (∑ β : Fin 4, flrwInvMetricMatrix R i.succ β *
      covariantFourMomentum R v i.succ * covariantFourMomentum R v β) = (R ^ 2)⁻¹ * (v i) ^ 2 := by
    intro i; rw [Fin.sum_univ_succ]
    simp only [flrwInvMetricMatrix_apply_ne _ (Fin.succ_ne_zero i), zero_mul, zero_add]
    rw [Finset.sum_eq_single i]
    · simp only [flrwInvMetricMatrix_succ_succ, covariantFourMomentum_succ]; ring
    · intro j _ hj; rw [flrwInvMetricMatrix_apply_ne _ (succ_ne_succ hj.symm), zero_mul, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hzero, hsucc, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  field_simp [hR]; ring

/-! ### Macroscopic Moments and Landau–Lifshitz Decomposition -/

private noncomputable def coordSignFlip (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.isometryOfInner
    { toFun := fun p ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ if k = i then -p k else p k)
      invFun := fun p ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ if k = i then -p k else p k)
      left_inv := fun p ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun p ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      map_add' := fun p q ↦ by ext k; by_cases hk : k = i <;> simp [hk]; ring
      map_smul' := fun r p ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    (fun p q ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, LinearEquiv.coe_mk]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : k = i <;> simp [hk])

private theorem coordSignFlip_apply (i k : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    coordSignFlip i p k = if k = i then -p k else p k := rfl

/-- Particle four-flow `N^α = R³ ∫ p^α f(p) dp / p^0`. -/
@[expose]
noncomputable def particleFourFlow (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun α : Fin 4 ↦
    R ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3),
      contravariantFourMomentum R p α * f p / contravariantFourMomentum R p 0

/-- Definitional unfolding of `particleFourFlow`. -/
theorem particleFourFlow_def (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    particleFourFlow R f = WithLp.toLp 2 fun α : Fin 4 ↦
      R ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3),
        contravariantFourMomentum R p α * f p / contravariantFourMomentum R p 0 := rfl

/-- Coordinate evaluation of `particleFourFlow`. -/
@[simp, grind =]
theorem particleFourFlow_apply (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (α : Fin 4) :
    particleFourFlow R f α = R ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3),
      contravariantFourMomentum R p α * f p / contravariantFourMomentum R p 0 := rfl

/-- Energy-momentum tensor `T^{αβ} = R³ ∫ p^α p^β f(p) dp / p^0`. -/
@[expose]
noncomputable def energyMomentumTensor (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β : Fin 4 ↦
    R ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3),
      contravariantFourMomentum R p α * contravariantFourMomentum R p β * f p /
        contravariantFourMomentum R p 0

/-- Definitional unfolding of `energyMomentumTensor`. -/
theorem energyMomentumTensor_def (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    energyMomentumTensor R f = Matrix.of fun α β : Fin 4 ↦
      R ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3),
        contravariantFourMomentum R p α * contravariantFourMomentum R p β * f p /
          contravariantFourMomentum R p 0 := rfl

/-- Entry evaluation of `energyMomentumTensor`. -/
@[simp, grind =]
theorem energyMomentumTensor_apply (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (α β : Fin 4) :
    energyMomentumTensor R f α β = R ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3),
      contravariantFourMomentum R p α * contravariantFourMomentum R p β * f p /
        contravariantFourMomentum R p 0 := rfl

/-- Particle number density `n = R³ ∫ f(p) dp`. -/
@[expose]
noncomputable def particleNumberDensity (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  R ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3), f p

/-- Definitional unfolding of `particleNumberDensity`. -/
theorem particleNumberDensity_def (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    particleNumberDensity R f = R ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3), f p := rfl

/-- Internal energy per particle `e = (R⁴ / n) ∫ |p| f(p) dp`. -/
@[expose]
noncomputable def internalEnergyPerParticle (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (R ^ 4 / particleNumberDensity R f) * ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p

/-- Definitional unfolding of `internalEnergyPerParticle`. -/
theorem internalEnergyPerParticle_def (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    internalEnergyPerParticle R f =
      (R ^ 4 / particleNumberDensity R f) * ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p := rfl

/-- Isotropic pressure `P = (R⁵ / 3) ∫ |p|² f(p) dp / p^0`. -/
@[expose]
noncomputable def isotropicPressure (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (R ^ 5 / 3) * ∫ p : EuclideanSpace ℝ (Fin 3),
    ‖p‖ ^ 2 * f p / contravariantFourMomentum R p 0

/-- Definitional unfolding of `isotropicPressure`. -/
theorem isotropicPressure_def (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    isotropicPressure R f =
      (R ^ 5 / 3) * ∫ p : EuclideanSpace ℝ (Fin 3),
        ‖p‖ ^ 2 * f p / contravariantFourMomentum R p 0 := rfl

private theorem integral_odd_isometry_eq_zero
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (hg : ∀ p, g (U p) = -g p) :
    ∫ p : EuclideanSpace ℝ (Fin 3), g p = 0 := by
  have heq : ∫ p : EuclideanSpace ℝ (Fin 3), g (U p) = ∫ p : EuclideanSpace ℝ (Fin 3), g p :=
    U.measurePreserving.integral_comp' (f := U.toMeasurableEquiv) g
  simp_rw [hg, integral_neg] at heq
  linarith

/-- For an isotropic distribution and `0 < R`, `N^α = n U^α`. -/
theorem particleFourFlow_eq_smul {R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hf : IsIsotropicDist f) :
    particleFourFlow R f = particleNumberDensity R f • landauLifshitzVelocity := by
  ext α
  refine Fin.cases ?_ (fun i ↦ ?_) α
  · simp only [particleFourFlow_apply, contravariantFourMomentum_zero, PiLp.smul_apply,
      smul_eq_mul, landauLifshitzVelocity_zero, mul_one, particleNumberDensity_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_three] with p hp
    field_simp [mul_ne_zero hR.ne' (norm_ne_zero_iff.2 hp)]
  · simp only [particleFourFlow_apply, contravariantFourMomentum_succ,
      contravariantFourMomentum_zero, PiLp.smul_apply, smul_eq_mul, landauLifshitzVelocity_succ,
      mul_zero]
    rw [integral_odd_isometry_eq_zero (LinearIsometryEquiv.neg ℝ)]
    · simp
    · intro p; simp [hf.neg_eq p]; ring

/-- Recovering `U^α` from normalized first momentum integral when `n ≠ 0` (`0 < R`,
isotropic `f`). -/
theorem landauLifshitzVelocity_eq_smul_integral {R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hf : IsIsotropicDist f) (hn : particleNumberDensity R f ≠ 0) :
    (R ^ 3 / particleNumberDensity R f) • WithLp.toLp 2 (fun α : Fin 4 ↦
      ∫ p : EuclideanSpace ℝ (Fin 3),
        contravariantFourMomentum R p α * f p / contravariantFourMomentum R p 0) =
      landauLifshitzVelocity := by
  have h1 : (particleNumberDensity R f)⁻¹ • particleFourFlow R f = landauLifshitzVelocity := by
    rw [particleFourFlow_eq_smul hR hf, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [← h1]; ext α; simp [particleFourFlow_apply]; ring

/-- Simplified formula `P = (R⁴ / 3) ∫ |p| f(p) dp` for `0 < R`. -/
theorem isotropicPressure_eq {R : ℝ} (hR : 0 < R) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    isotropicPressure R f = (R ^ 4 / 3) * ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p := by
  rw [isotropicPressure_def]
  have hpt : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      ‖p‖ ^ 2 * f p / contravariantFourMomentum R p 0) = fun p ↦ R⁻¹ * (‖p‖ * f p) := by
    ext p; by_cases hp : p = 0
    · simp [hp]
    · simp only [contravariantFourMomentum_zero]; field_simp [hR.ne', norm_ne_zero_iff.2 hp]
  rw [hpt, integral_const_mul]
  field_simp [hR.ne']

/-- Simplified formula `e = R (∫ |p| f) / (∫ f)` for `R ≠ 0` and nonzero particle integral. -/
theorem internalEnergyPerParticle_eq {R : ℝ} (hR : R ≠ 0) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∫ p : EuclideanSpace ℝ (Fin 3), f p ≠ 0) :
    internalEnergyPerParticle R f =
      R * (∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p) / ∫ p : EuclideanSpace ℝ (Fin 3), f p := by
  rw [internalEnergyPerParticle_def, particleNumberDensity_def]; field_simp [hR, hf]

/-- Ultrarelativistic equation of state `3 P = e n` for `0 < R` and nonzero particle integral. -/
theorem three_mul_isotropicPressure_eq {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∫ p : EuclideanSpace ℝ (Fin 3), f p ≠ 0) :
    3 * isotropicPressure R f = internalEnergyPerParticle R f * particleNumberDensity R f := by
  rw [isotropicPressure_eq hR, internalEnergyPerParticle_eq hR.ne' hf, particleNumberDensity_def]
  field_simp [hR.ne', hf]

private theorem integrable_spatial_sq_div {R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hf_int : Integrable f) (hpf_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * f p))
    (i : Fin 3) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      p i * p i * f p / contravariantFourMomentum R p 0) := by
  refine (hpf_int.norm.const_mul R⁻¹).mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · have hproj : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p i : ℝ)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hratio : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ ((p i : ℝ) * (p i : ℝ)) / (R * ‖p‖)) :=
      (hproj.mul hproj).stronglyMeasurable.div
        (continuous_const.mul continuous_norm).stronglyMeasurable
    have hprod : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ ((p i : ℝ) * (p i : ℝ)) / (R * ‖p‖) * f p) volume := by
      convert hratio.aestronglyMeasurable.mul hf_int.aestronglyMeasurable
    exact hprod.congr (Filter.Eventually.of_forall fun p ↦ by
      simp [contravariantFourMomentum_zero, mul_div_right_comm])
  · by_cases hp : p = 0
    · simp [hp]
    · have hp0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
      have hpi : |p i| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
      have hsq : p i ^ 2 ≤ ‖p‖ ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (p i), hpi]) hpi
      simp only [contravariantFourMomentum_zero, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hR, abs_of_pos (norm_pos_iff.2 hp)]
      calc |p i| * |p i| * |f p| / (R * ‖p‖)
          = (p i ^ 2 / (R * ‖p‖)) * |f p| := by rw [← abs_mul, ← sq, abs_sq]; ring
        _ ≤ (‖p‖ ^ 2 / (R * ‖p‖)) * |f p| := by gcongr
        _ = R⁻¹ * (‖p‖ * |f p|) := by field_simp [hR.ne', hp0]

private theorem integral_spatial_sq_eq {R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsIsotropicDist f) (i j : Fin 3) :
    (∫ p : EuclideanSpace ℝ (Fin 3), p i * p i * f p / contravariantFourMomentum R p 0) =
      ∫ p : EuclideanSpace ℝ (Fin 3), p j * p j * f p / contravariantFourMomentum R p 0 := by
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  rw [← U.measurePreserving.integral_comp' (f := U.toMeasurableEquiv)
    (fun p ↦ p j * p j * f p / contravariantFourMomentum R p 0)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have hUj : U p j = p i := by simp [U, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hfU : f (U p) = f p := (isIsotropicDist_iff f).mp hf U p
  simp [hUj, U.norm_map p, hfU]

/-- Landau–Lifshitz decomposition `T^{αβ} = (e n + P) U^α U^β + P η^{αβ}` for an isotropic
massless distribution. -/
theorem energyMomentumTensor_eq_landauLifshitz {R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hf : IsIsotropicDist f) (hf_int : Integrable f)
    (hpf_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * f p))
    (hf_ne : ∫ p : EuclideanSpace ℝ (Fin 3), f p ≠ 0) (α β : Fin 4) :
    energyMomentumTensor R f α β =
      (internalEnergyPerParticle R f * particleNumberDensity R f + isotropicPressure R f) *
          landauLifshitzVelocity α * landauLifshitzVelocity β +
        isotropicPressure R f * flrwInvMetricMatrix R α β := by
  have heos : internalEnergyPerParticle R f * particleNumberDensity R f =
      R ^ 4 * ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p := by
    rw [← three_mul_isotropicPressure_eq hR hf_ne, isotropicPressure_eq hR]; ring
  have hP := isotropicPressure_eq hR f
  refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β
  · simp only [energyMomentumTensor_apply, contravariantFourMomentum_zero,
      landauLifshitzVelocity_zero, mul_one, flrwInvMetricMatrix_zero_zero, mul_neg, heos, hP]
    have hpt : (fun p : EuclideanSpace ℝ (Fin 3) ↦
        R * ‖p‖ * (R * ‖p‖) * f p / (R * ‖p‖)) = fun p ↦ R * (‖p‖ * f p) := by
      ext p; by_cases hp : p = 0
      · simp [hp]
      · field_simp [hR.ne', norm_ne_zero_iff.2 hp]
    rw [hpt, integral_const_mul]; ring
  · simp only [energyMomentumTensor_apply, contravariantFourMomentum_zero,
      contravariantFourMomentum_succ, landauLifshitzVelocity_zero, landauLifshitzVelocity_succ,
      mul_zero, flrwInvMetricMatrix_apply_ne _ (zero_ne_succ j), zero_add]
    rw [integral_odd_isometry_eq_zero (LinearIsometryEquiv.neg ℝ)]
    · simp
    · intro p; simp [hf.neg_eq p]; ring
  · simp only [energyMomentumTensor_apply, contravariantFourMomentum_succ,
      contravariantFourMomentum_zero, landauLifshitzVelocity_succ, landauLifshitzVelocity_zero,
      mul_zero, zero_mul, flrwInvMetricMatrix_apply_ne _ (Fin.succ_ne_zero i), zero_add]
    rw [integral_odd_isometry_eq_zero (LinearIsometryEquiv.neg ℝ)]
    · simp
    · intro p; simp [hf.neg_eq p]; ring
  · by_cases hij : i = j
    · subst hij
      simp only [energyMomentumTensor_apply, contravariantFourMomentum_succ,
        contravariantFourMomentum_zero, landauLifshitzVelocity_succ, mul_zero, zero_add,
        flrwInvMetricMatrix_succ_succ, hP]
      have hsum : 3 * (∫ p : EuclideanSpace ℝ (Fin 3), p i * p i * f p / (R * ‖p‖)) =
          R⁻¹ * ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p := by
        calc 3 * (∫ p : EuclideanSpace ℝ (Fin 3), p i * p i * f p / (R * ‖p‖))
            = ∑ k : Fin 3, ∫ p : EuclideanSpace ℝ (Fin 3), p k * p k * f p / (R * ‖p‖) := by
              have hsame' : ∀ k : Fin 3,
                  (∫ p : EuclideanSpace ℝ (Fin 3), p k * p k * f p / (R * ‖p‖)) =
                    ∫ p : EuclideanSpace ℝ (Fin 3), p i * p i * f p / (R * ‖p‖) :=
                fun k ↦ integral_spatial_sq_eq hf k i
              simp [hsame']
          _ = ∫ p : EuclideanSpace ℝ (Fin 3), ∑ k : Fin 3, p k * p k * f p / (R * ‖p‖) :=
              (integral_finsetSum Finset.univ fun k _ ↦
                integrable_spatial_sq_div hR hf_int hpf_int k).symm
          _ = ∫ p : EuclideanSpace ℝ (Fin 3), R⁻¹ * (‖p‖ * f p) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
              have hnorm : (∑ k : Fin 3, p k * p k) = ‖p‖ ^ 2 := by
                rw [EuclideanSpace.real_norm_sq_eq]
                exact Finset.sum_congr rfl fun k _ ↦ (sq (p k)).symm
              simp_rw [← Finset.sum_div, ← Finset.sum_mul, hnorm]
              by_cases hp : p = 0
              · simp [hp]
              · field_simp [hR.ne', norm_ne_zero_iff.2 hp]
          _ = R⁻¹ * ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p := integral_const_mul _ _
      calc R ^ 3 * (∫ p : EuclideanSpace ℝ (Fin 3), p i * p i * f p / (R * ‖p‖))
          = (R ^ 3 / 3) * (3 * ∫ p : EuclideanSpace ℝ (Fin 3), p i * p i * f p / (R * ‖p‖)) := by
            ring
        _ = (R ^ 3 / 3) * (R⁻¹ * ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p) := by rw [hsum]
        _ = (R ^ 4 / 3) * (∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * f p) * (R ^ 2)⁻¹ := by
            field_simp [hR.ne']
    · simp only [energyMomentumTensor_apply, contravariantFourMomentum_succ,
        contravariantFourMomentum_zero, landauLifshitzVelocity_succ, mul_zero, zero_add,
        flrwInvMetricMatrix_apply_ne _ (succ_ne_succ hij)]
      rw [integral_odd_isometry_eq_zero (coordSignFlip i)]
      · simp
      · intro p
        have hne : j ≠ i := fun h ↦ hij h.symm
        have hf_flip : f (coordSignFlip i p) = f p :=
          (isIsotropicDist_iff f).mp hf (coordSignFlip i) p
        simp only [coordSignFlip_apply, ↓reduceIte, hne, (coordSignFlip i).norm_map p, hf_flip]
        ring

/-! ### Radiation Friedmann Equations, Scale Factor Uniqueness, and Spacetime Witness -/

/-- Radiation Friedmann and acceleration identity: `(R' / R)² = (8π/3) e n` and
`R'' / R = -(4π/3) (e n + 3 P)` with `3 P = e n` imply `(R' / R)² + R'' / R = 0`. -/
theorem friedmann_radiation_identity {R R' R'' e n P : ℝ}
    (hF : (R' / R) ^ 2 = (8 * Real.pi / 3) * (e * n))
    (hA : R'' / R = -(4 * Real.pi / 3) * (e * n + 3 * P)) (hEOS : 3 * P = e * n) :
    (R' / R) ^ 2 + R'' / R = 0 := by rw [hF, hA, hEOS]; ring

/-- Kinetic-macroscopic radiation Friedmann and acceleration identity: substituting the
ultrarelativistic kinetic equation of state `3 P = e n` (`three_mul_isotropicPressure_eq`) directly
into the Friedmann and acceleration equations yields `(R' / R t)² + R'' / R t = 0`. -/
theorem friedmann_radiation_identity_of_kinetic {R : ℝ → ℝ} {t R' R'' : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R t)
    (hF : ∫ p : EuclideanSpace ℝ (Fin 3), F p ≠ 0)
    (hFriedmann : (R' / R t) ^ 2 =
      (8 * Real.pi / 3) *
        (internalEnergyPerParticle (R t) F * particleNumberDensity (R t) F))
    (hAccel : R'' / R t = -(4 * Real.pi / 3) *
      (internalEnergyPerParticle (R t) F * particleNumberDensity (R t) F +
        3 * isotropicPressure (R t) F)) :
    (R' / R t) ^ 2 + R'' / R t = 0 :=
  friedmann_radiation_identity hFriedmann hAccel (three_mul_isotropicPressure_eq hR hF)

/-- Time-dependent kinetic-macroscopic radiation Friedmann ODE: if a positive scale factor `R`
and distribution family `F t` satisfy the Friedmann and acceleration equations with macroscopic
moments `(e(t), n(t), P(t))` at `t`, then `(R' t / R t)² + R'' t / R t = 0`. -/
theorem friedmann_radiation_ode_of_kinetic {R : ℝ → ℝ} {t : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R t)
    (hF : ∫ p : EuclideanSpace ℝ (Fin 3), F t p ≠ 0)
    (hFriedmann : (deriv R t / R t) ^ 2 =
      (8 * Real.pi / 3) *
        (internalEnergyPerParticle (R t) (F t) * particleNumberDensity (R t) (F t)))
    (hAccel : deriv (deriv R) t / R t = -(4 * Real.pi / 3) *
      (internalEnergyPerParticle (R t) (F t) * particleNumberDensity (R t) (F t) +
        3 * isotropicPressure (R t) (F t))) :
    (deriv R t / R t) ^ 2 + deriv (deriv R) t / R t = 0 :=
  friedmann_radiation_identity_of_kinetic hR hF hFriedmann hAccel

/-- Positivity of `flrwScaleFactor C t₀ t` for `0 < C` and `0 < t + t₀`. -/
theorem flrwScaleFactor_pos {C t₀ t : ℝ} (hC : 0 < C) (ht : 0 < t + t₀) :
    0 < flrwScaleFactor C t₀ t := mul_pos hC (Real.sqrt_pos.mpr ht)

/-- First derivative of `flrwScaleFactor C t₀` at `t` with `0 < t + t₀`. -/
theorem hasDerivAt_flrwScaleFactor {C t₀ t : ℝ} (ht : 0 < t + t₀) :
    HasDerivAt (flrwScaleFactor C t₀) (C / (2 * Real.sqrt (t + t₀))) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s + t₀)) (1 / (2 * Real.sqrt (t + t₀))) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sqrt ht.ne').comp t ((hasDerivAt_id t).add_const t₀)
  simpa [flrwScaleFactor_def, div_eq_mul_inv] using hsq.const_mul C

/-- Second derivative of `flrwScaleFactor C t₀` at `t` with `0 < t + t₀`. -/
theorem hasDerivAt_deriv_flrwScaleFactor {C t₀ t : ℝ} (ht : 0 < t + t₀) :
    HasDerivAt (deriv (flrwScaleFactor C t₀))
      (-C / (4 * (t + t₀) * Real.sqrt (t + t₀))) t := by
  have hloc : deriv (flrwScaleFactor C t₀) =ᶠ[nhds t]
      fun s ↦ C / (2 * Real.sqrt (s + t₀)) := by
    filter_upwards [(isOpen_Ioi (a := -t₀)).mem_nhds (by linarith : (-t₀) < t)] with s hs
    exact (hasDerivAt_flrwScaleFactor (by linarith [Set.mem_Ioi.mp hs])).deriv
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s + t₀)) (1 / (2 * Real.sqrt (t + t₀))) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sqrt ht.ne').comp t ((hasDerivAt_id t).add_const t₀)
  have hinv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (s + t₀))⁻¹)
      (-(1 / (2 * Real.sqrt (t + t₀))) / Real.sqrt (t + t₀) ^ 2) t :=
    hsq.fun_inv (Real.sqrt_ne_zero'.mpr ht)
  have hscaled := hinv.const_mul (C / 2)
  have heq_fn : (fun s : ℝ ↦ (C / 2) * (Real.sqrt (s + t₀))⁻¹) =
      fun s ↦ C / (2 * Real.sqrt (s + t₀)) := by ext s; ring
  have heq_val : (C / 2) * (-(1 / (2 * Real.sqrt (t + t₀))) / Real.sqrt (t + t₀) ^ 2) =
      -C / (4 * (t + t₀) * Real.sqrt (t + t₀)) := by
    rw [Real.sq_sqrt ht.le]; field_simp [Real.sqrt_ne_zero'.mpr ht, ht.ne']; ring
  rw [heq_fn, heq_val] at hscaled
  exact hscaled.congr_of_eventuallyEq hloc

/-- The explicit scale factor `R(t) = C √(t + t₀)` solves `(R' / R)² + R'' / R = 0`. -/
theorem flrwScaleFactor_friedmann_ode {C t₀ t : ℝ} (hC : 0 < C) (ht : 0 < t + t₀) :
    (deriv (flrwScaleFactor C t₀) t / flrwScaleFactor C t₀ t) ^ 2 +
      deriv (deriv (flrwScaleFactor C t₀)) t / flrwScaleFactor C t₀ t = 0 := by
  rw [(hasDerivAt_flrwScaleFactor ht).deriv, (hasDerivAt_deriv_flrwScaleFactor ht).deriv,
    flrwScaleFactor_def]
  field_simp [hC.ne', Real.sqrt_ne_zero'.mpr ht, ht.ne']
  rw [Real.sq_sqrt ht.le]; ring

/-- Conservation of `(R * R')' = 0` along any solution of `(R' / R)² + R'' / R = 0`. -/
theorem hasDerivAt_mul_deriv_eq_zero_of_friedmann_ode {R : ℝ → ℝ} {t R' R'' : ℝ}
    (hR : R t ≠ 0) (hR' : HasDerivAt R R' t) (hR'' : HasDerivAt (deriv R) R'' t)
    (hODE : (R' / R t) ^ 2 + R'' / R t = 0) :
    HasDerivAt (fun s ↦ R s * deriv R s) 0 t := by
  have hderiv : deriv R t = R' := hR'.deriv
  have hmul := hR'.mul hR''
  have hzero : R' * deriv R t + R t * R'' = 0 := by
    rw [hderiv]
    have hmul_sq : ((R' / R t) ^ 2 + R'' / R t) * R t ^ 2 = 0 := by rw [hODE, zero_mul]
    have hid : ((R' / R t) ^ 2 + R'' / R t) * R t ^ 2 = R' * R' + R t * R'' := by
      field_simp [hR]
    linarith
  rwa [hzero] at hmul

/-- Converse uniqueness for the radiation Friedmann ODE on `(a, ∞)` containing `0`: any positive
twice-differentiable scale factor `R` on `Set.Ioi a` (`a < 0`) with `0 < deriv R 0` solving
`(R' / R)² + R'' / R = 0` satisfies `(R * R')' = 0`, `R(t)² = R(0)² + 2 R(0) R'(0) t`, and
`R(t) = flrwScaleFactor C t₀ t` with `C = √(2 R(0) R'(0)) > 0` and `t₀ = R(0) / (2 R'(0)) > 0`. -/
theorem eq_flrwScaleFactor_of_friedmann_ode {R : ℝ → ℝ} {a : ℝ} (ha : a < 0)
    (hR_pos : ∀ t ∈ Set.Ioi a, 0 < R t)
    (hR_diff : DifferentiableOn ℝ R (Set.Ioi a))
    (hR'_diff : DifferentiableOn ℝ (deriv R) (Set.Ioi a))
    (hR'0 : 0 < deriv R 0)
    (hODE : ∀ t ∈ Set.Ioi a, (deriv R t / R t) ^ 2 + deriv (deriv R) t / R t = 0) :
    let C := Real.sqrt (2 * R 0 * deriv R 0)
    let t₀ := R 0 / (2 * deriv R 0)
    0 < C ∧ 0 < t₀ ∧
      (∀ t ∈ Set.Ioi a, R t ^ 2 = R 0 ^ 2 + 2 * R 0 * deriv R 0 * t) ∧
      (∀ t ∈ Set.Ioi a, R t = flrwScaleFactor C t₀ t) := by
  have h0I : (0 : ℝ) ∈ Set.Ioi a := ha
  have hR0 : 0 < R 0 := hR_pos 0 h0I
  have hprod_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt (fun s ↦ R s * deriv R s) 0 t := by
    intro t ht
    have h1 : HasDerivAt R (deriv R t) t :=
      (hR_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have h2 : HasDerivAt (deriv R) (deriv (deriv R) t) t :=
      (hR'_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    exact hasDerivAt_mul_deriv_eq_zero_of_friedmann_ode (hR_pos t ht).ne' h1 h2 (hODE t ht)
  have hprod_const : ∀ t ∈ Set.Ioi a, R t * deriv R t = R 0 * deriv R 0 := fun t ht ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hprod_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hprod_deriv s hs).deriv) ht h0I
  have hsq_deriv : ∀ t ∈ Set.Ioi a,
      HasDerivAt (fun s ↦ R s ^ 2 - (R 0 ^ 2 + 2 * R 0 * deriv R 0 * s)) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ R s ^ 2) (2 * R t * deriv R t) t := by
      simpa [pow_one, mul_comm, mul_assoc] using
        (hR_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt.fun_pow 2
    have h2 : HasDerivAt (fun s ↦ R 0 ^ 2 + 2 * R 0 * deriv R 0 * s) (2 * R 0 * deriv R 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * R 0 * deriv R 0)).const_add (R 0 ^ 2)
    have hsub := h1.sub h2
    have hzero : 2 * R t * deriv R t - 2 * R 0 * deriv R 0 = 0 := by
      have hp := hprod_const t ht
      linarith
    rwa [hzero] at hsub
  have hsq_eq : ∀ t ∈ Set.Ioi a, R t ^ 2 = R 0 ^ 2 + 2 * R 0 * deriv R 0 * t := by
    intro t ht
    have hc := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hsq_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hsq_deriv s hs).deriv) ht h0I
    have hzero : R 0 ^ 2 - (R 0 ^ 2 + 2 * R 0 * deriv R 0 * 0) = 0 := by ring
    rw [hzero] at hc
    exact sub_eq_zero.mp hc
  set C := Real.sqrt (2 * R 0 * deriv R 0)
  set t₀ := R 0 / (2 * deriv R 0)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have ht₀ : 0 < t₀ := by positivity
  refine ⟨hC, ht₀, hsq_eq, fun t ht ↦ ?_⟩
  have htt₀ : 0 < t + t₀ := by
    by_contra hle
    push Not at hle
    have hat : a < t := ht
    have hmem : -t₀ ∈ Set.Ioi a := show a < -t₀ by linarith
    have hsq0 := hsq_eq (-t₀) hmem
    have hval0 : R 0 ^ 2 + 2 * R 0 * deriv R 0 * (-t₀) = 0 := by
      dsimp only [t₀]
      field_simp [hR'0.ne']
      ring
    rw [hval0] at hsq0
    have hRneg : R (-t₀) = 0 := sq_eq_zero_iff.mp hsq0
    exact (hR_pos (-t₀) hmem).ne' hRneg
  have hflrw_sq : flrwScaleFactor C t₀ t ^ 2 = R t ^ 2 := by
    rw [flrwScaleFactor_apply, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt htt₀.le,
      hsq_eq t ht]
    dsimp only [t₀]
    field_simp [hR'0.ne']
    ring
  have hflrw_pos : 0 < flrwScaleFactor C t₀ t := flrwScaleFactor_pos hC htt₀
  exact (sq_eq_sq₀ (hR_pos t ht).le hflrw_pos.le).mp hflrw_sq.symm

/-- Converse uniqueness for the radiation Friedmann ODE stated with explicit derivative functions
`R'` and `R''` on `Set.Ioi a` (`a < 0`). -/
theorem eq_flrwScaleFactor_of_friedmann_ode_hasDerivAt {R R' R'' : ℝ → ℝ} {a : ℝ} (ha : a < 0)
    (hR_pos : ∀ t ∈ Set.Ioi a, 0 < R t)
    (hR_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt R (R' t) t)
    (hR'_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt R' (R'' t) t)
    (hR'0 : 0 < R' 0)
    (hODE : ∀ t ∈ Set.Ioi a, (R' t / R t) ^ 2 + R'' t / R t = 0) :
    let C := Real.sqrt (2 * R 0 * R' 0)
    let t₀ := R 0 / (2 * R' 0)
    0 < C ∧ 0 < t₀ ∧
      (∀ t ∈ Set.Ioi a, R t ^ 2 = R 0 ^ 2 + 2 * R 0 * R' 0 * t) ∧
      (∀ t ∈ Set.Ioi a, R t = flrwScaleFactor C t₀ t) := by
  have hR_diff : DifferentiableOn ℝ R (Set.Ioi a) :=
    fun t ht ↦ (hR_deriv t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (deriv R) R' (Set.Ioi a) :=
    fun t ht ↦ (hR_deriv t ht).deriv
  have hR'_diff : DifferentiableOn ℝ (deriv R) (Set.Ioi a) :=
    DifferentiableOn.congr (fun t ht ↦ (hR'_deriv t ht).differentiableAt.differentiableWithinAt)
      hderiv_eq
  have hR'0' : 0 < deriv R 0 := by rwa [hderiv_eq ha]
  have hODE' : ∀ t ∈ Set.Ioi a, (deriv R t / R t) ^ 2 + deriv (deriv R) t / R t = 0 := by
    intro t ht
    have hd1 : deriv R t = R' t := hderiv_eq ht
    have hd2 : deriv (deriv R) t = R'' t := by
      have hloc : deriv R =ᶠ[nhds t] R' :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) hderiv_eq
      rw [hloc.deriv_eq, (hR'_deriv t ht).deriv]
    rw [hd1, hd2]
    exact hODE t ht
  simpa only [hderiv_eq ha] using
    eq_flrwScaleFactor_of_friedmann_ode ha hR_pos hR_diff hR'_diff hR'0' hODE'

/-- Converse uniqueness for the radiation Friedmann ODE on `[0, ∞)`: any positive
twice-differentiable scale factor `R` on `Set.Ici (0 : ℝ)` with `0 < R' 0` solving
`(R' / R)² + R'' / R = 0` satisfies `R(t)² = R(0)² + 2 R(0) R'(0) t` and
`R(t) = flrwScaleFactor C t₀ t` for all `t ≥ 0`. -/
theorem eq_flrwScaleFactor_of_friedmann_ode_Ici {R R' R'' : ℝ → ℝ}
    (hR_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < R t)
    (hR_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt R (R' t) t)
    (hR'_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt R' (R'' t) t)
    (hR'0 : 0 < R' 0)
    (hODE : ∀ t ∈ Set.Ici (0 : ℝ), (R' t / R t) ^ 2 + R'' t / R t = 0) :
    let C := Real.sqrt (2 * R 0 * R' 0)
    let t₀ := R 0 / (2 * R' 0)
    0 < C ∧ 0 < t₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), R t ^ 2 = R 0 ^ 2 + 2 * R 0 * R' 0 * t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), R t = flrwScaleFactor C t₀ t) := by
  have h0I : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hR0 : 0 < R 0 := hR_pos 0 h0I
  have hprod_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s ↦ R s * R' s) 0 t := by
    intro t ht
    have hmul := (hR_deriv t ht).mul (hR'_deriv t ht)
    have hzero : R' t * R' t + R t * R'' t = 0 := by
      have hmul_sq : ((R' t / R t) ^ 2 + R'' t / R t) * R t ^ 2 = 0 := by
        rw [hODE t ht, zero_mul]
      have hid : ((R' t / R t) ^ 2 + R'' t / R t) * R t ^ 2 = R' t * R' t + R t * R'' t := by
        field_simp [(hR_pos t ht).ne']
      linarith
    rwa [hzero] at hmul
  have hprod_const : ∀ t ∈ Set.Ici (0 : ℝ), R t * R' t = R 0 * R' 0 := fun t ht ↦
    (convex_Ici (0 : ℝ) : Convex ℝ (Set.Ici (0 : ℝ))).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hprod_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hprod_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Ici 0 s hs)]
        simp)
      ht h0I
  have hsq_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ R s ^ 2 - (R 0 ^ 2 + 2 * R 0 * R' 0 * s)) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ R s ^ 2) (2 * R t * R' t) t := by
      simpa [pow_one, mul_comm, mul_assoc] using (hR_deriv t ht).fun_pow 2
    have h2 : HasDerivAt (fun s ↦ R 0 ^ 2 + 2 * R 0 * R' 0 * s) (2 * R 0 * R' 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * R 0 * R' 0)).const_add (R 0 ^ 2)
    have hsub := h1.sub h2
    have hzero : 2 * R t * R' t - 2 * R 0 * R' 0 = 0 := by
      have hp := hprod_const t ht
      linarith
    rwa [hzero] at hsub
  have hsq_eq : ∀ t ∈ Set.Ici (0 : ℝ), R t ^ 2 = R 0 ^ 2 + 2 * R 0 * R' 0 * t := by
    intro t ht
    have hc := (convex_Ici (0 : ℝ) : Convex ℝ (Set.Ici (0 : ℝ))).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hsq_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hsq_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Ici 0 s hs)]
        simp)
      ht h0I
    have hzero : R 0 ^ 2 - (R 0 ^ 2 + 2 * R 0 * R' 0 * 0) = 0 := by ring
    rw [hzero] at hc
    exact sub_eq_zero.mp hc
  set C := Real.sqrt (2 * R 0 * R' 0)
  set t₀ := R 0 / (2 * R' 0)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have ht₀ : 0 < t₀ := by positivity
  refine ⟨hC, ht₀, hsq_eq, fun t ht ↦ ?_⟩
  have htt₀ : 0 < t + t₀ := by linarith [Set.mem_Ici.mp ht]
  have hflrw_sq : flrwScaleFactor C t₀ t ^ 2 = R t ^ 2 := by
    rw [flrwScaleFactor_apply, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt htt₀.le,
      hsq_eq t ht]
    dsimp only [t₀]
    field_simp [hR'0.ne']
    ring
  exact (sq_eq_sq₀ (hR_pos t ht).le (flrwScaleFactor_pos hC htt₀).le).mp hflrw_sq.symm

/-- Open time domain `{t : ℝ | -t₀ < t}` on which the radiation-dominated FLRW scale factor
`R(t) = C √(t + t₀)` is smooth and strictly positive. -/
@[expose]
def flrwTimeDomain (t₀ : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨{t : ℝ | -t₀ < t}, isOpen_Ioi⟩

/-- Membership characterization for `flrwTimeDomain`. -/
@[simp, grind =]
theorem mem_flrwTimeDomain_iff (t₀ t : ℝ) : t ∈ flrwTimeDomain t₀ ↔ -t₀ < t := Iff.rfl

/-- Smoothness of `t ↦ flrwScaleFactor C t₀ t` on `flrwTimeDomain t₀`. -/
theorem contMDiff_flrwScaleFactor (C t₀ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : flrwTimeDomain t₀ ↦ flrwScaleFactor C t₀ t.1) := by
  have hcont : ContDiffOn ℝ ∞ (fun s : ℝ ↦ C * Real.sqrt (s + t₀)) (flrwTimeDomain t₀) := by
    intro s hs
    have hs' : 0 < s + t₀ := by linarith [(mem_flrwTimeDomain_iff t₀ s).mp hs]
    have hsqrt : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : ℝ ↦ Real.sqrt (y + t₀)) s :=
      (contDiffAt_id.add contDiffAt_const).sqrt hs'.ne'
    exact (contDiffAt_const.mul hsqrt).contDiffWithinAt
  exact (contMDiffOn_iff_contDiffOn.mpr hcont).comp_contMDiff contMDiff_subtype_val
    fun t ↦ t.2

/-- Canonical Lorentzian warped-product metric on `flrwTimeDomain t₀ × EuclideanSpace ℝ (Fin 3)`
for the explicit radiation-dominated FLRW scale factor `R(t) = C √(t + t₀)` (`0 < C`). -/
@[expose]
noncomputable def flrwScaleFactorSpacetimeMetric {C t₀ : ℝ} (hC : 0 < C) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))))
      (M := flrwTimeDomain t₀ × EuclideanSpace ℝ (Fin 3)) :=
  flrwSpacetimeMetric (flrwTimeDomain t₀) (fun t ↦ flrwScaleFactor C t₀ t.1)
    (contMDiff_flrwScaleFactor C t₀)
    (fun t ↦ flrwScaleFactor_pos hC (by linarith [(mem_flrwTimeDomain_iff t₀ t.1).mp t.2]))

/-- Canonical future time orientation on `flrwTimeDomain t₀ × EuclideanSpace ℝ (Fin 3)` for
`R(t) = C √(t + t₀)` (`0 < C`). -/
@[expose]
noncomputable def flrwScaleFactorTimeOrientation {C t₀ : ℝ} (hC : 0 < C) :
    TauCeti.Manifold.TimeOrientation (flrwScaleFactorSpacetimeMetric (t₀ := t₀) hC) :=
  flrwTimeOrientation (flrwTimeDomain t₀) (fun t ↦ flrwScaleFactor C t₀ t.1)
    (contMDiff_flrwScaleFactor C t₀)
    (fun t ↦ flrwScaleFactor_pos hC (by linarith [(mem_flrwTimeDomain_iff t₀ t.1).mp t.2]))

/-- Non-vacuity witness instantiating the canonical `3+1` Lorentzian GRW spacetime carrier,
time orientation, future-timelike velocity `U^α`, and future-lightlike four-momentum `p^α`
for `R(t) = C √(t + t₀)` (`0 < C`, `0 < t₀`). -/
theorem flrwScaleFactor_spacetime_witness {C t₀ : ℝ} (hC : 0 < C) (ht₀ : 0 < t₀) :
    let q₀ : flrwTimeDomain t₀ × EuclideanSpace ℝ (Fin 3) :=
      (⟨0, (mem_flrwTimeDomain_iff t₀ 0).mpr (neg_lt_zero.mpr ht₀)⟩, 0)
    let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    TauCeti.Manifold.IsLorentzianMetric 3 (flrwScaleFactorSpacetimeMetric (t₀ := t₀) hC) ∧
      TauCeti.Manifold.IsFutureTimelikeVector
        (flrwScaleFactorTimeOrientation (t₀ := t₀) hC) q₀
        (flrwTangentEquiv (flrwTimeDomain t₀) q₀ landauLifshitzVelocity) ∧
      TauCeti.Manifold.IsLightlikeVector
        (flrwScaleFactorSpacetimeMetric (t₀ := t₀) hC) q₀
        (flrwTangentEquiv (flrwTimeDomain t₀) q₀
          (contravariantFourMomentum (flrwScaleFactor C t₀ q₀.1.1) p₀)) ∧
      TauCeti.Manifold.IsFutureCausalVector
        (flrwScaleFactorTimeOrientation (t₀ := t₀) hC) q₀
        (flrwTangentEquiv (flrwTimeDomain t₀) q₀
          (contravariantFourMomentum (flrwScaleFactor C t₀ q₀.1.1) p₀)) := by
  intro q₀ p₀
  have hp₀ : p₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [p₀] at h0
  exact ⟨isLorentzianMetric_flrwSpacetimeMetric _ _ _ _,
    isFutureTimelikeVector_landauLifshitzVelocity _ _ _ _ q₀,
    isLightlikeVector_contravariantFourMomentum _ _ _ _ q₀ hp₀,
    isFutureCausalVector_contravariantFourMomentum _ _ _ _ q₀ hp₀⟩

end Papers.arxiv_2104_13405

end
