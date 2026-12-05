module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "The generalized Ermakov conservative system: A discussion", arXiv:2109.06276 (v1),
   https://arxiv.org/abs/2109.06276, DOI: https://doi.org/10.1140/epjp/s13360-021-01946-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2109_06276.GeneralizedErmakov
public import Papers.arxiv_2109_06276.PointNoether
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Polar

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Gradient Killing Symmetries of the 2d Ermakov System and Polar Comparison

Formalization of Subsection 4.3 (`\label{sec.erm.grKV}`) of Antonios Mitsopoulos and Michael
Tsamparlis, *"The generalized Ermakov conservative system: A discussion"*, `arXiv:2109.06276v1`
(`main.tex`, lines 345–414), proved under standard Lean axioms.

## Main declarations

* `linearKillingPotential`, `linearKillingField`, `mgradient_linearKillingPotential`,
  `isKillingField_linearKillingField`: Euclidean gradient Killing field `b₁ ∂_X + b₂ ∂_Y`.
* `ermakovKillingProfile`, `ermakovKillingPotentialV1`, `ermakovKillingDomain`,
  `ermakovPotential_ermakovKillingProfile`, `killing_pde_ermakovPotential_iff_ode`,
  `ermakovKilling_ode_iff_hasDerivAt_zero`, `exists_ermakovKillingProfile_of_killing_pde`:
  superintegrable potential `V₁ = k / (b₁ Y - b₂ X)²` and both directions of
  `b₁ V_{,X} + b₂ V_{,Y} = 0`.
* `ermakovI21`, `ermakovF31`, `ermakovI31`, `isPointNoetherSymmetryOn_ermakovCase21`,
  `isPointNoetherSymmetryOn_ermakovCase31`, `hasDerivAt_ermakovI21`, `hasDerivAt_ermakovI31`:
  Case 2 and Case 3 point Noether symmetries and conserved integrals `I₂₁, I₃₁` along solutions.
* `planarPolarPoint`, `planarPolarVelocity`, `polarMetricMatrix`, `polarGeneralizedMomentum`,
  `polarGeneratorA21`, `polarGeneratorA31`, `naz_b01_potential`, `naz_b10_potential`: polar
  metric `diag(1, r²)`, generalized momenta `(r', r² θ')`, polar forms, and Naz (2020) reductions.

## Source correspondence

- `main.tex`, Subsection 4.3 (`\label{sec.erm.grKV}`, lines 345–414).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_06276

open Bundle CovariantDerivative Filter Function Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

private lemma ext_plane {p r : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = r 0) (h1 : p 1 = r 1) :
    p = r := by ext i; fin_cases i; exacts [h0, h1]

private lemma hasGradientAt_of_hasFDerivAt_plane2 {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {g₀ g₁ : ℝ}
    (hV : HasFDerivAt V
      (g₀ • @EuclideanSpace.proj (Fin 2) ℝ _ 0 + g₁ • @EuclideanSpace.proj (Fin 2) ℝ _ 1) q) :
    HasGradientAt V !₂[g₀, g₁] q := by
  rw [hasGradientAt_iff_hasFDerivAt]; refine hV.congr_fderiv ?_
  ext w; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma eq_of_hasDerivAt_zero_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {f : ℝ → ℝ} (hf : ∀ w ∈ J, HasDerivAt f 0 w) {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) :
    f u = f v := by
  have hIcc : ∀ {a b : ℝ}, a < b → (∀ w ∈ Icc a b, HasDerivAt f 0 w) → f a = f b := by
    intro a b hab h
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab
      (fun w hw ↦ (h w hw).continuousAt.continuousWithinAt)
      fun w hw ↦ h w (Ioo_subset_Icc_self hw)
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')]
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact hIcc hlt fun w hw ↦ hf w (hJ.out hu hv hw)
  · rfl
  · exact (hIcc hgt fun w hw ↦ hf w (hJ.out hv hu hw)).symm

private lemma tangentSpaceCastModel_mgradient_plane (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f q) = gradient f q :=
  mgradient_eq_gradient_of_eq rfl f q

private lemma inner_symm_tangent_plane (w q : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm w) v =
      inner ℝ w (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q v) := by
  rw [inner_tangentSpace_vectorSpace]; rfl

private lemma tangentSpaceCastModel_curveVelocity_plane
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (q s)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q s) = deriv q s := by
  rw [curveVelocity_eq_deriv]; rfl

/-! ### 1. Gradient Killing Vector `b₁ ∂_X + b₂ ∂_Y` and Superintegrable Potential `V₁` -/

/-- Linear Killing potential `Φ(X, Y) = b₁ X + b₂ Y` on `EuclideanSpace ℝ (Fin 2)`. -/
def linearKillingPotential (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ := b₁ * q 0 + b₂ * q 1
/-- Unapplied definitional unfolding of `linearKillingPotential`. -/
theorem linearKillingPotential_def (b₁ b₂ : ℝ) :
    linearKillingPotential b₁ b₂ = fun q : EuclideanSpace ℝ (Fin 2) ↦ b₁ * q 0 + b₂ * q 1 := by rfl
/-- Pointwise evaluation of `linearKillingPotential`. -/
@[simp, grind =] theorem linearKillingPotential_apply (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    linearKillingPotential b₁ b₂ q = b₁ * q 0 + b₂ * q 1 := by rfl

/-- Constant Euclidean vector field `b₁ ∂_X + b₂ ∂_Y` on `EuclideanSpace ℝ (Fin 2)`. -/
def linearKillingField (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[b₁, b₂]
/-- Unapplied definitional unfolding of `linearKillingField`. -/
theorem linearKillingField_def (b₁ b₂ : ℝ) : linearKillingField b₁ b₂ = fun q ↦
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[b₁, b₂] := by rfl
/-- Pointwise evaluation of `linearKillingField`. -/
@[simp, grind =] theorem linearKillingField_apply (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    linearKillingField b₁ b₂ q =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[b₁, b₂] := by rfl

/-- Smoothness (`C^n`) of `linearKillingPotential` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_linearKillingPotential {n : WithTop ℕ∞} (b₁ b₂ : ℝ) :
    ContDiff ℝ n (linearKillingPotential b₁ b₂) := by
  rw [linearKillingPotential_def]
  exact (contDiff_const.mul (@EuclideanSpace.proj (Fin 2) ℝ _ 0).contDiff).add
    (contDiff_const.mul (@EuclideanSpace.proj (Fin 2) ℝ _ 1).contDiff)

/-- Manifold smoothness (`C^∞`) of `linearKillingPotential`. -/
theorem contMDiff_linearKillingPotential (b₁ b₂ : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (linearKillingPotential b₁ b₂) :=
  (contDiff_linearKillingPotential b₁ b₂).contMDiff

/-- Euclidean gradient of `linearKillingPotential` at `q`. -/
theorem hasGradientAt_linearKillingPotential (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (linearKillingPotential b₁ b₂) !₂[b₁, b₂] q := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := @EuclideanSpace.proj (Fin 2) ℝ _ 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := @EuclideanSpace.proj (Fin 2) ℝ _ 1
  apply hasGradientAt_of_hasFDerivAt_plane2
  exact (((p₀.hasFDerivAt (x := q)).const_mul b₁).add
    ((p₁.hasFDerivAt (x := q)).const_mul b₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (linearKillingPotential_apply ..).symm)

/-- Explicit formula for `gradient (linearKillingPotential b₁ b₂) q`. -/
theorem gradient_linearKillingPotential (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    gradient (linearKillingPotential b₁ b₂) q = !₂[b₁, b₂] :=
  (hasGradientAt_linearKillingPotential b₁ b₂ q).gradient

/-- The Riemannian gradient of `linearKillingPotential b₁ b₂` is `linearKillingField b₁ b₂`. -/
theorem mgradient_linearKillingPotential (b₁ b₂ : ℝ) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (linearKillingPotential b₁ b₂) =
      linearKillingField b₁ b₂ := by
  ext q : 1; apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).injective
  rw [tangentSpaceCastModel_mgradient_plane, gradient_linearKillingPotential,
    linearKillingField_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The constant vector field `linearKillingField b₁ b₂ = b₁ ∂_X + b₂ ∂_Y` is a Killing field. -/
theorem isKillingField_linearKillingField (b₁ b₂ : ℝ) :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (linearKillingField b₁ b₂) := by
  rw [← isConformalKillingFieldWith_zero_iff, isConformalKillingFieldWith_model_space_iff]
  simp only [linearKillingField_apply, ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply,
    zero_mul]
  exact ⟨contDiff_const, fun _ _ ↦ by simp⟩

/-- Profile `N(u) = k / (b₁ u - b₂)²` of the gradient-Killing Ermakov potential. -/
def ermakovKillingProfile (k b₁ b₂ u : ℝ) : ℝ := k / (b₁ * u - b₂) ^ 2
/-- Unapplied definitional unfolding of `ermakovKillingProfile`. -/
theorem ermakovKillingProfile_def (k b₁ b₂ : ℝ) :
    ermakovKillingProfile k b₁ b₂ = fun u : ℝ ↦ k / (b₁ * u - b₂) ^ 2 := by rfl
/-- Pointwise evaluation of `ermakovKillingProfile`. -/
@[simp, grind =] theorem ermakovKillingProfile_apply (k b₁ b₂ u : ℝ) :
    ermakovKillingProfile k b₁ b₂ u = k / (b₁ * u - b₂) ^ 2 := by rfl

/-- Superintegrable potential `V₁(X, Y) = k / (b₁ Y - b₂ X)²` selected by `b₁ ∂_X + b₂ ∂_Y`. -/
def ermakovKillingPotentialV1 (k b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  k / (b₁ * q 1 - b₂ * q 0) ^ 2
/-- Unapplied definitional unfolding of `ermakovKillingPotentialV1`. -/
theorem ermakovKillingPotentialV1_def (k b₁ b₂ : ℝ) :
    ermakovKillingPotentialV1 k b₁ b₂ = fun q ↦ k / (b₁ * q 1 - b₂ * q 0) ^ 2 := by rfl
/-- Pointwise evaluation of `ermakovKillingPotentialV1`. -/
@[simp, grind =] theorem ermakovKillingPotentialV1_apply (k b₁ b₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ermakovKillingPotentialV1 k b₁ b₂ q = k / (b₁ * q 1 - b₂ * q 0) ^ 2 := by rfl

/-- Regular domain `{q | b₁ Y - b₂ X ≠ 0}` of `ermakovKillingPotentialV1`. -/
def ermakovKillingDomain (b₁ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q : EuclideanSpace ℝ (Fin 2) | b₁ * q 1 - b₂ * q 0 ≠ 0}
/-- Definitional unfolding of `ermakovKillingDomain`. -/
theorem ermakovKillingDomain_def (b₁ b₂ : ℝ) :
    ermakovKillingDomain b₁ b₂ = {q : EuclideanSpace ℝ (Fin 2) | b₁ * q 1 - b₂ * q 0 ≠ 0} := by rfl
/-- Membership characterization for `ermakovKillingDomain`. -/
@[simp, grind =] theorem mem_ermakovKillingDomain_iff {b₁ b₂ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ ermakovKillingDomain b₁ b₂ ↔ b₁ * q 1 - b₂ * q 0 ≠ 0 := by rfl

/-- The regular domain `ermakovKillingDomain b₁ b₂` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_ermakovKillingDomain (b₁ b₂ : ℝ) : IsOpen (ermakovKillingDomain b₁ b₂) :=
  isOpen_ne_fun
    ((continuous_const.mul (@EuclideanSpace.proj (Fin 2) ℝ _ 1).continuous).sub
      (continuous_const.mul (@EuclideanSpace.proj (Fin 2) ℝ _ 0).continuous))
    continuous_const

/-- Away from `X = 0`, `ermakovPotential (ermakovKillingProfile k b₁ b₂)` equals `V₁`. -/
theorem ermakovPotential_ermakovKillingProfile {k b₁ b₂ : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ≠ 0) :
    ermakovPotential (ermakovKillingProfile k b₁ b₂) q = ermakovKillingPotentialV1 k b₁ b₂ q := by
  rw [ermakovPotential_apply, ermakovKillingProfile_apply, ermakovKillingPotentialV1_apply]
  rw [show b₁ * (q 1 / q 0) - b₂ = (b₁ * q 1 - b₂ * q 0) / q 0 by field_simp [hq]]
  by_cases hd : b₁ * q 1 - b₂ * q 0 = 0
  · simp [hd]
  · field_simp [hq, hd]

/-- Smoothness (`ContDiffOn`) of `ermakovKillingPotentialV1` on `ermakovKillingDomain`. -/
theorem contDiffOn_ermakovKillingPotentialV1 {n : WithTop ℕ∞} (k b₁ b₂ : ℝ) :
    ContDiffOn ℝ n (ermakovKillingPotentialV1 k b₁ b₂) (ermakovKillingDomain b₁ b₂) := by
  rw [ermakovKillingPotentialV1_def]
  have hlin : ContDiffOn ℝ n (fun q : EuclideanSpace ℝ (Fin 2) ↦ b₁ * q 1 - b₂ * q 0)
      (ermakovKillingDomain b₁ b₂) :=
    ((contDiff_const.mul (@EuclideanSpace.proj (Fin 2) ℝ _ 1).contDiff).sub
      (contDiff_const.mul (@EuclideanSpace.proj (Fin 2) ℝ _ 0).contDiff)).contDiffOn
  exact contDiffOn_const.div (hlin.pow 2) fun _ hq ↦ pow_ne_zero 2 hq

/-- Manifold smoothness (`ContMDiffOn`) of `ermakovKillingPotentialV1` on `ermakovKillingDomain`. -/
theorem contMDiffOn_ermakovKillingPotentialV1 {n : WithTop ℕ∞} (k b₁ b₂ : ℝ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) n
      (ermakovKillingPotentialV1 k b₁ b₂) (ermakovKillingDomain b₁ b₂) :=
  contMDiffOn_iff_contDiffOn.mpr (contDiffOn_ermakovKillingPotentialV1 k b₁ b₂)

/-- Explicit Euclidean `HasGradientAt` for `ermakovKillingPotentialV1` on its regular domain. -/
theorem hasGradientAt_ermakovKillingPotentialV1 {k b₁ b₂ : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ ermakovKillingDomain b₁ b₂) :
    HasGradientAt (ermakovKillingPotentialV1 k b₁ b₂)
      !₂[2 * k * b₂ / (b₁ * q 1 - b₂ * q 0) ^ 3, -2 * k * b₁ / (b₁ * q 1 - b₂ * q 0) ^ 3] q := by
  rw [mem_ermakovKillingDomain_iff] at hq
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := @EuclideanSpace.proj (Fin 2) ℝ _ 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := @EuclideanSpace.proj (Fin 2) ℝ _ 1
  apply hasGradientAt_of_hasFDerivAt_plane2
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ b₁ * x 1 - b₂ * x 0)
      (b₁ • p₁ - b₂ • p₀) q :=
    ((p₁.hasFDerivAt (x := q)).const_mul b₁).sub ((p₀.hasFDerivAt (x := q)).const_mul b₂)
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (b₁ * x 1 - b₂ * x 0) ^ 2)
      ((2 * (b₁ * q 1 - b₂ * q 0)) • (b₁ • p₁ - b₂ • p₀)) q := by
    simpa [sq] using (hlin.fun_mul hlin).congr_fderiv (by ext w; simp; ring)
  have hf := (((hasDerivAt_inv (pow_ne_zero 2 hq)).comp_hasFDerivAt q hsq).const_mul k)
    |>.congr_of_eventuallyEq (f₁ := ermakovKillingPotentialV1 k b₁ b₂)
      (Eventually.of_forall fun x ↦ by
        simp only [Function.comp_apply, ermakovKillingPotentialV1_apply, div_eq_mul_inv])
  refine hf.congr_fderiv ?_
  ext w; simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, p₀, p₁]
  field_simp [hq]; ring

/-- Explicit Euclidean gradient of `ermakovKillingPotentialV1` on `ermakovKillingDomain`. -/
theorem gradient_ermakovKillingPotentialV1 {k b₁ b₂ : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ ermakovKillingDomain b₁ b₂) :
    gradient (ermakovKillingPotentialV1 k b₁ b₂) q =
      !₂[2 * k * b₂ / (b₁ * q 1 - b₂ * q 0) ^ 3, -2 * k * b₁ / (b₁ * q 1 - b₂ * q 0) ^ 3] :=
  (hasGradientAt_ermakovKillingPotentialV1 hq).gradient

/-- Forward Killing PDE (`eq.PN5b`, `ψ_B = 0, c₁ = 0`): `b₁ V_{1,X} + b₂ V_{1,Y} = 0`. -/
theorem inner_linearKillingField_mgradient_ermakovKillingPotentialV1 {k b₁ b₂ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ ermakovKillingDomain b₁ b₂) :
    inner ℝ (linearKillingField b₁ b₂ q)
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovKillingPotentialV1 k b₁ b₂) q) = 0 := by
  rw [linearKillingField_apply, inner_symm_tangent_plane, tangentSpaceCastModel_mgradient_plane,
    gradient_ermakovKillingPotentialV1 hq, inner_euclideanPlane]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Pointwise expansion of `b₁ V_{,X} + b₂ V_{,Y}` for `V(X, Y) = N(Y / X) / X²`. -/
theorem inner_linearKilling_gradient_ermakovPotential {b₁ b₂ : ℝ} {N : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    inner ℝ !₂[b₁, b₂] (gradient (ermakovPotential N) q) =
      ((b₂ - b₁ * (q 1 / q 0)) * deriv N (q 1 / q 0) - 2 * b₁ * N (q 1 / q 0)) / (q 0) ^ 3 := by
  rw [inner_euclideanPlane, gradient_ermakovPotential_zero hq hN,
    gradient_ermakovPotential_one hq hN]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hq]; ring

/-- **Converse ODE characterization (Part 1).** For differentiable `N` on `J ⊆ ℝ`,
`b₁ V_{,X} + b₂ V_{,Y} = 0` for `X ≠ 0, Y / X ∈ J` iff `(b₂ - b₁ u) N'(u) = 2 b₁ N(u)` on `J`. -/
theorem killing_pde_ermakovPotential_iff_ode {b₁ b₂ : ℝ} {N : ℝ → ℝ} {J : Set ℝ}
    (hN : ∀ u ∈ J, DifferentiableAt ℝ N u) :
    (∀ q : EuclideanSpace ℝ (Fin 2), q 0 ≠ 0 → q 1 / q 0 ∈ J →
      inner ℝ !₂[b₁, b₂] (gradient (ermakovPotential N) q) = 0) ↔
      ∀ u ∈ J, (b₂ - b₁ * u) * deriv N u = 2 * b₁ * N u := by
  refine ⟨fun hpde u hu ↦ ?_, fun hode q hq0 hqu ↦ ?_⟩
  · let q : EuclideanSpace ℝ (Fin 2) := !₂[1, u]
    have hq0 : q 0 ≠ 0 := by simp [q]
    have hqu : q 1 / q 0 = u := by simp [q]
    have h0 := hpde q hq0 (hqu.symm ▸ hu)
    rw [inner_linearKilling_gradient_ermakovPotential hq0 (hqu.symm ▸ hN u hu), hqu] at h0
    linarith [(div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 3 hq0)]
  · rw [inner_linearKilling_gradient_ermakovPotential hq0 (hN _ hqu), hode _ hqu, sub_self,
      zero_div]

/-- **Converse ODE characterization (Part 2).** Away from `b₁ u - b₂ = 0`, the ODE
`(b₂ - b₁ u) N'(u) = 2 b₁ N(u)` on `J` holds iff `(b₁ u - b₂)² N(u)` has zero derivative on `J`. -/
theorem ermakovKilling_ode_iff_hasDerivAt_zero {b₁ b₂ : ℝ} {N : ℝ → ℝ} {J : Set ℝ}
    (hN : ∀ u ∈ J, DifferentiableAt ℝ N u) (hJ_ne : ∀ u ∈ J, b₁ * u - b₂ ≠ 0) :
    (∀ u ∈ J, (b₂ - b₁ * u) * deriv N u = 2 * b₁ * N u) ↔
      ∀ u ∈ J, HasDerivAt (fun w ↦ (b₁ * w - b₂) ^ 2 * N w) 0 u := by
  have hd : ∀ u ∈ J, HasDerivAt (fun w ↦ (b₁ * w - b₂) ^ 2 * N w)
      ((b₁ * u - b₂) * (2 * b₁ * N u - (b₂ - b₁ * u) * deriv N u)) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ b₁ * w - b₂) b₁ u := by
      simpa using ((hasDerivAt_id' u).const_mul b₁).sub_const b₂
    exact ((hlin.pow 2).mul (hN u hu).hasDerivAt).congr_deriv (by simp only [Pi.pow_apply]; ring)
  refine ⟨fun hode u hu ↦ (hd u hu).congr_deriv (by rw [hode u hu, sub_self, mul_zero]),
    fun hzero u hu ↦ ?_⟩
  linarith [(mul_eq_zero.mp ((hd u hu).unique (hzero u hu))).resolve_left (hJ_ne u hu)]

/-- **Converse ODE characterization (Part 3).** On any preconnected `J ⊆ ℝ` avoiding `b₁ u = b₂`,
every differentiable `N` solving `b₁ V_{,X} + b₂ V_{,Y} = 0` has `N(u) = k / (b₁ u - b₂)²`. -/
theorem exists_ermakovKillingProfile_of_killing_pde {b₁ b₂ : ℝ} {N : ℝ → ℝ} {J : Set ℝ}
    (hJ_conn : IsPreconnected J) (hN : ∀ u ∈ J, DifferentiableAt ℝ N u)
    (hJ_ne : ∀ u ∈ J, b₁ * u - b₂ ≠ 0)
    (hpde : ∀ q : EuclideanSpace ℝ (Fin 2), q 0 ≠ 0 → q 1 / q 0 ∈ J →
      inner ℝ !₂[b₁, b₂] (gradient (ermakovPotential N) q) = 0) :
    ∃ k : ℝ, ∀ u ∈ J, N u = ermakovKillingProfile k b₁ b₂ u := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, fun _ h ↦ False.elim h⟩
  · have hzero := (ermakovKilling_ode_iff_hasDerivAt_zero hN hJ_ne).mp
      ((killing_pde_ermakovPotential_iff_ode hN).mp hpde)
    refine ⟨(b₁ * u₀ - b₂) ^ 2 * N u₀, fun u hu ↦ ?_⟩
    have := hJ_ne u hu
    rw [ermakovKillingProfile_apply,
      ← eq_of_hasDerivAt_zero_ordConnected hJ_conn.ordConnected hzero hu hu₀]
    field_simp

/-- **Two-way characterization on open intervals.** On open preconnected `J ⊆ ℝ` with
`b₁ u - b₂ ≠ 0`, `b₁ V_{,X} + b₂ V_{,Y} = 0` iff `N = ermakovKillingProfile k b₁ b₂` on `J`. -/
theorem killing_pde_ermakovPotential_iff_exists_ermakovKillingProfile {b₁ b₂ : ℝ} {N : ℝ → ℝ}
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J)
    (hN : ∀ u ∈ J, DifferentiableAt ℝ N u) (hJ_ne : ∀ u ∈ J, b₁ * u - b₂ ≠ 0) :
    (∀ q : EuclideanSpace ℝ (Fin 2), q 0 ≠ 0 → q 1 / q 0 ∈ J →
      inner ℝ !₂[b₁, b₂] (gradient (ermakovPotential N) q) = 0) ↔
      ∃ k : ℝ, ∀ u ∈ J, N u = ermakovKillingProfile k b₁ b₂ u := by
  refine ⟨exists_ermakovKillingProfile_of_killing_pde hJ_conn hN hJ_ne, fun ⟨k, hk⟩ ↦ ?_⟩
  rw [killing_pde_ermakovPotential_iff_ode hN, ermakovKilling_ode_iff_hasDerivAt_zero hN hJ_ne]
  intro u hu; refine (hasDerivAt_const u k).congr_of_eventuallyEq ?_
  filter_upwards [hJ_open.mem_nhds hu] with w hw
  have := hJ_ne w hw; rw [hk w hw, ermakovKillingProfile_apply]; field_simp

/-! ### 2. Case 2 and Case 3 Point Noether Symmetries and Integrals `I₂₁, I₃₁` -/

/-- Case 2 linear momentum integral `I₂₁(v) = b₁ X' + b₂ Y'`. -/
def ermakovI21 (b₁ b₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ := b₁ * v 0 + b₂ * v 1
/-- Unapplied definitional unfolding of `ermakovI21`. -/
theorem ermakovI21_def (b₁ b₂ : ℝ) :
    ermakovI21 b₁ b₂ = fun v : EuclideanSpace ℝ (Fin 2) ↦ b₁ * v 0 + b₂ * v 1 := by rfl
/-- Pointwise evaluation of `ermakovI21`. -/
@[simp, grind =] theorem ermakovI21_apply (b₁ b₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ermakovI21 b₁ b₂ v = b₁ * v 0 + b₂ * v 1 := by rfl

/-- **Case 2 point Noether symmetry (`A₂₁ = b₁ ∂_X + b₂ ∂_Y`, `f₂₁ = 0`).** -/
theorem isPointNoetherSymmetryOn_ermakovCase21 (k b₁ b₂ : ℝ) :
    IsPointNoetherSymmetryOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) (ermakovKillingDomain b₁ b₂)
      0 (fun _ ↦ linearKillingField b₁ b₂) 0 := by
  have h := isPointNoetherSymmetryOn_killing (V := ermakovKillingPotentialV1 k b₁ b₂)
    (U := ermakovKillingDomain b₁ b₂) (c₁ := 0) (isKillingField_linearKillingField b₁ b₂)
    fun q hq ↦ by
      rw [add_zero]; exact inner_linearKillingField_mgradient_ermakovKillingPotentialV1 hq
  have hξ : (fun (t : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ 2 * (0 : ℝ) * t) = 0 := by ext; simp
  have hf : (fun (t : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ (0 : ℝ) * t) = 0 := by ext; simp
  rwa [hξ, hf] at h

/-- Identification of `noetherIntegralCase2` (`ψ_B = 0, c₁ = 0`) with `-ermakovI21`. -/
theorem noetherIntegralCase2_eq_neg_ermakovI21 (k b₁ b₂ T : ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    noetherIntegralCase2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) 0 (linearKillingField b₁ b₂) 0 T q v =
      -ermakovI21 b₁ b₂ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q v) := by
  rw [noetherIntegralCase2_apply, linearKillingField_apply, inner_symm_tangent_plane,
    inner_euclideanPlane, ermakovI21_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Vanishing time derivative of `ermakovI21` along solutions of `V₁` on open intervals. -/
theorem hasDerivAt_ermakovI21 {k b₁ b₂ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {T : ℝ}
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) (ermakovKillingDomain b₁ b₂) q J)
    (hJ : IsOpen J) (hT : T ∈ J) :
    HasDerivAt (fun s ↦ ermakovI21 b₁ b₂ (deriv q s)) 0 T := by
  have hnoether := hasDerivAt_noetherIntegralCase2_eq_zero_on
    (isKillingField_linearKillingField b₁ b₂).isHomotheticFieldWith_zero (c₁ := 0)
    (fun y hy ↦ by
      rw [mul_zero, zero_mul, add_zero, add_zero]
      exact inner_linearKillingField_mgradient_ermakovKillingPotentialV1 hy)
    hsol (isOpen_ermakovKillingDomain b₁ b₂) hJ
    (contMDiffOn_ermakovKillingPotentialV1 k b₁ b₂) hT
  have hfun : (fun s ↦ noetherIntegralCase2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) 0 (linearKillingField b₁ b₂) 0 s (q s)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q s)) =
      fun s ↦ -ermakovI21 b₁ b₂ (deriv q s) := by
    ext s; rw [noetherIntegralCase2_eq_neg_ermakovI21, tangentSpaceCastModel_curveVelocity_plane]
  rw [hfun] at hnoether
  exact (hnoether.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (neg_neg (ermakovI21 b₁ b₂ (deriv q s))).symm)).congr_deriv
      neg_zero

/-- Constancy of `ermakovI21` along solutions of `V₁` on open preconnected time intervals. -/
theorem ermakovI21_eq_on {k b₁ b₂ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {t₁ t₂ : ℝ}
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) (ermakovKillingDomain b₁ b₂) q J)
    (hJ : IsOpen J) (hconn : IsPreconnected J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    ermakovI21 b₁ b₂ (deriv q t₁) = ermakovI21 b₁ b₂ (deriv q t₂) :=
  eq_of_hasDerivAt_zero_ordConnected hconn.ordConnected
    (fun _ hs ↦ hasDerivAt_ermakovI21 hsol hJ hs) ht₁ ht₂

/-- Case 3 Noether gauge function `f₃₁(X, Y) = b₁ X + b₂ Y`. -/
def ermakovF31 (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ := b₁ * q 0 + b₂ * q 1
/-- Unapplied definitional unfolding of `ermakovF31`. -/
theorem ermakovF31_def (b₁ b₂ : ℝ) :
    ermakovF31 b₁ b₂ = fun q : EuclideanSpace ℝ (Fin 2) ↦ b₁ * q 0 + b₂ * q 1 := by rfl
/-- Pointwise evaluation of `ermakovF31`. -/
@[simp, grind =] theorem ermakovF31_apply (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ermakovF31 b₁ b₂ q = b₁ * q 0 + b₂ * q 1 := by rfl

/-- Identification of `ermakovF31` with `linearKillingPotential`. -/
theorem ermakovF31_eq_linearKillingPotential (b₁ b₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ermakovF31 b₁ b₂ q = linearKillingPotential b₁ b₂ q := by
  rw [ermakovF31_apply, linearKillingPotential_apply]

/-- Case 3 integral `I₃₁(T, q, v) = b₁ (-T X' + X) + b₂ (-T Y' + Y)`. -/
def ermakovI31 (b₁ b₂ T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  b₁ * (-T * v 0 + q 0) + b₂ * (-T * v 1 + q 1)
/-- Unapplied definitional unfolding of `ermakovI31`. -/
theorem ermakovI31_def (b₁ b₂ : ℝ) : ermakovI31 b₁ b₂ = fun T (q v : EuclideanSpace ℝ (Fin 2)) ↦
    b₁ * (-T * v 0 + q 0) + b₂ * (-T * v 1 + q 1) := by rfl
/-- Pointwise evaluation of `ermakovI31`. -/
@[simp, grind =] theorem ermakovI31_apply (b₁ b₂ T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    ermakovI31 b₁ b₂ T q v = b₁ * (-T * v 0 + q 0) + b₂ * (-T * v 1 + q 1) := by rfl

/-- Decomposition `I₃₁ = f₃₁ - T I₂₁`. -/
theorem ermakovI31_eq_ermakovF31_sub (b₁ b₂ T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    ermakovI31 b₁ b₂ T q v = ermakovF31 b₁ b₂ q - T * ermakovI21 b₁ b₂ v := by
  rw [ermakovI31_apply, ermakovF31_apply, ermakovI21_apply]; ring

/-- **Case 3 point Noether symmetry (`A₃₁ = T b₁ ∂_X + T b₂ ∂_Y`, `f₃₁ = b₁ X + b₂ Y`).** -/
theorem isPointNoetherSymmetryOn_ermakovCase31 (k b₁ b₂ : ℝ) :
    IsPointNoetherSymmetryOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) (ermakovKillingDomain b₁ b₂)
      0 (fun T q ↦ T • linearKillingField b₁ b₂ q) (fun _ q ↦ ermakovF31 b₁ b₂ q) := by
  have hΦ_kill : IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (linearKillingPotential b₁ b₂)) := by
    rw [mgradient_linearKillingPotential]; exact isKillingField_linearKillingField b₁ b₂
  have h𝒞 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t ↦
    (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv (by ring)
  have hC_ode : ∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ s)) t = -(0 : ℝ) * t := fun t ↦ by
    simp [deriv_id'']
  have hD : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-(0 : ℝ) * t) t := fun t ↦
    (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  have h := isPointNoetherSymmetryOn_gradient_killing
    (V := ermakovKillingPotentialV1 k b₁ b₂) (U := ermakovKillingDomain b₁ b₂)
    (c₂ := 0) (c₃ := 0) (Φ := linearKillingPotential b₁ b₂)
    (𝒞 := fun s : ℝ ↦ s ^ 2 / 2) (C := fun s : ℝ ↦ s) (D := fun _ : ℝ ↦ 0)
    (contMDiff_linearKillingPotential b₁ b₂) hΦ_kill
    (fun q hq ↦ by
      rw [mgradient_linearKillingPotential, zero_mul, add_zero]
      exact inner_linearKillingField_mgradient_ermakovKillingPotentialV1 hq)
    h𝒞 contDiff_id hC_ode hD
  have hξ : (fun (t : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ 2 * (0 : ℝ) * (t ^ 2 / 2)) = 0 := by
    ext; simp
  have hη : (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) ↦
      t • mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (linearKillingPotential b₁ b₂) q) =
      fun T q ↦ T • linearKillingField b₁ b₂ q := by
    ext T q : 2; rw [mgradient_linearKillingPotential]
  have hf : (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) ↦
      deriv (fun s : ℝ ↦ s) t * linearKillingPotential b₁ b₂ q + (0 : ℝ)) =
      fun _ q ↦ ermakovF31 b₁ b₂ q := by
    ext t q; simp [linearKillingPotential_apply, ermakovF31_apply]
  rwa [hξ, hη, hf] at h

/-- Exact equality between `noetherIntegralCase3` (`ψ = 0, c₃ = 0, C(T) = T`) and `ermakovI31`. -/
theorem noetherIntegralCase3_eq_ermakovI31 (k b₁ b₂ T : ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    noetherIntegralCase3 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) 0 (linearKillingPotential b₁ b₂) 0
      (fun s : ℝ ↦ s ^ 2 / 2) (fun s : ℝ ↦ s) T q v =
      ermakovI31 b₁ b₂ T q (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q v) := by
  rw [noetherIntegralCase3_apply, mgradient_linearKillingPotential, linearKillingField_apply,
    inner_symm_tangent_plane, inner_euclideanPlane, linearKillingPotential_apply, ermakovI31_apply]
  simp only [deriv_id'', Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Vanishing time derivative of `ermakovI31` along solutions of `V₁` on open intervals. -/
theorem hasDerivAt_ermakovI31 {k b₁ b₂ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {T : ℝ}
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) (ermakovKillingDomain b₁ b₂) q J)
    (hJ : IsOpen J) (hT : T ∈ J) :
    HasDerivAt (fun s ↦ ermakovI31 b₁ b₂ s (q s) (deriv q s)) 0 T := by
  have hΦ_hom : IsHomotheticFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (linearKillingPotential b₁ b₂)) := by
    rw [mgradient_linearKillingPotential]
    exact (isKillingField_linearKillingField b₁ b₂).isHomotheticFieldWith_zero
  have h𝒞 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := fun s ↦
    (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by ring)
  have hC_ode : ∀ s : ℝ, deriv (deriv (fun r : ℝ ↦ r)) s = -(0 : ℝ) * s := fun s ↦ by
    simp [deriv_id'']
  have hnoether := hasDerivAt_noetherIntegralCase3_eq_zero_on
    (c₂ := 0) (c₃ := 0) (𝒞 := fun r : ℝ ↦ r ^ 2 / 2) (C := fun r : ℝ ↦ r)
    (contMDiff_linearKillingPotential b₁ b₂) hΦ_hom
    (fun y hy ↦ by
      rw [mgradient_linearKillingPotential, mul_zero, zero_mul, add_zero, zero_mul, add_zero]
      exact inner_linearKillingField_mgradient_ermakovKillingPotentialV1 hy)
    h𝒞 contDiff_id hC_ode hsol (isOpen_ermakovKillingDomain b₁ b₂) hJ
    (contMDiffOn_ermakovKillingPotentialV1 k b₁ b₂) hT
  have hfun : (fun s ↦ noetherIntegralCase3 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) 0 (linearKillingPotential b₁ b₂) 0
      (fun r : ℝ ↦ r ^ 2 / 2) (fun r : ℝ ↦ r) s (q s)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q s)) =
      fun s ↦ ermakovI31 b₁ b₂ s (q s) (deriv q s) := by
    ext s; rw [noetherIntegralCase3_eq_ermakovI31, tangentSpaceCastModel_curveVelocity_plane]
  rwa [hfun] at hnoether

/-- Constancy of `ermakovI31` along solutions of `V₁` on open preconnected time intervals. -/
theorem ermakovI31_eq_on {k b₁ b₂ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {t₁ t₂ : ℝ}
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovKillingPotentialV1 k b₁ b₂) (ermakovKillingDomain b₁ b₂) q J)
    (hJ : IsOpen J) (hconn : IsPreconnected J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    ermakovI31 b₁ b₂ t₁ (q t₁) (deriv q t₁) = ermakovI31 b₁ b₂ t₂ (q t₂) (deriv q t₂) :=
  eq_of_hasDerivAt_zero_ordConnected hconn.ordConnected
    (fun _ hs ↦ hasDerivAt_ermakovI31 hsol hJ hs) ht₁ ht₂

/-- **Joint non-vacuity witness (`k = 1 ≠ 0`).** The curve `q(T) = (√(T² + 2), T + 1)` solves
`IsAutonomousConservativeSolOn` for `ermakovKillingPotentialV1 1 0 1` on `ermakovKillingDomain 0 1`
with non-zero conserved integrals `I₂₁ = 1` and `I₃₁ = 1`. -/
theorem exists_nonlinear_sol_ermakovKillingPotentialV1 :
    ∃ q : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ermakovKillingPotentialV1 1 0 1) (ermakovKillingDomain 0 1) q Set.univ ∧
        q 0 ≠ q 1 ∧
        ∀ T : ℝ, ermakovI21 0 1 (deriv q T) = 1 ∧ ermakovI31 0 1 T (q T) (deriv q T) = 1 := by
  let x : ℝ → ℝ := fun T ↦ Real.sqrt (T ^ 2 + 2)
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun T ↦ !₂[x T, T + 1]
  have hx_pos : ∀ T : ℝ, 0 < T ^ 2 + 2 := fun T ↦ by positivity
  have hsqrt_ne : ∀ T : ℝ, x T ≠ 0 := fun T ↦ (Real.sqrt_pos.mpr (hx_pos T)).ne'
  have hx_sq : ∀ T : ℝ, x T ^ 2 = T ^ 2 + 2 := fun T ↦ Real.sq_sqrt (hx_pos T).le
  have hq_eq : q = fun T ↦ x T • EuclideanSpace.single 0 (1 : ℝ) +
      (T + 1) • EuclideanSpace.single 1 (1 : ℝ) := by ext T i; fin_cases i <;> simp [q]
  have hq_smooth : ContDiff ℝ ∞ q := by
    rw [hq_eq]
    exact (((contDiff_id.pow 2 |>.add contDiff_const).sqrt fun T ↦ (hx_pos T).ne').smul
      contDiff_const).add ((contDiff_id.add contDiff_const).smul contDiff_const)
  have hdx : ∀ T : ℝ, HasDerivAt x (T / x T) T := fun T ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 2) (2 * T) T := by
      simpa using ((hasDerivAt_id' T).pow 2).add_const 2
    refine (hp.sqrt (hx_pos T).ne').congr_deriv ?_
    change 2 * T / (2 * x T) = T / x T; field_simp [hsqrt_ne T]
  have hddx : ∀ T : ℝ, HasDerivAt (deriv x) (2 / (x T) ^ 3) T := fun T ↦ by
    rw [show deriv x = fun s ↦ s / x s from funext fun s ↦ (hdx s).deriv]
    refine ((hasDerivAt_id' T).div (hdx T) (hsqrt_ne T)).congr_deriv ?_
    have := hsqrt_ne T; field_simp; linarith [hx_sq T]
  have hdq : ∀ T : ℝ, HasDerivAt q !₂[T / x T, 1] T := fun T ↦ by
    rw [hq_eq]
    exact ((((hdx T).smul_const _).add
      (((hasDerivAt_id' T).add_const 1).smul_const _)).congr_deriv
        (by ext i; fin_cases i <;> simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hddq : ∀ T : ℝ, deriv (deriv q) T = !₂[2 / (x T) ^ 3, 0] := fun T ↦ by
    rw [show deriv q = fun s ↦ (deriv x s) • EuclideanSpace.single 0 (1 : ℝ) +
        (1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) by
      ext s i; rw [(hdq s).deriv, (hdx s).deriv]; fin_cases i <;> simp]
    exact (((hddx T).smul_const _).add
      ((hasDerivAt_const T (1 : ℝ)).smul_const _)).deriv.trans (by ext i; fin_cases i <;> simp)
  refine ⟨q, ?_, ?_, fun T ↦ by rw [(hdq T).deriv]; simp [q]⟩
  · rw [isAutonomousConservativeSolOn_model_space_iff isOpen_univ]
    refine ⟨(hq_smooth.of_le (by simp)).contDiffOn, fun T _ ↦ ?_, fun T _ ↦ ?_⟩
    · rw [mem_ermakovKillingDomain_iff]; simp [q, hsqrt_ne T]
    · have hdom : q T ∈ ermakovKillingDomain 0 1 := by
        rw [mem_ermakovKillingDomain_iff]; simp [q, hsqrt_ne T]
      rw [hddq T, gradient_ermakovKillingPotentialV1 hdom]
      apply ext_plane; · simp [q]; ring
      · simp [q]
  · intro h01; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h01; simp [q] at h1

/-! ### 3. Polar Coordinates `(r, θ)`, Polar Metric `diag(1, r²)`, and Naz (2020) Comparison -/

/-- Planar polar coordinate map `(r, θ) ↦ (r cos θ, r sin θ)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarPolarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos θ, r * Real.sin θ]
/-- Unapplied definitional unfolding of `planarPolarPoint`. -/
theorem planarPolarPoint_def :
    planarPolarPoint = fun r θ : ℝ ↦ !₂[r * Real.cos θ, r * Real.sin θ] := by rfl
/-- Pointwise evaluation of `planarPolarPoint`. -/
@[simp, grind =] theorem planarPolarPoint_apply (r θ : ℝ) :
    planarPolarPoint r θ = !₂[r * Real.cos θ, r * Real.sin θ] := by rfl

/-- Representation of `planarPolarPoint` via `TauCeti.polarRadialUnit`. -/
theorem planarPolarPoint_eq_smul_polarRadialUnit (r θ : ℝ) :
    planarPolarPoint r θ = r • TauCeti.polarRadialUnit !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 1] θ := by
  rw [planarPolarPoint_apply, TauCeti.polarRadialUnit_apply]; apply ext_plane <;> simp

/-- Squared Euclidean norm `‖planarPolarPoint r θ‖² = r²`. -/
theorem norm_sq_planarPolarPoint (r θ : ℝ) : ‖planarPolarPoint r θ‖ ^ 2 = r ^ 2 := by
  rw [norm_sq_euclideanPlane, planarPolarPoint_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Planar polar velocity `(r' cos θ - r θ' sin θ, r' sin θ + r θ' cos θ)`. -/
def planarPolarVelocity (r dr θ dθ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[dr * Real.cos θ - r * dθ * Real.sin θ, dr * Real.sin θ + r * dθ * Real.cos θ]
/-- Unapplied definitional unfolding of `planarPolarVelocity`. -/
theorem planarPolarVelocity_def : planarPolarVelocity = fun r dr θ dθ : ℝ ↦
    !₂[dr * Real.cos θ - r * dθ * Real.sin θ, dr * Real.sin θ + r * dθ * Real.cos θ] := by rfl
/-- Pointwise evaluation of `planarPolarVelocity`. -/
@[simp, grind =] theorem planarPolarVelocity_apply (r dr θ dθ : ℝ) :
    planarPolarVelocity r dr θ dθ =
      !₂[dr * Real.cos θ - r * dθ * Real.sin θ, dr * Real.sin θ + r * dθ * Real.cos θ] := by rfl

/-- Decomposition of `planarPolarVelocity` along `polarRadialUnit` and `polarAngularUnit`. -/
theorem planarPolarVelocity_eq_polarUnits (r dr θ dθ : ℝ) :
    planarPolarVelocity r dr θ dθ =
      dr • TauCeti.polarRadialUnit !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 1] θ +
        (r * dθ) • TauCeti.polarAngularUnit !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 1] θ := by
  rw [planarPolarVelocity_apply, TauCeti.polarRadialUnit_apply, TauCeti.polarAngularUnit_apply]
  apply ext_plane; · simp; ring
  · simp

/-- Time derivative of `s ↦ planarPolarPoint (r s) (θ s)` equals `planarPolarVelocity`. -/
theorem hasDerivAt_planarPolarPoint {r θ : ℝ → ℝ} {dr dθ T : ℝ}
    (hr : HasDerivAt r dr T) (hθ : HasDerivAt θ dθ T) :
    HasDerivAt (fun s ↦ planarPolarPoint (r s) (θ s))
      (planarPolarVelocity (r T) dr (θ T) dθ) T := by
  have hx : HasDerivAt (fun s ↦ r s * Real.cos (θ s))
      (dr * Real.cos (θ T) - r T * dθ * Real.sin (θ T)) T :=
    (hr.mul ((Real.hasDerivAt_cos (θ T)).comp T hθ)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  have hy : HasDerivAt (fun s ↦ r s * Real.sin (θ s))
      (dr * Real.sin (θ T) + r T * dθ * Real.cos (θ T)) T :=
    (hr.mul ((Real.hasDerivAt_sin (θ T)).comp T hθ)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  rw [show (fun s ↦ planarPolarPoint (r s) (θ s)) =
      fun s ↦ (r s * Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (r s * Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ) by
    ext s i; fin_cases i <;> simp [planarPolarPoint_apply]]
  exact (((hx.smul_const _).add (hy.smul_const _)).congr_deriv
    (by ext i; fin_cases i <;> simp [planarPolarVelocity_apply])).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

/-- Polar kinetic metric matrix `γ̄_{ab} = diag(1, r²)` (`main.tex:401–402`). -/
def polarMetricMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, r ^ 2]
/-- Unapplied definitional unfolding of `polarMetricMatrix`. -/
theorem polarMetricMatrix_def (r : ℝ) : polarMetricMatrix r = Matrix.diagonal ![1, r ^ 2] := by rfl
/-- Entrywise evaluation of `polarMetricMatrix`. -/
@[simp, grind =] theorem polarMetricMatrix_apply (r : ℝ) (i j : Fin 2) :
    polarMetricMatrix r i j = Matrix.diagonal ![1, r ^ 2] i j := by rfl

/-- Polar generalized momentum covector `p̄_a = γ̄_{ab} q̄^{b'}` (`main.tex:400–403`). -/
def polarGeneralizedMomentum (r dr dθ : ℝ) : Fin 2 → ℝ := polarMetricMatrix r *ᵥ ![dr, dθ]
/-- Unapplied definitional unfolding of `polarGeneralizedMomentum`. -/
theorem polarGeneralizedMomentum_def (r dr dθ : ℝ) :
    polarGeneralizedMomentum r dr dθ = polarMetricMatrix r *ᵥ ![dr, dθ] := by rfl
/-- Radial generalized momentum `p̄₁ = r'` (`main.tex:402`). -/
@[simp, grind =] theorem polarGeneralizedMomentum_zero (r dr dθ : ℝ) :
    polarGeneralizedMomentum r dr dθ 0 = dr := by
  simp [polarGeneralizedMomentum_def, polarMetricMatrix_def, Matrix.mulVec_diagonal]
/-- Angular generalized momentum `p̄₂ = r² θ'` (`main.tex:402–403`). -/
@[simp, grind =] theorem polarGeneralizedMomentum_one (r dr dθ : ℝ) :
    polarGeneralizedMomentum r dr dθ 1 = r ^ 2 * dθ := by
  simp [polarGeneralizedMomentum_def, polarMetricMatrix_def, Matrix.mulVec_diagonal]

/-- Polar kinetic energy `(1 / 2) ‖v‖² = (1 / 2) (r'² + r² θ'²)`. -/
theorem kineticEnergy_planarPolarVelocity (r dr θ dθ : ℝ) :
    (1 / 2 : ℝ) * ‖planarPolarVelocity r dr θ dθ‖ ^ 2 =
      (1 / 2 : ℝ) * (dr ^ 2 + r ^ 2 * dθ ^ 2) := by
  rw [norm_sq_euclideanPlane, planarPolarVelocity_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (1 / 2 : ℝ) * (dr ^ 2 + r ^ 2 * dθ ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Polar expression `V₁(r cos θ, r sin θ) = k / (r² (b₁ sin θ - b₂ cos θ)²)` (`main.tex:370`). -/
theorem ermakovKillingPotentialV1_polar (k b₁ b₂ r θ : ℝ) :
    ermakovKillingPotentialV1 k b₁ b₂ (planarPolarPoint r θ) =
      k / (r ^ 2 * (b₁ * Real.sin θ - b₂ * Real.cos θ) ^ 2) := by
  rw [ermakovKillingPotentialV1_apply, planarPolarPoint_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; ring

/-- Polar coordinate components `(A^r, A^θ)` of `A₂₁` (`main.tex:373–375`, Naz `X₉`). -/
def polarGeneratorA21 (b₁ b₂ r θ : ℝ) : ℝ × ℝ :=
  (b₁ * Real.cos θ + b₂ * Real.sin θ, (1 / r) * (b₂ * Real.cos θ - b₁ * Real.sin θ))
/-- Unapplied definitional unfolding of `polarGeneratorA21`. -/
theorem polarGeneratorA21_def (b₁ b₂ : ℝ) : polarGeneratorA21 b₁ b₂ = fun r θ : ℝ ↦
    (b₁ * Real.cos θ + b₂ * Real.sin θ, (1 / r) * (b₂ * Real.cos θ - b₁ * Real.sin θ)) := by rfl
/-- Pointwise evaluation of `polarGeneratorA21`. -/
@[simp, grind =] theorem polarGeneratorA21_apply (b₁ b₂ r θ : ℝ) : polarGeneratorA21 b₁ b₂ r θ =
    (b₁ * Real.cos θ + b₂ * Real.sin θ, (1 / r) * (b₂ * Real.cos θ - b₁ * Real.sin θ)) := by rfl

/-- Polar coordinate components `(A^r, A^θ)` of `A₃₁` (`main.tex:378–380`, Naz `X₁₀`). -/
def polarGeneratorA31 (b₁ b₂ T r θ : ℝ) : ℝ × ℝ :=
  (b₁ * T * Real.cos θ + b₂ * T * Real.sin θ,
    (1 / r) * (b₂ * T * Real.cos θ - b₁ * T * Real.sin θ))
/-- Unapplied definitional unfolding of `polarGeneratorA31`. -/
theorem polarGeneratorA31_def (b₁ b₂ : ℝ) : polarGeneratorA31 b₁ b₂ = fun T r θ : ℝ ↦
    (b₁ * T * Real.cos θ + b₂ * T * Real.sin θ,
      (1 / r) * (b₂ * T * Real.cos θ - b₁ * T * Real.sin θ)) := by rfl
/-- Pointwise evaluation of `polarGeneratorA31`. -/
@[simp, grind =] theorem polarGeneratorA31_apply (b₁ b₂ T r θ : ℝ) :
    polarGeneratorA31 b₁ b₂ T r θ = (b₁ * T * Real.cos θ + b₂ * T * Real.sin θ,
      (1 / r) * (b₂ * T * Real.cos θ - b₁ * T * Real.sin θ)) := by rfl

/-- Action of `fderiv ℝ (fun p ↦ planarPolarPoint p.1 p.2) (r, θ)` on `(δr, δθ)`. -/
theorem fderiv_planarPolarPoint_apply (r θ δr δθ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ planarPolarPoint p.1 p.2) (r, θ) (δr, δθ) =
      planarPolarVelocity r δr θ δθ := by
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ planarPolarPoint p.1 p.2
  have hF : DifferentiableAt ℝ F (r, θ) := by
    rw [show F = fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2) • EuclideanSpace.single 0 (1 : ℝ) +
        (p.1 * Real.sin p.2) • EuclideanSpace.single 1 (1 : ℝ) by
      ext p i; fin_cases i <;> simp [F, planarPolarPoint_apply]]
    exact (((differentiableAt_fst.mul (Real.differentiableAt_cos.comp _ differentiableAt_snd))
      |>.smul_const _).add
      ((differentiableAt_fst.mul (Real.differentiableAt_sin.comp _ differentiableAt_snd))
        |>.smul_const _))
  have hr_d : HasDerivAt (fun s : ℝ ↦ r + s * δr) δr 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const δr).const_add r).congr_deriv (by ring)
  have hθ_d : HasDerivAt (fun s : ℝ ↦ θ + s * δθ) δθ 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const δθ).const_add θ).congr_deriv (by ring)
  have hpt : (r + (0 : ℝ) * δr, θ + (0 : ℝ) * δθ) = (r, θ) := by simp
  have hF' : HasFDerivAt F (fderiv ℝ F (r, θ)) (r + (0 : ℝ) * δr, θ + (0 : ℝ) * δθ) :=
    hpt.symm ▸ hF.hasFDerivAt
  have h2 : HasDerivAt (F ∘ fun s ↦ (r + s * δr, θ + s * δθ))
      (planarPolarVelocity r δr θ δθ) 0 := (hasDerivAt_planarPolarPoint hr_d hθ_d).congr_deriv
    (by simp)
  exact (hF'.comp_hasDerivAt (0 : ℝ) (hr_d.prodMk hθ_d)).unique h2

/-- Pushforward of polar `A₂₁` (`polarGeneratorA21`) gives `b₁ ∂_X + b₂ ∂_Y`
(`main.tex:373–375`). -/
theorem fderiv_planarPolarPoint_polarGeneratorA21 {b₁ b₂ r θ : ℝ} (hr : r ≠ 0) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ planarPolarPoint p.1 p.2) (r, θ)
      (b₁ * Real.cos θ + b₂ * Real.sin θ, (1 / r) * (b₂ * Real.cos θ - b₁ * Real.sin θ)) =
      !₂[b₁, b₂] := by
  rw [fderiv_planarPolarPoint_apply, planarPolarVelocity_apply]; apply ext_plane
  · simp only [Matrix.cons_val_zero]; field_simp [hr]
    linear_combination b₁ * Real.cos_sq_add_sin_sq θ
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hr]
    linear_combination b₂ * Real.cos_sq_add_sin_sq θ

/-- Pushforward of polar `A₃₁` (`polarGeneratorA31`) gives `T b₁ ∂_X + T b₂ ∂_Y`
(`main.tex:378–380`). -/
theorem fderiv_planarPolarPoint_polarGeneratorA31 {b₁ b₂ T r θ : ℝ} (hr : r ≠ 0) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ planarPolarPoint p.1 p.2) (r, θ)
      (b₁ * T * Real.cos θ + b₂ * T * Real.sin θ,
        (1 / r) * (b₂ * T * Real.cos θ - b₁ * T * Real.sin θ)) = !₂[T * b₁, T * b₂] := by
  have h := fderiv_planarPolarPoint_polarGeneratorA21 (b₁ := T * b₁) (b₂ := T * b₂) (θ := θ) hr
  convert h using 2; ring_nf

/-- Polar expression `f₃₁(r cos θ, r sin θ) = r (b₁ cos θ + b₂ sin θ)` (`main.tex:380`). -/
theorem ermakovF31_polar (b₁ b₂ r θ : ℝ) :
    ermakovF31 b₁ b₂ (planarPolarPoint r θ) = r * (b₁ * Real.cos θ + b₂ * Real.sin θ) := by
  rw [ermakovF31_apply, planarPolarPoint_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Polar velocity form of `I₂₁` (`main.tex:385–387`, Naz `I₉`). -/
theorem ermakovI21_polar_vel (b₁ b₂ r dr θ dθ : ℝ) :
    ermakovI21 b₁ b₂ (planarPolarVelocity r dr θ dθ) =
      b₁ * (dr * Real.cos θ - r * dθ * Real.sin θ) +
        b₂ * (dr * Real.sin θ + r * dθ * Real.cos θ) := by
  rw [ermakovI21_apply, planarPolarVelocity_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Polar generalized-momentum form of `I₂₁` (`main.tex:388–390`, Naz `I₉`). -/
theorem ermakovI21_polar_mom {b₁ b₂ r dr θ dθ : ℝ} (hr : r ≠ 0) :
    let p := polarGeneralizedMomentum r dr dθ
    ermakovI21 b₁ b₂ (planarPolarVelocity r dr θ dθ) =
      b₁ * (p 0 * Real.cos θ - p 1 * Real.sin θ / r) +
        b₂ * (p 0 * Real.sin θ + p 1 * Real.cos θ / r) := by
  dsimp only
  have hdiv : ∀ c : ℝ, r ^ 2 * dθ * c / r = r * dθ * c := fun c ↦ by
    rw [show r ^ 2 * dθ * c = r * (r * dθ * c) by ring, mul_div_cancel_left₀ _ hr]
  rw [ermakovI21_polar_vel, polarGeneralizedMomentum_zero, polarGeneralizedMomentum_one, hdiv, hdiv]

/-- Polar velocity form of `I₃₁` (`main.tex:393–395`, Naz `I₁₀`). -/
theorem ermakovI31_polar_vel (b₁ b₂ T r dr θ dθ : ℝ) :
    ermakovI31 b₁ b₂ T (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
      b₁ * (-T * dr * Real.cos θ + T * r * dθ * Real.sin θ + r * Real.cos θ) +
        b₂ * (-T * dr * Real.sin θ - T * r * dθ * Real.cos θ + r * Real.sin θ) := by
  rw [ermakovI31_apply, planarPolarPoint_apply, planarPolarVelocity_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Polar generalized-momentum form of `I₃₁` (`main.tex:396–398`, Naz `I₁₀`). -/
theorem ermakovI31_polar_mom {b₁ b₂ T r dr θ dθ : ℝ} (hr : r ≠ 0) :
    let p := polarGeneralizedMomentum r dr dθ
    ermakovI31 b₁ b₂ T (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
      b₁ * (-T * p 0 * Real.cos θ + T * p 1 * Real.sin θ / r + r * Real.cos θ) +
        b₂ * (-T * p 0 * Real.sin θ - T * p 1 * Real.cos θ / r + r * Real.sin θ) := by
  dsimp only
  have hdiv : ∀ c : ℝ, T * (r ^ 2 * dθ) * c / r = T * r * dθ * c := fun c ↦ by
    rw [show T * (r ^ 2 * dθ) * c = r * (T * r * dθ * c) by ring, mul_div_cancel_left₀ _ hr]
  rw [ermakovI31_polar_vel, polarGeneralizedMomentum_zero, polarGeneralizedMomentum_one, hdiv, hdiv]

/-! ### 4. Naz (2020) Specializations: `(b₁, b₂) = (0, 1)` and `(b₁, b₂) = (1, 0)` -/

/-- Naz (2020) `(b₁, b₂) = (0, 1)` potential reduction (`main.tex:408–410`):
`V₁ = k / X² = k / (r² cos² θ)`. -/
theorem naz_b01_potential (k r θ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ermakovKillingPotentialV1 k 0 1 q = k / q 0 ^ 2 ∧
      ermakovKillingPotentialV1 k 0 1 (planarPolarPoint r θ) = k / (r ^ 2 * Real.cos θ ^ 2) := by
  rw [ermakovKillingPotentialV1_polar, ermakovKillingPotentialV1_apply]
  exact ⟨by congr 1; ring, by congr 1; ring⟩

/-- Naz (2020) `(b₁, b₂) = (0, 1)` symmetry generators `X₅, X₆` and gauge function `B₆ = f₃₁`
(`main.tex:408–410`; note `B₅ = f₂₁ = 0`). -/
theorem naz_b01_symmetries {r : ℝ} (T θ : ℝ) (hr : r ≠ 0) :
    polarGeneratorA21 0 1 r θ = (Real.sin θ, Real.cos θ / r) ∧
      polarGeneratorA31 0 1 T r θ = (T * Real.sin θ, T * Real.cos θ / r) ∧
      fderiv ℝ (fun p : ℝ × ℝ ↦ planarPolarPoint p.1 p.2) (r, θ)
          (polarGeneratorA21 0 1 r θ) = !₂[0, 1] ∧
      fderiv ℝ (fun p : ℝ × ℝ ↦ planarPolarPoint p.1 p.2) (r, θ)
          (polarGeneratorA31 0 1 T r θ) = !₂[0, T] ∧
      ermakovF31 0 1 (planarPolarPoint r θ) = r * Real.sin θ := by
  refine ⟨Prod.ext (by simp) (by simp [div_eq_inv_mul]),
    Prod.ext (by simp) (by simp [div_eq_inv_mul]), ?_, ?_, by rw [ermakovF31_polar]; ring⟩
  · rw [polarGeneratorA21_apply, fderiv_planarPolarPoint_polarGeneratorA21 hr]
  · rw [polarGeneratorA31_apply, fderiv_planarPolarPoint_polarGeneratorA31 hr]
    apply ext_plane <;> simp

/-- Naz (2020) `(b₁, b₂) = (0, 1)` integrals `I₅ = I₂₁` and `I₆ = I₃₁` (`main.tex:408–410`). -/
theorem naz_b01_integrals {r : ℝ} (T dr θ dθ : ℝ) (hr : r ≠ 0) :
    let p := polarGeneralizedMomentum r dr dθ
    ermakovI21 0 1 (planarPolarVelocity r dr θ dθ) =
        dr * Real.sin θ + r * dθ * Real.cos θ ∧
      ermakovI21 0 1 (planarPolarVelocity r dr θ dθ) =
        p 0 * Real.sin θ + p 1 * Real.cos θ / r ∧
      ermakovI31 0 1 T (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
        -T * dr * Real.sin θ - T * r * dθ * Real.cos θ + r * Real.sin θ ∧
      ermakovI31 0 1 T (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
        -T * p 0 * Real.sin θ - T * p 1 * Real.cos θ / r + r * Real.sin θ := by
  dsimp only
  exact ⟨by rw [ermakovI21_polar_vel]; ring, by rw [ermakovI21_polar_mom hr]; ring,
    by rw [ermakovI31_polar_vel]; ring, by rw [ermakovI31_polar_mom hr]; ring⟩

/-- Naz (2020) `(b₁, b₂) = (1, 0)` potential reduction (`main.tex:411–413`):
`V₁ = k / Y² = k / (r² sin² θ)`. -/
theorem naz_b10_potential (k r θ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ermakovKillingPotentialV1 k 1 0 q = k / q 1 ^ 2 ∧
      ermakovKillingPotentialV1 k 1 0 (planarPolarPoint r θ) = k / (r ^ 2 * Real.sin θ ^ 2) := by
  rw [ermakovKillingPotentialV1_polar, ermakovKillingPotentialV1_apply]
  exact ⟨by congr 1; ring, by congr 1; ring⟩

/-- Naz (2020) `(b₁, b₂) = (1, 0)` symmetry generators `X₇, X₈` and gauge function `B₈ = f₃₁`
(`main.tex:411–413`; note `B₇ = f₂₁ = 0`). -/
theorem naz_b10_symmetries {r : ℝ} (T θ : ℝ) (hr : r ≠ 0) :
    polarGeneratorA21 1 0 r θ = (Real.cos θ, -Real.sin θ / r) ∧
      polarGeneratorA31 1 0 T r θ = (T * Real.cos θ, -T * Real.sin θ / r) ∧
      fderiv ℝ (fun p : ℝ × ℝ ↦ planarPolarPoint p.1 p.2) (r, θ)
          (polarGeneratorA21 1 0 r θ) = !₂[1, 0] ∧
      fderiv ℝ (fun p : ℝ × ℝ ↦ planarPolarPoint p.1 p.2) (r, θ)
          (polarGeneratorA31 1 0 T r θ) = !₂[T, 0] ∧
      ermakovF31 1 0 (planarPolarPoint r θ) = r * Real.cos θ := by
  refine ⟨Prod.ext (by simp) (by simp [div_eq_inv_mul]),
    Prod.ext (by simp) (by simp [div_eq_inv_mul]), ?_, ?_, by rw [ermakovF31_polar]; ring⟩
  · rw [polarGeneratorA21_apply, fderiv_planarPolarPoint_polarGeneratorA21 hr]
  · rw [polarGeneratorA31_apply, fderiv_planarPolarPoint_polarGeneratorA31 hr]
    apply ext_plane <;> simp

/-- Naz (2020) `(b₁, b₂) = (1, 0)` integrals `I₇ = I₂₁` and `I₈ = I₃₁` (`main.tex:411–413`). -/
theorem naz_b10_integrals {r : ℝ} (T dr θ dθ : ℝ) (hr : r ≠ 0) :
    let p := polarGeneralizedMomentum r dr dθ
    ermakovI21 1 0 (planarPolarVelocity r dr θ dθ) =
        dr * Real.cos θ - r * dθ * Real.sin θ ∧
      ermakovI21 1 0 (planarPolarVelocity r dr θ dθ) =
        p 0 * Real.cos θ - p 1 * Real.sin θ / r ∧
      ermakovI31 1 0 T (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
        -T * dr * Real.cos θ + T * r * dθ * Real.sin θ + r * Real.cos θ ∧
      ermakovI31 1 0 T (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
        -T * p 0 * Real.cos θ + T * p 1 * Real.sin θ / r + r * Real.cos θ := by
  dsimp only
  exact ⟨by rw [ermakovI21_polar_vel]; ring, by rw [ermakovI21_polar_mom hr]; ring,
    by rw [ermakovI31_polar_vel]; ring, by rw [ermakovI31_polar_mom hr]; ring⟩

end

end Papers.arxiv_2109_06276
