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

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2109_06276.GradientKilling
public import Papers.arxiv_2109_06276.HomotheticIntegrals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Rotational Angular Momentum and Polar Orbit Integration of the Conservative Ermakov System

Formalization of the non-gradient rotation Killing symmetry (`Y ∂_X - X ∂_Y`), polar-coordinate
orbit integration (`\label{eq.int2}` and `\label{eq.int3}`), the Naz (2020) Table 3 `artanh` vs
`arctan` comparison, and the joint intended-domain non-vacuity benchmark for Subsection 4.3 of
Antonios Mitsopoulos and Michael Tsamparlis, *"The generalized Ermakov conservative system: A
discussion"*, `arXiv:2109.06276v1` (`main.tex`, lines 415–428),
proved under standard Lean axioms.

## Main declarations

* `noetherIntegralCase2_euclidRot`, `isPointNoetherSymmetryOn_euclidRot`,
  `hasDerivAt_planarAngularMomentum_of_pointNoether`, `rotationalErmakovProfile`,
  `ermakovPotential_rotationalErmakovProfile`, `inner_euclidRot_gradient_ermakovPotential`,
  `rotational_pde_ermakovPotential_iff`: rotation Killing vector `Y ∂_X - X ∂_Y`, angular momentum
  conservation, and rotational invariance characterization `N(u) = k₀ / (u² + 1)`.
* `ermakovAngularProfile`, `planarAngularMomentum_polar`,
  `inner_planarPolarPoint_planarPolarVelocity`, `ermakovPotential_polar`, `ermakovI0_polar`,
  `ermakovHamiltonian_polar`, `ermakovI2_polar`: polar angular profile `F̄(θ)` and first integrals.
* `ermakovPolarRadiusSq`, `two_mul_ermakovHamiltonian_mul_norm_sq`,
  `norm_sq_eq_ermakovPolarRadiusSq`, `ermakovHamiltonian_pos_of_ermakovI0_pos`,
  `polar_radius_sq_along_ermakov_orbit`, `ermakovArctanPhase`, `hasDerivAt_ermakovArctanPhase`,
  `integral_sqrt_two_div_ermakovPolarRadiusSq`, `polar_angular_quadrature_along_ermakov_orbit`:
  explicit polar radial law (`\label{eq.int2}`) and signed angular quadrature (`\label{eq.int3}`).
* `nazArtanhCandidate`, `hasDerivAt_nazArtanhCandidate`,
  `deriv_nazArtanhCandidate_ne_sqrt_two_div_radiusSq`: Naz (2020) Table 3 `artanh` vs `arctan`.
* `benchmarkErmakovProfile`, `benchmarkErmakovCurve`, `benchmarkPolarRadius`,
  `benchmarkPolarAngle`, `benchmark_joint_nonvacuity`: explicit nonlinear Pinney–Ermakov witness.

## Source correspondence

- `main.tex`, Subsection 4.3 (`\label{sec.erm.grKV}`, lines
  415–428), equations `\label{eq.int2}` and `\label{eq.int3}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_06276

open Bundle CovariantDerivative Filter Function MeasureTheory Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

private lemma ext_plane {p r : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = r 0) (h1 : p 1 = r 1) :
    p = r := by ext i; fin_cases i; exacts [h0, h1]

private lemma eq_of_hasDerivAt_zero_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {f : ℝ → ℝ} (hf : ∀ w ∈ J, HasDerivAt f 0 w) {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) :
    f u = f v := by
  have hIcc : ∀ {a b : ℝ}, a < b → (∀ w ∈ Icc a b, HasDerivAt f 0 w) → f a = f b := fun hab h ↦ by
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab
      (fun w hw ↦ (h w hw).continuousAt.continuousWithinAt) fun w hw ↦ h w (Ioo_subset_Icc_self hw)
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')]
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact hIcc hlt fun w hw ↦ hf w (hJ.out hu hv hw)
  · rfl
  · exact (hIcc hgt fun w hw ↦ hf w (hJ.out hv hu hw)).symm

private lemma inner_symm_tangent_plane (w q : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm w) v =
      inner ℝ w (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q v) := by
  rw [inner_tangentSpace_vectorSpace]; rfl

/-! ### 1. Non-Gradient Rotation Killing Vector `Y ∂_X - X ∂_Y` and Angular Momentum -/

/-- Case 2 Noether first integral for `euclidRot` (`Y ∂_X - X ∂_Y`), `ψ_B = 0`, `c₁ = 0` equals
`planarAngularMomentum`. -/
theorem noetherIntegralCase2_euclidRot (V : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (q v : EuclideanSpace ℝ (Fin 2)) :
    noetherIntegralCase2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V 0 euclidRot 0 T q
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) =
      planarAngularMomentum q v := by
  rw [noetherIntegralCase2_apply, euclidRot_apply, inner_symm_tangent_plane,
    ContinuousLinearEquiv.apply_symm_apply, inner_euclideanPlane, planarAngularMomentum_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma noetherIntegralCase2_euclidRot_curveVelocity (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    noetherIntegralCase2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V 0 euclidRot 0 T (q T)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q T) =
      planarAngularMomentum (q T) (deriv q T) := by
  rw [noetherIntegralCase2_apply, euclidRot_apply, inner_symm_tangent_plane,
    show tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (q T)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q T) = deriv q T by
      rw [curveVelocity_eq_deriv]; rfl,
    inner_euclideanPlane, planarAngularMomentum_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- For any planar potential `V` orthogonal to `euclidRot` on `U`, `euclidRot` defines a point
Noether symmetry `(0, euclidRot, 0)` on `U`. -/
theorem isPointNoetherSymmetryOn_euclidRot {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hV : ∀ q ∈ U, inner ℝ (euclidRot q) (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V q) = 0) :
    IsPointNoetherSymmetryOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V U
      (fun _ _ ↦ 0) (fun _ q ↦ euclidRot q) (fun _ _ ↦ 0) := by
  simpa only [mul_zero, zero_mul] using
    isPointNoetherSymmetryOn_killing (V := V) (U := U) (c₁ := 0) isKillingField_euclidRot
      fun q hq ↦ by rw [add_zero]; exact hV q hq

/-- Point Noether conservation of `planarAngularMomentum` along autonomous conservative
trajectories of any rotationally invariant planar potential `V` on an open set `U`. -/
theorem hasDerivAt_planarAngularMomentum_of_pointNoether {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {T : ℝ}
    (hV_rot : ∀ y ∈ U, inner ℝ (euclidRot y) (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V y) = 0)
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V U q J)
    (hU : IsOpen U) (hJ : IsOpen J)
    (hV : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1 V U) (hT : T ∈ J) :
    HasDerivAt (fun s ↦ planarAngularMomentum (q s) (deriv q s)) 0 T := by
  have hcond : ∀ y ∈ U, inner ℝ (euclidRot y) (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V y) +
      2 * 0 * V y + 0 = 0 := fun y hy ↦ by
    rw [mul_zero, zero_mul, add_zero, add_zero]; exact hV_rot y hy
  simpa only [noetherIntegralCase2_euclidRot_curveVelocity] using
    hasDerivAt_noetherIntegralCase2_eq_zero_on isKillingField_euclidRot.isHomotheticFieldWith_zero
      hcond hsol hU hJ hV hT

/-- Rotationally invariant conservative Ermakov profile `N(u) = k₀ / (u² + 1)`. -/
def rotationalErmakovProfile (k₀ u : ℝ) : ℝ := k₀ / (u ^ 2 + 1)
/-- Unapplied definitional unfolding of `rotationalErmakovProfile`. -/
theorem rotationalErmakovProfile_def (k₀ : ℝ) :
    rotationalErmakovProfile k₀ = fun u : ℝ ↦ k₀ / (u ^ 2 + 1) := by rfl
@[simp, grind =] theorem rotationalErmakovProfile_apply (k₀ u : ℝ) :
    rotationalErmakovProfile k₀ u = k₀ / (u ^ 2 + 1) := by rfl

/-- Away from `X = 0`, `ermakovPotential (rotationalErmakovProfile k₀)` reduces to `k₀ / ‖q‖²`. -/
theorem ermakovPotential_rotationalErmakovProfile (k₀ : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ≠ 0) : ermakovPotential (rotationalErmakovProfile k₀) q = k₀ / ‖q‖ ^ 2 := by
  have hr2 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq) (sq_nonneg (q 1))).ne'
  rw [ermakovPotential_apply, rotationalErmakovProfile_apply, norm_sq_euclideanPlane]
  field_simp [hq, hr2]; ring

/-- Directional derivative `(Y ∂_X - X ∂_Y) V` of `ermakovPotential N` away from `X = 0`. -/
theorem inner_euclidRot_gradient_ermakovPotential {N : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    inner ℝ !₂[q 1, -q 0] (gradient (ermakovPotential N) q) =
      -(2 * (q 1 / q 0) * N (q 1 / q 0) +
        ((q 1 / q 0) ^ 2 + 1) * deriv N (q 1 / q 0)) / q 0 ^ 2 := by
  rw [inner_euclideanPlane, gradient_ermakovPotential_zero hq hN,
    gradient_ermakovPotential_one hq hN]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hq]; ring

/-- Riemannian pairing `⟪euclidRot q, ∇(ermakovPotential N) q⟫` away from `X = 0`. -/
theorem inner_euclidRot_mgradient_ermakovPotential {N : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    inner ℝ (euclidRot q) (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) q) =
      -(2 * (q 1 / q 0) * N (q 1 / q 0) +
        ((q 1 / q 0) ^ 2 + 1) * deriv N (q 1 / q 0)) / q 0 ^ 2 := by
  rw [euclidRot_apply, inner_symm_tangent_plane, mgradient_eq_gradient_of_eq rfl]
  exact inner_euclidRot_gradient_ermakovPotential hq hN

private lemma hasDerivAt_rotationalErmakovProfile (k₀ u : ℝ) :
    HasDerivAt (rotationalErmakovProfile k₀) (-2 * k₀ * u / (u ^ 2 + 1) ^ 2) u := by
  rw [rotationalErmakovProfile_def]
  exact ((hasDerivAt_const u k₀).div
    (by simpa using ((hasDerivAt_id' u).pow 2).add_const 1) (by positivity)).congr_deriv (by ring)

/-- On any non-empty order-connected ray-slope interval `J`, `⟪euclidRot q, ∇V(q)⟫ + c₁ = 0` forces
`c₁ = 0` and `N(u) = k₀ / (u² + 1)` on `J`. -/
theorem exists_rotationalErmakovProfile_of_rotational_pde {N : ℝ → ℝ} {J : Set ℝ} {c₁ : ℝ}
    (hJ : J.OrdConnected) (hJ_ne : J.Nonempty) (hN : ∀ u ∈ J, DifferentiableAt ℝ N u)
    (hpde : ∀ q : EuclideanSpace ℝ (Fin 2), q 0 ≠ 0 → q 1 / q 0 ∈ J →
      inner ℝ (euclidRot q)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) q) + c₁ = 0) :
    c₁ = 0 ∧ ∃ k₀ : ℝ, ∀ u ∈ J, N u = rotationalErmakovProfile k₀ u := by
  obtain ⟨u₀, hu₀⟩ := hJ_ne
  have h1 := hpde !₂[1, u₀] one_ne_zero (by simpa using hu₀)
  have h2 := hpde !₂[2, 2 * u₀] two_ne_zero (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel_left₀ u₀ two_ne_zero]
    exact hu₀)
  rw [inner_euclidRot_mgradient_ermakovPotential one_ne_zero (by simpa using hN u₀ hu₀)] at h1
  rw [inner_euclidRot_mgradient_ermakovPotential two_ne_zero (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel_left₀ u₀ two_ne_zero]
    exact hN u₀ hu₀)] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one,
    mul_div_cancel_left₀ u₀ two_ne_zero] at h1 h2
  have hc₁ : c₁ = 0 := by linarith
  refine ⟨hc₁, (u₀ ^ 2 + 1) * N u₀, fun u hu ↦ ?_⟩
  have hzero : ∀ w ∈ J, HasDerivAt (fun z : ℝ ↦ (z ^ 2 + 1) * N z) 0 w := fun w hw ↦ by
    have hw1 := hpde !₂[1, w] one_ne_zero (by simpa using hw)
    rw [hc₁, add_zero,
      inner_euclidRot_mgradient_ermakovPotential one_ne_zero (by simpa using hN w hw)] at hw1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at hw1
    exact ((((hasDerivAt_id' w).pow 2).add_const 1).mul (hN w hw).hasDerivAt).congr_deriv
      (by simp only [Pi.pow_apply]; push_cast; ring_nf at hw1 ⊢; linarith)
  have hpos : u ^ 2 + 1 ≠ 0 := by positivity
  rw [rotationalErmakovProfile_apply, ← eq_of_hasDerivAt_zero_ordConnected hJ hzero hu hu₀]
  field_simp [hpos]

/-- Complete characterization of rotational Killing invariance within `ermakovPotential N` on any
nontrivial order-connected ray-slope interval `J`. -/
theorem rotational_pde_ermakovPotential_iff {N : ℝ → ℝ} {J : Set ℝ} {c₁ : ℝ}
    (hJ : J.OrdConnected) (hJ_nt : J.Nontrivial) (hN : ∀ u ∈ J, DifferentiableAt ℝ N u) :
    (∀ q : EuclideanSpace ℝ (Fin 2), q 0 ≠ 0 → q 1 / q 0 ∈ J →
      inner ℝ (euclidRot q)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) q) + c₁ = 0) ↔
      c₁ = 0 ∧ ∃ k₀ : ℝ, ∀ u ∈ J, N u = rotationalErmakovProfile k₀ u := by
  refine ⟨exists_rotationalErmakovProfile_of_rotational_pde hJ hJ_nt.nonempty hN, ?_⟩
  rintro ⟨rfl, k₀, hk⟩ q hq0 hqu
  obtain ⟨a, ha, b, hb, hab⟩ := hJ_nt
  set u := q 1 / q 0
  have hdN : deriv N u = -2 * k₀ * u / (u ^ 2 + 1) ^ 2 :=
    (hJ.isPreconnected.uniqueDiffOn ha hb hab u hqu).eq_deriv J
      (hN u hqu).hasDerivAt.hasDerivWithinAt
      ((hasDerivAt_rotationalErmakovProfile k₀ u).hasDerivWithinAt.congr hk (hk u hqu))
  have hpos : u ^ 2 + 1 ≠ 0 := by positivity
  rw [add_zero, inner_euclidRot_mgradient_ermakovPotential hq0 (hN u hqu)]
  change -(2 * u * N u + (u ^ 2 + 1) * deriv N u) / q 0 ^ 2 = 0
  rw [hk u hqu, rotationalErmakovProfile_apply, hdN]; field_simp [hq0, hpos]; ring

/-- Open-interval specialization of `rotational_pde_ermakovPotential_iff` on any non-empty open
order-connected set `J ⊆ ℝ`. -/
theorem rotational_pde_ermakovPotential_iff_of_isOpen {N : ℝ → ℝ} {J : Set ℝ} {c₁ : ℝ}
    (hJ_open : IsOpen J) (hJ : J.OrdConnected) (hJ_ne : J.Nonempty)
    (hN : ∀ u ∈ J, DifferentiableAt ℝ N u) :
    (∀ q : EuclideanSpace ℝ (Fin 2), q 0 ≠ 0 → q 1 / q 0 ∈ J →
      inner ℝ (euclidRot q)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) q) + c₁ = 0) ↔
      c₁ = 0 ∧ ∃ k₀ : ℝ, ∀ u ∈ J, N u = rotationalErmakovProfile k₀ u := by
  obtain ⟨u₀, hu₀⟩ := hJ_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open u₀ hu₀
  have hu₁ : u₀ + ε / 2 ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; ring_nf; rw [abs_of_pos (by positivity)]; linarith)
  exact rotational_pde_ermakovPotential_iff hJ ⟨u₀, hu₀, u₀ + ε / 2, hu₁, by linarith⟩ hN

/-! ### 2. Polar Representations and Angular Profile `F̄(θ)` (`main.tex:418–426`) -/

/-- Polar angular profile `F̄(θ) = (tan² θ + 1) N(tan θ)` of the conservative 2d Ermakov system. -/
def ermakovAngularProfile (N : ℝ → ℝ) (θ : ℝ) : ℝ := (Real.tan θ ^ 2 + 1) * N (Real.tan θ)
/-- Unapplied definitional unfolding of `ermakovAngularProfile`. -/
theorem ermakovAngularProfile_def (N : ℝ → ℝ) :
    ermakovAngularProfile N = fun θ : ℝ ↦ (Real.tan θ ^ 2 + 1) * N (Real.tan θ) := by rfl
@[simp, grind =] theorem ermakovAngularProfile_apply (N : ℝ → ℝ) (θ : ℝ) :
    ermakovAngularProfile N θ = (Real.tan θ ^ 2 + 1) * N (Real.tan θ) := by rfl

/-- Polar representation of `planarAngularMomentum`: `X Y' - Y X' = r² θ'`. -/
theorem planarAngularMomentum_polar (r dr θ dθ : ℝ) :
    planarAngularMomentum (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) = r ^ 2 * dθ := by
  rw [planarAngularMomentum_apply, planarPolarPoint_apply, planarPolarVelocity_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * dθ * Real.cos_sq_add_sin_sq θ

/-- Radial inner-product identity `X X' + Y Y' = r r'` in polar coordinates. -/
theorem inner_planarPolarPoint_planarPolarVelocity (r dr θ dθ : ℝ) :
    inner ℝ (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) = r * dr := by
  rw [inner_euclideanPlane, planarPolarPoint_apply, planarPolarVelocity_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r * dr * Real.cos_sq_add_sin_sq θ

private lemma div_planarPolarPoint_eq_tan {r θ : ℝ} (hr : r ≠ 0) :
    planarPolarPoint r θ 1 / planarPolarPoint r θ 0 = Real.tan θ := by
  rw [planarPolarPoint_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_mul_left _ _ hr, Real.tan_eq_sin_div_cos]

/-- Polar representation of `ermakovPotential N`: `V(r cos θ, r sin θ) = F̄(θ) / r²`. -/
theorem ermakovPotential_polar {N : ℝ → ℝ} {r θ : ℝ} (hr : r ≠ 0) (hcos : Real.cos θ ≠ 0) :
    ermakovPotential N (planarPolarPoint r θ) = ermakovAngularProfile N θ / r ^ 2 := by
  have htan := Real.one_add_tan_sq_mul_cos_sq_eq_one hcos
  rw [ermakovPotential_apply, div_planarPolarPoint_eq_tan hr, planarPolarPoint_apply,
    ermakovAngularProfile_apply]
  simp only [Matrix.cons_val_zero]; field_simp [hr, hcos]
  linear_combination -N (Real.tan θ) * htan

/-- Polar representation of `ermakovI0`: `I₀ = (r² θ')² / 2 + F̄(θ)` for `r ≠ 0`, `cos θ ≠ 0`. -/
theorem ermakovI0_polar {N : ℝ → ℝ} {r : ℝ} (dr : ℝ) {θ : ℝ} (dθ : ℝ)
    (hr : r ≠ 0) (hcos : Real.cos θ ≠ 0) :
    ermakovI0 N (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
      (r ^ 2 * dθ) ^ 2 / 2 + ermakovAngularProfile N θ := by
  have hq0 : planarPolarPoint r θ 0 ≠ 0 := by
    rw [planarPolarPoint_apply]; simp only [Matrix.cons_val_zero]; exact mul_ne_zero hr hcos
  rw [ermakovI0_eq_add_norm_sq_mul_ermakovPotential _ hq0, planarAngularMomentum_polar,
    norm_sq_planarPolarPoint, ermakovPotential_polar hr hcos]
  field_simp [hr]

/-- Polar representation of `ermakovHamiltonian N`: `H = (r'² + r² θ'²) / 2 + F̄(θ) / r²`. -/
theorem ermakovHamiltonian_polar {N : ℝ → ℝ} {r : ℝ} (dr : ℝ) {θ : ℝ} (dθ : ℝ)
    (hr : r ≠ 0) (hcos : Real.cos θ ≠ 0) :
    ermakovHamiltonian N (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
      (dr ^ 2 + r ^ 2 * dθ ^ 2) / 2 + ermakovAngularProfile N θ / r ^ 2 := by
  have hv2 : ‖planarPolarVelocity r dr θ dθ‖ ^ 2 = dr ^ 2 + r ^ 2 * dθ ^ 2 := by
    rw [norm_sq_euclideanPlane, planarPolarVelocity_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (dr ^ 2 + r ^ 2 * dθ ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [ermakovHamiltonian_apply, hv2, ermakovPotential_polar hr hcos]; ring

/-- Polar representation of the homothetic first integral `I₂`: `I₂ = 2 T H - r r'`. -/
theorem ermakovI2_polar (N : ℝ → ℝ) (T r dr θ dθ : ℝ) :
    ermakovI2 N T (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
      2 * T * ermakovHamiltonian N (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) -
        r * dr := by
  rw [ermakovI2_apply, inner_planarPolarPoint_planarPolarVelocity]

/-- Fully expanded polar representation of `ermakovI2` for `r ≠ 0` and `cos θ ≠ 0`. -/
theorem ermakovI2_polar_expanded {N : ℝ → ℝ} (T : ℝ) {r : ℝ} (dr : ℝ) {θ : ℝ} (dθ : ℝ)
    (hr : r ≠ 0) (hcos : Real.cos θ ≠ 0) :
    ermakovI2 N T (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) =
      2 * T * ((dr ^ 2 + r ^ 2 * dθ ^ 2) / 2 + ermakovAngularProfile N θ / r ^ 2) - r * dr := by
  rw [ermakovI2_polar, ermakovHamiltonian_polar dr dθ hr hcos]

/-! ### 3. Polar Orbit Integration (`\label{eq.int2}`, `\label{eq.int3}`) and Naz (2020) -/

/-- Explicit polar radial-squared law `R(T) = (1 / (2 H)) (2 H T - I₂)² + I₀ / H`. -/
def ermakovPolarRadiusSq (H I₀ I₂ T : ℝ) : ℝ := 1 / (2 * H) * (2 * H * T - I₂) ^ 2 + I₀ / H
/-- Unapplied definitional unfolding of `ermakovPolarRadiusSq`. -/
theorem ermakovPolarRadiusSq_def (H I₀ I₂ : ℝ) :
    ermakovPolarRadiusSq H I₀ I₂ =
      fun T : ℝ ↦ 1 / (2 * H) * (2 * H * T - I₂) ^ 2 + I₀ / H := by rfl
@[simp, grind =] theorem ermakovPolarRadiusSq_apply (H I₀ I₂ T : ℝ) :
    ermakovPolarRadiusSq H I₀ I₂ T = 1 / (2 * H) * (2 * H * T - I₂) ^ 2 + I₀ / H := by rfl

/-- Strict positivity `0 < ermakovPolarRadiusSq H I₀ I₂ T` whenever `0 < H` and `0 < I₀`. -/
theorem ermakovPolarRadiusSq_pos {H I₀ : ℝ} (I₂ T : ℝ) (hH : 0 < H) (hI₀ : 0 < I₀) :
    0 < ermakovPolarRadiusSq H I₀ I₂ T := by rw [ermakovPolarRadiusSq_apply]; positivity

/-- Polynomial identity `2 H ‖q‖² = (2 H T - I₂)² + 2 I₀` away from `X = 0`. -/
theorem two_mul_ermakovHamiltonian_mul_norm_sq {N : ℝ → ℝ} (T : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (v : EuclideanSpace ℝ (Fin 2)) (hq : q 0 ≠ 0) :
    2 * ermakovHamiltonian N q v * ‖q‖ ^ 2 =
      (2 * ermakovHamiltonian N q v * T - ermakovI2 N T q v) ^ 2 + 2 * ermakovI0 N q v := by
  rw [ermakovI2_apply, ermakovI0_eq_add_norm_sq_mul_ermakovPotential v hq,
    ermakovHamiltonian_apply, norm_sq_euclideanPlane, norm_sq_euclideanPlane,
    inner_euclideanPlane, planarAngularMomentum_apply]; ring

/-- Pointwise radial-squared identity `‖q‖² = ermakovPolarRadiusSq H I₀ I₂ T` for `q 0 ≠ 0` and
`ermakovHamiltonian N q v ≠ 0`. -/
theorem norm_sq_eq_ermakovPolarRadiusSq {N : ℝ → ℝ} (T : ℝ) {q v : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ≠ 0) (hH : ermakovHamiltonian N q v ≠ 0) :
    ‖q‖ ^ 2 = ermakovPolarRadiusSq (ermakovHamiltonian N q v) (ermakovI0 N q v)
      (ermakovI2 N T q v) T := by
  have hid := two_mul_ermakovHamiltonian_mul_norm_sq (N := N) T v hq
  rw [ermakovPolarRadiusSq_apply]; field_simp [hH]; linarith

/-- Any state with `q 0 ≠ 0` and `0 < ermakovI0 N q v` has `0 < ermakovHamiltonian N q v`. -/
theorem ermakovHamiltonian_pos_of_ermakovI0_pos {N : ℝ → ℝ} {q v : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ≠ 0) (hI₀ : 0 < ermakovI0 N q v) : 0 < ermakovHamiltonian N q v := by
  have hq2 : 0 < ‖q‖ ^ 2 := by
    rw [norm_sq_euclideanPlane]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq) (sq_nonneg (q 1))
  have hid := two_mul_ermakovHamiltonian_mul_norm_sq (N := N) 0 v hq
  have hrhs : 0 < (2 * ermakovHamiltonian N q v * 0 - ermakovI2 N 0 q v) ^ 2 +
      2 * ermakovI0 N q v := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  rw [← hid] at hrhs; nlinarith

/-- Explicit polar radial law along any conservative Ermakov trajectory on an order-connected
interval `J` under minimal pointwise differentiability. -/
theorem polar_radius_sq_along_ermakov_orbit {J : Set ℝ} (hJ : J.OrdConnected)
    {N r θ : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq0 : ∀ s ∈ J, q s 0 ≠ 0) (hq : ∀ s ∈ J, DifferentiableAt ℝ q s)
    (hdq : ∀ s ∈ J, DifferentiableAt ℝ (deriv q) s)
    (hN : ∀ s ∈ J, DifferentiableAt ℝ N (q s 1 / q s 0))
    (hode : ∀ s ∈ J, deriv (deriv q) s = -gradient (ermakovPotential N) (q s))
    (hq_polar : ∀ s ∈ J, q s = planarPolarPoint (r s) (θ s)) {T T₀ : ℝ} (hT : T ∈ J) (hT₀ : T₀ ∈ J)
    (hH₀ : ermakovHamiltonian N (q T₀) (deriv q T₀) ≠ 0) :
    r T ^ 2 = ermakovPolarRadiusSq (ermakovHamiltonian N (q T₀) (deriv q T₀))
      (ermakovI0 N (q T₀) (deriv q T₀)) (ermakovI2 N T₀ (q T₀) (deriv q T₀)) T := by
  have hH_eq := ermakovHamiltonian_eq_on_ordConnected hJ hq0 hq hdq hN hode hT hT₀
  have hI0_eq := ermakovI0_eq_on_ordConnected hJ hq0 hq hdq hN hode hT hT₀
  have hI2_eq := ermakovI2_eq_on_ordConnected hJ hq0 hq hdq hN hode hT hT₀
  rw [← norm_sq_planarPolarPoint (r T) (θ T), ← hq_polar T hT, ← hH_eq, ← hI0_eq, ← hI2_eq]
  exact norm_sq_eq_ermakovPolarRadiusSq T (hq0 T hT) (hH_eq.symm ▸ hH₀)

private lemma c2_traj_pointwise {U : Set (EuclideanSpace ℝ (Fin 2))} {N : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} (hU : U ⊆ ermakovOpenDomain) (hJ : IsOpen J)
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovPotential N) U q J) :
    (∀ s ∈ J, q s 0 ≠ 0) ∧ (∀ s ∈ J, DifferentiableAt ℝ q s) ∧
      (∀ s ∈ J, DifferentiableAt ℝ (deriv q) s) ∧
      (∀ s ∈ J, deriv (deriv q) s = -gradient (ermakovPotential N) (q s)) := by
  obtain ⟨hc2, hmaps, hode⟩ := (isAutonomousConservativeSolOn_model_space_iff hJ).mp hsol
  have hc1_dq := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hJ).mp hc2).2.2
  exact ⟨fun s hs ↦ mem_ermakovOpenDomain.mp (hU (hmaps hs)),
    fun s hs ↦ (hc2.contDiffAt (hJ.mem_nhds hs)).differentiableAt (by norm_num),
    fun s hs ↦ (hc1_dq.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero, hode⟩

/-- Explicit polar radial law along any `IsAutonomousConservativeSolOn` trajectory on an open
preconnected time interval `J` and an open spatial domain `U ⊆ ermakovOpenDomain`. -/
theorem polar_radius_sq_along_conservativeSolOn {U : Set (EuclideanSpace ℝ (Fin 2))}
    {N r θ : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (hU : U ⊆ ermakovOpenDomain) (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J)
    (hN : ∀ y ∈ U, DifferentiableAt ℝ N (y 1 / y 0))
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovPotential N) U q J)
    (hq_polar : ∀ s ∈ J, q s = planarPolarPoint (r s) (θ s)) {T T₀ : ℝ} (hT : T ∈ J) (hT₀ : T₀ ∈ J)
    (hH₀ : ermakovHamiltonian N (q T₀) (deriv q T₀) ≠ 0) :
    r T ^ 2 = ermakovPolarRadiusSq (ermakovHamiltonian N (q T₀) (deriv q T₀))
      (ermakovI0 N (q T₀) (deriv q T₀)) (ermakovI2 N T₀ (q T₀) (deriv q T₀)) T := by
  obtain ⟨hq0, hq, hdq, hode⟩ := c2_traj_pointwise hU hJ_open hsol
  obtain ⟨_, hmaps, _⟩ := (isAutonomousConservativeSolOn_model_space_iff hJ_open).mp hsol
  exact polar_radius_sq_along_ermakov_orbit hJ_conn.ordConnected hq0 hq hdq
    (fun s hs ↦ hN (q s) (hmaps hs)) hode hq_polar hT hT₀ hH₀

/-- Arctangent antiderivative `(1 / √I₀) arctan ((1 / √(2 I₀)) (2 H T - I₂))` for the polar
angular quadrature. -/
def ermakovArctanPhase (H I₀ I₂ T : ℝ) : ℝ :=
  1 / Real.sqrt I₀ * Real.arctan (1 / Real.sqrt (2 * I₀) * (2 * H * T - I₂))
/-- Unapplied definitional unfolding of `ermakovArctanPhase`. -/
theorem ermakovArctanPhase_def (H I₀ I₂ : ℝ) : ermakovArctanPhase H I₀ I₂ = fun T : ℝ ↦
    1 / Real.sqrt I₀ * Real.arctan (1 / Real.sqrt (2 * I₀) * (2 * H * T - I₂)) := by rfl
@[simp, grind =] theorem ermakovArctanPhase_apply (H I₀ I₂ T : ℝ) : ermakovArctanPhase H I₀ I₂ T =
    1 / Real.sqrt I₀ * Real.arctan (1 / Real.sqrt (2 * I₀) * (2 * H * T - I₂)) := by rfl

/-- Time derivative of `ermakovArctanPhase H I₀ I₂` equals `√2 / ermakovPolarRadiusSq H I₀ I₂ T`
whenever `0 < H` and `0 < I₀`. -/
theorem hasDerivAt_ermakovArctanPhase {H I₀ : ℝ} (I₂ T : ℝ) (hH : 0 < H) (hI₀ : 0 < I₀) :
    HasDerivAt (ermakovArctanPhase H I₀ I₂)
      (Real.sqrt 2 / ermakovPolarRadiusSq H I₀ I₂ T) T := by
  let w : ℝ → ℝ := fun s ↦ 1 / Real.sqrt (2 * I₀) * (2 * H * s - I₂)
  have hw : HasDerivAt w (1 / Real.sqrt (2 * I₀) * (2 * H)) T :=
    ((((hasDerivAt_id' T).const_mul (2 * H)).sub_const I₂).const_mul
      (1 / Real.sqrt (2 * I₀))).congr_deriv (by ring)
  rw [ermakovArctanPhase_def]
  refine (((Real.hasDerivAt_arctan (w T)).comp T hw).const_mul (1 / Real.sqrt I₀)).congr_deriv ?_
  have hsI_ne := (Real.sqrt_pos.mpr hI₀).ne'
  have hs2_ne := (Real.sqrt_pos.mpr two_pos).ne'
  have hs2I : Real.sqrt (2 * I₀) = Real.sqrt 2 * Real.sqrt I₀ := Real.sqrt_mul (by norm_num) I₀
  have hR_ne := (ermakovPolarRadiusSq_pos I₂ T hH hI₀).ne'
  have hden_ne : 1 + w T ^ 2 ≠ 0 := by positivity
  dsimp only [Function.comp_apply, w] at hden_ne ⊢
  rw [hs2I] at hden_ne ⊢; rw [ermakovPolarRadiusSq_apply] at hR_ne ⊢
  field_simp [hsI_ne, hs2_ne, hH.ne', hR_ne, hden_ne]
  rw [Real.sq_sqrt hI₀.le, Real.sq_sqrt (by norm_num)]; ring

/-- Definite integral of `√2 / ermakovPolarRadiusSq H I₀ I₂ s` over `[T₀, T]` equals the
difference of `ermakovArctanPhase` values. -/
theorem integral_sqrt_two_div_ermakovPolarRadiusSq {H I₀ : ℝ} (I₂ T₀ T : ℝ)
    (hH : 0 < H) (hI₀ : 0 < I₀) :
    (∫ s in T₀..T, Real.sqrt 2 / ermakovPolarRadiusSq H I₀ I₂ s) =
      ermakovArctanPhase H I₀ I₂ T - ermakovArctanPhase H I₀ I₂ T₀ := by
  have hcont : Continuous (fun s ↦ Real.sqrt 2 / ermakovPolarRadiusSq H I₀ I₂ s) := by
    rw [ermakovPolarRadiusSq_def]
    exact continuous_const.div
      ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const |>.pow 2))
        |>.add continuous_const) fun s ↦ (ermakovPolarRadiusSq_pos I₂ s hH hI₀).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_ermakovArctanPhase I₂ s hH hI₀) (hcont.intervalIntegrable T₀ T)

/-- Pointwise polar angular-rate squared identity `r⁴ θ'² = 2 (I₀ - F̄(θ))` for `r ≠ 0` and
`cos θ ≠ 0`. -/
theorem polar_angular_rate_sq {N : ℝ → ℝ} {r : ℝ} (dr : ℝ) {θ : ℝ} (dθ : ℝ)
    (hr : r ≠ 0) (hcos : Real.cos θ ≠ 0) :
    r ^ 4 * dθ ^ 2 = 2 * (ermakovI0 N (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) -
      ermakovAngularProfile N θ) := by rw [ermakovI0_polar dr dθ hr hcos]; ring

/-- Positive-branch differential angular separation `θ' / √(I₀ - F̄(θ)) = √2 / r²` when `0 < r`,
`cos θ ≠ 0`, `F̄(θ) < I₀`, and `0 ≤ θ'`. -/
theorem polar_angular_sep_of_nonneg {N : ℝ → ℝ} {r dr θ dθ I₀ : ℝ}
    (hr : 0 < r) (hcos : Real.cos θ ≠ 0)
    (hI₀_eq : ermakovI0 N (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) = I₀)
    (hI₀_gt : ermakovAngularProfile N θ < I₀) (hdθ : 0 ≤ dθ) :
    dθ / Real.sqrt (I₀ - ermakovAngularProfile N θ) = Real.sqrt 2 / r ^ 2 := by
  have hsub : 0 < I₀ - ermakovAngularProfile N θ := sub_pos.mpr hI₀_gt
  have hsq : (r ^ 2 * dθ) ^ 2 = (Real.sqrt 2 * Real.sqrt (I₀ - ermakovAngularProfile N θ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hsub.le, ← hI₀_eq,
      ← polar_angular_rate_sq dr dθ hr.ne' hcos]; ring
  have heq := (sq_eq_sq₀ (mul_nonneg (sq_nonneg r) hdθ) (by positivity)).mp hsq
  have hr2_ne : r ^ 2 ≠ 0 := by positivity
  field_simp [hr2_ne, (Real.sqrt_pos.mpr hsub).ne']; linarith

/-- Negative-branch differential angular separation `θ' / √(I₀ - F̄(θ)) = -√2 / r²` when `0 < r`,
`cos θ ≠ 0`, `F̄(θ) < I₀`, and `θ' ≤ 0`. -/
theorem polar_angular_sep_of_nonpos {N : ℝ → ℝ} {r dr θ dθ I₀ : ℝ}
    (hr : 0 < r) (hcos : Real.cos θ ≠ 0)
    (hI₀_eq : ermakovI0 N (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) = I₀)
    (hI₀_gt : ermakovAngularProfile N θ < I₀) (hdθ : dθ ≤ 0) :
    dθ / Real.sqrt (I₀ - ermakovAngularProfile N θ) = -(Real.sqrt 2 / r ^ 2) := by
  have hsub : 0 < I₀ - ermakovAngularProfile N θ := sub_pos.mpr hI₀_gt
  have hsq : (r ^ 2 * (-dθ)) ^ 2 =
      (Real.sqrt 2 * Real.sqrt (I₀ - ermakovAngularProfile N θ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hsub.le, ← hI₀_eq,
      ← polar_angular_rate_sq dr dθ hr.ne' hcos]; ring
  have heq := (sq_eq_sq₀ (mul_nonneg (sq_nonneg r) (neg_nonneg.mpr hdθ)) (by positivity)).mp hsq
  have hr2_ne : r ^ 2 ≠ 0 := by positivity
  field_simp [hr2_ne, (Real.sqrt_pos.mpr hsub).ne']; linarith

/-- Unconditional `±` disjunction for `θ' / √(I₀ - F̄(θ))` when `0 < r`, `cos θ ≠ 0`, and
`F̄(θ) < I₀`. -/
theorem polar_angular_sep_or {N : ℝ → ℝ} {r dr θ dθ I₀ : ℝ}
    (hr : 0 < r) (hcos : Real.cos θ ≠ 0)
    (hI₀_eq : ermakovI0 N (planarPolarPoint r θ) (planarPolarVelocity r dr θ dθ) = I₀)
    (hI₀_gt : ermakovAngularProfile N θ < I₀) :
    dθ / Real.sqrt (I₀ - ermakovAngularProfile N θ) = Real.sqrt 2 / r ^ 2 ∨
      dθ / Real.sqrt (I₀ - ermakovAngularProfile N θ) = -(Real.sqrt 2 / r ^ 2) :=
  (le_total 0 dθ).imp (polar_angular_sep_of_nonneg hr hcos hI₀_eq hI₀_gt)
    (polar_angular_sep_of_nonpos hr hcos hI₀_eq hI₀_gt)

section PolarQuadrature

variable {J : Set ℝ} (hJ : J.OrdConnected) {N r θ : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
  (hr_pos : ∀ s ∈ J, 0 < r s) (hcos : ∀ s ∈ J, Real.cos (θ s) ≠ 0)
  (hr_diff : ∀ s ∈ J, DifferentiableAt ℝ r s) (hθ_diff : ∀ s ∈ J, DifferentiableAt ℝ θ s)
  (hdθ_cont : ContinuousOn (deriv θ) J) (hq : ∀ s ∈ J, DifferentiableAt ℝ q s)
  (hdq : ∀ s ∈ J, DifferentiableAt ℝ (deriv q) s)
  (hN : ∀ s ∈ J, DifferentiableAt ℝ N (Real.tan (θ s)))
  (hode : ∀ s ∈ J, deriv (deriv q) s = -gradient (ermakovPotential N) (q s))
  (hq_polar : ∀ s ∈ J, q s = planarPolarPoint (r s) (θ s)) {T₀ : ℝ} (hT₀ : T₀ ∈ J)
  (hI₀_pos : 0 < ermakovI0 N (q T₀) (deriv q T₀))
  (hI₀_gt : ∀ s ∈ J, ermakovAngularProfile N (θ s) < ermakovI0 N (q T₀) (deriv q T₀))

include hJ hr_pos hcos hr_diff hθ_diff hq hN hq_polar in
private lemma polar_lift_facts {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b) :
    (∀ s ∈ J, q s 0 ≠ 0) ∧ (∀ s ∈ J, DifferentiableAt ℝ N (q s 1 / q s 0)) ∧
      (∀ s ∈ J, deriv q s = planarPolarVelocity (r s) (deriv r s) (θ s) (deriv θ s)) := by
  have huniq : UniqueDiffOn ℝ J := hJ.isPreconnected.uniqueDiffOn ha hb hab
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦
    (huniq s hs).eq_deriv J (hq s hs).hasDerivAt.hasDerivWithinAt
      ((hasDerivAt_planarPolarPoint (hr_diff s hs).hasDerivAt
        (hθ_diff s hs).hasDerivAt).hasDerivWithinAt.congr hq_polar (hq_polar s hs))⟩
  · rw [hq_polar s hs, planarPolarPoint_apply]; simp only [Matrix.cons_val_zero]
    exact mul_ne_zero (hr_pos s hs).ne' (hcos s hs)
  · rw [hq_polar s hs, div_planarPolarPoint_eq_tan (hr_pos s hs).ne']; exact hN s hs

include hJ hr_pos hcos hr_diff hθ_diff hdθ_cont hq hdq hN hode hq_polar hT₀ hI₀_pos hI₀_gt

private lemma polar_quadrature_of_sign {σ : ℝ}
    (hσ : σ = 1 ∧ (∀ s ∈ J, 0 ≤ deriv θ s) ∨ σ = -1 ∧ (∀ s ∈ J, deriv θ s ≤ 0))
    {T₁ T₂ : ℝ} (hT₁ : T₁ ∈ J) (hT₂ : T₂ ∈ J) :
    let H₀ := ermakovHamiltonian N (q T₀) (deriv q T₀)
    let I₀ := ermakovI0 N (q T₀) (deriv q T₀)
    let I₂ := ermakovI2 N T₀ (q T₀) (deriv q T₀)
    (∫ ϑ in θ T₁..θ T₂, 1 / Real.sqrt (I₀ - ermakovAngularProfile N ϑ)) =
        σ * (∫ s in T₁..T₂, Real.sqrt 2 / r s ^ 2) ∧
      σ * (∫ s in T₁..T₂, Real.sqrt 2 / r s ^ 2) =
        σ * (ermakovArctanPhase H₀ I₀ I₂ T₂ - ermakovArctanPhase H₀ I₀ I₂ T₁) := by
  intro H₀ I₀ I₂
  by_cases hT12 : T₁ = T₂
  · subst hT12; simp
  · obtain ⟨hq0, hNq, hvel⟩ := polar_lift_facts hJ hr_pos hcos hr_diff hθ_diff hq hN hq_polar
      hT₁ hT₂ hT12
    have hH₀_pos : 0 < H₀ := ermakovHamiltonian_pos_of_ermakovI0_pos (hq0 T₀ hT₀) hI₀_pos
    have hI0_polar : ∀ s ∈ J, ermakovI0 N (planarPolarPoint (r s) (θ s))
        (planarPolarVelocity (r s) (deriv r s) (θ s) (deriv θ s)) = I₀ := fun s hs ↦ by
      rw [← hq_polar s hs, ← hvel s hs]
      exact ermakovI0_eq_on_ordConnected hJ hq0 hq hdq hNq hode hs hT₀
    have hsub_uIcc : uIcc T₁ T₂ ⊆ J := hJ.uIcc_subset hT₁ hT₂
    let g : ℝ → ℝ := fun ϑ ↦ 1 / Real.sqrt (I₀ - ermakovAngularProfile N ϑ)
    have hg_cont : ContinuousOn g (θ '' uIcc T₁ T₂) := by
      rintro _ ⟨s, hs_u, rfl⟩; have hs := hsub_uIcc hs_u
      have htan := Real.continuousAt_tan.mpr (hcos s hs)
      have hprof : ContinuousAt (ermakovAngularProfile N) (θ s) := by
        rw [ermakovAngularProfile_def]
        exact ((htan.pow 2).add continuousAt_const).mul ((hN s hs).continuousAt.comp htan)
      exact (continuousAt_const.div (continuousAt_const.sub hprof).sqrt
        (Real.sqrt_pos.mpr (sub_pos.mpr (hI₀_gt s hs))).ne').continuousWithinAt
    have hcomp := (intervalIntegral.integral_comp_mul_deriv'
      (fun s hs ↦ (hθ_diff s (hsub_uIcc hs)).hasDerivAt)
      (hdθ_cont.mono hsub_uIcc) hg_cont).symm
    have hstep : ∀ s ∈ uIcc T₁ T₂,
        (g ∘ θ) s * deriv θ s = σ * (Real.sqrt 2 / r s ^ 2) := fun s hs_u ↦ by
      have hs := hsub_uIcc hs_u
      rw [show (g ∘ θ) s * deriv θ s = deriv θ s / Real.sqrt (I₀ - ermakovAngularProfile N (θ s)) by
        dsimp [g, Function.comp_apply]; ring]
      rcases hσ with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
      · rw [one_mul]; exact polar_angular_sep_of_nonneg (hr_pos s hs) (hcos s hs) (hI0_polar s hs)
          (hI₀_gt s hs) (hpos s hs)
      · rw [neg_one_mul]; exact polar_angular_sep_of_nonpos (hr_pos s hs) (hcos s hs)
          (hI0_polar s hs) (hI₀_gt s hs) (hneg s hs)
    have hrad_congr : ∀ s ∈ uIcc T₁ T₂,
        Real.sqrt 2 / r s ^ 2 = Real.sqrt 2 / ermakovPolarRadiusSq H₀ I₀ I₂ s := fun s hs_u ↦ by
      rw [polar_radius_sq_along_ermakov_orbit hJ hq0 hq hdq hNq hode hq_polar (hsub_uIcc hs_u)
        hT₀ hH₀_pos.ne']
    exact ⟨by
        rw [hcomp, intervalIntegral.integral_congr hstep, intervalIntegral.integral_const_mul],
      by rw [intervalIntegral.integral_congr hrad_congr,
          integral_sqrt_two_div_ermakovPolarRadiusSq I₂ T₁ T₂ hH₀_pos hI₀_pos]⟩

/-- Full definite-integral polar angular quadrature along a conservative Ermakov trajectory on an
order-connected interval `J` away from angular turning points (`F̄(θ(s)) < I₀`): `θ'` maintains a
constant strict sign `σ ∈ {1, -1}` across `J`, and both definite integrals hold with sign `σ`. -/
theorem polar_angular_quadrature_along_ermakov_orbit :
    let H₀ := ermakovHamiltonian N (q T₀) (deriv q T₀)
    let I₀ := ermakovI0 N (q T₀) (deriv q T₀)
    let I₂ := ermakovI2 N T₀ (q T₀) (deriv q T₀)
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ T₁ ∈ J, ∀ T₂ ∈ J,
      (∫ ϑ in θ T₁..θ T₂, 1 / Real.sqrt (I₀ - ermakovAngularProfile N ϑ)) =
          σ * (∫ s in T₁..T₂, Real.sqrt 2 / r s ^ 2) ∧
        σ * (∫ s in T₁..T₂, Real.sqrt 2 / r s ^ 2) =
          σ * (ermakovArctanPhase H₀ I₀ I₂ T₂ - ermakovArctanPhase H₀ I₀ I₂ T₁) := by
  intro H₀ I₀ I₂
  by_cases hsub : J.Subsingleton
  · exact ⟨1, Or.inl rfl, fun T₁ hT₁ T₂ hT₂ ↦ by rw [hsub hT₁ hT₂]; simp⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
    obtain ⟨hq0, hNq, hvel⟩ := polar_lift_facts hJ hr_pos hcos hr_diff hθ_diff hq hN hq_polar
      ha hb hab
    have hdθ_ne : ∀ s ∈ J, deriv θ s ≠ 0 := fun s hs h0 ↦ by
      have hrate := polar_angular_rate_sq (N := N) (deriv r s) (deriv θ s)
        (hr_pos s hs).ne' (hcos s hs)
      rw [← hq_polar s hs, ← hvel s hs,
        ermakovI0_eq_on_ordConnected hJ hq0 hq hdq hNq hode hs hT₀, h0] at hrate
      have hgt : ermakovAngularProfile N (θ s) < I₀ := hI₀_gt s hs
      change r s ^ 4 * 0 ^ 2 = 2 * (I₀ - ermakovAngularProfile N (θ s)) at hrate
      linarith [show r s ^ 4 * (0 : ℝ) ^ 2 = 0 by ring]
    rcases lt_or_gt_of_ne (hdθ_ne T₀ hT₀) with hlt | hgt
    · have hneg : ∀ s ∈ J, deriv θ s ≤ 0 := fun s hs ↦ by
        by_contra hpos; push Not at hpos
        rcases hJ.isPreconnected.intermediate_value hT₀ hs hdθ_cont ⟨hlt.le, hpos.le⟩ with
          ⟨t, ht, ht0⟩
        exact hdθ_ne t ht ht0
      exact ⟨-1, Or.inr rfl, fun T₁ hT₁ T₂ hT₂ ↦
        polar_quadrature_of_sign hJ hr_pos hcos hr_diff hθ_diff hdθ_cont hq hdq hN hode hq_polar
          hT₀ hI₀_pos hI₀_gt (Or.inr ⟨rfl, hneg⟩) hT₁ hT₂⟩
    · have hpos : ∀ s ∈ J, 0 ≤ deriv θ s := fun s hs ↦ by
        by_contra hneg; push Not at hneg
        rcases hJ.isPreconnected.intermediate_value hs hT₀ hdθ_cont ⟨hneg.le, hgt.le⟩ with
          ⟨t, ht, ht0⟩
        exact hdθ_ne t ht ht0
      exact ⟨1, Or.inl rfl, fun T₁ hT₁ T₂ hT₂ ↦
        polar_quadrature_of_sign hJ hr_pos hcos hr_diff hθ_diff hdθ_cont hq hdq hN hode hq_polar
          hT₀ hI₀_pos hI₀_gt (Or.inl ⟨rfl, hpos⟩) hT₁ hT₂⟩

/-- Positive-branch (`σ = 1`) definite-integral polar angular quadrature when `0 ≤ deriv θ`. -/
theorem polar_angular_quadrature_pos (hdθ_nonneg : ∀ s ∈ J, 0 ≤ deriv θ s)
    {T₁ T₂ : ℝ} (hT₁ : T₁ ∈ J) (hT₂ : T₂ ∈ J) :
    let H₀ := ermakovHamiltonian N (q T₀) (deriv q T₀)
    let I₀ := ermakovI0 N (q T₀) (deriv q T₀)
    let I₂ := ermakovI2 N T₀ (q T₀) (deriv q T₀)
    (∫ ϑ in θ T₁..θ T₂, 1 / Real.sqrt (I₀ - ermakovAngularProfile N ϑ)) =
        (∫ s in T₁..T₂, Real.sqrt 2 / r s ^ 2) ∧
      (∫ s in T₁..T₂, Real.sqrt 2 / r s ^ 2) =
        ermakovArctanPhase H₀ I₀ I₂ T₂ - ermakovArctanPhase H₀ I₀ I₂ T₁ := by
  intro H₀ I₀ I₂
  simpa only [one_mul] using polar_quadrature_of_sign hJ hr_pos hcos hr_diff hθ_diff hdθ_cont hq
    hdq hN hode hq_polar hT₀ hI₀_pos hI₀_gt (Or.inl ⟨rfl, hdθ_nonneg⟩) hT₁ hT₂

/-- Negative-branch (`σ = -1`) definite-integral polar angular quadrature when `deriv θ ≤ 0`. -/
theorem polar_angular_quadrature_neg (hdθ_nonpos : ∀ s ∈ J, deriv θ s ≤ 0)
    {T₁ T₂ : ℝ} (hT₁ : T₁ ∈ J) (hT₂ : T₂ ∈ J) :
    let H₀ := ermakovHamiltonian N (q T₀) (deriv q T₀)
    let I₀ := ermakovI0 N (q T₀) (deriv q T₀)
    let I₂ := ermakovI2 N T₀ (q T₀) (deriv q T₀)
    (∫ ϑ in θ T₁..θ T₂, 1 / Real.sqrt (I₀ - ermakovAngularProfile N ϑ)) =
        -(∫ s in T₁..T₂, Real.sqrt 2 / r s ^ 2) ∧
      -(∫ s in T₁..T₂, Real.sqrt 2 / r s ^ 2) =
        -(ermakovArctanPhase H₀ I₀ I₂ T₂ - ermakovArctanPhase H₀ I₀ I₂ T₁) := by
  intro H₀ I₀ I₂
  simpa only [neg_one_mul] using polar_quadrature_of_sign hJ hr_pos hcos hr_diff hθ_diff hdθ_cont
    hq hdq hN hode hq_polar hT₀ hI₀_pos hI₀_gt (Or.inr ⟨rfl, hdθ_nonpos⟩) hT₁ hT₂

end PolarQuadrature

/-! #### Naz (2020) Table 3 `artanh` vs `arctan` Comparison (`main.tex:426–427`) -/

/-- Inverse-hyperbolic-tangent candidate `(1 / √I₀) artanh ((1 / √(2 I₀)) (2 H T - I₂))`. -/
def nazArtanhCandidate (H I₀ I₂ T : ℝ) : ℝ :=
  1 / Real.sqrt I₀ * Real.artanh (1 / Real.sqrt (2 * I₀) * (2 * H * T - I₂))
/-- Unapplied definitional unfolding of `nazArtanhCandidate`. -/
theorem nazArtanhCandidate_def (H I₀ I₂ : ℝ) : nazArtanhCandidate H I₀ I₂ = fun T : ℝ ↦
    1 / Real.sqrt I₀ * Real.artanh (1 / Real.sqrt (2 * I₀) * (2 * H * T - I₂)) := by rfl
@[simp, grind =] theorem nazArtanhCandidate_apply (H I₀ I₂ T : ℝ) : nazArtanhCandidate H I₀ I₂ T =
    1 / Real.sqrt I₀ * Real.artanh (1 / Real.sqrt (2 * I₀) * (2 * H * T - I₂)) := by rfl

/-- On its domain of analyticity `|2 H T - I₂| < √(2 I₀)` with `0 < I₀`, `nazArtanhCandidate` has
derivative `2 √2 H / (2 I₀ - (2 H T - I₂)²)` rather than `2 √2 H / (2 I₀ + (2 H T - I₂)²)`. -/
theorem hasDerivAt_nazArtanhCandidate {H I₀ I₂ T : ℝ} (hI₀ : 0 < I₀)
    (hdom : |2 * H * T - I₂| < Real.sqrt (2 * I₀)) :
    HasDerivAt (nazArtanhCandidate H I₀ I₂)
      (2 * Real.sqrt 2 * H / (2 * I₀ - (2 * H * T - I₂) ^ 2)) T := by
  let w : ℝ → ℝ := fun s ↦ 1 / Real.sqrt (2 * I₀) * (2 * H * s - I₂)
  have hs2I_pos : 0 < Real.sqrt (2 * I₀) := Real.sqrt_pos.mpr (by positivity)
  have hw_mem : w T ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
    dsimp [w]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hs2I_pos), one_div_mul_eq_div, div_lt_one hs2I_pos]
    exact hdom)
  have hw : HasDerivAt w (1 / Real.sqrt (2 * I₀) * (2 * H)) T :=
    ((((hasDerivAt_id' T).const_mul (2 * H)).sub_const I₂).const_mul
      (1 / Real.sqrt (2 * I₀))).congr_deriv (by ring)
  rw [nazArtanhCandidate_def]
  refine ((hw.artanh hw_mem).const_mul (1 / Real.sqrt I₀)).congr_deriv ?_
  have hsI_ne := (Real.sqrt_pos.mpr hI₀).ne'
  have hs2_ne := (Real.sqrt_pos.mpr two_pos).ne'
  have hu_sq : (2 * H * T - I₂) ^ 2 < 2 * I₀ := by
    nlinarith [sq_abs (2 * H * T - I₂), abs_nonneg (2 * H * T - I₂),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 * I₀ by positivity)]
  have h1w : 1 - w T ^ 2 = (2 * I₀ - (2 * H * T - I₂) ^ 2) / (2 * I₀) := by
    dsimp [w]; field_simp [hs2I_pos.ne']
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * I₀ by positivity)]
  have hden2 : 2 * I₀ - (2 * H * T - I₂) ^ 2 ≠ 0 := by linarith
  rw [h1w, inv_div, Real.sqrt_mul (by norm_num) I₀]
  field_simp [hsI_ne, hs2_ne, hden2]
  rw [Real.sq_sqrt hI₀.le, Real.sq_sqrt (by norm_num)]; ring

/-- Whenever `0 < H`, `0 < I₀`, `|2 H T - I₂| < √(2 I₀)`, and `2 H T - I₂ ≠ 0`, neither
`nazArtanhCandidate H I₀ I₂` nor `-nazArtanhCandidate H I₀ I₂` has derivative
`√2 / ermakovPolarRadiusSq H I₀ I₂ T` at `T`. -/
theorem deriv_nazArtanhCandidate_ne_sqrt_two_div_radiusSq {H I₀ I₂ T : ℝ}
    (hH : 0 < H) (hI₀ : 0 < I₀) (hdom : |2 * H * T - I₂| < Real.sqrt (2 * I₀))
    (hne : 2 * H * T - I₂ ≠ 0) :
    deriv (nazArtanhCandidate H I₀ I₂) T ≠ Real.sqrt 2 / ermakovPolarRadiusSq H I₀ I₂ T ∧
      deriv (fun s ↦ -nazArtanhCandidate H I₀ I₂ s) T ≠
        Real.sqrt 2 / ermakovPolarRadiusSq H I₀ I₂ T := by
  have hd := hasDerivAt_nazArtanhCandidate hI₀ hdom
  have hu_sq : (2 * H * T - I₂) ^ 2 < 2 * I₀ := by
    nlinarith [sq_abs (2 * H * T - I₂), abs_nonneg (2 * H * T - I₂),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 * I₀ by positivity)]
  have hden_minus : 0 < 2 * I₀ - (2 * H * T - I₂) ^ 2 := by linarith
  have hden_plus : 0 < 2 * I₀ + (2 * H * T - I₂) ^ 2 := by positivity
  have hrhs_eq : Real.sqrt 2 / ermakovPolarRadiusSq H I₀ I₂ T =
      2 * Real.sqrt 2 * H / (2 * I₀ + (2 * H * T - I₂) ^ 2) := by
    have hR_ne := (ermakovPolarRadiusSq_pos I₂ T hH hI₀).ne'
    rw [ermakovPolarRadiusSq_apply] at hR_ne ⊢
    field_simp [hH.ne', hR_ne, hden_plus.ne']; ring
  have hnum_pos : 0 < 2 * Real.sqrt 2 * H := by positivity
  refine ⟨?_, ?_⟩
  · rw [hd.deriv, hrhs_eq]; intro heq
    rw [div_eq_div_iff hden_minus.ne' hden_plus.ne'] at heq; nlinarith [sq_pos_of_ne_zero hne]
  · rw [hd.fun_neg.deriv, hrhs_eq]
    linarith [neg_lt_zero.mpr (div_pos hnum_pos hden_minus), div_pos hnum_pos hden_plus]

/-! ### 4. Joint Intended-Domain Non-Vacuity Benchmark -/

/-- Inverse-square Pinney–Ermakov profile `N₀(u) = (2 u²)⁻¹`. -/
def benchmarkErmakovProfile (u : ℝ) : ℝ := (2 * u ^ 2)⁻¹
/-- Unapplied definitional unfolding of `benchmarkErmakovProfile`. -/
theorem benchmarkErmakovProfile_def : benchmarkErmakovProfile = fun u : ℝ ↦ (2 * u ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem benchmarkErmakovProfile_apply (u : ℝ) :
    benchmarkErmakovProfile u = (2 * u ^ 2)⁻¹ := by rfl

/-- Explicit nonlinear Pinney–Ermakov curve `q(T) = (T + 2, √(T² + 1))` in the plane. -/
def benchmarkErmakovCurve (T : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[T + 2, Real.sqrt (T ^ 2 + 1)]
/-- Unapplied definitional unfolding of `benchmarkErmakovCurve`. -/
theorem benchmarkErmakovCurve_def :
    benchmarkErmakovCurve = fun T : ℝ ↦ !₂[T + 2, Real.sqrt (T ^ 2 + 1)] := by rfl
@[simp, grind =] theorem benchmarkErmakovCurve_apply (T : ℝ) :
    benchmarkErmakovCurve T = !₂[T + 2, Real.sqrt (T ^ 2 + 1)] := by rfl

/-- Polar radius `r(T) = √(2 T² + 4 T + 5)` of `benchmarkErmakovCurve`. -/
def benchmarkPolarRadius (T : ℝ) : ℝ := Real.sqrt (2 * T ^ 2 + 4 * T + 5)
/-- Unapplied definitional unfolding of `benchmarkPolarRadius`. -/
theorem benchmarkPolarRadius_def :
    benchmarkPolarRadius = fun T : ℝ ↦ Real.sqrt (2 * T ^ 2 + 4 * T + 5) := by rfl
@[simp, grind =] theorem benchmarkPolarRadius_apply (T : ℝ) :
    benchmarkPolarRadius T = Real.sqrt (2 * T ^ 2 + 4 * T + 5) := by rfl

/-- Polar angle `θ(T) = arctan (√(T² + 1) / (T + 2))` of `benchmarkErmakovCurve`. -/
def benchmarkPolarAngle (T : ℝ) : ℝ := Real.arctan (Real.sqrt (T ^ 2 + 1) / (T + 2))
/-- Unapplied definitional unfolding of `benchmarkPolarAngle`. -/
theorem benchmarkPolarAngle_def :
    benchmarkPolarAngle = fun T : ℝ ↦ Real.arctan (Real.sqrt (T ^ 2 + 1) / (T + 2)) := by rfl
@[simp, grind =] theorem benchmarkPolarAngle_apply (T : ℝ) :
    benchmarkPolarAngle T = Real.arctan (Real.sqrt (T ^ 2 + 1) / (T + 2)) := by rfl

/-- Domain inclusions `ermakovPositiveQuadrant ⊆ ermakovOpenDomain` and
`ermakovPositiveQuadrant ⊆ ermakovKillingDomain 1 0`. -/
theorem ermakovPositiveQuadrant_subset_domains :
    ermakovPositiveQuadrant ⊆ ermakovOpenDomain ∧
      ermakovPositiveQuadrant ⊆ ermakovKillingDomain 1 0 := by
  refine ⟨fun q hq ↦ mem_ermakovOpenDomain.mpr (mem_ermakovPositiveQuadrant.mp hq).1.ne',
    fun q hq ↦ ?_⟩
  rw [mem_ermakovKillingDomain_iff]; linarith [(mem_ermakovPositiveQuadrant.mp hq).2]

/-- Away from `X = 0`, `ermakovPotential benchmarkErmakovProfile` equals
`ermakovKillingPotentialV1 (1 / 2) 1 0`. -/
theorem ermakovPotential_benchmarkErmakovProfile {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0) :
    ermakovPotential benchmarkErmakovProfile q = ermakovKillingPotentialV1 (1 / 2) 1 0 q := by
  have hprof : benchmarkErmakovProfile = ermakovKillingProfile (1 / 2) 1 0 := by
    ext u; rw [benchmarkErmakovProfile_apply, ermakovKillingProfile_apply]; ring
  rw [hprof, ermakovPotential_ermakovKillingProfile hq]

private lemma rad_arg_pos (T : ℝ) : 0 < 2 * T ^ 2 + 4 * T + 5 := by
  rw [show 2 * T ^ 2 + 4 * T + 5 = 2 * (T + 1) ^ 2 + 3 by ring]; positivity

private lemma hasDerivAt_sqrt_sq_add_one (T : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) (T / Real.sqrt (T ^ 2 + 1)) T := by
  have hy_pos : 0 < T ^ 2 + 1 := by positivity
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * T) T := by
    simpa using ((hasDerivAt_id' T).pow 2).add_const 1
  exact (hp.sqrt hy_pos.ne').congr_deriv (by field_simp [(Real.sqrt_pos.mpr hy_pos).ne'])

private lemma hasDerivAt_benchmarkErmakovCurve (T : ℝ) :
    HasDerivAt benchmarkErmakovCurve !₂[1, T / Real.sqrt (T ^ 2 + 1)] T := by
  have hq_eq : benchmarkErmakovCurve = fun s ↦
      (s + 2) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sqrt (s ^ 2 + 1) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [benchmarkErmakovCurve_apply]
  rw [hq_eq]
  exact (((((hasDerivAt_id' T).add_const 2).smul_const _).add
    ((hasDerivAt_sqrt_sq_add_one T).smul_const _)).congr_deriv
    (by ext i; fin_cases i <;> simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_benchmarkPolarAngle {T : ℝ} (hT : -1 < T) :
    HasDerivAt benchmarkPolarAngle
      ((2 * T - 1) / (Real.sqrt (T ^ 2 + 1) * (2 * T ^ 2 + 4 * T + 5))) T := by
  have hx_pos : 0 < T + 2 := by linarith
  have hy_pos : 0 < T ^ 2 + 1 := by positivity
  have hq := (hasDerivAt_sqrt_sq_add_one T).div ((hasDerivAt_id' T).add_const 2) hx_pos.ne'
  have hden_eq : 1 + (Real.sqrt (T ^ 2 + 1) / (T + 2)) ^ 2 =
      (2 * T ^ 2 + 4 * T + 5) / (T + 2) ^ 2 := by
    field_simp [hx_pos.ne']; nlinarith [Real.sq_sqrt hy_pos.le]
  rw [benchmarkPolarAngle_def]
  refine ((Real.hasDerivAt_arctan (Real.sqrt (T ^ 2 + 1) / (T + 2))).comp T hq).congr_deriv ?_
  rw [hden_eq]; field_simp [hx_pos.ne', (Real.sqrt_pos.mpr hy_pos).ne', (rad_arg_pos T).ne']
  rw [Real.sq_sqrt hy_pos.le]; ring

private lemma benchmark_polar_representation {T : ℝ} (hT : -1 < T) :
    benchmarkErmakovCurve T =
      planarPolarPoint (benchmarkPolarRadius T) (benchmarkPolarAngle T) := by
  have hx_pos : 0 < T + 2 := by linarith
  have hy_pos : 0 < T ^ 2 + 1 := by positivity
  have hr2_pos := rad_arg_pos T
  set u := Real.sqrt (T ^ 2 + 1) / (T + 2)
  have hu2 : 1 + u ^ 2 = (2 * T ^ 2 + 4 * T + 5) / (T + 2) ^ 2 := by
    dsimp [u]; field_simp [hx_pos.ne']; nlinarith [Real.sq_sqrt hy_pos.le]
  have hsqrt_u : Real.sqrt (1 + u ^ 2) = benchmarkPolarRadius T / (T + 2) := by
    rw [hu2, Real.sqrt_div hr2_pos.le, Real.sqrt_sq hx_pos.le, benchmarkPolarRadius_apply]
  have hr_ne := (Real.sqrt_pos.mpr hr2_pos).ne'
  rw [benchmarkErmakovCurve_apply, planarPolarPoint_apply, benchmarkPolarAngle_apply]
  change !₂[T + 2, Real.sqrt (T ^ 2 + 1)] =
    !₂[benchmarkPolarRadius T * Real.cos (Real.arctan u),
      benchmarkPolarRadius T * Real.sin (Real.arctan u)]
  rw [Real.cos_arctan, Real.sin_arctan, hsqrt_u]
  apply ext_plane
  · simp only [Matrix.cons_val_zero]; field_simp [hx_pos.ne', hr_ne]
  · simp only [Matrix.cons_val_one]; dsimp [u]; field_simp [hx_pos.ne', hr_ne]

/-- `benchmarkErmakovCurve` maps `Ioi (-1)` into `ermakovPositiveQuadrant` and solves
`IsAutonomousConservativeSolOn` for `ermakovPotential benchmarkErmakovProfile`. -/
theorem isAutonomousConservativeSolOn_benchmarkErmakovCurve :
    Set.MapsTo benchmarkErmakovCurve (Ioi (-1 : ℝ)) ermakovPositiveQuadrant ∧
      IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ermakovPotential benchmarkErmakovProfile) ermakovPositiveQuadrant
        benchmarkErmakovCurve (Ioi (-1 : ℝ)) := by
  have hmaps : Set.MapsTo benchmarkErmakovCurve (Ioi (-1 : ℝ)) ermakovPositiveQuadrant := by
    intro T hT; rw [mem_ermakovPositiveQuadrant, benchmarkErmakovCurve_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith [mem_Ioi.mp hT], Real.sqrt_pos.mpr (by positivity)⟩
  refine ⟨hmaps, ?_⟩
  rw [isAutonomousConservativeSolOn_model_space_iff isOpen_Ioi]
  have hq_eq : benchmarkErmakovCurve = fun s ↦
      (s + 2) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sqrt (s ^ 2 + 1) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [benchmarkErmakovCurve_apply]
  have hsmooth : ContDiff ℝ ∞ benchmarkErmakovCurve := by
    rw [hq_eq]
    exact (((contDiff_id.add contDiff_const).smul contDiff_const).add
      (((contDiff_id.pow 2 |>.add contDiff_const).sqrt fun s ↦ by positivity).smul contDiff_const))
  refine ⟨(hsmooth.of_le (by simp)).contDiffOn, hmaps, fun T hT ↦ ?_⟩
  have hy_pos : 0 < T ^ 2 + 1 := by positivity
  have hys_ne := (Real.sqrt_pos.mpr hy_pos).ne'
  have hddy : HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + 1))
      (1 / Real.sqrt (T ^ 2 + 1) ^ 3) T :=
    ((hasDerivAt_id' T).div (hasDerivAt_sqrt_sq_add_one T) hys_ne).congr_deriv
      (by field_simp [hys_ne]; linarith [Real.sq_sqrt hy_pos.le])
  have hddq : deriv (deriv benchmarkErmakovCurve) T = !₂[0, 1 / Real.sqrt (T ^ 2 + 1) ^ 3] := by
    rw [show deriv benchmarkErmakovCurve = fun s ↦
        (1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
          (s / Real.sqrt (s ^ 2 + 1)) • EuclideanSpace.single 1 (1 : ℝ) by
      ext s i; rw [(hasDerivAt_benchmarkErmakovCurve s).deriv]; fin_cases i <;> simp]
    exact (((hasDerivAt_const T (1 : ℝ)).smul_const _).add
      (hddy.smul_const _)).deriv.trans (by ext i; fin_cases i <;> simp)
  have hev : ermakovPotential benchmarkErmakovProfile =ᶠ[𝓝 (benchmarkErmakovCurve T)]
      ermakovKillingPotentialV1 (1 / 2) 1 0 := by
    filter_upwards [isOpen_ermakovPositiveQuadrant.mem_nhds (hmaps hT)] with p hp using
      ermakovPotential_benchmarkErmakovProfile
        (mem_ermakovOpenDomain.mp (ermakovPositiveQuadrant_subset_domains.1 hp))
  rw [hddq, hev.gradient_eq,
    gradient_ermakovKillingPotentialV1 (ermakovPositiveQuadrant_subset_domains.2 (hmaps hT))]
  apply ext_plane; · simp [benchmarkErmakovCurve_apply]
  · simp [benchmarkErmakovCurve_apply]; ring

/-- Joint non-vacuity verification on `Ioi (-1)` for the nonlinear Pinney–Ermakov trajectory
`benchmarkErmakovCurve`, verifying simultaneous satisfiability of `IsAutonomousConservativeSolOn`,
the polar radial law, superintegrable submersivity of `ermakovTripleFI`, and both signed branches
(`σ = -1` on `Ioo (-1) (1 / 2)` and `σ = 1` on `Ioi (1 / 2)`) of the polar angular quadrature. -/
theorem benchmark_joint_nonvacuity :
    let N₀ := benchmarkErmakovProfile
    let q := benchmarkErmakovCurve
    let r := benchmarkPolarRadius
    let θ := benchmarkPolarAngle
    (Set.MapsTo q (Ioi (-1 : ℝ)) ermakovPositiveQuadrant ∧
      IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ermakovPotential N₀) ermakovPositiveQuadrant q (Ioi (-1 : ℝ))) ∧
    (∀ T ∈ Ioi (-1 : ℝ),
      q T = planarPolarPoint (r T) (θ T) ∧ 0 < r T ∧ 0 < Real.cos (θ T)) ∧
    (ermakovHamiltonian N₀ (q 0) (deriv q 0) = 1 ∧
      ermakovI0 N₀ (q 0) (deriv q 0) = 3 ∧
      ermakovI2 N₀ 0 (q 0) (deriv q 0) = -2 ∧
      ermakovI3 N₀ 0 (q 0) (deriv q 0) = 5 / 2 ∧
      ermakovI21 1 0 (deriv q 0) = 1 ∧
      ermakovI31 1 0 0 (q 0) (deriv q 0) = 2 ∧
      Function.Surjective (fderiv ℝ (ermakovTripleFI N₀ 0) (q 0, deriv q 0)) ∧
      ∀ T ∈ Ioi (-1 : ℝ), r T ^ 2 = ermakovPolarRadiusSq 1 3 (-2) T) ∧
    (∀ T ∈ Ioo (-1 : ℝ) (1 / 2), deriv θ T < 0) ∧
    (∀ T₁ ∈ Ioo (-1 : ℝ) (1 / 2), ∀ T₂ ∈ Ioo (-1 : ℝ) (1 / 2),
      (∫ ϑ in θ T₁..θ T₂, 1 / Real.sqrt (3 - ermakovAngularProfile N₀ ϑ)) =
        -(ermakovArctanPhase 1 3 (-2) T₂ - ermakovArctanPhase 1 3 (-2) T₁)) ∧
    (∀ T ∈ Ioi (1 / 2 : ℝ), 0 < deriv θ T) ∧
    (∀ T₁ ∈ Ioi (1 / 2 : ℝ), ∀ T₂ ∈ Ioi (1 / 2 : ℝ),
      (∫ ϑ in θ T₁..θ T₂, 1 / Real.sqrt (3 - ermakovAngularProfile N₀ ϑ)) =
        ermakovArctanPhase 1 3 (-2) T₂ - ermakovArctanPhase 1 3 (-2) T₁) := by
  intro N₀ q r θ
  have hsol := isAutonomousConservativeSolOn_benchmarkErmakovCurve
  have hdq0 : deriv q 0 = !₂[1, 0] := by simpa [q] using (hasDerivAt_benchmarkErmakovCurve 0).deriv
  have hq0_val : q 0 = !₂[2, 1] := by simp [q]
  have hH0 : ermakovHamiltonian N₀ (q 0) (deriv q 0) = 1 := by
    rw [hq0_val, hdq0, ermakovHamiltonian_apply, norm_sq_euclideanPlane, ermakovPotential_apply]
    dsimp [N₀]; rw [benchmarkErmakovProfile_apply]; norm_num
  have hI0 : ermakovI0 N₀ (q 0) (deriv q 0) = 3 := by
    rw [hq0_val, hdq0, ermakovI0_apply, planarAngularMomentum_apply]
    dsimp [N₀]; rw [benchmarkErmakovProfile_apply]; norm_num
  have hI2 : ermakovI2 N₀ 0 (q 0) (deriv q 0) = -2 := by
    rw [ermakovI2_apply, hH0, hq0_val, hdq0, inner_euclideanPlane]; norm_num
  have hI3 : ermakovI3 N₀ 0 (q 0) (deriv q 0) = 5 / 2 := by
    rw [ermakovI3_apply, hH0, hq0_val, hdq0, inner_euclideanPlane, norm_sq_euclideanPlane]; norm_num
  have hI21 : ermakovI21 1 0 (deriv q 0) = 1 := by rw [hdq0, ermakovI21_apply]; norm_num
  have hI31 : ermakovI31 1 0 0 (q 0) (deriv q 0) = 2 := by
    rw [hq0_val, hdq0, ermakovI31_apply]; norm_num
  have hN_diff : ∀ u : ℝ, u ≠ 0 → DifferentiableAt ℝ N₀ u := fun u hu ↦ by
    dsimp [N₀]; rw [benchmarkErmakovProfile_def]
    exact ((differentiableAt_id.pow 2).const_mul 2).inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu))
  have hN_dom : ∀ y ∈ ermakovPositiveQuadrant, DifferentiableAt ℝ N₀ (y 1 / y 0) :=
    fun y hy ↦ hN_diff _ (div_ne_zero (mem_ermakovPositiveQuadrant.mp hy).2.ne'
      (mem_ermakovPositiveQuadrant.mp hy).1.ne')
  have hsurj : Function.Surjective (fderiv ℝ (ermakovTripleFI N₀ 0) (q 0, deriv q 0)) :=
    surjective_fderiv_ermakovTripleFI 0 (by rw [hq0_val]; norm_num)
      (hN_diff _ (by rw [hq0_val]; norm_num)) (by linarith)
      (by rw [hq0_val, hdq0, planarAngularMomentum_apply]; norm_num)
  have h0_Ioi : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  have hrad_law : ∀ T ∈ Ioi (-1 : ℝ), r T ^ 2 = ermakovPolarRadiusSq 1 3 (-2) T := fun T hT ↦ by
    have h := polar_radius_sq_along_conservativeSolOn ermakovPositiveQuadrant_subset_domains.1
      isOpen_Ioi isPreconnected_Ioi hN_dom hsol.2 (fun s hs ↦ benchmark_polar_representation hs)
      hT h0_Ioi (by linarith)
    rwa [hH0, hI0, hI2] at h
  obtain ⟨hq0_fn, hq_diff, hdq_diff, hode⟩ :=
    c2_traj_pointwise ermakovPositiveQuadrant_subset_domains.1 isOpen_Ioi hsol.2
  have hr_diff : ∀ s : ℝ, DifferentiableAt ℝ r s := fun s ↦ by
    dsimp [r]; rw [benchmarkPolarRadius_def]
    exact (((differentiableAt_id.pow 2).const_mul 2).add (differentiableAt_id.const_mul 4)
      |>.add (differentiableAt_const 5)).sqrt (rad_arg_pos s).ne'
  have hdθ_cont : ContinuousOn (deriv θ) (Ioi (-1 : ℝ)) :=
    ContinuousOn.congr (f := fun s ↦
      (2 * s - 1) / (Real.sqrt (s ^ 2 + 1) * (2 * s ^ 2 + 4 * s + 5)))
      (((continuous_const.mul continuous_id).sub continuous_const).continuousOn.div
        (((continuous_id.pow 2 |>.add continuous_const).sqrt).mul
          (((continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id))
            |>.add continuous_const)).continuousOn fun s _ ↦
          mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (rad_arg_pos s).ne')
      fun s hs ↦ (hasDerivAt_benchmarkPolarAngle hs).deriv
  have hprof_lt : ∀ s ∈ Ioi (-1 : ℝ), s ≠ 1 / 2 → ermakovAngularProfile N₀ (θ s) < 3 := by
    intro s hs hs_ne
    have hx_pos : 0 < s + 2 := by linarith [mem_Ioi.mp hs]
    have hy_pos : 0 < s ^ 2 + 1 := by positivity
    have hsub : 3 - ermakovAngularProfile N₀ (θ s) = (2 * s - 1) ^ 2 / (2 * (s ^ 2 + 1)) := by
      rw [ermakovAngularProfile_apply, show Real.tan (θ s) = Real.sqrt (s ^ 2 + 1) / (s + 2) from
        Real.tan_arctan _]; dsimp [N₀]; rw [benchmarkErmakovProfile_apply]
      field_simp [hx_pos.ne', (Real.sqrt_pos.mpr hy_pos).ne', hy_pos.ne']
      rw [Real.sq_sqrt hy_pos.le]; ring
    have h2s : 2 * s - 1 ≠ 0 := fun h0 ↦ hs_ne (by linarith)
    linarith [show 0 < 3 - ermakovAngularProfile N₀ (θ s) by
      rw [hsub]; exact div_pos (sq_pos_of_ne_zero h2s) (by positivity)]
  have hdθ_neg : ∀ T ∈ Ioo (-1 : ℝ) (1 / 2), deriv θ T < 0 := fun T hT ↦ by
    rw [(hasDerivAt_benchmarkPolarAngle hT.1).deriv]
    exact div_neg_of_neg_of_pos (by linarith [hT.2])
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (rad_arg_pos T))
  have hdθ_pos : ∀ T ∈ Ioi (1 / 2 : ℝ), 0 < deriv θ T := fun T hT ↦ by
    rw [(hasDerivAt_benchmarkPolarAngle (by linarith [mem_Ioi.mp hT])).deriv]
    exact div_pos (by linarith [mem_Ioi.mp hT])
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (rad_arg_pos T))
  have hquad_branch : ∀ {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Ioi (-1 : ℝ)) {T₀ : ℝ}
      (hT₀ : T₀ ∈ J) (hne : ∀ s ∈ J, s ≠ 1 / 2) {σ : ℝ}
      (hσ : σ = 1 ∧ (∀ s ∈ J, 0 ≤ deriv θ s) ∨ σ = -1 ∧ (∀ s ∈ J, deriv θ s ≤ 0))
      {T₁ T₂ : ℝ}, T₁ ∈ J → T₂ ∈ J →
      (∫ ϑ in θ T₁..θ T₂, 1 / Real.sqrt (3 - ermakovAngularProfile N₀ ϑ)) =
        σ * (ermakovArctanPhase 1 3 (-2) T₂ - ermakovArctanPhase 1 3 (-2) T₁) := by
    intro J hJ hsub T₀ hT₀ hne σ hσ T₁ T₂ hT₁ hT₂
    have hN_J : ∀ s ∈ Ioi (-1 : ℝ), DifferentiableAt ℝ N₀ (q s 1 / q s 0) :=
      fun s hs ↦ hN_dom _ (hsol.1 hs)
    have hHT₀ := (ermakovHamiltonian_eq_on_ordConnected isPreconnected_Ioi.ordConnected hq0_fn
      hq_diff hdq_diff hN_J hode (hsub hT₀) h0_Ioi).trans hH0
    have hI0T₀ := (ermakovI0_eq_on_ordConnected isPreconnected_Ioi.ordConnected hq0_fn
      hq_diff hdq_diff hN_J hode (hsub hT₀) h0_Ioi).trans hI0
    have hI2T₀ := (ermakovI2_eq_on_ordConnected isPreconnected_Ioi.ordConnected hq0_fn
      hq_diff hdq_diff hN_J hode (hsub hT₀) h0_Ioi).trans hI2
    have hres := polar_quadrature_of_sign (N := N₀) (r := r) (θ := θ) (q := q) hJ
      (fun s _ ↦ Real.sqrt_pos.mpr (rad_arg_pos s)) (fun s _ ↦ (Real.cos_arctan_pos _).ne')
      (fun s _ ↦ hr_diff s) (fun s hs ↦ (hasDerivAt_benchmarkPolarAngle (hsub hs)).differentiableAt)
      (hdθ_cont.mono hsub) (fun s hs ↦ hq_diff s (hsub hs)) (fun s hs ↦ hdq_diff s (hsub hs))
      (fun s hs ↦ by
        dsimp [θ]; rw [benchmarkPolarAngle_apply, Real.tan_arctan]
        exact hN_diff _ (div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
          (by linarith [mem_Ioi.mp (hsub hs)])))
      (fun s hs ↦ hode s (hsub hs)) (fun s hs ↦ benchmark_polar_representation (hsub hs))
      hT₀ (by rw [hI0T₀]; norm_num)
      (fun s hs ↦ by rw [hI0T₀]; exact hprof_lt s (hsub hs) (hne s hs)) hσ hT₁ hT₂
    dsimp only at hres; rw [hHT₀, hI0T₀, hI2T₀] at hres; exact hres.1.trans hres.2
  exact ⟨hsol, fun T hT ↦ ⟨benchmark_polar_representation hT,
      Real.sqrt_pos.mpr (rad_arg_pos T), Real.cos_arctan_pos _⟩,
    ⟨hH0, hI0, hI2, hI3, hI21, hI31, hsurj, hrad_law⟩,
    hdθ_neg,
    fun T₁ hT₁ T₂ hT₂ ↦ by
      simpa only [neg_one_mul] using hquad_branch isPreconnected_Ioo.ordConnected
        (fun _ hs ↦ hs.1) (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) (1 / 2))
        (fun _ hs ↦ ne_of_lt hs.2) (Or.inr ⟨rfl, fun s hs ↦ (hdθ_neg s hs).le⟩) hT₁ hT₂,
    hdθ_pos,
    fun T₁ hT₁ T₂ hT₂ ↦ by
      simpa only [one_mul] using hquad_branch isPreconnected_Ioi.ordConnected
        (fun _ hs ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hs]))
        (by norm_num : (1 : ℝ) ∈ Ioi (1 / 2 : ℝ)) (fun _ hs ↦ ne_of_gt hs)
        (Or.inl ⟨rfl, fun s hs ↦ (hdθ_pos s hs).le⟩) hT₁ hT₂⟩

end

end Papers.arxiv_2109_06276
