module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jose F. Cariñena, Manuel F. Rañada, Mariano Santander, "Superintegrability on the
   3-dimensional spaces with curvature. Oscillator-related and Kepler-related systems on the Sphere
   $S^3$ and on the Hyperbolic space $H^3$", arXiv:2109.03716,
   https://arxiv.org/abs/2109.03716. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_03716.KillingFields
public import Papers.arxiv_2109_03716.NoetherMomenta
public import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Geodesic kinetic Lagrangian, Noether theorem for Killing fields, and geodesic spray

Lagrangian formalism for free geodesic motion on constant-curvature 3-spaces `(S³_κ, E³, H³_κ)` and
its Legendre bridge to the Hamiltonian formalism: the kinetic Lagrangian `geodesicLagrangian`,
Noether's theorem for arbitrary Killing vector fields and its six specializations, the six
velocity-phase Noether momenta `velMomP1`..`velMomPJ3` with their `TauCeti.noetherCharge` and
Legendre-pullback identifications, the geodesic spray `geodesicSpray` and its equivalence with the
Euler–Lagrange equations via `TauCeti.eulerLagrange_kineticLagrangian_iff`, and conservation of all
six Noether momenta along `geodesicSpray`.

## Main declarations

* `Papers.arxiv_2109_03716.geodesicLagrangian`, `geodesicLagrangian_eq`,
  `tendsto_geodesicLagrangian_zero`, `contDiff_geodesicLagrangian`,
  `differentiableAt_geodesicLagrangian`.
* `lagrangianVariation_geodesicLagrangian_of_killing`, `hasDerivAt_noetherCharge_of_killing`,
  `noetherCharge_eq_of_killing_of_eulerLagrange`, and
  `lagrangianVariation_geodesicLagrangian_killingX1`..`killingY3`.
* `velMomP1`..`velMomPJ3`, `velMomP1_eq_noetherCharge`..`velMomPJ3_eq_noetherCharge`,
  `linearLegendreMap_geodesicLagrangian_apply`, `legendreToPhase_eq_linearLegendreMap`,
  `geodesicHamiltonian_legendreToPhase`, and
  `noetherP1_legendreToPhase`..`angMomJ3_legendreToPhase`.
* `geodesicForceR`..`geodesicSpray`, `neg_christoffelSecondKind_spaceFormMetric`,
  `eulerLagrange_geodesicLagrangian_iff_geodesicSpray`,
  `fderiv_velMomP1_geodesicSpray`..`fderiv_velMomPJ3_geodesicSpray`, and
  `hasDerivAt_velMomP1_of_geodesicSpray`..`hasDerivAt_velMomPJ3_of_geodesicSpray`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 2.1 (geodesic kinetic Lagrangian, Noether Theorem for Killing
  vector fields, velocity-phase Noether momenta, geodesic spray, and conservation Property) and
  Section 2.2 (Legendre transformation to `geodesicHamiltonian` and phase-space Noether momenta).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open ContinuousLinearMap Filter Function Real Set TauCeti
open scoped ContDiff InnerProductSpace Topology

private theorem curvCos_sq (κ r : ℝ) :
    curvatureCosine κ r ^ 2 = 1 - κ * curvatureSine κ r ^ 2 := by
  linarith [curvatureCosine_sq_add_mul_curvatureSine_sq κ r]
private theorem div_curvTan_eq (a κ r : ℝ) :
    a / curvatureTangent κ r = a * (curvatureCosine κ r / curvatureSine κ r) := by
  rw [div_eq_mul_inv, inv_curvatureTangent_eq_curvatureCotangent, curvatureCotangent_def]
private theorem div_tan_eq (a θ : ℝ) : a / tan θ = a * (cos θ / sin θ) := by
  rw [div_eq_mul_inv, tan_eq_sin_div_cos, inv_div]

/-! ### 1. Geodesic kinetic Lagrangian `T_g(κ)` -/

/-- Geodesic kinetic Lagrangian `T_g(κ) = (1 / 2) * (v_r² + Sin_κ(r)² v_θ² + Sin_κ(r)² sin²θ v_φ²)`
on velocity phase space `PhaseSpace = ConfigSpace × ConfigSpace` with `(q, v)` coordinates
`(r, θ, φ, v_r, v_θ, v_φ)`. -/
def geodesicLagrangian (κ : ℝ) : PhaseSpace → ℝ :=
  kineticLagrangian (spaceFormMetric κ)
theorem geodesicLagrangian_def (κ : ℝ) (z : PhaseSpace) :
    geodesicLagrangian κ z = kineticLagrangian (spaceFormMetric κ) z := by rfl
theorem geodesicLagrangian_eq (κ : ℝ) (z : PhaseSpace) :
    geodesicLagrangian κ z = (1 / 2 : ℝ) * (prCoord z ^ 2 +
      curvatureSine κ (rCoord z) ^ 2 * pthetaCoord z ^ 2 +
      curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z ^ 2) := by
  rw [geodesicLagrangian_def, kineticLagrangian_apply, spaceFormMetric_apply,
    rCoord_def, thetaCoord_def, prCoord_def, pthetaCoord_def, pphiCoord_def]; ring
theorem geodesicLagrangian_one (z : PhaseSpace) :
    geodesicLagrangian 1 z = (1 / 2 : ℝ) * (prCoord z ^ 2 +
      sin (rCoord z) ^ 2 * pthetaCoord z ^ 2 +
      sin (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z ^ 2) := by
  rw [geodesicLagrangian_eq, curvatureSine_of_pos one_pos]; simp
theorem geodesicLagrangian_zero (z : PhaseSpace) :
    geodesicLagrangian 0 z = (1 / 2 : ℝ) * (prCoord z ^ 2 +
      rCoord z ^ 2 * pthetaCoord z ^ 2 +
      rCoord z ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z ^ 2) := by
  simp [geodesicLagrangian_eq]
theorem geodesicLagrangian_neg_one (z : PhaseSpace) :
    geodesicLagrangian (-1) z = (1 / 2 : ℝ) * (prCoord z ^ 2 +
      sinh (rCoord z) ^ 2 * pthetaCoord z ^ 2 +
      sinh (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z ^ 2) := by
  rw [geodesicLagrangian_eq, curvatureSine_of_neg (by norm_num : (-1 : ℝ) < 0)]; simp

/-- Euclidean `κ → 0` limit `lim_{κ → 0} T_g(κ)(z) = T_g(0)(z)`. -/
theorem tendsto_geodesicLagrangian_zero (z : PhaseSpace) :
    Tendsto (fun κ ↦ geodesicLagrangian κ z) (𝓝 0) (𝓝 (geodesicLagrangian 0 z)) := by
  simp_rw [geodesicLagrangian_eq]
  have hs : Tendsto (fun κ ↦ curvatureSine κ (rCoord z) ^ 2) (𝓝 0)
      (𝓝 (curvatureSine 0 (rCoord z) ^ 2)) := by
    simpa using (tendsto_curvatureSine_zero (rCoord z)).pow 2
  exact ((tendsto_const_nhds.add (hs.mul_const _)).add
    ((hs.mul_const _).mul_const _)).const_mul (1 / 2 : ℝ)

theorem contDiff_geodesicLagrangian (κ : ℝ) : ContDiff ℝ ∞ (geodesicLagrangian κ) := by
  rw [funext (geodesicLagrangian_eq κ)]
  have hs : ContDiff ℝ ∞ (fun z ↦ curvatureSine κ (rCoord z) ^ 2) :=
    ((contDiff_curvatureSine κ).comp contDiff_rCoord).pow 2
  have hθ : ContDiff ℝ ∞ (fun z ↦ sin (thetaCoord z) ^ 2) :=
    (Real.contDiff_sin.comp contDiff_thetaCoord).pow 2
  exact contDiff_const.mul (((contDiff_prCoord.pow 2).add (hs.mul (contDiff_pthetaCoord.pow 2))).add
    ((hs.mul hθ).mul (contDiff_pphiCoord.pow 2)))

theorem differentiableAt_geodesicLagrangian (κ : ℝ) (z : PhaseSpace) :
    DifferentiableAt ℝ (geodesicLagrangian κ) z :=
  (differentiableAt_spaceFormMetric κ z.1).kineticLagrangian

/-- Fiberwise derivative `∂_v T_g(κ)(q, v) = g_q(v, ·)` representing the Lagrangian 1-form `θ_L`. -/
theorem fderiv_geodesicLagrangian_snd (κ : ℝ) (q v : ConfigSpace) :
    fderiv ℝ (fun u ↦ geodesicLagrangian κ (q, u)) v = spaceFormMetric κ q v :=
  fderiv_kineticLagrangian_snd (isSymm_spaceFormMetric κ q) v

/-! ### 2. General Noether theorem for Killing vector fields and six Killing symmetries -/

/-- Tangent-lift invariance `V^t(T_g(κ)) = 0` for any differentiable vector field `V` satisfying
the Killing equation at `z.1`. -/
theorem lagrangianVariation_geodesicLagrangian_of_killing {κ : ℝ} (t : ℝ) {z : PhaseSpace}
    {V : ConfigSpace → ConfigSpace} (hV : DifferentiableAt ℝ V z.1)
    (hk : fderiv ℝ (fun y ↦ spaceFormMetric κ y z.2 z.2) z.1 (V z.1) +
      spaceFormMetric κ z.1 (fderiv ℝ V z.1 z.2) z.2 +
      spaceFormMetric κ z.1 z.2 (fderiv ℝ V z.1 z.2) = 0) :
    lagrangianVariation (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ V p.2) t z = 0 := by
  rw [lagrangianVariation_eq_add (L := fun _ : ℝ ↦ geodesicLagrangian κ)
    (differentiableAt_geodesicLagrangian κ z)]
  have hVc : HasFDerivAt (fun p : ℝ × ConfigSpace ↦ V p.2)
      ((fderiv ℝ V z.1).comp (ContinuousLinearMap.snd ℝ ℝ ConfigSpace)) (t, z.1) :=
    hV.hasFDerivAt.comp (t, z.1) hasFDerivAt_snd
  have h1 : fderiv ℝ (fun y ↦ geodesicLagrangian κ (y, z.2)) z.1 (V z.1) =
      fderiv ℝ (fun y ↦ spaceFormMetric κ y z.2 z.2) z.1 (V z.1) / 2 := by
    have hclm := ((differentiableAt_spaceFormMetric κ z.1).hasFDerivAt.clm_apply
      (hasFDerivAt_const z.2 z.1)).clm_apply (hasFDerivAt_const z.2 z.1)
    change fderiv ℝ (fun y ↦ kineticLagrangian (spaceFormMetric κ) (y, z.2)) z.1 (V z.1) = _
    rw [fderiv_kineticLagrangian_fst (differentiableAt_spaceFormMetric κ z.1) z.2 (V z.1),
      hclm.fderiv]
    simp
  have h2 : fderiv ℝ (fun u ↦ geodesicLagrangian κ (z.1, u)) z.2
      (fderiv ℝ (fun p : ℝ × ConfigSpace ↦ V p.2) (t, z.1) (1, z.2)) =
      spaceFormMetric κ z.1 z.2 (fderiv ℝ V z.1 z.2) := by
    rw [hVc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      fderiv_geodesicLagrangian_snd]
  have hsym := (isSymm_spaceFormMetric κ z.1).eq (fderiv ℝ V z.1 z.2) z.2
  simp only [ContinuousLinearMap.toBilinForm_apply] at hsym
  rw [h1, h2]; linarith [hk, hsym]

/-- Pointwise Noether Theorem for Killing vector fields: any vector field `V` differentiable at
`q t` and satisfying the Killing equation there is an exact symmetry of `geodesicLagrangian κ`, so
its Noether charge has time derivative zero along any geodesic Euler–Lagrange solution. -/
theorem hasDerivAt_noetherCharge_of_killing {κ : ℝ} {V : ConfigSpace → ConfigSpace}
    {q v : ℝ → ConfigSpace} {t : ℝ} (hq : HasDerivAt q (v t) t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ geodesicLagrangian κ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ geodesicLagrangian κ (y, v t)) (q t)) t)
    (hV : DifferentiableAt ℝ V (q t))
    (hk : fderiv ℝ (fun y ↦ spaceFormMetric κ y (v t) (v t)) (q t) (V (q t)) +
      spaceFormMetric κ (q t) (fderiv ℝ V (q t) (v t)) (v t) +
      spaceFormMetric κ (q t) (v t) (fderiv ℝ V (q t) (v t)) = 0) :
    HasDerivAt (fun s ↦ noetherCharge (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ V p.2) 0 s (q s, v s)) 0 t :=
  hasDerivAt_noetherCharge hq hEL (differentiableAt_geodesicLagrangian κ (q t, v t))
    (hV.comp (t, q t) differentiableAt_snd) (differentiableAt_const (0 : ℝ))
    (by simpa using lagrangianVariation_geodesicLagrangian_of_killing t hV hk)

/-- Interval Noether Theorem for Killing vector fields: every Killing vector field of
`spaceFormMetric κ` along an Euler–Lagrange geodesic on an open preconnected time set `s` determines
a constant of the geodesic motion on `s`. -/
theorem noetherCharge_eq_of_killing_of_eulerLagrange {κ : ℝ} {V : ConfigSpace → ConfigSpace}
    {q v : ℝ → ConfigSpace} {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ geodesicLagrangian κ (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ geodesicLagrangian κ (y, v t)) (q t)) t)
    (hV : ∀ t ∈ s, DifferentiableAt ℝ V (q t))
    (hk : ∀ t ∈ s, fderiv ℝ (fun y ↦ spaceFormMetric κ y (v t) (v t)) (q t) (V (q t)) +
      spaceFormMetric κ (q t) (fderiv ℝ V (q t) (v t)) (v t) +
      spaceFormMetric κ (q t) (v t) (fderiv ℝ V (q t) (v t)) = 0)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    noetherCharge (fun _ ↦ geodesicLagrangian κ) (fun p : ℝ × ConfigSpace ↦ V p.2) 0 t₀
        (q t₀, v t₀) =
      noetherCharge (fun _ ↦ geodesicLagrangian κ) (fun p : ℝ × ConfigSpace ↦ V p.2) 0 t₁
        (q t₁, v t₁) :=
  noetherCharge_eq_of_eulerLagrange hs hs' hq hEL
    (fun t _ ↦ differentiableAt_geodesicLagrangian κ (q t, v t))
    (fun t ht ↦ (hV t ht).comp (t, q t) differentiableAt_snd)
    (fun _ _ ↦ differentiableAt_const (0 : ℝ))
    (fun t ht ↦ by
      simpa [Function.comp_def] using
        lagrangianVariation_geodesicLagrangian_of_killing t (hV t ht) (hk t ht)) h₀ h₁

/-- Exact Noether symmetry `X₁^t(T_g(κ)) = 0` of `geodesicLagrangian κ`. -/
theorem lagrangianVariation_geodesicLagrangian_killingX1 {κ : ℝ} (t : ℝ) {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    lagrangianVariation (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingX1 κ p.2) t z = 0 := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [rCoord_def] at hs; rw [thetaCoord_def] at hθ
  exact lagrangianVariation_geodesicLagrangian_of_killing t
    (differentiableAt_killingX1 hs hθ) (killingEq_killingX1 hs hθ z.2 z.2)

/-- Exact Noether symmetry `X₂^t(T_g(κ)) = 0` of `geodesicLagrangian κ`. -/
theorem lagrangianVariation_geodesicLagrangian_killingX2 {κ : ℝ} (t : ℝ) {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    lagrangianVariation (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingX2 κ p.2) t z = 0 := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [rCoord_def] at hs; rw [thetaCoord_def] at hθ
  exact lagrangianVariation_geodesicLagrangian_of_killing t
    (differentiableAt_killingX2 hs hθ) (killingEq_killingX2 hs hθ z.2 z.2)

/-- Exact Noether symmetry `X₃^t(T_g(κ)) = 0` of `geodesicLagrangian κ`. -/
theorem lagrangianVariation_geodesicLagrangian_killingX3 {κ : ℝ} (t : ℝ) {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) :
    lagrangianVariation (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingX3 κ p.2) t z = 0 := by
  rw [rCoord_def] at hs
  exact lagrangianVariation_geodesicLagrangian_of_killing t
    (differentiableAt_killingX3 hs) (killingEq_killingX3 hs z.2 z.2)

/-- Exact Noether symmetry `Y₁^t(T_g(κ)) = 0` of `geodesicLagrangian κ`. -/
theorem lagrangianVariation_geodesicLagrangian_killingY1 (κ t : ℝ) {z : PhaseSpace}
    (hθ : sin (thetaCoord z) ≠ 0) :
    lagrangianVariation (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingY1 p.2) t z = 0 := by
  rw [thetaCoord_def] at hθ
  exact lagrangianVariation_geodesicLagrangian_of_killing t
    (differentiableAt_killingY1 hθ) (killingEq_killingY1 κ hθ z.2 z.2)

/-- Exact Noether symmetry `Y₂^t(T_g(κ)) = 0` of `geodesicLagrangian κ`. -/
theorem lagrangianVariation_geodesicLagrangian_killingY2 (κ t : ℝ) {z : PhaseSpace}
    (hθ : sin (thetaCoord z) ≠ 0) :
    lagrangianVariation (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingY2 p.2) t z = 0 := by
  rw [thetaCoord_def] at hθ
  exact lagrangianVariation_geodesicLagrangian_of_killing t
    (differentiableAt_killingY2 hθ) (killingEq_killingY2 κ hθ z.2 z.2)

/-- Exact Noether symmetry `Y₃^t(T_g(κ)) = 0` of `geodesicLagrangian κ`. -/
theorem lagrangianVariation_geodesicLagrangian_killingY3 (κ t : ℝ) (z : PhaseSpace) :
    lagrangianVariation (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingY3 p.2) t z = 0 :=
  lagrangianVariation_geodesicLagrangian_of_killing t
    (differentiableAt_killingY3 z.1) (killingEq_killingY3 κ z.1 z.2 z.2)

/-! ### 3. Velocity-phase Noether momenta and Legendre pullback bridges -/

/-- First curvature-dependent velocity-phase Noether momentum `P₁ = i(X₁) θ_L`. -/
def velMomP1 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  sin (thetaCoord z) * cos (phiCoord z) * prCoord z +
    curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z) *
      (cos (thetaCoord z) * cos (phiCoord z) * pthetaCoord z -
        sin (thetaCoord z) * sin (phiCoord z) * pphiCoord z)

/-- Second curvature-dependent velocity-phase Noether momentum `P₂ = i(X₂) θ_L`. -/
def velMomP2 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  sin (thetaCoord z) * sin (phiCoord z) * prCoord z +
    curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z) *
      (cos (thetaCoord z) * sin (phiCoord z) * pthetaCoord z +
        sin (thetaCoord z) * cos (phiCoord z) * pphiCoord z)

/-- Third curvature-dependent velocity-phase Noether momentum `P₃ = i(X₃) θ_L`. -/
def velMomP3 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  cos (thetaCoord z) * prCoord z -
    curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z) * sin (thetaCoord z) * pthetaCoord z

/-- First rotational velocity-phase Noether momentum `P_{J1} = i(Y₁) θ_L`. -/
def velMomPJ1 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  -(curvatureSine κ (rCoord z) ^ 2 * (sin (phiCoord z) * pthetaCoord z +
      sin (thetaCoord z) * cos (thetaCoord z) * cos (phiCoord z) * pphiCoord z))

/-- Second rotational velocity-phase Noether momentum `P_{J2} = i(Y₂) θ_L`. -/
def velMomPJ2 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  curvatureSine κ (rCoord z) ^ 2 * (cos (phiCoord z) * pthetaCoord z -
    sin (thetaCoord z) * cos (thetaCoord z) * sin (phiCoord z) * pphiCoord z)

/-- Third rotational velocity-phase Noether momentum `P_{J3} = i(Y₃) θ_L`. -/
def velMomPJ3 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z

theorem velMomP1_def (κ : ℝ) (z : PhaseSpace) :
    velMomP1 κ z = sin (thetaCoord z) * cos (phiCoord z) * prCoord z +
      curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z) *
        (cos (thetaCoord z) * cos (phiCoord z) * pthetaCoord z -
          sin (thetaCoord z) * sin (phiCoord z) * pphiCoord z) := by rfl
theorem velMomP2_def (κ : ℝ) (z : PhaseSpace) :
    velMomP2 κ z = sin (thetaCoord z) * sin (phiCoord z) * prCoord z +
      curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z) *
        (cos (thetaCoord z) * sin (phiCoord z) * pthetaCoord z +
          sin (thetaCoord z) * cos (phiCoord z) * pphiCoord z) := by rfl
theorem velMomP3_def (κ : ℝ) (z : PhaseSpace) :
    velMomP3 κ z = cos (thetaCoord z) * prCoord z -
      curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z) *
        sin (thetaCoord z) * pthetaCoord z := by rfl
theorem velMomPJ1_def (κ : ℝ) (z : PhaseSpace) :
    velMomPJ1 κ z = -(curvatureSine κ (rCoord z) ^ 2 * (sin (phiCoord z) * pthetaCoord z +
      sin (thetaCoord z) * cos (thetaCoord z) * cos (phiCoord z) * pphiCoord z)) := by rfl
theorem velMomPJ2_def (κ : ℝ) (z : PhaseSpace) :
    velMomPJ2 κ z = curvatureSine κ (rCoord z) ^ 2 * (cos (phiCoord z) * pthetaCoord z -
      sin (thetaCoord z) * cos (thetaCoord z) * sin (phiCoord z) * pphiCoord z) := by rfl
theorem velMomPJ3_def (κ : ℝ) (z : PhaseSpace) :
    velMomPJ3 κ z = curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z := by rfl

/-- Pairing `i(V) θ_L = g_q(v, V(q))` of `noetherCharge` for `geodesicLagrangian κ`. -/
theorem noetherCharge_geodesicLagrangian_eq (κ : ℝ) (V : ConfigSpace → ConfigSpace) (t : ℝ)
    (z : PhaseSpace) :
    noetherCharge (fun _ ↦ geodesicLagrangian κ) (fun p : ℝ × ConfigSpace ↦ V p.2) 0 t z =
      spaceFormMetric κ z.1 z.2 (V z.1) := by
  rw [noetherCharge_apply, fderiv_geodesicLagrangian_snd]; simp

theorem velMomP1_eq_noetherCharge {κ : ℝ} (t : ℝ) {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    velMomP1 κ z = noetherCharge (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingX1 κ p.2) 0 t z := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [rCoord_def] at hs; rw [thetaCoord_def] at hθ
  rw [noetherCharge_geodesicLagrangian_eq, velMomP1_def, spaceFormMetric_apply]
  simp only [rCoord_def, thetaCoord_def, phiCoord_def, prCoord_def, pthetaCoord_def, pphiCoord_def,
    killingX1_apply_zero, killingX1_apply_one, killingX1_apply_two, curvatureCotangent_def]
  field_simp; ring
theorem velMomP2_eq_noetherCharge {κ : ℝ} (t : ℝ) {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    velMomP2 κ z = noetherCharge (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingX2 κ p.2) 0 t z := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [rCoord_def] at hs; rw [thetaCoord_def] at hθ
  rw [noetherCharge_geodesicLagrangian_eq, velMomP2_def, spaceFormMetric_apply]
  simp only [rCoord_def, thetaCoord_def, phiCoord_def, prCoord_def, pthetaCoord_def, pphiCoord_def,
    killingX2_apply_zero, killingX2_apply_one, killingX2_apply_two, curvatureCotangent_def]
  field_simp; ring
theorem velMomP3_eq_noetherCharge {κ : ℝ} (t : ℝ) {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) :
    velMomP3 κ z = noetherCharge (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingX3 κ p.2) 0 t z := by
  refine (mul_left_inj' hs).mp ?_
  rw [noetherCharge_geodesicLagrangian_eq, velMomP3_def, spaceFormMetric_apply]
  simp only [rCoord_def, thetaCoord_def, prCoord_def, pthetaCoord_def, killingX3_apply_zero,
    killingX3_apply_one, killingX3_apply_two, curvatureCotangent_def]
  field_simp; ring
theorem velMomPJ1_eq_noetherCharge (κ t : ℝ) {z : PhaseSpace}
    (hθ : sin (thetaCoord z) ≠ 0) :
    velMomPJ1 κ z = noetherCharge (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingY1 p.2) 0 t z := by
  refine (mul_left_inj' hθ).mp ?_
  rw [noetherCharge_geodesicLagrangian_eq, velMomPJ1_def, spaceFormMetric_apply]
  simp only [rCoord_def, thetaCoord_def, phiCoord_def, pthetaCoord_def, pphiCoord_def,
    killingY1_apply_zero, killingY1_apply_one, killingY1_apply_two, div_tan_eq]
  field_simp; ring
theorem velMomPJ2_eq_noetherCharge (κ t : ℝ) {z : PhaseSpace}
    (hθ : sin (thetaCoord z) ≠ 0) :
    velMomPJ2 κ z = noetherCharge (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingY2 p.2) 0 t z := by
  refine (mul_left_inj' hθ).mp ?_
  rw [noetherCharge_geodesicLagrangian_eq, velMomPJ2_def, spaceFormMetric_apply]
  simp only [rCoord_def, thetaCoord_def, phiCoord_def, pthetaCoord_def, pphiCoord_def,
    killingY2_apply_zero, killingY2_apply_one, killingY2_apply_two, div_tan_eq]
  field_simp; ring
theorem velMomPJ3_eq_noetherCharge (κ t : ℝ) (z : PhaseSpace) :
    velMomPJ3 κ z = noetherCharge (fun _ ↦ geodesicLagrangian κ)
      (fun p : ℝ × ConfigSpace ↦ killingY3 p.2) 0 t z := by
  rw [noetherCharge_geodesicLagrangian_eq, velMomPJ3_def, spaceFormMetric_apply]
  simp only [rCoord_def, thetaCoord_def, pphiCoord_def, killingY3_apply_zero, killingY3_apply_one,
    killingY3_apply_two]; ring

/-- Identification of the covector component of `linearLegendreMap (geodesicLagrangian κ)` with the
Euclidean inner product against `(legendreToPhase κ z).2`. -/
theorem linearLegendreMap_geodesicLagrangian_apply (κ : ℝ) (z : PhaseSpace) (w : ConfigSpace) :
    (linearLegendreMap (geodesicLagrangian κ) z).2 w = ⟪(legendreToPhase κ z).2, w⟫_ℝ := by
  have hg : geodesicLagrangian κ = kineticLagrangian (spaceFormMetric κ) :=
    funext (geodesicLagrangian_def κ)
  rw [hg, linearLegendreMap_kineticLagrangian (isSymm_spaceFormMetric κ z.1),
    spaceFormMetric_apply, legendreToPhase_def, mkPhase_def]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, rCoord_def, thetaCoord_def,
    prCoord_def, pthetaCoord_def, pphiCoord_def]; ring

/-- Coordinate Legendre map `legendreToPhase κ` equals `linearLegendreMap (geodesicLagrangian κ)`
under the Riesz identification `InnerProductSpace.toDual ℝ ConfigSpace`. -/
theorem legendreToPhase_eq_linearLegendreMap (κ : ℝ) (z : PhaseSpace) :
    legendreToPhase κ z = (z.1, (InnerProductSpace.toDual ℝ ConfigSpace).symm
      (linearLegendreMap (geodesicLagrangian κ) z).2) := by
  refine Prod.ext (by
      ext i; fin_cases i <;>
        simp [legendreToPhase_def, mkPhase_def, rCoord_def, thetaCoord_def, phiCoord_def])
    (ext_inner_right ℝ fun w ↦ ?_)
  rw [InnerProductSpace.toDual_symm_apply, linearLegendreMap_geodesicLagrangian_apply]

/-- Pullback of `geodesicHamiltonian κ` along `legendreToPhase κ` recovers `geodesicLagrangian κ`.
-/
theorem geodesicHamiltonian_legendreToPhase {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    geodesicHamiltonian κ (legendreToPhase κ z) = geodesicLagrangian κ z := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [geodesicHamiltonian_def, geodesicLagrangian_eq]
  simp only [rCoord_legendreToPhase, thetaCoord_legendreToPhase, prCoord_legendreToPhase,
    pthetaCoord_legendreToPhase, pphiCoord_legendreToPhase]
  field_simp; ring

theorem noetherP1_legendreToPhase {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    noetherP1 κ (legendreToPhase κ z) = velMomP1 κ z := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [noetherP1_def, velMomP1_def]
  simp only [rCoord_legendreToPhase, thetaCoord_legendreToPhase, phiCoord_legendreToPhase,
    prCoord_legendreToPhase, pthetaCoord_legendreToPhase, pphiCoord_legendreToPhase,
    curvatureCotangent_def]
  field_simp
theorem noetherP2_legendreToPhase {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    noetherP2 κ (legendreToPhase κ z) = velMomP2 κ z := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [noetherP2_def, velMomP2_def]
  simp only [rCoord_legendreToPhase, thetaCoord_legendreToPhase, phiCoord_legendreToPhase,
    prCoord_legendreToPhase, pthetaCoord_legendreToPhase, pphiCoord_legendreToPhase,
    curvatureCotangent_def]
  field_simp
theorem noetherP3_legendreToPhase {κ : ℝ} {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) :
    noetherP3 κ (legendreToPhase κ z) = velMomP3 κ z := by
  refine (mul_left_inj' hs).mp ?_
  rw [noetherP3_def, velMomP3_def]
  simp only [rCoord_legendreToPhase, thetaCoord_legendreToPhase, prCoord_legendreToPhase,
    pthetaCoord_legendreToPhase, curvatureCotangent_def]
  field_simp
theorem angMomJ1_legendreToPhase (κ : ℝ) {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    angMomJ1 (legendreToPhase κ z) = velMomPJ1 κ z := by
  refine (mul_left_inj' hθ).mp ?_
  rw [angMomJ1_def, velMomPJ1_def]
  simp only [thetaCoord_legendreToPhase, phiCoord_legendreToPhase, pthetaCoord_legendreToPhase,
    pphiCoord_legendreToPhase]
  field_simp
theorem angMomJ2_legendreToPhase (κ : ℝ) {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    angMomJ2 (legendreToPhase κ z) = velMomPJ2 κ z := by
  refine (mul_left_inj' hθ).mp ?_
  rw [angMomJ2_def, velMomPJ2_def]
  simp only [thetaCoord_legendreToPhase, phiCoord_legendreToPhase, pthetaCoord_legendreToPhase,
    pphiCoord_legendreToPhase]
  field_simp
theorem angMomJ3_legendreToPhase (κ : ℝ) (z : PhaseSpace) :
    angMomJ3 (legendreToPhase κ z) = velMomPJ3 κ z := by
  rw [angMomJ3_def, velMomPJ3_def, pphiCoord_legendreToPhase]

/-! ### 4. Geodesic spray `Γ_L`, Euler–Lagrange equivalence, and conservation property -/

/-- Radial geodesic Lagrangian force `f_r = Cos_κ(r) Sin_κ(r) (v_θ² + sin²θ v_φ²)`. -/
def geodesicForceR (κ : ℝ) (z : PhaseSpace) : ℝ :=
  curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z) *
    (pthetaCoord z ^ 2 + sin (thetaCoord z) ^ 2 * pphiCoord z ^ 2)
/-- Polar geodesic Lagrangian force `f_θ = -(2 / Tan_κ(r)) v_r v_θ + cos θ sin θ v_φ²`. -/
def geodesicForceTheta (κ : ℝ) (z : PhaseSpace) : ℝ :=
  -(2 / curvatureTangent κ (rCoord z)) * prCoord z * pthetaCoord z +
    cos (thetaCoord z) * sin (thetaCoord z) * pphiCoord z ^ 2
/-- Azimuthal geodesic Lagrangian force `f_φ = -2 (v_r / Tan_κ(r) + v_θ / tan θ) v_φ`. -/
def geodesicForcePhi (κ : ℝ) (z : PhaseSpace) : ℝ :=
  -2 * (prCoord z / curvatureTangent κ (rCoord z) + pthetaCoord z / tan (thetaCoord z)) *
    pphiCoord z
/-- Dynamical geodesic spray vector field `Γ_L` on velocity phase space. -/
def geodesicSpray (κ : ℝ) (z : PhaseSpace) : PhaseSpace :=
  mkPhase (prCoord z) (pthetaCoord z) (pphiCoord z)
    (geodesicForceR κ z) (geodesicForceTheta κ z) (geodesicForcePhi κ z)

theorem geodesicForceR_def (κ : ℝ) (z : PhaseSpace) :
    geodesicForceR κ z = curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z) *
      (pthetaCoord z ^ 2 + sin (thetaCoord z) ^ 2 * pphiCoord z ^ 2) := by rfl
theorem geodesicForceTheta_def (κ : ℝ) (z : PhaseSpace) :
    geodesicForceTheta κ z = -(2 / curvatureTangent κ (rCoord z)) * prCoord z * pthetaCoord z +
      cos (thetaCoord z) * sin (thetaCoord z) * pphiCoord z ^ 2 := by rfl
theorem geodesicForcePhi_def (κ : ℝ) (z : PhaseSpace) :
    geodesicForcePhi κ z = -2 * (prCoord z / curvatureTangent κ (rCoord z) +
      pthetaCoord z / tan (thetaCoord z)) * pphiCoord z := by rfl
theorem geodesicSpray_def (κ : ℝ) (z : PhaseSpace) :
    geodesicSpray κ z = mkPhase (prCoord z) (pthetaCoord z) (pphiCoord z)
      (geodesicForceR κ z) (geodesicForceTheta κ z) (geodesicForcePhi κ z) := by rfl

theorem geodesicForceTheta_eq_curvatureCotangent (κ : ℝ) (z : PhaseSpace) :
    geodesicForceTheta κ z =
      -2 * curvatureCotangent κ (rCoord z) * prCoord z * pthetaCoord z +
        cos (thetaCoord z) * sin (thetaCoord z) * pphiCoord z ^ 2 := by
  rw [geodesicForceTheta_def, div_eq_mul_inv, inv_curvatureTangent_eq_curvatureCotangent]; ring

theorem geodesicForcePhi_eq_curvatureCotangent (κ : ℝ) (z : PhaseSpace) :
    geodesicForcePhi κ z = -2 * (curvatureCotangent κ (rCoord z) * prCoord z +
      (cos (thetaCoord z) / sin (thetaCoord z)) * pthetaCoord z) * pphiCoord z := by
  rw [geodesicForcePhi_def, div_curvTan_eq, div_tan_eq, curvatureCotangent_def]; ring

@[simp] theorem fst_geodesicSpray (κ : ℝ) (z : PhaseSpace) : (geodesicSpray κ z).1 = z.2 := by
  rw [geodesicSpray_def, mkPhase_def]
  ext i; fin_cases i <;> simp [prCoord_def, pthetaCoord_def, pphiCoord_def]
@[simp] theorem rCoord_geodesicSpray (κ : ℝ) (z : PhaseSpace) :
    rCoord (geodesicSpray κ z) = prCoord z := by rw [geodesicSpray_def, rCoord_mkPhase]
@[simp] theorem thetaCoord_geodesicSpray (κ : ℝ) (z : PhaseSpace) :
    thetaCoord (geodesicSpray κ z) = pthetaCoord z := by rw [geodesicSpray_def, thetaCoord_mkPhase]
@[simp] theorem phiCoord_geodesicSpray (κ : ℝ) (z : PhaseSpace) :
    phiCoord (geodesicSpray κ z) = pphiCoord z := by rw [geodesicSpray_def, phiCoord_mkPhase]
@[simp] theorem prCoord_geodesicSpray (κ : ℝ) (z : PhaseSpace) :
    prCoord (geodesicSpray κ z) = geodesicForceR κ z := by rw [geodesicSpray_def, prCoord_mkPhase]
@[simp] theorem pthetaCoord_geodesicSpray (κ : ℝ) (z : PhaseSpace) :
    pthetaCoord (geodesicSpray κ z) = geodesicForceTheta κ z := by
  rw [geodesicSpray_def, pthetaCoord_mkPhase]
@[simp] theorem pphiCoord_geodesicSpray (κ : ℝ) (z : PhaseSpace) :
    pphiCoord (geodesicSpray κ z) = geodesicForcePhi κ z := by
  rw [geodesicSpray_def, pphiCoord_mkPhase]

private lemma fderiv_spaceFormMetric_apply (κ : ℝ) (q u a b : ConfigSpace) :
    fderiv ℝ (spaceFormMetric κ) q u a b =
      2 * curvatureSine κ (q 0) * curvatureCosine κ (q 0) * u 0 *
        (a 1 * b 1 + sin (q 1) ^ 2 * a 2 * b 2) +
      2 * curvatureSine κ (q 0) ^ 2 * sin (q 1) * cos (q 1) * u 1 * (a 2 * b 2) := by
  have hg := (differentiableAt_spaceFormMetric κ q).hasFDerivAt
  have hconst := (hg.clm_apply (hasFDerivAt_const a q)).clm_apply (hasFDerivAt_const b q)
  have h1 : fderiv ℝ (fun y ↦ spaceFormMetric κ y a b) q u =
      fderiv ℝ (spaceFormMetric κ) q u a b := by
    rw [hconst.fderiv]; simp
  rw [← h1]
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ)
  have hs := ((hasDerivAt_curvatureSine κ (q 0)).comp_hasFDerivAt q (p 0).hasFDerivAt).pow 2
  have hθ := ((Real.hasDerivAt_sin (q 1)).comp_hasFDerivAt q (p 1).hasFDerivAt).pow 2
  have hm : HasFDerivAt (fun y ↦ spaceFormMetric κ y a b) _ q :=
    (((hasFDerivAt_const (a 0 * b 0) q).fun_add (hs.mul_const (a 1 * b 1))).fun_add
      ((hs.fun_mul hθ).mul_const (a 2 * b 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp [p]; rw [spaceFormMetric_apply]; ring)
  rw [hm.fderiv]
  simp only [p, Function.comp_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
    zero_apply]; ring

/-- Identification of the negative Christoffel acceleration `-Γ(v, v)` of `spaceFormMetric κ` with
the force components `(f_r, f_θ, f_φ)` of `geodesicSpray κ` on `IsRegularSpherical κ`. -/
theorem neg_christoffelSecondKind_spaceFormMetric {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    -TauCeti.Manifold.christoffelSecondKind (spaceFormMetric κ) z.1 z.2 z.2 =
      (geodesicSpray κ z).2 := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [rCoord_def] at hs; rw [thetaCoord_def] at hθ
  have hnd := nondegenerate_spaceFormMetric hs hθ
  refine eq_of_sub_eq_zero (hnd.1 _ fun w ↦ ?_)
  have hsnd0 : (geodesicSpray κ z).2 0 = geodesicForceR κ z := by
    rw [← prCoord_def, prCoord_geodesicSpray]
  have hsnd1 : (geodesicSpray κ z).2 1 = geodesicForceTheta κ z := by
    rw [← pthetaCoord_def, pthetaCoord_geodesicSpray]
  have hsnd2 : (geodesicSpray κ z).2 2 = geodesicForcePhi κ z := by
    rw [← pphiCoord_def, pphiCoord_geodesicSpray]
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, map_neg, sub_apply, neg_apply,
    TauCeti.Manifold.apply_christoffelSecondKind hnd, TauCeti.Manifold.christoffelFirstKind_apply]
  simp only [fderiv_spaceFormMetric_apply, spaceFormMetric_apply, hsnd0, hsnd1, hsnd2,
    geodesicForceR_def, geodesicForceTheta_def, geodesicForcePhi_def, rCoord_def, thetaCoord_def,
    prCoord_def, pthetaCoord_def, pphiCoord_def, div_curvTan_eq, div_tan_eq]
  field_simp; ring

/-- Equivalence between the Euler–Lagrange equation of `geodesicLagrangian κ` and the geodesic spray
equation `(v t, a) = geodesicSpray κ (q t, v t)` on `IsRegularSpherical κ (q t, v t)`. -/
theorem eulerLagrange_geodesicLagrangian_iff_geodesicSpray {κ : ℝ} {q v : ℝ → ConfigSpace}
    {a : ConfigSpace} {t : ℝ} (hz : IsRegularSpherical κ (q t, v t))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ geodesicLagrangian κ (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ geodesicLagrangian κ (y, v t)) (q t)) t ↔
      (v t, a) = geodesicSpray κ (q t, v t) := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [rCoord_pair] at hs; rw [thetaCoord_pair] at hθ
  have hEL := eulerLagrange_kineticLagrangian_iff
    (Filter.Eventually.of_forall (isSymm_spaceFormMetric κ))
    (nondegenerate_spaceFormMetric hs hθ) (differentiableAt_spaceFormMetric κ (q t)) hq hv
  change HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ kineticLagrangian (spaceFormMetric κ) (q s, u))
      (v s)) (fderiv ℝ (fun y ↦ kineticLagrangian (spaceFormMetric κ) (y, v t)) (q t)) t ↔ _
  rw [hEL, neg_christoffelSecondKind_spaceFormMetric hz, Prod.ext_iff, fst_geodesicSpray]
  simp

private lemma fderiv_spray_of_grad {κ : ℝ} {F : PhaseSpace → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    {z : PhaseSpace} (hF : HasFDerivAt F (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z) :
    fderiv ℝ F z (geodesicSpray κ z) = a₀ * prCoord z + a₁ * pthetaCoord z + a₂ * pphiCoord z +
      b₀ * geodesicForceR κ z + b₁ * geodesicForceTheta κ z + b₂ * geodesicForcePhi κ z := by
  rw [hF.fderiv, gradCLM_apply]
  simp only [rCoord_geodesicSpray, thetaCoord_geodesicSpray, phiCoord_geodesicSpray,
    prCoord_geodesicSpray, pthetaCoord_geodesicSpray, pphiCoord_geodesicSpray]; ring

private lemma cd_sθ : ContDiff ℝ ∞ (fun z ↦ sin (thetaCoord z)) :=
  contDiff_sin.comp contDiff_thetaCoord
private lemma cd_cθ : ContDiff ℝ ∞ (fun z ↦ cos (thetaCoord z)) :=
  contDiff_cos.comp contDiff_thetaCoord
private lemma cd_sφ : ContDiff ℝ ∞ (fun z ↦ sin (phiCoord z)) :=
  contDiff_sin.comp contDiff_phiCoord
private lemma cd_cφ : ContDiff ℝ ∞ (fun z ↦ cos (phiCoord z)) :=
  contDiff_cos.comp contDiff_phiCoord
private lemma cd_Sr (κ : ℝ) : ContDiff ℝ ∞ (fun z ↦ curvatureSine κ (rCoord z)) :=
  (contDiff_curvatureSine κ).comp contDiff_rCoord
private lemma cd_Cr (κ : ℝ) : ContDiff ℝ ∞ (fun z ↦ curvatureCosine κ (rCoord z)) :=
  (contDiff_curvatureCosine κ).comp contDiff_rCoord

theorem contDiff_velMomP1 (κ : ℝ) : ContDiff ℝ ∞ (velMomP1 κ) :=
  ((cd_sθ.mul cd_cφ).mul contDiff_prCoord).add (((cd_Cr κ).mul (cd_Sr κ)).mul
    (((cd_cθ.mul cd_cφ).mul contDiff_pthetaCoord).sub ((cd_sθ.mul cd_sφ).mul contDiff_pphiCoord)))
theorem contDiff_velMomP2 (κ : ℝ) : ContDiff ℝ ∞ (velMomP2 κ) :=
  ((cd_sθ.mul cd_sφ).mul contDiff_prCoord).add (((cd_Cr κ).mul (cd_Sr κ)).mul
    (((cd_cθ.mul cd_sφ).mul contDiff_pthetaCoord).add ((cd_sθ.mul cd_cφ).mul contDiff_pphiCoord)))
theorem contDiff_velMomP3 (κ : ℝ) : ContDiff ℝ ∞ (velMomP3 κ) :=
  (cd_cθ.mul contDiff_prCoord).sub ((((cd_Cr κ).mul (cd_Sr κ)).mul cd_sθ).mul contDiff_pthetaCoord)
theorem contDiff_velMomPJ1 (κ : ℝ) : ContDiff ℝ ∞ (velMomPJ1 κ) :=
  (((cd_Sr κ).pow 2).mul ((cd_sφ.mul contDiff_pthetaCoord).add
    (((cd_sθ.mul cd_cθ).mul cd_cφ).mul contDiff_pphiCoord))).neg
theorem contDiff_velMomPJ2 (κ : ℝ) : ContDiff ℝ ∞ (velMomPJ2 κ) :=
  ((cd_Sr κ).pow 2).mul ((cd_cφ.mul contDiff_pthetaCoord).sub
    (((cd_sθ.mul cd_cθ).mul cd_sφ).mul contDiff_pphiCoord))
theorem contDiff_velMomPJ3 (κ : ℝ) : ContDiff ℝ ∞ (velMomPJ3 κ) :=
  (((cd_Sr κ).pow 2).mul (cd_sθ.pow 2)).mul contDiff_pphiCoord

/-- Directional derivative `Γ_L(P₁) = 0` along the geodesic spray on `IsRegularSpherical κ`. -/
theorem fderiv_velMomP1_geodesicSpray {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    fderiv ℝ (velMomP1 κ) z (geodesicSpray κ z) = 0 := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hd : HasFDerivAt (velMomP1 κ) _ z := hasFDerivAt_gradCLM_add
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z)
      (hasFDerivAt_cos_phiCoord z)) (hasFDerivAt_prCoord z))
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_curvatureCosine_rCoord κ z)
      (hasFDerivAt_curvatureSine_rCoord κ z))
      (hasFDerivAt_gradCLM_sub (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
          (hasFDerivAt_cos_thetaCoord z) (hasFDerivAt_cos_phiCoord z)) (hasFDerivAt_pthetaCoord z))
        (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z)
          (hasFDerivAt_sin_phiCoord z)) (hasFDerivAt_pphiCoord z))))
  rw [fderiv_spray_of_grad hd]
  simp only [geodesicForceR_def, geodesicForceTheta_def, geodesicForcePhi_def,
    div_curvTan_eq, div_tan_eq]
  field_simp; ring_nf; rw [curvCos_sq, cos_sq' (thetaCoord z)]; ring

/-- Directional derivative `Γ_L(P₂) = 0` along the geodesic spray on `IsRegularSpherical κ`. -/
theorem fderiv_velMomP2_geodesicSpray {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    fderiv ℝ (velMomP2 κ) z (geodesicSpray κ z) = 0 := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hd : HasFDerivAt (velMomP2 κ) _ z := hasFDerivAt_gradCLM_add
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z)
      (hasFDerivAt_sin_phiCoord z)) (hasFDerivAt_prCoord z))
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_curvatureCosine_rCoord κ z)
      (hasFDerivAt_curvatureSine_rCoord κ z))
      (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
          (hasFDerivAt_cos_thetaCoord z) (hasFDerivAt_sin_phiCoord z)) (hasFDerivAt_pthetaCoord z))
        (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z)
          (hasFDerivAt_cos_phiCoord z)) (hasFDerivAt_pphiCoord z))))
  rw [fderiv_spray_of_grad hd]
  simp only [geodesicForceR_def, geodesicForceTheta_def, geodesicForcePhi_def,
    div_curvTan_eq, div_tan_eq]
  field_simp; ring_nf; rw [curvCos_sq, cos_sq' (thetaCoord z)]; ring

/-- Directional derivative `Γ_L(P₃) = 0` along the geodesic spray on `IsRegularSpherical κ`. -/
theorem fderiv_velMomP3_geodesicSpray {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    fderiv ℝ (velMomP3 κ) z (geodesicSpray κ z) = 0 := by
  have hs := (isRegularSpherical_iff.mp hz).1
  have hd : HasFDerivAt (velMomP3 κ) _ z := hasFDerivAt_gradCLM_sub
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_cos_thetaCoord z) (hasFDerivAt_prCoord z))
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
      (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_curvatureSine_rCoord κ z))
      (hasFDerivAt_sin_thetaCoord z)) (hasFDerivAt_pthetaCoord z))
  rw [fderiv_spray_of_grad hd]
  simp only [geodesicForceR_def, geodesicForceTheta_def, div_curvTan_eq]
  field_simp; ring_nf; rw [curvCos_sq]; ring

/-- Directional derivative `Γ_L(P_{J1}) = 0` along the geodesic spray on `IsRegularSpherical κ`. -/
theorem fderiv_velMomPJ1_geodesicSpray {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    fderiv ℝ (velMomPJ1 κ) z (geodesicSpray κ z) = 0 := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hd : HasFDerivAt (velMomPJ1 κ) _ z := hasFDerivAt_gradCLM_neg (hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_sq (hasFDerivAt_curvatureSine_rCoord κ z))
    (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_phiCoord z)
      (hasFDerivAt_pthetaCoord z)) (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
        (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z) (hasFDerivAt_cos_thetaCoord z))
        (hasFDerivAt_cos_phiCoord z)) (hasFDerivAt_pphiCoord z))))
  rw [fderiv_spray_of_grad hd]
  simp only [geodesicForceTheta_def, geodesicForcePhi_def, div_curvTan_eq, div_tan_eq]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring

/-- Directional derivative `Γ_L(P_{J2}) = 0` along the geodesic spray on `IsRegularSpherical κ`. -/
theorem fderiv_velMomPJ2_geodesicSpray {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    fderiv ℝ (velMomPJ2 κ) z (geodesicSpray κ z) = 0 := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hd : HasFDerivAt (velMomPJ2 κ) _ z := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_sq (hasFDerivAt_curvatureSine_rCoord κ z))
    (hasFDerivAt_gradCLM_sub (hasFDerivAt_gradCLM_mul (hasFDerivAt_cos_phiCoord z)
      (hasFDerivAt_pthetaCoord z)) (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
        (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z) (hasFDerivAt_cos_thetaCoord z))
        (hasFDerivAt_sin_phiCoord z)) (hasFDerivAt_pphiCoord z)))
  rw [fderiv_spray_of_grad hd]
  simp only [geodesicForceTheta_def, geodesicForcePhi_def, div_curvTan_eq, div_tan_eq]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring

/-- Directional derivative `Γ_L(P_{J3}) = 0` along the geodesic spray on `IsRegularSpherical κ`. -/
theorem fderiv_velMomPJ3_geodesicSpray {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    fderiv ℝ (velMomPJ3 κ) z (geodesicSpray κ z) = 0 := by
  obtain ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hd : HasFDerivAt (velMomPJ3 κ) _ z := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_sq (hasFDerivAt_curvatureSine_rCoord κ z))
      (hasFDerivAt_gradCLM_sq (hasFDerivAt_sin_thetaCoord z))) (hasFDerivAt_pphiCoord z)
  rw [fderiv_spray_of_grad hd]
  simp only [geodesicForcePhi_def, div_curvTan_eq, div_tan_eq]
  field_simp; ring

/-- Conservation `d/dt P₁ = Γ_L(P₁) = 0` along integral curves of `geodesicSpray κ`. -/
theorem hasDerivAt_velMomP1_of_geodesicSpray {κ : ℝ} {z : ℝ → PhaseSpace} {t : ℝ}
    (hz : IsRegularSpherical κ (z t)) (hγ : HasDerivAt z (geodesicSpray κ (z t)) t) :
    HasDerivAt (fun s ↦ velMomP1 κ (z s)) 0 t :=
  (((contDiff_velMomP1 κ).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hγ).congr_deriv (fderiv_velMomP1_geodesicSpray hz)
/-- Conservation `d/dt P₂ = Γ_L(P₂) = 0` along integral curves of `geodesicSpray κ`. -/
theorem hasDerivAt_velMomP2_of_geodesicSpray {κ : ℝ} {z : ℝ → PhaseSpace} {t : ℝ}
    (hz : IsRegularSpherical κ (z t)) (hγ : HasDerivAt z (geodesicSpray κ (z t)) t) :
    HasDerivAt (fun s ↦ velMomP2 κ (z s)) 0 t :=
  (((contDiff_velMomP2 κ).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hγ).congr_deriv (fderiv_velMomP2_geodesicSpray hz)
/-- Conservation `d/dt P₃ = Γ_L(P₃) = 0` along integral curves of `geodesicSpray κ`. -/
theorem hasDerivAt_velMomP3_of_geodesicSpray {κ : ℝ} {z : ℝ → PhaseSpace} {t : ℝ}
    (hz : IsRegularSpherical κ (z t)) (hγ : HasDerivAt z (geodesicSpray κ (z t)) t) :
    HasDerivAt (fun s ↦ velMomP3 κ (z s)) 0 t :=
  (((contDiff_velMomP3 κ).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hγ).congr_deriv (fderiv_velMomP3_geodesicSpray hz)
/-- Conservation `d/dt P_{J1} = Γ_L(P_{J1}) = 0` along integral curves of `geodesicSpray κ`. -/
theorem hasDerivAt_velMomPJ1_of_geodesicSpray {κ : ℝ} {z : ℝ → PhaseSpace} {t : ℝ}
    (hz : IsRegularSpherical κ (z t)) (hγ : HasDerivAt z (geodesicSpray κ (z t)) t) :
    HasDerivAt (fun s ↦ velMomPJ1 κ (z s)) 0 t :=
  (((contDiff_velMomPJ1 κ).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hγ).congr_deriv (fderiv_velMomPJ1_geodesicSpray hz)
/-- Conservation `d/dt P_{J2} = Γ_L(P_{J2}) = 0` along integral curves of `geodesicSpray κ`. -/
theorem hasDerivAt_velMomPJ2_of_geodesicSpray {κ : ℝ} {z : ℝ → PhaseSpace} {t : ℝ}
    (hz : IsRegularSpherical κ (z t)) (hγ : HasDerivAt z (geodesicSpray κ (z t)) t) :
    HasDerivAt (fun s ↦ velMomPJ2 κ (z s)) 0 t :=
  (((contDiff_velMomPJ2 κ).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hγ).congr_deriv (fderiv_velMomPJ2_geodesicSpray hz)
/-- Conservation `d/dt P_{J3} = Γ_L(P_{J3}) = 0` along integral curves of `geodesicSpray κ`. -/
theorem hasDerivAt_velMomPJ3_of_geodesicSpray {κ : ℝ} {z : ℝ → PhaseSpace} {t : ℝ}
    (hz : IsRegularSpherical κ (z t)) (hγ : HasDerivAt z (geodesicSpray κ (z t)) t) :
    HasDerivAt (fun s ↦ velMomPJ3 κ (z s)) 0 t :=
  (((contDiff_velMomPJ3 κ).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hγ).congr_deriv (fderiv_velMomPJ3_geodesicSpray hz)

end Papers.arxiv_2109_03716
