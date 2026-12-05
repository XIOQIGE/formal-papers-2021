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

public import Papers.arxiv_2109_03716.KeplerNonlinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curved Kepler Problem with Nonlinear Terms: Deformed Runge–Lenz Vector and Brackets

Deformed Runge–Lenz observables `(R_{1κ}, R_{2κ}, R_{3κ})`, radial ratios
`(p_r Sin_κ(r) / x_κ, p_r Sin_κ(r) / y_κ, p_r Sin_κ(r) / z_κ)`, Euclidean `κ → 0` limits,
smoothness and fiber-polynomial derivative bounds on `regularOctantOpen κ`, and the coupled
Poisson bracket relations `{R_{jκ}, H_{K123}(κ)}` and `{(p_r Sin_κ(r)) / x_{jκ}, H_{K123}(κ)}`
needed for Proposition 5 and Proposition 6, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.keplerNLR1`..`keplerNLR3`, `keplerNLR1_zero_cage`..`3`,
  `tendsto_keplerNLR1_zero`..`3`, `contDiffOn_keplerNLR1`..`3`,
  `hasFiberPolyFDeriv_keplerNLR1`..`3`.
* `keplerNLRad1`..`keplerNLRad3`, `tendsto_keplerNLRad1_zero`..`3`,
  `contDiffOn_keplerNLRad1`..`3`, `hasFiberPolyFDeriv_keplerNLRad1`..`3`.
* Coupled brackets: `pb_keplerNLR1_keplerNLHamiltonian`..`3`,
  `pb_keplerNLR1_keplerNLHamiltonian_of_zero`..`3`, `pb_keplerNLRad1_keplerNLHamiltonian`..`3`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 4.2 (``, deformed Runge–Lenz observables `R_{jκ}`
  and coupled Poisson brackets with `H_{K123}(κ)`) and Section 5 (Euclidean limits).

## Formalization Notes

None (see `KeplerNonlinearSuper.lean` and `README.md#formalization-notes` for the Proposition 5
sign).
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

private theorem curvCos_sq (κ r : ℝ) :
    curvatureCosine κ r ^ 2 = 1 - κ * curvatureSine κ r ^ 2 := by
  linarith [curvatureCosine_sq_add_mul_curvatureSine_sq κ r]

private theorem oct_sub_sph (κ : ℝ) :
    (regularOctantOpen κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularOctantOpen.mp hz).isRegularSpherical

private theorem xCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    xCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).xCurv_ne_zero
private theorem yCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    yCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).yCurv_ne_zero
private theorem zCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    zCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).zCurv_ne_zero

private theorem diffAt_of_cdo {κ : ℝ} {f : PhaseSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (regularOctantOpen κ)) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt ((regularOctantOpen κ).isOpen.mem_nhds
    (mem_regularOctantOpen.mpr hz))).differentiableAt (by simp)

private theorem cdo_cage (κ k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2)
      (regularOctantOpen κ) :=
  ((contDiffOn_const.div ((contDiff_xCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (xCurv_ne_oct z hz)).add
    (contDiffOn_const.div ((contDiff_yCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (yCurv_ne_oct z hz))).add
    (contDiffOn_const.div ((contDiff_zCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (zCurv_ne_oct z hz))

private theorem hasDerivAt_div_sq (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u ^ 2) (-2 * c / t ^ 3) t := by
  have heq : (fun u : ℝ ↦ c / u ^ 2) = fun u ↦ c * (u ^ 2)⁻¹ :=
    funext fun u ↦ div_eq_mul_inv c (u ^ 2)
  rw [heq]
  exact (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul c).congr_deriv
    (by field_simp; ring)

private theorem xCurv_fst (κ : ℝ) (y : PhaseSpace) : xCurv κ y = xCurv κ (y.1, 0) := by
  cases y; simp [xCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair]
private theorem yCurv_fst (κ : ℝ) (y : PhaseSpace) : yCurv κ y = yCurv κ (y.1, 0) := by
  cases y; simp [yCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair]
private theorem zCurv_fst (κ : ℝ) (y : PhaseSpace) : zCurv κ y = zCurv κ (y.1, 0) := by
  cases y; simp [zCurv_def, rCoord_pair, thetaCoord_pair]

/-! ### Deformed Runge–Lenz functions `R_{jκ}` and radial ratios `(p_r Sin_κ(r)) / x_{jκ}` -/

/-- First deformed Runge–Lenz function `R_{1κ}`. -/
def keplerNLR1 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  keplerRL1 κ k z + 2 * (curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z)) *
    (sin (thetaCoord z) * cos (phiCoord z)) *
      (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2)

/-- Second deformed Runge–Lenz function `R_{2κ}`. -/
def keplerNLR2 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  keplerRL2 κ k z + 2 * (curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z)) *
    (sin (thetaCoord z) * sin (phiCoord z)) *
      (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2)

/-- Third deformed Runge–Lenz function `R_{3κ}`. -/
def keplerNLR3 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  keplerRL3 κ k z + 2 * (curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z)) *
    cos (thetaCoord z) * (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2)

/-- First radial ratio `(p_r Sin_κ(r)) / x_κ`. -/
def keplerNLRad1 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  prCoord z * curvatureSine κ (rCoord z) / xCurv κ z

/-- Second radial ratio `(p_r Sin_κ(r)) / y_κ`. -/
def keplerNLRad2 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  prCoord z * curvatureSine κ (rCoord z) / yCurv κ z

/-- Third radial ratio `(p_r Sin_κ(r)) / z_κ`. -/
def keplerNLRad3 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  prCoord z * curvatureSine κ (rCoord z) / zCurv κ z

section DefinitionsAPI
variable (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace)

theorem keplerNLR1_def : keplerNLR1 κ k k₁ k₂ k₃ z = keplerRL1 κ k z +
    2 * (curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z)) *
      (sin (thetaCoord z) * cos (phiCoord z)) *
        (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by rfl

theorem keplerNLR2_def : keplerNLR2 κ k k₁ k₂ k₃ z = keplerRL2 κ k z +
    2 * (curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z)) *
      (sin (thetaCoord z) * sin (phiCoord z)) *
        (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by rfl

theorem keplerNLR3_def : keplerNLR3 κ k k₁ k₂ k₃ z = keplerRL3 κ k z +
    2 * (curvatureCosine κ (rCoord z) * curvatureSine κ (rCoord z)) *
      cos (thetaCoord z) * (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by rfl

theorem keplerNLR1_eq_xCurv : keplerNLR1 κ k k₁ k₂ k₃ z = keplerRL1 κ k z +
    2 * curvatureCosine κ (rCoord z) * xCurv κ z *
      (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by
  rw [keplerNLR1_def, xCurv_def]; ring

theorem keplerNLR2_eq_yCurv : keplerNLR2 κ k k₁ k₂ k₃ z = keplerRL2 κ k z +
    2 * curvatureCosine κ (rCoord z) * yCurv κ z *
      (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by
  rw [keplerNLR2_def, yCurv_def]; ring

theorem keplerNLR3_eq_zCurv : keplerNLR3 κ k k₁ k₂ k₃ z = keplerRL3 κ k z +
    2 * curvatureCosine κ (rCoord z) * zCurv κ z *
      (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by
  rw [keplerNLR3_def, zCurv_def]; ring

@[simp] theorem keplerNLR1_zero_cage : keplerNLR1 κ k 0 0 0 z = keplerRL1 κ k z := by
  simp [keplerNLR1_def]
@[simp] theorem keplerNLR2_zero_cage : keplerNLR2 κ k 0 0 0 z = keplerRL2 κ k z := by
  simp [keplerNLR2_def]
@[simp] theorem keplerNLR3_zero_cage : keplerNLR3 κ k 0 0 0 z = keplerRL3 κ k z := by
  simp [keplerNLR3_def]

theorem keplerNLRad1_def :
    keplerNLRad1 κ z = prCoord z * curvatureSine κ (rCoord z) / xCurv κ z := by rfl
theorem keplerNLRad2_def :
    keplerNLRad2 κ z = prCoord z * curvatureSine κ (rCoord z) / yCurv κ z := by rfl
theorem keplerNLRad3_def :
    keplerNLRad3 κ z = prCoord z * curvatureSine κ (rCoord z) / zCurv κ z := by rfl

end DefinitionsAPI

section EuclideanLimits

theorem keplerNLR1_zero (k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLR1 0 k k₁ k₂ k₃ z = keplerRL1 0 k z +
      2 * rCoord z * (sin (thetaCoord z) * cos (phiCoord z)) *
        (k₁ / (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
          k₂ / (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
          k₃ / (rCoord z * cos (thetaCoord z)) ^ 2) := by
  simp [keplerNLR1_def]

theorem keplerNLR2_zero (k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLR2 0 k k₁ k₂ k₃ z = keplerRL2 0 k z +
      2 * rCoord z * (sin (thetaCoord z) * sin (phiCoord z)) *
        (k₁ / (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
          k₂ / (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
          k₃ / (rCoord z * cos (thetaCoord z)) ^ 2) := by
  simp [keplerNLR2_def]

theorem keplerNLR3_zero (k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLR3 0 k k₁ k₂ k₃ z = keplerRL3 0 k z +
      2 * rCoord z * cos (thetaCoord z) *
        (k₁ / (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
          k₂ / (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
          k₃ / (rCoord z * cos (thetaCoord z)) ^ 2) := by
  simp [keplerNLR3_def]

private theorem tendsto_cage_zero {z : PhaseSpace} (k₁ k₂ k₃ : ℝ) (hr : rCoord z ≠ 0)
    (hsθ : sin (thetaCoord z) ≠ 0) (hcθ : cos (thetaCoord z) ≠ 0)
    (hcφ : cos (phiCoord z) ≠ 0) (hsφ : sin (phiCoord z) ≠ 0) :
    Tendsto (fun κ ↦ k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) (𝓝 0)
      (𝓝 (k₁ / (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
        k₂ / (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
        k₃ / (rCoord z * cos (thetaCoord z)) ^ 2)) := by
  have hx0 : (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hr hsθ) hcφ)
  have hy0 : (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hr hsθ) hsφ)
  have hz0 : (rCoord z * cos (thetaCoord z)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hr hcθ)
  exact ((Filter.Tendsto.div (tendsto_const_nhds (x := k₁)) ((tendsto_xCurv_zero z).pow 2) hx0).add
    (Filter.Tendsto.div (tendsto_const_nhds (x := k₂)) ((tendsto_yCurv_zero z).pow 2) hy0)).add
    (Filter.Tendsto.div (tendsto_const_nhds (x := k₃)) ((tendsto_zCurv_zero z).pow 2) hz0)

/-- Euclidean limit `lim_{κ → 0} R_{1κ} = R_{1,0}` on the open octant. -/
theorem tendsto_keplerNLR1_zero {z : PhaseSpace} (k k₁ k₂ k₃ : ℝ) (hr : rCoord z ≠ 0)
    (hsθ : sin (thetaCoord z) ≠ 0) (hcθ : cos (thetaCoord z) ≠ 0)
    (hcφ : cos (phiCoord z) ≠ 0) (hsφ : sin (phiCoord z) ≠ 0) :
    Tendsto (fun κ ↦ keplerNLR1 κ k k₁ k₂ k₃ z) (𝓝 0)
      (𝓝 (keplerNLR1 0 k k₁ k₂ k₃ z)) := by
  rw [keplerNLR1_zero]
  have hcs := ((tendsto_curvatureCosine_zero (rCoord z)).mul
    (tendsto_curvatureSine_zero (rCoord z))).const_mul 2
  simpa only [keplerNLR1_def, one_mul] using (tendsto_keplerRL1_zero k hr).add
    ((hcs.mul_const (sin (thetaCoord z) * cos (phiCoord z))).mul
      (tendsto_cage_zero k₁ k₂ k₃ hr hsθ hcθ hcφ hsφ))

/-- Euclidean limit `lim_{κ → 0} R_{2κ} = R_{2,0}` on the open octant. -/
theorem tendsto_keplerNLR2_zero {z : PhaseSpace} (k k₁ k₂ k₃ : ℝ) (hr : rCoord z ≠ 0)
    (hsθ : sin (thetaCoord z) ≠ 0) (hcθ : cos (thetaCoord z) ≠ 0)
    (hcφ : cos (phiCoord z) ≠ 0) (hsφ : sin (phiCoord z) ≠ 0) :
    Tendsto (fun κ ↦ keplerNLR2 κ k k₁ k₂ k₃ z) (𝓝 0)
      (𝓝 (keplerNLR2 0 k k₁ k₂ k₃ z)) := by
  rw [keplerNLR2_zero]
  have hcs := ((tendsto_curvatureCosine_zero (rCoord z)).mul
    (tendsto_curvatureSine_zero (rCoord z))).const_mul 2
  simpa only [keplerNLR2_def, one_mul] using (tendsto_keplerRL2_zero k hr).add
    ((hcs.mul_const (sin (thetaCoord z) * sin (phiCoord z))).mul
      (tendsto_cage_zero k₁ k₂ k₃ hr hsθ hcθ hcφ hsφ))

/-- Euclidean limit `lim_{κ → 0} R_{3κ} = R_{3,0}` on the open octant. -/
theorem tendsto_keplerNLR3_zero {z : PhaseSpace} (k k₁ k₂ k₃ : ℝ) (hr : rCoord z ≠ 0)
    (hsθ : sin (thetaCoord z) ≠ 0) (hcθ : cos (thetaCoord z) ≠ 0)
    (hcφ : cos (phiCoord z) ≠ 0) (hsφ : sin (phiCoord z) ≠ 0) :
    Tendsto (fun κ ↦ keplerNLR3 κ k k₁ k₂ k₃ z) (𝓝 0)
      (𝓝 (keplerNLR3 0 k k₁ k₂ k₃ z)) := by
  rw [keplerNLR3_zero]
  have hcs := ((tendsto_curvatureCosine_zero (rCoord z)).mul
    (tendsto_curvatureSine_zero (rCoord z))).const_mul 2
  simpa only [keplerNLR3_def, one_mul] using (tendsto_keplerRL3_zero k hr).add
    ((hcs.mul_const (cos (thetaCoord z))).mul (tendsto_cage_zero k₁ k₂ k₃ hr hsθ hcθ hcφ hsφ))

theorem tendsto_keplerNLRad1_zero {z : PhaseSpace} (hr : rCoord z ≠ 0)
    (hsθ : sin (thetaCoord z) ≠ 0) (hcφ : cos (phiCoord z) ≠ 0) :
    Tendsto (fun κ ↦ keplerNLRad1 κ z) (𝓝 0) (𝓝 (keplerNLRad1 0 z)) := by
  simp only [keplerNLRad1_def, xCurv_zero, TauCeti.curvatureSine_zero_left]
  exact ((tendsto_curvatureSine_zero (rCoord z)).const_mul (prCoord z)).div
    (tendsto_xCurv_zero z) (mul_ne_zero (mul_ne_zero hr hsθ) hcφ)

theorem tendsto_keplerNLRad2_zero {z : PhaseSpace} (hr : rCoord z ≠ 0)
    (hsθ : sin (thetaCoord z) ≠ 0) (hsφ : sin (phiCoord z) ≠ 0) :
    Tendsto (fun κ ↦ keplerNLRad2 κ z) (𝓝 0) (𝓝 (keplerNLRad2 0 z)) := by
  simp only [keplerNLRad2_def, yCurv_zero, TauCeti.curvatureSine_zero_left]
  exact ((tendsto_curvatureSine_zero (rCoord z)).const_mul (prCoord z)).div
    (tendsto_yCurv_zero z) (mul_ne_zero (mul_ne_zero hr hsθ) hsφ)

theorem tendsto_keplerNLRad3_zero {z : PhaseSpace} (hr : rCoord z ≠ 0)
    (hcθ : cos (thetaCoord z) ≠ 0) :
    Tendsto (fun κ ↦ keplerNLRad3 κ z) (𝓝 0) (𝓝 (keplerNLRad3 0 z)) := by
  simp only [keplerNLRad3_def, zCurv_zero, TauCeti.curvatureSine_zero_left]
  exact ((tendsto_curvatureSine_zero (rCoord z)).const_mul (prCoord z)).div
    (tendsto_zCurv_zero z) (mul_ne_zero hr hcθ)

end EuclideanLimits

section SmoothnessAndPoly

private def keplerNLRPot (κ k₁ k₂ k₃ : ℝ) (coord : PhaseSpace → ℝ) (y : PhaseSpace) : ℝ :=
  2 * curvatureCosine κ (rCoord y) * coord y *
    (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)

private theorem cdo_keplerNLRPot {κ k₁ k₂ k₃ : ℝ} {coord : PhaseSpace → ℝ}
    (hc : ContDiff ℝ ∞ coord) :
    ContDiffOn ℝ ∞ (keplerNLRPot κ k₁ k₂ k₃ coord) (regularOctantOpen κ) :=
  ((contDiffOn_const.mul ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn).mul
    hc.contDiffOn).mul (cdo_cage κ k₁ k₂ k₃)

private theorem hfpf_keplerNLRPot {κ k₁ k₂ k₃ : ℝ} {coord : PhaseSpace → ℝ}
    (hc : ContDiff ℝ ∞ coord) (hind : ∀ q p₁ p₂ : ConfigSpace, coord (q, p₁) = coord (q, p₂)) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLRPot κ k₁ k₂ k₃ coord) :=
  hasFiberPolyFDeriv_of_indep_snd
    (fun _ hz ↦ diffAt_of_cdo (cdo_keplerNLRPot hc) (mem_regularOctantOpen.mp hz))
    fun q p₁ p₂ ↦ by simp [keplerNLRPot, hind q p₁ p₂, xCurv_fst κ, yCurv_fst κ, zCurv_fst κ]

theorem contDiffOn_keplerNLR1 (κ k k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLR1 κ k k₁ k₂ k₃) (regularOctantOpen κ) := by
  have heq : keplerNLR1 κ k k₁ k₂ k₃ =
      fun y ↦ keplerRL1 κ k y + keplerNLRPot κ k₁ k₂ k₃ (xCurv κ) y :=
    funext fun y ↦ keplerNLR1_eq_xCurv κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((contDiffOn_keplerRL1 κ k).mono (oct_sub_sph κ)).add
    (cdo_keplerNLRPot (contDiff_xCurv κ))

theorem contDiffOn_keplerNLR2 (κ k k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLR2 κ k k₁ k₂ k₃) (regularOctantOpen κ) := by
  have heq : keplerNLR2 κ k k₁ k₂ k₃ =
      fun y ↦ keplerRL2 κ k y + keplerNLRPot κ k₁ k₂ k₃ (yCurv κ) y :=
    funext fun y ↦ keplerNLR2_eq_yCurv κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((contDiffOn_keplerRL2 κ k).mono (oct_sub_sph κ)).add
    (cdo_keplerNLRPot (contDiff_yCurv κ))

theorem contDiffOn_keplerNLR3 (κ k k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLR3 κ k k₁ k₂ k₃) (regularOctantOpen κ) := by
  have heq : keplerNLR3 κ k k₁ k₂ k₃ =
      fun y ↦ keplerRL3 κ k y + keplerNLRPot κ k₁ k₂ k₃ (zCurv κ) y :=
    funext fun y ↦ keplerNLR3_eq_zCurv κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((contDiffOn_keplerRL3 κ k).mono (oct_sub_sph κ)).add
    (cdo_keplerNLRPot (contDiff_zCurv κ))

theorem differentiableAt_keplerNLR1 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : DifferentiableAt ℝ (keplerNLR1 κ k k₁ k₂ k₃) z :=
  diffAt_of_cdo (contDiffOn_keplerNLR1 κ k k₁ k₂ k₃) hz

theorem differentiableAt_keplerNLR2 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : DifferentiableAt ℝ (keplerNLR2 κ k k₁ k₂ k₃) z :=
  diffAt_of_cdo (contDiffOn_keplerNLR2 κ k k₁ k₂ k₃) hz

theorem differentiableAt_keplerNLR3 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : DifferentiableAt ℝ (keplerNLR3 κ k k₁ k₂ k₃) z :=
  diffAt_of_cdo (contDiffOn_keplerNLR3 κ k k₁ k₂ k₃) hz

theorem hasFiberPolyFDeriv_keplerNLR1 (κ k k₁ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLR1 κ k k₁ k₂ k₃) := by
  have heq : keplerNLR1 κ k k₁ k₂ k₃ =
      fun y ↦ keplerRL1 κ k y + keplerNLRPot κ k₁ k₂ k₃ (xCurv κ) y :=
    funext fun y ↦ keplerNLR1_eq_xCurv κ k k₁ k₂ k₃ y
  rw [heq]
  exact (hasFiberPolyFDeriv_keplerRL1 (oct_sub_sph κ) (mem_regularOctantOpen_snd κ)).add
    (hfpf_keplerNLRPot (contDiff_xCurv κ) fun _ _ _ ↦ by simp [xCurv_def])
    (mem_regularOctantOpen_snd κ)

theorem hasFiberPolyFDeriv_keplerNLR2 (κ k k₁ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLR2 κ k k₁ k₂ k₃) := by
  have heq : keplerNLR2 κ k k₁ k₂ k₃ =
      fun y ↦ keplerRL2 κ k y + keplerNLRPot κ k₁ k₂ k₃ (yCurv κ) y :=
    funext fun y ↦ keplerNLR2_eq_yCurv κ k k₁ k₂ k₃ y
  rw [heq]
  exact (hasFiberPolyFDeriv_keplerRL2 (oct_sub_sph κ) (mem_regularOctantOpen_snd κ)).add
    (hfpf_keplerNLRPot (contDiff_yCurv κ) fun _ _ _ ↦ by simp [yCurv_def])
    (mem_regularOctantOpen_snd κ)

theorem hasFiberPolyFDeriv_keplerNLR3 (κ k k₁ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLR3 κ k k₁ k₂ k₃) := by
  have heq : keplerNLR3 κ k k₁ k₂ k₃ =
      fun y ↦ keplerRL3 κ k y + keplerNLRPot κ k₁ k₂ k₃ (zCurv κ) y :=
    funext fun y ↦ keplerNLR3_eq_zCurv κ k k₁ k₂ k₃ y
  rw [heq]
  exact (hasFiberPolyFDeriv_keplerRL3 (oct_sub_sph κ) (mem_regularOctantOpen_snd κ)).add
    (hfpf_keplerNLRPot (contDiff_zCurv κ) fun _ _ _ ↦ by simp [zCurv_def])
    (mem_regularOctantOpen_snd κ)

private theorem cdo_sin_div_coord {κ : ℝ} {coord : PhaseSpace → ℝ} (hc : ContDiff ℝ ∞ coord)
    (hne : ∀ z ∈ regularOctantOpen κ, coord z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z ↦ curvatureSine κ (rCoord z) / coord z) (regularOctantOpen κ) :=
  ((contDiff_curvatureSine κ).comp contDiff_rCoord).contDiffOn.div hc.contDiffOn hne

theorem contDiffOn_keplerNLRad1 (κ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLRad1 κ) (regularOctantOpen κ) :=
  (contDiff_prCoord.contDiffOn.mul ((contDiff_curvatureSine κ).comp contDiff_rCoord).contDiffOn).div
    (contDiff_xCurv κ).contDiffOn xCurv_ne_oct

theorem contDiffOn_keplerNLRad2 (κ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLRad2 κ) (regularOctantOpen κ) :=
  (contDiff_prCoord.contDiffOn.mul ((contDiff_curvatureSine κ).comp contDiff_rCoord).contDiffOn).div
    (contDiff_yCurv κ).contDiffOn yCurv_ne_oct

theorem contDiffOn_keplerNLRad3 (κ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLRad3 κ) (regularOctantOpen κ) :=
  (contDiff_prCoord.contDiffOn.mul ((contDiff_curvatureSine κ).comp contDiff_rCoord).contDiffOn).div
    (contDiff_zCurv κ).contDiffOn zCurv_ne_oct

theorem differentiableAt_keplerNLRad1 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ (keplerNLRad1 κ) z :=
  diffAt_of_cdo (contDiffOn_keplerNLRad1 κ) hz

theorem differentiableAt_keplerNLRad2 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ (keplerNLRad2 κ) z :=
  diffAt_of_cdo (contDiffOn_keplerNLRad2 κ) hz

theorem differentiableAt_keplerNLRad3 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ (keplerNLRad3 κ) z :=
  diffAt_of_cdo (contDiffOn_keplerNLRad3 κ) hz

theorem hasFiberPolyFDeriv_keplerNLRad1 (κ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLRad1 κ) := by
  have heq : keplerNLRad1 κ = fun y ↦ prCoord y * (curvatureSine κ (rCoord y) / xCurv κ y) :=
    funext fun y ↦ by rw [keplerNLRad1_def, mul_div_assoc]
  rw [heq]
  exact (hasFiberPolyFDeriv_prCoord (regularOctantOpen κ)).mul
    (hasFiberPolyFDeriv_of_indep_snd (fun _ hz ↦ diffAt_of_cdo
        (cdo_sin_div_coord (contDiff_xCurv κ) xCurv_ne_oct) (mem_regularOctantOpen.mp hz))
      fun _ _ _ ↦ by simp [xCurv_def])
    (mem_regularOctantOpen_snd κ)

theorem hasFiberPolyFDeriv_keplerNLRad2 (κ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLRad2 κ) := by
  have heq : keplerNLRad2 κ = fun y ↦ prCoord y * (curvatureSine κ (rCoord y) / yCurv κ y) :=
    funext fun y ↦ by rw [keplerNLRad2_def, mul_div_assoc]
  rw [heq]
  exact (hasFiberPolyFDeriv_prCoord (regularOctantOpen κ)).mul
    (hasFiberPolyFDeriv_of_indep_snd (fun _ hz ↦ diffAt_of_cdo
        (cdo_sin_div_coord (contDiff_yCurv κ) yCurv_ne_oct) (mem_regularOctantOpen.mp hz))
      fun _ _ _ ↦ by simp [yCurv_def])
    (mem_regularOctantOpen_snd κ)

theorem hasFiberPolyFDeriv_keplerNLRad3 (κ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLRad3 κ) := by
  have heq : keplerNLRad3 κ = fun y ↦ prCoord y * (curvatureSine κ (rCoord y) / zCurv κ y) :=
    funext fun y ↦ by rw [keplerNLRad3_def, mul_div_assoc]
  rw [heq]
  exact (hasFiberPolyFDeriv_prCoord (regularOctantOpen κ)).mul
    (hasFiberPolyFDeriv_of_indep_snd (fun _ hz ↦ diffAt_of_cdo
        (cdo_sin_div_coord (contDiff_zCurv κ) zCurv_ne_oct) (mem_regularOctantOpen.mp hz))
      fun _ _ _ ↦ by simp [zCurv_def])
    (mem_regularOctantOpen_snd κ)

end SmoothnessAndPoly

/-! ### Coupled Poisson brackets `{R_{jκ}, H_{K123}}` and `{(p_r Sin_κ(r)) / x_{jκ}, H_{K123}}` -/

private structure KeplerNLFrame (κ : ℝ) (z : PhaseSpace) where
  P₁ : PhaseSpace → ℝ
  P₂ : PhaseSpace → ℝ
  P₃ : PhaseSpace → ℝ
  J₁ : PhaseSpace → ℝ
  J₂ : PhaseSpace → ℝ
  J₃ : PhaseSpace → ℝ
  x₁ : PhaseSpace → ℝ
  x₂ : PhaseSpace → ℝ
  x₃ : PhaseSpace → ℝ
  RL₁ : ℝ → PhaseSpace → ℝ
  RL₂ : ℝ → PhaseSpace → ℝ
  RL₃ : ℝ → PhaseSpace → ℝ
  hz : IsRegularOctant κ z
  dRL₁ : ∀ k, DifferentiableAt ℝ (RL₁ k) z
  dRL₂ : ∀ k, DifferentiableAt ℝ (RL₂ k) z
  dRL₃ : ∀ k, DifferentiableAt ℝ (RL₃ k) z
  dx₁ : DifferentiableAt ℝ x₁ z
  dx₂ : DifferentiableAt ℝ x₂ z
  dx₃ : DifferentiableAt ℝ x₃ z
  x₁_ne : x₁ z ≠ 0
  x₂_ne : x₂ z ≠ 0
  x₃_ne : x₃ z ≠ 0
  pb_RL1_K : ∀ k, pb (RL₁ k) (keplerHamiltonian κ k) z = 0
  pb_RL2_K : ∀ k, pb (RL₂ k) (keplerHamiltonian κ k) z = 0
  pb_RL3_K : ∀ k, pb (RL₃ k) (keplerHamiltonian κ k) z = 0
  pb_RL1_x : ∀ k, pb (RL₁ k) x₁ z = prCoord z * curvatureSine κ (rCoord z) - x₁ z * P₁ z ∧
    pb (RL₁ k) x₂ z = x₂ z * P₁ z - 2 * x₁ z * P₂ z ∧
    pb (RL₁ k) x₃ z = x₃ z * P₁ z - 2 * x₁ z * P₃ z
  pb_RL2_x : ∀ k, pb (RL₂ k) x₂ z = prCoord z * curvatureSine κ (rCoord z) - x₂ z * P₂ z ∧
    pb (RL₂ k) x₃ z = x₃ z * P₂ z - 2 * x₂ z * P₃ z ∧
    pb (RL₂ k) x₁ z = x₁ z * P₂ z - 2 * x₂ z * P₁ z
  pb_RL3_x : ∀ k, pb (RL₃ k) x₃ z = prCoord z * curvatureSine κ (rCoord z) - x₃ z * P₃ z ∧
    pb (RL₃ k) x₁ z = x₁ z * P₃ z - 2 * x₃ z * P₁ z ∧
    pb (RL₃ k) x₂ z = x₂ z * P₃ z - 2 * x₃ z * P₂ z
  pb_xx : pb x₁ x₂ z = 0 ∧ pb x₂ x₃ z = 0 ∧ pb x₃ x₁ z = 0
  pb_xr : pb x₁ rCoord z = 0 ∧ pb x₂ rCoord z = 0 ∧ pb x₃ rCoord z = 0
  pb_xpr : pb x₁ prCoord z = curvatureCosine κ (rCoord z) * x₁ z / curvatureSine κ (rCoord z) ∧
    pb x₂ prCoord z = curvatureCosine κ (rCoord z) * x₂ z / curvatureSine κ (rCoord z) ∧
    pb x₃ prCoord z = curvatureCosine κ (rCoord z) * x₃ z / curvatureSine κ (rCoord z)
  pb_xG : pb x₁ (geodesicHamiltonian κ) z =
      curvatureCosine κ (rCoord z) * P₁ z + κ * (x₃ z * J₂ z - x₂ z * J₃ z) ∧
    pb x₂ (geodesicHamiltonian κ) z =
      curvatureCosine κ (rCoord z) * P₂ z + κ * (x₁ z * J₃ z - x₃ z * J₁ z) ∧
    pb x₃ (geodesicHamiltonian κ) z =
      curvatureCosine κ (rCoord z) * P₃ z + κ * (x₂ z * J₁ z - x₁ z * J₂ z)
  x_sq : x₁ z ^ 2 + x₂ z ^ 2 + x₃ z ^ 2 = curvatureSine κ (rCoord z) ^ 2
  xP_sum : x₁ z * P₁ z + x₂ z * P₂ z + x₃ z * P₃ z = prCoord z * curvatureSine κ (rCoord z)
  xJ_sum : x₁ z * J₁ z + x₂ z * J₂ z + x₃ z * J₃ z = 0
  cos_J : curvatureCosine κ (rCoord z) * J₁ z = x₂ z * P₃ z - x₃ z * P₂ z ∧
    curvatureCosine κ (rCoord z) * J₂ z = x₃ z * P₁ z - x₁ z * P₃ z ∧
    curvatureCosine κ (rCoord z) * J₃ z = x₁ z * P₂ z - x₂ z * P₁ z
  J_sq : J₁ z ^ 2 + J₂ z ^ 2 + J₃ z ^ 2 =
    angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2
  H_geod : geodesicHamiltonian κ z = (1 / 2 : ℝ) *
    (P₁ z ^ 2 + P₂ z ^ 2 + P₃ z ^ 2 + κ * (J₁ z ^ 2 + J₂ z ^ 2 + J₃ z ^ 2))
  RL1_val : ∀ k, RL₁ k z =
    (P₂ z * J₃ z - P₃ z * J₂ z) + k * (x₁ z / curvatureSine κ (rCoord z))
  RL2_val : ∀ k, RL₂ k z =
    (P₃ z * J₁ z - P₁ z * J₃ z) + k * (x₂ z / curvatureSine κ (rCoord z))
  RL3_val : ∀ k, RL₃ k z =
    (P₁ z * J₂ z - P₂ z * J₁ z) + k * (x₃ z / curvatureSine κ (rCoord z))

private def KeplerNLFrame.rot {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z) :
    KeplerNLFrame κ z where
  P₁ := f.P₂
  P₂ := f.P₃
  P₃ := f.P₁
  J₁ := f.J₂
  J₂ := f.J₃
  J₃ := f.J₁
  x₁ := f.x₂
  x₂ := f.x₃
  x₃ := f.x₁
  RL₁ := f.RL₂
  RL₂ := f.RL₃
  RL₃ := f.RL₁
  hz := f.hz
  dRL₁ := f.dRL₂
  dRL₂ := f.dRL₃
  dRL₃ := f.dRL₁
  dx₁ := f.dx₂
  dx₂ := f.dx₃
  dx₃ := f.dx₁
  x₁_ne := f.x₂_ne
  x₂_ne := f.x₃_ne
  x₃_ne := f.x₁_ne
  pb_RL1_K := f.pb_RL2_K
  pb_RL2_K := f.pb_RL3_K
  pb_RL3_K := f.pb_RL1_K
  pb_RL1_x := f.pb_RL2_x
  pb_RL2_x := f.pb_RL3_x
  pb_RL3_x := f.pb_RL1_x
  pb_xx := ⟨f.pb_xx.2.1, f.pb_xx.2.2, f.pb_xx.1⟩
  pb_xr := ⟨f.pb_xr.2.1, f.pb_xr.2.2, f.pb_xr.1⟩
  pb_xpr := ⟨f.pb_xpr.2.1, f.pb_xpr.2.2, f.pb_xpr.1⟩
  pb_xG := ⟨f.pb_xG.2.1, f.pb_xG.2.2, f.pb_xG.1⟩
  x_sq := by linarith [f.x_sq]
  xP_sum := by linarith [f.xP_sum]
  xJ_sum := by linarith [f.xJ_sum]
  cos_J := ⟨f.cos_J.2.1, f.cos_J.2.2, f.cos_J.1⟩
  J_sq := by linarith [f.J_sq]
  H_geod := by linear_combination f.H_geod
  RL1_val := f.RL2_val
  RL2_val := f.RL3_val
  RL3_val := f.RL1_val

private def KeplerNLFrame.W {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z) (k₁ k₂ k₃ : ℝ)
    (y : PhaseSpace) : ℝ :=
  k₁ / f.x₁ y ^ 2 + k₂ / f.x₂ y ^ 2 + k₃ / f.x₃ y ^ 2

private theorem KeplerNLFrame.dW {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z)
    (k₁ k₂ k₃ : ℝ) : DifferentiableAt ℝ (f.W k₁ k₂ k₃) z :=
  (((hasDerivAt_div_sq k₁ f.x₁_ne).comp_hasFDerivAt z f.dx₁.hasFDerivAt).differentiableAt.fun_add
    ((hasDerivAt_div_sq k₂ f.x₂_ne).comp_hasFDerivAt z
      f.dx₂.hasFDerivAt).differentiableAt).fun_add
    ((hasDerivAt_div_sq k₃ f.x₃_ne).comp_hasFDerivAt z f.dx₃.hasFDerivAt).differentiableAt

private theorem KeplerNLFrame.pb_W_left {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z)
    (k₁ k₂ k₃ : ℝ) (G : PhaseSpace → ℝ) :
    pb (f.W k₁ k₂ k₃) G z =
      (-2 * k₁ / f.x₁ z ^ 3) * pb f.x₁ G z +
        (-2 * k₂ / f.x₂ z ^ 3) * pb f.x₂ G z +
        (-2 * k₃ / f.x₃ z ^ 3) * pb f.x₃ G z := by
  have hd1 : DifferentiableAt ℝ (fun y ↦ k₁ / f.x₁ y ^ 2) z :=
    ((hasDerivAt_div_sq k₁ f.x₁_ne).comp_hasFDerivAt z f.dx₁.hasFDerivAt).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y ↦ k₂ / f.x₂ y ^ 2) z :=
    ((hasDerivAt_div_sq k₂ f.x₂_ne).comp_hasFDerivAt z f.dx₂.hasFDerivAt).differentiableAt
  have hd3 : DifferentiableAt ℝ (fun y ↦ k₃ / f.x₃ y ^ 2) z :=
    ((hasDerivAt_div_sq k₃ f.x₃_ne).comp_hasFDerivAt z f.dx₃.hasFDerivAt).differentiableAt
  have hW : f.W k₁ k₂ k₃ = fun y ↦ (k₁ / f.x₁ y ^ 2 + k₂ / f.x₂ y ^ 2) + k₃ / f.x₃ y ^ 2 := rfl
  rw [hW, pb_add_left G (hd1.fun_add hd2) hd3, pb_add_left G hd1 hd2,
    pb_comp_left G (hasDerivAt_div_sq k₁ f.x₁_ne) f.dx₁,
    pb_comp_left G (hasDerivAt_div_sq k₂ f.x₂_ne) f.dx₂,
    pb_comp_left G (hasDerivAt_div_sq k₃ f.x₃_ne) f.dx₃]

private theorem KeplerNLFrame.pb_W_right {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z)
    (F : PhaseSpace → ℝ) (k₁ k₂ k₃ : ℝ) :
    pb F (f.W k₁ k₂ k₃) z =
      (-2 * k₁ / f.x₁ z ^ 3) * pb F f.x₁ z +
        (-2 * k₂ / f.x₂ z ^ 3) * pb F f.x₂ z +
        (-2 * k₃ / f.x₃ z ^ 3) * pb F f.x₃ z := by
  rw [pb_comm F, f.pb_W_left k₁ k₂ k₃ F, pb_comm f.x₁, pb_comm f.x₂, pb_comm f.x₃]
  ring

private theorem KeplerNLFrame.cos_pb_x1_G {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z) :
    curvatureCosine κ (rCoord z) * pb f.x₁ (geodesicHamiltonian κ) z =
      f.P₁ z - κ * f.x₁ z * (prCoord z * curvatureSine κ (rCoord z)) := by
  have h0 := curvCos_sq κ (rCoord z)
  rw [f.pb_xG.1]
  linear_combination
    f.P₁ z * h0 + κ * f.P₁ z * f.x_sq - κ * f.x₁ z * f.xP_sum +
      κ * f.x₃ z * f.cos_J.2.1 - κ * f.x₂ z * f.cos_J.2.2

private theorem KeplerNLFrame.cos_pb_x2_G {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z) :
    curvatureCosine κ (rCoord z) * pb f.x₂ (geodesicHamiltonian κ) z =
      f.P₂ z - κ * f.x₂ z * (prCoord z * curvatureSine κ (rCoord z)) :=
  f.rot.cos_pb_x1_G

private theorem KeplerNLFrame.cos_pb_x3_G {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z) :
    curvatureCosine κ (rCoord z) * pb f.x₃ (geodesicHamiltonian κ) z =
      f.P₃ z - κ * f.x₃ z * (prCoord z * curvatureSine κ (rCoord z)) :=
  f.rot.rot.cos_pb_x1_G

private theorem KeplerNLFrame.pb_R1_H {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z)
    (k k₁ k₂ k₃ : ℝ) :
    pb (fun y ↦ f.RL₁ k y + 2 * curvatureCosine κ (rCoord y) * f.x₁ y * f.W k₁ k₂ k₃ y)
      (fun y ↦ keplerHamiltonian κ k y + f.W k₁ k₂ k₃ y) z =
      -2 * k₁ * (1 / f.x₁ z ^ 2) * (prCoord z * curvatureSine κ (rCoord z) / f.x₁ z) := by
  have hs := (isRegularSpherical_iff.mp f.hz.isRegularSpherical).1
  have dC := differentiableAt_curvatureCosine_rCoord κ z
  have dCx1 : DifferentiableAt ℝ (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y) z :=
    (dC.const_mul 2).fun_mul f.dx₁
  have dP : DifferentiableAt ℝ
      (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y * f.W k₁ k₂ k₃ y) z :=
    dCx1.fun_mul (f.dW k₁ k₂ k₃)
  have dHK := differentiableAt_keplerHamiltonian (k := k) f.hz.isRegularSpherical
  have dG := differentiableAt_geodesicHamiltonian f.hz.isRegularSpherical
  have dcot := (differentiableAt_curvatureCotangent_rCoord hs).const_mul k
  have pbCr : pb (fun y ↦ curvatureCosine κ (rCoord y)) rCoord z = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_rCoord z)]
    ring
  have pbCW : pb (fun y ↦ curvatureCosine κ (rCoord y)) (f.W k₁ k₂ k₃) z = 0 := by
    rw [f.pb_W_right, pb_comp_left _ (hasDerivAt_curvatureCosine κ (rCoord z))
        (hasFDerivAt_rCoord z).differentiableAt,
      pb_comp_left _ (hasDerivAt_curvatureCosine κ (rCoord z))
        (hasFDerivAt_rCoord z).differentiableAt,
      pb_comp_left _ (hasDerivAt_curvatureCosine κ (rCoord z))
        (hasFDerivAt_rCoord z).differentiableAt,
      pb_comm rCoord f.x₁, f.pb_xr.1, pb_comm rCoord f.x₂, f.pb_xr.2.1,
      pb_comm rCoord f.x₃, f.pb_xr.2.2]
    ring
  have pbWcot : pb (f.W k₁ k₂ k₃) (fun y ↦ curvatureCotangent κ (rCoord y)) z = 0 := by
    rw [pb_comp_right _ (hasDerivAt_curvatureCotangent hs)
        (hasFDerivAt_rCoord z).differentiableAt,
      f.pb_W_left, f.pb_xr.1, f.pb_xr.2.1, f.pb_xr.2.2]
    ring
  have pbx1W : pb f.x₁ (f.W k₁ k₂ k₃) z = 0 := by
    rw [f.pb_W_right, pb_self, f.pb_xx.1, pb_comm f.x₁ f.x₃, f.pb_xx.2.2]; ring
  have pbCx1W : pb (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y) (f.W k₁ k₂ k₃) z = 0 := by
    rw [pb_mul_left _ (dC.const_mul 2) f.dx₁, pb_const_mul_left, pbCW, pbx1W]; ring
  have pbPW : pb (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y * f.W k₁ k₂ k₃ y)
      (f.W k₁ k₂ k₃) z = 0 := by
    rw [pb_mul_left _ dCx1 (f.dW k₁ k₂ k₃), pbCx1W, pb_self]; ring
  have pbPK : pb (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y * f.W k₁ k₂ k₃ y)
      (keplerHamiltonian κ k) z =
      pb (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y * f.W k₁ k₂ k₃ y)
        (geodesicHamiltonian κ) z := by
    have heq : keplerHamiltonian κ k =
        fun y ↦ geodesicHamiltonian κ y + k * curvatureCotangent κ (rCoord y) :=
      funext fun y ↦ by rw [keplerHamiltonian_def, keplerPotential_eq_mul_cot]
    have pbc : pb (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y)
        (fun y ↦ curvatureCotangent κ (rCoord y)) z = 0 := by
      rw [pb_comp_right _ (hasDerivAt_curvatureCotangent hs)
          (hasFDerivAt_rCoord z).differentiableAt,
        pb_mul_left _ (dC.const_mul 2) f.dx₁, pb_const_mul_left, pbCr, f.pb_xr.1]
      ring
    have hcot0 : pb (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y * f.W k₁ k₂ k₃ y)
        (fun y ↦ curvatureCotangent κ (rCoord y)) z = 0 := by
      rw [pb_mul_left _ dCx1 (f.dW k₁ k₂ k₃), pbc, pbWcot]; ring
    rw [heq, pb_add_right _ dG dcot, pb_const_mul_right, hcot0]
    ring
  have pbPG : pb (fun y ↦ 2 * curvatureCosine κ (rCoord y) * f.x₁ y * f.W k₁ k₂ k₃ y)
      (geodesicHamiltonian κ) z =
      2 * (curvatureCosine κ (rCoord z) * pb f.x₁ (geodesicHamiltonian κ) z) * f.W k₁ k₂ k₃ z +
        2 * pb (fun y ↦ curvatureCosine κ (rCoord y)) (geodesicHamiltonian κ) z * f.x₁ z *
          f.W k₁ k₂ k₃ z +
        2 * f.x₁ z *
          (curvatureCosine κ (rCoord z) * pb (f.W k₁ k₂ k₃) (geodesicHamiltonian κ) z) := by
    rw [pb_mul_left _ dCx1 (f.dW k₁ k₂ k₃), pb_mul_left _ (dC.const_mul 2) f.dx₁,
      pb_const_mul_left]
    ring
  have hCW : curvatureCosine κ (rCoord z) * pb (f.W k₁ k₂ k₃) (geodesicHamiltonian κ) z =
      (-2 * k₁ / f.x₁ z ^ 3) * (curvatureCosine κ (rCoord z) * pb f.x₁ (geodesicHamiltonian κ) z) +
        (-2 * k₂ / f.x₂ z ^ 3) *
          (curvatureCosine κ (rCoord z) * pb f.x₂ (geodesicHamiltonian κ) z) +
        (-2 * k₃ / f.x₃ z ^ 3) *
          (curvatureCosine κ (rCoord z) * pb f.x₃ (geodesicHamiltonian κ) z) := by
    rw [f.pb_W_left, mul_add, mul_add, mul_left_comm (curvatureCosine κ (rCoord z)),
      mul_left_comm (curvatureCosine κ (rCoord z)), mul_left_comm (curvatureCosine κ (rCoord z))]
  rw [pb_add_left _ (f.dRL₁ k) dP, pb_add_right _ dHK (f.dW k₁ k₂ k₃),
    pb_add_right _ dHK (f.dW k₁ k₂ k₃), f.pb_RL1_K k, pbPW, pbPK, pbPG,
    pb_curvatureCosine_geodesicHamiltonian f.hz.isRegularSpherical, hCW,
    f.pb_W_right (f.RL₁ k) k₁ k₂ k₃, (f.pb_RL1_x k).1, (f.pb_RL1_x k).2.1, (f.pb_RL1_x k).2.2,
    f.cos_pb_x1_G, f.cos_pb_x2_G, f.cos_pb_x3_G]
  dsimp only [KeplerNLFrame.W]
  have hx1 := f.x₁_ne; have hx2 := f.x₂_ne; have hx3 := f.x₃_ne
  field_simp [hx1, hx2, hx3]
  ring

private theorem KeplerNLFrame.pb_prS_K {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z) (k : ℝ) :
    f.x₁ z * pb (fun y ↦ prCoord y * curvatureSine κ (rCoord y)) (keplerHamiltonian κ k) z -
      prCoord z * curvatureSine κ (rCoord z) * pb f.x₁ (keplerHamiltonian κ k) z =
      f.RL₁ k z := by
  have hs := (isRegularSpherical_iff.mp f.hz.isRegularSpherical).1
  have hθ := (isRegularSpherical_iff.mp f.hz.isRegularSpherical).2
  have dpr := (hasFDerivAt_prCoord z).differentiableAt
  have dS := differentiableAt_curvatureSine_rCoord κ z
  have dG := differentiableAt_geodesicHamiltonian f.hz.isRegularSpherical
  have dcot := (differentiableAt_curvatureCotangent_rCoord hs).const_mul k
  have heq : keplerHamiltonian κ k =
      fun y ↦ geodesicHamiltonian κ y + k * curvatureCotangent κ (rCoord y) :=
    funext fun y ↦ by rw [keplerHamiltonian_def, keplerPotential_eq_mul_cot]
  have pbS_K : pb (fun y ↦ curvatureSine κ (rCoord y)) (keplerHamiltonian κ k) z =
      prCoord z * curvatureCosine κ (rCoord z) := by
    have pbScot : pb (fun y ↦ curvatureSine κ (rCoord y))
        (fun y ↦ curvatureCotangent κ (rCoord y)) z = 0 := by
      rw [pb_comp_left _ (hasDerivAt_curvatureSine κ (rCoord z))
          (hasFDerivAt_rCoord z).differentiableAt,
        pb_comp_right _ (hasDerivAt_curvatureCotangent hs)
          (hasFDerivAt_rCoord z).differentiableAt,
        pb_self]
      ring
    rw [heq, pb_add_right _ dG dcot,
      pb_curvatureSine_geodesicHamiltonian f.hz.isRegularSpherical, pb_const_mul_right, pbScot]
    ring
  have pb_x1_K : pb f.x₁ (keplerHamiltonian κ k) z = pb f.x₁ (geodesicHamiltonian κ) z := by
    have pbcot : pb f.x₁ (fun y ↦ curvatureCotangent κ (rCoord y)) z = 0 := by
      rw [pb_comp_right _ (hasDerivAt_curvatureCotangent hs)
          (hasFDerivAt_rCoord z).differentiableAt, f.pb_xr.1]
      ring
    rw [heq, pb_add_right _ dG dcot, pb_const_mul_right, pbcot]
    ring
  have hprS : pb (fun y ↦ prCoord y * curvatureSine κ (rCoord y)) (keplerHamiltonian κ k) z =
      prCoord z ^ 2 * curvatureCosine κ (rCoord z) +
        (curvatureCosine κ (rCoord z) / curvatureSine κ (rCoord z) ^ 2) *
          (f.J₁ z ^ 2 + f.J₂ z ^ 2 + f.J₃ z ^ 2) +
        k / curvatureSine κ (rCoord z) := by
    rw [pb_mul_left _ dpr dS, pbS_K, pb_prCoord_keplerHamiltonian f.hz.isRegularSpherical, ← f.J_sq]
    field_simp [hs]; ring
  have hpr_sq : prCoord z ^ 2 + (f.J₁ z ^ 2 + f.J₂ z ^ 2 + f.J₃ z ^ 2) /
      curvatureSine κ (rCoord z) ^ 2 =
      f.P₁ z ^ 2 + f.P₂ z ^ 2 + f.P₃ z ^ 2 + κ * (f.J₁ z ^ 2 + f.J₂ z ^ 2 + f.J₃ z ^ 2) := by
    have hgd := geodesicHamiltonian_def κ z
    rw [f.H_geod, ← angMomJ_sq_sum hθ, ← f.J_sq] at hgd
    field_simp [hs] at hgd ⊢; linarith
  have h0 := curvCos_sq κ (rCoord z)
  rw [hprS, pb_x1_K, f.pb_xG.1, f.RL1_val k]
  have hlin : f.x₁ z * (curvatureCosine κ (rCoord z) *
        (prCoord z ^ 2 + (f.J₁ z ^ 2 + f.J₂ z ^ 2 + f.J₃ z ^ 2) /
          curvatureSine κ (rCoord z) ^ 2)) -
      prCoord z * curvatureSine κ (rCoord z) *
        (curvatureCosine κ (rCoord z) * f.P₁ z + κ * (f.x₃ z * f.J₂ z - f.x₂ z * f.J₃ z)) =
      f.P₂ z * f.J₃ z - f.P₃ z * f.J₂ z := by
    rw [hpr_sq]
    linear_combination
      (f.P₂ z * f.J₃ z - f.P₃ z * f.J₂ z) * h0 +
      κ * (f.P₂ z * f.J₃ z - f.P₃ z * f.J₂ z) * f.x_sq -
      curvatureCosine κ (rCoord z) * f.P₂ z * f.cos_J.2.2 +
      curvatureCosine κ (rCoord z) * f.P₃ z * f.cos_J.2.1 +
      (curvatureCosine κ (rCoord z) * f.P₁ z +
        κ * (f.x₃ z * f.J₂ z - f.x₂ z * f.J₃ z)) * f.xP_sum +
      κ * f.x₁ z * f.J₁ z * f.cos_J.1 +
      κ * f.x₁ z * f.J₂ z * f.cos_J.2.1 +
      κ * f.x₁ z * f.J₃ z * f.cos_J.2.2 +
      κ * (f.x₂ z * f.P₃ z - f.x₃ z * f.P₂ z) * f.xJ_sum
  field_simp [hs] at hlin ⊢
  linear_combination hlin

private theorem KeplerNLFrame.pb_rad1_H {κ : ℝ} {z : PhaseSpace} (f : KeplerNLFrame κ z)
    (k k₁ k₂ k₃ : ℝ) :
    pb (fun y ↦ prCoord y * curvatureSine κ (rCoord y) / f.x₁ y)
      (fun y ↦ keplerHamiltonian κ k y + f.W k₁ k₂ k₃ y) z =
      (1 / f.x₁ z ^ 2) *
        (f.RL₁ k z + 2 * curvatureCosine κ (rCoord z) * f.x₁ z * f.W k₁ k₂ k₃ z) := by
  have hs := (isRegularSpherical_iff.mp f.hz.isRegularSpherical).1
  have dpr := (hasFDerivAt_prCoord z).differentiableAt
  have dS := differentiableAt_curvatureSine_rCoord κ z
  have dprS : DifferentiableAt ℝ (fun y ↦ prCoord y * curvatureSine κ (rCoord y)) z := dpr.mul dS
  have dHK := differentiableAt_keplerHamiltonian (k := k) f.hz.isRegularSpherical
  have pb_prS_W : pb (fun y ↦ prCoord y * curvatureSine κ (rCoord y)) (f.W k₁ k₂ k₃) z =
      2 * curvatureCosine κ (rCoord z) * f.W k₁ k₂ k₃ z := by
    have pbSW : pb (fun y ↦ curvatureSine κ (rCoord y)) (f.W k₁ k₂ k₃) z = 0 := by
      rw [f.pb_W_right, pb_comp_left _ (hasDerivAt_curvatureSine κ (rCoord z))
          (hasFDerivAt_rCoord z).differentiableAt,
        pb_comp_left _ (hasDerivAt_curvatureSine κ (rCoord z))
          (hasFDerivAt_rCoord z).differentiableAt,
        pb_comp_left _ (hasDerivAt_curvatureSine κ (rCoord z))
          (hasFDerivAt_rCoord z).differentiableAt,
        pb_comm rCoord f.x₁, f.pb_xr.1, pb_comm rCoord f.x₂, f.pb_xr.2.1,
        pb_comm rCoord f.x₃, f.pb_xr.2.2]
      ring
    have pbprW : pb prCoord (f.W k₁ k₂ k₃) z =
        2 * (curvatureCosine κ (rCoord z) / curvatureSine κ (rCoord z)) * f.W k₁ k₂ k₃ z := by
      rw [f.pb_W_right, pb_comm prCoord f.x₁, f.pb_xpr.1, pb_comm prCoord f.x₂, f.pb_xpr.2.1,
        pb_comm prCoord f.x₃, f.pb_xpr.2.2]
      dsimp only [KeplerNLFrame.W]
      have hx1 := f.x₁_ne; have hx2 := f.x₂_ne; have hx3 := f.x₃_ne
      field_simp [hx1, hx2, hx3, hs]
    rw [pb_mul_left _ dpr dS, pbSW, pbprW]
    field_simp [hs]; ring
  have pbx1_W : pb f.x₁ (f.W k₁ k₂ k₃) z = 0 := by
    rw [f.pb_W_right, pb_self, f.pb_xx.1, pb_comm f.x₁ f.x₃, f.pb_xx.2.2]; ring
  rw [pb_add_right _ dHK (f.dW k₁ k₂ k₃), pb_div_left _ dprS f.dx₁ f.x₁_ne,
    pb_div_left _ dprS f.dx₁ f.x₁_ne, pb_prS_W, pbx1_W, mul_comm (pb _ _ z) (f.x₁ z),
    f.pb_prS_K k]
  have hx1 := f.x₁_ne
  field_simp [hx1]; ring

private def nlFrame {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) : KeplerNLFrame κ z :=
  have hsph := hz.isRegularSpherical
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hsph
  { P₁ := noetherP1 κ
    P₂ := noetherP2 κ
    P₃ := noetherP3 κ
    J₁ := angMomJ1
    J₂ := angMomJ2
    J₃ := angMomJ3
    x₁ := xCurv κ
    x₂ := yCurv κ
    x₃ := zCurv κ
    RL₁ := fun k ↦ keplerRL1 κ k
    RL₂ := fun k ↦ keplerRL2 κ k
    RL₃ := fun k ↦ keplerRL3 κ k
    hz := hz
    dRL₁ := fun _ ↦ differentiableAt_keplerRL1 hsph
    dRL₂ := fun _ ↦ differentiableAt_keplerRL2 hsph
    dRL₃ := fun _ ↦ differentiableAt_keplerRL3 hsph
    dx₁ := differentiableAt_xCurv κ z
    dx₂ := differentiableAt_yCurv κ z
    dx₃ := differentiableAt_zCurv κ z
    x₁_ne := hz.xCurv_ne_zero
    x₂_ne := hz.yCurv_ne_zero
    x₃_ne := hz.zCurv_ne_zero
    pb_RL1_K := fun _ ↦ pb_keplerRL1_keplerHamiltonian hsph
    pb_RL2_K := fun _ ↦ pb_keplerRL2_keplerHamiltonian hsph
    pb_RL3_K := fun _ ↦ pb_keplerRL3_keplerHamiltonian hsph
    pb_RL1_x := fun _ ↦ pb_keplerRL1_curvCoords hsph
    pb_RL2_x := fun _ ↦ pb_keplerRL2_curvCoords hsph
    pb_RL3_x := fun _ ↦ pb_keplerRL3_curvCoords hsph
    pb_xx := ⟨by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_yCurv κ z)]; ring,
      by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_zCurv κ z)]; ring,
      by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_xCurv κ z)]; ring⟩
    pb_xr := ⟨by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_rCoord z)]; ring,
      by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_rCoord z)]; ring,
      by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_rCoord z)]; ring⟩
    pb_xpr := ⟨pb_xCurv_prCoord hs, pb_yCurv_prCoord hs, pb_zCurv_prCoord hs⟩
    pb_xG := ⟨pb_xCurv_geodesicHamiltonian hsph, pb_yCurv_geodesicHamiltonian hsph,
      pb_zCurv_geodesicHamiltonian hsph⟩
    x_sq := xCurv_sq_add_yCurv_sq_add_zCurv_sq κ z
    xP_sum := xCurv_mul_noetherP_sum hsph
    xJ_sum := xCurv_mul_angMomJ_sum κ hθ
    cos_J := ⟨cos_mul_angMomJ1 hsph, cos_mul_angMomJ2 hsph, cos_mul_angMomJ3 hsph⟩
    J_sq := rfl
    H_geod := geodesicHamiltonian_eq_noether_sq hsph
    RL1_val := fun k ↦ by
      rw [keplerRL1_def, xCurv_def]; field_simp [hs]
    RL2_val := fun k ↦ by
      rw [keplerRL2_def, yCurv_def]; field_simp [hs]
    RL3_val := fun k ↦ by
      rw [keplerRL3_def, zCurv_def]; field_simp [hs] }

private theorem HNL_eq_frame {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    keplerNLHamiltonian κ k k₁ k₂ k₃ =
      fun y ↦ keplerHamiltonian κ k y + (nlFrame hz).W k₁ k₂ k₃ y :=
  funext fun y ↦ keplerNLHamiltonian_def κ k k₁ k₂ k₃ y

private theorem HNL_eq_rot_frame {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    keplerNLHamiltonian κ k k₁ k₂ k₃ =
      fun y ↦ keplerHamiltonian κ k y + (nlFrame hz).rot.W k₂ k₃ k₁ y :=
  funext fun y ↦ by
    rw [keplerNLHamiltonian_def]
    dsimp [KeplerNLFrame.W, KeplerNLFrame.rot, nlFrame]
    ring

private theorem HNL_eq_rot2_frame {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    keplerNLHamiltonian κ k k₁ k₂ k₃ =
      fun y ↦ keplerHamiltonian κ k y + (nlFrame hz).rot.rot.W k₃ k₁ k₂ y :=
  funext fun y ↦ by
    rw [keplerNLHamiltonian_def]
    dsimp [KeplerNLFrame.W, KeplerNLFrame.rot, nlFrame]
    ring

/-- Coupled bracket `{R_{1κ}, H_{K123}(κ)} = -2 k₁ (1 / x_κ²) ((p_r Sin_κ(r)) / x_κ)`. -/
theorem pb_keplerNLR1_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLR1 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      -2 * k₁ * (1 / xCurv κ z ^ 2) * keplerNLRad1 κ z := by
  have heq : keplerNLR1 κ k k₁ k₂ k₃ = fun y ↦ (nlFrame hz).RL₁ k y +
      2 * curvatureCosine κ (rCoord y) * (nlFrame hz).x₁ y * (nlFrame hz).W k₁ k₂ k₃ y :=
    funext fun y ↦ keplerNLR1_eq_xCurv κ k k₁ k₂ k₃ y
  rw [heq, HNL_eq_frame hz]
  exact (nlFrame hz).pb_R1_H k k₁ k₂ k₃

/-- Coupled bracket `{R_{2κ}, H_{K123}(κ)} = -2 k₂ (1 / y_κ²) ((p_r Sin_κ(r)) / y_κ)`. -/
theorem pb_keplerNLR2_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLR2 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      -2 * k₂ * (1 / yCurv κ z ^ 2) * keplerNLRad2 κ z := by
  have heq : keplerNLR2 κ k k₁ k₂ k₃ = fun y ↦ (nlFrame hz).rot.RL₁ k y +
      2 * curvatureCosine κ (rCoord y) * (nlFrame hz).rot.x₁ y *
        (nlFrame hz).rot.W k₂ k₃ k₁ y :=
    funext fun y ↦ by
      rw [keplerNLR2_eq_yCurv]
      dsimp [KeplerNLFrame.W, KeplerNLFrame.rot, nlFrame]
      ring
  rw [heq, HNL_eq_rot_frame hz]
  exact (nlFrame hz).rot.pb_R1_H k k₂ k₃ k₁

/-- Coupled bracket `{R_{3κ}, H_{K123}(κ)} = -2 k₃ (1 / z_κ²) ((p_r Sin_κ(r)) / z_κ)`. -/
theorem pb_keplerNLR3_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLR3 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      -2 * k₃ * (1 / zCurv κ z ^ 2) * keplerNLRad3 κ z := by
  have heq : keplerNLR3 κ k k₁ k₂ k₃ = fun y ↦ (nlFrame hz).rot.rot.RL₁ k y +
      2 * curvatureCosine κ (rCoord y) * (nlFrame hz).rot.rot.x₁ y *
        (nlFrame hz).rot.rot.W k₃ k₁ k₂ y :=
    funext fun y ↦ by
      rw [keplerNLR3_eq_zCurv]
      dsimp [KeplerNLFrame.W, KeplerNLFrame.rot, nlFrame]
      ring
  rw [heq, HNL_eq_rot2_frame hz]
  exact (nlFrame hz).rot.rot.pb_R1_H k k₃ k₁ k₂

/-- When `k₁ = 0`, `R_{1κ}` Poisson-commutes with `H_{K123}(κ)`. -/
theorem pb_keplerNLR1_keplerNLHamiltonian_of_zero {κ k k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLR1 κ k 0 k₂ k₃) (keplerNLHamiltonian κ k 0 k₂ k₃) z = 0 := by
  simp [pb_keplerNLR1_keplerNLHamiltonian hz]

/-- When `k₂ = 0`, `R_{2κ}` Poisson-commutes with `H_{K123}(κ)`. -/
theorem pb_keplerNLR2_keplerNLHamiltonian_of_zero {κ k k₁ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLR2 κ k k₁ 0 k₃) (keplerNLHamiltonian κ k k₁ 0 k₃) z = 0 := by
  simp [pb_keplerNLR2_keplerNLHamiltonian hz]

/-- When `k₃ = 0`, `R_{3κ}` Poisson-commutes with `H_{K123}(κ)`. -/
theorem pb_keplerNLR3_keplerNLHamiltonian_of_zero {κ k k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLR3 κ k k₁ k₂ 0) (keplerNLHamiltonian κ k k₁ k₂ 0) z = 0 := by
  simp [pb_keplerNLR3_keplerNLHamiltonian hz]

/-- Coupled bracket `{(p_r Sin_κ(r)) / x_κ, H_{K123}(κ)} = (1 / x_κ²) R_{1κ}`. -/
theorem pb_keplerNLRad1_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLRad1 κ) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      (1 / xCurv κ z ^ 2) * keplerNLR1 κ k k₁ k₂ k₃ z := by
  have heq : keplerNLRad1 κ =
      fun y ↦ prCoord y * curvatureSine κ (rCoord y) / (nlFrame hz).x₁ y :=
    funext fun y ↦ keplerNLRad1_def κ y
  rw [heq, HNL_eq_frame hz, keplerNLR1_eq_xCurv]
  exact (nlFrame hz).pb_rad1_H k k₁ k₂ k₃

/-- Coupled bracket `{(p_r Sin_κ(r)) / y_κ, H_{K123}(κ)} = (1 / y_κ²) R_{2κ}`. -/
theorem pb_keplerNLRad2_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLRad2 κ) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      (1 / yCurv κ z ^ 2) * keplerNLR2 κ k k₁ k₂ k₃ z := by
  have heq : keplerNLRad2 κ =
      fun y ↦ prCoord y * curvatureSine κ (rCoord y) / (nlFrame hz).rot.x₁ y :=
    funext fun y ↦ keplerNLRad2_def κ y
  rw [heq, HNL_eq_rot_frame hz, keplerNLR2_eq_yCurv]
  simpa [KeplerNLFrame.W, KeplerNLFrame.rot, nlFrame, add_assoc, add_left_comm, add_comm] using
    (nlFrame hz).rot.pb_rad1_H k k₂ k₃ k₁

/-- Coupled bracket `{(p_r Sin_κ(r)) / z_κ, H_{K123}(κ)} = (1 / z_κ²) R_{3κ}`. -/
theorem pb_keplerNLRad3_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLRad3 κ) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      (1 / zCurv κ z ^ 2) * keplerNLR3 κ k k₁ k₂ k₃ z := by
  have heq : keplerNLRad3 κ =
      fun y ↦ prCoord y * curvatureSine κ (rCoord y) / (nlFrame hz).rot.rot.x₁ y :=
    funext fun y ↦ keplerNLRad3_def κ y
  rw [heq, HNL_eq_rot2_frame hz, keplerNLR3_eq_zCurv]
  simpa [KeplerNLFrame.W, KeplerNLFrame.rot, nlFrame, add_assoc, add_left_comm, add_comm] using
    (nlFrame hz).rot.rot.pb_rad1_H k k₃ k₁ k₂

end Papers.arxiv_2109_03716
