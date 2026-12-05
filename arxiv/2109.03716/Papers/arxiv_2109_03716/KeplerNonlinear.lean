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

public import Papers.arxiv_2109_03716.KeplerSuperintegrability
public import Papers.arxiv_2109_03716.SmorodinskyWinternitzSuper
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curved Kepler Problem with Nonlinear Terms: Hamiltonian and Angular Integrability

Curvature-dependent Kepler Hamiltonian `H_{K123}(κ)` with three inverse-square nonlinear terms
`k₁ / x_κ² + k₂ / y_κ² + k₃ / z_κ²`, specializations (`κ = 1, 0, -1`), Euclidean `κ → 0` limit,
non-conservation of angular momentum `(J₁, J₂, J₃)`, and conservation and Liouville integrability of
the Smorodinsky–Winternitz angular integrals `(K_{J1}, K_{J2}, K_{J3})` on `regularOctantOpen κ`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.keplerNLHamiltonian`, `keplerNLHamiltonian_def`,
  `keplerNLHamiltonian_eq`, `keplerNLHamiltonian_one`, `keplerNLHamiltonian_zero`,
  `keplerNLHamiltonian_neg_one`, `tendsto_keplerNLHamiltonian_zero`,
  `differentiableAt_keplerNLHamiltonian`, `contDiffOn_keplerNLHamiltonian`,
  `hasFiberPolyFDeriv_keplerNLHamiltonian`.
* Non-conservation of angular momenta: `pb_angMomJ1_keplerNLHamiltonian`..`3`,
  `pb_angMomJ1_keplerNLHamiltonian_ne_zero`..`3`.
* Quadratic angular integrals and Liouville triples: `pb_swKJ1_keplerNLHamiltonian`..`3`,
  `isFirstIntegral_swKJ1_keplerNL`..`3`, `isIntegrableSystem_keplerNL_1`..`3`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 4.2 (``, angular-momentum non-conservation,
  quadratic angular integrals `K_{Ji}`, and Liouville triples
  `(H_{K123}(κ), K_{Ji}, K_{Jj} + K_{Jk})`) and Section 5 (Euclidean limit of `H_{K123}(κ)`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### Hamiltonian, specializations, Euclidean limit, and regularity -/

/-- Curvature-dependent Kepler Hamiltonian with three inverse-square nonlinear terms:
`H_{K123}(κ) = H_K(κ) + (k₁ / x_κ² + k₂ / y_κ² + k₃ / z_κ²)`. -/
def keplerNLHamiltonian (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  keplerHamiltonian κ k z + (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2)

/-- Unfolding formula for `keplerNLHamiltonian`. -/
theorem keplerNLHamiltonian_def (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLHamiltonian κ k k₁ k₂ k₃ z =
      keplerHamiltonian κ k z +
        (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by rfl

/-- Explicit geodesic spherical coordinate expression for `keplerNLHamiltonian`. -/
theorem keplerNLHamiltonian_eq (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLHamiltonian κ k k₁ k₂ k₃ z =
      (1 / 2) * (prCoord z ^ 2 + (1 / curvatureSine κ (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      k / curvatureTangent κ (rCoord z) +
      (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by
  rw [keplerNLHamiltonian_def, keplerHamiltonian_eq]

/-- Unit-sphere (`κ = 1`) Kepler Hamiltonian with nonlinear terms. -/
theorem keplerNLHamiltonian_one (k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLHamiltonian 1 k k₁ k₂ k₃ z =
      (1 / 2) * (prCoord z ^ 2 + (1 / sin (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      k / tan (rCoord z) +
      (k₁ / (sin (rCoord z) * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
        k₂ / (sin (rCoord z) * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
        k₃ / (sin (rCoord z) * cos (thetaCoord z)) ^ 2) := by
  rw [keplerNLHamiltonian_def, keplerHamiltonian_one, xCurv_def, yCurv_def, zCurv_def,
    curvatureSine_of_pos one_pos]
  simp

/-- Euclidean (`κ = 0`) Kepler Hamiltonian with nonlinear terms. -/
theorem keplerNLHamiltonian_zero (k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLHamiltonian 0 k k₁ k₂ k₃ z =
      (1 / 2) * (prCoord z ^ 2 + (1 / rCoord z ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      k / rCoord z +
      (k₁ / (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
        k₂ / (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
        k₃ / (rCoord z * cos (thetaCoord z)) ^ 2) := by
  simp [keplerNLHamiltonian_def, keplerHamiltonian_zero]

/-- Unit-Lobachevsky (`κ = -1`) Kepler Hamiltonian with nonlinear terms. -/
theorem keplerNLHamiltonian_neg_one (k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLHamiltonian (-1) k k₁ k₂ k₃ z =
      (1 / 2) * (prCoord z ^ 2 + (1 / sinh (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      k / tanh (rCoord z) +
      (k₁ / (sinh (rCoord z) * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
        k₂ / (sinh (rCoord z) * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
        k₃ / (sinh (rCoord z) * cos (thetaCoord z)) ^ 2) := by
  rw [keplerNLHamiltonian_def, keplerHamiltonian_neg_one, xCurv_def, yCurv_def, zCurv_def,
    curvatureSine_of_neg (by norm_num : (-1 : ℝ) < 0)]
  simp

/-- Euclidean limit `lim_{κ → 0} H_{K123}(κ) = H_{K123}(0)` on the open octant where `r ≠ 0`,
`sin θ ≠ 0`, `cos θ ≠ 0`, `cos φ ≠ 0`, and `sin φ ≠ 0`. -/
theorem tendsto_keplerNLHamiltonian_zero {z : PhaseSpace} (k k₁ k₂ k₃ : ℝ) (hr : rCoord z ≠ 0)
    (hsθ : sin (thetaCoord z) ≠ 0) (hcθ : cos (thetaCoord z) ≠ 0)
    (hcφ : cos (phiCoord z) ≠ 0) (hsφ : sin (phiCoord z) ≠ 0) :
    Tendsto (fun κ ↦ keplerNLHamiltonian κ k k₁ k₂ k₃ z) (𝓝 0)
      (𝓝 (keplerNLHamiltonian 0 k k₁ k₂ k₃ z)) := by
  rw [keplerNLHamiltonian_zero, ← keplerHamiltonian_zero]
  have hx0 : (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hr hsθ) hcφ)
  have hy0 : (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hr hsθ) hsφ)
  have hz0 : (rCoord z * cos (thetaCoord z)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hr hcθ)
  simpa only [keplerNLHamiltonian_def, Pi.div_apply] using
    (tendsto_keplerHamiltonian_zero k hr).add
      (((Filter.Tendsto.div (tendsto_const_nhds (x := k₁)) ((tendsto_xCurv_zero z).pow 2) hx0).add
        (Filter.Tendsto.div (tendsto_const_nhds (x := k₂))
          ((tendsto_yCurv_zero z).pow 2) hy0)).add
        (Filter.Tendsto.div (tendsto_const_nhds (x := k₃)) ((tendsto_zCurv_zero z).pow 2) hz0))

private theorem oct_sub_sph (κ : ℝ) :
    (regularOctantOpen κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularOctantOpen.mp hz).isRegularSpherical

private theorem xCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    xCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).xCurv_ne_zero
private theorem yCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    yCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).yCurv_ne_zero
private theorem zCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    zCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).zCurv_ne_zero

private theorem cdo_cage (κ k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2)
      (regularOctantOpen κ) :=
  ((contDiffOn_const.div ((contDiff_xCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (xCurv_ne_oct z hz)).add
    (contDiffOn_const.div ((contDiff_yCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (yCurv_ne_oct z hz))).add
    (contDiffOn_const.div ((contDiff_zCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (zCurv_ne_oct z hz))

private theorem diffAt_of_cdo {κ : ℝ} {f : PhaseSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (regularOctantOpen κ)) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt ((regularOctantOpen κ).isOpen.mem_nhds
    (mem_regularOctantOpen.mpr hz))).differentiableAt (by simp)

private theorem diffAt_cage {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ (fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)
      z :=
  diffAt_of_cdo (cdo_cage κ k₁ k₂ k₃) hz

private theorem xCurv_fst (κ : ℝ) (y : PhaseSpace) : xCurv κ y = xCurv κ (y.1, 0) := by
  cases y; simp [xCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair]
private theorem yCurv_fst (κ : ℝ) (y : PhaseSpace) : yCurv κ y = yCurv κ (y.1, 0) := by
  cases y; simp [yCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair]
private theorem zCurv_fst (κ : ℝ) (y : PhaseSpace) : zCurv κ y = zCurv κ (y.1, 0) := by
  cases y; simp [zCurv_def, rCoord_pair, thetaCoord_pair]
private theorem rCoord_fst (y : PhaseSpace) : rCoord y = rCoord (y.1, 0) := by
  cases y; simp [rCoord_pair]

private theorem isRegularOctant_fst {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    IsRegularOctant κ (z.1, 0) :=
  mem_regularOctantOpen.mp (mem_regularOctantOpen_snd κ z.1 z.2 0 (mem_regularOctantOpen.mpr hz))

private theorem fderiv_indep_snd {f : PhaseSpace → ℝ} {q p : ConfigSpace}
    (hf0 : DifferentiableAt ℝ f (q, 0)) (hind : ∀ y : PhaseSpace, f y = f (y.1, 0))
    (v : PhaseSpace) : fderiv ℝ f (q, p) v = fderiv ℝ f (q, 0) (v.1, 0) := by
  let projQ : PhaseSpace →L[ℝ] PhaseSpace :=
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).prod 0
  have hd : HasFDerivAt (f ∘ projQ) ((fderiv ℝ f (q, 0)).comp projQ) (q, p) :=
    hf0.hasFDerivAt.comp (q, p) projQ.hasFDerivAt
  have hf' : f ∘ projQ = f := (funext hind).symm
  rw [hf'] at hd; rw [hd.fderiv]; rfl

private theorem pb_indep_snd {f g : PhaseSpace → ℝ} {z : PhaseSpace}
    (hf0 : DifferentiableAt ℝ f (z.1, 0)) (hf : ∀ y : PhaseSpace, f y = f (y.1, 0))
    (hg0 : DifferentiableAt ℝ g (z.1, 0)) (hg : ∀ y : PhaseSpace, g y = g (y.1, 0)) :
    pb f g z = 0 := by
  let projQ : PhaseSpace →L[ℝ] PhaseSpace :=
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).prod 0
  have hd (h : PhaseSpace → ℝ) (hh0 : DifferentiableAt ℝ h (z.1, 0))
      (hh : ∀ y, h y = h (y.1, 0)) : HasFDerivAt h (gradCLM (fderiv ℝ h (z.1, 0) (!₂[1, 0, 0], 0))
      (fderiv ℝ h (z.1, 0) (!₂[0, 1, 0], 0))
      (fderiv ℝ h (z.1, 0) (!₂[0, 0, 1], 0)) 0 0 0) z := by
    have hcomp : HasFDerivAt (h ∘ projQ) ((fderiv ℝ h (z.1, 0)).comp projQ) z :=
      hh0.hasFDerivAt.comp z projQ.hasFDerivAt
    have hh' : h ∘ projQ = h := (funext hh).symm
    rw [hh'] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv : (v.1, (0 : ConfigSpace)) = v.1 0 • (!₂[(1 : ℝ), 0, 0], (0 : ConfigSpace)) +
        v.1 1 • (!₂[(0 : ℝ), 1, 0], (0 : ConfigSpace)) +
        v.1 2 • (!₂[(0 : ℝ), 0, 1], (0 : ConfigSpace)) :=
      Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
    change fderiv ℝ h (z.1, 0) (v.1, 0) = _
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, gradCLM_apply]
    simp only [rCoord_def, thetaCoord_def, phiCoord_def, smul_eq_mul]; ring
  rw [pb_eq_of_hasFDerivAt (hd f hf0 hf) (hd g hg0 hg)]; ring

/-- Smoothness (`C^∞`) of `keplerNLHamiltonian` on `regularOctantOpen κ`. -/
theorem contDiffOn_keplerNLHamiltonian (κ k k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLHamiltonian κ k k₁ k₂ k₃) (regularOctantOpen κ) :=
  ((contDiffOn_keplerHamiltonian κ k).mono (oct_sub_sph κ)).add (cdo_cage κ k₁ k₂ k₃)

/-- Differentiability of `keplerNLHamiltonian` on `IsRegularOctant κ`. -/
theorem differentiableAt_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : DifferentiableAt ℝ (keplerNLHamiltonian κ k k₁ k₂ k₃) z :=
  diffAt_of_cdo (contDiffOn_keplerNLHamiltonian κ k k₁ k₂ k₃) hz

/-- Fiberwise polynomial Fréchet derivative property for `keplerNLHamiltonian`. -/
theorem hasFiberPolyFDeriv_keplerNLHamiltonian (κ k k₁ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLHamiltonian κ k k₁ k₂ k₃) :=
  (hasFiberPolyFDeriv_keplerHamiltonian (oct_sub_sph κ) (mem_regularOctantOpen_snd κ)).add
    (hasFiberPolyFDeriv_of_indep_snd (fun _ hz ↦ diffAt_cage k₁ k₂ k₃ (mem_regularOctantOpen.mp hz))
      fun _ _ _ ↦ by
        simp [xCurv_def, yCurv_def, zCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair])
    (mem_regularOctantOpen_snd κ)

/-! ### Non-conservation of angular momentum `(J₁, J₂, J₃)` -/

private theorem hasDerivAt_div_sq (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u ^ 2) (-2 * c / t ^ 3) t := by
  have heq : (fun u : ℝ ↦ c / u ^ 2) = fun u ↦ c * (u ^ 2)⁻¹ :=
    funext fun u ↦ div_eq_mul_inv c (u ^ 2)
  rw [heq]
  exact (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul c).congr_deriv
    (by field_simp; ring)

private theorem pb_cage_right {F : PhaseSpace → ℝ} {κ k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb F (fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2) z =
      (-2 * k₁ / xCurv κ z ^ 3) * pb F (xCurv κ) z +
        (-2 * k₂ / yCurv κ z ^ 3) * pb F (yCurv κ) z +
        (-2 * k₃ / zCurv κ z ^ 3) * pb F (zCurv κ) z := by
  have hx := hz.xCurv_ne_zero; have hy := hz.yCurv_ne_zero; have hzc := hz.zCurv_ne_zero
  have hdx : DifferentiableAt ℝ (fun y ↦ k₁ / xCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₁ hx).comp_hasFDerivAt z
      (differentiableAt_xCurv κ z).hasFDerivAt).differentiableAt
  have hdy : DifferentiableAt ℝ (fun y ↦ k₂ / yCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₂ hy).comp_hasFDerivAt z
      (differentiableAt_yCurv κ z).hasFDerivAt).differentiableAt
  have hdz : DifferentiableAt ℝ (fun y ↦ k₃ / zCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₃ hzc).comp_hasFDerivAt z
      (differentiableAt_zCurv κ z).hasFDerivAt).differentiableAt
  rw [pb_add_right F (hdx.fun_add hdy) hdz, pb_add_right F hdx hdy,
    pb_comp_right (φ := fun u ↦ k₁ / u ^ 2) F (hasDerivAt_div_sq k₁ hx)
      (differentiableAt_xCurv κ z),
    pb_comp_right (φ := fun u ↦ k₂ / u ^ 2) F (hasDerivAt_div_sq k₂ hy)
      (differentiableAt_yCurv κ z),
    pb_comp_right (φ := fun u ↦ k₃ / u ^ 2) F (hasDerivAt_div_sq k₃ hzc)
      (differentiableAt_zCurv κ z)]

/-- Poisson bracket `{J₁, H_{K123}(κ)} = 2 k₃ y_κ / z_κ³ - 2 k₂ z_κ / y_κ³` on
`IsRegularOctant κ`. -/
theorem pb_angMomJ1_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb angMomJ1 (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      2 * k₃ * yCurv κ z / zCurv κ z ^ 3 - 2 * k₂ * zCurv κ z / yCurv κ z ^ 3 := by
  have hθ := (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  rw [funext (keplerNLHamiltonian_def κ k k₁ k₂ k₃),
    pb_add_right _ (differentiableAt_keplerHamiltonian hz.isRegularSpherical)
      (diffAt_cage _ _ _ hz),
    pb_angMomJ1_keplerHamiltonian hz.isRegularSpherical, zero_add, pb_cage_right hz,
    pb_comm angMomJ1 (xCurv κ), pb_xCurv_angMomJ1 κ hθ, pb_comm angMomJ1 (yCurv κ),
    pb_yCurv_angMomJ1 κ hθ, pb_comm angMomJ1 (zCurv κ), pb_zCurv_angMomJ1 κ hθ]
  ring

/-- Poisson bracket `{J₂, H_{K123}(κ)} = 2 k₁ z_κ / x_κ³ - 2 k₃ x_κ / z_κ³` on
`IsRegularOctant κ`. -/
theorem pb_angMomJ2_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb angMomJ2 (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      2 * k₁ * zCurv κ z / xCurv κ z ^ 3 - 2 * k₃ * xCurv κ z / zCurv κ z ^ 3 := by
  have hθ := (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  rw [funext (keplerNLHamiltonian_def κ k k₁ k₂ k₃),
    pb_add_right _ (differentiableAt_keplerHamiltonian hz.isRegularSpherical)
      (diffAt_cage _ _ _ hz),
    pb_angMomJ2_keplerHamiltonian hz.isRegularSpherical, zero_add, pb_cage_right hz,
    pb_comm angMomJ2 (xCurv κ), pb_xCurv_angMomJ2 κ hθ, pb_comm angMomJ2 (yCurv κ),
    pb_yCurv_angMomJ2 κ hθ, pb_comm angMomJ2 (zCurv κ), pb_zCurv_angMomJ2 κ hθ]
  ring

/-- Poisson bracket `{J₃, H_{K123}(κ)} = 2 k₂ x_κ / y_κ³ - 2 k₁ y_κ / x_κ³` on
`IsRegularOctant κ`. -/
theorem pb_angMomJ3_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb angMomJ3 (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      2 * k₂ * xCurv κ z / yCurv κ z ^ 3 - 2 * k₁ * yCurv κ z / xCurv κ z ^ 3 := by
  rw [funext (keplerNLHamiltonian_def κ k k₁ k₂ k₃),
    pb_add_right _ (differentiableAt_keplerHamiltonian hz.isRegularSpherical)
      (diffAt_cage _ _ _ hz),
    pb_angMomJ3_keplerHamiltonian hz.isRegularSpherical, zero_add, pb_cage_right hz,
    pb_comm angMomJ3 (xCurv κ), pb_xCurv_angMomJ3 κ z, pb_comm angMomJ3 (yCurv κ),
    pb_yCurv_angMomJ3 κ z, pb_comm angMomJ3 (zCurv κ), pb_zCurv_angMomJ3 κ z]
  ring

private def octantParamWitness (κ θ φ : ℝ) : PhaseSpace :=
  mkPhase (octantRadius κ) θ φ 0 0 0

private theorem octantParamWitness_mem (κ : ℝ) {θ φ : ℝ}
    (hsθ : sin θ ≠ 0) (hcθ : cos θ ≠ 0) (hcφ : cos φ ≠ 0) (hsφ : sin φ ≠ 0) :
    IsRegularOctant κ (octantParamWitness κ θ φ) := by
  rw [isRegularOctant_iff, isRegularHemisphere_iff]
  simpa [octantParamWitness] using ⟨⟨(curvatureSine_octantRadius_pos κ).ne',
    (curvatureCosine_octantRadius_pos κ).ne', hsθ⟩, hcθ, hcφ, hsφ⟩

private theorem sq_curvCoords_witness (κ : ℝ) :
    xCurv κ (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
        (1 / 4) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      yCurv κ (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
        (1 / 4) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      zCurv κ (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
        (1 / 2) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      xCurv κ (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
        (3 / 16) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      yCurv κ (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
        (1 / 16) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      zCurv κ (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
        (3 / 4) * curvatureSine κ (octantRadius κ) ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [xCurv_def, yCurv_def, zCurv_def, octantParamWitness, rCoord_mkPhase,
        thetaCoord_mkPhase, phiCoord_mkPhase, sin_pi_div_four, cos_pi_div_four, sin_pi_div_six,
        cos_pi_div_six, mul_pow, div_pow, h2, h3]
      ring

private theorem exists_octant_cage_pb_ne_zero {κ a b c₁ d₁ c₂ d₂ : ℝ}
    {P f g : PhaseSpace → ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (hdet : c₁ ^ 2 * d₂ ^ 2 ≠ c₂ ^ 2 * d₁ ^ 2)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hpb : ∀ z, IsRegularOctant κ z → P z = 2 * b * f z / g z ^ 3 - 2 * a * g z / f z ^ 3)
    (hf1 : f (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
      c₁ * curvatureSine κ (octantRadius κ) ^ 2)
    (hg1 : g (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
      d₁ * curvatureSine κ (octantRadius κ) ^ 2)
    (hf2 : f (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
      c₂ * curvatureSine κ (octantRadius κ) ^ 2)
    (hg2 : g (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
      d₂ * curvatureSine κ (octantRadius κ) ^ 2) :
    ∃ z ∈ regularOctantOpen κ, P z ≠ 0 := by
  by_contra! hall
  have hzero (z : PhaseSpace) (hz : IsRegularOctant κ z) :
      b * (f z ^ 2) ^ 2 - a * (g z ^ 2) ^ 2 = 0 := by
    have hfz := hfne z (mem_regularOctantOpen.mpr hz)
    have hgz := hgne z (mem_regularOctantOpen.mpr hz)
    have h0 := hall z (mem_regularOctantOpen.mpr hz); rw [hpb z hz] at h0
    have hmul : (2 * b * f z / g z ^ 3 - 2 * a * g z / f z ^ 3) * (f z ^ 3 * g z ^ 3) = 0 := by
      rw [h0, zero_mul]
    have hsimp : (2 * b * f z / g z ^ 3 - 2 * a * g z / f z ^ 3) * (f z ^ 3 * g z ^ 3) =
        2 * (b * (f z ^ 2) ^ 2 - a * (g z ^ 2) ^ 2) := by field_simp
    linarith
  have hS4 : curvatureSine κ (octantRadius κ) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (curvatureSine_octantRadius_pos κ).ne'
  have hz1 : IsRegularOctant κ (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) :=
    octantParamWitness_mem κ (by simp) (by simp) (by simp) (by simp)
  have hz2 : IsRegularOctant κ (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) :=
    octantParamWitness_mem κ (by simp) (by simp) (by simp) (by simp)
  have heq1 : b * c₁ ^ 2 - a * d₁ ^ 2 = 0 := mul_right_cancel₀ hS4 <| by
    have h1 := hzero _ hz1; rw [hf1, hg1] at h1; linear_combination h1
  have heq2 : b * c₂ ^ 2 - a * d₂ ^ 2 = 0 := mul_right_cancel₀ hS4 <| by
    have h2 := hzero _ hz2; rw [hf2, hg2] at h2; linear_combination h2
  have hb : b = 0 := mul_right_cancel₀ (sub_ne_zero.mpr hdet)
    (by linear_combination d₂ ^ 2 * heq1 - d₁ ^ 2 * heq2)
  have ha : a = 0 := mul_right_cancel₀ (sub_ne_zero.mpr hdet)
    (by linear_combination c₂ ^ 2 * heq1 - c₁ ^ 2 * heq2)
  exact hab.elim (· ha) (· hb)

/-- `J₁` is not a constant of motion of `keplerNLHamiltonian` whenever `k₂ ≠ 0 ∨ k₃ ≠ 0`. -/
theorem pb_angMomJ1_keplerNLHamiltonian_ne_zero (κ k k₁ : ℝ) {k₂ k₃ : ℝ} (hk : k₂ ≠ 0 ∨ k₃ ≠ 0) :
    ∃ z ∈ regularOctantOpen κ, pb angMomJ1 (keplerNLHamiltonian κ k k₁ k₂ k₃) z ≠ 0 := by
  obtain ⟨_, hy1, hz1, _, hy2, hz2⟩ := sq_curvCoords_witness κ
  exact exists_octant_cage_pb_ne_zero hk (by norm_num) yCurv_ne_oct zCurv_ne_oct
    (fun _ ↦ pb_angMomJ1_keplerNLHamiltonian) hy1 hz1 hy2 hz2

/-- `J₂` is not a constant of motion of `keplerNLHamiltonian` whenever `k₁ ≠ 0 ∨ k₃ ≠ 0`. -/
theorem pb_angMomJ2_keplerNLHamiltonian_ne_zero (κ k k₂ : ℝ) {k₁ k₃ : ℝ} (hk : k₁ ≠ 0 ∨ k₃ ≠ 0) :
    ∃ z ∈ regularOctantOpen κ, pb angMomJ2 (keplerNLHamiltonian κ k k₁ k₂ k₃) z ≠ 0 := by
  obtain ⟨hx1, _, hz1, hx2, _, hz2⟩ := sq_curvCoords_witness κ
  exact exists_octant_cage_pb_ne_zero hk.symm (by norm_num) zCurv_ne_oct xCurv_ne_oct
    (fun _ ↦ pb_angMomJ2_keplerNLHamiltonian) hz1 hx1 hz2 hx2

/-- `J₃` is not a constant of motion of `keplerNLHamiltonian` whenever `k₁ ≠ 0 ∨ k₂ ≠ 0`. -/
theorem pb_angMomJ3_keplerNLHamiltonian_ne_zero (κ k k₃ : ℝ) {k₁ k₂ : ℝ} (hk : k₁ ≠ 0 ∨ k₂ ≠ 0) :
    ∃ z ∈ regularOctantOpen κ, pb angMomJ3 (keplerNLHamiltonian κ k k₁ k₂ k₃) z ≠ 0 := by
  obtain ⟨hx1, hy1, _, hx2, hy2, _⟩ := sq_curvCoords_witness κ
  exact exists_octant_cage_pb_ne_zero hk (by norm_num) xCurv_ne_oct yCurv_ne_oct
    (fun _ ↦ pb_angMomJ3_keplerNLHamiltonian) hx1 hy1 hx2 hy2

/-! ### Quadratic angular integrals `(K_{J1}, K_{J2}, K_{J3})` and Liouville integrability -/

private theorem pb_swKJ_keplerNL_aux {J f g : PhaseSpace → ℝ} {κ k k₁ k₂ k₃ a b : ℝ}
    {z : PhaseSpace} (hz : IsRegularOctant κ z) (hdJ : DifferentiableAt ℝ J z)
    (hfcd : ContDiff ℝ ∞ f) (hgcd : ContDiff ℝ ∞ g)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hfind : ∀ y : PhaseSpace, f y = f (y.1, 0)) (hgind : ∀ y : PhaseSpace, g y = g (y.1, 0))
    (hcage : pb (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (fun y ↦ geodesicHamiltonian κ y +
        (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) z = 0)
    (hJcot : pb (fun y ↦ curvatureCotangent κ (rCoord y)) J z = 0) :
    pb (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0 := by
  have hz0 := isRegularOctant_fst hz
  have hs := (isRegularSpherical_iff.mp hz.isRegularSpherical).1
  have hs0 := (isRegularSpherical_iff.mp hz0.isRegularSpherical).1
  let P : PhaseSpace → ℝ := fun y ↦ 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2))
  have cdoP : ContDiffOn ℝ ∞ P (regularOctantOpen κ) :=
    contDiffOn_const.mul ((contDiffOn_const.mul ((hfcd.pow 2).contDiffOn.div
      (hgcd.pow 2).contDiffOn fun w hw ↦ pow_ne_zero 2 (hgne w hw))).add
      (contDiffOn_const.mul ((hgcd.pow 2).contDiffOn.div (hfcd.pow 2).contDiffOn
        fun w hw ↦ pow_ne_zero 2 (hfne w hw))))
  have hdP := diffAt_of_cdo cdoP hz
  have hdP0 := diffAt_of_cdo cdoP hz0
  have hdcot := (differentiableAt_curvatureCotangent_rCoord hs).const_mul k
  have hdcot0 := (differentiableAt_curvatureCotangent_rCoord hs0).const_mul k
  have heq : keplerNLHamiltonian κ k k₁ k₂ k₃ = fun y ↦
      (geodesicHamiltonian κ y + (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) +
        k * curvatureCotangent κ (rCoord y) := funext fun y ↦ by
    rw [keplerNLHamiltonian_def, keplerHamiltonian_def, keplerPotential_eq_mul_cot]; ring
  rw [heq, pb_add_right _ ((differentiableAt_geodesicHamiltonian hz.isRegularSpherical).fun_add
      (diffAt_cage k₁ k₂ k₃ hz)) hdcot, hcage, zero_add, pb_add_left _ (hdJ.fun_pow 2) hdP,
    pb_const_mul_right, pb_sq_left _ hdJ, pb_comm J, hJcot,
    pb_indep_snd hdP0 (fun y ↦ by dsimp [P]; rw [hfind y, hgind y]) hdcot0
      (fun y ↦ by rw [rCoord_fst y])]
  ring

/-- Conservation `{K_{J1}, H_{K123}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ1_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ1 κ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz.isRegularSpherical
  rw [funext (swKJ1_def κ k₂ k₃)]
  exact pb_swKJ_keplerNL_aux (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (a := k₂) (b := k₃) hz
    (differentiableAt_angMomJ1 hθ) (contDiff_zCurv κ) (contDiff_yCurv κ) zCurv_ne_oct
    yCurv_ne_oct (zCurv_fst κ) (yCurv_fst κ)
    (by rw [← funext (swKJ1_def κ k₂ k₃)]; exact pb_swKJ1_geodesic_add_cage k₁ k₂ k₃ hz)
    (pb_curvatureCotangent_angMomJ1 hs hθ)

/-- Conservation `{K_{J2}, H_{K123}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ2_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ2 κ k₁ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz.isRegularSpherical
  rw [funext (swKJ2_def κ k₁ k₃)]
  exact pb_swKJ_keplerNL_aux (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (a := k₁) (b := k₃) hz
    (differentiableAt_angMomJ2 hθ) (contDiff_zCurv κ) (contDiff_xCurv κ) zCurv_ne_oct
    xCurv_ne_oct (zCurv_fst κ) (xCurv_fst κ)
    (by rw [← funext (swKJ2_def κ k₁ k₃)]; exact pb_swKJ2_geodesic_add_cage k₁ k₂ k₃ hz)
    (pb_curvatureCotangent_angMomJ2 hs hθ)

/-- Conservation `{K_{J3}, H_{K123}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ3_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ3 κ k₁ k₂) (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0 := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz.isRegularSpherical
  rw [funext (swKJ3_def κ k₁ k₂)]
  exact pb_swKJ_keplerNL_aux (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (a := k₁) (b := k₂) hz
    (differentiableAt_angMomJ3 z) (contDiff_yCurv κ) (contDiff_xCurv κ) yCurv_ne_oct
    xCurv_ne_oct (yCurv_fst κ) (xCurv_fst κ)
    (by rw [← funext (swKJ3_def κ k₁ k₂)]; exact pb_swKJ3_geodesic_add_cage k₁ k₂ k₃ hz)
    (pb_curvatureCotangent_angMomJ3 hs)

private theorem isFirstIntegral_keplerNL_aux {κ k k₁ k₂ k₃ : ℝ} {g : PhaseSpace → ℝ}
    (hg : ContDiffOn ℝ ∞ g (regularOctantOpen κ))
    (hpb : ∀ z, IsRegularOctant κ z → pb g (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) (g ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_keplerNLHamiltonian (mem_regularOctantOpen.mp hz))
    (fun _ hz ↦ diffAt_of_cdo hg (mem_regularOctantOpen.mp hz))
    fun z hz ↦ hpb z (mem_regularOctantOpen.mp hz)

/-- `K_{J1}` is a symplectic first integral of `keplerNLHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swKJ1_keplerNL (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) (swKJ1 κ k₂ k₃ ∘ Subtype.val) :=
  isFirstIntegral_keplerNL_aux (contDiffOn_swKJ1 κ k₂ k₃) fun _ ↦ pb_swKJ1_keplerNLHamiltonian

/-- `K_{J2}` is a symplectic first integral of `keplerNLHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swKJ2_keplerNL (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) (swKJ2 κ k₁ k₃ ∘ Subtype.val) :=
  isFirstIntegral_keplerNL_aux (contDiffOn_swKJ2 κ k₁ k₃) fun _ ↦ pb_swKJ2_keplerNLHamiltonian

/-- `K_{J3}` is a symplectic first integral of `keplerNLHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swKJ3_keplerNL (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) (swKJ3 κ k₁ k₂ ∘ Subtype.val) :=
  isFirstIntegral_keplerNL_aux (contDiffOn_swKJ3 κ k₁ k₂) fun _ ↦ pb_swKJ3_keplerNLHamiltonian

private theorem pb_fin3_of_lt {f₀ f₁ f₂ : PhaseSpace → ℝ} {z : PhaseSpace}
    (h01 : pb f₀ f₁ z = 0) (h02 : pb f₀ f₂ z = 0) (h12 : pb f₁ f₂ z = 0) (i j : Fin 3) :
    pb (fun y ↦ ![f₀ y, f₁ y, f₂ y] i) (fun y ↦ ![f₀ y, f₁ y, f₂ y] j) z = 0 := by
  fin_cases i <;> fin_cases j
  · exact pb_self _ _
  · exact h01
  · exact h02
  · change pb f₁ f₀ z = 0; rw [pb_comm, h01, neg_zero]
  · exact pb_self _ _
  · exact h12
  · change pb f₂ f₀ z = 0; rw [pb_comm, h02, neg_zero]
  · change pb f₂ f₁ z = 0; rw [pb_comm, h12, neg_zero]
  · exact pb_self _ _

private theorem fderiv_keplerNLHamiltonian_fiber_eq {κ k k₁ k₂ k₃ : ℝ} {q p w : ConfigSpace}
    (hq0 : IsRegularOctant κ (q, 0)) :
    fderiv ℝ (keplerNLHamiltonian κ k k₁ k₂ k₃) (q, p) (0, w) =
      fderiv ℝ (geodesicHamiltonian κ) (q, p) (0, w) := by
  have hqp : IsRegularOctant κ (q, p) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p (mem_regularOctantOpen.mpr hq0))
  let V : PhaseSpace → ℝ := fun y ↦ k * curvatureCotangent κ (rCoord y) +
    (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)
  have hVc : ContDiffOn ℝ ∞ V (regularOctantOpen κ) :=
    (contDiffOn_const.mul ((contDiffOn_curvatureCotangent κ).comp
        contDiff_rCoord.contDiffOn fun _ hz ↦ (isRegularSpherical_iff.mp
          (mem_regularOctantOpen.mp hz).isRegularSpherical).1)).add (cdo_cage κ k₁ k₂ k₃)
  have heq : keplerNLHamiltonian κ k k₁ k₂ k₃ = fun y ↦ geodesicHamiltonian κ y + V y :=
    funext fun y ↦ by
      rw [keplerNLHamiltonian_def, keplerHamiltonian_def, keplerPotential_eq_mul_cot]; ring
  rw [heq, fderiv_fun_add (differentiableAt_geodesicHamiltonian hqp.isRegularSpherical)
      (diffAt_of_cdo hVc hqp),
    FunLike.coe_add, Pi.add_apply,
    fderiv_indep_snd (diffAt_of_cdo hVc hq0) (fun y ↦ by
      dsimp [V]; rw [rCoord_fst y, xCurv_fst κ y, yCurv_fst κ y, zCurv_fst κ y]) (0, w)]
  change fderiv ℝ (geodesicHamiltonian κ) (q, p) (0, w) +
    fderiv ℝ V (q, 0) ((0 : ConfigSpace), (0 : ConfigSpace)) =
    fderiv ℝ (geodesicHamiltonian κ) (q, p) (0, w)
  simp only [Prod.mk_zero_zero, map_zero, add_zero]

private theorem fderiv_swKJ_fiber_eq {κ a b : ℝ} {f g J : PhaseSpace → ℝ} {q p w : ConfigSpace}
    (hq0 : IsRegularOctant κ (q, 0)) (hdf : ContDiff ℝ ∞ f) (hdg : ContDiff ℝ ∞ g)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hfind : ∀ y : PhaseSpace, f y = f (y.1, 0)) (hgind : ∀ y : PhaseSpace, g y = g (y.1, 0))
    (hdJ : DifferentiableAt ℝ J (q, p)) :
    fderiv ℝ (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (q, p) (0, w) = fderiv ℝ (fun y ↦ J y ^ 2) (q, p) (0, w) := by
  have hqp : IsRegularOctant κ (q, p) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p (mem_regularOctantOpen.mpr hq0))
  let P : PhaseSpace → ℝ := fun y ↦ 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2))
  have hPc : ContDiffOn ℝ ∞ P (regularOctantOpen κ) :=
    contDiffOn_const.mul ((contDiffOn_const.mul ((hdf.pow 2).contDiffOn.div
      (hdg.pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (hgne z hz))).add
      (contDiffOn_const.mul ((hdg.pow 2).contDiffOn.div (hdf.pow 2).contDiffOn
        fun z hz ↦ pow_ne_zero 2 (hfne z hz))))
  rw [fderiv_fun_add (hdJ.fun_pow 2) (diffAt_of_cdo hPc hqp), FunLike.coe_add, Pi.add_apply,
    fderiv_indep_snd (diffAt_of_cdo hPc hq0) (fun y ↦ by dsimp [P]; rw [hfind y, hgind y]) (0, w)]
  change fderiv ℝ (fun y ↦ J y ^ 2) (q, p) (0, w) +
    fderiv ℝ P (q, 0) ((0 : ConfigSpace), (0 : ConfigSpace)) =
    fderiv ℝ (fun y ↦ J y ^ 2) (q, p) (0, w)
  simp only [Prod.mk_zero_zero, map_zero, add_zero]

private theorem isIntegrableSystem_keplerNL_of {κ k k₁ k₂ k₃ : ℝ} {K₁ K₂ : PhaseSpace → ℝ}
    (hK₁ : ContDiffOn ℝ ∞ K₁ (regularOctantOpen κ))
    (hK₂ : ContDiffOn ℝ ∞ K₂ (regularOctantOpen κ))
    (hK₁p : HasFiberPolyFDeriv (regularOctantOpen κ) K₁)
    (hK₂p : HasFiberPolyFDeriv (regularOctantOpen κ) K₂)
    (h01 : ∀ z, IsRegularOctant κ z → pb K₁ (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0)
    (h02 : ∀ z, IsRegularOctant κ z → pb K₂ (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0)
    (h12 : ∀ z, IsRegularOctant κ z → pb K₁ K₂ z = 0)
    (hdet : ∀ q : ConfigSpace, IsRegularOctant κ (q, 0) →
      ∃ (p₀ : ConfigSpace) (v : Fin 3 → PhaseSpace), Matrix.det (Matrix.of fun i j : Fin 3 ↦
        fderiv ℝ (fun y ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ y, K₁ y, K₂ y] i)
          (q, p₀) (v j)) ≠ 0) :
    (openSympForm (regularOctantOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, K₁ z, K₂ z]) ∘ Subtype.val) := by
  let U := regularOctantOpen κ
  let F : PhaseSpace → Fin 3 → ℝ := fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, K₁ z, K₂ z]
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_keplerNLHamiltonian κ k k₁ k₂ k₃
    · exact hK₁
    · exact hK₂
  refine
    { contMDiff := (contMDiffOn_iff_contDiffOn.2 hF).comp_contMDiff contMDiff_subtype_val
        Subtype.prop
      poissonBracket_eq_zero := fun i j z ↦ ?_
      dense_setOf_isRegularPoint := ?_
      two_mul_card_eq_finrank := by simp }
  · have hz : IsRegularOctant κ z.1 := mem_regularOctantOpen.mp z.2
    have hFi : ∀ m, DifferentiableAt ℝ (fun y ↦ F y m) z.1 := fun m ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    change (openSympForm U).poissonBracket ((fun y ↦ F y i) ∘ Subtype.val)
      ((fun y ↦ F y j) ∘ Subtype.val) z = 0
    rw [poissonBracket_openSympForm U (hFi i) (hFi j)]
    exact pb_fin3_of_lt (by rw [pb_comm, h01 z.1 hz, neg_zero])
      (by rw [pb_comm, h02 z.1 hz, neg_zero]) (h12 z.1 hz) i j
  · refine dense_isRegularPoint_of_fiber_poly hF (mem_regularOctantOpen_snd κ) (fun i ↦ ?_)
      fun q hq0 ↦ hdet q (mem_regularOctantOpen.mp hq0)
    fin_cases i
    · exact hasFiberPolyFDeriv_keplerNLHamiltonian κ k k₁ k₂ k₃
    · exact hK₁p
    · exact hK₂p

private theorem cdo_swPotJ {κ a b : ℝ} {f g : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfne : ∀ z ∈ regularOctantOpen κ, f z ≠ 0)
    (hgne : ∀ z ∈ regularOctantOpen κ, g z ≠ 0) :
    ContDiffOn ℝ ∞ (fun y ↦ 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (regularOctantOpen κ) :=
  contDiffOn_const.mul ((contDiffOn_const.mul ((hf.pow 2).contDiffOn.div (hg.pow 2).contDiffOn
    fun z hz ↦ pow_ne_zero 2 (hgne z hz))).add (contDiffOn_const.mul
      ((hg.pow 2).contDiffOn.div (hf.pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (hfne z hz))))

private theorem isIntegrableSystem_keplerNL_12_aux (κ k k₁ k₂ k₃ : ℝ)
    {K₁ K₂ : PhaseSpace → ℝ} {J₁ J₂ J₃ f₁ g₁ f₂ g₂ f₃ g₃ : PhaseSpace → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (p₀ : ConfigSpace) (w : Fin 3 → ConfigSpace)
    (hK₁ : ContDiffOn ℝ ∞ K₁ (regularOctantOpen κ))
    (hK₂ : ContDiffOn ℝ ∞ K₂ (regularOctantOpen κ))
    (hK₁p : HasFiberPolyFDeriv (regularOctantOpen κ) K₁)
    (hK₂p : HasFiberPolyFDeriv (regularOctantOpen κ) K₂)
    (hK₁eq : K₁ = fun y ↦ J₁ y ^ 2 + 2 * (a₁ * (f₁ y ^ 2 / g₁ y ^ 2) + b₁ * (g₁ y ^ 2 / f₁ y ^ 2)))
    (hK₂eq : K₂ = fun y ↦
      (J₂ y ^ 2 + 2 * (a₂ * (f₂ y ^ 2 / g₂ y ^ 2) + b₂ * (g₂ y ^ 2 / f₂ y ^ 2))) +
        (J₃ y ^ 2 + 2 * (a₃ * (f₃ y ^ 2 / g₃ y ^ 2) + b₃ * (g₃ y ^ 2 / f₃ y ^ 2))))
    (h01 : ∀ z, IsRegularOctant κ z → pb K₁ (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0)
    (h02 : ∀ z, IsRegularOctant κ z → pb K₂ (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0)
    (h12 : ∀ z, IsRegularOctant κ z → pb K₁ K₂ z = 0)
    (df₁ : ContDiff ℝ ∞ f₁) (dg₁ : ContDiff ℝ ∞ g₁) (df₂ : ContDiff ℝ ∞ f₂) (dg₂ : ContDiff ℝ ∞ g₂)
    (df₃ : ContDiff ℝ ∞ f₃) (dg₃ : ContDiff ℝ ∞ g₃)
    (hf₁ne : ∀ w ∈ regularOctantOpen κ, f₁ w ≠ 0) (hg₁ne : ∀ w ∈ regularOctantOpen κ, g₁ w ≠ 0)
    (hf₂ne : ∀ w ∈ regularOctantOpen κ, f₂ w ≠ 0) (hg₂ne : ∀ w ∈ regularOctantOpen κ, g₂ w ≠ 0)
    (hf₃ne : ∀ w ∈ regularOctantOpen κ, f₃ w ≠ 0) (hg₃ne : ∀ w ∈ regularOctantOpen κ, g₃ w ≠ 0)
    (hf₁i : ∀ y, f₁ y = f₁ (y.1, 0)) (hg₁i : ∀ y, g₁ y = g₁ (y.1, 0))
    (hf₂i : ∀ y, f₂ y = f₂ (y.1, 0)) (hg₂i : ∀ y, g₂ y = g₂ (y.1, 0))
    (hf₃i : ∀ y, f₃ y = f₃ (y.1, 0)) (hg₃i : ∀ y, g₃ y = g₃ (y.1, 0))
    (hdJ₁ : ∀ z, IsRegularOctant κ z → DifferentiableAt ℝ J₁ z)
    (hdJ₂ : ∀ z, IsRegularOctant κ z → DifferentiableAt ℝ J₂ z)
    (hdJ₃ : ∀ z, IsRegularOctant κ z → DifferentiableAt ℝ J₃ z)
    (hdetJ : ∀ q : ConfigSpace, IsRegularOctant κ (q, 0) →
      Matrix.det (Matrix.of fun i j : Fin 3 ↦ fderiv ℝ (fun y ↦
        ![geodesicHamiltonian κ y, J₁ y ^ 2, J₂ y ^ 2 + J₃ y ^ 2] i) (q, p₀) (0, w j)) ≠ 0) :
    (openSympForm (regularOctantOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, K₁ z, K₂ z]) ∘ Subtype.val) := by
  refine isIntegrableSystem_keplerNL_of hK₁ hK₂ hK₁p hK₂p h01 h02 h12 fun q hq0 ↦ ?_
  let z₀ : PhaseSpace := (q, p₀)
  have hz₀ : IsRegularOctant κ z₀ := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p₀ (mem_regularOctantOpen.mpr hq0))
  refine ⟨p₀, fun j ↦ (0, w j), ?_⟩
  have hd0 (j : Fin 3) : fderiv ℝ (fun y ↦ keplerNLHamiltonian κ k k₁ k₂ k₃ y) z₀ (0, w j) =
      fderiv ℝ (geodesicHamiltonian κ) z₀ (0, w j) :=
    fderiv_keplerNLHamiltonian_fiber_eq hq0
  have hd1 (j : Fin 3) : fderiv ℝ K₁ z₀ (0, w j) = fderiv ℝ (fun y ↦ J₁ y ^ 2) z₀ (0, w j) := by
    rw [hK₁eq]
    exact fderiv_swKJ_fiber_eq hq0 df₁ dg₁ hf₁ne hg₁ne hf₁i hg₁i (hdJ₁ z₀ hz₀)
  have hd2 (j : Fin 3) : fderiv ℝ K₂ z₀ (0, w j) =
      fderiv ℝ (fun y ↦ J₂ y ^ 2 + J₃ y ^ 2) z₀ (0, w j) := by
    let A := fun y ↦ J₂ y ^ 2 + 2 * (a₂ * (f₂ y ^ 2 / g₂ y ^ 2) + b₂ * (g₂ y ^ 2 / f₂ y ^ 2))
    let B := fun y ↦ J₃ y ^ 2 + 2 * (a₃ * (f₃ y ^ 2 / g₃ y ^ 2) + b₃ * (g₃ y ^ 2 / f₃ y ^ 2))
    have hdA : DifferentiableAt ℝ A z₀ :=
      ((hdJ₂ z₀ hz₀).fun_pow 2).fun_add
        (diffAt_of_cdo (cdo_swPotJ (a := a₂) (b := b₂) df₂ dg₂ hf₂ne hg₂ne) hz₀)
    have hdB : DifferentiableAt ℝ B z₀ :=
      ((hdJ₃ z₀ hz₀).fun_pow 2).fun_add
        (diffAt_of_cdo (cdo_swPotJ (a := a₃) (b := b₃) df₃ dg₃ hf₃ne hg₃ne) hz₀)
    change fderiv ℝ K₂ z₀ (0, w j) = fderiv ℝ (fun y ↦ J₂ y ^ 2 + J₃ y ^ 2) z₀ (0, w j)
    rw [hK₂eq]
    change fderiv ℝ (fun y ↦ A y + B y) z₀ (0, w j) = _
    rw [fderiv_fun_add hdA hdB, FunLike.coe_add, Pi.add_apply,
      fderiv_swKJ_fiber_eq hq0 df₂ dg₂ hf₂ne hg₂ne hf₂i hg₂i (hdJ₂ z₀ hz₀),
      fderiv_swKJ_fiber_eq hq0 df₃ dg₃ hf₃ne hg₃ne hf₃i hg₃i (hdJ₃ z₀ hz₀),
      ← Pi.add_apply, ← FunLike.coe_add,
      ← fderiv_fun_add ((hdJ₂ z₀ hz₀).fun_pow 2) ((hdJ₃ z₀ hz₀).fun_pow 2)]
  have hmat : (Matrix.of fun i j : Fin 3 ↦ fderiv ℝ
        (fun y ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ y, K₁ y, K₂ y] i) z₀ (0, w j)) =
      Matrix.of fun i j : Fin 3 ↦ fderiv ℝ
        (fun y ↦ ![geodesicHamiltonian κ y, J₁ y ^ 2, J₂ y ^ 2 + J₃ y ^ 2] i) z₀ (0, w j) := by
    ext i j
    fin_cases i
    · exact hd0 j
    · exact hd1 j
    · exact hd2 j
  rw [hmat]
  exact hdetJ q hq0

/-- First Liouville-integrable triple `(H_{K123}(κ), K_{J1}, K_{J2} + K_{J3})` for the
nonlinear curved Kepler system on `regularOctantOpen κ`. -/
theorem isIntegrableSystem_keplerNL_1 (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, swKJ1 κ k₂ k₃ z,
        swKJ2 κ k₁ k₃ z + swKJ3 κ k₁ k₂ z]) ∘ Subtype.val) := by
  let p₀ : ConfigSpace := !₂[1, 1, 0]
  let w : Fin 3 → ConfigSpace := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
  refine isIntegrableSystem_keplerNL_12_aux (a₁ := k₂) (b₁ := k₃) (a₂ := k₁) (b₂ := k₃)
    (a₃ := k₁) (b₃ := k₂) κ k k₁ k₂ k₃ p₀ w
    (contDiffOn_swKJ1 κ k₂ k₃) ((contDiffOn_swKJ2 κ k₁ k₃).add (contDiffOn_swKJ3 κ k₁ k₂))
    (hasFiberPolyFDeriv_swKJ1 κ k₂ k₃)
    ((hasFiberPolyFDeriv_swKJ2 κ k₁ k₃).add (hasFiberPolyFDeriv_swKJ3 κ k₁ k₂)
      (mem_regularOctantOpen_snd κ))
    (funext fun y ↦ swKJ1_def κ k₂ k₃ y)
    (funext fun y ↦ by simp only [swKJ2_def, swKJ3_def])
    (fun _ ↦ pb_swKJ1_keplerNLHamiltonian)
    (fun z hz ↦ by
      rw [pb_add_left _ (diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz)
          (diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz),
        pb_swKJ2_keplerNLHamiltonian hz, pb_swKJ3_keplerNLHamiltonian hz, add_zero])
    (fun _ ↦ pb_swKJ1_add_swKJ2_swKJ3 k₁ k₂ k₃)
    (contDiff_zCurv κ) (contDiff_yCurv κ) (contDiff_zCurv κ) (contDiff_xCurv κ)
    (contDiff_yCurv κ) (contDiff_xCurv κ)
    zCurv_ne_oct yCurv_ne_oct zCurv_ne_oct xCurv_ne_oct yCurv_ne_oct xCurv_ne_oct
    (zCurv_fst κ) (yCurv_fst κ) (zCurv_fst κ) (xCurv_fst κ) (yCurv_fst κ) (xCurv_fst κ)
    (fun z hz ↦ differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz.isRegularSpherical).2)
    (fun z hz ↦ differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz.isRegularSpherical).2)
    (fun z _ ↦ differentiableAt_angMomJ3 z)
    fun q hq0 ↦ ?_
  have hz₀ : IsRegularOctant κ (q, p₀) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p₀ (mem_regularOctantOpen.mpr hq0))
  have ⟨_, hcθ, hcφ, hsφ⟩ := isRegularOctant_iff.mp hz₀
  have hsθ := (isRegularSpherical_iff.mp hz₀.isRegularSpherical).2
  have hθ_q : sin (q 1) ≠ 0 := by simpa using hsθ
  have hcθ_q : cos (q 1) ≠ 0 := by simpa using hcθ
  have hcφ_q : cos (q 2) ≠ 0 := by simpa using hcφ
  have hsφ_q : sin (q 2) ≠ 0 := by simpa using hsφ
  have hne : -(4 * cos (q 1) * sin (q 2) * cos (q 2) / sin (q 1)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcθ_q) hsφ_q) hcφ_q) hθ_q)
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [(hasFDerivAt_geodesicHamiltonian hz₀.isRegularSpherical).fderiv,
    (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ1 hsθ)).fderiv,
    (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ2 hsθ))
      (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ3 (q, p₀)))).fderiv]
  refine ne_of_eq_of_ne ?_ hne
  simp only [gradCLM_apply, w, p₀, angMomJ1_def, angMomJ2_def, angMomJ3_def,
    rCoord_pair, thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair,
    pphiCoord_pair, PiLp.zero_apply, zero_mul, add_zero, sub_zero, mul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hθ_q]
  linear_combination -(4 * cos (q 1) * cos (q 2) * sin (q 2) * sin_sq_add_cos_sq (q 2))

/-- Second Liouville-integrable triple `(H_{K123}(κ), K_{J2}, K_{J1} + K_{J3})` for the
nonlinear curved Kepler system on `regularOctantOpen κ`. -/
theorem isIntegrableSystem_keplerNL_2 (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, swKJ2 κ k₁ k₃ z,
        swKJ1 κ k₂ k₃ z + swKJ3 κ k₁ k₂ z]) ∘ Subtype.val) := by
  let p₀ : ConfigSpace := !₂[1, 1, 0]
  let w : Fin 3 → ConfigSpace := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
  refine isIntegrableSystem_keplerNL_12_aux (a₁ := k₁) (b₁ := k₃) (a₂ := k₂) (b₂ := k₃)
    (a₃ := k₁) (b₃ := k₂) κ k k₁ k₂ k₃ p₀ w
    (contDiffOn_swKJ2 κ k₁ k₃) ((contDiffOn_swKJ1 κ k₂ k₃).add (contDiffOn_swKJ3 κ k₁ k₂))
    (hasFiberPolyFDeriv_swKJ2 κ k₁ k₃)
    ((hasFiberPolyFDeriv_swKJ1 κ k₂ k₃).add (hasFiberPolyFDeriv_swKJ3 κ k₁ k₂)
      (mem_regularOctantOpen_snd κ))
    (funext fun y ↦ swKJ2_def κ k₁ k₃ y)
    (funext fun y ↦ by simp only [swKJ1_def, swKJ3_def])
    (fun _ ↦ pb_swKJ2_keplerNLHamiltonian)
    (fun z hz ↦ by
      rw [pb_add_left _ (diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz)
          (diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz),
        pb_swKJ1_keplerNLHamiltonian hz, pb_swKJ3_keplerNLHamiltonian hz, add_zero])
    (fun _ ↦ pb_swKJ2_add_swKJ1_swKJ3 k₁ k₂ k₃)
    (contDiff_zCurv κ) (contDiff_xCurv κ) (contDiff_zCurv κ) (contDiff_yCurv κ)
    (contDiff_yCurv κ) (contDiff_xCurv κ)
    zCurv_ne_oct xCurv_ne_oct zCurv_ne_oct yCurv_ne_oct yCurv_ne_oct xCurv_ne_oct
    (zCurv_fst κ) (xCurv_fst κ) (zCurv_fst κ) (yCurv_fst κ) (yCurv_fst κ) (xCurv_fst κ)
    (fun z hz ↦ differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz.isRegularSpherical).2)
    (fun z hz ↦ differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz.isRegularSpherical).2)
    (fun z _ ↦ differentiableAt_angMomJ3 z)
    fun q hq0 ↦ ?_
  have hz₀ : IsRegularOctant κ (q, p₀) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p₀ (mem_regularOctantOpen.mpr hq0))
  have ⟨_, hcθ, hcφ, hsφ⟩ := isRegularOctant_iff.mp hz₀
  have hsθ := (isRegularSpherical_iff.mp hz₀.isRegularSpherical).2
  have hθ_q : sin (q 1) ≠ 0 := by simpa using hsθ
  have hcθ_q : cos (q 1) ≠ 0 := by simpa using hcθ
  have hcφ_q : cos (q 2) ≠ 0 := by simpa using hcφ
  have hsφ_q : sin (q 2) ≠ 0 := by simpa using hsφ
  have hne : 4 * cos (q 1) * sin (q 2) * cos (q 2) / sin (q 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcθ_q) hsφ_q) hcφ_q) hθ_q
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [(hasFDerivAt_geodesicHamiltonian hz₀.isRegularSpherical).fderiv,
    (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ2 hsθ)).fderiv,
    (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ1 hsθ))
      (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ3 (q, p₀)))).fderiv]
  refine ne_of_eq_of_ne ?_ hne
  simp only [gradCLM_apply, w, p₀, angMomJ1_def, angMomJ2_def, angMomJ3_def,
    rCoord_pair, thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair,
    pphiCoord_pair, PiLp.zero_apply, zero_mul, add_zero, sub_zero, mul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hθ_q]
  linear_combination 4 * cos (q 1) * cos (q 2) * sin (q 2) * sin_sq_add_cos_sq (q 2)

/-- Third Liouville-integrable triple `(H_{K123}(κ), K_{J3}, K_{J1} + K_{J2})` for the
nonlinear curved Kepler system on `regularOctantOpen κ`. -/
theorem isIntegrableSystem_keplerNL_3 (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, swKJ3 κ k₁ k₂ z,
        swKJ1 κ k₂ k₃ z + swKJ2 κ k₁ k₃ z]) ∘ Subtype.val) := by
  let p₀ : ConfigSpace := !₂[1, 1, 1]
  let w : Fin 3 → ConfigSpace := ![!₂[1, 0, 0], !₂[0, 0, 1], !₂[0, 1, 0]]
  refine isIntegrableSystem_keplerNL_12_aux (a₁ := k₁) (b₁ := k₂) (a₂ := k₂) (b₂ := k₃)
    (a₃ := k₁) (b₃ := k₃) κ k k₁ k₂ k₃ p₀ w
    (contDiffOn_swKJ3 κ k₁ k₂) ((contDiffOn_swKJ1 κ k₂ k₃).add (contDiffOn_swKJ2 κ k₁ k₃))
    (hasFiberPolyFDeriv_swKJ3 κ k₁ k₂)
    ((hasFiberPolyFDeriv_swKJ1 κ k₂ k₃).add (hasFiberPolyFDeriv_swKJ2 κ k₁ k₃)
      (mem_regularOctantOpen_snd κ))
    (funext fun y ↦ swKJ3_def κ k₁ k₂ y)
    (funext fun y ↦ by simp only [swKJ1_def, swKJ2_def])
    (fun _ ↦ pb_swKJ3_keplerNLHamiltonian)
    (fun z hz ↦ by
      rw [pb_add_left _ (diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz)
          (diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz),
        pb_swKJ1_keplerNLHamiltonian hz, pb_swKJ2_keplerNLHamiltonian hz, add_zero])
    (fun _ ↦ pb_swKJ3_add_swKJ1_swKJ2 k₁ k₂ k₃)
    (contDiff_yCurv κ) (contDiff_xCurv κ) (contDiff_zCurv κ) (contDiff_yCurv κ)
    (contDiff_zCurv κ) (contDiff_xCurv κ)
    yCurv_ne_oct xCurv_ne_oct zCurv_ne_oct yCurv_ne_oct zCurv_ne_oct xCurv_ne_oct
    (yCurv_fst κ) (xCurv_fst κ) (zCurv_fst κ) (yCurv_fst κ) (zCurv_fst κ) (xCurv_fst κ)
    (fun z _ ↦ differentiableAt_angMomJ3 z)
    (fun z hz ↦ differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz.isRegularSpherical).2)
    (fun z hz ↦ differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz.isRegularSpherical).2)
    fun q hq0 ↦ ?_
  have hz₀ : IsRegularOctant κ (q, p₀) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p₀ (mem_regularOctantOpen.mpr hq0))
  have hsθ := (isRegularSpherical_iff.mp hz₀.isRegularSpherical).2
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [(hasFDerivAt_geodesicHamiltonian hz₀.isRegularSpherical).fderiv,
    (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ3 (q, p₀))).fderiv,
    (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ1 hsθ))
      (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ2 hsθ))).fderiv]
  refine ne_of_eq_of_ne ?_ (by norm_num : (4 : ℝ) ≠ 0)
  simp only [gradCLM_apply, w, p₀, angMomJ1_def, angMomJ2_def, angMomJ3_def,
    rCoord_pair, thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair,
    pphiCoord_pair, PiLp.zero_apply, zero_mul, add_zero, sub_zero, mul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination 4 * sin_sq_add_cos_sq (q 2)

end Papers.arxiv_2109_03716
