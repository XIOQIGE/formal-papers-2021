module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import PaperLib.Analysis.StokesOseenExterior.TranslatingSphere.DragLaw
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.InnerProductSpace.RankOne
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Core Definitions for Janus Particle Suspensions in Stokes Flow

Canonical 3D spherical suspension geometry, screened Laplace layer operators, Maxwell stress tensor,
rigid body Stokes mobility equations and integral kernels, spherical harmonics, and modified
spherical Bessel functions for `arXiv:2104.14068v1`.

## Main declarations

* `IsDisjointParticles`, `IsConfinedParticles`, `IsParticleSuspension`, `particleInterior`,
  `particleSurface`, `unionInteriors`, `unionSurfaces`, `confiningShell`, `exteriorDomain`,
  `shellInterior`: geometry of `M` disjoint spherical particles in unbounded or shell-confined 3D.
* `sphereIntegral`, `particlesIntegral`: surface integration on spheres and particle boundaries.
* `screenedGreen`, `screenedSL`, `screenedDL`, `screenedSL'`, `screenedDL'`: screened Laplace
  Green's function and single/double layer potentials and normal derivatives on `Γ`, `S²`, and
  scaled spheres.
* `maxwellStress`, `netForce`, `netTorque`: Maxwell stress tensor and boundary force/torque.
* `IsStokesMobilitySolution`, `stokesletKernel`, `stressletKernel`, `stokesSL`, `stokesTraction`,
  `stokesDL`: rigid body Stokes mobility problem and Stokes integral kernels/operators.
* `paperSphericalHarmonic`, `modSphBesselI`, `modSphBesselK`: spherical harmonics (with
  colatitude `θ`, azimuth `φ`) and modified spherical Bessel functions `i_n`, `k_n`.

## Source correspondence

* `background.tex` (``, ``, ``):
  notation, screened Laplace setup, Maxwell stress (`eq:Mstress`, `eq:Mforcesandtorques`),
  Stokes mobility system (`eq:Stokes`), layer potentials, Stokes kernels, spherical harmonics.
* `Appendix.tex` (``, ``,
  ``): modified spherical Bessel functions `i_n`, `k_n` and normal
  derivative kernels.

## Formalization Notes

* `background.tex:140`: Stokeslet kernel denominator writes `‖x‖ ^ 3` instead of `‖x - y‖ ^ 3`;
  `stokesletKernel` here uses the corrected translation-invariant denominator `‖x - y‖ ^ 3`
  matching `TauCeti.PDE.stokesletVel`.
* `Appendix.tex:100, 105-106`: the written `SL'_λ` and `DL'_λ` kernels carry an inverted overall
  sign; `screenedSL'Kernel` and `screenedDL'Kernel` here use the true outward normal derivatives
  matching `Appendix.tex:117-119` and `Discretization.tex:78-84`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Particle Suspension Geometry -/

section Geometry

/-- Pairwise disjoint closed spherical particles `i : Fin M` with positive radii `r i`. -/
def IsDisjointParticles {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ Pairwise fun i j ↦ r i + r j < ‖c i - c j‖

theorem isDisjointParticles_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) :
    IsDisjointParticles c r =
      ((∀ i, 0 < r i) ∧ Pairwise fun i j ↦ r i + r j < ‖c i - c j‖) := by
  rw [IsDisjointParticles]

@[simp]
theorem isDisjointParticles_iff {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} :
    IsDisjointParticles c r ↔
      (∀ i, 0 < r i) ∧ Pairwise fun i j ↦ r i + r j < ‖c i - c j‖ := by
  rw [isDisjointParticles_def]

/-- Optional confinement inside an open ball `B(0, R∞)` strictly containing all closed particles. -/
def IsConfinedParticles {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (rInf : Option ℝ) : Prop :=
  ∀ R, rInf = some R → 0 < R ∧ ∀ i, ‖c i‖ + r i < R

theorem isConfinedParticles_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (rInf : Option ℝ) :
    IsConfinedParticles c r rInf =
      (∀ R, rInf = some R → 0 < R ∧ ∀ i, ‖c i‖ + r i < R) := by
  rw [IsConfinedParticles]

@[simp]
theorem isConfinedParticles_none {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) :
    IsConfinedParticles c r none ↔ True := by
  simp [isConfinedParticles_def]

@[simp]
theorem isConfinedParticles_some {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (R : ℝ) :
    IsConfinedParticles c r (some R) ↔ 0 < R ∧ ∀ i, ‖c i‖ + r i < R := by
  simp [isConfinedParticles_def]

/-- Complete geometric admissibility of a system of `M` disjoint spheres in unbounded or
shell-confined `ℝ³`. -/
def IsParticleSuspension {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (rInf : Option ℝ) : Prop :=
  IsDisjointParticles c r ∧ IsConfinedParticles c r rInf

theorem isParticleSuspension_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (rInf : Option ℝ) :
    IsParticleSuspension c r rInf =
      (IsDisjointParticles c r ∧ IsConfinedParticles c r rInf) := by
  rw [IsParticleSuspension]

@[simp]
theorem isParticleSuspension_iff {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {rInf : Option ℝ} :
    IsParticleSuspension c r rInf ↔
      IsDisjointParticles c r ∧ IsConfinedParticles c r rInf := by
  rw [isParticleSuspension_def]

/-- Open interior `Ω_i = B(c_i, r_i)` of particle `i`. -/
def particleInterior (c : ℝ³) (r : ℝ) : Set ℝ³ := Metric.ball c r

/-- Spherical surface `Γ_i = ∂B(c_i, r_i)` of particle `i`. -/
def particleSurface (c : ℝ³) (r : ℝ) : Set ℝ³ := Metric.sphere c r

/-- Union of particle interiors `Ω = ⋃ i, Ω_i`. -/
def unionInteriors {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) : Set ℝ³ :=
  ⋃ i, particleInterior (c i) (r i)

/-- Union of particle surfaces `Γ = ⋃ i, Γ_i`. -/
def unionSurfaces {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) : Set ℝ³ :=
  ⋃ i, particleSurface (c i) (r i)

/-- Confining shell surface `Γ_∞` (`∅` in the unbounded case, `S(0, R∞)` when confined). -/
def confiningShell (rInf : Option ℝ) : Set ℝ³ :=
  rInf.elim ∅ (fun R ↦ Metric.sphere (0 : ℝ³) R)

/-- Ambient shell interior `Ω_{sh}` (`Set.univ` when unbounded, `B(0, R∞)` when confined). -/
def shellInterior (rInf : Option ℝ) : Set ℝ³ :=
  rInf.elim Set.univ (fun R ↦ Metric.ball (0 : ℝ³) R)

/-- Exterior fluid domain `Ω_∞ = Ω_{sh} \ ⋃ i, closedBall (c i) (r i)`. -/
def exteriorDomain {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (rInf : Option ℝ) : Set ℝ³ :=
  shellInterior rInf \ ⋃ i, Metric.closedBall (c i) (r i)

theorem particleInterior_def (c : ℝ³) (r : ℝ) :
    particleInterior c r = Metric.ball c r := by rw [particleInterior]

theorem particleSurface_def (c : ℝ³) (r : ℝ) :
    particleSurface c r = Metric.sphere c r := by rw [particleSurface]

theorem unionInteriors_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) :
    unionInteriors c r = ⋃ i, particleInterior (c i) (r i) := by rw [unionInteriors]

theorem unionSurfaces_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) :
    unionSurfaces c r = ⋃ i, particleSurface (c i) (r i) := by rw [unionSurfaces]

theorem confiningShell_def (rInf : Option ℝ) :
    confiningShell rInf = rInf.elim ∅ (fun R ↦ Metric.sphere (0 : ℝ³) R) := by
  rw [confiningShell]

theorem shellInterior_def (rInf : Option ℝ) :
    shellInterior rInf = rInf.elim Set.univ (fun R ↦ Metric.ball (0 : ℝ³) R) := by
  rw [shellInterior]

theorem exteriorDomain_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (rInf : Option ℝ) :
    exteriorDomain c r rInf = shellInterior rInf \ ⋃ i, Metric.closedBall (c i) (r i) := by
  rw [exteriorDomain]

@[simp]
theorem confiningShell_none : confiningShell none = ∅ := by
  rw [confiningShell_def]; rfl

@[simp]
theorem confiningShell_some (R : ℝ) : confiningShell (some R) = Metric.sphere (0 : ℝ³) R := by
  rw [confiningShell_def]; rfl

@[simp]
theorem shellInterior_none : shellInterior none = Set.univ := by
  rw [shellInterior_def]; rfl

@[simp]
theorem shellInterior_some (R : ℝ) : shellInterior (some R) = Metric.ball (0 : ℝ³) R := by
  rw [shellInterior_def]; rfl

/-- The exterior domain `Ω_∞` is open in `ℝ³`. -/
theorem isOpen_exteriorDomain {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (rInf : Option ℝ) :
    IsOpen (exteriorDomain c r rInf) := by
  rw [exteriorDomain_def]
  have hsh : IsOpen (shellInterior rInf) := by
    cases rInf with
    | none => simp
    | some R => simp [Metric.isOpen_ball]
  have hcl : IsClosed (⋃ i, Metric.closedBall (c i) (r i)) :=
    isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
  exact hsh.sdiff hcl

/-- The union of particle interiors `Ω` is open in `ℝ³`. -/
theorem isOpen_unionInteriors {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) :
    IsOpen (unionInteriors c r) := by
  rw [unionInteriors_def]
  exact isOpen_iUnion fun _ ↦ by rw [particleInterior_def]; exact Metric.isOpen_ball

/-- Outward unit normal vector on particle `i` at `x`: `(r i)⁻¹ • (x - c i)`. -/
def particleNormal (c : ℝ³) (r : ℝ) (x : ℝ³) : ℝ³ := r⁻¹ • (x - c)

theorem particleNormal_def (c : ℝ³) (r : ℝ) (x : ℝ³) :
    particleNormal c r x = r⁻¹ • (x - c) := by rw [particleNormal]

theorem norm_particleNormal {c : ℝ³} {r : ℝ} (hr : 0 < r) {x : ℝ³}
    (hx : x ∈ particleSurface c r) : ‖particleNormal c r x‖ = 1 := by
  rw [particleNormal_def]
  rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm] at hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hx, inv_mul_cancel₀ hr.ne']

end Geometry

/-! ### Spherical Surface Integration -/

section SurfaceIntegration

/-- Surface integral `∫_{S(c, r)} f dS = r² ∫_{z ∈ S²} f(c + r z) dσ(z)` for `r ≥ 0`. -/
def sphereIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ³) (r : ℝ) (f : ℝ³ → F) : F :=
  r ^ 2 • ∫ z : S², f (c + r • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere

theorem sphereIntegral_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ³) (r : ℝ) (f : ℝ³ → F) :
    sphereIntegral c r f =
      r ^ 2 • ∫ z : S², f (c + r • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere := by
  rw [sphereIntegral]

@[simp]
theorem sphereIntegral_unit (f : ℝ³ → ℝ) :
    sphereIntegral (0 : ℝ³) 1 f =
      ∫ z : S², f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere := by
  simp [sphereIntegral_def]

@[simp]
theorem sphereIntegral_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (c : ℝ³) (r : ℝ) (v : F) :
    sphereIntegral c r (fun _ ↦ v) = (4 * Real.pi * r ^ 2) • v := by
  rw [sphereIntegral_def, integral_const, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin, ← TauCeti.PDE.unitSphereArea_def,
    TauCeti.PDE.unitSphereArea_three, smul_smul]
  congr 1; ring

/-- Total surface integral `∫_Γ f dS = ∑ i, ∫_{Γ_i} f dS` over all particle surfaces. -/
def particlesIntegral {M : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : Fin M → ℝ³) (r : Fin M → ℝ) (f : ℝ³ → F) : F :=
  ∑ i : Fin M, sphereIntegral (c i) (r i) f

theorem particlesIntegral_def {M : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : Fin M → ℝ³) (r : Fin M → ℝ) (f : ℝ³ → F) :
    particlesIntegral c r f = ∑ i : Fin M, sphereIntegral (c i) (r i) f := by
  rw [particlesIntegral]

end SurfaceIntegration

/-! ### Screened Laplace Green's Function and Layer Operators -/

section ScreenedLaplace

/-- Screened Laplace Green's function
`G_λ(x, y) = exp (-λ ‖x - y‖) / (4 π ‖x - y‖)` (and `0` at `x = y`). -/
def screenedGreen (lam : ℝ) (x y : ℝ³) : ℝ :=
  Real.exp (-lam * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)

theorem screenedGreen_def (lam : ℝ) (x y : ℝ³) :
    screenedGreen lam x y = Real.exp (-lam * ‖x - y‖) / (4 * Real.pi * ‖x - y‖) := by
  rw [screenedGreen]

@[simp]
theorem screenedGreen_self (lam : ℝ) (x : ℝ³) : screenedGreen lam x x = 0 := by
  simp [screenedGreen_def]

theorem screenedGreen_symm (lam : ℝ) (x y : ℝ³) :
    screenedGreen lam x y = screenedGreen lam y x := by
  simp only [screenedGreen_def, norm_sub_rev]

theorem screenedGreen_eq_yukawaKernel {lam : ℝ} (hlam : 0 < lam) {x y : ℝ³} (hxy : x ≠ y) :
    screenedGreen lam x y = CoulombEigenfunction.yukawaKernel lam (x - y) := by
  rw [screenedGreen_def, CoulombEigenfunction.yukawaKernel_three hlam (sub_ne_zero.mpr hxy)]

theorem screenedGreen_zero_eq_newtonianKernel (x y : ℝ³) :
    screenedGreen 0 x y = TauCeti.newtonianKernel 3 (x - y) := by
  rw [screenedGreen_def, TauCeti.newtonianKernel_three]
  simp [one_div]

/-- Double-layer kernel `∂_{ν_y} G_λ(x, y)` with outward normal `ν_y`:
`exp (-λ ‖x - y‖) * ⟪ν_y, x - y⟫ / (4 π ‖x - y‖) * (λ / ‖x - y‖ + 1 / ‖x - y‖²)`. -/
def screenedDLKernel (lam : ℝ) (x y νy : ℝ³) : ℝ :=
  Real.exp (-lam * ‖x - y‖) * ⟪νy, x - y⟫_ℝ / (4 * Real.pi * ‖x - y‖) *
    (lam / ‖x - y‖ + 1 / ‖x - y‖ ^ 2)

theorem screenedDLKernel_def (lam : ℝ) (x y νy : ℝ³) :
    screenedDLKernel lam x y νy =
      Real.exp (-lam * ‖x - y‖) * ⟪νy, x - y⟫_ℝ / (4 * Real.pi * ‖x - y‖) *
        (lam / ‖x - y‖ + 1 / ‖x - y‖ ^ 2) := by
  rw [screenedDLKernel]

/-- Normal-derivative single-layer kernel `∂_{ν_x} G_λ(x, y)` (true sign `-⟪ν_x, x - y⟫ ...`,
correcting `Appendix.tex:100`). -/
def screenedSL'Kernel (lam : ℝ) (x y νx : ℝ³) : ℝ :=
  -(⟪νx, x - y⟫_ℝ / (4 * Real.pi) *
    (Real.exp (-lam * ‖x - y‖) / ‖x - y‖ ^ 2) * (1 / ‖x - y‖ + lam))

theorem screenedSL'Kernel_def (lam : ℝ) (x y νx : ℝ³) :
    screenedSL'Kernel lam x y νx =
      -(⟪νx, x - y⟫_ℝ / (4 * Real.pi) *
        (Real.exp (-lam * ‖x - y‖) / ‖x - y‖ ^ 2) * (1 / ‖x - y‖ + lam)) := by
  rw [screenedSL'Kernel]

/-- Normal-derivative double-layer kernel `∂_{ν_x} ∂_{ν_y} G_λ(x, y)` (true sign, correcting
`Appendix.tex:105-106`). -/
def screenedDL'Kernel (lam : ℝ) (x y νx νy : ℝ³) : ℝ :=
  -(Real.exp (-lam * ‖x - y‖) / (4 * Real.pi) *
    (1 / ‖x - y‖ ^ 3 * (lam ^ 2 + 2 * lam / ‖x - y‖ + 2 / ‖x - y‖ ^ 2) *
        (⟪νx, x - y⟫_ℝ * ⟪νy, x - y⟫_ℝ) -
      (lam / ‖x - y‖ + 1 / ‖x - y‖ ^ 2) *
        (1 / ‖x - y‖ * ⟪νx, νy⟫_ℝ -
          1 / ‖x - y‖ ^ 3 * (⟪νx, x - y⟫_ℝ * ⟪νy, x - y⟫_ℝ))))

theorem screenedDL'Kernel_def (lam : ℝ) (x y νx νy : ℝ³) :
    screenedDL'Kernel lam x y νx νy =
      -(Real.exp (-lam * ‖x - y‖) / (4 * Real.pi) *
        (1 / ‖x - y‖ ^ 3 * (lam ^ 2 + 2 * lam / ‖x - y‖ + 2 / ‖x - y‖ ^ 2) *
            (⟪νx, x - y⟫_ℝ * ⟪νy, x - y⟫_ℝ) -
          (lam / ‖x - y‖ + 1 / ‖x - y‖ ^ 2) *
            (1 / ‖x - y‖ * ⟪νx, νy⟫_ℝ -
              1 / ‖x - y‖ ^ 3 * (⟪νx, x - y⟫_ℝ * ⟪νy, x - y⟫_ℝ)))) := by
  rw [screenedDL'Kernel]

/-- Single-layer potential on a sphere `S(c, r)`: `SL^{c,r}_λ[σ](x)`. -/
def sphereSL (lam : ℝ) (c : ℝ³) (r : ℝ) (σ : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  sphereIntegral c r (fun y ↦ screenedGreen lam x y * σ y)

/-- Double-layer potential on a sphere `S(c, r)`: `DL^{c,r}_λ[μ](x)`. -/
def sphereDL (lam : ℝ) (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  sphereIntegral c r (fun y ↦ screenedDLKernel lam x y (particleNormal c r y) * μ y)

/-- Normal derivative of single-layer potential on `S(c, r)` with target normal `νx`. -/
def sphereSL' (lam : ℝ) (c : ℝ³) (r : ℝ) (σ : ℝ³ → ℝ) (x νx : ℝ³) : ℝ :=
  sphereIntegral c r (fun y ↦ screenedSL'Kernel lam x y νx * σ y)

/-- Normal derivative of double-layer potential on `S(c, r)` with target normal `νx`. -/
def sphereDL' (lam : ℝ) (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℝ) (x νx : ℝ³) : ℝ :=
  sphereIntegral c r (fun y ↦ screenedDL'Kernel lam x y νx (particleNormal c r y) * μ y)

theorem sphereSL_def (lam : ℝ) (c : ℝ³) (r : ℝ) (σ : ℝ³ → ℝ) (x : ℝ³) :
    sphereSL lam c r σ x = sphereIntegral c r (fun y ↦ screenedGreen lam x y * σ y) := by
  rw [sphereSL]

theorem sphereDL_def (lam : ℝ) (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℝ) (x : ℝ³) :
    sphereDL lam c r μ x =
      sphereIntegral c r (fun y ↦ screenedDLKernel lam x y (particleNormal c r y) * μ y) := by
  rw [sphereDL]

theorem sphereSL'_def (lam : ℝ) (c : ℝ³) (r : ℝ) (σ : ℝ³ → ℝ) (x νx : ℝ³) :
    sphereSL' lam c r σ x νx =
      sphereIntegral c r (fun y ↦ screenedSL'Kernel lam x y νx * σ y) := by
  rw [sphereSL']

theorem sphereDL'_def (lam : ℝ) (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℝ) (x νx : ℝ³) :
    sphereDL' lam c r μ x νx =
      sphereIntegral c r (fun y ↦
        screenedDL'Kernel lam x y νx (particleNormal c r y) * μ y) := by
  rw [sphereDL']

/-- Unit-sphere screened Laplace single-layer operator `SL_λ`. -/
def unitSL (lam : ℝ) (σ : ℝ³ → ℝ) (x : ℝ³) : ℝ := sphereSL lam 0 1 σ x

/-- Unit-sphere screened Laplace double-layer operator `DL_λ`. -/
def unitDL (lam : ℝ) (μ : ℝ³ → ℝ) (x : ℝ³) : ℝ := sphereDL lam 0 1 μ x

/-- Unit-sphere normal-derivative single-layer operator `SL'_λ`. -/
def unitSL' (lam : ℝ) (σ : ℝ³ → ℝ) (x νx : ℝ³) : ℝ := sphereSL' lam 0 1 σ x νx

/-- Unit-sphere normal-derivative double-layer operator `DL'_λ`. -/
def unitDL' (lam : ℝ) (μ : ℝ³ → ℝ) (x νx : ℝ³) : ℝ := sphereDL' lam 0 1 μ x νx

theorem unitSL_def (lam : ℝ) (σ : ℝ³ → ℝ) (x : ℝ³) :
    unitSL lam σ x = sphereSL lam 0 1 σ x := by rw [unitSL]

theorem unitDL_def (lam : ℝ) (μ : ℝ³ → ℝ) (x : ℝ³) :
    unitDL lam μ x = sphereDL lam 0 1 μ x := by rw [unitDL]

theorem unitSL'_def (lam : ℝ) (σ : ℝ³ → ℝ) (x νx : ℝ³) :
    unitSL' lam σ x νx = sphereSL' lam 0 1 σ x νx := by rw [unitSL']

theorem unitDL'_def (lam : ℝ) (μ : ℝ³ → ℝ) (x νx : ℝ³) :
    unitDL' lam μ x νx = sphereDL' lam 0 1 μ x νx := by rw [unitDL']

/-- Suspension-wide screened Laplace single-layer operator `SL_λ` summed over all particles. -/
def particlesSL {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  ∑ i : Fin M, sphereSL lam (c i) (r i) σ x

/-- Suspension-wide screened Laplace double-layer operator `DL_λ` summed over all particles. -/
def particlesDL {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  ∑ i : Fin M, sphereDL lam (c i) (r i) μ x

/-- Suspension-wide normal-derivative single-layer operator `SL'_λ`. -/
def particlesSL' {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℝ) (x νx : ℝ³) : ℝ :=
  ∑ i : Fin M, sphereSL' lam (c i) (r i) σ x νx

/-- Suspension-wide normal-derivative double-layer operator `DL'_λ`. -/
def particlesDL' {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℝ) (x νx : ℝ³) : ℝ :=
  ∑ i : Fin M, sphereDL' lam (c i) (r i) μ x νx

theorem particlesSL_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℝ) (x : ℝ³) :
    particlesSL lam c r σ x = ∑ i : Fin M, sphereSL lam (c i) (r i) σ x := by rw [particlesSL]

theorem particlesDL_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℝ) (x : ℝ³) :
    particlesDL lam c r μ x = ∑ i : Fin M, sphereDL lam (c i) (r i) μ x := by rw [particlesDL]

theorem particlesSL'_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℝ) (x νx : ℝ³) :
    particlesSL' lam c r σ x νx = ∑ i : Fin M, sphereSL' lam (c i) (r i) σ x νx := by
  rw [particlesSL']

theorem particlesDL'_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℝ) (x νx : ℝ³) :
    particlesDL' lam c r μ x νx = ∑ i : Fin M, sphereDL' lam (c i) (r i) μ x νx := by
  rw [particlesDL']

end ScreenedLaplace

/-! ### Maxwell Stress Tensor and Stokes Mobility Problem -/

section StressAndStokes

/-- Maxwell stress tensor `T_Max(x) = ε₀ (∇φ(x) ⊗ ∇φ(x) - (1/2) ‖∇φ(x)‖² I)` (`eq:Mstress`). -/
def maxwellStress (ε₀ : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  ε₀ • (InnerProductSpace.rankOne ℝ (∇ φ x) (∇ φ x) -
    ((1 / 2 : ℝ) * ‖∇ φ x‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³)

theorem maxwellStress_def (ε₀ : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) :
    maxwellStress ε₀ φ x =
      ε₀ • (InnerProductSpace.rankOne ℝ (∇ φ x) (∇ φ x) -
        ((1 / 2 : ℝ) * ‖∇ φ x‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³) := by
  rw [maxwellStress]

@[simp]
theorem maxwellStress_apply (ε₀ : ℝ) (φ : ℝ³ → ℝ) (x v : ℝ³) :
    maxwellStress ε₀ φ x v =
      ε₀ • (⟪∇ φ x, v⟫_ℝ • ∇ φ x - ((1 / 2 : ℝ) * ‖∇ φ x‖ ^ 2) • v) := by
  simp [maxwellStress_def, InnerProductSpace.rankOne_apply]

/-- Net force `F_i = ∫_{Γ_i} T(x) ν_i(x) dS(x)` from a stress tensor field `T`
(`eq:Mforcesandtorques`). -/
def netForce (T : ℝ³ → ℝ³ →L[ℝ] ℝ³) (c : ℝ³) (r : ℝ) : ℝ³ :=
  sphereIntegral c r (fun x ↦ T x (particleNormal c r x))

/-- Net torque `T_i = ∫_{Γ_i} (x - c_i) × (T(x) ν_i(x)) dS(x)` (`eq:Mforcesandtorques`). -/
def netTorque (T : ℝ³ → ℝ³ →L[ℝ] ℝ³) (c : ℝ³) (r : ℝ) : ℝ³ :=
  sphereIntegral c r (fun x ↦ cross3 (x - c) (T x (particleNormal c r x)))

theorem netForce_def (T : ℝ³ → ℝ³ →L[ℝ] ℝ³) (c : ℝ³) (r : ℝ) :
    netForce T c r = sphereIntegral c r (fun x ↦ T x (particleNormal c r x)) := by
  rw [netForce]

theorem netTorque_def (T : ℝ³ → ℝ³ →L[ℝ] ℝ³) (c : ℝ³) (r : ℝ) :
    netTorque T c r =
      sphereIntegral c r (fun x ↦ cross3 (x - c) (T x (particleNormal c r x))) := by
  rw [netTorque]

/-- Rigid body Stokes mobility problem (`eq:Stokes`, `background.tex:73-86`) in unbounded `ℝ³`
with normalized viscosity `1` (using `TauCeti.PDE.IsHomogeneousStokesOn` and `cauchyStress`). -/
def IsStokesMobilitySolution {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (F T v angVel : Fin M → ℝ³) (u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) : Prop :=
  TauCeti.PDE.IsHomogeneousStokesOn (exteriorDomain c r none) 1 u p ∧
    Tendsto u (Filter.cocompact ℝ³) (𝓝 0) ∧
    (∀ k x, x ∈ particleSurface (c k) (r k) → u x = v k + cross3 (angVel k) (x - c k)) ∧
    (∀ k, netForce (TauCeti.PDE.cauchyStress 1 u p) (c k) (r k) = -(F k)) ∧
    (∀ k, netTorque (TauCeti.PDE.cauchyStress 1 u p) (c k) (r k) = -(T k))

theorem isStokesMobilitySolution_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (F T v angVel : Fin M → ℝ³) (u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) :
    IsStokesMobilitySolution c r F T v angVel u p =
      (TauCeti.PDE.IsHomogeneousStokesOn (exteriorDomain c r none) 1 u p ∧
        Tendsto u (Filter.cocompact ℝ³) (𝓝 0) ∧
        (∀ k x, x ∈ particleSurface (c k) (r k) → u x = v k + cross3 (angVel k) (x - c k)) ∧
        (∀ k, netForce (TauCeti.PDE.cauchyStress 1 u p) (c k) (r k) = -(F k)) ∧
        (∀ k, netTorque (TauCeti.PDE.cauchyStress 1 u p) (c k) (r k) = -(T k))) := by
  rw [IsStokesMobilitySolution]

/-- Corrected 3D Stokeslet kernel `G(x, y) f = (8π)⁻¹ (‖x-y‖⁻¹ f + ‖x-y‖⁻³ ⟪x-y, f⟫ (x-y))`
(repairing `background.tex:140`'s `‖x‖ ^ 3` typo). -/
def stokesletKernel (x y : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  (8 * Real.pi)⁻¹ • (‖x - y‖⁻¹ • ContinuousLinearMap.id ℝ ℝ³ +
    InnerProductSpace.rankOne ℝ (‖x - y‖ ^ (-3 : ℝ) • (x - y)) (x - y))

theorem stokesletKernel_def (x y : ℝ³) :
    stokesletKernel x y =
      (8 * Real.pi)⁻¹ • (‖x - y‖⁻¹ • ContinuousLinearMap.id ℝ ℝ³ +
        InnerProductSpace.rankOne ℝ (‖x - y‖ ^ (-3 : ℝ) • (x - y)) (x - y)) := by
  rw [stokesletKernel]

theorem stokesletKernel_apply_eq_stokesletVel (x y f : ℝ³) :
    stokesletKernel x y f = TauCeti.PDE.stokesletVel 3 1 f (x - y) := by
  rw [stokesletKernel_def, TauCeti.PDE.stokesletVel_three]
  simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, smul_smul, mul_one]
  rw [mul_comm (⟪x - y, f⟫_ℝ)]

/-- 3D Stresslet contraction kernel `(T(x, y) a) b = -(3/(4π)) ‖x-y‖⁻⁵ ⟪x-y, a⟫ ⟪x-y, b⟫ (x-y)`
(`background.tex:141`). -/
def stressletKernel (x y a b : ℝ³) : ℝ³ :=
  (-(3 / (4 * Real.pi)) * ‖x - y‖ ^ (-5 : ℝ) * ⟪x - y, a⟫_ℝ * ⟪x - y, b⟫_ℝ) • (x - y)

theorem stressletKernel_def (x y a b : ℝ³) :
    stressletKernel x y a b =
      (-(3 / (4 * Real.pi)) * ‖x - y‖ ^ (-5 : ℝ) * ⟪x - y, a⟫_ℝ * ⟪x - y, b⟫_ℝ) • (x - y) := by
  rw [stressletKernel]

/-- Stokes single-layer potential on suspension spheres `S_Stk[σ](x)`. -/
def stokesSL {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (σ : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  particlesIntegral c r (fun y ↦ stokesletKernel x y (σ y))

/-- Stokes traction operator `K_Stk[σ](x, ν_x)` with target normal `ν_x`. -/
def stokesTraction {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℝ³) (x νx : ℝ³) : ℝ³ :=
  particlesIntegral c r (fun y ↦ stressletKernel x y νx (σ y))

/-- Stokes double-layer potential `D_Stk[σ](x)` (`background.tex:150`). -/
def stokesDL {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (σ : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  ∑ i : Fin M, sphereIntegral (c i) (r i)
    (fun y ↦ stressletKernel x y (particleNormal (c i) (r i) y) (σ y))

theorem stokesSL_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (σ : ℝ³ → ℝ³) (x : ℝ³) :
    stokesSL c r σ x = particlesIntegral c r (fun y ↦ stokesletKernel x y (σ y)) := by
  rw [stokesSL]

theorem stokesTraction_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℝ³) (x νx : ℝ³) :
    stokesTraction c r σ x νx =
      particlesIntegral c r (fun y ↦ stressletKernel x y νx (σ y)) := by
  rw [stokesTraction]

theorem stokesDL_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (σ : ℝ³ → ℝ³) (x : ℝ³) :
    stokesDL c r σ x = ∑ i : Fin M, sphereIntegral (c i) (r i)
      (fun y ↦ stressletKernel x y (particleNormal (c i) (r i) y) (σ y)) := by
  rw [stokesDL]

end StressAndStokes

/-! ### Spherical Harmonics and Modified Spherical Bessel Functions -/

section SpecialFunctions

/-- Paper's complex spherical harmonic `Y_n^m(θ, φ)` (`background.tex:175`) with colatitude `θ`
and azimuth `φ`, matching `SphericalHarmonic.sphericalHarmonicUnsigned n m φ θ`. -/
def paperSphericalHarmonic (n : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  SphericalHarmonic.sphericalHarmonicUnsigned n m φ θ

theorem paperSphericalHarmonic_def (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    paperSphericalHarmonic n m θ φ =
      SphericalHarmonic.sphericalHarmonicUnsigned n m φ θ := by
  rw [paperSphericalHarmonic]

/-- Unit-sphere function `Y_n^m` as a continuous map `C(S², ℂ)` via `sphereHarmonic3D`, matching
`paperSphericalHarmonic n m θ φ` at every `(θ, φ) ∈ [0, π] × ℝ`. -/
def paperHarmonicOnSphere (n : ℕ) (m : ℤ) : C(S², ℂ) :=
  (if 0 ≤ m then (-1 : ℂ) ^ m.toNat else 1) • SphericalHarmonic.sphereHarmonic3D n m

theorem paperHarmonicOnSphere_def (n : ℕ) (m : ℤ) :
    paperHarmonicOnSphere n m =
      (if 0 ≤ m then (-1 : ℂ) ^ m.toNat else 1) • SphericalHarmonic.sphereHarmonic3D n m := by
  rw [paperHarmonicOnSphere]

@[simp]
theorem paperHarmonicOnSphere_colatSpherePoint (n : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    paperHarmonicOnSphere n m (SphericalHarmonic.colatSpherePoint θ φ) =
      paperSphericalHarmonic n m θ φ := by
  rw [paperHarmonicOnSphere_def, ContinuousMap.smul_apply, smul_eq_mul,
    SphericalHarmonic.sphereHarmonic3D_colatSpherePoint n m hθ φ, paperSphericalHarmonic_def]
  split_ifs with hm
  · rw [SphericalHarmonic.sphericalHarmonic_eq_neg_one_pow_mul_unsigned n hm, ← mul_assoc,
      ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
  · rw [one_mul, SphericalHarmonic.sphericalHarmonic_eq_unsigned_of_nonpos n (le_of_not_ge hm)]

theorem paperHarmonicOnSphere_mem_complexSphericalHarmonicSubmodule3D (n : ℕ) (m : ℤ) :
    paperHarmonicOnSphere n m ∈ SphericalHarmonic.complexSphericalHarmonicSubmodule3D n := by
  rw [paperHarmonicOnSphere_def]
  exact Submodule.smul_mem _ _
    (SphericalHarmonic.sphereHarmonic3D_mem_complexSphericalHarmonicSubmodule3D n m)

/-- Modified spherical Bessel function of the first kind `i_n(x) = √(π / (2x)) I_{n + 1/2}(x)`
(`Appendix.tex:19`). -/
def modSphBesselI (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (2 * x)) * Real.besselI ((n : ℝ) + 1 / 2) x

/-- Modified spherical Bessel function of the second kind `k_n(x) = √(π / (2x)) K_{n + 1/2}(x)`
(`Appendix.tex:19`, preserving the paper's `√(π / (2x))` normalization). -/
def modSphBesselK (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (2 * x)) * Real.besselK ((n : ℝ) + 1 / 2) x

theorem modSphBesselI_def (n : ℕ) (x : ℝ) :
    modSphBesselI n x = Real.sqrt (Real.pi / (2 * x)) * Real.besselI ((n : ℝ) + 1 / 2) x := by
  rw [modSphBesselI]

theorem modSphBesselK_def (n : ℕ) (x : ℝ) :
    modSphBesselK n x = Real.sqrt (Real.pi / (2 * x)) * Real.besselK ((n : ℝ) + 1 / 2) x := by
  rw [modSphBesselK]

end SpecialFunctions

end Papers.arxiv_2104_14068

end
