module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Domain Carriers and Physical Admissibility Classes (`arXiv:2105.13569`)

Shared structures, physical positivity predicates, coupled state dimensions, and Table 2 physical
constants for the Discrete Element Method (DEM) sea-ice floe model, superfloe parameterization,
and Lagrangian data assimilation system of Chen, Deng, and Stechmann (`arXiv:2105.13569`).
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

/-- Geometric and material parameters of a cylindrical sea-ice floe (Section 2.2, line 232). -/
@[ext]
structure CylindricalFloe where
  /-- Horizontal radius $r$ of the cylindrical floe (m). -/
  radius : ℝ
  /-- Vertical thickness $h$ of the cylindrical floe (m). -/
  thickness : ℝ
  /-- Sea-ice mass density $\rho_{\mathrm{ice}}$ ($\mathrm{kg}/\mathrm{m}^3$). -/
  density : ℝ

/-- Physical positivity predicate requiring strictly positive radius, thickness, and density. -/
class IsPhysicalFloe (floe : CylindricalFloe) : Prop where
  /-- Strictly positive horizontal radius. -/
  radius_pos : 0 < floe.radius
  /-- Strictly positive vertical thickness. -/
  thickness_pos : 0 < floe.thickness
  /-- Strictly positive sea-ice density. -/
  density_pos : 0 < floe.density

@[simp, grind =]
theorem isPhysicalFloe_iff (floe : CylindricalFloe) :
    IsPhysicalFloe floe ↔ 0 < floe.radius ∧ 0 < floe.thickness ∧ 0 < floe.density :=
  ⟨fun h ↦ ⟨h.radius_pos, h.thickness_pos, h.density_pos⟩,
    fun ⟨hr, hh, hρ⟩ ↦ ⟨hr, hh, hρ⟩⟩

/-- Planar kinematic state $(\mathbf{x}, \Omega, \mathbf{v}, \omega)$ of a sea-ice floe
(Section 2.3, lines 256–260). -/
@[ext]
structure FloeState where
  /-- Horizontal center-of-mass position $\mathbf{x} \in \mathbb{R}^2$. -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- Angular orientation $\Omega \in \mathbb{R}$. -/
  angle : ℝ
  /-- Horizontal linear velocity $\mathbf{v} \in \mathbb{R}^2$. -/
  vel : EuclideanSpace ℝ (Fin 2)
  /-- Vertical-axis angular velocity $\omega \in \mathbb{R}$. -/
  angVel : ℝ

/-- Pairwise contact mechanics parameters $(E^{lj}, G^{lj}, \mu^{lj})$ (Section 2.3, line 280). -/
@[ext]
structure FloeContactParams where
  /-- Pairwise Young's modulus $E^{lj} > 0$ (Pa). -/
  youngModulus : ℝ
  /-- Pairwise shear modulus $G^{lj} \ge 0$ (Pa). -/
  shearModulus : ℝ
  /-- Pairwise Coulomb friction coefficient $\mu^{lj} \ge 0$. -/
  frictionCoeff : ℝ

/-- Physical admissibility of contact parameters ($0 < E$, $0 \le G$, $0 \le \mu$). -/
class IsPhysicalContactParams (p : FloeContactParams) : Prop where
  /-- Strictly positive Young's modulus. -/
  youngModulus_pos : 0 < p.youngModulus
  /-- Nonnegative shear modulus. -/
  shearModulus_nonneg : 0 ≤ p.shearModulus
  /-- Nonnegative Coulomb friction coefficient. -/
  frictionCoeff_nonneg : 0 ≤ p.frictionCoeff

@[simp, grind =]
theorem isPhysicalContactParams_iff (p : FloeContactParams) :
    IsPhysicalContactParams p ↔
      0 < p.youngModulus ∧ 0 ≤ p.shearModulus ∧ 0 ≤ p.frictionCoeff :=
  ⟨fun h ↦ ⟨h.youngModulus_pos, h.shearModulus_nonneg, h.frictionCoeff_nonneg⟩,
    fun ⟨hE, hG, hμ⟩ ↦ ⟨hE, hG, hμ⟩⟩

/-- 2D Fourier ocean mode $(\mathbf{k}, \zeta)$ (`\eqref{eq:ofm}`, lines 300–305). -/
@[ext]
structure OceanModeSpec where
  /-- Two-dimensional Fourier wavenumber $\mathbf{k} = (k_1, k_2) \in \mathbb{Z}^2$. -/
  wavenumber : ℤ × ℤ
  /-- Linear modal damping coefficient $d_{\mathbf{k},\zeta}$. -/
  damping : ℝ
  /-- Wave oscillation phase speed $\phi_{\mathbf{k},\zeta}$. -/
  phaseSpeed : ℝ
  /-- Stochastic white-noise forcing amplitude $\sigma_{\mathbf{k},\zeta}$. -/
  noiseAmp : ℝ
  /-- Complex two-component modal polarization vector $\mathbf{e}_{\mathbf{k},\zeta} \in
  \mathbb{C}^2$. -/
  polarization : EuclideanSpace ℂ (Fin 2)

/-- Physical admissibility of an ocean Fourier mode ($0 < d_{\mathbf{k},\zeta}$ and
$0 \le \sigma_{\mathbf{k},\zeta}$). -/
class IsDampedOceanMode (m : OceanModeSpec) : Prop where
  /-- Strict positivity of the modal damping rate. -/
  damping_pos : 0 < m.damping
  /-- Nonnegativity of the stochastic noise amplitude. -/
  noiseAmp_nonneg : 0 ≤ m.noiseAmp

@[simp, grind =]
theorem isDampedOceanMode_iff (m : OceanModeSpec) :
    IsDampedOceanMode m ↔ 0 < m.damping ∧ 0 ≤ m.noiseAmp :=
  ⟨fun h ↦ ⟨h.damping_pos, h.noiseAmp_nonneg⟩, fun ⟨hd, hσ⟩ ↦ ⟨hd, hσ⟩⟩

/-- Bundled cylindrical geometry and planar kinematic state of a single sea-ice floe. -/
@[ext]
structure FloeParticle where
  /-- Geometric and material parameters $(r, h, \rho_{\mathrm{ice}})$. -/
  geom : CylindricalFloe
  /-- Planar kinematic state $(\mathbf{x}, \Omega, \mathbf{v}, \omega)$. -/
  state : FloeState

/-- Total real state dimension $6 L + D^o$ of the coupled sea-ice DEM system (line 332). -/
def demStateDim (numFloes oceanDof : ℕ) : ℕ := 6 * numFloes + oceanDof

theorem demStateDim_def (numFloes oceanDof : ℕ) :
    demStateDim numFloes oceanDof = 6 * numFloes + oceanDof := rfl

theorem demStateDim_le_of_le {L_r L D_o : ℕ} (hL : L_r ≤ L) :
    demStateDim L_r D_o ≤ demStateDim L D_o := by rw [demStateDim_def, demStateDim_def]; omega

/-- Augmented coupled DEM–ocean state $s = (\mathbf{x}, \Omega, \mathbf{v}, \omega,
\hat{\mathbf{u}}_o)$ for `Lt` floes and `Ko` complex ocean Fourier modes (line 654). -/
@[ext]
structure DEMSystemState (Lt Ko : ℕ) where
  /-- Kinematic states $(\mathbf{x}^l, \Omega^l, \mathbf{v}^l, \omega^l)$ of all `Lt` floes. -/
  floes : Fin Lt → FloeState
  /-- Complex ocean Fourier coefficients $\hat{\mathbf{u}}_o$ across `Ko` modes. -/
  oceanModes : Fin Ko → ℂ

/-- Satellite trajectory partial observation $(\mathbf{x}^1, \dots, \mathbf{x}^{L_0},
\Omega^1, \dots, \Omega^{L_0})$ of the `L₀` large floes (`L₀ ≤ Lt`, line 646, Table 2). -/
@[ext]
structure FloePartialObs (L₀ : ℕ) where
  /-- Observed horizontal positions $\mathbf{x}^l$ of the `L₀` large floes. -/
  pos : Fin L₀ → EuclideanSpace ℝ (Fin 2)
  /-- Observed angular orientations $\Omega^l$ of the `L₀` large floes. -/
  angle : Fin L₀ → ℝ

/-- Standard sea-ice mass density $\rho_{\mathrm{ice}} = 900\,\mathrm{kg}/\mathrm{m}^3$
(Table 2). -/
noncomputable def table2IceDensity : ℝ := 900
theorem table2IceDensity_def : table2IceDensity = 900 := rfl
theorem table2IceDensity_pos : 0 < table2IceDensity := by rw [table2IceDensity_def]; norm_num

/-- Standard seawater mass density $\rho_o = 10^3\,\mathrm{kg}/\mathrm{m}^3$ (Table 2). -/
noncomputable def table2SeawaterDensity : ℝ := 1000
theorem table2SeawaterDensity_def : table2SeawaterDensity = 1000 := rfl

/-- Distinctness of sea-ice density ($900$) and seawater density ($1000$) despite the colliding
$\rho_o$ symbol in Table 2 (lines 843, 855). -/
theorem table2IceDensity_ne_seawaterDensity : table2IceDensity ≠ table2SeawaterDensity := by
  rw [table2IceDensity_def, table2SeawaterDensity_def]; norm_num

/-- Dimensionless quadratic ocean drag coefficient $d_o = 3 \times 10^{-3}$ (Table 2). -/
noncomputable def table2OceanDragCoeff : ℝ := 3 / 1000
theorem table2OceanDragCoeff_def : table2OceanDragCoeff = 3 / 1000 := rfl

/-- Benchmark pairwise elastic-frictional sea-ice contact parameters
($E^{lj} = G^{lj} = 1.25 \times 10^8\,\mathrm{Pa}$, $\mu^{lj} = 0.2$, Table 2). -/
noncomputable def table2ContactParams : FloeContactParams where
  youngModulus := 125000000
  shearModulus := 125000000
  frictionCoeff := 1 / 5

theorem table2ContactParams_def :
    table2ContactParams = ⟨125000000, 125000000, 1 / 5⟩ := rfl

instance instIsPhysicalContactParams_table2ContactParams :
    IsPhysicalContactParams table2ContactParams where
  youngModulus_pos := by norm_num [table2ContactParams_def]
  shearModulus_nonneg := by norm_num [table2ContactParams_def]
  frictionCoeff_nonneg := by norm_num [table2ContactParams_def]

/-- Benchmark position observation error standard deviation $\sigma_{\mathbf{x}} = 80\,\mathrm{m}$.
-/
noncomputable def table2ObsPosNoiseStd : ℝ := 80
theorem table2ObsPosNoiseStd_def : table2ObsPosNoiseStd = 80 := rfl

/-- Benchmark angular observation error standard deviation $\sigma_\Omega = 0.01\,\mathrm{rad}$. -/
noncomputable def table2ObsAngleNoiseStd : ℝ := 1 / 100
theorem table2ObsAngleNoiseStd_def : table2ObsAngleNoiseStd = 1 / 100 := rfl

theorem table2ObsNoise_pos : 0 < table2ObsPosNoiseStd ∧ 0 < table2ObsAngleNoiseStd :=
  ⟨by rw [table2ObsPosNoiseStd_def]; norm_num, by rw [table2ObsAngleNoiseStd_def]; norm_num⟩

/-- Benchmark large cylindrical floe ($r = 4.22\,\mathrm{km} = 4220\,\mathrm{m}$,
$h = 2.54\,\mathrm{m}$, $\rho_{\mathrm{ice}} = 900\,\mathrm{kg}/\mathrm{m}^3$, Table 1). -/
noncomputable def sampleLargeFloe : CylindricalFloe := ⟨4220, 254 / 100, table2IceDensity⟩
theorem sampleLargeFloe_def : sampleLargeFloe = ⟨4220, 254 / 100, table2IceDensity⟩ := rfl

/-- Benchmark small cylindrical floe ($r = 1.51\,\mathrm{km} = 1510\,\mathrm{m}$,
$h = 0.19\,\mathrm{m}$, $\rho_{\mathrm{ice}} = 900\,\mathrm{kg}/\mathrm{m}^3$, Table 1). -/
noncomputable def sampleSmallFloe : CylindricalFloe := ⟨1510, 19 / 100, table2IceDensity⟩
theorem sampleSmallFloe_def : sampleSmallFloe = ⟨1510, 19 / 100, table2IceDensity⟩ := rfl

instance instIsPhysicalFloe_sampleLargeFloe : IsPhysicalFloe sampleLargeFloe where
  radius_pos := by norm_num [sampleLargeFloe_def]
  thickness_pos := by norm_num [sampleLargeFloe_def]
  density_pos := by norm_num [sampleLargeFloe_def, table2IceDensity_def]

instance instIsPhysicalFloe_sampleSmallFloe : IsPhysicalFloe sampleSmallFloe where
  radius_pos := by norm_num [sampleSmallFloe_def]
  thickness_pos := by norm_num [sampleSmallFloe_def]
  density_pos := by norm_num [sampleSmallFloe_def, table2IceDensity_def]

theorem sampleSmallFloe_radius_lt_sampleLargeFloe :
    sampleSmallFloe.radius < sampleLargeFloe.radius := by
  norm_num [sampleSmallFloe_def, sampleLargeFloe_def]

end Papers.arxiv_2105_13569

end
