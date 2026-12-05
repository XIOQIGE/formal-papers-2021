module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_13569.Defs
public import Papers.arxiv_2105_13569.FloeGeometry

/-!
# Physics-Constrained Superfloe Cluster Merging and Conservation Laws (`arXiv:2105.13569`)

Formalizes the physics-constrained superfloe cluster merging formulas, conservation laws, kinetic
energy Jensen dissipation, and sorting/thickness discrepancies from Section 3 of Chen, Deng, and
Stechmann, *Superfloe Parameterization with Physics Constraints for Uncertainty Quantification of
Sea Ice Floes* (`arXiv:2105.13569`), building on `Papers.arxiv_2105_13569.Defs` and
`Papers.arxiv_2105_13569.FloeGeometry`.

## Main declarations

* `Papers.arxiv_2105_13569.HasSuperfloePhysicsConstraints`,
  `Papers.arxiv_2105_13569.HasSuperfloePhysicsConstraints.totalConcentrationArea_eq`: exact
  4-invariant conservation predicate (`\eqref{eq:menew}`) and implied horizontal area conservation.
* `Papers.arxiv_2105_13569.superfloeThickness`,
  `Papers.arxiv_2105_13569.literalSuperfloeThickness`,
  `Papers.arxiv_2105_13569.mergeFloeGeom`, `Papers.arxiv_2105_13569.mergeFloeState`,
  `Papers.arxiv_2105_13569.mergeFloeCluster`,
  `Papers.arxiv_2105_13569.mergeFloe_centerOfMass_eq`,
  `Papers.arxiv_2105_13569.mergeFloeCluster_singleton`,
  `Papers.arxiv_2105_13569.superfloeThickness_mem_Ioo_of_lt`: cluster merging formulas
  (`\eqref{eq:spfm}`–`\eqref{eq:spfw}`), singleton identities (`mergeFloeGeom_singleton`,
  `mergeFloeCluster_singleton`), center-of-mass preservation (`mergeFloe_centerOfMass_eq`),
  constant-orientation preservation (`mergeFloeState_angle_const`), physical admissibility,
  convex-hull and strict interior thickness bounds (`superfloeThickness_mem_Ioo_of_lt`), Jensen
  kinetic energy inequality, and exact partitioned conservation
  (`partitionSuperfloe_conserves_physics`).
* `Papers.arxiv_2105_13569.literalSuperfloeThickness_mass_ne`,
  `Papers.arxiv_2105_13569.literalSuperfloeThickness_sampleTwoFloe_ne`,
  `Papers.arxiv_2105_13569.literalSuperfloeThickness_uniform_lt`,
  `Papers.arxiv_2105_13569.ascending_first_slice_not_largest`,
  `Papers.arxiv_2105_13569.ascending_sampleTwoFloe_retains_smaller`,
  `Papers.arxiv_2105_13569.descending_first_slice_ge`: machine-checked refutations and sharp
  repairs for the `\pi^2` denominator discrepancy in `\eqref{eq:spfh}` and the ascending-sort
  wording in Section 3.1.

## Source correspondence

In `superfloe_arXiv.tex`:
* Section 3.1 (`\eqref{eq:menew}`, lines 366–377): large-floe retention and 4 physics constraints.
* Section 3.2 (`\eqref{eq:spfm}`–`\eqref{eq:spfw}`, lines 380–400): cluster superfloe merging
  definitions and conservation identities.

## Formalization notes

* Line 391 (`\eqref{eq:spfh}`) writes `\tilde{h}^k = \tilde{m}^k / (\rho_{\mathrm{ice}} \pi^2
  (\tilde{r}^k)^2)` with `\pi^2` instead of `\pi`, violating cylindrical mass conservation
  `m = \rho_{\mathrm{ice}} \pi r^2 h` (`literalSuperfloeThickness_mass_ne`,
  `literalSuperfloeThickness_sampleTwoFloe_ne`) and uniform-thickness preservation
  (`literalSuperfloeThickness_uniform_lt`).
* Line 366 states that the `L` floes are sorted in *ascending* order by radius and the first `L_0`
  large-scale floes are retained, whereas ascending order puts the smallest floes first
  (`ascending_first_slice_not_largest`); descending order is required (`descending_first_slice_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

open Real
open scoped BigOperators

/-! ### 1. Physics Constraints (`\eqref{eq:menew}`) -/

/-- Four physical conservation constraints between a full floe collection and a reduced
collection: total mass, concentration proxy $\sum r^2$, linear momentum, and spin angular
momentum. -/
def HasSuperfloePhysicsConstraints {ι κ : Type*} (sFull : Finset ι)
    (geomFull : ι → CylindricalFloe) (stFull : ι → FloeState) (sRed : Finset κ)
    (geomRed : κ → CylindricalFloe) (stRed : κ → FloeState) : Prop :=
  totalFloeMass sRed geomRed = totalFloeMass sFull geomFull ∧
    totalConcentrationSq sRed geomRed = totalConcentrationSq sFull geomFull ∧
    totalLinearMomentum sRed geomRed stRed = totalLinearMomentum sFull geomFull stFull ∧
    totalSpinAngularMomentum sRed geomRed stRed = totalSpinAngularMomentum sFull geomFull stFull

theorem hasSuperfloePhysicsConstraints_def {ι κ : Type*} (sFull : Finset ι)
    (geomFull : ι → CylindricalFloe) (stFull : ι → FloeState) (sRed : Finset κ)
    (geomRed : κ → CylindricalFloe) (stRed : κ → FloeState) :
    HasSuperfloePhysicsConstraints sFull geomFull stFull sRed geomRed stRed ↔
      totalFloeMass sRed geomRed = totalFloeMass sFull geomFull ∧
      totalConcentrationSq sRed geomRed = totalConcentrationSq sFull geomFull ∧
      totalLinearMomentum sRed geomRed stRed = totalLinearMomentum sFull geomFull stFull ∧
      totalSpinAngularMomentum sRed geomRed stRed =
        totalSpinAngularMomentum sFull geomFull stFull := Iff.rfl

@[simp, grind =]
theorem hasSuperfloePhysicsConstraints_iff {ι κ : Type*} (sFull : Finset ι)
    (geomFull : ι → CylindricalFloe) (stFull : ι → FloeState) (sRed : Finset κ)
    (geomRed : κ → CylindricalFloe) (stRed : κ → FloeState) :
    HasSuperfloePhysicsConstraints sFull geomFull stFull sRed geomRed stRed ↔
      totalFloeMass sRed geomRed = totalFloeMass sFull geomFull ∧
      totalConcentrationSq sRed geomRed = totalConcentrationSq sFull geomFull ∧
      totalLinearMomentum sRed geomRed stRed = totalLinearMomentum sFull geomFull stFull ∧
      totalSpinAngularMomentum sRed geomRed stRed =
        totalSpinAngularMomentum sFull geomFull stFull := Iff.rfl

/-- `HasSuperfloePhysicsConstraints` implies exact conservation of total horizontal floe area
$\sum \pi r^2$. -/
theorem HasSuperfloePhysicsConstraints.totalConcentrationArea_eq {ι κ : Type*} {sFull : Finset ι}
    {geomFull : ι → CylindricalFloe} {stFull : ι → FloeState} {sRed : Finset κ}
    {geomRed : κ → CylindricalFloe} {stRed : κ → FloeState}
    (h : HasSuperfloePhysicsConstraints sFull geomFull stFull sRed geomRed stRed) :
    totalConcentrationArea sRed geomRed = totalConcentrationArea sFull geomFull := by
  rw [totalConcentrationArea_eq_pi_mul_totalConcentrationSq,
    totalConcentrationArea_eq_pi_mul_totalConcentrationSq, h.2.1]

/-! ### 2. Cluster Superfloe Formulas (`\eqref{eq:spfm}`–`\eqref{eq:spfw}`) & `\eqref{eq:spfh}` -/

section ClusterMerging

variable {ι : Type*}

/-- Superfloe thickness $\tilde{h}^k = \tilde{m}^k / (\rho_{\mathrm{ice}} \pi (\tilde{r}^k)^2)$
preserving cylindrical floe mass `CylindricalFloe.mass`. -/
noncomputable def superfloeThickness (C : Finset ι) (geom : ι → CylindricalFloe)
    (ρIce : ℝ) : ℝ :=
  totalFloeMass C geom / (ρIce * Real.pi * totalConcentrationSq C geom)

theorem superfloeThickness_def (C : Finset ι) (geom : ι → CylindricalFloe) (ρIce : ℝ) :
    superfloeThickness C geom ρIce =
      totalFloeMass C geom / (ρIce * Real.pi * totalConcentrationSq C geom) := rfl

/-- Unrepaired thickness ratio $\tilde{m}^k / (\rho_{\mathrm{ice}} \pi^2 (\tilde{r}^k)^2)$
containing an extra factor of $\pi$ in the denominator. -/
noncomputable def literalSuperfloeThickness (C : Finset ι) (geom : ι → CylindricalFloe)
    (ρIce : ℝ) : ℝ :=
  totalFloeMass C geom / (ρIce * Real.pi ^ 2 * totalConcentrationSq C geom)

theorem literalSuperfloeThickness_def (C : Finset ι) (geom : ι → CylindricalFloe) (ρIce : ℝ) :
    literalSuperfloeThickness C geom ρIce =
      totalFloeMass C geom / (ρIce * Real.pi ^ 2 * totalConcentrationSq C geom) := rfl

/-- `literalSuperfloeThickness` differs from `superfloeThickness` by division by $\pi$. -/
theorem literalSuperfloeThickness_eq_div_pi (C : Finset ι) (geom : ι → CylindricalFloe)
    (ρIce : ℝ) :
    literalSuperfloeThickness C geom ρIce = superfloeThickness C geom ρIce / Real.pi := by
  rw [literalSuperfloeThickness_def, superfloeThickness_def, div_div]; ring_nf

/-- Merged cylindrical superfloe geometry $(\tilde{r}, \tilde{h}, \rho_{\mathrm{ice}})$ with
$\tilde{r} = \sqrt{\sum r_j^2}$ and mass-conserving thickness `superfloeThickness`. -/
noncomputable def mergeFloeGeom (C : Finset ι) (geom : ι → CylindricalFloe)
    (ρIce : ℝ) : CylindricalFloe where
  radius := Real.sqrt (totalConcentrationSq C geom)
  thickness := superfloeThickness C geom ρIce
  density := ρIce

theorem mergeFloeGeom_def (C : Finset ι) (geom : ι → CylindricalFloe) (ρIce : ℝ) :
    mergeFloeGeom C geom ρIce =
      ⟨Real.sqrt (totalConcentrationSq C geom), superfloeThickness C geom ρIce, ρIce⟩ := rfl

/-- Merged superfloe kinematic state $(\tilde{\mathbf{x}}, \tilde{\Omega}, \tilde{\mathbf{v}},
\tilde{\omega})$ defined via center-of-mass position/velocity, inertia-weighted orientation, and
total spin angular momentum divided by merged inertia. -/
noncomputable def mergeFloeState (C : Finset ι) (geom : ι → CylindricalFloe) (st : ι → FloeState)
    (ρIce : ℝ) : FloeState where
  pos := (totalFloeMass C geom)⁻¹ • ∑ j ∈ C, (geom j).mass • (st j).pos
  angle := (∑ j ∈ C, (geom j).momentOfInertia)⁻¹ *
    ∑ j ∈ C, (geom j).momentOfInertia * (st j).angle
  vel := (totalFloeMass C geom)⁻¹ • totalLinearMomentum C geom st
  angVel := (mergeFloeGeom C geom ρIce).momentOfInertia⁻¹ * totalSpinAngularMomentum C geom st

theorem mergeFloeState_def (C : Finset ι) (geom : ι → CylindricalFloe) (st : ι → FloeState)
    (ρIce : ℝ) :
    mergeFloeState C geom st ρIce =
      { pos := (totalFloeMass C geom)⁻¹ • ∑ j ∈ C, (geom j).mass • (st j).pos
        angle := (∑ j ∈ C, (geom j).momentOfInertia)⁻¹ *
          ∑ j ∈ C, (geom j).momentOfInertia * (st j).angle
        vel := (totalFloeMass C geom)⁻¹ • totalLinearMomentum C geom st
        angVel := (mergeFloeGeom C geom ρIce).momentOfInertia⁻¹ *
          totalSpinAngularMomentum C geom st } := rfl

/-- Bundled merged superfloe particle for a cluster `C`. -/
noncomputable def mergeFloeCluster (C : Finset ι) (geom : ι → CylindricalFloe) (st : ι → FloeState)
    (ρIce : ℝ) : FloeParticle :=
  ⟨mergeFloeGeom C geom ρIce, mergeFloeState C geom st ρIce⟩

theorem mergeFloeCluster_def (C : Finset ι) (geom : ι → CylindricalFloe) (st : ι → FloeState)
    (ρIce : ℝ) :
    mergeFloeCluster C geom st ρIce =
      ⟨mergeFloeGeom C geom ρIce, mergeFloeState C geom st ρIce⟩ := rfl

/-- Any nonempty physical cluster with `0 < ρIce` yields a physically admissible superfloe. -/
theorem isPhysicalFloe_mergeFloeGeom {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    {ρIce : ℝ} (hρ : 0 < ρIce) :
    IsPhysicalFloe (mergeFloeGeom C geom ρIce) := by
  have hcsq : 0 < totalConcentrationSq C geom := totalConcentrationSq_pos hC geom hphys
  have hmass : 0 < totalFloeMass C geom := totalFloeMass_pos hC geom hphys
  refine ⟨Real.sqrt_pos.mpr hcsq, ?_, hρ⟩
  rw [mergeFloeGeom_def, superfloeThickness_def]
  exact div_pos hmass (mul_pos (mul_pos hρ Real.pi_pos) hcsq)

/-- Exact squared radius conservation: `(mergeFloeGeom C geom ρIce).radius ^ 2 = ∑ r_j^2`. -/
theorem mergeFloeGeom_sq_radius_eq (C : Finset ι) (geom : ι → CylindricalFloe) (ρIce : ℝ) :
    (mergeFloeGeom C geom ρIce).radius ^ 2 = totalConcentrationSq C geom := by
  rw [mergeFloeGeom_def]
  exact Real.sq_sqrt (totalConcentrationSq_nonneg C geom)

/-- Exact area conservation for a merged cluster. -/
theorem mergeFloeGeom_area_eq (C : Finset ι) (geom : ι → CylindricalFloe) (ρIce : ℝ) :
    (mergeFloeGeom C geom ρIce).area = totalConcentrationArea C geom := by
  rw [CylindricalFloe.area_def, mergeFloeGeom_sq_radius_eq,
    totalConcentrationArea_eq_pi_mul_totalConcentrationSq]

/-- Exact mass conservation for `mergeFloeGeom` under `superfloeThickness`. -/
theorem mergeFloeGeom_mass_eq {C : Finset ι} (hC : C.Nonempty) (geom : ι → CylindricalFloe)
    (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j)) {ρIce : ℝ} (hρ : 0 < ρIce) :
    (mergeFloeGeom C geom ρIce).mass = totalFloeMass C geom := by
  have hcsq : totalConcentrationSq C geom ≠ 0 :=
    (totalConcentrationSq_pos hC geom hphys).ne'
  rw [CylindricalFloe.mass_def, mergeFloeGeom_sq_radius_eq, mergeFloeGeom_def]
  dsimp only [superfloeThickness]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hρ.ne', hpi, hcsq]

/-- For every nonempty physical cluster `C` and `0 < ρIce`, substituting
`literalSuperfloeThickness` ($\tilde{m} / (\rho_{\mathrm{ice}} \pi^2 \tilde{r}^2)$) into
cylindrical mass yields $\tilde{m} / \pi \ne \tilde{m}$. -/
theorem literalSuperfloeThickness_mass_ne {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    {ρIce : ℝ} (hρ : 0 < ρIce) :
    (⟨Real.sqrt (totalConcentrationSq C geom), literalSuperfloeThickness C geom ρIce, ρIce⟩ :
        CylindricalFloe).mass = totalFloeMass C geom / Real.pi ∧
    (⟨Real.sqrt (totalConcentrationSq C geom), literalSuperfloeThickness C geom ρIce, ρIce⟩ :
        CylindricalFloe).mass ≠ totalFloeMass C geom := by
  have hmass_pos : 0 < totalFloeMass C geom := totalFloeMass_pos hC geom hphys
  have hcsq_ne : totalConcentrationSq C geom ≠ 0 :=
    (totalConcentrationSq_pos hC geom hphys).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm :
      (⟨Real.sqrt (totalConcentrationSq C geom), literalSuperfloeThickness C geom ρIce, ρIce⟩ :
          CylindricalFloe).mass = totalFloeMass C geom / Real.pi := by
    rw [CylindricalFloe.mass_mk, Real.sq_sqrt (totalConcentrationSq_nonneg C geom),
      literalSuperfloeThickness_def]
    field_simp [hρ.ne', hpi, hcsq_ne]
  refine ⟨hm, ?_⟩
  rw [hm]
  intro heq
  have hpi1 : Real.pi = 1 := by
    have : totalFloeMass C geom / Real.pi * Real.pi = totalFloeMass C geom * Real.pi := by
      rw [heq]
    rw [div_mul_cancel₀ _ hpi] at this
    exact (mul_right_cancel₀ hmass_pos.ne' (by linarith)).symm
  linarith [Real.two_le_pi]

/-- Concrete physical two-floe counterexample showing `literalSuperfloeThickness` on
`sampleTwoFloeGeom` violates cylindrical mass conservation (`mass ≠ totalFloeMass`). -/
theorem literalSuperfloeThickness_sampleTwoFloe_ne :
    (⟨Real.sqrt (totalConcentrationSq Finset.univ sampleTwoFloeGeom),
        literalSuperfloeThickness Finset.univ sampleTwoFloeGeom table2IceDensity,
        table2IceDensity⟩ : CylindricalFloe).mass ≠
      totalFloeMass Finset.univ sampleTwoFloeGeom :=
  (literalSuperfloeThickness_mass_ne Finset.univ_nonempty sampleTwoFloeGeom
    (fun j _ ↦ isPhysicalFloe_sampleTwoFloeGeom j) table2IceDensity_pos).2

/-- On any uniform-thickness physical cluster (`h^j = h₀ > 0`), `literalSuperfloeThickness`
yields $h_0 / \pi < h_0$, shrinking thickness below the cluster minimum. -/
theorem literalSuperfloeThickness_uniform_lt {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    {ρIce h₀ : ℝ} (hρ : 0 < ρIce) (hh₀ : 0 < h₀)
    (hdens : ∀ j ∈ C, (geom j).density = ρIce) (hthick : ∀ j ∈ C, (geom j).thickness = h₀) :
    literalSuperfloeThickness C geom ρIce = h₀ / Real.pi ∧
      literalSuperfloeThickness C geom ρIce < h₀ := by
  have hcsq_pos : 0 < totalConcentrationSq C geom := totalConcentrationSq_pos hC geom hphys
  have hmass : totalFloeMass C geom = ρIce * Real.pi * totalConcentrationSq C geom * h₀ := by
    rw [totalFloeMass_def, totalConcentrationSq_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [CylindricalFloe.mass_def, hdens j hj, hthick j hj]
  have hlit : literalSuperfloeThickness C geom ρIce = h₀ / Real.pi := by
    rw [literalSuperfloeThickness_def, hmass]
    field_simp [hρ.ne', Real.pi_ne_zero, hcsq_pos.ne']
  refine ⟨hlit, ?_⟩
  rw [hlit]
  exact div_lt_self hh₀ (by linarith [Real.two_le_pi])

/-- Repaired thickness equals the area-weighted average $\sum r_j^2 h_j / \sum r_j^2$ when all
floes share density `ρIce > 0`. -/
theorem superfloeThickness_eq_weighted_avg {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    {ρIce : ℝ} (hρ : 0 < ρIce) (hdens : ∀ j ∈ C, (geom j).density = ρIce) :
    superfloeThickness C geom ρIce =
      (∑ j ∈ C, (geom j).radius ^ 2 * (geom j).thickness) / totalConcentrationSq C geom := by
  have hcsq_ne : totalConcentrationSq C geom ≠ 0 :=
    (totalConcentrationSq_pos hC geom hphys).ne'
  have hmass : totalFloeMass C geom =
      (ρIce * Real.pi) * ∑ j ∈ C, (geom j).radius ^ 2 * (geom j).thickness := by
    rw [totalFloeMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [CylindricalFloe.mass_def, hdens j hj]; ring
  rw [superfloeThickness_def, hmass]
  field_simp [hρ.ne', Real.pi_ne_zero, hcsq_ne]

/-- Merging a singleton physical cluster `{j}` with `(geom j).density = ρIce` recovers `geom j`.
-/
theorem mergeFloeGeom_singleton (j : ι) (geom : ι → CylindricalFloe)
    (hphys : IsPhysicalFloe (geom j)) {ρIce : ℝ} (hdens : (geom j).density = ρIce) :
    mergeFloeGeom {j} geom ρIce = geom j := by
  have hρ : 0 < ρIce := hdens ▸ hphys.density_pos
  have hr : 0 < (geom j).radius := hphys.radius_pos
  ext
  · rw [mergeFloeGeom_def]
    dsimp only
    rw [totalConcentrationSq_singleton]
    exact Real.sqrt_sq hr.le
  · rw [mergeFloeGeom_def]
    dsimp only
    rw [superfloeThickness_eq_weighted_avg (Finset.singleton_nonempty j) geom
      (by simpa using hphys) hρ (by simpa using hdens),
      Finset.sum_singleton, totalConcentrationSq_singleton]
    exact mul_div_cancel_left₀ (geom j).thickness (pow_ne_zero 2 hr.ne')
  · rw [mergeFloeGeom_def]
    exact hdens.symm

/-- Merging a singleton physical cluster `{j}` with `(geom j).density = ρIce` recovers both the
geometry `geom j` and kinematic state `st j`. -/
theorem mergeFloeCluster_singleton (j : ι) (geom : ι → CylindricalFloe)
    (hphys : IsPhysicalFloe (geom j)) (st : ι → FloeState) {ρIce : ℝ}
    (hdens : (geom j).density = ρIce) :
    mergeFloeCluster {j} geom st ρIce = ⟨geom j, st j⟩ := by
  have hm_ne : (geom j).mass ≠ 0 := (@CylindricalFloe.mass_pos _ hphys).ne'
  have hI_ne : (geom j).momentOfInertia ≠ 0 := (@CylindricalFloe.momentOfInertia_pos _ hphys).ne'
  have hgeom : mergeFloeGeom {j} geom ρIce = geom j :=
    mergeFloeGeom_singleton j geom hphys hdens
  rw [mergeFloeCluster_def]
  congr 1
  ext <;> simp only [mergeFloeState_def, totalFloeMass_singleton, totalLinearMomentum_singleton,
    totalSpinAngularMomentum_singleton, Finset.sum_singleton, hgeom]
  · rw [smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  · rw [← mul_assoc, inv_mul_cancel₀ hI_ne, one_mul]
  · rw [smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  · rw [← mul_assoc, inv_mul_cancel₀ hI_ne, one_mul]

/-- **Convex-hull thickness preservation**: repaired superfloe thickness lies inside
`[hMin, hMax]` whenever all cluster floes have thickness in `[hMin, hMax]` and density `ρIce`. -/
theorem superfloeThickness_mem_Icc {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    {ρIce hMin hMax : ℝ} (hρ : 0 < ρIce) (hdens : ∀ j ∈ C, (geom j).density = ρIce)
    (hthick : ∀ j ∈ C, hMin ≤ (geom j).thickness ∧ (geom j).thickness ≤ hMax) :
    hMin ≤ superfloeThickness C geom ρIce ∧ superfloeThickness C geom ρIce ≤ hMax := by
  have hcsq_pos : 0 < totalConcentrationSq C geom := totalConcentrationSq_pos hC geom hphys
  rw [superfloeThickness_eq_weighted_avg hC geom hphys hρ hdens]
  have hlo : hMin * totalConcentrationSq C geom ≤
      ∑ j ∈ C, (geom j).radius ^ 2 * (geom j).thickness := by
    rw [totalConcentrationSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm hMin]
    exact mul_le_mul_of_nonneg_left (hthick j hj).1 (sq_nonneg _)
  have hhi : (∑ j ∈ C, (geom j).radius ^ 2 * (geom j).thickness) ≤
      hMax * totalConcentrationSq C geom := by
    rw [totalConcentrationSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm hMax]
    exact mul_le_mul_of_nonneg_left (hthick j hj).2 (sq_nonneg _)
  exact ⟨(le_div_iff₀ hcsq_pos).mpr hlo, (div_le_iff₀ hcsq_pos).mpr hhi⟩

/-- **Strict interior thickness preservation**: whenever a merged physical cluster contains two
floes with strictly different thicknesses, the repaired superfloe thickness lies strictly inside
`(hMin, hMax)`. -/
theorem superfloeThickness_mem_Ioo_of_lt {C : Finset ι} (geom : ι → CylindricalFloe)
    (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j)) {ρIce hMin hMax : ℝ} (hρ : 0 < ρIce)
    (hdens : ∀ j ∈ C, (geom j).density = ρIce)
    (hthick : ∀ j ∈ C, hMin ≤ (geom j).thickness ∧ (geom j).thickness ≤ hMax)
    {a b : ι} (ha : a ∈ C) (hb : b ∈ C) (hab : (geom a).thickness < (geom b).thickness) :
    hMin < superfloeThickness C geom ρIce ∧ superfloeThickness C geom ρIce < hMax := by
  have hC : C.Nonempty := ⟨a, ha⟩
  have hcsq_pos : 0 < totalConcentrationSq C geom := totalConcentrationSq_pos hC geom hphys
  rw [superfloeThickness_eq_weighted_avg hC geom hphys hρ hdens]
  have hlo : hMin * totalConcentrationSq C geom <
      ∑ j ∈ C, (geom j).radius ^ 2 * (geom j).thickness := by
    rw [totalConcentrationSq_def, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨b, hb, ?_⟩
    · rw [mul_comm hMin]
      exact mul_le_mul_of_nonneg_left (hthick j hj).1 (sq_nonneg _)
    · rw [mul_comm hMin]
      exact mul_lt_mul_of_pos_left ((hthick a ha).1.trans_lt hab)
        (pow_pos (hphys b hb).radius_pos 2)
  have hhi : (∑ j ∈ C, (geom j).radius ^ 2 * (geom j).thickness) <
      hMax * totalConcentrationSq C geom := by
    rw [totalConcentrationSq_def, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨a, ha, ?_⟩
    · rw [mul_comm hMax]
      exact mul_le_mul_of_nonneg_left (hthick j hj).2 (sq_nonneg _)
    · rw [mul_comm hMax]
      exact mul_lt_mul_of_pos_left (hab.trans_le (hthick b hb).2)
        (pow_pos (hphys a ha).radius_pos 2)
  exact ⟨(lt_div_iff₀ hcsq_pos).mpr hlo, (div_lt_iff₀ hcsq_pos).mpr hhi⟩

/-- If every floe in a nonempty physical cluster `C` has orientation `Ω₀`, then the merged
superfloe orientation equals `Ω₀`. -/
theorem mergeFloeState_angle_const {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    (st : ι → FloeState) (ρIce : ℝ) {Ω₀ : ℝ} (hangle : ∀ j ∈ C, (st j).angle = Ω₀) :
    (mergeFloeState C geom st ρIce).angle = Ω₀ := by
  have hI_pos : 0 < ∑ j ∈ C, (geom j).momentOfInertia :=
    Finset.sum_pos (fun j hj ↦ @CylindricalFloe.momentOfInertia_pos _ (hphys j hj)) hC
  rw [mergeFloeState_def]
  dsimp only
  have hsum : ∑ j ∈ C, (geom j).momentOfInertia * (st j).angle =
      (∑ j ∈ C, (geom j).momentOfInertia) * Ω₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hangle j hj]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hI_pos.ne', one_mul]

/-- Exact center-of-mass position identity (`\eqref{eq:spfx}`) for a merged cluster. -/
theorem mergeFloe_centerOfMass_eq {C : Finset ι} (hC : C.Nonempty) (geom : ι → CylindricalFloe)
    (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j)) (st : ι → FloeState) {ρIce : ℝ} (hρ : 0 < ρIce) :
    (mergeFloeGeom C geom ρIce).mass • (mergeFloeState C geom st ρIce).pos =
      ∑ j ∈ C, (geom j).mass • (st j).pos := by
  have hm_ne : totalFloeMass C geom ≠ 0 := (totalFloeMass_pos hC geom hphys).ne'
  rw [mergeFloeGeom_mass_eq hC geom hphys hρ, mergeFloeState_def]
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ hm_ne, one_smul]

/-- Exact linear momentum conservation for a merged cluster. -/
theorem mergeFloe_linearMomentum_eq {C : Finset ι} (hC : C.Nonempty) (geom : ι → CylindricalFloe)
    (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j)) (st : ι → FloeState) {ρIce : ℝ} (hρ : 0 < ρIce) :
    (mergeFloeGeom C geom ρIce).mass • (mergeFloeState C geom st ρIce).vel =
      totalLinearMomentum C geom st := by
  have hm_ne : totalFloeMass C geom ≠ 0 := (totalFloeMass_pos hC geom hphys).ne'
  rw [mergeFloeGeom_mass_eq hC geom hphys hρ, mergeFloeState_def]
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ hm_ne, one_smul]

/-- Exact spin angular momentum conservation for a merged cluster. -/
theorem mergeFloe_spinAngularMomentum_eq {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    (st : ι → FloeState) {ρIce : ℝ} (hρ : 0 < ρIce) :
    (mergeFloeGeom C geom ρIce).momentOfInertia * (mergeFloeState C geom st ρIce).angVel =
      totalSpinAngularMomentum C geom st := by
  have hm_phys : IsPhysicalFloe (mergeFloeGeom C geom ρIce) :=
    isPhysicalFloe_mergeFloeGeom hC geom hphys hρ
  have hI_ne : (mergeFloeGeom C geom ρIce).momentOfInertia ≠ 0 :=
    (@CylindricalFloe.momentOfInertia_pos _ hm_phys).ne'
  rw [mergeFloeState_def]
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ hI_ne, one_mul]

/-- Superfloe radius is at least every constituent radius in `C`. -/
theorem le_mergeFloeGeom_radius {C : Finset ι} (geom : ι → CylindricalFloe) (ρIce : ℝ)
    {j : ι} (hj : j ∈ C) :
    (geom j).radius ≤ (mergeFloeGeom C geom ρIce).radius := by
  rw [mergeFloeGeom_def]
  exact Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (geom i).radius) hj)

/-- **Translational kinetic energy Jensen dissipation**: merging a physical cluster never increases
translational kinetic energy. -/
theorem mergeFloe_translationalKE_le {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    (st : ι → FloeState) {ρIce : ℝ} (hρ : 0 < ρIce) :
    (1 / 2 : ℝ) * (mergeFloeGeom C geom ρIce).mass *
        ‖(mergeFloeState C geom st ρIce).vel‖ ^ 2 ≤
      totalTranslationalKE C geom st := by
  let vtilde := (mergeFloeState C geom st ρIce).vel
  have hmom : (mergeFloeGeom C geom ρIce).mass • vtilde = totalLinearMomentum C geom st :=
    mergeFloe_linearMomentum_eq hC geom hphys st hρ
  have hm_eq : (mergeFloeGeom C geom ρIce).mass = totalFloeMass C geom :=
    mergeFloeGeom_mass_eq hC geom hphys hρ
  have hdev_nonneg : 0 ≤ ∑ j ∈ C, (geom j).mass * ‖(st j).vel - vtilde‖ ^ 2 :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (@CylindricalFloe.mass_pos _ (hphys j hj)).le (sq_nonneg _)
  have hid :
      ∑ j ∈ C, (geom j).mass * ‖(st j).vel - vtilde‖ ^ 2 =
        (∑ j ∈ C, (geom j).mass * ‖(st j).vel‖ ^ 2) -
          (mergeFloeGeom C geom ρIce).mass * ‖vtilde‖ ^ 2 := by
    have hpt : ∀ j : ι, (geom j).mass * ‖(st j).vel - vtilde‖ ^ 2 =
        (geom j).mass * ‖(st j).vel‖ ^ 2 -
          2 * inner ℝ ((geom j).mass • (st j).vel) vtilde +
          (geom j).mass * ‖vtilde‖ ^ 2 := fun j ↦ by
      rw [norm_sub_sq_real, real_inner_smul_left]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [← sum_inner, ← totalLinearMomentum_def, ← totalFloeMass_def, ← hm_eq, ← hmom,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [totalTranslationalKE_def]
  linarith

/-- **Rotational kinetic energy Jensen dissipation**: merging a physical cluster never increases
spin rotational kinetic energy ($\tilde{I} = \tilde{m} \tilde{r}^2 \ge \sum I_j$). -/
theorem mergeFloe_rotationalKE_le {C : Finset ι} (hC : C.Nonempty)
    (geom : ι → CylindricalFloe) (hphys : ∀ j ∈ C, IsPhysicalFloe (geom j))
    (st : ι → FloeState) {ρIce : ℝ} (hρ : 0 < ρIce) :
    (1 / 2 : ℝ) * (mergeFloeGeom C geom ρIce).momentOfInertia *
        (mergeFloeState C geom st ρIce).angVel ^ 2 ≤
      totalRotationalKE C geom st := by
  have hm_eq : (mergeFloeGeom C geom ρIce).mass = totalFloeMass C geom :=
    mergeFloeGeom_mass_eq hC geom hphys hρ
  have hI_ge : ∑ j ∈ C, (geom j).momentOfInertia ≤ (mergeFloeGeom C geom ρIce).momentOfInertia := by
    rw [CylindricalFloe.momentOfInertia_def, hm_eq, mergeFloeGeom_sq_radius_eq,
      totalFloeMass_def, totalConcentrationSq_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [CylindricalFloe.momentOfInertia_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (geom i).radius) hj)
      (@CylindricalFloe.mass_pos _ (hphys j hj)).le
  have hI_pos : 0 < (mergeFloeGeom C geom ρIce).momentOfInertia :=
    @CylindricalFloe.momentOfInertia_pos _ (isPhysicalFloe_mergeFloeGeom hC geom hphys hρ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq C
    (fun j ↦ Real.sqrt (geom j).momentOfInertia)
    (fun j ↦ Real.sqrt (geom j).momentOfInertia * (st j).angVel)
  have hcs_simp :
      totalSpinAngularMomentum C geom st ^ 2 ≤
        (∑ j ∈ C, (geom j).momentOfInertia) * ∑ j ∈ C, (geom j).momentOfInertia *
          (st j).angVel ^ 2 := by
    have h1 : ∑ j ∈ C, Real.sqrt (geom j).momentOfInertia *
        (Real.sqrt (geom j).momentOfInertia * (st j).angVel) =
        totalSpinAngularMomentum C geom st := by
      rw [totalSpinAngularMomentum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc,
        Real.mul_self_sqrt (@CylindricalFloe.momentOfInertia_pos _ (hphys j hj)).le]
    have h2 : ∑ j ∈ C, Real.sqrt (geom j).momentOfInertia ^ 2 =
        ∑ j ∈ C, (geom j).momentOfInertia := by
      refine Finset.sum_congr rfl fun j hj ↦
        Real.sq_sqrt (@CylindricalFloe.momentOfInertia_pos _ (hphys j hj)).le
    have h3 : ∑ j ∈ C, (Real.sqrt (geom j).momentOfInertia * (st j).angVel) ^ 2 =
        ∑ j ∈ C, (geom j).momentOfInertia * (st j).angVel ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mul_pow, Real.sq_sqrt (@CylindricalFloe.momentOfInertia_pos _ (hphys j hj)).le]
    rwa [h1, h2, h3] at hcs
  have hL : (mergeFloeGeom C geom ρIce).momentOfInertia *
      (mergeFloeState C geom st ρIce).angVel = totalSpinAngularMomentum C geom st :=
    mergeFloe_spinAngularMomentum_eq hC geom hphys st hρ
  have hdiv : (mergeFloeGeom C geom ρIce).momentOfInertia *
      (mergeFloeState C geom st ρIce).angVel ^ 2 ≤
      ∑ j ∈ C, (geom j).momentOfInertia * (st j).angVel ^ 2 := by
    have hsq : totalSpinAngularMomentum C geom st ^ 2 =
        ((mergeFloeGeom C geom ρIce).momentOfInertia *
          (mergeFloeState C geom st ρIce).angVel) ^ 2 := by rw [hL]
    rw [hsq, mul_pow] at hcs_simp
    have hchain : (mergeFloeGeom C geom ρIce).momentOfInertia ^ 2 *
        (mergeFloeState C geom st ρIce).angVel ^ 2 ≤
        (mergeFloeGeom C geom ρIce).momentOfInertia *
          ∑ j ∈ C, (geom j).momentOfInertia * (st j).angVel ^ 2 := by
      calc (mergeFloeGeom C geom ρIce).momentOfInertia ^ 2 *
            (mergeFloeState C geom st ρIce).angVel ^ 2
          ≤ (∑ j ∈ C, (geom j).momentOfInertia) *
              ∑ j ∈ C, (geom j).momentOfInertia * (st j).angVel ^ 2 := hcs_simp
        _ ≤ (mergeFloeGeom C geom ρIce).momentOfInertia *
              ∑ j ∈ C, (geom j).momentOfInertia * (st j).angVel ^ 2 :=
            mul_le_mul_of_nonneg_right hI_ge (Finset.sum_nonneg fun j hj ↦
              mul_nonneg (@CylindricalFloe.momentOfInertia_pos _ (hphys j hj)).le (sq_nonneg _))
    rw [sq, mul_assoc] at hchain
    exact (mul_le_mul_iff_right₀ hI_pos).mp hchain
  rw [totalRotationalKE_def]
  linarith

/-- **Full partitioned superfloe conservation**: keeping `large` floes intact and merging each
cluster in a pairwise-disjoint family `clusters` preserves all four physical constraints
identically. -/
theorem partitionSuperfloe_conserves_physics {κ : Type*} [DecidableEq ι]
    (large : Finset ι) (clusters : Finset κ) (cluster : κ → Finset ι)
    (hdisj : (clusters : Set κ).PairwiseDisjoint cluster)
    (hne : ∀ k ∈ clusters, (cluster k).Nonempty)
    (hdisjLS : Disjoint large (clusters.biUnion cluster))
    (geom : ι → CylindricalFloe) (st : ι → FloeState)
    (hphys : ∀ j ∈ large ∪ clusters.biUnion cluster, IsPhysicalFloe (geom j))
    {ρIce : ℝ} (hρ : 0 < ρIce) :
    let geomRed : ι ⊕ κ → CylindricalFloe :=
      Sum.elim geom (fun k ↦ mergeFloeGeom (cluster k) geom ρIce)
    let stRed : ι ⊕ κ → FloeState :=
      Sum.elim st (fun k ↦ mergeFloeState (cluster k) geom st ρIce)
    HasSuperfloePhysicsConstraints (large ∪ clusters.biUnion cluster) geom st
      (large.disjSum clusters) geomRed stRed := by
  intro geomRed stRed
  have hphys_c : ∀ k ∈ clusters, ∀ j ∈ cluster k, IsPhysicalFloe (geom j) := fun k hk j hj ↦
    hphys j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, hj⟩))
  rw [hasSuperfloePhysicsConstraints_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [totalFloeMass_def, Finset.sum_disjSum, totalFloeMass_union hdisjLS,
      totalFloeMass_biUnion clusters cluster hdisj geom, totalFloeMass_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact mergeFloeGeom_mass_eq (hne k hk) geom (hphys_c k hk) hρ
  · rw [totalConcentrationSq_def, Finset.sum_disjSum, totalConcentrationSq_union hdisjLS,
      totalConcentrationSq_biUnion clusters cluster hdisj geom, totalConcentrationSq_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact mergeFloeGeom_sq_radius_eq (cluster k) geom ρIce
  · rw [totalLinearMomentum_def, Finset.sum_disjSum, totalLinearMomentum_union hdisjLS,
      totalLinearMomentum_biUnion clusters cluster hdisj geom st, totalLinearMomentum_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact mergeFloe_linearMomentum_eq (hne k hk) geom (hphys_c k hk) st hρ
  · rw [totalSpinAngularMomentum_def, Finset.sum_disjSum, totalSpinAngularMomentum_union hdisjLS,
      totalSpinAngularMomentum_biUnion clusters cluster hdisj geom st, totalSpinAngularMomentum_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact mergeFloe_spinAngularMomentum_eq (hne k hk) geom (hphys_c k hk) st hρ

end ClusterMerging

/-! ### 3. Sorting Discrepancy (Section 3.1, line 366) -/

/-- If `L` floe radii are sorted in *ascending* order (`Monotone r`) and are not all equal
(`∃ a b, r a < r b`), taking the first `L₀` indices (`0 < L₀ < L`) retains a floe strictly
smaller than one in the omitted tail. -/
theorem ascending_first_slice_not_largest {L L₀ : ℕ} (hL₀ : 0 < L₀) (hlt : L₀ < L)
    (r : Fin L → ℝ) (hmono : Monotone r) (hnonconst : ∃ a b : Fin L, r a < r b) :
    ∃ i : Fin L, i.1 < L₀ ∧ ∃ j : Fin L, L₀ ≤ j.1 ∧ r i < r j := by
  obtain ⟨a, b, hab⟩ := hnonconst
  have h0a : r ⟨0, hL₀.trans hlt⟩ ≤ r a := hmono (Fin.mk_le_mk.mpr (Nat.zero_le a.1))
  have hbL : r b ≤ r ⟨L - 1, by omega⟩ :=
    hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt b.2))
  exact ⟨⟨0, hL₀.trans hlt⟩, hL₀, ⟨L - 1, by omega⟩, by dsimp; omega,
    lt_of_le_of_lt h0a (lt_of_lt_of_le hab hbL)⟩

/-- Concrete physical-floe counterexample to ascending-radius retention: sorting `sampleSmallFloe`
($r = 1510\,\mathrm{m}$) and `sampleLargeFloe` ($r = 4220\,\mathrm{m}$) in ascending order places
`sampleSmallFloe` at index `0`, so retaining the first `L₀ = 1` floe keeps the smaller floe rather
than `sampleLargeFloe`. -/
theorem ascending_sampleTwoFloe_retains_smaller :
    ∃ floes : Fin 2 → CylindricalFloe,
      (∀ i, IsPhysicalFloe (floes i)) ∧
      Monotone (fun i ↦ (floes i).radius) ∧
      (∃ i : Fin 2, i.1 < 1 ∧ ∃ j : Fin 2, 1 ≤ j.1 ∧ (floes i).radius < (floes j).radius) := by
  let floes : Fin 2 → CylindricalFloe := fun i ↦ if i = 0 then sampleSmallFloe else sampleLargeFloe
  have hphys : ∀ i : Fin 2, IsPhysicalFloe (floes i) := fun i ↦ by
    fin_cases i <;> dsimp [floes] <;> infer_instance
  have hmono : Monotone (fun i ↦ (floes i).radius) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact sampleSmallFloe_radius_lt_sampleLargeFloe.le
    · simp at hij
    · exact le_rfl
  refine ⟨floes, hphys, hmono, ?_⟩
  exact ascending_first_slice_not_largest (L := 2) (L₀ := 1) one_pos (by omega)
    (fun i ↦ (floes i).radius) hmono ⟨0, 1, sampleSmallFloe_radius_lt_sampleLargeFloe⟩

/-- Sorting floe radii in *descending* order (`Antitone r`) guarantees that every floe in the
retained prefix `i < L₀` has radius at least every floe in the parameterized tail `L₀ ≤ j`. -/
theorem descending_first_slice_ge {L L₀ : ℕ} (r : Fin L → ℝ) (hanti : Antitone r)
    {i j : Fin L} (hi : i.1 < L₀) (hj : L₀ ≤ j.1) : r j ≤ r i :=
  hanti (Fin.mk_le_mk.mpr (hi.le.trans hj))

end Papers.arxiv_2105_13569

end
