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
public import Papers.arxiv_2105_13569.OceanField
public import Papers.arxiv_2105_13569.ContactDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coupled Sea-Ice Floe DEM Equations of Motion, Ocean Drag, and Conservation Laws

Formalizes collection-level contact force and torque aggregation, subgrid contact force splitting,
quadratic ocean velocity drag and vorticity torque, continuous-time coupled ODE trajectories,
Galilean boost invariance, linear momentum conservation laws, explicit Euler–Maruyama time
stepping, and concrete comoving trajectory witnesses from Chen, Deng, and Stechmann, *Superfloe
Parameterization with Physics Constraints for Uncertainty Quantification of Sea Ice Floes*
(`arXiv:2105.13569`).

## Main declarations

* `Papers.arxiv_2105_13569.totalContactForce`, `Papers.arxiv_2105_13569.totalContactTorque`,
  `Papers.arxiv_2105_13569.subgridContactForce`, `Papers.arxiv_2105_13569.subgridContactTorque`,
  `Papers.arxiv_2105_13569.totalContactForce_disjUnion`,
  `Papers.arxiv_2105_13569.totalContactTorque_disjUnion`,
  `Papers.arxiv_2105_13569.sum_totalContactForce_eq_zero`: finite-collection contact force and
  torque aggregation, disjoint subgrid force splitting (`\eqref{eq:cf}`), and instantaneous
  Newton third-law cancellation.
* `Papers.arxiv_2105_13569.oceanDragForce`, `Papers.arxiv_2105_13569.oceanDragTorque`,
  `Papers.arxiv_2105_13569.oceanDragForce_galilean`,
  `Papers.arxiv_2105_13569.IsFloeOceanTrajectoryOn`,
  `Papers.arxiv_2105_13569.isFloeOceanTrajectoryOn_galilean`,
  `Papers.arxiv_2105_13569.hasDerivAt_totalLinearMomentum_of_dem`,
  `Papers.arxiv_2105_13569.totalLinearMomentum_const_of_zero_oceanDrag`,
  `Papers.arxiv_2105_13569.stepFloeStateEuler`,
  `Papers.arxiv_2105_13569.totalLinearMomentum_stepFloeStateEuler_zero_drag`,
  `Papers.arxiv_2105_13569.stepDEMSystemEuler`,
  `Papers.arxiv_2105_13569.stepDEMSystemEuler_floe_zero_drag_momentum`,
  `Papers.arxiv_2105_13569.stepDEMSystemEuler_oceanMode_re_im`: quadratic ocean
  drag (`\eqref{eq:vo}`) and torque (`\eqref{eq:otk}`), Galilean boost invariance, coupled
  continuous-time DEM equations of motion (`\eqref{eq:pde}`), continuous-time and discrete-time
  momentum conservation under vanishing ocean drag, and explicit coupled Euler–Maruyama
  discretization.
* `Papers.arxiv_2105_13569.exists_comoving_dem_trajectory_witness`,
  `Papers.arxiv_2105_13569.exists_nonzero_comoving_dem_trajectory_witness`,
  `Papers.arxiv_2105_13569.exists_colliding_dem_trajectory_witness`: concrete physical
  two-floe trajectory witnesses (stationary empty-mode, non-stationary nonzero-velocity
  nonempty-mode, and actively colliding balanced by spatially inhomogeneous ocean modes)
  satisfying `Papers.arxiv_2105_13569.IsFloeOceanTrajectoryOn`.

## Source correspondence

Anchored to `superfloe_arXiv.tex`:
* Section 2.1 (line 229): Galilean transformation eliminating a homogeneous background velocity.
* Section 2.3 (`\eqref{eq:vo}`, `\eqref{eq:otk}`, lines 265–296): quadratic ocean drag force and
  rotational vorticity torque.
* Section 2.4 (`\eqref{eq:pde}`, `\eqref{pde_x}`, `\eqref{pde_Omega}`, `\eqref{pde_v}`,
  `\eqref{pde_omega}`, lines 318–332): coupled DEM equations of motion.
* Section 4.2(b) (`\eqref{eq:cf}`, lines 580–585): subgrid contact force and torque on large floes.

## Formalization notes

* Line 324 (`\eqref{pde_omega}`) writes a scalar LHS `I^l d\omega^l / dt` and scalar first RHS
  term `(r^l n^{lj} × f_t^{lj}) · \hat{z}` alongside an un-projected vector ocean torque term
  `\widetilde{\beta}^l (\nabla × u_o / 2 - \omega^l \hat{z}) |...|` without `· \hat{z}`;
  `Papers.arxiv_2105_13569.IsFloeOceanTrajectoryOn` uses the scalar `\hat{z}`-component
  `Papers.arxiv_2105_13569.oceanDragTorque`.
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

open scoped BigOperators Matrix

/-! ### 1. Collection Contact Forces and Subgrid Splitting -/

section CollectionContactForces

variable {ι : Type*}

/-- Total contact force $\mathbf{f}_c^l = \sum_{j \in s} \mathbf{f}^{lj}$ acting on floe `l` from
floes in `s`. -/
noncomputable def totalContactForce (p : ι → ι → FloeContactParams) (s : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) : EuclideanSpace ℝ (Fin 2) :=
  ∑ j ∈ s, pairwiseContactForce (p l j) (geom l).radius (geom j).radius (st l) (st j)

theorem totalContactForce_def (p : ι → ι → FloeContactParams) (s : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) :
    totalContactForce p s geom st l =
      ∑ j ∈ s, pairwiseContactForce (p l j) (geom l).radius (geom j).radius (st l) (st j) := rfl

/-- Total contact torque $\sum_{j \in s} (r^l \mathbf{n}^{lj} \times \mathbf{f}^{lj}) \cdot
\hat{\mathbf{z}}$ acting on floe `l` from floes in `s`. -/
noncomputable def totalContactTorque (p : ι → ι → FloeContactParams) (s : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) : ℝ :=
  ∑ j ∈ s, pairwiseContactTorque (p l j) (geom l).radius (geom j).radius (st l) (st j)

theorem totalContactTorque_def (p : ι → ι → FloeContactParams) (s : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) :
    totalContactTorque p s geom st l =
      ∑ j ∈ s, pairwiseContactTorque (p l j) (geom l).radius (geom j).radius (st l) (st j) := rfl

/-- Subgrid contact force acting on floe `l` from a subgrid or superfloe subset `sub`. -/
noncomputable def subgridContactForce (p : ι → ι → FloeContactParams) (sub : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) : EuclideanSpace ℝ (Fin 2) :=
  totalContactForce p sub geom st l

theorem subgridContactForce_def (p : ι → ι → FloeContactParams) (sub : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) :
    subgridContactForce p sub geom st l = totalContactForce p sub geom st l := rfl

/-- Subgrid contact torque acting on floe `l` from a subgrid or superfloe subset `sub`. -/
noncomputable def subgridContactTorque (p : ι → ι → FloeContactParams) (sub : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) : ℝ :=
  totalContactTorque p sub geom st l

theorem subgridContactTorque_def (p : ι → ι → FloeContactParams) (sub : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) :
    subgridContactTorque p sub geom st l = totalContactTorque p sub geom st l := rfl

/-- Exact additive split of total contact force into large-floe and subgrid contributions. -/
theorem totalContactForce_disjUnion (p : ι → ι → FloeContactParams) {s₁ s₂ : Finset ι}
    (hdisj : Disjoint s₁ s₂) (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) :
    totalContactForce p (s₁.disjUnion s₂ hdisj) geom st l =
      totalContactForce p s₁ geom st l + subgridContactForce p s₂ geom st l :=
  Finset.sum_disjUnion hdisj

/-- Exact additive split of total contact torque into large-floe and subgrid contributions. -/
theorem totalContactTorque_disjUnion (p : ι → ι → FloeContactParams) {s₁ s₂ : Finset ι}
    (hdisj : Disjoint s₁ s₂) (geom : ι → CylindricalFloe) (st : ι → FloeState) (l : ι) :
    totalContactTorque p (s₁.disjUnion s₂ hdisj) geom st l =
      totalContactTorque p s₁ geom st l + subgridContactTorque p s₂ geom st l :=
  Finset.sum_disjUnion hdisj

/-- **Instantaneous conservation of total contact force**: for symmetric contact parameters
`p l j = p j l`, the sum of all pairwise contact forces over `s` vanishes identically (`0`). -/
theorem sum_totalContactForce_eq_zero {p : ι → ι → FloeContactParams}
    (hsym : ∀ l j, p l j = p j l) (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) :
    ∑ l ∈ s, totalContactForce p s geom st l = 0 := by
  have hswap :
      ∑ l ∈ s, totalContactForce p s geom st l =
        - ∑ l ∈ s, totalContactForce p s geom st l := by
    simp only [totalContactForce_def]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym l j]
    exact (neg_eq_iff_eq_neg.mpr (pairwiseContactForce_swap (p j l) (geom l).radius
      (geom j).radius (st l) (st j))).symm
  have h2 : (2 : ℝ) • (∑ l ∈ s, totalContactForce p s geom st l) = 0 := by
    rw [two_smul]
    nth_rw 2 [hswap]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end CollectionContactForces

/-! ### 2. Quadratic Ocean Drag/Torque & Coupled DEM Equations of Motion (`\eqref{eq:pde}`) -/

/-- Quadratic ocean drag force $\mathbf{f}_o^l = \widetilde{\alpha}^l (\mathbf{u}_o - \mathbf{v}^l)
|\mathbf{u}_o - \mathbf{v}^l|$. -/
noncomputable def oceanDragForce (d₀ ρo r : ℝ) (uO v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  oceanDragCoeff d₀ ρo r • (‖uO - v‖ • (uO - v))

theorem oceanDragForce_def (d₀ ρo r : ℝ) (uO v : EuclideanSpace ℝ (Fin 2)) :
    oceanDragForce d₀ ρo r uO v = oceanDragCoeff d₀ ρo r • (‖uO - v‖ • (uO - v)) := rfl

@[simp, grind =]
theorem oceanDragForce_self (d₀ ρo r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    oceanDragForce d₀ ρo r v v = 0 := by
  simp [oceanDragForce_def]

@[simp, grind =]
theorem oceanDragForce_zero_coeff (ρo r : ℝ) (uO v : EuclideanSpace ℝ (Fin 2)) :
    oceanDragForce 0 ρo r uO v = 0 := by
  simp [oceanDragForce_def, oceanDragCoeff_def]

/-- **Galilean boost invariance of quadratic ocean drag** (Section 2.1, line 229): shifting both
the ocean velocity `uO` and the floe velocity `v` by `dv` leaves `oceanDragForce` invariant. -/
theorem oceanDragForce_galilean (d₀ ρo r : ℝ) (uO v dv : EuclideanSpace ℝ (Fin 2)) :
    oceanDragForce d₀ ρo r (uO + dv) (v + dv) = oceanDragForce d₀ ρo r uO v := by
  rw [oceanDragForce_def, oceanDragForce_def, add_sub_add_right_eq_sub]

/-- Quadratic ocean rotational drag torque
$t_o^l = \widetilde{\beta}^l (\frac{1}{2}(\nabla \times \mathbf{u}_o)_z - \omega^l)
|\frac{1}{2}(\nabla \times \mathbf{u}_o)_z - \omega^l|$. -/
noncomputable def oceanDragTorque (d₀ ρo r vortZ ω : ℝ) : ℝ :=
  oceanTorqueCoeff d₀ ρo r * (vortZ / 2 - ω) * |vortZ / 2 - ω|

theorem oceanDragTorque_def (d₀ ρo r vortZ ω : ℝ) :
    oceanDragTorque d₀ ρo r vortZ ω =
      oceanTorqueCoeff d₀ ρo r * (vortZ / 2 - ω) * |vortZ / 2 - ω| := rfl

@[simp, grind =]
theorem oceanDragTorque_zero_coeff (ρo r vortZ ω : ℝ) :
    oceanDragTorque 0 ρo r vortZ ω = 0 := by
  simp [oceanDragTorque_def, oceanTorqueCoeff_def]

/-- Coupled continuous-time floe equations of motion over time interval `I : Set ℝ`, driven by
ocean Fourier spectrum `(domainLen, oceanSet, modes, uHat)`. -/
def IsFloeOceanTrajectoryOn {ι κ : Type*} (s : Finset ι) (geom : ι → CylindricalFloe)
    (p : ι → ι → FloeContactParams) (d₀ ρo domainLen : ℝ) (oceanSet : Finset κ)
    (modes : κ → OceanModeSpec) (uHat : ℝ → κ → ℂ) (I : Set ℝ) (traj : ℝ → ι → FloeState) :
    Prop :=
  ∀ t ∈ I, ∀ l ∈ s,
    HasDerivAt (fun τ ↦ (traj τ l).pos) (traj t l).vel t ∧
    HasDerivAt (fun τ ↦ (traj τ l).angle) (traj t l).angVel t ∧
    HasDerivAt (fun τ ↦ (geom l).mass • (traj τ l).vel)
      (totalContactForce p s geom (traj t) l +
        oceanDragForce d₀ ρo (geom l).radius
          (oceanVelocityField domainLen oceanSet modes (uHat t) (traj t l).pos)
          (traj t l).vel) t ∧
    HasDerivAt (fun τ ↦ (geom l).momentOfInertia * (traj τ l).angVel)
      (totalContactTorque p s geom (traj t) l +
        oceanDragTorque d₀ ρo (geom l).radius
          (fourierVorticity domainLen oceanSet modes (uHat t) (traj t l).pos)
          (traj t l).angVel) t

theorem isFloeOceanTrajectoryOn_def {ι κ : Type*} (s : Finset ι) (geom : ι → CylindricalFloe)
    (p : ι → ι → FloeContactParams) (d₀ ρo domainLen : ℝ) (oceanSet : Finset κ)
    (modes : κ → OceanModeSpec) (uHat : ℝ → κ → ℂ) (I : Set ℝ) (traj : ℝ → ι → FloeState) :
    IsFloeOceanTrajectoryOn s geom p d₀ ρo domainLen oceanSet modes uHat I traj ↔
      ∀ t ∈ I, ∀ l ∈ s,
        HasDerivAt (fun τ ↦ (traj τ l).pos) (traj t l).vel t ∧
        HasDerivAt (fun τ ↦ (traj τ l).angle) (traj t l).angVel t ∧
        HasDerivAt (fun τ ↦ (geom l).mass • (traj τ l).vel)
          (totalContactForce p s geom (traj t) l +
            oceanDragForce d₀ ρo (geom l).radius
              (oceanVelocityField domainLen oceanSet modes (uHat t) (traj t l).pos)
              (traj t l).vel) t ∧
        HasDerivAt (fun τ ↦ (geom l).momentOfInertia * (traj τ l).angVel)
          (totalContactTorque p s geom (traj t) l +
            oceanDragTorque d₀ ρo (geom l).radius
              (fourierVorticity domainLen oceanSet modes (uHat t) (traj t l).pos)
              (traj t l).angVel) t := Iff.rfl

/-- **Galilean boost invariance of coupled DEM trajectories** (Section 2.1, line 229; Section 2.4,
`\eqref{eq:pde}`): boosting floe positions by `t • dv`, floe velocities by `dv`, and the ocean
velocity field by `dv` (while preserving vorticity at shifted positions) maps any solution of
`IsFloeOceanTrajectoryOn` to a solution. -/
theorem isFloeOceanTrajectoryOn_galilean {ι κ : Type*} {s : Finset ι}
    {geom : ι → CylindricalFloe} {p : ι → ι → FloeContactParams} {d₀ ρo domainLen : ℝ}
    {oceanSet : Finset κ} {modes : κ → OceanModeSpec} {uHat uHatBoost : ℝ → κ → ℂ} {I : Set ℝ}
    {traj : ℝ → ι → FloeState}
    (hdem : IsFloeOceanTrajectoryOn s geom p d₀ ρo domainLen oceanSet modes uHat I traj)
    (dv : EuclideanSpace ℝ (Fin 2))
    (huVel : ∀ t ∈ I, ∀ l ∈ s,
      oceanVelocityField domainLen oceanSet modes (uHatBoost t) ((traj t l).pos + t • dv) =
        oceanVelocityField domainLen oceanSet modes (uHat t) (traj t l).pos + dv)
    (huVort : ∀ t ∈ I, ∀ l ∈ s,
      fourierVorticity domainLen oceanSet modes (uHatBoost t) ((traj t l).pos + t • dv) =
        fourierVorticity domainLen oceanSet modes (uHat t) (traj t l).pos) :
    IsFloeOceanTrajectoryOn s geom p d₀ ρo domainLen oceanSet modes uHatBoost I
      (fun t l ↦
        { traj t l with pos := (traj t l).pos + t • dv, vel := (traj t l).vel + dv }) := by
  intro t ht l hl
  obtain ⟨hpos, hang, hvel, hangVel⟩ := hdem t ht l hl
  have hcf :
      totalContactForce p s geom
          (fun j ↦
            { traj t j with pos := (traj t j).pos + t • dv, vel := (traj t j).vel + dv }) l =
        totalContactForce p s geom (traj t) l := by
    simp only [totalContactForce_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact pairwiseContactForce_galilean (p l j) (geom l).radius (geom j).radius
      (traj t l) (traj t j) (t • dv) dv
  have hct :
      totalContactTorque p s geom
          (fun j ↦
            { traj t j with pos := (traj t j).pos + t • dv, vel := (traj t j).vel + dv }) l =
        totalContactTorque p s geom (traj t) l := by
    simp only [totalContactTorque_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact pairwiseContactTorque_galilean (p l j) (geom l).radius (geom j).radius
      (traj t l) (traj t j) (t • dv) dv
  refine ⟨?_, hang, ?_, ?_⟩
  · simpa only [one_smul] using hpos.fun_add ((hasDerivAt_id' t).smul_const dv)
  · dsimp only
    rw [hcf, huVel t ht l hl, oceanDragForce_galilean]
    simpa only [smul_add] using hvel.add_const ((geom l).mass • dv)
  · dsimp only
    rw [hct, huVort t ht l hl]
    exact hangVel

/-- Exact time derivative of `totalLinearMomentum` along a coupled DEM trajectory equals the sum
of ocean drag forces (`totalContactForce` cancels identically). -/
theorem hasDerivAt_totalLinearMomentum_of_dem {ι κ : Type*} {s : Finset ι}
    {geom : ι → CylindricalFloe} {p : ι → ι → FloeContactParams}
    (hsym : ∀ l j, p l j = p j l) {d₀ ρo domainLen : ℝ} {oceanSet : Finset κ}
    {modes : κ → OceanModeSpec} {uHat : ℝ → κ → ℂ} {I : Set ℝ} {traj : ℝ → ι → FloeState}
    (hdem : IsFloeOceanTrajectoryOn s geom p d₀ ρo domainLen oceanSet modes uHat I traj)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ totalLinearMomentum s geom (traj τ))
      (∑ l ∈ s, oceanDragForce d₀ ρo (geom l).radius
        (oceanVelocityField domainLen oceanSet modes (uHat t) (traj t l).pos)
        (traj t l).vel) t := by
  have hsum := HasDerivAt.fun_sum fun l hl ↦ (hdem t ht l hl).2.2.1
  have hcancel :
      ∑ l ∈ s, (totalContactForce p s geom (traj t) l +
        oceanDragForce d₀ ρo (geom l).radius
          (oceanVelocityField domainLen oceanSet modes (uHat t) (traj t l).pos)
          (traj t l).vel) =
      ∑ l ∈ s, oceanDragForce d₀ ρo (geom l).radius
        (oceanVelocityField domainLen oceanSet modes (uHat t) (traj t l).pos)
        (traj t l).vel := by
    rw [Finset.sum_add_distrib, sum_totalContactForce_eq_zero hsym s geom (traj t), zero_add]
  rw [hcancel] at hsum
  simpa only [totalLinearMomentum_def] using hsum

/-- **Total linear momentum conservation in collision-dominated (zero ocean drag) flow**: along any
coupled DEM trajectory on `[a, b]` with `d₀ = 0`, `totalLinearMomentum` is invariant in time. -/
theorem totalLinearMomentum_const_of_zero_oceanDrag {ι κ : Type*} {s : Finset ι}
    {geom : ι → CylindricalFloe} {p : ι → ι → FloeContactParams}
    (hsym : ∀ l j, p l j = p j l) {ρo domainLen : ℝ} {oceanSet : Finset κ}
    {modes : κ → OceanModeSpec} {uHat : ℝ → κ → ℂ} {a b : ℝ} {traj : ℝ → ι → FloeState}
    (hdem : IsFloeOceanTrajectoryOn s geom p 0 ρo domainLen oceanSet modes uHat (Set.Icc a b) traj)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    totalLinearMomentum s geom (traj t) = totalLinearMomentum s geom (traj a) := by
  have hzero : ∀ τ ∈ Set.Icc a b,
      HasDerivAt (fun sτ ↦ totalLinearMomentum s geom (traj sτ)) 0 τ := fun τ hτ ↦ by
    have hd := hasDerivAt_totalLinearMomentum_of_dem hsym hdem hτ
    simpa only [oceanDragForce_zero_coeff, Finset.sum_const_zero] using hd
  have hcont : ContinuousOn (fun τ ↦ totalLinearMomentum s geom (traj τ)) (Set.Icc a b) :=
    fun τ hτ ↦ (hzero τ hτ).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont
    (fun τ hτ ↦ (hzero τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt) t ht

/-- Single explicit Euler–Maruyama time step (`dt`) updating a floe's state under total contact
force/torque, ocean drag/torque, and additive stochastic noise increments
`(noiseVel, noiseAngVel)`. -/
noncomputable def stepFloeStateEuler (floe : CylindricalFloe) (st : FloeState)
    (fContact : EuclideanSpace ℝ (Fin 2)) (τContact : ℝ) (d₀ ρo : ℝ)
    (uO : EuclideanSpace ℝ (Fin 2)) (vortZ dt : ℝ)
    (noiseVel : EuclideanSpace ℝ (Fin 2)) (noiseAngVel : ℝ) : FloeState where
  pos := st.pos + dt • st.vel
  angle := st.angle + dt * st.angVel
  vel := st.vel +
    (dt / floe.mass) • (fContact + oceanDragForce d₀ ρo floe.radius uO st.vel) +
    floe.mass⁻¹ • noiseVel
  angVel := st.angVel +
    (dt / floe.momentOfInertia) *
      (τContact + oceanDragTorque d₀ ρo floe.radius vortZ st.angVel) +
    floe.momentOfInertia⁻¹ * noiseAngVel

theorem stepFloeStateEuler_def (floe : CylindricalFloe) (st : FloeState)
    (fContact : EuclideanSpace ℝ (Fin 2)) (τContact : ℝ) (d₀ ρo : ℝ)
    (uO : EuclideanSpace ℝ (Fin 2)) (vortZ dt : ℝ)
    (noiseVel : EuclideanSpace ℝ (Fin 2)) (noiseAngVel : ℝ) :
    stepFloeStateEuler floe st fContact τContact d₀ ρo uO vortZ dt noiseVel noiseAngVel =
      { pos := st.pos + dt • st.vel
        angle := st.angle + dt * st.angVel
        vel := st.vel +
          (dt / floe.mass) • (fContact + oceanDragForce d₀ ρo floe.radius uO st.vel) +
          floe.mass⁻¹ • noiseVel
        angVel := st.angVel +
          (dt / floe.momentOfInertia) *
            (τContact + oceanDragTorque d₀ ρo floe.radius vortZ st.angVel) +
          floe.momentOfInertia⁻¹ * noiseAngVel } := rfl

/-- Exact discrete-time momentum balance for one Euler–Maruyama step across a closed floe system
when ocean drag and stochastic increments vanish (`d₀ = 0`, `noise = 0`). -/
theorem totalLinearMomentum_stepFloeStateEuler_zero_drag {ι : Type*}
    {p : ι → ι → FloeContactParams} (hsym : ∀ l j, p l j = p j l)
    (s : Finset ι) (geom : ι → CylindricalFloe) (hphys : ∀ l ∈ s, IsPhysicalFloe (geom l))
    (st : ι → FloeState) (uO : ι → EuclideanSpace ℝ (Fin 2)) (vortZ : ι → ℝ) (dt : ℝ) :
    totalLinearMomentum s geom
        (fun l ↦ stepFloeStateEuler (geom l) (st l) (totalContactForce p s geom st l)
          (totalContactTorque p s geom st l) 0 0 (uO l) (vortZ l) dt 0 0) =
      totalLinearMomentum s geom st := by
  rw [totalLinearMomentum_def, totalLinearMomentum_def]
  have hsum :
      ∑ l ∈ s, (geom l).mass • (stepFloeStateEuler (geom l) (st l)
        (totalContactForce p s geom st l) (totalContactTorque p s geom st l) 0 0 (uO l)
        (vortZ l) dt 0 0).vel =
      ∑ l ∈ s, ((geom l).mass • (st l).vel + dt • totalContactForce p s geom st l) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hm : (geom l).mass ≠ 0 := (@CylindricalFloe.mass_pos (geom l) (hphys l hl)).ne'
    rw [stepFloeStateEuler_def]; dsimp only
    rw [oceanDragForce_zero_coeff, add_zero, smul_zero, add_zero, smul_add, smul_smul,
      mul_div_cancel₀ dt hm]
  rw [hsum, Finset.sum_add_distrib, ← Finset.smul_sum, sum_totalContactForce_eq_zero hsym s geom st,
    smul_zero, add_zero]

/-- Single coupled explicit Euler–Maruyama time step (`dt`) updating the full
`Papers.arxiv_2105_13569.DEMSystemState` (`\eqref{eq:pde}` and `\eqref{eq:ofm}`): each floe
advances via `stepFloeStateEuler` under contact forces/torques and the Fourier ocean field, while
each ocean Fourier mode advances via `modeEulerMaruyamaFactor` plus forcing and noise. -/
noncomputable def stepDEMSystemEuler {Lt Ko : ℕ} (geom : Fin Lt → CylindricalFloe)
    (p : Fin Lt → Fin Lt → FloeContactParams) (d₀ ρo domainLen : ℝ)
    (modes : Fin Ko → OceanModeSpec) (forcing : Fin Ko → ℂ) (dt : ℝ)
    (s : DEMSystemState Lt Ko) (noiseVel : Fin Lt → EuclideanSpace ℝ (Fin 2))
    (noiseAngVel : Fin Lt → ℝ) (noiseOcean : Fin Ko → ℂ) : DEMSystemState Lt Ko where
  floes l :=
    stepFloeStateEuler (geom l) (s.floes l) (totalContactForce p Finset.univ geom s.floes l)
      (totalContactTorque p Finset.univ geom s.floes l) d₀ ρo
      (oceanVelocityField domainLen Finset.univ modes s.oceanModes (s.floes l).pos)
      (fourierVorticity domainLen Finset.univ modes s.oceanModes (s.floes l).pos)
      dt (noiseVel l) (noiseAngVel l)
  oceanModes k :=
    modeEulerMaruyamaFactor (modes k) dt * s.oceanModes k + (dt : ℂ) * forcing k +
      (modes k).noiseAmp * noiseOcean k

theorem stepDEMSystemEuler_def {Lt Ko : ℕ} (geom : Fin Lt → CylindricalFloe)
    (p : Fin Lt → Fin Lt → FloeContactParams) (d₀ ρo domainLen : ℝ)
    (modes : Fin Ko → OceanModeSpec) (forcing : Fin Ko → ℂ) (dt : ℝ)
    (s : DEMSystemState Lt Ko) (noiseVel : Fin Lt → EuclideanSpace ℝ (Fin 2))
    (noiseAngVel : Fin Lt → ℝ) (noiseOcean : Fin Ko → ℂ) :
    stepDEMSystemEuler geom p d₀ ρo domainLen modes forcing dt s noiseVel noiseAngVel noiseOcean =
      { floes := fun l ↦
          stepFloeStateEuler (geom l) (s.floes l) (totalContactForce p Finset.univ geom s.floes l)
            (totalContactTorque p Finset.univ geom s.floes l) d₀ ρo
            (oceanVelocityField domainLen Finset.univ modes s.oceanModes (s.floes l).pos)
            (fourierVorticity domainLen Finset.univ modes s.oceanModes (s.floes l).pos)
            dt (noiseVel l) (noiseAngVel l)
        oceanModes := fun k ↦
          modeEulerMaruyamaFactor (modes k) dt * s.oceanModes k + (dt : ℂ) * forcing k +
            (modes k).noiseAmp * noiseOcean k } := rfl

/-- Exact discrete-time floe linear momentum conservation under `stepDEMSystemEuler` when ocean
drag and floe stochastic increments vanish (`d₀ = 0`, `noiseVel = 0`, `noiseAngVel = 0`). -/
theorem stepDEMSystemEuler_floe_zero_drag_momentum {Lt Ko : ℕ}
    {p : Fin Lt → Fin Lt → FloeContactParams} (hsym : ∀ l j, p l j = p j l)
    (geom : Fin Lt → CylindricalFloe) (hphys : ∀ l : Fin Lt, IsPhysicalFloe (geom l))
    (modes : Fin Ko → OceanModeSpec) (forcing : Fin Ko → ℂ) (domainLen dt : ℝ)
    (s : DEMSystemState Lt Ko) (noiseOcean : Fin Ko → ℂ) :
    totalLinearMomentum Finset.univ geom
        (stepDEMSystemEuler geom p 0 0 domainLen modes forcing dt s 0 0 noiseOcean).floes =
      totalLinearMomentum Finset.univ geom s.floes :=
  totalLinearMomentum_stepFloeStateEuler_zero_drag hsym Finset.univ geom
    (fun l _ ↦ hphys l) s.floes
    (fun l ↦ oceanVelocityField domainLen Finset.univ modes s.oceanModes (s.floes l).pos)
    (fun l ↦ fourierVorticity domainLen Finset.univ modes s.oceanModes (s.floes l).pos) dt

/-- Exact real $2 \times 2$ representation of the ocean mode update in `stepDEMSystemEuler` via
`Papers.arxiv_2105_13569.modeEulerMaruyamaMatrix`. -/
theorem stepDEMSystemEuler_oceanMode_re_im {Lt Ko : ℕ} (geom : Fin Lt → CylindricalFloe)
    (p : Fin Lt → Fin Lt → FloeContactParams) (d₀ ρo domainLen : ℝ)
    (modes : Fin Ko → OceanModeSpec) (forcing : Fin Ko → ℂ) (dt : ℝ)
    (s : DEMSystemState Lt Ko) (noiseVel : Fin Lt → EuclideanSpace ℝ (Fin 2))
    (noiseAngVel : Fin Lt → ℝ) (noiseOcean : Fin Ko → ℂ) (k : Fin Ko) :
    ![((stepDEMSystemEuler geom p d₀ ρo domainLen modes forcing dt s noiseVel noiseAngVel
          noiseOcean).oceanModes k).re,
        ((stepDEMSystemEuler geom p d₀ ρo domainLen modes forcing dt s noiseVel noiseAngVel
          noiseOcean).oceanModes k).im] =
      modeEulerMaruyamaMatrix (modes k) dt *ᵥ ![(s.oceanModes k).re, (s.oceanModes k).im] +
        ![((dt : ℂ) * forcing k + (modes k).noiseAmp * noiseOcean k).re,
          ((dt : ℂ) * forcing k + (modes k).noiseAmp * noiseOcean k).im] := by
  ext i
  fin_cases i <;>
    simp [stepDEMSystemEuler_def, modeEulerMaruyamaMatrix_def, modeEulerMaruyamaFactor_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-! ### 3. Concrete Physical DEM Trajectory Witness -/

/-- Constant-velocity non-colliding trajectory witness satisfying `IsFloeOceanTrajectoryOn`
for two separated physical floes (`sampleTwoFloeGeom`) comoving with a uniform ocean field. -/
theorem exists_comoving_dem_trajectory_witness :
    ∃ traj : ℝ → Fin 2 → FloeState,
      IsFloeOceanTrajectoryOn Finset.univ sampleTwoFloeGeom
        (fun _ _ ↦ table2ContactParams) table2OceanDragCoeff table2SeawaterDensity 50
        (∅ : Finset (ℤ × ℤ)) section4GBModes (fun _ _ ↦ 0) Set.univ traj := by
  let traj : ℝ → Fin 2 → FloeState := fun _ j ↦
    match j with
    | 0 => ⟨!₂[0, 0], 0, !₂[0, 0], 0⟩
    | 1 => ⟨!₂[10000, 0], 0, !₂[0, 0], 0⟩
  refine ⟨traj, fun t _ l _ ↦ ?_⟩
  have hdist : dist (traj t 0).pos (traj t 1).pos = 10000 := by
    rw [EuclideanSpace.dist_eq]; simp [traj, Fin.sum_univ_two]
  have hrl : sampleLargeFloe.radius = 4220 := by rw [sampleLargeFloe_def]
  have hrs : sampleSmallFloe.radius = 1510 := by rw [sampleSmallFloe_def]
  have hr0 : (sampleTwoFloeGeom 0).radius = 4220 := by
    change sampleLargeFloe.radius = 4220; exact hrl
  have hr1 : (sampleTwoFloeGeom 1).radius = 1510 := by
    change sampleSmallFloe.radius = 1510; exact hrs
  have hno01 : ¬ normalOverlap (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (traj t 0).pos (traj t 1).pos < 0 := by
    rw [normalOverlap_def, hdist, hr0, hr1]; norm_num
  have hno10 : ¬ normalOverlap (sampleTwoFloeGeom 1).radius (sampleTwoFloeGeom 0).radius
      (traj t 1).pos (traj t 0).pos < 0 := by
    rw [normalOverlap_comm]; exact hno01
  have hcf : totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ sampleTwoFloeGeom
      (traj t) l = 0 := by
    rw [totalContactForce_def, Fin.sum_univ_two]
    fin_cases l <;> simp [pairwiseContactForce_def, normalContactForce_def,
      tangentialContactForce_def, normalContactForceScalar_def, tangentialContactForceScalar_def,
      rawTangentialContactForceScalar_def, coulombCap_def, hno01, hno10]
  have hct : totalContactTorque (fun _ _ ↦ table2ContactParams) Finset.univ sampleTwoFloeGeom
      (traj t) l = 0 := by
    rw [totalContactTorque_def, Fin.sum_univ_two]
    fin_cases l <;> simp [pairwiseContactTorque_def, pairwiseContactForce_def,
      normalContactForce_def, tangentialContactForce_def, normalContactForceScalar_def,
      tangentialContactForceScalar_def, rawTangentialContactForceScalar_def, coulombCap_def,
      hno01, hno10]
  have hzero_vec : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> rfl
  have hov : ∀ x, oceanVelocityField 50 (∅ : Finset (ℤ × ℤ)) section4GBModes
      ((fun _ _ ↦ (0 : ℂ)) t) x = 0 := fun x ↦ oceanVelocityField_empty 50 section4GBModes 0 x
  have hovort : ∀ x, fourierVorticity 50 (∅ : Finset (ℤ × ℤ)) section4GBModes
      ((fun _ _ ↦ (0 : ℂ)) t) x = 0 := fun x ↦ by
    simp [fourierVorticity_def]
  fin_cases l
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t (!₂[(0 : ℝ), 0]) using 1
    · simpa [traj] using hasDerivAt_const t (0 : ℝ)
    · rw [hcf, hov, zero_add, show (traj t 0).vel = 0 from hzero_vec, oceanDragForce_self]
      convert hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)) using 2
      simp [traj, hzero_vec]
    · rw [hct, hovort, zero_add]
      simpa [traj, oceanDragTorque_def] using hasDerivAt_const t (0 : ℝ)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t (!₂[(10000 : ℝ), 0]) using 1
    · simpa [traj] using hasDerivAt_const t (0 : ℝ)
    · rw [hcf, hov, zero_add, show (traj t 1).vel = 0 from hzero_vec, oceanDragForce_self]
      convert hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)) using 2
      simp [traj, hzero_vec]
    · rw [hct, hovort, zero_add]
      simpa [traj, oceanDragTorque_def] using hasDerivAt_const t (0 : ℝ)

/-- Non-stationary, nonzero-velocity, nonempty-ocean-mode trajectory witness satisfying
`IsFloeOceanTrajectoryOn` for two separated physical floes (`sampleTwoFloeGeom`) advected by a
spatially uniform `(0, 0)` ocean mode at constant velocity `!₂[1 / 10, 0]`. -/
theorem exists_nonzero_comoving_dem_trajectory_witness :
    ∃ (oceanSet : Finset (Fin 1)) (modes : Fin 1 → OceanModeSpec) (uHat : ℝ → Fin 1 → ℂ)
      (traj : ℝ → Fin 2 → FloeState),
      oceanSet.Nonempty ∧
      (∀ m ∈ oceanSet, IsDampedOceanMode (modes m)) ∧
      (∀ t : ℝ, ∀ l : Fin 2,
        oceanVelocityField 50 oceanSet modes (uHat t) (traj t l).pos ≠ 0) ∧
      (traj 1 0).pos ≠ (traj 0 0).pos ∧
      (traj 0 0).vel ≠ 0 ∧
      IsFloeOceanTrajectoryOn Finset.univ sampleTwoFloeGeom
        (fun _ _ ↦ table2ContactParams) table2OceanDragCoeff table2SeawaterDensity 50
        oceanSet modes uHat Set.univ traj := by
  let oceanSet : Finset (Fin 1) := {0}
  let modes : Fin 1 → OceanModeSpec :=
    fun _ ↦ ⟨(0, 0), 1 / 2, 0, 1 / 10, WithLp.toLp 2 ![1, 0]⟩
  let uHat : ℝ → Fin 1 → ℂ := fun _ _ ↦ (1 / 10 : ℂ)
  let dv : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 10 : ℝ), 0]
  let traj0 : ℝ → Fin 2 → FloeState := fun _ j ↦
    match j with
    | 0 => ⟨!₂[0, 0], 0, !₂[0, 0], 0⟩
    | 1 => ⟨!₂[10000, 0], 0, !₂[0, 0], 0⟩
  let traj : ℝ → Fin 2 → FloeState := fun t l ↦
    { traj0 t l with pos := (traj0 t l).pos + t • dv, vel := (traj0 t l).vel + dv }
  have hdem0 :
      IsFloeOceanTrajectoryOn Finset.univ sampleTwoFloeGeom
        (fun _ _ ↦ table2ContactParams) table2OceanDragCoeff table2SeawaterDensity 50
        oceanSet modes (fun _ _ ↦ 0) Set.univ traj0 := by
    intro t _ l _
    have hdist : dist (traj0 t 0).pos (traj0 t 1).pos = 10000 := by
      rw [EuclideanSpace.dist_eq]; simp [traj0, Fin.sum_univ_two]
    have hrl : sampleLargeFloe.radius = 4220 := by rw [sampleLargeFloe_def]
    have hrs : sampleSmallFloe.radius = 1510 := by rw [sampleSmallFloe_def]
    have hr0 : (sampleTwoFloeGeom 0).radius = 4220 := by
      change sampleLargeFloe.radius = 4220; exact hrl
    have hr1 : (sampleTwoFloeGeom 1).radius = 1510 := by
      change sampleSmallFloe.radius = 1510; exact hrs
    have hno01 : ¬ normalOverlap (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
        (traj0 t 0).pos (traj0 t 1).pos < 0 := by
      rw [normalOverlap_def, hdist, hr0, hr1]; norm_num
    have hno10 : ¬ normalOverlap (sampleTwoFloeGeom 1).radius (sampleTwoFloeGeom 0).radius
        (traj0 t 1).pos (traj0 t 0).pos < 0 := by
      rw [normalOverlap_comm]; exact hno01
    have hcf : totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ sampleTwoFloeGeom
        (traj0 t) l = 0 := by
      rw [totalContactForce_def, Fin.sum_univ_two]
      fin_cases l <;> simp [pairwiseContactForce_def, normalContactForce_def,
        tangentialContactForce_def, normalContactForceScalar_def, tangentialContactForceScalar_def,
        rawTangentialContactForceScalar_def, coulombCap_def, hno01, hno10]
    have hct : totalContactTorque (fun _ _ ↦ table2ContactParams) Finset.univ sampleTwoFloeGeom
        (traj0 t) l = 0 := by
      rw [totalContactTorque_def, Fin.sum_univ_two]
      fin_cases l <;> simp [pairwiseContactTorque_def, pairwiseContactForce_def,
        normalContactForce_def, tangentialContactForce_def, normalContactForceScalar_def,
        tangentialContactForceScalar_def, rawTangentialContactForceScalar_def, coulombCap_def,
        hno01, hno10]
    have hzero_vec : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i; fin_cases i <;> rfl
    have hov : ∀ x, oceanVelocityField 50 oceanSet modes ((fun _ _ ↦ (0 : ℂ)) t) x = 0 :=
      fun x ↦ oceanVelocityField_zero 50 oceanSet modes x
    have hovort : ∀ x, fourierVorticity 50 oceanSet modes ((fun _ _ ↦ (0 : ℂ)) t) x = 0 :=
      fun x ↦ fourierVorticity_eq_zero_of_wavenumber_zero 50 oceanSet modes
        (fun _ _ ↦ rfl) 0 x
    fin_cases l
    · refine ⟨?_, ?_, ?_, ?_⟩
      · convert hasDerivAt_const t (!₂[(0 : ℝ), 0]) using 1
      · simpa [traj0] using hasDerivAt_const t (0 : ℝ)
      · rw [hcf, hov, zero_add, show (traj0 t 0).vel = 0 from hzero_vec, oceanDragForce_self]
        convert hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)) using 2
        simp [traj0, hzero_vec]
      · rw [hct, hovort, zero_add]
        simpa [traj0, oceanDragTorque_def] using hasDerivAt_const t (0 : ℝ)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · convert hasDerivAt_const t (!₂[(10000 : ℝ), 0]) using 1
      · simpa [traj0] using hasDerivAt_const t (0 : ℝ)
      · rw [hcf, hov, zero_add, show (traj0 t 1).vel = 0 from hzero_vec, oceanDragForce_self]
        convert hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)) using 2
        simp [traj0, hzero_vec]
      · rw [hct, hovort, zero_add]
        simpa [traj0, oceanDragTorque_def] using hasDerivAt_const t (0 : ℝ)
  have hvel : ∀ t x, oceanVelocityField 50 oceanSet modes (uHat t) x = dv := fun t x ↦ by
    rw [oceanVelocityField_const_of_wavenumber_zero 50 oceanSet modes (fun _ _ ↦ rfl) (uHat t) x]
    ext j
    simp only [oceanVelocityField_apply, oceanSet, Finset.sum_singleton, modes, uHat,
      oceanFourierPhase_zero, mul_one, dv]
    fin_cases j <;> simp
  have hdv_ne : dv ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [dv] at h0
  refine ⟨oceanSet, modes, uHat, traj, Finset.singleton_nonempty 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact ⟨by norm_num [modes], by norm_num [modes]⟩
  · intro t l
    rw [hvel t (traj t l).pos]
    exact hdv_ne
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [traj, traj0, dv] at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [traj, traj0, dv] at h0
  · refine isFloeOceanTrajectoryOn_galilean hdem0 dv ?_ ?_
    · intro t _ l _
      rw [hvel t, show (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 from rfl, oceanVelocityField_zero,
        zero_add]
    · intro t _ l _
      rw [fourierVorticity_eq_zero_of_wavenumber_zero 50 oceanSet modes (fun _ _ ↦ rfl),
        fourierVorticity_eq_zero_of_wavenumber_zero 50 oceanSet modes (fun _ _ ↦ rfl)]

/-- Colliding physical two-floe continuous-time DEM trajectory witness satisfying
`IsFloeOceanTrajectoryOn` over `Set.univ` with nonzero contact forces (`totalContactForce ≠ 0`)
balanced by a spatially inhomogeneous two-mode ocean drag field on `sampleTwoFloeGeom`. -/
theorem exists_colliding_dem_trajectory_witness :
    ∃ (oceanSet : Finset (Fin 2)) (modes : Fin 2 → OceanModeSpec) (uHat : ℝ → Fin 2 → ℂ)
      (traj : ℝ → Fin 2 → FloeState),
      oceanSet.Nonempty ∧
      (∀ m ∈ oceanSet, IsDampedOceanMode (modes m)) ∧
      (∀ l : Fin 2, IsPhysicalFloe (sampleTwoFloeGeom l)) ∧
      (∀ t : ℝ, ∀ l : Fin 2,
        totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ
          sampleTwoFloeGeom (traj t) l ≠ 0) ∧
      (∀ t : ℝ, ∀ l : Fin 2,
        oceanDragForce table2OceanDragCoeff table2SeawaterDensity
          (sampleTwoFloeGeom l).radius
          (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t l).pos)
          (traj t l).vel ≠ 0) ∧
      IsFloeOceanTrajectoryOn Finset.univ sampleTwoFloeGeom
        (fun _ _ ↦ table2ContactParams) table2OceanDragCoeff table2SeawaterDensity 50000
        oceanSet modes uHat Set.univ traj := by
  let traj : ℝ → Fin 2 → FloeState := fun _ j ↦ match j with
    | 0 => ⟨!₂[0, 0], 0, !₂[0, 0], 0⟩ | 1 => ⟨!₂[5000, 0], 0, !₂[0, 0], 0⟩
  let r₀ := (sampleTwoFloeGeom 0).radius; let r₁ := (sampleTwoFloeGeom 1).radius
  have hr₀ : r₀ = 4220 := by change sampleLargeFloe.radius = 4220; rw [sampleLargeFloe_def]
  have hr₁ : r₁ = 1510 := by change sampleSmallFloe.radius = 1510; rw [sampleSmallFloe_def]
  have hdist : dist (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[5000, 0] = 5000 := by
    rw [EuclideanSpace.dist_eq]; simp only [Fin.sum_univ_two, Real.dist_eq]; norm_num
    rw [show (25000000 : ℝ) = 5000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[5000, 0] := fun h ↦ by
    rw [h, dist_self] at hdist; norm_num at hdist
  have hov : normalOverlap r₀ r₁ !₂[0, 0] !₂[5000, 0] < 0 := by
    rw [normalOverlap_def, hdist, hr₀, hr₁]; norm_num
  have hch_pos : 0 < overlapChordLength r₀ r₁ (dist (!₂[(0 : ℝ), 0]) !₂[5000, 0]) := by
    rw [hdist, hr₀, hr₁]; exact overlapChordLength_pos (by norm_num) (by norm_num) (by norm_num)
  let F : ℝ := -(normalContactForceScalar table2ContactParams.youngModulus r₀ r₁
    !₂[0, 0] !₂[5000, 0])
  have hfn : normalContactForceScalar table2ContactParams.youngModulus r₀ r₁
      !₂[0, 0] !₂[5000, 0] = -F := by simp [F]
  have hF_pos : 0 < F := neg_pos.mpr <| by
    rw [normalContactForceScalar_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne, hov⟩ h,
      show table2ContactParams.youngModulus = 125000000 by rw [table2ContactParams_def]]
    exact mul_neg_of_pos_of_neg (mul_pos hch_pos (by norm_num)) hov
  have hnorm_vec : contactNormal (!₂[(0 : ℝ), 0]) !₂[5000, 0] = !₂[(1 : ℝ), 0] := by
    ext i; have hd : (!₂[(5000 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0] = !₂[5000, 0] := by
      ext j; fin_cases j <;> simp
    rw [contactNormal_def, hdist, hd]; fin_cases i <;> norm_num
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hc0 : ∀ fN : ℝ, coulombCap table2ContactParams.frictionCoeff fN 0 = 0 := fun fN ↦
    coulombCap_eq_self (by rw [abs_zero, table2ContactParams_def]; positivity)
  have hft01 : tangentialContactForceScalar table2ContactParams r₀ r₁ (traj 0 0) (traj 0 1) =
      0 := by
    rw [tangentialContactForceScalar_def, rawTangentialContactForceScalar_def,
      tangentialSlipVel_eq hne]
    simp [traj, hc0]
  have hcf0 : totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ
      sampleTwoFloeGeom (traj 0) 0 = !₂[-F, 0] := by
    rw [totalContactForce_def, Fin.sum_univ_two]
    change pairwiseContactForce table2ContactParams r₀ r₀ (traj 0 0) (traj 0 0) +
        pairwiseContactForce table2ContactParams r₀ r₁ (traj 0 0) (traj 0 1) = !₂[-F, 0]
    rw [pairwiseContactForce_self, zero_add, pairwiseContactForce_def, tangentialContactForce_def,
      hft01, zero_smul, add_zero, normalContactForce_def,
      show (traj 0 0).pos = !₂[0, 0] from rfl, show (traj 0 1).pos = !₂[5000, 0] from rfl,
      hfn, hnorm_vec]
    ext i; fin_cases i <;> simp
  have hcf1 : totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ
      sampleTwoFloeGeom (traj 0) 1 = !₂[F, 0] := by
    have hsum := sum_totalContactForce_eq_zero (p := fun (_ _ : Fin 2) ↦ table2ContactParams)
      (fun _ _ ↦ rfl) Finset.univ sampleTwoFloeGeom (traj 0)
    rw [Fin.sum_univ_two, hcf0] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum]; ext i; fin_cases i <;> simp
  have hct_zero : ∀ t l, totalContactTorque (fun _ _ ↦ table2ContactParams) Finset.univ
      sampleTwoFloeGeom (traj t) l = 0 := fun t l ↦ by
    change totalContactTorque (fun _ _ ↦ table2ContactParams) Finset.univ
      sampleTwoFloeGeom (traj 0) l = 0
    rw [totalContactTorque_def, Fin.sum_univ_two]
    rcases hfin2 l with rfl | rfl
    · change pairwiseContactTorque table2ContactParams r₀ r₀ (traj 0 0) (traj 0 0) +
        pairwiseContactTorque table2ContactParams r₀ r₁ (traj 0 0) (traj 0 1) = 0
      rw [pairwiseContactTorque_self, pairwiseContactTorque_eq table2ContactParams hne, hft01,
        mul_zero, add_zero]
    · change pairwiseContactTorque table2ContactParams r₁ r₀ (traj 0 1) (traj 0 0) +
        pairwiseContactTorque table2ContactParams r₁ r₁ (traj 0 1) (traj 0 1) = 0
      rw [pairwiseContactTorque_self, pairwiseContactTorque_eq table2ContactParams (Ne.symm hne),
        tangentialContactForceScalar_swap, hft01, mul_zero, zero_add]
  let α₀ := oceanDragCoeff table2OceanDragCoeff table2SeawaterDensity r₀
  let α₁ := oceanDragCoeff table2OceanDragCoeff table2SeawaterDensity r₁
  have hα₀ : 0 < α₀ := oceanDragCoeff_pos (by norm_num [table2OceanDragCoeff_def])
    (by norm_num [table2SeawaterDensity_def]) (by rw [hr₀]; norm_num)
  have hα₁ : 0 < α₁ := oceanDragCoeff_pos (by norm_num [table2OceanDragCoeff_def])
    (by norm_num [table2SeawaterDensity_def]) (by rw [hr₁]; norm_num)
  let u₀ : ℝ := Real.sqrt (F / α₀); let u₁ : ℝ := -Real.sqrt (F / α₁)
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let b₁ : ℝ := (u₁ - u₀) / Real.sin (Real.pi / 5)
  let oceanSet : Finset (Fin 2) := {0, 1}
  let modes : Fin 2 → OceanModeSpec := fun k ↦ match k with
    | 0 => ⟨(0, 0), 1 / 2, 0, 1 / 10, WithLp.toLp 2 ![1, 0]⟩
    | 1 => ⟨(1, 0), 1 / 2, 0, 1 / 10, WithLp.toLp 2 ![1, 0]⟩
  let uHat : ℝ → Fin 2 → ℂ := fun _ k ↦ match k with
    | 0 => (u₀ : ℂ) | 1 => -Complex.I * (b₁ : ℂ)
  have hzero_vec : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> rfl
  have hphase1 : oceanFourierPhase 50000 (1, 0) !₂[5000, 0] =
      Complex.exp (↑(Real.pi / 5) * Complex.I) := by
    rw [oceanFourierPhase_def]; congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
      one_mul, zero_mul, add_zero]; push_cast; ring
  have hov₀ : ∀ t, oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 0).pos = !₂[u₀, 0] :=
    fun t ↦ by
    ext j; rw [oceanVelocityField_apply, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    rcases hfin2 j with rfl | rfl
    · change ((u₀ : ℂ) * 1 * oceanFourierPhase 50000 (0, 0) !₂[0, 0] +
          (-Complex.I * (b₁ : ℂ)) * 1 * oceanFourierPhase 50000 (1, 0) !₂[0, 0]).re = u₀
      rw [hzero_vec, oceanFourierPhase_zero, oceanFourierPhase_zero]; simp
    · change ((u₀ : ℂ) * 0 * oceanFourierPhase 50000 (0, 0) !₂[0, 0] +
          (-Complex.I * (b₁ : ℂ)) * 0 * oceanFourierPhase 50000 (1, 0) !₂[0, 0]).re = 0; simp
  have hov₁ : ∀ t, oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 1).pos = !₂[u₁, 0] :=
    fun t ↦ by
    ext j; rw [oceanVelocityField_apply, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    have hre : (-Complex.I * (b₁ : ℂ) * Complex.exp (↑(Real.pi / 5) * Complex.I)).re =
        b₁ * Real.sin (Real.pi / 5) := by
      rw [Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      ring
    rcases hfin2 j with rfl | rfl
    · change ((u₀ : ℂ) * 1 * oceanFourierPhase 50000 (0, 0) !₂[5000, 0] +
          (-Complex.I * (b₁ : ℂ)) * 1 * oceanFourierPhase 50000 (1, 0) !₂[5000, 0]).re = u₁
      rw [show oceanFourierPhase 50000 (0, 0) !₂[5000, 0] = 1 by simp [oceanFourierPhase_def],
        hphase1, mul_one, mul_one, mul_one, Complex.add_re, Complex.ofReal_re, hre,
        div_mul_cancel₀ (u₁ - u₀) hsin_pos.ne']; ring
    · change ((u₀ : ℂ) * 0 * oceanFourierPhase 50000 (0, 0) !₂[5000, 0] +
          (-Complex.I * (b₁ : ℂ)) * 0 * oceanFourierPhase 50000 (1, 0) !₂[5000, 0]).re = 0; simp
  have hdrag0 : ∀ t, oceanDragForce table2OceanDragCoeff table2SeawaterDensity r₀
      (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 0).pos) (traj t 0).vel =
      !₂[F, 0] := fun t ↦ by
    rw [hov₀ t, show (traj t 0).vel = 0 from hzero_vec, oceanDragForce_def, sub_zero]
    have hn : ‖(!₂[u₀, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = u₀ := by
      rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, sq_abs, Real.sqrt_sq_eq_abs]
      exact abs_of_nonneg (Real.sqrt_nonneg _)
    rw [hn]; ext i; rcases hfin2 i with rfl | rfl
    · change α₀ * (u₀ * u₀) = F
      rw [← sq, Real.sq_sqrt (div_pos hF_pos hα₀).le, mul_div_cancel₀ F hα₀.ne']
    · simp
  have hdrag1 : ∀ t, oceanDragForce table2OceanDragCoeff table2SeawaterDensity r₁
      (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 1).pos) (traj t 1).vel =
      !₂[-F, 0] := fun t ↦ by
    rw [hov₁ t, show (traj t 1).vel = 0 from hzero_vec, oceanDragForce_def, sub_zero]
    have hn : ‖(!₂[u₁, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = -u₁ := by
      rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, sq_abs, Real.sqrt_sq_eq_abs]
      exact abs_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos hF_pos hα₁)))
    rw [hn]; ext i; rcases hfin2 i with rfl | rfl
    · change α₁ * (-u₁ * u₁) = -F
      rw [show α₁ * (-u₁ * u₁) = -(α₁ * (u₁ * u₁)) by ring,
        show u₁ * u₁ = F / α₁ by rw [show u₁ = -Real.sqrt (F / α₁) from rfl, neg_mul_neg, ← sq,
          Real.sq_sqrt (div_pos hF_pos hα₁).le], mul_div_cancel₀ F hα₁.ne']
    · simp
  refine ⟨oceanSet, modes, uHat, traj, ⟨0, by simp [oceanSet]⟩,
    fun m _ ↦ by fin_cases m <;> exact ⟨by norm_num [modes], by norm_num [modes]⟩,
    isPhysicalFloe_sampleTwoFloeGeom, ?_, ?_, ?_⟩
  · intro t l; change totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ
      sampleTwoFloeGeom (traj 0) l ≠ 0
    rcases hfin2 l with rfl | rfl <;> [rw [hcf0]; rw [hcf1]] <;> intro h0 <;>
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0 <;>
      simp only [Matrix.cons_val_zero, PiLp.zero_apply] at hc <;> linarith
  · intro t l; rcases hfin2 l with rfl | rfl
    · change oceanDragForce table2OceanDragCoeff table2SeawaterDensity r₀
        (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 0).pos) (traj t 0).vel ≠ 0
      rw [hdrag0 t]; intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp only [Matrix.cons_val_zero, PiLp.zero_apply] at hc; linarith
    · change oceanDragForce table2OceanDragCoeff table2SeawaterDensity r₁
        (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 1).pos) (traj t 1).vel ≠ 0
      rw [hdrag1 t]; intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp only [Matrix.cons_val_zero, PiLp.zero_apply] at hc; linarith
  · intro t _ l _
    have hovort : fourierVorticity 50000 oceanSet modes (uHat t) (traj t l).pos = 0 := by
      rw [fourierVorticity_def, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; simp [modes]
    rcases hfin2 l with rfl | rfl
    · refine ⟨by convert hasDerivAt_const t (!₂[(0 : ℝ), 0]) using 1,
        by simpa [traj] using hasDerivAt_const t (0 : ℝ), ?_, ?_⟩
      · have hbal : totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ
            sampleTwoFloeGeom (traj t) 0 + oceanDragForce table2OceanDragCoeff
            table2SeawaterDensity (sampleTwoFloeGeom 0).radius
            (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 0).pos) (traj t 0).vel =
              0 := by
          change totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ
              sampleTwoFloeGeom (traj 0) 0 + oceanDragForce table2OceanDragCoeff
              table2SeawaterDensity r₀
              (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 0).pos)
              (traj t 0).vel = 0
          rw [hcf0, hdrag0 t]; ext i; fin_cases i <;> simp
        rw [hbal]; convert hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)) using 2
        simp [traj, hzero_vec]
      · rw [hct_zero t 0, hovort, zero_add]
        simpa [traj, oceanDragTorque_def] using hasDerivAt_const t (0 : ℝ)
    · refine ⟨by convert hasDerivAt_const t (!₂[(5000 : ℝ), 0]) using 1,
        by simpa [traj] using hasDerivAt_const t (0 : ℝ), ?_, ?_⟩
      · have hbal : totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ
            sampleTwoFloeGeom (traj t) 1 + oceanDragForce table2OceanDragCoeff
            table2SeawaterDensity (sampleTwoFloeGeom 1).radius
            (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 1).pos) (traj t 1).vel =
              0 := by
          change totalContactForce (fun _ _ ↦ table2ContactParams) Finset.univ
              sampleTwoFloeGeom (traj 0) 1 + oceanDragForce table2OceanDragCoeff
              table2SeawaterDensity r₁
              (oceanVelocityField 50000 oceanSet modes (uHat t) (traj t 1).pos)
              (traj t 1).vel = 0
          rw [hcf1, hdrag1 t]; ext i; fin_cases i <;> simp
        rw [hbal]; convert hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)) using 2
        simp [traj, hzero_vec]
      · rw [hct_zero t 1, hovort, zero_add]
        simpa [traj, oceanDragTorque_def] using hasDerivAt_const t (0 : ℝ)

end Papers.arxiv_2105_13569

end
