module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Papers.arxiv_2111_03905.ChristoffelFormulas
public import Papers.arxiv_2111_03905.Defs
public import Papers.arxiv_2111_03905.DiscreteArcLength
public import Papers.arxiv_2111_03905.SchurEntropy

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Coupled 6D GMRF Geodesic Vector Field, RK4 Discretization, and Metric Arc Length

Formalizes Section 4.1 (`elsarticle-template.tex:569-726`, Algorithm `\ref{alg:gd}`, Figure
`\ref{fig:arc_length}`) of Alexandre L. M. Levada's *Geodesic curves in Gaussian random field
manifolds* (`arXiv:2111.03905v1`), using standard Lean axioms only:

1. **Coupled 6D GMRF geodesic vector field (`elsarticle-template.tex:577-602`)**:
   - `gmrfGeodesicVF` on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)` built via
     `secondOrderVF` and `gmrfGeodesicAccel`, coordinate identities (`gmrfGeodesicVF_fst_coord`,
     `gmrfGeodesicVF_snd_coord`), vanishing acceleration at zero velocity
     (`gmrfGeodesicAccel_zero`) and along the mean axis when `α 0 = 0`, and velocity-reversal
     symmetry (`gmrfGeodesicAccel_neg`).
2. **Coupled 4-stage RK4 geodesic step and rollout (`alg:gd`,
   `elsarticle-template.tex:616-646`)**:
   - Unpacked stage formulas `rk4Stage1_gmrfGeodesicVF` through `rk4Stage4_gmrfGeodesicVF` and
     `rk4Step_gmrfGeodesicVF`, zero-step consistency, autonomous time invariance, terminal grid
     time `rk4Trajectory_gmrfGeodesicVF_time`, and equilibrium stationarity.
3. **GMRF metric speed and discrete arc-length convergence (`elsarticle-template.tex:647`,
   `698-726`)**:
   - `gmrfMetricSpeedSq`, identification `gmrfFisherBilin_self_eq_gmrfMetricSpeedSq`, discrete RK4
     Riemannian arc length `gmrfDiscreteRiemannLength`, continuity
     `continuousOn_gmrfFisherBilin` via `TauCeti.PDE.matrixBilinearFormLinear`, metric
     Riemann-sum convergence `tendsto_gmrfBilinearRiemannSum_integral`, and polygonal
     Fisher-metric chord convergence `tendsto_gmrfBilinearChordSum_integral` on `gmrfSchurDomain`.
4. **Non-vacuity check on `witnessSigmaM`, `witnessRho`, `witnessTheta`**:
   - Equilibrium stationarity, exact `n = 0` evaluation and positivity of
     `gmrfDiscreteRiemannLength` with initial velocity `EuclideanSpace.single 0 1`, and chord-sum
     convergence along a concrete `C¹` curve in `gmrfSchurDomain`.

## Main declarations

- `Papers.arxiv_2111_03905.gmrfGeodesicVF`, `gmrfGeodesicVF_fst_coord`,
  `gmrfGeodesicVF_snd_coord`, `gmrfGeodesicAccel_neg`: coupled 6D geodesic vector field and
  symmetries.
- `Papers.arxiv_2111_03905.rk4Stage1_gmrfGeodesicVF`..`rk4Stage4_gmrfGeodesicVF`,
  `rk4Step_gmrfGeodesicVF`, `rk4Trajectory_gmrfGeodesicVF_equilibrium`: unpacked RK4 geodesic step
  and rollout properties.
- `Papers.arxiv_2111_03905.gmrfMetricSpeedSq`, `gmrfDiscreteRiemannLength`,
  `continuousOn_gmrfFisherBilin`, `tendsto_gmrfBilinearRiemannSum_integral`,
  `tendsto_gmrfBilinearChordSum_integral`: Fisher-metric discrete arc length and convergence.
- `Papers.arxiv_2111_03905.witness_gmrfMetricSpeedSq_e0`,
  `witness_gmrfDiscreteRiemannLength_zero_pos`, `witness_tendsto_gmrfBilinearChordSum_integral`:
  non-vacuity witness theorems.

## Source correspondence

- Section 4 (`elsarticle-template.tex:569-726`, Algorithm `\ref{alg:gd}`,
  Fig. `\ref{fig:arc_length}`).

## Formalization Notes

- Algorithm `\ref{alg:gd}` (`elsarticle-template.tex:619-647`) passes position increments `k` into
  velocity stages, reuses stage-3 identifiers, and accumulates Euclidean norms `‖α(t)‖ h`;
  `gmrfGeodesicVF` and `gmrfDiscreteRiemannLength` formalize the coupled RK4 update and metric
  arc length.
-/

public section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2111_03905

/-! ### 1. Coupled 6D GMRF geodesic vector field and symmetry properties -/

section GeodesicVectorField

/-- Coupled 6D first-order geodesic vector field `(t, (θ, α)) ↦ (α, accel θ α)` on
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)` for neighborhood size `Δ` and covariance
entry sums `R₁`, `R₂`. -/
noncomputable def gmrfGeodesicVF (Δ : ℕ) (R₁ R₂ : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  secondOrderVF fun θ α ↦ WithLp.toLp 2 (gmrfGeodesicAccel Δ R₁ R₂ θ α)

/-- Definitional unfolding of `gmrfGeodesicVF`. -/
lemma gmrfGeodesicVF_def (Δ : ℕ) (R₁ R₂ : ℝ) :
    gmrfGeodesicVF Δ R₁ R₂ =
      secondOrderVF fun θ α ↦ WithLp.toLp 2 (gmrfGeodesicAccel Δ R₁ R₂ θ α) := by
  rfl

/-- Pointwise evaluation of `gmrfGeodesicVF`. -/
@[simp, grind =] lemma gmrfGeodesicVF_apply (Δ : ℕ) (R₁ R₂ : ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    gmrfGeodesicVF Δ R₁ R₂ t z =
      (z.2, WithLp.toLp 2 (gmrfGeodesicAccel Δ R₁ R₂ z.1 z.2)) := by
  rw [gmrfGeodesicVF_def, secondOrderVF_apply]

/-- First-component coordinate identity: position derivatives equal velocity components `α k`. -/
theorem gmrfGeodesicVF_fst_coord (Δ : ℕ) (R₁ R₂ t : ℝ)
    (θ α : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (gmrfGeodesicVF Δ R₁ R₂ t (θ, α)).1 k = α k := by
  rw [gmrfGeodesicVF_apply]

/-- Second-component coordinate identity: velocity derivatives equal `- αᵀ Γ^k α`. -/
theorem gmrfGeodesicVF_snd_coord (Δ : ℕ) (R₁ R₂ t : ℝ)
    (θ α : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (gmrfGeodesicVF Δ R₁ R₂ t (θ, α)).2 k =
      -(α ⬝ᵥ (gmrfChristoffelMatrix Δ R₁ R₂ θ k *ᵥ α)) := by
  rw [gmrfGeodesicVF_apply]
  exact gmrfGeodesicAccel_eq_quad Δ R₁ R₂ θ α k

/-- Vanishing of the GMRF geodesic acceleration at zero velocity `α = 0`. -/
@[simp, grind =] theorem gmrfGeodesicAccel_zero (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfGeodesicAccel Δ R₁ R₂ θ 0 = 0 := by
  ext k
  simp [gmrfGeodesicAccel_apply]

/-- Coordinatewise vanishing of the GMRF geodesic acceleration at zero velocity `α = 0`. -/
lemma gmrfGeodesicAccel_zero_apply (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (k : Fin 3) :
    gmrfGeodesicAccel Δ R₁ R₂ θ 0 k = 0 := by
  simp [gmrfGeodesicAccel_apply]

/-- Explicit expansion of the mean-coordinate geodesic acceleration (`k = 0`) using the
vanishing Christoffel symbols `Γ_{00}^0`, `Γ_{11}^0`, `Γ_{12}^0`, `Γ_{21}^0`, `Γ_{22}^0`. -/
theorem gmrfGeodesicAccel_coord_zero (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) :
    gmrfGeodesicAccel Δ R₁ R₂ θ α 0 =
      -2 * α 0 *
        (gmrfChristoffel Δ R₁ R₂ θ 0 1 0 * α 1 +
          gmrfChristoffel Δ R₁ R₂ θ 0 2 0 * α 2) := by
  rw [gmrfGeodesicAccel_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, gmrfChristoffel_000, gmrfChristoffel_110, gmrfChristoffel_120,
    gmrfChristoffel_210, gmrfChristoffel_220, gmrfChristoffel_100, gmrfChristoffel_200,
    ← gmrfChristoffel_010, ← gmrfChristoffel_020]
  ring

/-- The mean-coordinate geodesic acceleration vanishes whenever the mean velocity `α 0` is
zero. -/
theorem gmrfGeodesicAccel_zero_of_vel_zero (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    {α : Fin 3 → ℝ} (hα0 : α 0 = 0) :
    gmrfGeodesicAccel Δ R₁ R₂ θ α 0 = 0 := by
  rw [gmrfGeodesicAccel_coord_zero, hα0]
  ring

/-- The mean-coordinate geodesic acceleration also vanishes whenever both variance and
inverse-temperature velocities vanish (`α 1 = 0` and `α 2 = 0`). -/
theorem gmrfGeodesicAccel_zero_of_vel_one_two (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    {α : Fin 3 → ℝ} (hα1 : α 1 = 0) (hα2 : α 2 = 0) :
    gmrfGeodesicAccel Δ R₁ R₂ θ α 0 = 0 := by
  rw [gmrfGeodesicAccel_coord_zero, hα1, hα2]
  ring

/-- Explicit expansion of the variance-coordinate geodesic acceleration (`k = 1`). -/
theorem gmrfGeodesicAccel_coord_one (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) :
    gmrfGeodesicAccel Δ R₁ R₂ θ α 1 =
      -(gmrfChristoffel Δ R₁ R₂ θ 0 0 1 * (α 0) ^ 2 +
        gmrfChristoffel Δ R₁ R₂ θ 1 1 1 * (α 1) ^ 2 +
        2 * gmrfChristoffel Δ R₁ R₂ θ 1 2 1 * α 1 * α 2 +
        gmrfChristoffel Δ R₁ R₂ θ 2 2 1 * (α 2) ^ 2) := by
  have h21 : gmrfChristoffel Δ R₁ R₂ θ 2 1 1 = gmrfChristoffel Δ R₁ R₂ θ 1 2 1 :=
    gmrfChristoffel_symm Δ R₁ R₂ θ 2 1 1
  rw [gmrfGeodesicAccel_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, gmrfChristoffel_011, gmrfChristoffel_101, gmrfChristoffel_021,
    gmrfChristoffel_201, h21]
  ring

/-- Explicit expansion of the inverse-temperature-coordinate geodesic acceleration (`k = 2`). -/
theorem gmrfGeodesicAccel_coord_two (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) :
    gmrfGeodesicAccel Δ R₁ R₂ θ α 2 =
      -(gmrfChristoffel Δ R₁ R₂ θ 0 0 2 * (α 0) ^ 2 +
        gmrfChristoffel Δ R₁ R₂ θ 1 1 2 * (α 1) ^ 2 +
        2 * gmrfChristoffel Δ R₁ R₂ θ 1 2 2 * α 1 * α 2 +
        gmrfChristoffel Δ R₁ R₂ θ 2 2 2 * (α 2) ^ 2) := by
  have h21 : gmrfChristoffel Δ R₁ R₂ θ 2 1 2 = gmrfChristoffel Δ R₁ R₂ θ 1 2 2 :=
    gmrfChristoffel_symm Δ R₁ R₂ θ 2 1 2
  rw [gmrfGeodesicAccel_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, gmrfChristoffel_012, gmrfChristoffel_102, gmrfChristoffel_022,
    gmrfChristoffel_202, h21]
  ring

/-- Symmetry of the GMRF geodesic acceleration under velocity reversal `α ↦ -α`. -/
theorem gmrfGeodesicAccel_neg (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) :
    gmrfGeodesicAccel Δ R₁ R₂ θ (-α) = gmrfGeodesicAccel Δ R₁ R₂ θ α := by
  ext k
  simp only [gmrfGeodesicAccel_apply, Pi.neg_apply, mul_neg, neg_mul, neg_neg]

/-- Zero velocity `α = 0` is an equilibrium of `gmrfGeodesicVF` at every parameter point `θ`. -/
theorem gmrfGeodesicVF_equilibrium (Δ : ℕ) (R₁ R₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    gmrfGeodesicVF Δ R₁ R₂ t (θ, 0) = 0 := by
  rw [gmrfGeodesicVF_apply]
  refine Prod.ext rfl ?_
  ext k
  exact gmrfGeodesicAccel_zero_apply Δ R₁ R₂ θ k

/-- Effect of velocity reversal `α ↦ -α` on `gmrfGeodesicVF`: position velocity negates while
geodesic acceleration remains invariant. -/
theorem gmrfGeodesicVF_vel_neg (Δ : ℕ) (R₁ R₂ t : ℝ) (θ α : EuclideanSpace ℝ (Fin 3)) :
    gmrfGeodesicVF Δ R₁ R₂ t (θ, -α) =
      (-(gmrfGeodesicVF Δ R₁ R₂ t (θ, α)).1, (gmrfGeodesicVF Δ R₁ R₂ t (θ, α)).2) := by
  rw [gmrfGeodesicVF_apply, gmrfGeodesicVF_apply]
  refine Prod.ext rfl ?_
  ext k
  exact congrFun (gmrfGeodesicAccel_neg Δ R₁ R₂ θ α) k

end GeodesicVectorField

/-! ### 2. Coupled 4-stage RK4 geodesic step and trajectory rollout -/

section RK4GeodesicDiscretization

/-- First RK4 stage for `gmrfGeodesicVF`: `(α, gmrfGeodesicAccel Δ R₁ R₂ θ α)`. -/
theorem rk4Stage1_gmrfGeodesicVF (Δ : ℕ) (R₁ R₂ t : ℝ) (θ α : EuclideanSpace ℝ (Fin 3)) :
    rk4Stage1 (gmrfGeodesicVF Δ R₁ R₂) t (θ, α) =
      (α, WithLp.toLp 2 (gmrfGeodesicAccel Δ R₁ R₂ θ α)) :=
  rk4Stage1_secondOrderVF _ t θ α

/-- Second RK4 stage for `gmrfGeodesicVF`: position stage uses velocity increment
`α + (h / 2) • x₁`, while acceleration evaluates `gmrfGeodesicAccel` at
`(θ + (h / 2) • k₁, α + (h / 2) • x₁)`. -/
theorem rk4Stage2_gmrfGeodesicVF (Δ : ℕ) (R₁ R₂ h t : ℝ)
    (θ α : EuclideanSpace ℝ (Fin 3)) :
    rk4Stage2 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α) =
      (α + (h / 2) • (rk4Stage1 (gmrfGeodesicVF Δ R₁ R₂) t (θ, α)).2,
       WithLp.toLp 2 (gmrfGeodesicAccel Δ R₁ R₂
         (θ + (h / 2) • (rk4Stage1 (gmrfGeodesicVF Δ R₁ R₂) t (θ, α)).1)
         (α + (h / 2) • (rk4Stage1 (gmrfGeodesicVF Δ R₁ R₂) t (θ, α)).2))) :=
  rk4Stage2_secondOrderVF _ h t θ α

/-- Third RK4 stage for `gmrfGeodesicVF`: position stage uses velocity increment
`α + (h / 2) • x₂`, while acceleration evaluates `gmrfGeodesicAccel` at
`(θ + (h / 2) • k₂, α + (h / 2) • x₂)`. -/
theorem rk4Stage3_gmrfGeodesicVF (Δ : ℕ) (R₁ R₂ h t : ℝ)
    (θ α : EuclideanSpace ℝ (Fin 3)) :
    rk4Stage3 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α) =
      (α + (h / 2) • (rk4Stage2 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).2,
       WithLp.toLp 2 (gmrfGeodesicAccel Δ R₁ R₂
         (θ + (h / 2) • (rk4Stage2 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).1)
         (α + (h / 2) • (rk4Stage2 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).2))) :=
  rk4Stage3_secondOrderVF _ h t θ α

/-- Fourth RK4 stage for `gmrfGeodesicVF`: position stage uses velocity increment
`α + h • x₃`, while acceleration evaluates `gmrfGeodesicAccel` at
`(θ + h • k₃, α + h • x₃)`. -/
theorem rk4Stage4_gmrfGeodesicVF (Δ : ℕ) (R₁ R₂ h t : ℝ)
    (θ α : EuclideanSpace ℝ (Fin 3)) :
    rk4Stage4 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α) =
      (α + h • (rk4Stage3 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).2,
       WithLp.toLp 2 (gmrfGeodesicAccel Δ R₁ R₂
         (θ + h • (rk4Stage3 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).1)
         (α + h • (rk4Stage3 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).2))) :=
  rk4Stage4_secondOrderVF _ h t θ α

/-- One-step coupled RK4 update for `gmrfGeodesicVF` split into position and velocity
updates. -/
theorem rk4Step_gmrfGeodesicVF (Δ : ℕ) (R₁ R₂ h t : ℝ)
    (θ α : EuclideanSpace ℝ (Fin 3)) :
    rk4Step (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α) =
      (θ + (h / 6 : ℝ) • ((rk4Stage1 (gmrfGeodesicVF Δ R₁ R₂) t (θ, α)).1 +
          (2 : ℝ) • (rk4Stage2 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).1 +
          (2 : ℝ) • (rk4Stage3 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).1 +
          (rk4Stage4 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).1),
       α + (h / 6 : ℝ) • ((rk4Stage1 (gmrfGeodesicVF Δ R₁ R₂) t (θ, α)).2 +
          (2 : ℝ) • (rk4Stage2 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).2 +
          (2 : ℝ) • (rk4Stage3 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).2 +
          (rk4Stage4 (gmrfGeodesicVF Δ R₁ R₂) h t (θ, α)).2)) :=
  rk4Step_secondOrderVF _ h t θ α

/-- At step size `h = 0`, one RK4 step on `gmrfGeodesicVF` leaves `(θ, α)` fixed. -/
theorem rk4Step_gmrfGeodesicVF_zero_step (Δ : ℕ) (R₁ R₂ t : ℝ)
    (θ α : EuclideanSpace ℝ (Fin 3)) :
    rk4Step (gmrfGeodesicVF Δ R₁ R₂) 0 t (θ, α) = (θ, α) :=
  rk4Step_secondOrderVF_zero_step _ t θ α

/-- The RK4 geodesic trajectory for `gmrfGeodesicVF` is independent of initial time `x₀`. -/
theorem rk4Trajectory_gmrfGeodesicVF_autonomous (Δ : ℕ) (R₁ R₂ h x₁ x₂ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    rk4Trajectory (gmrfGeodesicVF Δ R₁ R₂) h x₁ z₀ k =
      rk4Trajectory (gmrfGeodesicVF Δ R₁ R₂) h x₂ z₀ k :=
  rk4Trajectory_secondOrderVF_autonomous _ h x₁ x₂ z₀ k

/-- With uniform step `h = uniformStep a b n`, `n + 1` RK4 steps advance time from `a` to
`b`. -/
theorem rk4Trajectory_gmrfGeodesicVF_time (a b : ℝ) (n : ℕ) :
    a + ((n + 1 : ℕ) : ℝ) * uniformStep a b n = b :=
  rk4Trajectory_secondOrderVF_time a b n

/-- Equilibrium stationarity: starting with zero velocity `α₀ = 0`, the RK4 geodesic
trajectory remains at `(θ₀, 0)` for all steps `k`. -/
theorem rk4Trajectory_gmrfGeodesicVF_equilibrium (Δ : ℕ) (R₁ R₂ h x₀ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    rk4Trajectory (gmrfGeodesicVF Δ R₁ R₂) h x₀ (θ₀, 0) k = (θ₀, 0) :=
  rk4Trajectory_secondOrderVF_equilibrium
    (by ext i; exact gmrfGeodesicAccel_zero_apply Δ R₁ R₂ θ₀ i) h x₀ k

end RK4GeodesicDiscretization

/-! ### 3. GMRF metric speed, discrete arc length, and integral convergence -/

section MetricSpeedAndArcLength

/-- Squared Riemannian Fisher-metric speed `αᵀ g(θ) α` on the 3D GMRF parameter space. -/
noncomputable def gmrfMetricSpeedSq (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) : ℝ :=
  gmrfFisher11 Δ R₁ R₂ θ * (α 0) ^ 2 + gmrfFisher22 R₁ R₂ θ * (α 1) ^ 2 +
    2 * gmrfFisher23 R₁ R₂ θ * α 1 * α 2 + gmrfFisher33 R₁ R₂ θ * (α 2) ^ 2

/-- Definitional unfolding of `gmrfMetricSpeedSq`. -/
lemma gmrfMetricSpeedSq_def (Δ : ℕ) (R₁ R₂ : ℝ) :
    gmrfMetricSpeedSq Δ R₁ R₂ = fun θ α ↦
      gmrfFisher11 Δ R₁ R₂ θ * (α 0) ^ 2 + gmrfFisher22 R₁ R₂ θ * (α 1) ^ 2 +
        2 * gmrfFisher23 R₁ R₂ θ * α 1 * α 2 + gmrfFisher33 R₁ R₂ θ * (α 2) ^ 2 := by
  rfl

/-- Pointwise evaluation of `gmrfMetricSpeedSq`. -/
@[simp, grind =] lemma gmrfMetricSpeedSq_apply (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) :
    gmrfMetricSpeedSq Δ R₁ R₂ θ α =
      gmrfFisher11 Δ R₁ R₂ θ * (α 0) ^ 2 + gmrfFisher22 R₁ R₂ θ * (α 1) ^ 2 +
        2 * gmrfFisher23 R₁ R₂ θ * α 1 * α 2 + gmrfFisher33 R₁ R₂ θ * (α 2) ^ 2 := by
  rfl

/-- Identification of the continuous bilinear Fisher form `gmrfFisherBilin Δ R₁ R₂ θ v v` with
the explicit coordinate metric squared speed `gmrfMetricSpeedSq Δ R₁ R₂ θ v`. -/
theorem gmrfFisherBilin_self_eq_gmrfMetricSpeedSq (Δ : ℕ) (R₁ R₂ : ℝ)
    (θ v : EuclideanSpace ℝ (Fin 3)) :
    gmrfFisherBilin Δ R₁ R₂ θ v v = gmrfMetricSpeedSq Δ R₁ R₂ θ v := by
  rw [gmrfFisherBilin_apply, gmrfMetricSpeedSq_apply]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, gmrfFisherMatrix_00,
    gmrfFisherMatrix_01, gmrfFisherMatrix_02, gmrfFisherMatrix_10, gmrfFisherMatrix_11,
    gmrfFisherMatrix_12, gmrfFisherMatrix_20, gmrfFisherMatrix_21, gmrfFisherMatrix_22]
  ring

/-- Discrete Riemannian arc length of the `(n + 1)`-step RK4 GMRF geodesic trajectory over
`[a, b]` from initial position `θ₀` and velocity `α₀`. -/
noncomputable def gmrfDiscreteRiemannLength (Δ : ℕ) (R₁ R₂ a b : ℝ) (n : ℕ)
    (θ₀ α₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  rk4DiscreteRiemannLength (gmrfFisherBilin Δ R₁ R₂) (gmrfGeodesicVF Δ R₁ R₂) a b n θ₀ α₀

/-- Definitional unfolding of `gmrfDiscreteRiemannLength`. -/
lemma gmrfDiscreteRiemannLength_def (Δ : ℕ) (R₁ R₂ : ℝ) :
    gmrfDiscreteRiemannLength Δ R₁ R₂ =
      rk4DiscreteRiemannLength (gmrfFisherBilin Δ R₁ R₂) (gmrfGeodesicVF Δ R₁ R₂) := by
  rfl

/-- Pointwise evaluation of `gmrfDiscreteRiemannLength`. -/
@[simp, grind =] lemma gmrfDiscreteRiemannLength_apply (Δ : ℕ) (R₁ R₂ a b : ℝ) (n : ℕ)
    (θ₀ α₀ : EuclideanSpace ℝ (Fin 3)) :
    gmrfDiscreteRiemannLength Δ R₁ R₂ a b n θ₀ α₀ =
      rk4DiscreteRiemannLength (gmrfFisherBilin Δ R₁ R₂) (gmrfGeodesicVF Δ R₁ R₂)
        a b n θ₀ α₀ := by
  rfl

/-- On a degenerate interval `[a, a]`, `gmrfDiscreteRiemannLength` vanishes. -/
theorem gmrfDiscreteRiemannLength_self (Δ : ℕ) (R₁ R₂ a : ℝ) (n : ℕ)
    (θ₀ α₀ : EuclideanSpace ℝ (Fin 3)) :
    gmrfDiscreteRiemannLength Δ R₁ R₂ a a n θ₀ α₀ = 0 := by
  rw [gmrfDiscreteRiemannLength_apply, rk4DiscreteRiemannLength_self]

/-- At zero initial velocity `α₀ = 0`, `gmrfDiscreteRiemannLength` vanishes for all `n`. -/
theorem gmrfDiscreteRiemannLength_equilibrium (Δ : ℕ) (R₁ R₂ a b : ℝ) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin 3)) :
    gmrfDiscreteRiemannLength Δ R₁ R₂ a b n θ₀ 0 = 0 := by
  rw [gmrfDiscreteRiemannLength_apply]
  exact rk4DiscreteRiemannLength_equilibrium (gmrfFisherBilin Δ R₁ R₂)
    (by ext i; exact gmrfGeodesicAccel_zero_apply Δ R₁ R₂ θ₀ i) a b n

/-- Coordinate speed expansion of `gmrfDiscreteRiemannLength` in terms of
`Real.sqrt (gmrfMetricSpeedSq ...)`. -/
theorem gmrfDiscreteRiemannLength_eq_sum_speedSq (Δ : ℕ) (R₁ R₂ a b : ℝ) (n : ℕ)
    (θ₀ α₀ : EuclideanSpace ℝ (Fin 3)) :
    gmrfDiscreteRiemannLength Δ R₁ R₂ a b n θ₀ α₀ =
      ∑ k : Fin (n + 1),
        Real.sqrt (gmrfMetricSpeedSq Δ R₁ R₂
          (rk4Trajectory (gmrfGeodesicVF Δ R₁ R₂) (uniformStep a b n) a (θ₀, α₀) k).1
          (rk4Trajectory (gmrfGeodesicVF Δ R₁ R₂) (uniformStep a b n) a (θ₀, α₀) k).2) *
        uniformStep a b n := by
  rw [gmrfDiscreteRiemannLength_apply, rk4DiscreteRiemannLength_apply]
  simp only [gmrfFisherBilin_self_eq_gmrfMetricSpeedSq]

/-- Continuity of the Fisher-metric bilinear form `gmrfFisherBilin Δ R₁ R₂` along any
continuous curve `γ` on `[a, b]` with strictly nonvanishing variance coordinate `γ t 1 ≠ 0`. -/
theorem continuousOn_gmrfFisherBilin (Δ : ℕ) (R₁ R₂ : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hγ : ContinuousOn γ (Set.Icc a b))
    (hvar : ∀ t ∈ Set.Icc a b, γ t 1 ≠ 0) :
    ContinuousOn (fun t ↦ gmrfFisherBilin Δ R₁ R₂ (γ t)) (Set.Icc a b) := by
  have h1 : ContinuousOn (fun t ↦ γ t 1) (Set.Icc a b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp_continuousOn hγ
  have h2 : ContinuousOn (fun t ↦ γ t 2) (Set.Icc a b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp_continuousOn hγ
  have hg11 : ContinuousOn (fun t ↦ gmrfFisher11 Δ R₁ R₂ (γ t)) (Set.Icc a b) := by
    simp only [gmrfFisher11_def]
    refine ((((continuousOn_const.sub (h2.mul continuousOn_const)).pow 2).div h1 hvar).mul
      (continuousOn_const.sub ((((continuousOn_const.mul h2).mul continuousOn_const).sub
        ((h2.pow 2).mul continuousOn_const)).div h1 hvar)))
  have hg22 : ContinuousOn (fun t ↦ gmrfFisher22 R₁ R₂ (γ t)) (Set.Icc a b) := by
    simp only [gmrfFisher22_def]
    have hpow2 : ∀ t ∈ Set.Icc a b, 2 * γ t 1 ^ 2 ≠ 0 := fun t ht ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hvar t ht))
    have hpow3 : ∀ t ∈ Set.Icc a b, γ t 1 ^ 3 ≠ 0 := fun t ht ↦
      pow_ne_zero 3 (hvar t ht)
    have hpow4 : ∀ t ∈ Set.Icc a b, γ t 1 ^ 4 ≠ 0 := fun t ht ↦
      pow_ne_zero 4 (hvar t ht)
    refine ((continuousOn_const.div (continuousOn_const.mul (h1.pow 2)) hpow2).sub
      ((((continuousOn_const.mul h2).mul continuousOn_const).sub
        ((h2.pow 2).mul continuousOn_const)).div (h1.pow 3) hpow3)).add
      (((((continuousOn_const.mul (h2.pow 2)).mul continuousOn_const).sub
        (((continuousOn_const.mul (h2.pow 3)).mul continuousOn_const).mul
          continuousOn_const)).add
        ((continuousOn_const.mul (h2.pow 4)).mul continuousOn_const)).div (h1.pow 4) hpow4)
  have hg23 : ContinuousOn (fun t ↦ gmrfFisher23 R₁ R₂ (γ t)) (Set.Icc a b) := by
    simp only [gmrfFisher23_def]
    have hpow2 : ∀ t ∈ Set.Icc a b, γ t 1 ^ 2 ≠ 0 := fun t ht ↦
      pow_ne_zero 2 (hvar t ht)
    have hpow3 : ∀ t ∈ Set.Icc a b, 2 * γ t 1 ^ 3 ≠ 0 := fun t ht ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 3 (hvar t ht))
    refine ((continuousOn_const.sub (h2.mul continuousOn_const)).div (h1.pow 2) hpow2).sub
      (((((continuousOn_const.mul h2).mul continuousOn_const).sub
        (((continuousOn_const.mul (h2.pow 2)).mul continuousOn_const).mul
          continuousOn_const)).add
        ((continuousOn_const.mul (h2.pow 3)).mul continuousOn_const)).div
        (continuousOn_const.mul (h1.pow 3)) hpow3)
  have hg33 : ContinuousOn (fun t ↦ gmrfFisher33 R₁ R₂ (γ t)) (Set.Icc a b) := by
    simp only [gmrfFisher33_def]
    have hpow2 : ∀ t ∈ Set.Icc a b, γ t 1 ^ 2 ≠ 0 := fun t ht ↦
      pow_ne_zero 2 (hvar t ht)
    refine (continuousOn_const.div h1 hvar).add
      (((continuousOn_const.sub (((continuousOn_const.mul h2).mul continuousOn_const).mul
        continuousOn_const)).add
        ((continuousOn_const.mul (h2.pow 2)).mul continuousOn_const)).div (h1.pow 2) hpow2)
  have hmat : ContinuousOn (fun t ↦ gmrfFisherMatrix Δ R₁ R₂ (γ t)) (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun i j ↦
      (continuousOn_iff_continuous_domRestrict (s := Set.Icc a b)
        (f := fun t ↦ gmrfFisherMatrix Δ R₁ R₂ (γ t) i j)).mp ?_
    fin_cases i <;> fin_cases j
    · simpa using hg11
    · simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) (Set.Icc a b))
    · simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) (Set.Icc a b))
    · simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) (Set.Icc a b))
    · simpa using hg22
    · simpa using hg23
    · simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) (Set.Icc a b))
    · simpa using hg23
    · simpa using hg33
  refine ((TauCeti.PDE.matrixBilinearFormLinear (n := Fin 3)).continuous.comp_continuousOn
    hmat).congr fun t _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [gmrfFisherBilin_def, TauCeti.PDE.matrixBilinearFormLinear_apply]

/-- Convergence of the Fisher-metric left Riemann sums `bilinearRiemannSum` to the Riemannian
arc-length integral for any `C¹` curve `γ` on `[a, b]` (`a < b`) with `γ t 1 ≠ 0`. -/
theorem tendsto_gmrfBilinearRiemannSum_integral (Δ : ℕ) (R₁ R₂ : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hvar : ∀ t ∈ Set.Icc a b, γ t 1 ≠ 0) :
    Tendsto
      (bilinearRiemannSum (gmrfFisherBilin Δ R₁ R₂) γ (derivWithin γ (Set.Icc a b)) a b)
      atTop
      (𝓝 (∫ t in a..b, Real.sqrt (gmrfFisherBilin Δ R₁ R₂ (γ t)
        (derivWithin γ (Set.Icc a b) t) (derivWithin γ (Set.Icc a b) t)))) :=
  tendsto_bilinearRiemannSum_integral hab
    (continuousOn_gmrfFisherBilin Δ R₁ R₂ hγ.continuousOn hvar)
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)

/-- Convergence of polygonal Fisher-metric chord sums `bilinearChordSum` to the Riemannian
arc-length integral for any `C¹` curve `γ` inside `gmrfSchurDomain ρ sigmaM` when
`[Nonempty η]` and `sigmaM.PosDef`. -/
theorem tendsto_gmrfBilinearChordSum_integral {η : Type*} [Fintype η] [DecidableEq η]
    [Nonempty η] {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hdom : ∀ t ∈ Set.Icc a b, γ t ∈ gmrfSchurDomain ρ sigmaM) :
    Tendsto
      (bilinearChordSum
        (gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)) γ a b)
      atTop
      (𝓝 (∫ t in a..b, Real.sqrt
        (gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
          (γ t) (derivWithin γ (Set.Icc a b) t) (derivWithin γ (Set.Icc a b) t)))) := by
  have hvar : ∀ t ∈ Set.Icc a b, γ t 1 ≠ 0 := fun t ht ↦ by
    have hS := ((gmrfSchurDomain_iff_patchCovMatrix_posDef hM (γ t)).mp (hdom t ht)).1
    exact (patchCovMatrix_var_pos hS).ne'
  have hnn : ∀ t ∈ Set.Icc a b, ∀ v : EuclideanSpace ℝ (Fin 3),
      0 ≤ gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) (γ t) v v := by
    intro t ht v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hpos := gmrfFisherMatrix_posDef_of_mem_schurDomain hM (hdom t ht)
      exact ((isCoercive_gmrfFisherBilin hpos).apply_self_pos hv).le
  exact tendsto_bilinearChordSum_integral_of_contDiffOn hab hγ
    (continuousOn_gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
      hγ.continuousOn hvar)
    hnn

end MetricSpeedAndArcLength

/-! ### 4. Non-vacuity witness on `witnessSigmaM`, `witnessRho`, `witnessTheta` -/

section NonVacuityWitness

/-- Zero velocity `α = 0` is an equilibrium of the witness `gmrfGeodesicVF`. -/
theorem witness_gmrfGeodesicVF_equilibrium (t : ℝ) :
    gmrfGeodesicVF (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
        (matEntrySum witnessSigmaM) t (witnessTheta, 0) =
      0 :=
  gmrfGeodesicVF_equilibrium _ _ _ t witnessTheta

/-- Equilibrium stationarity of the RK4 trajectory at `witnessTheta` with zero velocity on
the non-diagonal `Fin 8` witness model. -/
theorem witness_rk4Trajectory_equilibrium (h x₀ : ℝ) (k : ℕ) :
    rk4Trajectory
        (gmrfGeodesicVF (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
          (matEntrySum witnessSigmaM))
        h x₀ (witnessTheta, 0) k =
      (witnessTheta, 0) :=
  rk4Trajectory_gmrfGeodesicVF_equilibrium _ _ _ h x₀ witnessTheta k

/-- Vanishing of `gmrfDiscreteRiemannLength` at `witnessTheta` with zero initial velocity. -/
theorem witness_gmrfDiscreteRiemannLength_equilibrium (a b : ℝ) (n : ℕ) :
    gmrfDiscreteRiemannLength (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
        (matEntrySum witnessSigmaM) a b n witnessTheta 0 =
      0 :=
  gmrfDiscreteRiemannLength_equilibrium _ _ _ a b n witnessTheta

private lemma witness_vecEntrySum : vecEntrySum witnessRho = 8 / 5 := by
  simp [vecEntrySum_def, witnessRho_apply]
  norm_num

private lemma witness_matEntrySum : matEntrySum witnessSigmaM = 16 := by
  simp [matEntrySum_def, witnessSigmaM_apply, Finset.sum_add_distrib]
  norm_num

/-- Exact evaluation of `gmrfMetricSpeedSq` at `witnessTheta` along the unit mean tangent
vector `EuclideanSpace.single 0 1`. -/
theorem witness_gmrfMetricSpeedSq_e0 :
    gmrfMetricSpeedSq (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
        (matEntrySum witnessSigmaM) witnessTheta (EuclideanSpace.single 0 (1 : ℝ)) =
      69 / 320 := by
  simp only [gmrfMetricSpeedSq_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, Fin.reduceEq, gmrfFisher11_def, witness_vecEntrySum, witness_matEntrySum]
  norm_num [witnessTheta_one, witnessTheta_two]

/-- Exact evaluation of the `n = 0` discrete Riemannian arc length starting at `witnessTheta`
with nonzero initial velocity `EuclideanSpace.single 0 1`. -/
theorem witness_gmrfDiscreteRiemannLength_zero (a b : ℝ) :
    gmrfDiscreteRiemannLength (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
        (matEntrySum witnessSigmaM) a b 0 witnessTheta (EuclideanSpace.single 0 (1 : ℝ)) =
      (b - a) * Real.sqrt (69 / 320) := by
  rw [gmrfDiscreteRiemannLength_eq_sum_speedSq, Fin.sum_univ_one, Fin.val_zero,
    rk4Trajectory_zero, witness_gmrfMetricSpeedSq_e0, uniformStep_apply]
  norm_num
  ring

/-- Positivity of the `n = 0` discrete Riemannian arc length starting at `witnessTheta` with
nonzero initial velocity `EuclideanSpace.single 0 1` whenever `a < b`. -/
theorem witness_gmrfDiscreteRiemannLength_zero_pos {a b : ℝ} (hab : a < b) :
    0 < gmrfDiscreteRiemannLength (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
        (matEntrySum witnessSigmaM) a b 0 witnessTheta (EuclideanSpace.single 0 (1 : ℝ)) := by
  rw [witness_gmrfDiscreteRiemannLength_zero]
  exact mul_pos (sub_pos.mpr hab) (Real.sqrt_pos.mpr (by norm_num))

/-- Non-vacuity of `tendsto_gmrfBilinearChordSum_integral` along the mean-axis curve
`t ↦ witnessTheta + t • EuclideanSpace.single 0 1` in `gmrfSchurDomain` on `[0, 1]`. -/
theorem witness_tendsto_gmrfBilinearChordSum_integral :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      witnessTheta + t • EuclideanSpace.single 0 (1 : ℝ)
    Tendsto
      (bilinearChordSum
        (gmrfFisherBilin (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
          (matEntrySum witnessSigmaM))
        γ 0 1)
      atTop
      (𝓝 (Real.sqrt (69 / 320))) := by
  intro γ
  have hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  have hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ gmrfSchurDomain witnessRho witnessSigmaM := by
    intro t _
    have hmem := (mem_gmrfSchurDomain_iff).mp witnessTheta_mem_schurDomain
    rw [mem_gmrfSchurDomain_iff]
    simpa [γ] using hmem
  have htend := tendsto_gmrfBilinearChordSum_integral witnessSigmaM_posDef
    (zero_lt_one' ℝ) hγ hdom
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      derivWithin γ (Set.Icc 0 1) t = EuclideanSpace.single 0 (1 : ℝ) := by
    intro t ht
    have hdt : HasDerivAt γ (EuclideanSpace.single 0 (1 : ℝ)) t := by
      simpa only [zero_add, one_smul] using (hasDerivAt_const t witnessTheta).fun_add
        ((hasDerivAt_id' t).smul_const (EuclideanSpace.single 0 (1 : ℝ)))
    exact hdt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht)
  have hint :
      (∫ t in (0 : ℝ)..1, Real.sqrt
        (gmrfFisherBilin (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
          (matEntrySum witnessSigmaM) (γ t)
          (derivWithin γ (Set.Icc 0 1) t) (derivWithin γ (Set.Icc 0 1) t))) =
        Real.sqrt (69 / 320) := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        Real.sqrt (gmrfFisherBilin (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
          (matEntrySum witnessSigmaM) (γ t)
          (derivWithin γ (Set.Icc 0 1) t) (derivWithin γ (Set.Icc 0 1) t)) =
        Real.sqrt (69 / 320) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [hderiv t ht, gmrfFisherBilin_self_eq_gmrfMetricSpeedSq]
      have hsp : gmrfMetricSpeedSq (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
          (matEntrySum witnessSigmaM) (γ t) (EuclideanSpace.single 0 (1 : ℝ)) = 69 / 320 := by
        have hg1 : (γ t) 1 = 1 := by simp [γ]
        have hg2 : (γ t) 2 = 1 / 16 := by simp [γ]
        simp only [gmrfMetricSpeedSq_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
          one_ne_zero, Fin.reduceEq, gmrfFisher11_def, hg1, hg2, witness_vecEntrySum,
          witness_matEntrySum]
        norm_num
      rw [hsp]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    norm_num
  simpa only [hint] using htend

end NonVacuityWitness

end Papers.arxiv_2111_03905
