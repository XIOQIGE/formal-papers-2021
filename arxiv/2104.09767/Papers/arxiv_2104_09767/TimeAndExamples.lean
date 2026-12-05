module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa E. Danis, Jue Yan, "A new direct
   discontinuous Galerkin method with interface correction for two-dimensional compressible
   Navier-Stokes equations", arXiv:2104.09767 (v1), https://arxiv.org/abs/2104.09767, DOI:
   https://doi.org/10.1016/j.jcp.2021.110904. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2104_09767.BoundaryConditions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# SSP-RK3 Time Integration, Quadrature Exactness, and Analytical Benchmark Configurations

Formalization of the third-order strong stability preserving Runge–Kutta (SSP-RK3) time stepping,
the convective–viscous Courant–Friedrichs–Lewy (CFL) time-step restriction, `(k + 1)`-point edge and
`(k + 1)^2`-point volume Gaussian quadrature exactness up to polynomial degree `2k + 1`, and the
analytical benchmark configurations and dimensionless similarity parameters from Section 3 of
Mustafa E. Danis and Jue Yan, *A new direct discontinuous Galerkin method with interface correction
for two-dimensional compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **SSP-RK3 time stepping & CFL condition (`Sec_Num_examples`, lines 580–585)**:
  `ddgICSSPRK3Step`, `ddgICSSPRK3Step_eq_stageOut`, `ddgICSSPRK3Step_strong_stability`,
  `minCellDiameter`, `minCellDiameter_pos`, `minCellDiameter_le`, `cellSpectralRate`,
  `cellSpectralRate_pos`, `maxMeshSpectralRate`, `maxMeshSpectralRate_pos`, `ddgICCFLCondition`,
  `ddgICCFLCondition_iff_lt`, `cflTimeStepBound`, `cflTimeStepBound_pos`,
  `ddgICCFLCondition_half_bound` (instantiated on `nsDDGICModalRHS` in `ModalEvolution`).
- **Edge & volume quadrature exactness up to degree `2k + 1` (`Sec_Num_examples`, line 584)**:
  `edgeGaussQuad`, `edgeGaussQuad_exact_of_natDegree_le`,
  `triangleEdgeIntegral_poly_eq_edgeGaussQuad`, `volumeStroudQuad`, `minVolumeQuadWeight`,
  `minVolumeQuadWeight_pos`, `minVolumeQuadWeight_le`, `volumeStroudQuad_exact_of_totalDegree_le`.
- **Manufactured Solution 1 (`SubSec_Manuf1`, lines 612–625)**:
  `manufSol1State`, `manufSol1State_periodic_x`, `manufSol1State_periodic_y`,
  `manufSol1State_periodic_time`, `manufSol1State_traveling_wave`, `manufSol1State_isAdmissible`.
- **Manufactured Solution 2 (`SubSec_Manuf2`, lines 664–675)**:
  `manufSol2State`, `manufSol2State_periodic_x`, `manufSol2State_periodic_y`,
  `manufSol2State_periodic_time`, `manufSol2State_isAdmissible`.
- **Periodic pressure pulse (`SubSec_PressurePulse`, lines 712–722)**:
  `pressurePulseInit`, `pressurePulseInit_density`, `pressurePulseInit_velVec`,
  `pressurePulseInit_periodic_x`, `pressurePulseInit_periodic_y`, `pressurePulseInit_pressure`,
  `twelve_lt_pressurePulseInit_pressure`, `pressurePulseInit_isAdmissible`.
- **Dimensionless aerodynamic & Blasius similarity parameters (`SubSec_FlatPLate`,
  `SubSec_SteadyCylinder`, `SubSec_UnSteadyCylinder`, lines 797–884)**:
  `reynoldsNumber`, `reynoldsNumber_pos`, `machNumber`, `machNumber_pos`, `blasiusDelta`,
  `blasiusDelta_pos`, `blasiusDelta_sq`, `blasiusEta`, `blasiusEta_pos`, `strouhalNumber`,
  `strouhalNumber_pos`, `strouhalNumber_scale_invariant`.
- **Non-vacuity witnesses**: `witnessTriLower_cfl_pos`,
  `witnessBenchmarks_admissible_and_periodic`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex`:
  - Section 3 intro (``, lines 580–585): `ddgICSSPRK3Step`,
    `ddgICSSPRK3Step_strong_stability`, `minCellDiameter`, `cellSpectralRate`,
    `maxMeshSpectralRate`, `ddgICCFLCondition`, `edgeGaussQuad_exact_of_natDegree_le`,
    `triangleEdgeIntegral_poly_eq_edgeGaussQuad`, `volumeStroudQuad_exact_of_totalDegree_le`,
    `minVolumeQuadWeight_pos`.
  - Section 3.1 (``, lines 612–625): `manufSol1State`,
    `manufSol1State_periodic_x`, `manufSol1State_periodic_y`, `manufSol1State_periodic_time`,
    `manufSol1State_traveling_wave`, `manufSol1State_isAdmissible`.
  - Section 3.2 (``, lines 664–675): `manufSol2State`,
    `manufSol2State_periodic_x`, `manufSol2State_periodic_y`, `manufSol2State_periodic_time`,
    `manufSol2State_isAdmissible`.
  - Section 3.3 (``, lines 712–722): `pressurePulseInit`,
    `pressurePulseInit_periodic_x`, `pressurePulseInit_periodic_y`, `pressurePulseInit_pressure`,
    `pressurePulseInit_isAdmissible`.
  - Sections 3.4–3.6 (``, ``,
    ``, lines 797–884): `reynoldsNumber`, `machNumber`,
    `blasiusDelta`, `blasiusEta`, `strouhalNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open MeasureTheory Set
open scoped InnerProductSpace Matrix Polynomial

/-! ### 1. SSP-RK3 Modal Time Stepping and Convective–Viscous CFL Condition (`Sec_Num_examples`) -/

section SSPRK3AndCFL

/-- Explicit 3-stage, 3rd-order strong stability preserving Shu–Osher Runge–Kutta step
advancing `c₀ : V` under a semi-discrete operator `L : V → V` by time step `Δt`
(`Sec_Num_examples`, line 580). -/
noncomputable def ddgICSSPRK3Step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (c₀ : V) : V :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt c₀ 3

theorem ddgICSSPRK3Step_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (c₀ : V) :
    ddgICSSPRK3Step L Δt c₀ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt c₀ 3 := rfl

/-- `ddgICSSPRK3Step` coincides with the Butcher tableau readout of the explicit 3rd-order
`shuOsherRK3Tableau` (`shuOsherRK3Tableau_isOrderThree`). -/
theorem ddgICSSPRK3Step_eq_stageOut {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (c₀ : V) :
    ddgICSSPRK3Step L Δt c₀ =
      shuOsherRK3Tableau.stageOut L Δt c₀
        (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt c₀ i) ∧
      shuOsherRK3Tableau.IsOrderThree :=
  ⟨shuOsherStages_three_eq_stageOut L Δt c₀, shuOsherRK3Tableau_isOrderThree⟩

/-- Strong stability preservation for `ddgICSSPRK3Step`: any convex functional `J` stabilized by
forward Euler up to `τ_FE` satisfies `J (ddgICSSPRK3Step L Δt c₀) ≤ J c₀` for `0 ≤ Δt ≤ τ_FE`. -/
theorem ddgICSSPRK3Step_strong_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (c₀ : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    J (ddgICSSPRK3Step L Δt c₀) ≤ J c₀ :=
  (shuOsherRK3_strong_stability c₀ hJ hFE hΔt_nonneg hΔt_le).2

/-- Minimum inscribed cell diameter `h = min_{K ∈ mesh} h_K` across a nonempty triangulation
(`Sec_Num_examples`, line 584). -/
noncomputable def minCellDiameter
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty) : ℝ :=
  mesh.inf' hmesh inscribedDiameter

/-- Strict positivity of `minCellDiameter` on any nonempty triangulation. -/
theorem minCellDiameter_pos
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty) :
    0 < minCellDiameter hmesh := by
  rw [minCellDiameter, Finset.lt_inf'_iff]
  intro T _
  exact inscribedDiameter_pos T

/-- `minCellDiameter hmesh ≤ inscribedDiameter T` for every `T ∈ mesh`. -/
theorem minCellDiameter_le
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty)
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : T ∈ mesh) :
    minCellDiameter hmesh ≤ inscribedDiameter T :=
  Finset.inf'_le inscribedDiameter hT

/-- Combined convective and viscous inverse time scale
`max ((a_K + u_K) / h, μ_K / h^2)` on cell `K` (`Sec_Num_examples`, equation (32), line 582). -/
noncomputable def cellSpectralRate (h a_K u_K μ_K : ℝ) : ℝ :=
  max ((a_K + u_K) / h) (μ_K / h ^ 2)

theorem cellSpectralRate_def (h a_K u_K μ_K : ℝ) :
    cellSpectralRate h a_K u_K μ_K = max ((a_K + u_K) / h) (μ_K / h ^ 2) := rfl

/-- Strict positivity of `cellSpectralRate` when `0 < h` and `0 < a_K`, `0 ≤ u_K`. -/
theorem cellSpectralRate_pos {h a_K u_K : ℝ} (hh : 0 < h) (ha : 0 < a_K) (hu : 0 ≤ u_K)
    (μ_K : ℝ) :
    0 < cellSpectralRate h a_K u_K μ_K :=
  lt_max_of_lt_left (div_pos (by linarith) hh)

/-- Maximum cell spectral rate `max_{K ∈ mesh} max ((a_K + u_K) / h, μ_K / h^2)` over `mesh` with
`h = minCellDiameter hmesh` (`Sec_Num_examples`, equation (32), line 582). -/
noncomputable def maxMeshSpectralRate
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty)
    (a uNorm μMax : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ) : ℝ :=
  mesh.sup' hmesh (fun K ↦ cellSpectralRate (minCellDiameter hmesh) (a K) (uNorm K) (μMax K))

/-- Strict positivity of `maxMeshSpectralRate` whenever all cells have positive sound speed
`0 < a K` and nonnegative speed `0 ≤ uNorm K`. -/
theorem maxMeshSpectralRate_pos
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty)
    {a uNorm : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (μMax : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ha : ∀ K ∈ mesh, 0 < a K) (hu : ∀ K ∈ mesh, 0 ≤ uNorm K) :
    0 < maxMeshSpectralRate hmesh a uNorm μMax := by
  obtain ⟨K₀, hK₀⟩ := hmesh
  exact lt_of_lt_of_le
    (cellSpectralRate_pos (minCellDiameter_pos ⟨K₀, hK₀⟩) (ha K₀ hK₀) (hu K₀ hK₀) (μMax K₀))
    (Finset.le_sup' (fun K ↦ cellSpectralRate (minCellDiameter ⟨K₀, hK₀⟩) (a K) (uNorm K) (μMax K))
      hK₀)

/-- Explicit convective–viscous CFL condition (`Sec_Num_examples`, equation (32), line 582):
`0 < Δt` and `Δt * max_{K ∈ mesh} max ((a_K + ‖u_K‖) / h, μ_K / h^2) < ω * λ`. -/
def ddgICCFLCondition
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty)
    (a uNorm μMax : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ω cflNumber Δt : ℝ) : Prop :=
  0 < Δt ∧ Δt * maxMeshSpectralRate hmesh a uNorm μMax < ω * cflNumber

/-- Maximum admissible CFL time-step bound `ω * λ / maxMeshSpectralRate`. -/
noncomputable def cflTimeStepBound
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty)
    (a uNorm μMax : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ω cflNumber : ℝ) : ℝ :=
  (ω * cflNumber) / maxMeshSpectralRate hmesh a uNorm μMax

/-- Equivalence between `ddgICCFLCondition` and `Δt ∈ (0, cflTimeStepBound)` when cell sound speeds
are positive. -/
theorem ddgICCFLCondition_iff_lt
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty)
    {a uNorm : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (μMax : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ha : ∀ K ∈ mesh, 0 < a K) (hu : ∀ K ∈ mesh, 0 ≤ uNorm K)
    (ω cflNumber Δt : ℝ) :
    ddgICCFLCondition hmesh a uNorm μMax ω cflNumber Δt ↔
      0 < Δt ∧ Δt < cflTimeStepBound hmesh a uNorm μMax ω cflNumber := by
  rw [ddgICCFLCondition, cflTimeStepBound,
    lt_div_iff₀ (maxMeshSpectralRate_pos hmesh μMax ha hu)]

/-- Strict positivity of `cflTimeStepBound` for positive minimum quadrature weight `ω > 0` and CFL
number `λ > 0`. -/
theorem cflTimeStepBound_pos
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty)
    {a uNorm : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (μMax : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ha : ∀ K ∈ mesh, 0 < a K) (hu : ∀ K ∈ mesh, 0 ≤ uNorm K)
    {ω cflNumber : ℝ} (hω : 0 < ω) (hcfl : 0 < cflNumber) :
    0 < cflTimeStepBound hmesh a uNorm μMax ω cflNumber :=
  div_pos (mul_pos hω hcfl) (maxMeshSpectralRate_pos hmesh μMax ha hu)

/-- Existence witness: half the CFL time-step bound always satisfies `ddgICCFLCondition`. -/
theorem ddgICCFLCondition_half_bound
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (hmesh : mesh.Nonempty)
    {a uNorm : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (μMax : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ha : ∀ K ∈ mesh, 0 < a K) (hu : ∀ K ∈ mesh, 0 ≤ uNorm K)
    {ω cflNumber : ℝ} (hω : 0 < ω) (hcfl : 0 < cflNumber) :
    ddgICCFLCondition hmesh a uNorm μMax ω cflNumber
      (cflTimeStepBound hmesh a uNorm μMax ω cflNumber / 2) := by
  have hb := cflTimeStepBound_pos hmesh μMax ha hu hω hcfl
  rw [ddgICCFLCondition_iff_lt hmesh μMax ha hu]
  exact ⟨by linarith, by linarith⟩

end SSPRK3AndCFL

/-! ### 2. Exact Quadrature Rules up to Degree `2k + 1` (`Sec_Num_examples`, line 584) -/

section QuadratureExactness

/-- `(k + 1)`-point Gauss–Legendre quadrature along `[0, 1]` for surface/edge integrals on `P_k`
elements (`Sec_Num_examples`, line 584). -/
noncomputable def edgeGaussQuad (k : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (k + 1),
    Quadrature.unitJacobiWeight 0 (k + 1) i * g (Quadrature.unitJacobiNode 0 (k + 1) i)

/-- Exactness of `(k + 1)`-point `edgeGaussQuad k` on every univariate polynomial `p : ℝ[X]` of
degree `≤ 2 * k + 1`. -/
theorem edgeGaussQuad_exact_of_natDegree_le {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k + 1) :
    (∫ s in (0 : ℝ)..1, p.eval s) = edgeGaussQuad k (fun s ↦ p.eval s) := by
  have hlt : p.natDegree < 2 * (k + 1) := by omega
  have h := Quadrature.integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 0) (m := k + 1) hlt
  simpa [edgeGaussQuad] using h

/-- Exactness of `(k + 1)`-point Gauss–Legendre edge quadrature (`edgeGaussQuad k`) for
`triangleEdgeIntegral T e g` whenever `g ∈ P_{2k+1}(ℝ²)`. -/
theorem triangleEdgeIntegral_poly_eq_edgeGaussQuad
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) {k : ℕ}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : g ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (2 * k + 1)) :
    triangleEdgeIntegral T e g =
      edgeLength T e *
        edgeGaussQuad k (fun s ↦ g ((1 - s) • edgeStart T e + s • edgeEnd T e)) := by
  obtain ⟨P, hP_deg, hP_eq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hg
  let f : Fin 2 → MvPolynomial (Fin 1) ℝ := fun i ↦
    MvPolynomial.C (edgeStart T e i) +
      MvPolynomial.C (edgeEnd T e i - edgeStart T e i) * MvPolynomial.X 0
  have hf_deg : ∀ i : Fin 2, (f i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1)
      ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X 0).le)))
  let q : MvPolynomial (Fin 1) ℝ := MvPolynomial.aeval f P
  have hq_deg : q ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ (2 * k + 1) :=
    MvPolynomial.aeval_mem_restrictTotalDegree hf_deg hP_deg
  let p : ℝ[X] := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) q
  have hp_deg : p.natDegree ≤ 2 * k + 1 :=
    Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp
        (Polynomial.mem_restrictTotalDegree_fin_one_iff_uniqueAlgEquiv.mp hq_deg))
  have hp_eval : ∀ s : ℝ, p.eval s = g ((1 - s) • edgeStart T e + s • edgeEnd T e) := by
    intro s
    rw [Polynomial.eval_uniqueAlgEquiv_fin_one]
    have haeval : MvPolynomial.eval (fun _ : Fin 1 ↦ s) q =
        MvPolynomial.eval (fun i : Fin 2 ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ s) (f i)) P := by
      rw [← MvPolynomial.aeval_eq_eval, show q = MvPolynomial.aeval f P from rfl,
        MvPolynomial.comp_aeval_apply]
      simp_rw [MvPolynomial.aeval_eq_eval]
    have hx : (fun i : Fin 2 ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ s) (f i)) =
        ((1 - s) • edgeStart T e + s • edgeEnd T e).ofLp := by
      ext i
      simp [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [haeval, hx, ← hP_eq]
  rw [triangleEdgeIntegral_def]
  simp_rw [← hp_eval]
  rw [edgeGaussQuad_exact_of_natDegree_le hp_deg]

/-- `(k + 1)^2`-point Stroud conical-product Gaussian quadrature on the unit reference triangle for
volume integrals on `P_k` elements (`Sec_Num_examples`, line 584). -/
noncomputable def volumeStroudQuad (k : ℕ) (f : (Fin 2 → ℝ) → ℝ) : ℝ :=
  Quadrature.triangleStroudQuad (k + 1) f

/-- Minimum volume quadrature weight `ω = min_p w_p` of the `(k + 1)^2`-point Stroud rule on the
reference triangle (`Sec_Num_examples`, line 584). -/
noncomputable def minVolumeQuadWeight (k : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Quadrature.triangleStroudWeight (k + 1))

/-- Strict positivity `0 < ω` of the minimum volume quadrature weight `minVolumeQuadWeight k`. -/
theorem minVolumeQuadWeight_pos (k : ℕ) : 0 < minVolumeQuadWeight k := by
  rw [minVolumeQuadWeight, Finset.lt_inf'_iff]
  intro p _
  exact Quadrature.triangleStroudWeight_pos (k + 1) p

/-- `minVolumeQuadWeight k` bounds every volume quadrature weight from below. -/
theorem minVolumeQuadWeight_le (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) :
    minVolumeQuadWeight k ≤ Quadrature.triangleStroudWeight (k + 1) p :=
  Finset.inf'_le (Quadrature.triangleStroudWeight (k + 1)) (Finset.mem_univ p)

/-- Exactness of `(k + 1)^2`-point `volumeStroudQuad k` on every bivariate polynomial
`P : MvPolynomial (Fin 2) ℝ` of total degree `≤ 2 * k + 1`. -/
theorem volumeStroudQuad_exact_of_totalDegree_le {k : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ 2 * k + 1) :
    Quadrature.triangleIntegral (fun x ↦ MvPolynomial.eval x P) =
      volumeStroudQuad k (fun x ↦ MvPolynomial.eval x P) := by
  have hlt : P.totalDegree < 2 * (k + 1) := by omega
  exact Quadrature.triangleIntegral_mvPolynomial_eq_stroudQuad hlt

end QuadratureExactness

/-! ### 3. Analytical Benchmark Configurations (Sections 3.1–3.3) -/

section ManufacturedSolutionsAndPulse

private def shiftVec2 (dx dy : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![dx, dy]

private lemma add_shiftVec2_zero (x : EuclideanSpace ℝ (Fin 2)) (dx dy : ℝ) :
    (x + shiftVec2 dx dy) 0 = x 0 + dx := by
  simp [shiftVec2]

private lemma add_shiftVec2_one (x : EuclideanSpace ℝ (Fin 2)) (dx dy : ℝ) :
    (x + shiftVec2 dx dy) 1 = x 1 + dy := by
  simp [shiftVec2]

/-- Conserved state of **Manufactured Solution 1** (`SubSec_Manuf1`, lines 614–621):
`ρ = u = 1 + 0.1 sin(2π(x + y) - 2t)` and `v = e = 1 + 0.1 cos(2π(x + y) - 2t)`. -/
noncomputable def manufSol1State (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  let θ := 2 * Real.pi * (x 0 + x 1) - 2 * t
  let ρ := 1 + (1 / 10 : ℝ) * Real.sin θ
  let e := 1 + (1 / 10 : ℝ) * Real.cos θ
  conservedOfPrimitives ρ ρ e e

/-- Spatial `(1, 0)`-periodicity of `manufSol1State` on `[0, 1]^2`. -/
theorem manufSol1State_periodic_x (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    manufSol1State t (x + WithLp.toLp 2 ![1, 0]) = manufSol1State t x := by
  change manufSol1State t (x + shiftVec2 1 0) = manufSol1State t x
  dsimp only [manufSol1State]
  rw [add_shiftVec2_zero, add_shiftVec2_one]
  have hθ : 2 * Real.pi * ((x 0 + 1) + (x 1 + 0)) - 2 * t =
      (2 * Real.pi * (x 0 + x 1) - 2 * t) + 2 * Real.pi := by ring
  rw [hθ, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Spatial `(0, 1)`-periodicity of `manufSol1State` on `[0, 1]^2`. -/
theorem manufSol1State_periodic_y (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    manufSol1State t (x + WithLp.toLp 2 ![0, 1]) = manufSol1State t x := by
  change manufSol1State t (x + shiftVec2 0 1) = manufSol1State t x
  dsimp only [manufSol1State]
  rw [add_shiftVec2_zero, add_shiftVec2_one]
  have hθ : 2 * Real.pi * ((x 0 + 0) + (x 1 + 1)) - 2 * t =
      (2 * Real.pi * (x 0 + x 1) - 2 * t) + 2 * Real.pi := by ring
  rw [hθ, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Temporal periodicity of `manufSol1State` at the benchmark final time `T = 2π` (line 622). -/
theorem manufSol1State_periodic_time (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    manufSol1State (t + 2 * Real.pi) x = manufSol1State t x := by
  dsimp only [manufSol1State]
  have hθ : 2 * Real.pi * (x 0 + x 1) - 2 * (t + 2 * Real.pi) =
      (2 * Real.pi * (x 0 + x 1) - 2 * t) - (2 : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hθ, Real.sin_sub_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi]

/-- Traveling-wave invariance of `manufSol1State` along `x ↦ x + (s / (2π), s / (2π))`,
`t ↦ t + s` (line 622). -/
theorem manufSol1State_traveling_wave (t s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    manufSol1State (t + s) (x + WithLp.toLp 2 ![s / (2 * Real.pi), s / (2 * Real.pi)]) =
      manufSol1State t x := by
  change manufSol1State (t + s) (x + shiftVec2 (s / (2 * Real.pi)) (s / (2 * Real.pi))) =
    manufSol1State t x
  dsimp only [manufSol1State]
  rw [add_shiftVec2_zero, add_shiftVec2_one]
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hθ : 2 * Real.pi * ((x 0 + s / (2 * Real.pi)) + (x 1 + s / (2 * Real.pi))) - 2 * (t + s) =
      2 * Real.pi * (x 0 + x 1) - 2 * t := by
    field_simp
    ring
  rw [hθ]

/-- Global physical admissibility of `manufSol1State` at all `(t, x)` (`0.9 ≤ ρ` and `0.9 ≤ e`). -/
theorem manufSol1State_isAdmissible (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleState (manufSol1State t x) := by
  apply isAdmissibleState_conservedOfPrimitives
  · linarith [Real.neg_one_le_sin (2 * Real.pi * (x 0 + x 1) - 2 * t)]
  · linarith [Real.neg_one_le_cos (2 * Real.pi * (x 0 + x 1) - 2 * t)]

/-- Conserved state of **Manufactured Solution 2** (`SubSec_Manuf2`, lines 666–673):
wave-packet solution with distinct phase and group velocities. -/
noncomputable def manufSol2State (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  let ρ := 1 - (1 / 10 : ℝ) * Real.sin (4 * Real.pi * x 0 + 4 * Real.pi * t) *
    Real.cos (2 * Real.pi * x 1 - 2 * Real.pi * t)
  let u := 2 + (2 / 10 : ℝ) * Real.sin (2 * Real.pi * x 0 - 2 * Real.pi * t) *
    Real.cos (4 * Real.pi * x 1 - 4 * Real.pi * t)
  let v := 3 + (3 / 10 : ℝ) * Real.cos (2 * Real.pi * x 0 - 2 * Real.pi * t) *
    Real.sin (4 * Real.pi * x 1 + 4 * Real.pi * t)
  let e := 50 - 10 * Real.cos (2 * Real.pi * x 0 - 4 * Real.pi * t) *
    Real.sin (4 * Real.pi * x 1 + 4 * Real.pi * t)
  conservedOfPrimitives ρ u v e

/-- Spatial `(1, 0)`-periodicity of `manufSol2State` on `[0, 1]^2`. -/
theorem manufSol2State_periodic_x (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    manufSol2State t (x + WithLp.toLp 2 ![1, 0]) = manufSol2State t x := by
  change manufSol2State t (x + shiftVec2 1 0) = manufSol2State t x
  dsimp only [manufSol2State]
  rw [add_shiftVec2_zero, add_shiftVec2_one, add_zero]
  have h1 : 4 * Real.pi * (x 0 + 1) + 4 * Real.pi * t =
      (4 * Real.pi * x 0 + 4 * Real.pi * t) + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h2 : 2 * Real.pi * (x 0 + 1) - 2 * Real.pi * t =
      (2 * Real.pi * x 0 - 2 * Real.pi * t) + 2 * Real.pi := by ring
  have h3 : 2 * Real.pi * (x 0 + 1) - 4 * Real.pi * t =
      (2 * Real.pi * x 0 - 4 * Real.pi * t) + 2 * Real.pi := by ring
  rw [h1, h2, h3, Real.sin_add_nat_mul_two_pi, Real.sin_add_two_pi, Real.cos_add_two_pi,
    Real.cos_add_two_pi]

/-- Spatial `(0, 1)`-periodicity of `manufSol2State` on `[0, 1]^2`. -/
theorem manufSol2State_periodic_y (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    manufSol2State t (x + WithLp.toLp 2 ![0, 1]) = manufSol2State t x := by
  change manufSol2State t (x + shiftVec2 0 1) = manufSol2State t x
  dsimp only [manufSol2State]
  rw [add_shiftVec2_zero, add_shiftVec2_one, add_zero]
  have h1 : 2 * Real.pi * (x 1 + 1) - 2 * Real.pi * t =
      (2 * Real.pi * x 1 - 2 * Real.pi * t) + 2 * Real.pi := by ring
  have h2 : 4 * Real.pi * (x 1 + 1) - 4 * Real.pi * t =
      (4 * Real.pi * x 1 - 4 * Real.pi * t) + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 4 * Real.pi * (x 1 + 1) + 4 * Real.pi * t =
      (4 * Real.pi * x 1 + 4 * Real.pi * t) + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [h1, h2, h3, Real.cos_add_two_pi, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi]

/-- Temporal `1`-periodicity of `manufSol2State` (`T = 1`, line 674). -/
theorem manufSol2State_periodic_time (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    manufSol2State (t + 1) x = manufSol2State t x := by
  dsimp only [manufSol2State]
  have h1 : 4 * Real.pi * x 0 + 4 * Real.pi * (t + 1) =
      (4 * Real.pi * x 0 + 4 * Real.pi * t) + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h2 : 2 * Real.pi * x 1 - 2 * Real.pi * (t + 1) =
      (2 * Real.pi * x 1 - 2 * Real.pi * t) - 2 * Real.pi := by ring
  have h3 : 2 * Real.pi * x 0 - 2 * Real.pi * (t + 1) =
      (2 * Real.pi * x 0 - 2 * Real.pi * t) - 2 * Real.pi := by ring
  have h4 : 4 * Real.pi * x 1 - 4 * Real.pi * (t + 1) =
      (4 * Real.pi * x 1 - 4 * Real.pi * t) - (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h5 : 4 * Real.pi * x 1 + 4 * Real.pi * (t + 1) =
      (4 * Real.pi * x 1 + 4 * Real.pi * t) + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h6 : 2 * Real.pi * x 0 - 4 * Real.pi * (t + 1) =
      (2 * Real.pi * x 0 - 4 * Real.pi * t) - (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [h1, h2, h3, h4, h5, h6, Real.sin_add_nat_mul_two_pi, Real.cos_sub_two_pi,
    Real.sin_sub_two_pi, Real.cos_sub_two_pi, Real.cos_sub_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi]

private lemma abs_sin_mul_cos_le_one (a b : ℝ) : |Real.sin a * Real.cos b| ≤ 1 := by
  rw [abs_mul]
  calc |Real.sin a| * |Real.cos b|
      ≤ |Real.sin a| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one b) (abs_nonneg _)
    _ = |Real.sin a| := mul_one _
    _ ≤ 1 := Real.abs_sin_le_one a

/-- Global physical admissibility of `manufSol2State` (`0.9 ≤ ρ` and `40 ≤ e`). -/
theorem manufSol2State_isAdmissible (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleState (manufSol2State t x) := by
  have hb1 := (abs_le.mp (abs_sin_mul_cos_le_one
    (4 * Real.pi * x 0 + 4 * Real.pi * t) (2 * Real.pi * x 1 - 2 * Real.pi * t))).2
  have hb2 : Real.cos (2 * Real.pi * x 0 - 4 * Real.pi * t) *
      Real.sin (4 * Real.pi * x 1 + 4 * Real.pi * t) ≤ 1 := by
    rw [mul_comm]
    exact (abs_le.mp (abs_sin_mul_cos_le_one
      (4 * Real.pi * x 1 + 4 * Real.pi * t) (2 * Real.pi * x 0 - 4 * Real.pi * t))).2
  exact isAdmissibleState_conservedOfPrimitives (by linarith) (by linarith)

/-- Initial conserved state of the **Periodic Pressure Pulse** (`SubSec_PressurePulse`,
equation (33), lines 714–720):
`ρ = 1`, `u = v = 0`, `E = 12 / (γ - 1) + (1 / 2) exp(-(cos(π x)^2 + cos(π y)^2))`. -/
noncomputable def pressurePulseInit (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  conservedOfPrimitives 1 0 0
    (12 / (γ - 1) + (1 / 2 : ℝ) *
      Real.exp (-(Real.cos (Real.pi * x 0) ^ 2 + Real.cos (Real.pi * x 1) ^ 2)))

@[simp, grind =]
theorem pressurePulseInit_density (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pressurePulseInit γ x 0 = 1 := rfl

@[simp]
theorem pressurePulseInit_velVec (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velVec (pressurePulseInit γ x) = 0 := by
  ext i; fin_cases i <;> simp [velVec_zero, velVec_one, velX_def, velY_def, pressurePulseInit]

/-- Spatial `(1, 0)`-periodicity of `pressurePulseInit` (`cos(π(x + 1))^2 = cos(π x)^2`). -/
theorem pressurePulseInit_periodic_x (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pressurePulseInit γ (x + WithLp.toLp 2 ![1, 0]) = pressurePulseInit γ x := by
  change pressurePulseInit γ (x + shiftVec2 1 0) = pressurePulseInit γ x
  dsimp only [pressurePulseInit]
  rw [add_shiftVec2_zero, add_shiftVec2_one, add_zero]
  have hc : Real.cos (Real.pi * (x 0 + 1)) ^ 2 = Real.cos (Real.pi * x 0) ^ 2 := by
    rw [show Real.pi * (x 0 + 1) = Real.pi * x 0 + Real.pi by ring, Real.cos_add_pi, neg_sq]
  rw [hc]

/-- Spatial `(0, 1)`-periodicity of `pressurePulseInit`. -/
theorem pressurePulseInit_periodic_y (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pressurePulseInit γ (x + WithLp.toLp 2 ![0, 1]) = pressurePulseInit γ x := by
  change pressurePulseInit γ (x + shiftVec2 0 1) = pressurePulseInit γ x
  dsimp only [pressurePulseInit]
  rw [add_shiftVec2_zero, add_shiftVec2_one, add_zero]
  have hc : Real.cos (Real.pi * (x 1 + 1)) ^ 2 = Real.cos (Real.pi * x 1) ^ 2 := by
    rw [show Real.pi * (x 1 + 1) = Real.pi * x 1 + Real.pi by ring, Real.cos_add_pi, neg_sq]
  rw [hc]

/-- Exact initial pressure profile of `pressurePulseInit`:
`p(x, y, 0) = 12 + ((γ - 1) / 2) exp(-(cos(π x)^2 + cos(π y)^2))`. -/
theorem pressurePulseInit_pressure {γ : ℝ} (hγ : γ - 1 ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    pressure γ (pressurePulseInit γ x) =
      12 + ((γ - 1) / 2) *
        Real.exp (-(Real.cos (Real.pi * x 0) ^ 2 + Real.cos (Real.pi * x 1) ^ 2)) := by
  rw [pressurePulseInit, pressure_conservedOfPrimitives γ one_ne_zero]
  field_simp

/-- For `1 < γ`, the initial pressure of `pressurePulseInit` strictly exceeds the background value
`12` everywhere. -/
theorem twelve_lt_pressurePulseInit_pressure {γ : ℝ} (hγ : 1 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    12 < pressure γ (pressurePulseInit γ x) := by
  have hγ0 : γ - 1 > 0 := sub_pos.mpr hγ
  rw [pressurePulseInit_pressure hγ0.ne']
  have hexp : 0 < ((γ - 1) / 2) *
      Real.exp (-(Real.cos (Real.pi * x 0) ^ 2 + Real.cos (Real.pi * x 1) ^ 2)) :=
    mul_pos (div_pos hγ0 two_pos) (Real.exp_pos _)
  linarith

/-- Global physical admissibility of `pressurePulseInit` for every `1 < γ`. -/
theorem pressurePulseInit_isAdmissible {γ : ℝ} (hγ : 1 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleState (pressurePulseInit γ x) := by
  apply isAdmissibleState_conservedOfPrimitives zero_lt_one
  have hγ0 : 0 < γ - 1 := sub_pos.mpr hγ
  have h1 : 0 < 12 / (γ - 1) := div_pos (by norm_num) hγ0
  have h2 : 0 < (1 / 2 : ℝ) *
      Real.exp (-(Real.cos (Real.pi * x 0) ^ 2 + Real.cos (Real.pi * x 1) ^ 2)) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  linarith

end ManufacturedSolutionsAndPulse

/-! ### 4. Dimensionless Similarity and Wake Parameters (Sections 3.4–3.6) -/

section DimensionlessParameters

/-- Reynolds number `Re = ρ_∞ U_∞ L / μ` based on freestream state and characteristic length `L`
(`SubSec_FlatPLate` line 798, `SubSec_SteadyCylinder` line 827). -/
noncomputable def reynoldsNumber (ρ_inf u_inf L μ : ℝ) : ℝ :=
  ρ_inf * u_inf * L / μ

theorem reynoldsNumber_pos {ρ_inf u_inf L μ : ℝ}
    (hρ : 0 < ρ_inf) (hu : 0 < u_inf) (hL : 0 < L) (hμ : 0 < μ) :
    0 < reynoldsNumber ρ_inf u_inf L μ :=
  div_pos (mul_pos (mul_pos hρ hu) hL) hμ

/-- Freestream Mach number `M_∞ = U_∞ / a_∞` (`SubSec_FlatPLate` line 798). -/
noncomputable def machNumber (u_inf a_inf : ℝ) : ℝ :=
  u_inf / a_inf

theorem machNumber_pos {u_inf a_inf : ℝ} (hu : 0 < u_inf) (ha : 0 < a_inf) :
    0 < machNumber u_inf a_inf :=
  div_pos hu ha

/-- Laminar Blasius boundary-layer length scale `δ(x) = √(μ x / (ρ_∞ u_∞))` over the flat plate
`x > 0` (`SubSec_FlatPLate`, line 807). -/
noncomputable def blasiusDelta (μ x ρ_inf u_inf : ℝ) : ℝ :=
  Real.sqrt (μ * x / (ρ_inf * u_inf))

theorem blasiusDelta_pos {μ x ρ_inf u_inf : ℝ}
    (hμ : 0 < μ) (hx : 0 < x) (hρ : 0 < ρ_inf) (hu : 0 < u_inf) :
    0 < blasiusDelta μ x ρ_inf u_inf :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hμ hx) (mul_pos hρ hu))

theorem blasiusDelta_sq {μ x ρ_inf u_inf : ℝ}
    (hμ : 0 ≤ μ) (hx : 0 ≤ x) (hρ : 0 ≤ ρ_inf) (hu : 0 ≤ u_inf) :
    blasiusDelta μ x ρ_inf u_inf ^ 2 = μ * x / (ρ_inf * u_inf) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hμ hx) (mul_nonneg hρ hu))

/-- Nondimensional Blasius wall-normal similarity coordinate `η(x, y) = y / δ(x)`
(`SubSec_FlatPLate`, line 807). -/
noncomputable def blasiusEta (μ x y ρ_inf u_inf : ℝ) : ℝ :=
  y / blasiusDelta μ x ρ_inf u_inf

theorem blasiusEta_pos {μ x y ρ_inf u_inf : ℝ}
    (hμ : 0 < μ) (hx : 0 < x) (hy : 0 < y) (hρ : 0 < ρ_inf) (hu : 0 < u_inf) :
    0 < blasiusEta μ x y ρ_inf u_inf :=
  div_pos hy (blasiusDelta_pos hμ hx hρ hu)

/-- Dimensionless vortex-shedding Strouhal number `St = f D / U` (`SubSec_UnSteadyCylinder`,
equation (34), line 881). -/
noncomputable def strouhalNumber (f D U : ℝ) : ℝ :=
  f * D / U

theorem strouhalNumber_def (f D U : ℝ) : strouhalNumber f D U = f * D / U := rfl

theorem strouhalNumber_pos {f D U : ℝ} (hf : 0 < f) (hD : 0 < D) (hU : 0 < U) :
    0 < strouhalNumber f D U :=
  div_pos (mul_pos hf hD) hU

/-- Nondimensional scaling invariance of `strouhalNumber` under simultaneous rescaling
`D ↦ c D`, `U ↦ c U`. -/
theorem strouhalNumber_scale_invariant {c : ℝ} (hc : c ≠ 0) (f D U : ℝ) :
    strouhalNumber f (c * D) (c * U) = strouhalNumber f D U := by
  rw [strouhalNumber_def, strouhalNumber_def]
  field_simp

end DimensionlessParameters

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuity witness on `{witnessTriLower}` (`k = 2`) with benchmark CFL number
`λ = 0.1` and air sound speed on `witnessState`: the minimum volume quadrature weight `ω` and CFL
time-step bound are strictly positive, and half that bound satisfies `ddgICCFLCondition`. -/
theorem witnessTriLower_cfl_pos :
    let mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := {witnessTriLower}
    let hne : mesh.Nonempty := Finset.singleton_nonempty witnessTriLower
    let a : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun _ ↦ soundSpeed airGamma witnessState
    let uNorm : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun _ ↦ ‖velVec witnessState‖
    let μMax : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ := fun _ ↦ 1 / 1000
    0 < minVolumeQuadWeight 2 ∧
      0 < cflTimeStepBound hne a uNorm μMax (minVolumeQuadWeight 2) (1 / 10) ∧
      ddgICCFLCondition hne a uNorm μMax (minVolumeQuadWeight 2) (1 / 10)
        (cflTimeStepBound hne a uNorm μMax (minVolumeQuadWeight 2) (1 / 10) / 2) := by
  intro mesh hne a uNorm μMax
  have ha : ∀ K ∈ mesh, 0 < a K :=
    fun _ _ ↦ soundSpeed_pos one_lt_airGamma witnessState_isAdmissible
  have hu : ∀ K ∈ mesh, 0 ≤ uNorm K := fun _ _ ↦ norm_nonneg _
  have hω := minVolumeQuadWeight_pos 2
  exact ⟨hω,
    cflTimeStepBound_pos hne μMax ha hu hω (by norm_num),
    ddgICCFLCondition_half_bound hne μMax ha hu hω (by norm_num)⟩

/-- Joint admissibility and spatial/temporal periodicity witness for all three analytical
benchmarks in Sections 3.1–3.3 with air specific heat ratio `airGamma = 1.4`. -/
theorem witnessBenchmarks_admissible_and_periodic (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleState (manufSol1State t x) ∧
      IsAdmissibleState (manufSol2State t x) ∧
      IsAdmissibleState (pressurePulseInit airGamma x) ∧
      12 < pressure airGamma (pressurePulseInit airGamma x) ∧
      manufSol1State (t + 2 * Real.pi) (x + WithLp.toLp 2 ![1, 0]) = manufSol1State t x ∧
      manufSol2State (t + 1) (x + WithLp.toLp 2 ![1, 0]) = manufSol2State t x :=
  ⟨manufSol1State_isAdmissible t x,
   manufSol2State_isAdmissible t x,
   pressurePulseInit_isAdmissible one_lt_airGamma x,
   twelve_lt_pressurePulseInit_pressure one_lt_airGamma x,
   (manufSol1State_periodic_x (t + 2 * Real.pi) x).trans (manufSol1State_periodic_time t x),
   (manufSol2State_periodic_x (t + 1) x).trans (manufSol2State_periodic_time t x)⟩

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
