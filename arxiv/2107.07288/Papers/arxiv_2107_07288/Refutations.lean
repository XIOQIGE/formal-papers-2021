module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Whongius, "Geometric Hamiltonian
   matrix on the analogy between geodesic equation and Schr\"{o}dinger equation",
   arXiv:2107.07288 (v1), https://arxiv.org/abs/2107.07288. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureVariation
public import Papers.arxiv_2107_07288.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.Geometrization
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Formal Disproofs of Erroneous Claims and Non-Vacuity Witnesses

Formally refutes the key claims of `arXiv:2107.07288v1` (`main.tex`) that do not hold under the
stated hypotheses, solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Corollary 1.1** (`\label{c1}`, `main.tex:105-108` and proof `223-239`): claims that along a
   Ricci flow (`∂_t g = -2 Ric`), the geospin function satisfies `w^{(r)} = -R` and the geometric
   Hamiltonian function satisfies `H = i \hbar R`. Both fail on the shrinking round `3`-sphere
   `g(t) = (1 - 4t) g_{S^3}` (a smooth Ricci flow at `t = 0` with `R = 6`): at chart base
   points `x ∈ baseSet` with any nonzero velocity `v ≠ 0` (and in particular for coordinate
   velocities of unit-speed geodesics `γ` at `t = 0`), oddness
   `w^{(r)}(x, -v) = -w^{(r)}(x, v)` contradicts constancy `-R(x) ≠ 0`, and similarly
   `H(x, -v) = -H(x, v)` contradicts `i \hbar R(x) ≠ 0`.
2. **Reduced geodesic equation** (`main.tex:109-115`) and **diagonal identity `W_i^i = w^(r)`**
   (`main.tex:179-182`): fail on the `2`-dimensional hyperbolic upper half-plane
   `UpperHalfSpace ℝ` (`dim = 2`). At `(0, 1)` with horizontal velocity `(1, 0)`,
   `w^{(r)} = 0` whereas the maximal geodesic has `dv^2/dt = -1 ≠ 0`, and for vertical velocity
   `(0, 1)`, `W_0^0 = -1 ≠ -2 = w^{(r)}`.
3. **Joint non-vacuity** (`exists_smoothRicciFlow_and_geodesic_nonvacuous`): exhibits the
   shrinking round `3`-sphere Ricci flow with a unit-speed great-circle geodesic at `t = 0`.

## Main declarations

* `Papers.arxiv_2107_07288.exists_smoothRicciFlow_and_geodesic_nonvacuous`
* `Papers.arxiv_2107_07288.not_cor1_geospinFunction_ricciFlow_eq`
* `Papers.arxiv_2107_07288.not_cor1_geodesic_ricciFlow_eq`
* `Papers.arxiv_2107_07288.not_cor1_geomHamiltonian_ricciFlow_eq`
* `Papers.arxiv_2107_07288.not_cor1_geomHamiltonian_ricciFlow_eq_of_ne_zero`
* `Papers.arxiv_2107_07288.not_cor1_geodesic_geomHamiltonian_ricciFlow_eq_of_ne_zero`
* `Papers.arxiv_2107_07288.not_geodesic_reduced_to_geospinFunction`
* `Papers.arxiv_2107_07288.not_geospinDiagEntry_eq_geospinFunction`

## Source correspondence

* `main.tex` (`arXiv:2107.07288v1`):
  - Corollary 1.1 `\label{c1}` (L105-108) and Subsection 3.1 (L223-239).
  - Reduced geodesic equation (L109-115) and piecewise diagonal matrix formula (L179-182).

## Formalization notes

See `Papers/arxiv_2107_07288/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public noncomputable section

namespace Papers.arxiv_2107_07288

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TauCeti.UpperHalfSpace
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

section SphereRicciFlow

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private noncomputable def roundSphereThreeMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
  (sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE (m := ∞) le_top

private theorem isSmoothRicciFlowOn_shrinking_sphere_three :
    IsSmoothRicciFlowOn (I := 𝓡 3)
      (shrinkingMetricFamily roundSphereThreeMetric 1) (Iio (1 / 4 : ℝ)) where
  smooth := by
    let g₀ := roundSphereThreeMetric
    let F := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ
    let V := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ
    let φ : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun q ↦ 1 - 4 * q.1
    have hφ : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ φ (Iio (1 / 4 : ℝ) ×ˢ univ) :=
      (contMDiff_const.sub (contMDiff_const.mul contMDiff_fst)).contMDiffOn
    intro q₀ hq₀
    rw [contMDiffWithinAt_totalSpace_iff (F := F) (E := V)]
    have hg0_at : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, F)) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          TotalSpace.mk' F (E := V) q.2 (g₀.inner q.2)) q₀ :=
      g₀.contMDiff.contMDiffAt.comp q₀ contMDiffAt_snd
    let e := trivializationAt F V q₀.2
    have hq₀_base : q₀.2 ∈ e.baseSet := mem_baseSet_trivializationAt F V q₀.2
    have hg0_triv : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          (e (TotalSpace.mk' F (E := V) q.2 (g₀.inner q.2))).2) q₀ :=
      ((e.contMDiffAt_iff (IB := 𝓡 3) (n := ∞) (e.mem_source.mpr hq₀_base)).mp hg0_at).2
    have hopen : IsOpen ((Prod.snd : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ⁻¹'
        e.baseSet) :=
      e.open_baseSet.preimage continuous_snd
    have hq₀_mem : q₀ ∈ (Prod.snd : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ⁻¹'
        e.baseSet := hq₀_base
    have hprod_open :
        IsOpen (Iio (1 / 4 : ℝ) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
      isOpen_Iio.prod isOpen_univ
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hev : (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          (e (TotalSpace.mk' F (E := V) q.2
            ((shrinkingMetricFamily g₀ 1 q.1).inner q.2))).2) =ᶠ[𝓝 q₀]
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          φ q • (e (TotalSpace.mk' F (E := V) q.2 (g₀.inner q.2))).2) := by
      filter_upwards [hopen.mem_nhds hq₀_mem, hprod_open.mem_nhds hq₀] with q hq_base hq_dom
      have hqt : q.1 < 1 / 4 := hq_dom.1
      have hpos : 0 < 1 - 2 * ((finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 1 * q.1 := by
        rw [finrank_euclideanSpace_fin]
        norm_num
        linarith
      have h4 : 1 - 4 * q.1 =
          1 - 2 * ((finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 1 * q.1 := by
        rw [finrank_euclideanSpace_fin]
        ring
      have hsm : (shrinkingMetricFamily g₀ 1 q.1).inner q.2 = φ q • g₀.inner q.2 := by
        ext u v
        rw [shrinkingMetricFamily_inner g₀ hpos, ← h4]
        rfl
      rw [hsm]
      exact (e.linear ℝ hq_base).map_smul (φ q) (g₀.inner q.2)
    exact ((hφ q₀ hq₀).smul hg0_triv.contMDiffWithinAt).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
  flow := by
    have hflow := isRicciFlowOn_iff.mp
      (isRicciFlowOn_shrinking_sphere_three : IsRicciFlowOn (I := 𝓡 3)
        (shrinkingMetricFamily roundSphereThreeMetric 1) (Iio (1 / 4 : ℝ)))
    intro t ht x v w
    exact hflow t ht x v w

private noncomputable def unitVec4 (k : Fin 4) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single k 1, by simp⟩

private theorem inner_unitVec4_zero_one :
    inner ℝ (unitVec4 0 : EuclideanSpace ℝ (Fin 4))
      (unitVec4 1 : EuclideanSpace ℝ (Fin 4)) = 0 := by
  simp [unitVec4, EuclideanSpace.inner_single_left]

/-- Joint non-vacuity witness for the standing geometric setup: there exists a closed
`3`-manifold (`S³`), a smooth Ricci flow `g(t)` on `(-∞, 1/4)` matching the ambient round
Riemannian metric at `t = 0` with nonzero scalar curvature `R = 6` at a base point `x₀`, a
unit-speed geodesic `γ` on `ℝ`, and a nonzero Planck constant `ħ = 1`. -/
theorem exists_smoothRicciFlow_and_geodesic_nonvacuous :
    ∃ (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x))
      (γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ħ : ℝ),
      ħ ≠ 0 ∧
      IsSmoothRicciFlowOn g (Iio (1 / 4 : ℝ)) ∧
      (∀ y (v w : TangentSpace (𝓡 3) y), (g 0).inner y v w = inner ℝ v w) ∧
      IsGeodesicCurve (𝓡 3) γ ∧
      (∀ t : ℝ, ‖curveVelocity (𝓡 3) γ t‖ = 1) ∧
      metricScalarCurvature (g 0) x₀ = 6 := by
  refine ⟨shrinkingMetricFamily roundSphereThreeMetric 1,
    sphereGreatCircle (unitVec4 0) (unitVec4 1) inner_unitVec4_zero_one,
    unitVec4 0, 1, one_ne_zero,
    isSmoothRicciFlowOn_shrinking_sphere_three, ?_,
    isGeodesicCurve_sphereGreatCircle (unitVec4 0) (unitVec4 1) inner_unitVec4_zero_one,
    norm_curveVelocity_sphereGreatCircle (unitVec4 0) (unitVec4 1) inner_unitVec4_zero_one, ?_⟩
  · intro y v w
    have hpos : 0 < 1 - 2 * ((finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 1 * (0 : ℝ) := by
      simp
    rw [shrinkingMetricFamily_inner roundSphereThreeMetric hpos]
    simp [roundSphereThreeMetric]
  · rw [metricScalarCurvature_eq_scalarCurvature
      (g := shrinkingMetricFamily roundSphereThreeMetric 1 0)
      (fun y v w ↦ by
        have hpos : 0 < 1 - 2 * ((finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 1 * (0 : ℝ) := by
          simp
        rw [shrinkingMetricFamily_inner roundSphereThreeMetric hpos]
        simp [roundSphereThreeMetric])]
    rw [scalarCurvature_sphere]
    norm_num

/-- Refutation of the Ricci-flow scalar identity `w^{(r)}(x, v) = -R(x)` on chart domains and
nonzero velocities: on the shrinking round `3`-sphere Ricci flow `g` on `(-∞, 1/4)` matching the
ambient metric at `t = 0` (`R = 6`), oddness `w^{(r)}(α, x, -v) = -w^{(r)}(α, x, v)` prevents
`w^{(r)}` from equaling the nonzero constant `-R(x)` at both `v` and `-v`. -/
theorem not_cor1_geospinFunction_ricciFlow_eq :
    ¬ (∀ (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x)),
        IsSmoothRicciFlowOn g (Iio (1 / 4 : ℝ)) →
        (∀ y (v w : TangentSpace (𝓡 3) y), (g 0).inner y v w = inner ℝ v w) →
        ∀ (α x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) α).baseSet →
          ∀ (v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ),
            v ≠ 0 →
            geospinFunction (I := 𝓡 3) α x v = -metricScalarCurvature (g 0) x) := by
  intro h
  obtain ⟨g, _, x₀, _, _, hg, hgt, _, _, hR⟩ := exists_smoothRicciFlow_and_geodesic_nonvacuous
  have hx₀ : x₀ ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3)) x₀).baseSet :=
    mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀
  let v₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ := fun _ ↦ 1
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩
    norm_num [v₀] at h1
  have hnv₀ : -v₀ ≠ 0 := neg_ne_zero.mpr hv₀
  have hpos := h g hg hgt x₀ x₀ hx₀ v₀ hv₀
  have hneg := h g hg hgt x₀ x₀ hx₀ (-v₀) hnv₀
  have hodd : geospinFunction (I := 𝓡 3) x₀ x₀ (-v₀) =
      -geospinFunction (I := 𝓡 3) x₀ x₀ v₀ := by
    simp [geospinFunction_eq_sum, geospinVar_def, mul_neg, Finset.sum_neg_distrib]
  rw [hR] at hpos hneg
  rw [hodd, hpos] at hneg
  linarith

/-- Refutation of the Ricci-flow scalar identity `w^{(r)} = -R` even when restricted to
coordinate velocities of unit-speed geodesics at `t = 0`: on the shrinking round `3`-sphere Ricci
flow `g` on `(-∞, 1/4)` matching the ambient metric at `t = 0` (`R = 6`), the two opposite
unit-speed great circles `γ₁(t) = cos(t) e₀ + sin(t) e₁` and `γ₂(t) = γ₁(-t)` through `e₀` have
opposite chart velocities at `t = 0`, so oddness of `w^{(r)}` in velocity contradicts constancy
`-R(e₀) = -6`. -/
theorem not_cor1_geodesic_ricciFlow_eq :
    ¬ (∀ (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x)),
        IsSmoothRicciFlowOn g (Iio (1 / 4 : ℝ)) →
        (∀ y (v w : TangentSpace (𝓡 3) y), (g 0).inner y v w = inner ℝ v w) →
        ∀ (γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsGeodesicCurve (𝓡 3) γ →
          (∀ t : ℝ, ‖curveVelocity (𝓡 3) γ t‖ = 1) →
          geospinFunction (I := 𝓡 3) (γ 0) (γ 0)
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).repr
              (deriv (extChartAt (𝓡 3) (γ 0) ∘ γ) 0)) =
            -metricScalarCurvature (g 0) (γ 0)) := by
  intro h
  obtain ⟨g, _, _, _, _, hg, hgt, _, _, _⟩ := exists_smoothRicciFlow_and_geodesic_nonvacuous
  have hR : metricScalarCurvature (g 0) (unitVec4 0) = 6 := by
    rw [metricScalarCurvature_eq_scalarCurvature (g := g 0) hgt, scalarCurvature_sphere]
    norm_num
  let q₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨-EuclideanSpace.single 1 1, by simp⟩
  have h02 : inner ℝ (unitVec4 0 : EuclideanSpace ℝ (Fin 4))
      (q₂ : EuclideanSpace ℝ (Fin 4)) = 0 := by
    simp [unitVec4, q₂, EuclideanSpace.inner_single_left]
  let γ₁ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    sphereGreatCircle (unitVec4 0) (unitVec4 1) inner_unitVec4_zero_one
  let γ₂ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    sphereGreatCircle (unitVec4 0) q₂ h02
  have hγ₁0 : γ₁ 0 = unitVec4 0 :=
    sphereGreatCircle_zero (unitVec4 0) (unitVec4 1) inner_unitVec4_zero_one
  have hγ₂0 : γ₂ 0 = unitVec4 0 :=
    sphereGreatCircle_zero (unitVec4 0) q₂ h02
  have hγ_neg : γ₂ = fun t ↦ γ₁ (-t) := by
    funext t
    apply Subtype.ext
    dsimp [γ₁, γ₂]
    rw [coe_sphereGreatCircle, coe_sphereGreatCircle]
    simp [unitVec4, q₂]
  have hderiv : deriv (extChartAt (𝓡 3) (unitVec4 0) ∘ γ₂) 0 =
      -deriv (extChartAt (𝓡 3) (unitVec4 0) ∘ γ₁) 0 := by
    have hcomp : extChartAt (𝓡 3) (unitVec4 0) ∘ γ₂ =
        fun t ↦ (extChartAt (𝓡 3) (unitVec4 0) ∘ γ₁) (-t) := by
      ext t
      simp [hγ_neg]
    rw [hcomp, deriv_comp_neg (extChartAt (𝓡 3) (unitVec4 0) ∘ γ₁) 0, neg_zero]
  have hpos := h g hg hgt γ₁
    (isGeodesicCurve_sphereGreatCircle (unitVec4 0) (unitVec4 1) inner_unitVec4_zero_one)
    (norm_curveVelocity_sphereGreatCircle (unitVec4 0) (unitVec4 1) inner_unitVec4_zero_one)
  have hneg := h g hg hgt γ₂
    (isGeodesicCurve_sphereGreatCircle (unitVec4 0) q₂ h02)
    (norm_curveVelocity_sphereGreatCircle (unitVec4 0) q₂ h02)
  rw [hγ₁0] at hpos
  rw [hγ₂0, hderiv, map_neg] at hneg
  let v₁ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ :=
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).repr
      (deriv (extChartAt (𝓡 3) (unitVec4 0) ∘ γ₁) 0)
  change geospinFunction (I := 𝓡 3) (unitVec4 0) (unitVec4 0) v₁ =
    -metricScalarCurvature (g 0) (unitVec4 0) at hpos
  change geospinFunction (I := 𝓡 3) (unitVec4 0) (unitVec4 0) (-v₁) =
    -metricScalarCurvature (g 0) (unitVec4 0) at hneg
  have hodd : geospinFunction (I := 𝓡 3) (unitVec4 0) (unitVec4 0) (-v₁) =
      -geospinFunction (I := 𝓡 3) (unitVec4 0) (unitVec4 0) v₁ := by
    simp [geospinFunction_eq_sum, geospinVar_def, mul_neg, Finset.sum_neg_distrib]
  rw [hR] at hpos hneg
  rw [hodd, hpos] at hneg
  linarith

private theorem geomHamiltonianFunction_sphere3_eq (ħ : ℝ)
    (α x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ) :
    geomHamiltonianFunction (I := 𝓡 3) ħ α x v =
      -(Complex.I * (ħ : ℂ)) * (geospinFunction (I := 𝓡 3) α x v : ℂ) := by
  rw [geomHamiltonianFunction_def, geomHamiltonianMatrix_def, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp [Matrix.trace, geospinFunction_eq_sum]

/-- Per-`ħ` refutation of the Ricci-flow geometric Hamiltonian identity `H = i \hbar R` on chart
domains and nonzero velocities `v ≠ 0`: for every fixed `ħ ≠ 0`, `H(ħ, α, x, v) = i \hbar R(x)`
fails on the shrinking round `3`-sphere Ricci flow. -/
theorem not_cor1_geomHamiltonian_ricciFlow_eq_of_ne_zero {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ (∀ (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x)),
        IsSmoothRicciFlowOn g (Iio (1 / 4 : ℝ)) →
        (∀ y (v w : TangentSpace (𝓡 3) y), (g 0).inner y v w = inner ℝ v w) →
        ∀ (α x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) α).baseSet →
          ∀ (v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ),
            v ≠ 0 →
            geomHamiltonianFunction (I := 𝓡 3) ħ α x v =
              Complex.I * (ħ : ℂ) * (metricScalarCurvature (g 0) x : ℂ)) := by
  intro h
  apply not_cor1_geospinFunction_ricciFlow_eq
  intro g hg hgt α x hx v hv
  have hH := h g hg hgt α x hx v hv
  rw [geomHamiltonianFunction_sphere3_eq] at hH
  have hiħ : Complex.I * (ħ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ)
  have hneg : -(geospinFunction (I := 𝓡 3) α x v : ℂ) = (metricScalarCurvature (g 0) x : ℂ) := by
    apply mul_left_cancel₀ hiħ
    calc Complex.I * (ħ : ℂ) * -(geospinFunction (I := 𝓡 3) α x v : ℂ)
        = -(Complex.I * (ħ : ℂ)) * (geospinFunction (I := 𝓡 3) α x v : ℂ) := by ring
      _ = Complex.I * (ħ : ℂ) * (metricScalarCurvature (g 0) x : ℂ) := hH
  have hreal : -geospinFunction (I := 𝓡 3) α x v = metricScalarCurvature (g 0) x := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg]
    exact hneg
  linarith

/-- Refutation of the Ricci-flow geometric Hamiltonian identity `H = i \hbar R` on chart domains,
nonzero velocities `v ≠ 0`, and nonzero `ħ`: on the shrinking round `3`-sphere Ricci flow with
`R = 6` at `t = 0`, oddness `H(ħ, α, x, -v) = -H(ħ, α, x, v)` prevents `H` from equaling the
nonzero constant `i \hbar R` at both `v` and `-v`. -/
theorem not_cor1_geomHamiltonian_ricciFlow_eq :
    ¬ (∀ (ħ : ℝ) (_ : ħ ≠ 0)
        (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x)),
        IsSmoothRicciFlowOn g (Iio (1 / 4 : ℝ)) →
        (∀ y (v w : TangentSpace (𝓡 3) y), (g 0).inner y v w = inner ℝ v w) →
        ∀ (α x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) α).baseSet →
          ∀ (v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ),
            v ≠ 0 →
            geomHamiltonianFunction (I := 𝓡 3) ħ α x v =
              Complex.I * (ħ : ℂ) * (metricScalarCurvature (g 0) x : ℂ)) :=
  fun h ↦ not_cor1_geomHamiltonian_ricciFlow_eq_of_ne_zero (ħ := 1) one_ne_zero (h 1 one_ne_zero)

/-- Per-`ħ` refutation of the Ricci-flow geometric Hamiltonian identity `H = i \hbar R` even when
restricted to coordinate velocities of unit-speed geodesics at `t = 0`: for every fixed `ħ ≠ 0`,
`H(ħ, γ 0, γ 0, v) = i \hbar R(γ 0)` fails on the shrinking round `3`-sphere Ricci flow. -/
theorem not_cor1_geodesic_geomHamiltonian_ricciFlow_eq_of_ne_zero {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ (∀ (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x)),
        IsSmoothRicciFlowOn g (Iio (1 / 4 : ℝ)) →
        (∀ y (v w : TangentSpace (𝓡 3) y), (g 0).inner y v w = inner ℝ v w) →
        ∀ (γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsGeodesicCurve (𝓡 3) γ →
          (∀ t : ℝ, ‖curveVelocity (𝓡 3) γ t‖ = 1) →
          geomHamiltonianFunction (I := 𝓡 3) ħ (γ 0) (γ 0)
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).repr
              (deriv (extChartAt (𝓡 3) (γ 0) ∘ γ) 0)) =
            Complex.I * (ħ : ℂ) * (metricScalarCurvature (g 0) (γ 0) : ℂ)) := by
  intro h
  apply not_cor1_geodesic_ricciFlow_eq
  intro g hg hgt γ hγ hnorm
  have hH := h g hg hgt γ hγ hnorm
  rw [geomHamiltonianFunction_sphere3_eq] at hH
  have hiħ : Complex.I * (ħ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ)
  have hneg : -(geospinFunction (I := 𝓡 3) (γ 0) (γ 0)
      ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).repr
        (deriv (extChartAt (𝓡 3) (γ 0) ∘ γ) 0)) : ℂ) =
      (metricScalarCurvature (g 0) (γ 0) : ℂ) := by
    apply mul_left_cancel₀ hiħ
    calc Complex.I * (ħ : ℂ) * -(geospinFunction (I := 𝓡 3) (γ 0) (γ 0)
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).repr
              (deriv (extChartAt (𝓡 3) (γ 0) ∘ γ) 0)) : ℂ)
        = -(Complex.I * (ħ : ℂ)) * (geospinFunction (I := 𝓡 3) (γ 0) (γ 0)
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).repr
              (deriv (extChartAt (𝓡 3) (γ 0) ∘ γ) 0)) : ℂ) := by ring
      _ = Complex.I * (ħ : ℂ) * (metricScalarCurvature (g 0) (γ 0) : ℂ) := hH
  have hreal : -geospinFunction (I := 𝓡 3) (γ 0) (γ 0)
      ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).repr
        (deriv (extChartAt (𝓡 3) (γ 0) ∘ γ) 0)) =
      metricScalarCurvature (g 0) (γ 0) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg]
    exact hneg
  linarith

end SphereRicciFlow

section HyperbolicPlaneCounterexamples

private abbrev H2 : Type := UpperHalfSpace ℝ
private abbrev P2 : Type := WithLp 2 (ℝ × ℝ)
private abbrev J2 : ModelWithCorners ℝ P2 P2 := 𝓘(ℝ, P2)

private theorem hypBasePoint_pos : 0 < (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))).snd := by simp

private def hypBasePoint : H2 :=
  UpperHalfSpace.mk (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) hypBasePoint_pos
private def hypHorizVec : P2 := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
private def hypVertVec : P2 := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))

private theorem hypBasePoint_height : height hypBasePoint = 1 := by
  rw [hypBasePoint, height_mk]
  simp

private theorem finrank_P2 : Module.finrank ℝ P2 = 2 := by
  have heq : P2 ≃ₗ[ℝ] ℝ × ℝ := WithLp.linearEquiv 2 ℝ (ℝ × ℝ)
  rw [heq.finrank_eq, Module.finrank_prod, Module.finrank_self]

private theorem geospinFunction_upperHalfSpace_self (x : H2) (u : P2) :
    geospinFunction (I := J2) x x ((Module.finBasis ℝ P2).repr u) =
      -(2 : ℝ) * (height x)⁻¹ * u.snd := by
  let b := Module.finBasis ℝ P2
  let e := trivializationAt P2 (TangentSpace J2) x
  let hcov := (leviCivitaConnection J2 H2).isCovariantDerivativeOn (s := e.baseSet)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt P2 (TangentSpace J2) x
  let T : P2 →ₗ[ℝ] P2 := (christoffelMap b hcov x u).toLinearMap
  have htrace_eq : geospinFunction (I := J2) x x (b.repr u) = LinearMap.trace ℝ P2 T := by
    rw [geospinFunction_eq_sum, LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, geospinVar_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ∀ k, christoffelSymbol J2 b e (leviCivitaConnection J2 H2) i k i x =
        b.coord i (christoffelMap b hcov x (b k) (b i)) := fun k ↦
      (coord_christoffelMap_apply_basis b hcov hx i k i).symm
    have hsum_vec : (∑ k, b.repr u k • christoffelMap b hcov x (b k) (b i)) =
        christoffelMap b hcov x u (b i) := by
      have hu : u = ∑ k, b.repr u k • b k := (b.sum_repr u).symm
      conv_rhs => rw [hu]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply]
    simp only [LinearMap.toMatrix_apply]
    rw [← b.coord_apply]
    calc ∑ k, christoffelSymbol J2 b e (leviCivitaConnection J2 H2) i k i x * b.repr u k
        = ∑ k, b.repr u k * b.coord i (christoffelMap b hcov x (b k) (b i)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcoord k, mul_comm]
      _ = b.coord i (∑ k, b.repr u k • christoffelMap b hcov x (b k) (b i)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_eq_mul]
      _ = b.coord i (T (b i)) := by rw [hsum_vec]; rfl
  let vfam : Fin 2 → P2 := fun k ↦ if k = 0 then hypHorizVec else hypVertVec
  have he_onb : Orthonormal ℝ vfam := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [vfam, hypHorizVec, hypVertVec]
  let onb := basisOfOrthonormalOfCardEqFinrank he_onb (by rw [finrank_P2, Fintype.card_fin])
  rw [htrace_eq, LinearMap.trace_eq_matrix_trace ℝ onb]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fin.sum_univ_two]
  have hT_apply (w : P2) : T w =
      (height x)⁻¹ • (inner ℝ w u • hypVertVec - w.snd • u - u.snd • w) := by
    simp [T, hypVertVec]
  have honb0 : onb 0 = hypHorizVec := by
    simp [onb, coe_basisOfOrthonormalOfCardEqFinrank, vfam]
  have honb1 : onb 1 = hypVertVec := by
    simp [onb, coe_basisOfOrthonormalOfCardEqFinrank, vfam]
  have hrepr0 (z : P2) : onb.repr z 0 = z.fst := by
    have hcoeff := congrArg (inner ℝ hypHorizVec) (onb.sum_repr z)
    simp only [Fin.sum_univ_two, honb0, honb1, inner_add_right, real_inner_smul_right,
      hypHorizVec, hypVertVec] at hcoeff
    simpa [hypHorizVec] using hcoeff
  have hrepr1 (z : P2) : onb.repr z 1 = z.snd := by
    have hcoeff := congrArg (inner ℝ hypVertVec) (onb.sum_repr z)
    simp only [Fin.sum_univ_two, honb0, honb1, inner_add_right, real_inner_smul_right,
      hypHorizVec, hypVertVec] at hcoeff
    simpa [hypVertVec] using hcoeff
  rw [honb0, honb1, hT_apply, hT_apply, hrepr0, hrepr1]
  simp [hypHorizVec, hypVertVec]
  ring

/-- **Disproof of the multi-dimensional reduced geodesic claim** (`main.tex:109-115`): it is
false that every geodesic `γ` on a Riemannian manifold satisfies `a_i + w^{(r)} v^i = 0` in the
chart at `γ r`. On the hyperbolic upper half-plane `H2 = UpperHalfSpace ℝ` (`dim = 2`), the
maximal geodesic starting at `(0, 1)` with horizontal velocity `(1, 0)` has `w^{(r)} = 0` at
`r = 0`, whereas `a_i(0) = -(\Gamma((1,0), (1,0)))_i = -(0, 1)_i ≠ 0`. -/
theorem not_geodesic_reduced_to_geospinFunction :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
        (γ : ℝ → M) (s : Set ℝ),
        UniqueDiffOn ℝ s →
        IsGeodesicCurveOn I γ s →
        ∀ r ∈ s,
          let b := Module.finBasis ℝ E
          let u := derivWithin (extChartAt I (γ r) ∘ γ) s r
          let a := derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r
          ∀ i : Fin (Module.finrank ℝ E),
            b.repr a i + geospinFunction (I := I) (γ r) (γ r) (b.repr u) * b.repr u i = 0) := by
  intro hclaim
  let b := Module.finBasis ℝ P2
  let v₀ : TangentSpace J2 hypBasePoint := (tangentSpaceCastModel J2 hypBasePoint).symm hypHorizVec
  let γ := maximalGeodesic J2 H2 hypBasePoint v₀
  let s := geodesicInterval J2 H2 hypBasePoint v₀
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := J2) (M := H2) hypBasePoint v₀
  have h0 : (0 : ℝ) ∈ s := hgeo.zero_mem
  have hs : UniqueDiffOn ℝ s := isOpen_geodesicInterval.uniqueDiffOn
  have hred := hclaim P2 P2 J2 H2 γ s hs hgeo.isGeodesicCurveOn 0 h0
  dsimp only at hred
  have hγ0 : γ 0 = hypBasePoint := hgeo.base_eq
  have hu_eq : derivWithin (extChartAt J2 hypBasePoint ∘ γ) s 0 = hypHorizVec := by
    have hmf := hgeo.hasMFDerivAt_zero (isOpen_geodesicInterval.mem_nhds h0)
    have hcomp : HasDerivAt (extChartAt J2 hypBasePoint ∘ γ) hypHorizVec 0 := by
      have hcomp0 := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve hmf
      change HasDerivAt (extChartAt J2 (γ 0) ∘ γ) hypHorizVec 0 at hcomp0
      rwa [hγ0] at hcomp0
    have hdw : derivWithin (extChartAt J2 hypBasePoint ∘ γ) s 0 =
        deriv (extChartAt J2 hypBasePoint ∘ γ) 0 :=
      hcomp.differentiableAt.derivWithin (hs 0 h0)
    rw [hdw, hcomp.deriv]
  have hchart_geo := (isGeodesicCurveOn_iff_chart hs).1 hgeo.isGeodesicCurveOn |>.2 0 h0
  change derivWithin (derivWithin (extChartAt J2 (γ 0) ∘ γ) s) s 0 +
      christoffelMap b
        ((leviCivitaConnection J2 H2).isCovariantDerivativeOn
          (s := (trivializationAt P2 (TangentSpace J2) (γ 0)).baseSet))
        (γ 0) (derivWithin (extChartAt J2 (γ 0) ∘ γ) s 0)
        (derivWithin (extChartAt J2 (γ 0) ∘ γ) s 0) = 0 at hchart_geo
  rw [hγ0, hu_eq] at hchart_geo
  have hchris : christoffelMap b
      ((leviCivitaConnection J2 H2).isCovariantDerivativeOn
        (s := (trivializationAt P2 (TangentSpace J2) hypBasePoint).baseSet))
      hypBasePoint hypHorizVec hypHorizVec = hypVertVec := by
    rw [christoffelMap_leviCivitaConnection_apply (E := ℝ) b hypBasePoint hypHorizVec hypHorizVec]
    simp [hypBasePoint_height, hypHorizVec, hypVertVec]
  rw [hchris] at hchart_geo
  have ha_eq : derivWithin (derivWithin (extChartAt J2 hypBasePoint ∘ γ) s) s 0 = -hypVertVec :=
    eq_neg_of_add_eq_zero_left hchart_geo
  have hw_eq : geospinFunction (I := J2) hypBasePoint hypBasePoint
      (b.repr (derivWithin (extChartAt J2 hypBasePoint ∘ γ) s 0)) = 0 := by
    rw [hu_eq, geospinFunction_upperHalfSpace_self]
    simp [hypHorizVec]
  have ha_zero : derivWithin (derivWithin (extChartAt J2 hypBasePoint ∘ γ) s) s 0 = 0 := by
    apply b.repr.injective
    ext i
    have hi := hred i
    change b.repr (derivWithin (derivWithin (extChartAt J2 (γ 0) ∘ γ) s) s 0) i +
        geospinFunction (I := J2) (γ 0) (γ 0)
          (b.repr (derivWithin (extChartAt J2 (γ 0) ∘ γ) s 0)) *
          b.repr (derivWithin (extChartAt J2 (γ 0) ∘ γ) s 0) i = 0 at hi
    rw [hγ0, hw_eq, zero_mul, add_zero] at hi
    simpa using hi
  rw [ha_zero] at ha_eq
  have hne : (0 : P2) ≠ -hypVertVec := by
    intro h0v
    have h0snd := congrArg WithLp.snd h0v
    simp [hypVertVec] at h0snd
  exact hne ha_eq

/-- **Disproof of the piecewise diagonal equality** (`main.tex:179-182`): it is false in
dimension `2` that `W_i^i = w^{(r)}` for all `i` on a Riemannian manifold. On `UpperHalfSpace ℝ`
at `(0, 1)` with vertical velocity `(0, 1)`, `w^{(r)} = -2` whereas `∑ i, W_i^i = w^{(r)}`. If
each `W_i^i = w^{(r)}`, then `w^{(r)} = 2 w^{(r)}`, forcing `w^{(r)} = 0`, contradicting `-2`. -/
theorem not_geospinDiagEntry_eq_geospinFunction :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
        (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) (i : Fin (Module.finrank ℝ E)),
        geospinMatrix (I := I) α x v i i = geospinFunction (I := I) α x v) := by
  intro hclaim
  let b := Module.finBasis ℝ P2
  let v := b.repr hypVertVec
  have hw : geospinFunction (I := J2) hypBasePoint hypBasePoint v = -2 := by
    rw [geospinFunction_upperHalfSpace_self]
    simp [hypBasePoint_height, hypVertVec]
  have hsum : geospinFunction (I := J2) hypBasePoint hypBasePoint v =
      ∑ i : Fin (Module.finrank ℝ P2),
        geospinMatrix (I := J2) hypBasePoint hypBasePoint v i i := by
    simp [geospinFunction_eq_sum]
  have hconst : ∀ i : Fin (Module.finrank ℝ P2),
      geospinMatrix (I := J2) hypBasePoint hypBasePoint v i i = -2 := fun i ↦ by
    rw [hclaim P2 P2 J2 H2 hypBasePoint hypBasePoint v i, hw]
  have hsum2 : (∑ i : Fin (Module.finrank ℝ P2),
      geospinMatrix (I := J2) hypBasePoint hypBasePoint v i i) =
      (2 : ℝ) * (-2) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, finrank_P2]
    norm_num
  rw [hsum2, hw] at hsum
  norm_num at hsum

end HyperbolicPlaneCounterexamples

end Papers.arxiv_2107_07288

end
