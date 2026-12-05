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

public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_09767.TriangularMesh

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Measure

/-!
# Broken DG Polynomial Space `V_h^k`, Boundary Integrals, and `L²(K)` Orthonormal Bases

Formalization of boundary line integrals, the broken `L²(Ω)` polynomial space `V_h^k`,
elementwise `L²(K)` inner products, and `L²(K)`-orthonormal polynomial bases `{φ_j}` from
Sections 2.1 and 2.2 of Mustafa E. Danis and Jue Yan, *A new direct discontinuous Galerkin method
with interface correction for two-dimensional compressible Navier-Stokes equations*
(`arXiv:2104.09767v1`).

## Main declarations

- **Boundary integrals & `V_h^k`**: `triangleEdgeIntegral`, `triangleBoundaryIntegral`,
  `triangleEdgeIntegral_add`, `triangleEdgeIntegral_smul`, `triangleBoundaryIntegral_add`,
  `triangleBoundaryIntegral_smul`, `triangleEdgeIntegral_swap`, `scalarDGSpace`,
  `mem_scalarDGSpace_iff`, `piecewisePolyFun`, `mem_scalarDGSpace_of_piecewisePoly`.
- **`L²(K)` inner product & orthonormal polynomial bases**: `triL2Inner`, `triL2Inner_self_pos`,
  `polyBasisDim`, `polyBasisDim_pos`, `polyBasisDim_eq`, `orthonormalPolyBasis`,
  `orthonormalPolyBasis_mem`, `orthonormalPolyBasis_inner`, `orthonormalPolyBasis_repr`,
  `integral_timeDeriv_orthonormalPolyBasis`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex`:
  - Section 2.1 (``, ``,
    ``, ``, lines 118–132):
    `scalarDGSpace`, `orthonormalPolyBasis`, `orthonormalPolyBasis_inner`,
    `orthonormalPolyBasis_repr`, `integral_timeDeriv_orthonormalPolyBasis`.
  - Section 2.2 (lines 270–285): `triangleEdgeIntegral`, `triangleBoundaryIntegral`.

## Formalization Notes

None for DG polynomial spaces and `L²(K)` orthonormal bases.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open MeasureTheory PaperLib Set
open scoped InnerProductSpace Matrix

/-! ### 1. Boundary Integrals and Broken DG Polynomial Space `V_h^k` -/

section DGSpaceAndIntegrals

/-- Arc-length line integral `∫_e g ds` along edge `e : Fin 3` of planar triangle `T`. -/
noncomputable def triangleEdgeIntegral (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) (g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  edgeLength T e * ∫ t in (0 : ℝ)..1, g ((1 - t) • edgeStart T e + t • edgeEnd T e)

theorem triangleEdgeIntegral_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triangleEdgeIntegral T e g =
      edgeLength T e * ∫ t in (0 : ℝ)..1, g ((1 - t) • edgeStart T e + t • edgeEnd T e) := rfl

/-- Boundary integral `∫_{∂K} g ds = ∑ e, ∫_e g ds` over the three edges of triangle `T`. -/
noncomputable def triangleBoundaryIntegral (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ e : Fin 3, triangleEdgeIntegral T e g

theorem triangleBoundaryIntegral_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triangleBoundaryIntegral T g = ∑ e : Fin 3, triangleEdgeIntegral T e g := rfl

private lemma edgeParam_continuous (a b : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t : ℝ ↦ (1 - t) • a + t • b) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem triangleEdgeIntegral_add (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    triangleEdgeIntegral T e (fun x ↦ g₁ x + g₂ x) =
      triangleEdgeIntegral T e g₁ + triangleEdgeIntegral T e g₂ := by
  simp only [triangleEdgeIntegral_def]
  have hi₁ : IntervalIntegrable (fun t : ℝ ↦ g₁ ((1 - t) • edgeStart T e + t • edgeEnd T e))
      volume 0 1 := (hg₁.comp (edgeParam_continuous _ _)).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun t : ℝ ↦ g₂ ((1 - t) • edgeStart T e + t • edgeEnd T e))
      volume 0 1 := (hg₂.comp (edgeParam_continuous _ _)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi₁ hi₂, mul_add]

theorem triangleEdgeIntegral_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) (c : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triangleEdgeIntegral T e (fun x ↦ c * g x) = c * triangleEdgeIntegral T e g := by
  simp only [triangleEdgeIntegral_def, intervalIntegral.integral_const_mul]
  ring

theorem triangleBoundaryIntegral_add (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    triangleBoundaryIntegral T (fun x ↦ g₁ x + g₂ x) =
      triangleBoundaryIntegral T g₁ + triangleBoundaryIntegral T g₂ := by
  simp only [triangleBoundaryIntegral_def, triangleEdgeIntegral_add T _ hg₁ hg₂,
    Finset.sum_add_distrib]

theorem triangleBoundaryIntegral_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triangleBoundaryIntegral T (fun x ↦ c * g x) = c * triangleBoundaryIntegral T g := by
  simp only [triangleBoundaryIntegral_def, triangleEdgeIntegral_smul, Finset.mul_sum]

theorem triangleEdgeIntegral_swap {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e₁ e₂ : Fin 3} (hs : edgeStart T₁ e₁ = edgeEnd T₂ e₂) (he : edgeEnd T₁ e₁ = edgeStart T₂ e₂)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triangleEdgeIntegral T₁ e₁ g = triangleEdgeIntegral T₂ e₂ g := by
  have hlen : edgeLength T₁ e₁ = edgeLength T₂ e₂ := by
    rw [edgeLength_def, edgeLength_def, edgeVector_def, edgeVector_def, hs, he, ← neg_sub,
      norm_neg]
  have hint : ∫ t in (0 : ℝ)..1, g ((1 - t) • edgeStart T₁ e₁ + t • edgeEnd T₁ e₁) =
      ∫ t in (0 : ℝ)..1, g ((1 - t) • edgeStart T₂ e₂ + t • edgeEnd T₂ e₂) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ g ((1 - t) • edgeStart T₂ e₂ + t • edgeEnd T₂ e₂)) (1 : ℝ) (a := (0 : ℝ))
      (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hcomp
    simp only [hs, he, sub_sub_cancel, add_comm]
  rw [triangleEdgeIntegral_def, triangleEdgeIntegral_def, hlen, hint]

/-- Scalar discontinuous Galerkin polynomial space
`V_h^k = {v_h ∈ L^2(Ω) : v_h|_K ∈ P_k(K) for all K ∈ T_h}` built on `MemLp` and
`Module.polyFunSubmodule`. -/
noncomputable def scalarDGSpace (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {v | MeasureTheory.MemLp v 2 (volume.restrict Ω) ∧
    ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k,
      Set.EqOn v p (interior T.closedInterior)}
  zero_mem' := ⟨MeasureTheory.MemLp.zero, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun {u v} ⟨hu_lp, hu_p⟩ ⟨hv_lp, hv_p⟩ ↦
    ⟨hu_lp.add hv_lp, fun T hT ↦ by
      obtain ⟨pu, hpu, hequ⟩ := hu_p T hT
      obtain ⟨pv, hpv, heqv⟩ := hv_p T hT
      exact ⟨pu + pv, Submodule.add_mem _ hpu hpv, fun x hx ↦
        congrArg₂ (· + ·) (hequ hx) (heqv hx)⟩⟩
  smul_mem' := fun c {v} ⟨hv_lp, hv_p⟩ ↦
    ⟨hv_lp.const_smul c, fun T hT ↦ by
      obtain ⟨pv, hpv, heqv⟩ := hv_p T hT
      exact ⟨c • pv, Submodule.smul_mem _ c hpv, fun x hx ↦ congrArg (c * ·) (heqv hx)⟩⟩

@[simp, grind =]
theorem mem_scalarDGSpace_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} {k : ℕ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} :
    v ∈ scalarDGSpace Ω mesh k ↔ MeasureTheory.MemLp v 2 (volume.restrict Ω) ∧
      ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k,
        Set.EqOn v p (interior T.closedInterior) :=
  Iff.rfl

private lemma memLp_of_eqOn_compact_triangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :
    MeasureTheory.MemLp p 2 (volume.restrict T.closedInterior) := by
  have hcomp := isCompact_closedInterior T
  have hcont := FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule hp
  have _ : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by simpa using hcomp.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  exact MeasureTheory.MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hcomp.measurableSet fun x hx ↦ hC x hx)

/-- Piecewise polynomial function on `Ω` glued from local polynomials `p T ∈ P_k(K)`. -/
noncomputable def piecewisePolyFun
    (mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) {k : ℕ}
    (p : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) →
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if h : ∃ T ∈ mesh, x ∈ interior T.closedInterior then (p h.choose).1 x else 0

/-- Gluing any local polynomial assignment `T ↦ p T ∈ P_k(K)` over a conforming triangulation
produces an element of `scalarDGSpace Ω mesh k`. -/
theorem mem_scalarDGSpace_of_piecewisePoly {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} {k : ℕ}
    (hconf : FiniteElement.TaylorHood.IsConformingTriangulation2D Ω mesh)
    (p : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) →
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :
    piecewisePolyFun mesh p ∈ scalarDGSpace Ω mesh k := by
  classical
  let v := piecewisePolyFun mesh p
  have hEqOn : ∀ T ∈ mesh, Set.EqOn v (p T).1 (interior T.closedInterior) := by
    intro T hT x hx
    have hex : ∃ T' ∈ mesh, x ∈ interior T'.closedInterior := ⟨T, hT, hx⟩
    have hchoose : hex.choose = T := by
      by_contra hne
      exact Set.disjoint_left.mp (hconf.2.1 _ hex.choose_spec.1 _ hT hne) hex.choose_spec.2 hx
    have hcongr := congrArg (fun T' ↦ (p T').1 x) hchoose
    simpa [v, piecewisePolyFun, dite_eq_left_of_eq_true (eq_true hex)] using hcongr
  have hMemLp_T : ∀ T ∈ mesh,
      MeasureTheory.MemLp v 2 (volume.restrict (interior T.closedInterior)) := by
    intro T hT
    have hsub := (memLp_of_eqOn_compact_triangle T (p T).2).mono_measure
      (Measure.restrict_mono interior_subset le_rfl)
    exact hsub.ae_eq
      (ae_restrict_of_forall_mem isOpen_interior.measurableSet fun x hx ↦ (hEqOn T hT hx).symm)
  have hcov : Ω ⊆ ⋃ T ∈ mesh, T.closedInterior := by
    rw [hconf.1]; exact subset_closure
  have hfr_null : volume (⋃ T ∈ mesh, frontier T.closedInterior) = 0 := by
    refine (measure_biUnion_null_iff mesh.countable_toSet).mpr fun T _ ↦ ?_
    rw [← T.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ (Set.range T.points)).addHaar_frontier volume
  have hUnion_sub : (⋃ T ∈ mesh, T.closedInterior) ⊆
      (⋃ T ∈ mesh, interior T.closedInterior) ∪ (⋃ T ∈ mesh, frontier T.closedInterior) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨T, hT, hxT⟩
    by_cases hxint : x ∈ interior T.closedInterior
    · exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨T, hT, hxint⟩)
    · exact Set.mem_union_right _
        (Set.mem_iUnion₂.mpr ⟨T, hT, subset_closure hxT, hxint⟩)
  have hMeas_le : volume.restrict Ω ≤
      volume.restrict (⋃ T ∈ mesh, interior T.closedInterior) +
        volume.restrict (⋃ T ∈ mesh, frontier T.closedInterior) :=
    (Measure.restrict_mono hcov le_rfl).trans
      ((Measure.restrict_mono hUnion_sub le_rfl).trans (Measure.restrict_union_le _ _))
  have hMemLp_fr : MeasureTheory.MemLp v 2
      (volume.restrict (⋃ T ∈ mesh, frontier T.closedInterior)) := by
    have hzero : volume.restrict (⋃ T ∈ mesh, frontier T.closedInterior) = 0 :=
      Measure.restrict_eq_zero.mpr hfr_null
    rw [hzero]; simp
  have hMemLp_U : MeasureTheory.MemLp v 2
      (volume.restrict (⋃ T ∈ mesh, interior T.closedInterior)) := by
    have hsum_eq : volume.restrict (⋃ T ∈ mesh, interior T.closedInterior) =
        Measure.sum fun i : mesh ↦ volume.restrict (interior i.1.closedInterior) := by
      simpa using Measure.restrict_biUnion_finset (μ := volume) (T := mesh)
        (s := fun T ↦ interior T.closedInterior)
        (fun T₁ h₁ T₂ h₂ hne ↦ hconf.2.1 _ h₁ _ h₂ hne)
        (fun _ ↦ isOpen_interior.measurableSet)
    rw [hsum_eq]
    have hfin : ∀ s : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ T ∈ s, MeasureTheory.MemLp v 2 (volume.restrict (interior T.closedInterior))) →
        MeasureTheory.MemLp v 2
          (Measure.sum fun i : ↥s ↦ volume.restrict (interior i.1.closedInterior)) := by
      intro s hs
      induction s using Finset.induction with
      | empty =>
        have hz : (Measure.sum fun i :
              ↥(∅ : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) ↦
            volume.restrict (interior i.1.closedInterior)) = 0 := by
          ext E _; simp
        rw [hz]; simp
      | @insert T s hT ih =>
        have heq : (Measure.sum fun i : ↥(insert T s) ↦
              volume.restrict (interior i.1.closedInterior)) =
            volume.restrict (interior T.closedInterior) +
              Measure.sum fun i : ↥s ↦ volume.restrict (interior i.1.closedInterior) := by
          ext E hE
          rw [FunLike.coe_add, Pi.add_apply, Measure.sum_apply _ hE, Measure.sum_apply _ hE,
            Finset.tsum_subtype (insert T s) fun x ↦ volume.restrict (interior x.closedInterior) E,
            Finset.tsum_subtype s fun x ↦ volume.restrict (interior x.closedInterior) E]
          simp [Finset.sum_insert hT]
        rw [heq]
        exact (hs T (Finset.mem_insert_self T s)).add_measure
          (ih fun T' hT' ↦ hs T' (Finset.mem_insert_of_mem hT'))
    exact hfin mesh hMemLp_T
  exact ⟨(hMemLp_U.add_measure hMemLp_fr).mono_measure hMeas_le, fun T hT ↦
    ⟨(p T).1, (p T).2, hEqOn T hT⟩⟩

/-- `L²(K)` inner product `∫_K f(x) g(x) dx dy` on a planar triangle `T`. -/
noncomputable def triL2Inner (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in T.closedInterior, f x * g x

theorem triL2Inner_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triL2Inner T f g = ∫ x in T.closedInterior, f x * g x := rfl

theorem triL2Inner_comm (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triL2Inner T f g = triL2Inner T g f := by
  simp only [triL2Inner_def, mul_comm]

theorem triL2Inner_self_nonneg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ triL2Inner T f f :=
  setIntegral_nonneg (isCompact_closedInterior T).measurableSet fun _ _ ↦ mul_self_nonneg _

theorem triL2Inner_add_left (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    triL2Inner T (fun x ↦ f₁ x + f₂ x) g = triL2Inner T f₁ g + triL2Inner T f₂ g := by
  have hcomp := isCompact_closedInterior T
  have hi₁ : IntegrableOn (fun x ↦ f₁ x * g x) T.closedInterior volume :=
    (hf₁.mul hg).continuousOn.integrableOn_compact hcomp
  have hi₂ : IntegrableOn (fun x ↦ f₂ x * g x) T.closedInterior volume :=
    (hf₂.mul hg).continuousOn.integrableOn_compact hcomp
  simp only [triL2Inner_def, add_mul]
  exact integral_add hi₁ hi₂

theorem triL2Inner_smul_left (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triL2Inner T (fun x ↦ c * f x) g = c * triL2Inner T f g := by
  simp only [triL2Inner_def, mul_assoc, integral_const_mul]

/-- Strict positivity of `triL2Inner T p p` for any nonzero polynomial `p ∈ P_k(K)`. -/
theorem triL2Inner_self_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) (hp0 : p ≠ 0) :
    0 < triL2Inner T p p := by
  refine lt_of_le_of_ne (triL2Inner_self_nonneg T p) (Ne.symm fun heq ↦ hp0 ?_)
  have hcont := FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule hp
  have hint : IntegrableOn (fun x ↦ p x * p x) T.closedInterior volume :=
    (hcont.mul hcont).continuousOn.integrableOn_compact (isCompact_closedInterior T)
  have hzero_int : ∀ x ∈ interior T.closedInterior, p x = 0 := by
    intro x hx
    by_contra hpx
    have hpos : 0 < p x * p x := mul_self_pos.mpr hpx
    let U := interior T.closedInterior ∩ {y | (p x * p x) / 2 < p y * p y}
    have hopen : IsOpen U :=
      isOpen_interior.inter (isOpen_lt continuous_const (hcont.mul hcont))
    have hsub : U ⊆ T.closedInterior := Set.inter_subset_left.trans interior_subset
    have hvol_lt : volume U ≠ ⊤ :=
      ((measure_mono hsub).trans_lt (isCompact_closedInterior T).measure_lt_top).ne
    have hreal_pos : 0 < volume.real U :=
      ENNReal.toReal_pos (hopen.measure_pos volume ⟨x, hx, half_lt_self hpos⟩).ne' hvol_lt
    have hle1 : ((p x * p x) / 2) * volume.real U ≤ ∫ y in U, p y * p y := by
      have hconst : ((p x * p x) / 2) * volume.real U = ∫ _ in U, (p x * p x) / 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const hvol_lt) (hint.mono_set hsub)
        hopen.measurableSet fun y hy ↦ hy.2.le
    have hle2 : ∫ y in U, p y * p y ≤ triL2Inner T p p :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ mul_self_nonneg _)
        hsub.eventuallySubset
    linarith [mul_pos (half_pos hpos) hreal_pos]
  have hInt : (interior (interior T.closedInterior)).Nonempty := by
    rw [interior_interior]; exact interior_closedInterior_nonempty T
  exact _root_.FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hInt hp hzero_int

/-- Dimension `N_b = dim P_k(ℝ²) = (k + 2).choose k` of the scalar degree-`k` polynomial space. -/
noncomputable def polyBasisDim (k : ℕ) : ℕ :=
  Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k)

theorem polyBasisDim_def (k : ℕ) :
    polyBasisDim k = Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :=
  rfl

theorem polyBasisDim_pos (k : ℕ) : 0 < polyBasisDim k := by
  rw [polyBasisDim_def, Module.finrank_polyFunSubmodule]
  exact Nat.choose_pos (Nat.le_add_left k _)

/-- Explicit dimension formula `dim P_k(ℝ²) = (k + 1)(k + 2) / 2`. -/
theorem polyBasisDim_eq (k : ℕ) : polyBasisDim k = (k + 1) * (k + 2) / 2 := by
  rw [polyBasisDim_def, Module.finrank_polyFunSubmodule, finrank_euclideanSpace_fin,
    Nat.add_comm 2 k]
  have hchoose : (k + 2).choose k = (k + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : k ≤ k + 2)]
    simp
  rw [hchoose, Nat.choose_two_right, Nat.mul_comm]
  simp

end DGSpaceAndIntegrals

end Papers.arxiv_2104_09767

end

/-! ### 2. `L²(K)`-Orthonormal Polynomial Basis Construction -/

public section

namespace Papers.arxiv_2104_09767

open MeasureTheory PaperLib Set
open scoped InnerProductSpace

section OrthonormalBasisAPI

private def TriPoly (_T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Type :=
  Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k

@[instance_reducible]
private noncomputable instance instTriPolyAddCommGroup
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    AddCommGroup (TriPoly T k) :=
  inferInstanceAs (AddCommGroup (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k))

@[instance_reducible]
private noncomputable instance instTriPolyModule
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Module ℝ (TriPoly T k) :=
  inferInstanceAs (Module ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k))

@[instance_reducible]
private noncomputable def triInnerCore (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    InnerProductSpace.Core ℝ (TriPoly T k) where
  inner p q := triL2Inner T p.1 q.1
  conj_inner_symm p q := by simp [triL2Inner_comm]
  re_inner_nonneg p := triL2Inner_self_nonneg T p.1
  definite p hp := by
    have h0 : p.1 = 0 := by
      by_contra hne
      exact (triL2Inner_self_pos T p.2 hne).ne' hp
    exact Subtype.ext h0
  add_left p q r :=
    triL2Inner_add_left T (FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule p.2)
      (FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule q.2)
      (FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule r.2)
  smul_left p q r := triL2Inner_smul_left T r p.1 q.1

@[instance_reducible]
private noncomputable instance instTriPolyNormedAddCommGroup
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    NormedAddCommGroup (TriPoly T k) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TriPoly T k) _ _ _ (triInnerCore T k)

@[instance_reducible]
private noncomputable instance instTriPolyInnerProductSpace
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    InnerProductSpace ℝ (TriPoly T k) :=
  @InnerProductSpace.ofCore ℝ (TriPoly T k) _ _ _ (triInnerCore T k).toCore

private noncomputable def triOrthonormalBasisRaw
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    OrthonormalBasis (Fin (polyBasisDim k)) ℝ (TriPoly T k) :=
  let _ : FiniteDimensional ℝ (TriPoly T k) :=
    inferInstanceAs (FiniteDimensional ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k))
  stdOrthonormalBasis ℝ (TriPoly T k)

private lemma triPoly_inner_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (p q : TriPoly T k) : ⟪p, q⟫_ℝ = triL2Inner T p.1 q.1 := rfl

private lemma triPoly_smul_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (c : ℝ) (p : TriPoly T k) (x : EuclideanSpace ℝ (Fin 2)) :
    (c • p).1 x = c * p.1 x := rfl

/-- `L²(K)`-orthonormal polynomial basis `{φ_j}_{j=1}^{N_b}` of `P_k(K)` on triangle `T`. -/
noncomputable def orthonormalPolyBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (i : Fin (polyBasisDim k)) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (triOrthonormalBasisRaw T k i).1

theorem orthonormalPolyBasis_mem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (i : Fin (polyBasisDim k)) :
    orthonormalPolyBasis T k i ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k :=
  (triOrthonormalBasisRaw T k i).2

/-- Orthonormality `∫_K φ_i(x,y) φ_j(x,y) dx dy = δ_{ij}` of `orthonormalPolyBasis T k`. -/
theorem orthonormalPolyBasis_inner (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (i j : Fin (polyBasisDim k)) :
    triL2Inner T (orthonormalPolyBasis T k i) (orthonormalPolyBasis T k j) =
      if i = j then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (triOrthonormalBasisRaw T k).orthonormal i j
  rwa [triPoly_inner_eq] at horth

/-- Exact modal expansion `p = ∑ i, ⟨p, φ_i⟩_{L²(K)} φ_i` for every `p ∈ P_k(K)`. -/
theorem orthonormalPolyBasis_repr (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k)
    (x : EuclideanSpace ℝ (Fin 2)) :
    p x = ∑ i : Fin (polyBasisDim k),
      triL2Inner T p (orthonormalPolyBasis T k i) * orthonormalPolyBasis T k i x := by
  let pv : TriPoly T k := ⟨p, hp⟩
  have hsum := (triOrthonormalBasisRaw T k).sum_repr' pv
  have hval := congrArg (fun q : TriPoly T k ↦ q.1 x) hsum
  have hcoe : ∀ (s : Finset (Fin (polyBasisDim k))) (f : Fin (polyBasisDim k) → TriPoly T k),
      (∑ i ∈ s, f i).1 x = ∑ i ∈ s, (f i).1 x := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg₂ (· + ·) rfl ih
  rw [hcoe] at hval
  refine hval.symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [triPoly_smul_apply, triPoly_inner_eq, orthonormalPolyBasis, triL2Inner_comm]

/-- Time-derivative projection identity: if `u_h(x,y,t)|_K = ∑_i c_i(t) φ_i(x,y)` with
differentiable modal coefficients `c_i`, then `∫_K (u_h)_t φ_j dx dy = c'_j(t)`. -/
theorem integral_timeDeriv_orthonormalPolyBasis
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {c : ℝ → Fin (polyBasisDim k) → ℝ} {c' : Fin (polyBasisDim k) → ℝ} {t : ℝ}
    (hexp : ∀ s, ∀ x ∈ T.closedInterior,
      u s x = ∑ i : Fin (polyBasisDim k), c s i * orthonormalPolyBasis T k i x)
    (hc : ∀ i : Fin (polyBasisDim k), HasDerivAt (fun s ↦ c s i) (c' i) t)
    (j : Fin (polyBasisDim k)) :
    triL2Inner T (fun x ↦ deriv (fun s ↦ u s x) t) (orthonormalPolyBasis T k j) = c' j := by
  have hderiv : ∀ x ∈ T.closedInterior, deriv (fun s ↦ u s x) t =
      ∑ i : Fin (polyBasisDim k), c' i * orthonormalPolyBasis T k i x := by
    intro x hx
    have hfun : (fun s ↦ u s x) =
        fun s ↦ ∑ i : Fin (polyBasisDim k), c s i * orthonormalPolyBasis T k i x :=
      funext fun s ↦ hexp s x hx
    rw [hfun]
    have hd : HasDerivAt
        (fun s ↦ ∑ i : Fin (polyBasisDim k), c s i * orthonormalPolyBasis T k i x)
        (∑ i : Fin (polyBasisDim k), c' i * orthonormalPolyBasis T k i x) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hc i).mul_const (orthonormalPolyBasis T k i x)
    exact hd.deriv
  have hcongr : triL2Inner T (fun x ↦ deriv (fun s ↦ u s x) t) (orthonormalPolyBasis T k j) =
      triL2Inner T (fun x ↦ ∑ i : Fin (polyBasisDim k), c' i * orthonormalPolyBasis T k i x)
        (orthonormalPolyBasis T k j) := by
    rw [triL2Inner_def, triL2Inner_def]
    exact setIntegral_congr_fun (isCompact_closedInterior T).measurableSet fun x hx ↦ by
      rw [hderiv x hx]
  rw [hcongr]
  have hcont_j := FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule
    (orthonormalPolyBasis_mem T k j)
  have hsum_int : ∀ s : Finset (Fin (polyBasisDim k)),
      triL2Inner T (fun x ↦ ∑ i ∈ s, c' i * orthonormalPolyBasis T k i x)
        (orthonormalPolyBasis T k j) =
        ∑ i ∈ s, c' i * triL2Inner T (orthonormalPolyBasis T k i) (orthonormalPolyBasis T k j) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [triL2Inner_def]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_cont : Continuous (fun x ↦ c' a * orthonormalPolyBasis T k a x) :=
        continuous_const.mul (FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule
          (orthonormalPolyBasis_mem T k a))
      have hs_mem : (fun x ↦ ∑ i ∈ s, c' i * orthonormalPolyBasis T k i x) ∈
          Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k := by
        have hsub_mem : (∑ i ∈ s, c' i • orthonormalPolyBasis T k i) ∈
            Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k :=
          Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ (c' i) (orthonormalPolyBasis_mem T k i)
        have hfun_eq : (fun x ↦ ∑ i ∈ s, c' i * orthonormalPolyBasis T k i x) =
            ∑ i ∈ s, c' i • orthonormalPolyBasis T k i := by
          ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rwa [hfun_eq]
      have hs_cont : Continuous (fun x ↦ ∑ i ∈ s, c' i * orthonormalPolyBasis T k i x) :=
        FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule hs_mem
      rw [triL2Inner_add_left T ha_cont hs_cont hcont_j, triL2Inner_smul_left, ih]
  rw [hsum_int Finset.univ]
  simp [orthonormalPolyBasis_inner]

end OrthonormalBasisAPI

end Papers.arxiv_2104_09767
