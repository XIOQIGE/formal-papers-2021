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

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar Triangular Geometry, Inscribed Circle Diameter, and Shape-Regular Triangulations

Formalization of the planar triangle geometry, inscribed circle diameter `h_K`, outward unit edge
normals, average edge diameter `h_e`, and shape-regular conforming triangulations from Sections
2.1 and 2.2 of Mustafa E. Danis and Jue Yan, *A new direct discontinuous Galerkin method with
interface correction for two-dimensional compressible Navier-Stokes equations*
(`arXiv:2104.09767v1`).

## Main declarations

- **Planar triangle geometry & shape-regular meshes**: `triangleSignedDet`, `triangleArea`,
  `triangleArea_pos`, `edgeStart`, `edgeEnd`, `edgeVector`, `edgeLength`, `edgeLength_pos`,
  `trianglePerimeter`, `trianglePerimeter_pos`, `inscribedDiameter`, `inscribedDiameter_pos`,
  `triangleIncenter`, `isCompact_closedInterior`, `closedBall_triangleIncenter_subset`,
  `interior_closedInterior_nonempty`, `triangleEdgeNormal`, `norm_triangleEdgeNormal`,
  `inner_triangleEdgeNormal_edgeVector`, `inner_triangleEdgeNormal_opp_neg`, `avgEdgeDiameter`,
  `IsShapeRegularTriangulation`.
- **Non-vacuity witnesses**: `witnessTriLower`, `witnessTriUpper`,
  `witnessUnitSquareTriangulation`, `witnessUnitSquare_shared_diagonal`,
  `witnessTriLower_isShapeRegular`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex`:
  - Section 2.1 (``, lines 117–148): `inscribedDiameter`, `avgEdgeDiameter`,
    `IsShapeRegularTriangulation`.
  - Section 2.2 (lines 270–285): `triangleEdgeNormal`.

## Formalization Notes

None for triangular mesh geometry.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open PaperLib Set
open scoped InnerProductSpace Matrix

/-! ### 1. Planar Triangle Geometry, Inscribed Circle Diameter, and Outward Normals -/

section TriangleGeometry

private def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma abs_det2_le_mul_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    |det2 u v| ≤ ‖u‖ * ‖v‖ := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
  have hw_norm : ‖w‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg w) (norm_nonneg u), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [w, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hinner : ⟪w, v⟫_ℝ = det2 u v := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [w, RCLike.inner_apply, conj_trivial, det2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [← hinner, ← hw_norm]
  exact abs_real_inner_le_norm w v

private lemma det2_ne_zero_of_independent {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hind : AffineIndependent ℝ ![v₀, v₁, v₂]) :
    det2 (v₁ - v₀) (v₂ - v₀) ≠ 0 := by
  intro hdet
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![v₀, v₁, v₂] 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))] at hind
  have hneq : v₁ - v₀ ≠ 0 :=
    sub_ne_zero.mpr (by
      intro heq
      have hg : ∑ j : Fin 2, (![(1 : ℝ), 0] j) •
          (((fun i : {x : Fin 3 // x ≠ 0} ↦ ![v₀, v₁, v₂] i -ᵥ v₀) ∘
            finSuccAboveEquiv (0 : Fin 3)) j) = 0 := by
        simp [Fin.sum_univ_two, finSuccAboveEquiv_apply, vsub_eq_sub, heq]
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hind ![1, 0] hg 0))
  have hdet' : (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) = (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0) := by
    simp only [det2, PiLp.sub_apply] at hdet; linarith
  by_cases h0 : v₁ 0 - v₀ 0 = 0
  · have h1 : v₁ 1 - v₀ 1 ≠ 0 := fun h1 ↦ hneq (by
      ext i; fin_cases i <;> simp [PiLp.sub_apply, h0, h1])
    have h0' : v₂ 0 - v₀ 0 = 0 := by
      rcases mul_eq_zero.mp (by rw [h0, zero_mul] at hdet'; exact hdet'.symm) with h1' | h2'
      · exact (h1 h1').elim
      · exact h2'
    let g : Fin 2 → ℝ := ![-(v₂ 1 - v₀ 1), v₁ 1 - v₀ 1]
    have hg : ∑ j : Fin 2, g j •
        (((fun i : {x : Fin 3 // x ≠ 0} ↦ ![v₀, v₁, v₂] i -ᵥ v₀) ∘
          finSuccAboveEquiv (0 : Fin 3)) j) = 0 := by
      ext k
      rw [Fin.sum_univ_two]
      simp only [g, Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
        vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
      fin_cases k
      · simp [Fin.zero_eta, h0, h0']
      · simp only [Fin.mk_one]; ring
    exact h1 (Fintype.linearIndependent_iff.mp hind g hg 1)
  · let g : Fin 2 → ℝ := ![-(v₂ 0 - v₀ 0), v₁ 0 - v₀ 0]
    have hg : ∑ j : Fin 2, g j •
        (((fun i : {x : Fin 3 // x ≠ 0} ↦ ![v₀, v₁, v₂] i -ᵥ v₀) ∘
          finSuccAboveEquiv (0 : Fin 3)) j) = 0 := by
      ext k
      rw [Fin.sum_univ_two]
      simp only [g, Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
        vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
      fin_cases k
      · simp only [Fin.zero_eta]; ring
      · simp only [Fin.mk_one]; linarith
    exact h0 (Fintype.linearIndependent_iff.mp hind g hg 1)

/-- Twice the signed area `(v₁ - v₀) × (v₂ - v₀)` of a planar triangle `T`. -/
def triangleSignedDet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
    (T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1)

theorem triangleSignedDet_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleSignedDet T =
      (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
        (T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1) := rfl

/-- The signed determinant of any nondegenerate affine planar triangle is nonzero. -/
theorem triangleSignedDet_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleSignedDet T ≠ 0 := by
  have hind : AffineIndependent ℝ ![T.points 0, T.points 1, T.points 2] := by
    have heq : ![T.points 0, T.points 1, T.points 2] = T.points := by
      ext i k; fin_cases i <;> rfl
    rw [heq]; exact T.independent
  intro heq
  apply det2_ne_zero_of_independent hind
  rw [det2, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
  rw [triangleSignedDet_def] at heq
  change (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
    (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0) = 0
  linarith

/-- Unsigned area `|triangleSignedDet T| / 2` of a planar triangle `T`. -/
noncomputable def triangleArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  |triangleSignedDet T| / 2

theorem triangleArea_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleArea T = |triangleSignedDet T| / 2 := rfl

/-- Every affine planar triangle has strictly positive area. -/
theorem triangleArea_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < triangleArea T :=
  div_pos (abs_pos.mpr (triangleSignedDet_ne_zero T)) zero_lt_two

/-- Start vertex `T.points (e + 1)` of the edge opposite vertex `e : Fin 3`. -/
def edgeStart (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := T.points (e + 1)

/-- End vertex `T.points (e + 2)` of the edge opposite vertex `e : Fin 3`. -/
def edgeEnd (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := T.points (e + 2)

/-- Directed edge vector `edgeEnd T e - edgeStart T e` opposite vertex `e`. -/
def edgeVector (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := edgeEnd T e - edgeStart T e

theorem edgeVector_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    edgeVector T e = edgeEnd T e - edgeStart T e := rfl

theorem edgeVector_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    edgeVector T e ≠ 0 :=
  sub_ne_zero.mpr <| T.independent.injective.ne <| by fin_cases e <;> decide

/-- Length `‖edgeVector T e‖` of the edge opposite vertex `e`. -/
noncomputable def edgeLength (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) : ℝ :=
  ‖edgeVector T e‖

theorem edgeLength_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    edgeLength T e = ‖edgeVector T e‖ := rfl

theorem edgeLength_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    0 < edgeLength T e :=
  norm_pos_iff.mpr (edgeVector_ne_zero T e)

/-- Perimeter `∑ e, edgeLength T e` of a planar triangle `T`. -/
noncomputable def trianglePerimeter (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∑ e : Fin 3, edgeLength T e

theorem trianglePerimeter_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    trianglePerimeter T = ∑ e : Fin 3, edgeLength T e := rfl

theorem trianglePerimeter_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < trianglePerimeter T :=
  Finset.sum_pos (fun e _ ↦ edgeLength_pos T e) Finset.univ_nonempty

/-- Diameter `h_K = 4 * Area(K) / Perimeter(K)` of the circle inscribed in `K`. -/
noncomputable def inscribedDiameter (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  4 * triangleArea T / trianglePerimeter T

theorem inscribedDiameter_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    inscribedDiameter T = 4 * triangleArea T / trianglePerimeter T := rfl

/-- The inscribed circle diameter `h_K` is strictly positive on every affine triangle. -/
theorem inscribedDiameter_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < inscribedDiameter T :=
  div_pos (mul_pos (by norm_num) (triangleArea_pos T)) (trianglePerimeter_pos T)

/-- Incenter `∑ e, (edgeLength T e / trianglePerimeter T) • T.points e` of triangle `T`. -/
noncomputable def triangleIncenter (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ e : Fin 3, (edgeLength T e / trianglePerimeter T) • T.points e

private noncomputable def baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  det2 (x - edgeStart T e) (edgeVector T e) / (-triangleSignedDet T)

private lemma det2_opp_edgeVector (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    det2 (T.points e - edgeStart T e) (edgeVector T e) = -triangleSignedDet T := by
  simp only [det2, edgeVector, edgeStart, edgeEnd, triangleSignedDet, PiLp.sub_apply]
  fin_cases e
  · change (T.points 0 0 - T.points 1 0) * (T.points 2 1 - T.points 1 1) -
      (T.points 0 1 - T.points 1 1) * (T.points 2 0 - T.points 1 0) = _
    ring
  · change (T.points 1 0 - T.points 2 0) * (T.points 0 1 - T.points 2 1) -
      (T.points 1 1 - T.points 2 1) * (T.points 0 0 - T.points 2 0) = _
    ring
  · change (T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1) -
      (T.points 2 1 - T.points 0 1) * (T.points 1 0 - T.points 0 0) = _
    ring

private lemma baryCoord_vertex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e e' : Fin 3) :
    baryCoord T e (T.points e') = if e = e' then 1 else 0 := by
  rw [baryCoord]
  have hdet : -triangleSignedDet T ≠ 0 := neg_ne_zero.mpr (triangleSignedDet_ne_zero T)
  have hdiag : ∀ i : Fin 3,
      det2 (T.points i - edgeStart T i) (edgeVector T i) / (-triangleSignedDet T) = 1 := fun i ↦ by
    rw [det2_opp_edgeVector T i, div_self hdet]
  have hself0 : ∀ u v : EuclideanSpace ℝ (Fin 2), det2 (v - u) (v - u) = 0 := fun u v ↦ by
    simp only [det2, PiLp.sub_apply]; ring
  have h01 : edgeStart T 0 = T.points 1 := rfl
  have h02 : edgeVector T 0 = T.points 2 - T.points 1 := rfl
  have h10 : edgeStart T 1 = T.points 2 := by
    simp only [edgeStart]; rfl
  have h11 : edgeVector T 1 = T.points 0 - T.points 2 := by
    simp only [edgeVector, edgeEnd, edgeStart]; rfl
  have h20 : edgeStart T 2 = T.points 0 := by
    simp only [edgeStart]; rfl
  have h22 : edgeVector T 2 = T.points 1 - T.points 0 := by
    simp only [edgeVector, edgeEnd, edgeStart]; rfl
  fin_cases e <;> fin_cases e'
  · simpa using hdiag 0
  · simp [h01, det2]
  · simp [h01, h02, hself0]
  · simp [h10, h11, hself0]
  · simpa using hdiag 1
  · simp [h10, det2]
  · simp [h20, det2]
  · simp [h20, h22, hself0]
  · simpa using hdiag 2

private lemma sum_baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ∑ e : Fin 3, baryCoord T e x = 1 := by
  have hdet : -triangleSignedDet T ≠ 0 := neg_ne_zero.mpr (triangleSignedDet_ne_zero T)
  rw [Fin.sum_univ_three]
  simp only [baryCoord, ← add_div]
  rw [div_eq_one_iff_eq hdet]
  have h01 : edgeStart T 0 = T.points 1 := rfl
  have h02 : edgeVector T 0 = T.points 2 - T.points 1 := rfl
  have h10 : edgeStart T 1 = T.points 2 := by simp only [edgeStart]; rfl
  have h11 : edgeVector T 1 = T.points 0 - T.points 2 := by
    simp only [edgeVector, edgeEnd, edgeStart]; rfl
  have h20 : edgeStart T 2 = T.points 0 := by simp only [edgeStart]; rfl
  have h22 : edgeVector T 2 = T.points 1 - T.points 0 := by
    simp only [edgeVector, edgeEnd, edgeStart]; rfl
  rw [h01, h02, h10, h11, h20, h22]
  simp only [det2, triangleSignedDet, PiLp.sub_apply]
  ring

private lemma sum_baryCoord_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ e : Fin 3, baryCoord T e x • T.points e = x := by
  have hdet : -triangleSignedDet T ≠ 0 := neg_ne_zero.mpr (triangleSignedDet_ne_zero T)
  have h01 : edgeStart T 0 = T.points 1 := rfl
  have h02 : edgeVector T 0 = T.points 2 - T.points 1 := rfl
  have h10 : edgeStart T 1 = T.points 2 := by simp only [edgeStart]; rfl
  have h11 : edgeVector T 1 = T.points 0 - T.points 2 := by
    simp only [edgeVector, edgeEnd, edgeStart]; rfl
  have h20 : edgeStart T 2 = T.points 0 := by simp only [edgeStart]; rfl
  have h22 : edgeVector T 2 = T.points 1 - T.points 0 := by
    simp only [edgeVector, edgeEnd, edgeStart]; rfl
  ext k
  rw [Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, baryCoord, div_mul_eq_mul_div,
    ← add_div, div_eq_iff hdet]
  rw [h01, h02, h10, h11, h20, h22]
  fin_cases k
  · simp only [Fin.zero_eta, det2, triangleSignedDet, PiLp.sub_apply]
    ring
  · simp only [Fin.mk_one, det2, triangleSignedDet, PiLp.sub_apply]
    ring

private lemma baryCoord_sub (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) (x y : EuclideanSpace ℝ (Fin 2)) :
    baryCoord T e x - baryCoord T e y =
      det2 (x - y) (edgeVector T e) / (-triangleSignedDet T) := by
  simp only [baryCoord, ← sub_div]
  congr 1
  simp only [det2, PiLp.sub_apply]
  ring

private lemma baryCoord_triangleIncenter (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) :
    baryCoord T e (triangleIncenter T) = edgeLength T e / trianglePerimeter T := by
  have hsum : ∑ i : Fin 3, edgeLength T i / trianglePerimeter T = 1 := by
    rw [← Finset.sum_div, ← trianglePerimeter_def, div_self (trianglePerimeter_pos T).ne']
  have hlin : ∀ (w : Fin 3 → ℝ), (∑ i : Fin 3, w i = 1) →
      baryCoord T e (∑ i : Fin 3, w i • T.points i) = w e := by
    intro w hw
    have hsub : (∑ i : Fin 3, w i • T.points i) - edgeStart T e =
        ∑ i : Fin 3, w i • (T.points i - edgeStart T e) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    have hcoeff : det2 (∑ i : Fin 3, w i • (T.points i - edgeStart T e)) (edgeVector T e) /
          (-triangleSignedDet T) =
        w 0 * baryCoord T e (T.points 0) + w 1 * baryCoord T e (T.points 1) +
          w 2 * baryCoord T e (T.points 2) := by
      simp only [baryCoord, det2, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      ring
    rw [baryCoord, hsub, hcoeff]
    simp only [baryCoord_vertex]
    fin_cases e <;> simp
  exact hlin _ hsum

/-- The closed interior `T.closedInterior` of any affine planar triangle is compact. -/
theorem isCompact_closedInterior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : IsCompact T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior]
  exact (Set.finite_range T.points).isCompact_convexHull ℝ

/-- The closed Euclidean ball centered at `triangleIncenter T` of radius `inscribedDiameter T / 2`
is contained inside `T.closedInterior`. -/
theorem closedBall_triangleIncenter_subset (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Metric.closedBall (triangleIncenter T) (inscribedDiameter T / 2) ⊆ T.closedInterior := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have harea : |(-triangleSignedDet T)| = 2 * triangleArea T := by
    rw [abs_neg, triangleArea_def]; ring
  have h2A_pos : 0 < 2 * triangleArea T := mul_pos two_pos (triangleArea_pos T)
  have hnonneg : ∀ e : Fin 3, 0 ≤ baryCoord T e x := fun e ↦ by
    have hdiff : |baryCoord T e x - edgeLength T e / trianglePerimeter T| ≤
        edgeLength T e / trianglePerimeter T := by
      have hsub_eq : |baryCoord T e x - edgeLength T e / trianglePerimeter T| =
          |det2 (x - triangleIncenter T) (edgeVector T e)| / (2 * triangleArea T) := by
        rw [← baryCoord_triangleIncenter T e, baryCoord_sub, abs_div, harea]
      rw [hsub_eq]
      calc
        |det2 (x - triangleIncenter T) (edgeVector T e)| / (2 * triangleArea T)
            ≤ (‖x - triangleIncenter T‖ * edgeLength T e) / (2 * triangleArea T) :=
              div_le_div_of_nonneg_right (abs_det2_le_mul_norm _ _) h2A_pos.le
        _ ≤ ((inscribedDiameter T / 2) * edgeLength T e) / (2 * triangleArea T) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hx (edgeLength_pos T e).le) h2A_pos.le
        _ = edgeLength T e / trianglePerimeter T := by
              rw [inscribedDiameter_def]
              have hA := (triangleArea_pos T).ne'
              have hP := (trianglePerimeter_pos T).ne'
              field_simp
              ring
    linarith [(abs_sub_le_iff.mp hdiff).2]
  rw [← T.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, fun e ↦ baryCoord T e x, fun e _ ↦ hnonneg e, sum_baryCoord T x, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_baryCoord T x)]
  exact sum_baryCoord_smul T x

/-- Every affine planar triangle has a nonempty interior containing `triangleIncenter`. -/
theorem interior_closedInterior_nonempty (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (interior T.closedInterior).Nonempty :=
  ⟨triangleIncenter T, interior_maximal
    (Metric.ball_subset_closedBall.trans (closedBall_triangleIncenter_subset T))
    Metric.isOpen_ball (Metric.mem_ball_self (half_pos (inscribedDiameter_pos T)))⟩

/-- Outward unit normal vector on the edge opposite vertex `e : Fin 3` of planar triangle `T`. -/
noncomputable def triangleEdgeNormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  let v := edgeVector T e
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
  let s : ℝ := if 0 < ⟪w, T.points e - edgeStart T e⟫_ℝ then -1 else 1
  (s / edgeLength T e) • w

theorem triangleEdgeNormal_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    triangleEdgeNormal T e =
      let v := edgeVector T e
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
      let s : ℝ := if 0 < ⟪w, T.points e - edgeStart T e⟫_ℝ then -1 else 1
      (s / edgeLength T e) • w := rfl

/-- Every `triangleEdgeNormal T e` has Euclidean norm `1`. -/
theorem norm_triangleEdgeNormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    ‖triangleEdgeNormal T e‖ = 1 := by
  rw [triangleEdgeNormal_def]
  set v := edgeVector T e
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
  set s : ℝ := if 0 < ⟪w, T.points e - edgeStart T e⟫_ℝ then -1 else 1
  have hw : ‖w‖ = edgeLength T e := by
    rw [← sq_eq_sq₀ (norm_nonneg w) (edgeLength_pos T e).le, edgeLength_def,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [w, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  rw [norm_smul, hw, Real.norm_eq_abs, abs_div, abs_of_pos (edgeLength_pos T e), hs,
    div_mul_cancel₀ _ (edgeLength_pos T e).ne']

/-- Every `triangleEdgeNormal T e` is orthogonal to `edgeVector T e`. -/
theorem inner_triangleEdgeNormal_edgeVector
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    ⟪triangleEdgeNormal T e, edgeVector T e⟫_ℝ = 0 := by
  rw [triangleEdgeNormal_def]
  simp only [real_inner_smul_left]
  have horth : ⟪(WithLp.toLp 2 ![-(edgeVector T e 1), edgeVector T e 0] :
      EuclideanSpace ℝ (Fin 2)), edgeVector T e⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [horth, mul_zero]

/-- `triangleEdgeNormal T e` points strictly outward relative to the opposite vertex
`T.points e`. -/
theorem inner_triangleEdgeNormal_opp_neg
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3) :
    ⟪triangleEdgeNormal T e, T.points e - edgeStart T e⟫_ℝ < 0 := by
  rw [triangleEdgeNormal_def]
  set v := edgeVector T e
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
  have hne : ⟪w, T.points e - edgeStart T e⟫_ℝ ≠ 0 := by
    have hdet : ⟪w, T.points e - edgeStart T e⟫_ℝ = -det2 (T.points e - edgeStart T e) v := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [w, RCLike.inner_apply, conj_trivial, det2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hdet, det2_opp_edgeVector T e, neg_neg]
    exact triangleSignedDet_ne_zero T
  have hL : 0 < edgeLength T e := edgeLength_pos T e
  rw [real_inner_smul_left]
  split_ifs with hpos
  · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hL) hpos
  · have hlt : ⟪w, T.points e - edgeStart T e⟫_ℝ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    exact mul_neg_of_pos_of_neg (div_pos zero_lt_one hL) hlt

/-- Average cell diameter `h_e = (h_K + h_K') / 2` across an edge. -/
noncomputable def avgEdgeDiameter (hK hK' : ℝ) : ℝ := (hK + hK') / 2

theorem avgEdgeDiameter_def (hK hK' : ℝ) : avgEdgeDiameter hK hK' = (hK + hK') / 2 := rfl

@[simp, grind =]
theorem avgEdgeDiameter_self (hK : ℝ) : avgEdgeDiameter hK hK = hK := by
  rw [avgEdgeDiameter_def]; ring

theorem avgEdgeDiameter_pos {hK hK' : ℝ} (h1 : 0 < hK) (h2 : 0 < hK') :
    0 < avgEdgeDiameter hK hK' := by
  rw [avgEdgeDiameter_def]; positivity

/-- Shape-regular conforming triangulation `T_h` of `Ω ⊂ ℝ²` with aspect-ratio bound
`diam K ≤ σ * h_K` for every triangle `K ∈ T_h`. -/
def IsShapeRegularTriangulation (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) (σ : ℝ) : Prop :=
  0 < σ ∧ FiniteElement.TaylorHood.IsConformingTriangulation2D Ω mesh ∧
    ∀ T ∈ mesh, Metric.diam T.closedInterior ≤ σ * inscribedDiameter T

theorem isShapeRegularTriangulation_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) (σ : ℝ) :
    IsShapeRegularTriangulation Ω mesh σ =
      (0 < σ ∧ FiniteElement.TaylorHood.IsConformingTriangulation2D Ω mesh ∧
        ∀ T ∈ mesh, Metric.diam T.closedInterior ≤ σ * inscribedDiameter T) := rfl

end TriangleGeometry

end Papers.arxiv_2104_09767

end

/-! ### 2. Concrete Non-Vacuity Witnesses -/

public section

namespace Papers.arxiv_2104_09767

open scoped InnerProductSpace

section NonVacuityWitnesses

private lemma affineIndependent_tri_of_det {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₂ 0 - v₀ 0) * (v₁ 1 - v₀ 1) ≠ 0) :
    AffineIndependent ℝ ![v₀, v₁, v₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![v₀, v₁, v₂] 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 : g 0 * (v₁ 0 - v₀ 0) + g 1 * (v₂ 0 - v₀ 0) = 0 := by
    have hz := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
    simpa [Fin.sum_univ_two, finSuccAboveEquiv_apply, vsub_eq_sub] using hz
  have h1 : g 0 * (v₁ 1 - v₀ 1) + g 1 * (v₂ 1 - v₀ 1) = 0 := by
    have hz := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
    simpa [Fin.sum_univ_two, finSuccAboveEquiv_apply, vsub_eq_sub] using hz
  have hg0 : g 0 * ((v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₂ 0 - v₀ 0) * (v₁ 1 - v₀ 1)) = 0 := by
    linear_combination (v₂ 1 - v₀ 1) * h0 - (v₂ 0 - v₀ 0) * h1
  have hg1 : g 1 * ((v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₂ 0 - v₀ 0) * (v₁ 1 - v₀ 1)) = 0 := by
    linear_combination (v₁ 0 - v₀ 0) * h1 - (v₁ 1 - v₀ 1) * h0
  fin_cases j
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

/-- Lower right triangle `[(0,0), (1,0), (1,1)]` partitioning the unit square `[0, 1]^2`. -/
noncomputable def witnessTriLower : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  independent := affineIndependent_tri_of_det (by norm_num)

/-- Upper left triangle `[(0,0), (1,1), (0,1)]` partitioning the unit square `[0, 1]^2`. -/
noncomputable def witnessTriUpper : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]
  independent := affineIndependent_tri_of_det (by norm_num)

/-- Unit-square two-triangle mesh `{witnessTriLower, witnessTriUpper}`. -/
noncomputable def witnessUnitSquareTriangulation :
    Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical exact ({witnessTriLower, witnessTriUpper} : Finset _)

/-- Shared diagonal edge `(0,0)–(1,1)` has reversed endpoints and opposite outward unit normals
between `witnessTriLower` (`e = 1`) and `witnessTriUpper` (`e = 2`). -/
theorem witnessUnitSquare_shared_diagonal :
    edgeStart witnessTriLower 1 = edgeEnd witnessTriUpper 2 ∧
      edgeEnd witnessTriLower 1 = edgeStart witnessTriUpper 2 ∧
      triangleEdgeNormal witnessTriUpper 2 = -triangleEdgeNormal witnessTriLower 1 := by
  have hs : edgeStart witnessTriLower 1 = edgeEnd witnessTriUpper 2 := by
    ext i; fin_cases i <;> rfl
  have he : edgeEnd witnessTriLower 1 = edgeStart witnessTriUpper 2 := by
    ext i; fin_cases i <;> rfl
  refine ⟨hs, he, ?_⟩
  have hL1 : edgeLength witnessTriLower 1 = Real.sqrt 2 := by
    rw [edgeLength_def, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [edgeVector, edgeStart, edgeEnd, witnessTriLower]
    norm_num
  have hL2 : edgeLength witnessTriUpper 2 = Real.sqrt 2 := by
    rw [edgeLength_def, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [edgeVector, edgeStart, edgeEnd, witnessTriUpper]
    norm_num
  rw [triangleEdgeNormal_def, triangleEdgeNormal_def, hL1, hL2]
  have h1 : ⟪(WithLp.toLp 2 ![-(edgeVector witnessTriLower 1 1),
      edgeVector witnessTriLower 1 0] : EuclideanSpace ℝ (Fin 2)),
      witnessTriLower.points 1 - edgeStart witnessTriLower 1⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [edgeVector, edgeStart, edgeEnd, witnessTriLower]
  have h2 : ⟪(WithLp.toLp 2 ![-(edgeVector witnessTriUpper 2 1),
      edgeVector witnessTriUpper 2 0] : EuclideanSpace ℝ (Fin 2)),
      witnessTriUpper.points 2 - edgeStart witnessTriUpper 2⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [edgeVector, edgeStart, edgeEnd, witnessTriUpper]
  simp only [h1, h2, zero_lt_one, ↓reduceIte]
  ext i
  fin_cases i <;> simp [edgeVector, edgeStart, edgeEnd, witnessTriLower, witnessTriUpper]

/-- `{witnessTriLower}` is a shape-regular conforming triangulation of
`witnessTriLower.closedInterior` with aspect-ratio constant `σ = 4`. -/
theorem witnessTriLower_isShapeRegular :
    IsShapeRegularTriangulation witnessTriLower.closedInterior {witnessTriLower} 4 := by
  have hsing : ∀ T₁ ∈ ({witnessTriLower} : Finset _), ∀ T₂ ∈ ({witnessTriLower} : Finset _),
      T₁ ≠ T₂ → False := fun _ h₁ _ h₂ hne ↦
    hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)
  refine ⟨by norm_num, ⟨?_, fun T₁ h₁ T₂ h₂ hne ↦ (hsing T₁ h₁ T₂ h₂ hne).elim,
      fun T₁ h₁ T₂ h₂ hne ↦ (hsing T₁ h₁ T₂ h₂ hne).elim⟩, ?_⟩
  · rw [Finset.set_biUnion_singleton,
      (isCompact_closedInterior witnessTriLower).isClosed.closure_eq]
  · intro T hT
    rw [Finset.mem_singleton.mp hT]
    have hdiam : Metric.diam witnessTriLower.closedInterior ≤ Real.sqrt 2 := by
      refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun x hx y hy ↦ ?_
      have hbox : ∀ z ∈ witnessTriLower.closedInterior,
          0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 := by
        intro z hz
        rw [← witnessTriLower.convexHull_eq_closedInterior,
          convexHull_range_eq_exists_affineCombination] at hz
        obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hz
        have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hcomb
        have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hcomb
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at h0 h1
        have hsum_coord : ∀ (k : Fin 2) (t : Finset (Fin 3)),
            (∑ i ∈ t, w i • witnessTriLower.points i : EuclideanSpace ℝ (Fin 2)) k =
              ∑ i ∈ t, w i * witnessTriLower.points i k := fun k t ↦ by
          classical induction t using Finset.induction with
          | empty => simp
          | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_coord 0 s] at h0
        rw [hsum_coord 1 s] at h1
        have hp0 : ∀ i : Fin 3, 0 ≤ witnessTriLower.points i 0 ∧
            witnessTriLower.points i 0 ≤ 1 := fun i ↦ by
          fin_cases i <;> simp [witnessTriLower]
        have hp1 : ∀ i : Fin 3, 0 ≤ witnessTriLower.points i 1 ∧
            witnessTriLower.points i 1 ≤ 1 := fun i ↦ by
          fin_cases i <;> simp [witnessTriLower]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← h0]; exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hp0 i).1
        · rw [← h0, ← hw_sum]
          exact Finset.sum_le_sum fun i hi ↦ by
            simpa using mul_le_mul_of_nonneg_left (hp0 i).2 (hw_nn i hi)
        · rw [← h1]; exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hp1 i).1
        · rw [← h1, ← hw_sum]
          exact Finset.sum_le_sum fun i hi ↦ by
            simpa using mul_le_mul_of_nonneg_left (hp1 i).2 (hw_nn i hi)
      obtain ⟨hx0, hx0', hx1, hx1'⟩ := hbox x hx
      obtain ⟨hy0, hy0', hy1, hy1'⟩ := hbox y hy
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      refine Real.sqrt_le_sqrt ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hdet : |triangleSignedDet witnessTriLower| = 1 := by
      simp [triangleSignedDet_def, witnessTriLower]
    have harea : triangleArea witnessTriLower = 1 / 2 := by
      rw [triangleArea_def, hdet]
    have hperim : trianglePerimeter witnessTriLower ≤ 4 := by
      have he0 : edgeLength witnessTriLower 0 = 1 := by
        rw [edgeLength_def, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [edgeVector, edgeStart, edgeEnd, witnessTriLower]
      have he1 : edgeLength witnessTriLower 1 = Real.sqrt 2 := by
        rw [edgeLength_def, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [edgeVector, edgeStart, edgeEnd, witnessTriLower]
        norm_num
      have he2 : edgeLength witnessTriLower 2 = 1 := by
        rw [edgeLength_def, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [edgeVector, edgeStart, edgeEnd, witnessTriLower]
      have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [trianglePerimeter_def, Fin.sum_univ_three, he0, he1, he2]
      linarith
    have h4_le : Real.sqrt 2 ≤ 4 * inscribedDiameter witnessTriLower := by
      rw [inscribedDiameter_def, harea]
      have hP := trianglePerimeter_pos witnessTriLower
      have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [mul_div_assoc', le_div_iff₀ hP]
      nlinarith
    exact hdiam.trans h4_le

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
