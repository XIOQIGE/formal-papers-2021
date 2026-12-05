module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa, "Improved Wall-Normal
   Derivative Formulae for Anisotropic Adaptive Simplex-Element Grids", arXiv:2101.11475 (v1),
   https://arxiv.org/abs/2101.11475. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Affine

/-!
# Simplex Boundary Geometry, Cell-Centered Finite Volumes, and F-ANG Reconstruction

This module formalizes the geometric and variational foundations of cell-centered finite-volume
discretizations on simplex-element grids together with weighted linear least-squares (LSQ) nodal
gradient reconstruction and face-averaged nodal-gradient (F-ANG) linear state reconstruction, in
standard Lean axioms.

Working over an arbitrary real inner product space `E` (requiring `[CompleteSpace E]` only where
Riesz-represented scalar `gradient`s are invoked, and imposing no finite-dimensionality restriction
on `E`), we establish:

1. **Simplex facet unit inward normals and geometric conservation**: For any `d`-simplex
   `s : Affine.Simplex ℝ E d` with `d ≥ 1` and vertex index `i : Fin (d + 1)`, the unit inward
   normal `unitInwardNormal s i` to the facet `s.faceOpposite i` has unit norm, is orthogonal to
   every displacement in the affine span of the opposite facet, satisfies the normal height
   projection identities `(x_i - x_f) · n̂_i = h_i` and `(x_c - x_f) · n̂_i = h_i / (d + 1) > 0`,
   and obeys the closed-surface geometric conservation law `∑_k V_k • n̂_k = 0`.
2. **Cell-centered finite-volume residuals and midpoint/centroid quadrature**: We define the
   finite-volume cell residual `fvCellResidual` and its simplex specialization `simplexFvResidual`,
   prove exact vanishing under spatially constant physical fluxes (freestream preservation) and
   telescopic cancellation of antisymmetric interior-face fluxes across two-cell interfaces and
   general finite meshes, and prove linear exactness of simplex/facet centroid evaluation and 1D
   segment midpoint quadrature
   `∫ τ in (0 : ℝ)..1, φ (AffineMap.lineMap a b τ) = φ (midpoint ℝ a b)`.
3. **Weighted linear least-squares (LSQ) nodal gradients**: We formalize the weighted quadratic
   error functional `lsqObjective`, normal operator `lsqNormalMap`, and right-hand side `lsqRhs`,
   establishing symmetry, positive semidefiniteness, kernel characterization via the orthogonal
   complement of the stencil displacement span, global variational optimality (with strict
   uniqueness when `lsqNormalMap` is injective), and exactness/uniqueness on continuous affine
   scalar fields `E →ᴬ[ℝ] ℝ`, instantiated on non-degenerate simplex vertex stencils.
4. **Face-averaged nodal gradients and F-ANG linear reconstruction**: We define `faceAvgGrad`,
   `edgeFaceAvgGrad`, scalar F-ANG interface states `fangLeftScalar` / `fangRightScalar`, and
   vector/primitive-variable F-ANG interface states `fangLeftState` / `fangRightState`, proving
   exact gradient reproduction, midpoint state exactness, and zero interfacial jump for arbitrary
   continuous affine scalar and vector fields, culminating in the end-to-end LSQ-to-F-ANG exactness
   theorem.

## Main declarations

* `Papers.arxiv_2101_11475.unitInwardNormal`, `Papers.arxiv_2101_11475.unitOutwardNormal`
* `Papers.arxiv_2101_11475.norm_unitInwardNormal`,
  `Papers.arxiv_2101_11475.inner_vsub_faceOpposite_unitInwardNormal`,
  `Papers.arxiv_2101_11475.inner_point_sub_faceOppositeCentroid_unitInwardNormal`,
  `Papers.arxiv_2101_11475.inner_centroid_sub_faceOppositeCentroid_unitInwardNormal`,
  `Papers.arxiv_2101_11475.inner_centroid_sub_faceOppositeCentroid_unitInwardNormal_pos`,
  `Papers.arxiv_2101_11475.sum_faceOpposite_volume_smul_unitInwardNormal`
* `Papers.arxiv_2101_11475.fvCellResidual`, `Papers.arxiv_2101_11475.simplexFvResidual`,
  `Papers.arxiv_2101_11475.simplexFvResidual_linear_unitInwardNormal`,
  `Papers.arxiv_2101_11475.sum_fvCellResidual_eq_boundary`,
  `Papers.arxiv_2101_11475.apply_simplex_centroid`,
  `Papers.arxiv_2101_11475.integral_lineMap_eq_midpoint`
* `Papers.arxiv_2101_11475.lsqObjective`, `Papers.arxiv_2101_11475.lsqNormalMap`,
  `Papers.arxiv_2101_11475.lsqRhs`, `Papers.arxiv_2101_11475.lsqNormalMap_eq_zero_iff`,
  `Papers.arxiv_2101_11475.lsqObjective_le_of_normalEq`,
  `Papers.arxiv_2101_11475.lsqObjective_lt_of_normalEq`,
  `Papers.arxiv_2101_11475.lsqNormalMap_gradient_eq_lsqRhs`,
  `Papers.arxiv_2101_11475.existsUnique_lsqNormalMap_eq_lsqRhs`
* `Papers.arxiv_2101_11475.faceAvgGrad`, `Papers.arxiv_2101_11475.edgeFaceAvgGrad`,
  `Papers.arxiv_2101_11475.fangLeftScalar`, `Papers.arxiv_2101_11475.fangRightScalar`,
  `Papers.arxiv_2101_11475.fangLeftState`, `Papers.arxiv_2101_11475.fangRightState`,
  `Papers.arxiv_2101_11475.fangLeftScalar_exact`,
  `Papers.arxiv_2101_11475.fangRightScalar_exact`,
  `Papers.arxiv_2101_11475.fangLeftState_exact`,
  `Papers.arxiv_2101_11475.fangRightState_exact`,
  `Papers.arxiv_2101_11475.fangLeftScalar_lsq_exact`

## Source correspondence

* Hiroaki Nishikawa, *Improved Wall-Normal Derivative Formulae for Anisotropic Adaptive
  Simplex-Element Grids*, `arXiv:2101.11475v1`:
  - Section 2 (``), Eq. (2.1) (``): cell-centered
    finite-volume residual `fvCellResidual`, `simplexFvResidual`, constant-flux conservation, and
    linearly exact midpoint/face-centroid quadrature (`apply_simplex_centroid`,
    `integral_lineMap_eq_midpoint`).
  - Section 2 (``), lines 225–226: linear least-squares nodal gradient
    computation from cell-centroid values (`lsqObjective`, `lsqNormalMap`, `lsqRhs`,
    `lsqNormalMap_gradient_eq_lsqRhs`, `existsUnique_lsqNormalMap_eq_lsqRhs`).
  - Section 2 (``), Eqs. (2.2)–(2.3) (``): face-averaged
    nodal gradient `faceAvgGrad` / `edgeFaceAvgGrad` and linearly reconstructed interface states
    `fangLeftScalar`, `fangRightScalar`, `fangLeftState`, `fangRightState`.
  - Section 3 (``): boundary facet inward unit normal
    `unitInwardNormal` and cell-to-face normal distance `(x_c - x_j) · n̂_j = h_j / (d + 1) > 0`
    (`inner_centroid_sub_faceOppositeCentroid_unitInwardNormal`,
    `inner_centroid_sub_faceOppositeCentroid_unitInwardNormal_pos`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_11475

open scoped RealInnerProductSpace

/-! ### 1. Simplex Boundary Facet Inward Normal and Geometric Conservation Law -/

section SimplexNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit inward normal to the facet opposite vertex `i` of a `d`-simplex `s` (`d ≥ 1`),
pointing from the orthogonal projection `s.altitudeFoot i` on the opposite facet toward the
interior vertex `s.points i`. -/
def unitInwardNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) : E :=
  (s.height i)⁻¹ • (s.points i -ᵥ s.altitudeFoot i)

theorem unitInwardNormal_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    unitInwardNormal s i = (s.height i)⁻¹ • (s.points i -ᵥ s.altitudeFoot i) :=
  rfl

/-- The unit outward normal to the facet opposite vertex `i` of a `d`-simplex `s` (`d ≥ 1`),
defined as the negation of `unitInwardNormal s i`. -/
def unitOutwardNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) : E :=
  -unitInwardNormal s i

theorem unitOutwardNormal_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    unitOutwardNormal s i = -unitInwardNormal s i :=
  rfl

@[simp, grind =]
theorem height_smul_unitInwardNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    s.height i • unitInwardNormal s i = s.points i - s.altitudeFoot i := by
  rw [unitInwardNormal_def, smul_smul, mul_inv_cancel₀ (s.height_pos i).ne', one_smul, vsub_eq_sub]

/-- The unit inward normal of a simplex facet has Euclidean norm `1`. -/
@[simp]
theorem norm_unitInwardNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    ‖unitInwardNormal s i‖ = 1 := by
  rw [unitInwardNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (s.height_pos i),
    ← dist_eq_norm_vsub, ← Affine.Simplex.height, inv_mul_cancel₀ (s.height_pos i).ne']

@[simp]
theorem norm_unitOutwardNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    ‖unitOutwardNormal s i‖ = 1 := by
  rw [unitOutwardNormal_def, norm_neg, norm_unitInwardNormal]

/-- The unit inward normal of a simplex facet is nonzero. -/
theorem unitInwardNormal_ne_zero {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    unitInwardNormal s i ≠ 0 := by
  intro h
  have hn := norm_unitInwardNormal s i
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem inner_unitInwardNormal_self {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    ⟪unitInwardNormal s i, unitInwardNormal s i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitInwardNormal, one_pow]

/-- The unit inward normal `unitInwardNormal s i` lies in the vector span of the simplex vertices.
-/
theorem unitInwardNormal_mem_vectorSpan {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    unitInwardNormal s i ∈ vectorSpan ℝ (Set.range s.points) := by
  rw [unitInwardNormal_def]
  exact Submodule.smul_mem _ _
    (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (mem_affineSpan ℝ (Set.mem_range_self i))
      (s.altitudeFoot_mem_affineSpan i))

/-- The unit inward normal `unitInwardNormal s i` is orthogonal to the direction of the affine span
of the opposite facet. -/
theorem unitInwardNormal_mem_direction_faceOpposite_orthogonal {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    unitInwardNormal s i ∈ (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ := by
  rw [unitInwardNormal_def]
  exact Submodule.smul_mem _ _
    (EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i))

/-- Any displacement vector between two points in the affine span of `s.faceOpposite i` is
orthogonal to `unitInwardNormal s i`. -/
theorem inner_vsub_faceOpposite_unitInwardNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) {p q : E}
    (hp : p ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (hq : q ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points)) :
    ⟪p - q, unitInwardNormal s i⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (AffineSubspace.vsub_mem_direction hp hq)
    (unitInwardNormal_mem_direction_faceOpposite_orthogonal s i)

theorem inner_unitInwardNormal_vsub_faceOpposite {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) {p q : E}
    (hp : p ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (hq : q ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points)) :
    ⟪unitInwardNormal s i, p - q⟫ = 0 := by
  rw [real_inner_comm, inner_vsub_faceOpposite_unitInwardNormal s i hp hq]

/-- Projecting the displacement from any point `p` in the affine span of the opposite facet to the
vertex `s.points i` onto `unitInwardNormal s i` recovers the altitude height `s.height i`. -/
theorem inner_point_sub_mem_faceOpposite_unitInwardNormal {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) {p : E}
    (hp : p ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points)) :
    ⟪s.points i - p, unitInwardNormal s i⟫ = s.height i := by
  have hsplit : s.points i - p = (s.points i - s.altitudeFoot i) + (s.altitudeFoot i - p) := by
    abel
  rw [hsplit, inner_add_left, ← height_smul_unitInwardNormal, inner_smul_left, RCLike.conj_to_real,
    inner_unitInwardNormal_self, mul_one,
    inner_vsub_faceOpposite_unitInwardNormal s i (s.altitudeFoot_mem_affineSpan_faceOpposite i) hp,
    add_zero]

/-- Projecting the median vector from `s.faceOppositeCentroid i` to `s.points i` onto
`unitInwardNormal s i` yields the simplex altitude `s.height i`. -/
theorem inner_point_sub_faceOppositeCentroid_unitInwardNormal {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    ⟪s.points i - s.faceOppositeCentroid i, unitInwardNormal s i⟫ = s.height i :=
  inner_point_sub_mem_faceOpposite_unitInwardNormal s i
    (s.faceOppositeCentroid_mem_affineSpan_face i)

/-- Projecting the displacement from the facet centroid `s.faceOppositeCentroid i` to the simplex
centroid `s.centroid` onto `unitInwardNormal s i` equals `s.height i / (d + 1)`. -/
theorem inner_centroid_sub_faceOppositeCentroid_unitInwardNormal {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    ⟪s.centroid - s.faceOppositeCentroid i, unitInwardNormal s i⟫ = s.height i / (d + 1) := by
  have hmed : s.points i - s.faceOppositeCentroid i =
      ((d : ℝ) + 1) • (s.centroid - s.faceOppositeCentroid i) := by
    simpa [vsub_eq_sub] using s.point_vsub_faceOppositeCentroid_eq_smul_vsub i
  have hproj := inner_point_sub_faceOppositeCentroid_unitInwardNormal s i
  rw [hmed, inner_smul_left, RCLike.conj_to_real] at hproj
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  exact eq_div_of_mul_eq hd (by linarith)

theorem inner_unitInwardNormal_centroid_sub_faceOppositeCentroid {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    ⟪unitInwardNormal s i, s.centroid - s.faceOppositeCentroid i⟫ = s.height i / (d + 1) := by
  rw [real_inner_comm, inner_centroid_sub_faceOppositeCentroid_unitInwardNormal]

/-- The inward normal distance from any facet centroid of a `d`-simplex (`d ≥ 1`) to the simplex
centroid is strictly positive. -/
theorem inner_centroid_sub_faceOppositeCentroid_unitInwardNormal_pos {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    0 < ⟪s.centroid - s.faceOppositeCentroid i, unitInwardNormal s i⟫ := by
  rw [inner_centroid_sub_faceOppositeCentroid_unitInwardNormal]
  positivity

theorem inner_centroid_sub_faceOppositeCentroid_unitInwardNormal_ne_zero {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    ⟪s.centroid - s.faceOppositeCentroid i, unitInwardNormal s i⟫ ≠ 0 :=
  (inner_centroid_sub_faceOppositeCentroid_unitInwardNormal_pos s i).ne'

private lemma point_mem_affineSpan_faceOpposite_of_ne {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) {a k : Fin (d + 1)} (hak : a ≠ k) :
    s.points a ∈ affineSpan ℝ (Set.range (s.faceOpposite k).points) := by
  apply mem_affineSpan ℝ
  rw [Affine.Simplex.range_faceOpposite_points]
  exact Set.mem_image_of_mem s.points hak

private lemma height_mul_faceOpposite_volume {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (k : Fin (d + 1)) :
    (s.faceOpposite k).volume * s.height k = d * s.volume := by
  have hvol := s.volume_eq k
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  calc
    (s.faceOpposite k).volume * s.height k
        = d * ((d : ℝ)⁻¹ * s.height k * (s.faceOpposite k).volume) := by
          field_simp [hd]
    _ = d * s.volume := by rw [← hvol]

/-- Closed-surface geometric conservation law for a `d`-simplex (`d ≥ 1`): the sum over all `d + 1`
facets of the `(d - 1)`-dimensional facet volume times the unit inward normal vanishes identically.
-/
theorem sum_faceOpposite_volume_smul_unitInwardNormal {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) :
    ∑ k : Fin (d + 1), (s.faceOpposite k).volume • unitInwardNormal s k = 0 := by
  set v : E := ∑ k : Fin (d + 1), (s.faceOpposite k).volume • unitInwardNormal s k
  have hv_span : v ∈ vectorSpan ℝ (Set.range s.points) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (unitInwardNormal_mem_vectorSpan s k)
  have hv_edge : ∀ a b : Fin (d + 1), ⟪s.points a - s.points b, v⟫ = 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp
    · classical
      rw [inner_sum]
      have hterm : ∀ k : Fin (d + 1),
          ⟪s.points a - s.points b, (s.faceOpposite k).volume • unitInwardNormal s k⟫ =
            if k = a then (d : ℝ) * s.volume
            else if k = b then -((d : ℝ) * s.volume)
            else 0 := by
        intro k
        rw [inner_smul_right]
        split_ifs with hka hkb
        · subst hka
          rw [inner_point_sub_mem_faceOpposite_unitInwardNormal s k
            (point_mem_affineSpan_faceOpposite_of_ne s (Ne.symm hab)),
            height_mul_faceOpposite_volume]
        · subst hkb
          have hneg : s.points a - s.points k = -(s.points k - s.points a) := by abel
          rw [hneg, inner_neg_left, inner_point_sub_mem_faceOpposite_unitInwardNormal s k
            (point_mem_affineSpan_faceOpposite_of_ne s hab), mul_neg,
            height_mul_faceOpposite_volume]
        · rw [inner_vsub_faceOpposite_unitInwardNormal s k
            (point_mem_affineSpan_faceOpposite_of_ne s (Ne.symm hka))
            (point_mem_affineSpan_faceOpposite_of_ne s (Ne.symm hkb)), mul_zero]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
          (if x = a then (d : ℝ) * s.volume
           else if x = b then -((d : ℝ) * s.volume) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxa, hxb]
      rw [hrest]
      simp [Ne.symm hab]
  have hv_orth : v ∈ (vectorSpan ℝ (Set.range s.points))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [vectorSpan_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact hv_edge a b
    · exact inner_zero_left v
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
  have hbot : v ∈ (⊥ : Submodule ℝ E) := by
    rw [← Submodule.inf_orthogonal_eq_bot (vectorSpan ℝ (Set.range s.points))]
    exact ⟨hv_span, hv_orth⟩
  exact (Submodule.mem_bot ℝ).mp hbot

/-- Outward-normal form of the closed-surface geometric conservation law on a `d`-simplex. -/
theorem sum_faceOpposite_volume_smul_unitOutwardNormal {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) :
    ∑ k : Fin (d + 1), (s.faceOpposite k).volume • unitOutwardNormal s k = 0 := by
  simp_rw [unitOutwardNormal_def, smul_neg, Finset.sum_neg_distrib,
    sum_faceOpposite_volume_smul_unitInwardNormal, neg_zero]

end SimplexNormal

/-! ### 2. Cell-Centered Finite-Volume Discretization and Midpoint Quadrature -/

section FiniteVolume

/-- Cell-centered finite-volume residual `∑_{k ∈ neighbors} A_{jk} • Φ_{jk}` obtained by midpoint
quadrature of numerical fluxes across the boundary faces of a computational cell. -/
def fvCellResidual {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (neighbors : Finset ι) (flux : ι → W) (area : ι → ℝ) : W :=
  ∑ k ∈ neighbors, area k • flux k

theorem fvCellResidual_def {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (neighbors : Finset ι) (flux : ι → W) (area : ι → ℝ) :
    fvCellResidual neighbors flux area = ∑ k ∈ neighbors, area k • flux k :=
  rfl

@[simp, grind =]
theorem fvCellResidual_empty {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (flux : ι → W) (area : ι → ℝ) :
    fvCellResidual (∅ : Finset ι) flux area = 0 := by
  simp [fvCellResidual]

@[simp]
theorem fvCellResidual_zero_flux {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (neighbors : Finset ι) (area : ι → ℝ) :
    fvCellResidual neighbors (fun _ ↦ (0 : W)) area = 0 := by
  simp [fvCellResidual]

@[simp]
theorem fvCellResidual_zero_area {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (neighbors : Finset ι) (flux : ι → W) :
    fvCellResidual neighbors flux (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [fvCellResidual]

theorem fvCellResidual_add_flux {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (neighbors : Finset ι) (flux₁ flux₂ : ι → W) (area : ι → ℝ) :
    fvCellResidual neighbors (fun k ↦ flux₁ k + flux₂ k) area =
      fvCellResidual neighbors flux₁ area + fvCellResidual neighbors flux₂ area := by
  simp [fvCellResidual, smul_add, Finset.sum_add_distrib]

theorem fvCellResidual_neg_flux {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    (neighbors : Finset ι) (flux : ι → W) (area : ι → ℝ) :
    fvCellResidual neighbors (fun k ↦ -flux k) area = -fvCellResidual neighbors flux area := by
  simp [fvCellResidual, Finset.sum_neg_distrib]

/-- Cell-centered finite-volume residual on a `d`-simplex `s` (`d ≥ 1`), weighting the numerical
flux on facet `k` by the `(d - 1)`-dimensional facet measure `(s.faceOpposite k).volume`. -/
def simplexFvResidual {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommMonoid W] [Module ℝ W] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (flux : Fin (d + 1) → W) : W :=
  fvCellResidual Finset.univ flux (fun k ↦ (s.faceOpposite k).volume)

theorem simplexFvResidual_def {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommMonoid W] [Module ℝ W] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (flux : Fin (d + 1) → W) :
    simplexFvResidual s flux =
      fvCellResidual Finset.univ flux (fun k ↦ (s.faceOpposite k).volume) :=
  rfl

theorem simplexFvResidual_eq_sum {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommMonoid W] [Module ℝ W] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (flux : Fin (d + 1) → W) :
    simplexFvResidual s flux = ∑ k : Fin (d + 1), (s.faceOpposite k).volume • flux k :=
  rfl

/-- Constant-flux geometric conservation (freestream preservation) for inward normals: for any
linear flux tensor `L : E →ₗ[ℝ] W`, the simplex finite-volume residual of
`k ↦ L (unitInwardNormal s k)` vanishes identically. -/
theorem simplexFvResidual_linear_unitInwardNormal {E W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup W] [Module ℝ W]
    {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (L : E →ₗ[ℝ] W) :
    simplexFvResidual s (fun k ↦ L (unitInwardNormal s k)) = 0 := by
  rw [simplexFvResidual_eq_sum]
  simp_rw [← L.map_smul, ← map_sum, sum_faceOpposite_volume_smul_unitInwardNormal, map_zero]

/-- Constant-flux geometric conservation (freestream preservation) for outward normals: for any
linear flux tensor `L : E →ₗ[ℝ] W`, the simplex finite-volume residual of
`k ↦ -L (unitInwardNormal s k)` vanishes identically. -/
theorem simplexFvResidual_neg_linear_unitInwardNormal {E W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup W] [Module ℝ W]
    {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (L : E →ₗ[ℝ] W) :
    simplexFvResidual s (fun k ↦ -L (unitInwardNormal s k)) = 0 := by
  rw [simplexFvResidual_def, fvCellResidual_neg_flux, ← simplexFvResidual_def,
    simplexFvResidual_linear_unitInwardNormal, neg_zero]

/-- Two-cell shared-interface conservation: when two adjacent cells `j` and `k` share an interior
face with symmetric area `A_jk = A_kj` and antisymmetric numerical flux `Φ_jk = -Φ_kj`, the sum of
their cell residuals cancels the shared interface contribution and reduces to their remaining faces.
-/
theorem fvCellResidual_two_cell_cancel {ι W : Type*} [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
    {j k : ι} {B_j B_k : Finset ι} (hk : k ∉ B_j) (hj : j ∉ B_k)
    (flux : ι → ι → W) (area : ι → ι → ℝ)
    (hflux : flux j k = -flux k j) (harea : area j k = area k j) :
    fvCellResidual (insert k B_j) (flux j) (area j) +
      fvCellResidual (insert j B_k) (flux k) (area k) =
      fvCellResidual B_j (flux j) (area j) + fvCellResidual B_k (flux k) (area k) := by
  rw [fvCellResidual_def, fvCellResidual_def, Finset.sum_insert hk, Finset.sum_insert hj,
    harea, hflux, smul_neg, ← fvCellResidual_def, ← fvCellResidual_def]
  abel

/-- Telescopic finite-volume conservation across a finite mesh of cells: if interior neighbor
relations and face areas are symmetric on `cells` and interior numerical fluxes are antisymmetric
(`Φ j k = -Φ k j`), then all interior-face contributions cancel pairwise and the sum of cell
residuals equals the sum of exterior/boundary face fluxes `neighbors j \ cells`. -/
theorem sum_fvCellResidual_eq_boundary {ι W : Type*} [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
    (cells : Finset ι) (neighbors : ι → Finset ι) (flux : ι → ι → W) (area : ι → ι → ℝ)
    (hsym_adj : ∀ j ∈ cells, ∀ k ∈ cells, k ∈ neighbors j ↔ j ∈ neighbors k)
    (hsym_area : ∀ j ∈ cells, ∀ k ∈ cells, area j k = area k j)
    (hanti_flux : ∀ j ∈ cells, ∀ k ∈ cells, flux j k = -flux k j) :
    ∑ j ∈ cells, fvCellResidual (neighbors j) (flux j) (area j) =
      ∑ j ∈ cells, fvCellResidual (neighbors j \ cells) (flux j) (area j) := by
  have hsplit : ∀ j ∈ cells,
      fvCellResidual (neighbors j) (flux j) (area j) =
        fvCellResidual (neighbors j ∩ cells) (flux j) (area j) +
          fvCellResidual (neighbors j \ cells) (flux j) (area j) := by
    intro j _
    simp only [fvCellResidual_def]
    have hunion : (neighbors j ∩ cells) ∪ (neighbors j \ cells) = neighbors j := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (neighbors j ∩ cells) (neighbors j \ cells) :=
      Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_inter, Finset.mem_sdiff] at ha hb
        intro hab
        exact hb.2 (hab ▸ ha.2)
    rw [← Finset.sum_union hdisj, hunion]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  suffices hint : ∑ j ∈ cells, fvCellResidual (neighbors j ∩ cells) (flux j) (area j) = 0 by
    rw [hint, zero_add]
  simp only [fvCellResidual_def]
  have hprod : ∑ j ∈ cells, ∑ k ∈ neighbors j ∩ cells, area j k • flux j k =
      ∑ p ∈ (cells ×ˢ cells).filter (fun p ↦ p.2 ∈ neighbors p.1),
        area p.1 p.2 • flux p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp [and_comm]
  rw [hprod]
  set P := (cells ×ˢ cells).filter (fun p ↦ p.2 ∈ neighbors p.1)
  have hswap : ∑ p ∈ P, area p.1 p.2 • flux p.1 p.2 =
      ∑ p ∈ P, area p.2 p.1 • flux p.2 p.1 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, (hsym_adj p.1 hp.1.1 p.2 hp.1.2).mp hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, (hsym_adj p.1 hp.1.1 p.2 hp.1.2).mp hp.2⟩
    · intro p _
      rfl
  have hneg : ∑ p ∈ P, area p.2 p.1 • flux p.2 p.1 =
      -(∑ p ∈ P, area p.1 p.2 • flux p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    rw [hsym_area p.2 hp.1.2 p.1 hp.1.1, hanti_flux p.2 hp.1.2 p.1 hp.1.1, smul_neg]
  have h2 : (2 : ℝ) • ∑ p ∈ P, area p.1 p.2 • flux p.1 p.2 = 0 := by
    rw [two_smul]
    nth_rw 2 [hswap]
    rw [hneg, add_neg_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Closed-mesh finite-volume conservation: if all neighbors of cells in `cells` belong to `cells`,
symmetric face areas and antisymmetric numerical fluxes yield zero total residual. -/
theorem sum_fvCellResidual_eq_zero_of_antisymm {ι W : Type*}
    [AddCommGroup W] [Module ℝ W]
    (cells : Finset ι) (neighbors : ι → Finset ι) (flux : ι → ι → W) (area : ι → ι → ℝ)
    (hclosed : ∀ j ∈ cells, neighbors j ⊆ cells)
    (hsym_adj : ∀ j ∈ cells, ∀ k ∈ cells, k ∈ neighbors j ↔ j ∈ neighbors k)
    (hsym_area : ∀ j ∈ cells, ∀ k ∈ cells, area j k = area k j)
    (hanti_flux : ∀ j ∈ cells, ∀ k ∈ cells, flux j k = -flux k j) :
    ∑ j ∈ cells, fvCellResidual (neighbors j) (flux j) (area j) = 0 := by
  classical
  rw [sum_fvCellResidual_eq_boundary cells neighbors flux area hsym_adj hsym_area hanti_flux]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.sdiff_eq_empty_iff_subset.mpr (hclosed j hj), fvCellResidual_empty]

/-- Linear exactness of simplex centroid evaluation: any affine map `φ : E →ᵃ[ℝ] W` evaluated at
the centroid of an `m`-simplex equals the arithmetic mean of its values at the `m + 1` vertices. -/
theorem apply_simplex_centroid {E W : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup W] [Module ℝ W] {m : ℕ} (t : Affine.Simplex ℝ E m) (φ : E →ᵃ[ℝ] W) :
    φ t.centroid = (m + 1 : ℝ)⁻¹ • ∑ r : Fin (m + 1), φ (t.points r) := by
  have hc : t.centroid = (m + 1 : ℝ)⁻¹ • ∑ r : Fin (m + 1), t.points r := by
    simpa [vsub_eq_sub] using t.centroid_vsub_eq (0 : E)
  have hlin : φ t.centroid - φ 0 =
      (m + 1 : ℝ)⁻¹ • ∑ r : Fin (m + 1), (φ (t.points r) - φ 0) := by
    calc
      φ t.centroid - φ 0 = φ.linear (t.centroid -ᵥ 0) := (φ.linear_apply_vsub t.centroid 0).symm
      _ = φ.linear ((m + 1 : ℝ)⁻¹ • ∑ r : Fin (m + 1), t.points r) := by
        rw [vsub_eq_sub, sub_zero, hc]
      _ = (m + 1 : ℝ)⁻¹ • ∑ r : Fin (m + 1), φ.linear (t.points r -ᵥ 0) := by
        simp [map_sum, vsub_eq_sub]
      _ = (m + 1 : ℝ)⁻¹ • ∑ r : Fin (m + 1), (φ (t.points r) - φ 0) := by
        simp_rw [φ.linear_apply_vsub, vsub_eq_sub]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ hm,
    one_smul] at hlin
  exact sub_left_inj.mp hlin

/-- Linear exactness of opposite-facet centroid evaluation: any affine map `φ : E →ᵃ[ℝ] W`
evaluated at `s.faceOppositeCentroid i` (`d ≥ 1`) equals the average of `φ` over the `d` vertices
in `{i}ᶜ`. -/
theorem apply_faceOppositeCentroid {E W : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup W] [Module ℝ W] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (φ : E →ᵃ[ℝ] W) :
    φ (s.faceOppositeCentroid i) =
      (d : ℝ)⁻¹ • ∑ r ∈ ({i}ᶜ : Finset (Fin (d + 1))), φ (s.points r) := by
  have hfc := s.faceOppositeCentroid_vsub_point_eq_smul_sum_vsub i
  have hlin : φ (s.faceOppositeCentroid i) - φ (s.points i) =
      (d : ℝ)⁻¹ • ∑ r : Fin (d + 1), (φ (s.points r) - φ (s.points i)) := by
    calc
      φ (s.faceOppositeCentroid i) - φ (s.points i)
          = φ.linear (s.faceOppositeCentroid i -ᵥ s.points i) :=
        (φ.linear_apply_vsub _ _).symm
      _ = φ.linear ((d : ℝ)⁻¹ • ∑ r : Fin (d + 1), (s.points r -ᵥ s.points i)) := by rw [hfc]
      _ = (d : ℝ)⁻¹ • ∑ r : Fin (d + 1), φ.linear (s.points r -ᵥ s.points i) := by simp [map_sum]
      _ = (d : ℝ)⁻¹ • ∑ r : Fin (d + 1), (φ (s.points r) - φ (s.points i)) := by
        simp_rw [φ.linear_apply_vsub, vsub_eq_sub]
  have hcompl : ∑ r : Fin (d + 1), (φ (s.points r) - φ (s.points i)) =
      ∑ r ∈ ({i}ᶜ : Finset (Fin (d + 1))), (φ (s.points r) - φ (s.points i)) := by
    rw [← Finset.sum_compl_add_sum {i}]
    simp
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [hcompl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
    Finset.card_singleton, Nat.add_sub_cancel, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hd, one_smul] at hlin
  exact sub_left_inj.mp hlin

/-- Linear exactness of 1D segment midpoint quadrature: for any continuous affine map
`φ : E →ᴬ[ℝ] W` into a Banach space `W` (in particular `W = ℝ`) and endpoints `a, b : E`, the
integral along `AffineMap.lineMap a b` over `[0, 1]` equals `φ (midpoint ℝ a b)`. -/
theorem integral_lineMap_eq_midpoint {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (φ : E →ᴬ[ℝ] W) (a b : E) :
    ∫ τ in (0 : ℝ)..1, φ (AffineMap.lineMap a b τ) = φ (midpoint ℝ a b) := by
  set g : ℝ → W := fun τ ↦ φ (AffineMap.lineMap a b τ)
  have hg_eq : ∀ τ : ℝ, g τ = τ • (φ b - φ a) + φ a := fun τ ↦ by
    dsimp only [g]
    rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have hg_cont : Continuous g := by
    rw [funext hg_eq]
    fun_prop
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hg_cont.intervalIntegrable 0 1
  have hg_refl_int : IntervalIntegrable (fun τ ↦ g (1 - τ)) MeasureTheory.volume 0 1 :=
    (hg_cont.comp (by fun_prop)).intervalIntegrable 0 1
  have hrefl : ∫ τ in (0 : ℝ)..1, g (1 - τ) = ∫ τ in (0 : ℝ)..1, g τ := by
    simp
  have hpair : ∀ τ : ℝ, g τ + g (1 - τ) = (2 : ℝ) • φ (midpoint ℝ a b) := by
    intro τ
    have hmid : φ (midpoint ℝ a b) = (⅟2 : ℝ) • (φ a + φ b) := by
      rw [← ContinuousAffineMap.coe_toAffineMap, AffineMap.map_midpoint, midpoint_eq_smul_add]
    rw [hg_eq τ, hg_eq (1 - τ), hmid, smul_smul, show (2 : ℝ) * (⅟2 : ℝ) = 1 by norm_num,
      one_smul, sub_smul, one_smul]
    abel
  have hsum : (∫ τ in (0 : ℝ)..1, g τ) + ∫ τ in (0 : ℝ)..1, g (1 - τ) =
      (2 : ℝ) • φ (midpoint ℝ a b) := by
    rw [← intervalIntegral.integral_add hg_int hg_refl_int]
    simp_rw [hpair, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hrefl, ← two_smul ℝ] at hsum
  exact smul_right_inj two_ne_zero |>.mp hsum

end FiniteVolume

/-! ### 3. Weighted Linear Least-Squares (LSQ) Nodal Gradient Reconstruction -/

section LeastSquares

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted linear least-squares objective `∑_{c ∈ S} ω_c (u_c - u_i - ⟪g, x_c - x_i⟫)²` measuring
the discrepancy of linear extrapolation with candidate nodal gradient `g` from node `x_i` to
neighboring cell centroids `x_c`. -/
def lsqObjective (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i : E)
    (u_c : ι → ℝ) (u_i : ℝ) (g : E) : ℝ :=
  ∑ c ∈ S, ω c * (u_c c - u_i - ⟪g, x_c c - x_i⟫) ^ 2

theorem lsqObjective_def (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i : E)
    (u_c : ι → ℝ) (u_i : ℝ) (g : E) :
    lsqObjective S ω x_c x_i u_c u_i g =
      ∑ c ∈ S, ω c * (u_c c - u_i - ⟪g, x_c c - x_i⟫) ^ 2 :=
  rfl

/-- Normal operator `g ↦ ∑_{c ∈ S} (ω_c ⟪g, x_c - x_i⟫) • (x_c - x_i)` of the weighted linear
least-squares nodal gradient problem at node `x_i`. -/
def lsqNormalMap (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i : E) : E →ₗ[ℝ] E where
  toFun g := ∑ c ∈ S, (ω c * ⟪g, x_c c - x_i⟫) • (x_c c - x_i)
  map_add' g₁ g₂ := by
    simp only [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' r g := by
    simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [smul_smul, mul_left_comm]

@[simp, grind =]
theorem lsqNormalMap_apply (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i g : E) :
    lsqNormalMap S ω x_c x_i g = ∑ c ∈ S, (ω c * ⟪g, x_c c - x_i⟫) • (x_c c - x_i) :=
  rfl

/-- Right-hand side vector `∑_{c ∈ S} (ω_c (u_c - u_i)) • (x_c - x_i)` of the weighted linear
least-squares normal equations at node `x_i`. -/
def lsqRhs (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i : E)
    (u_c : ι → ℝ) (u_i : ℝ) : E :=
  ∑ c ∈ S, (ω c * (u_c c - u_i)) • (x_c c - x_i)

theorem lsqRhs_def (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i : E)
    (u_c : ι → ℝ) (u_i : ℝ) :
    lsqRhs S ω x_c x_i u_c u_i = ∑ c ∈ S, (ω c * (u_c c - u_i)) • (x_c c - x_i) :=
  rfl

theorem inner_lsqNormalMap_left (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i g h : E) :
    ⟪lsqNormalMap S ω x_c x_i g, h⟫ =
      ∑ c ∈ S, ω c * ⟪g, x_c c - x_i⟫ * ⟪h, x_c c - x_i⟫ := by
  rw [lsqNormalMap_apply, sum_inner]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (x_c c - x_i) h]

theorem inner_lsqNormalMap_self (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i g : E) :
    ⟪lsqNormalMap S ω x_c x_i g, g⟫ = ∑ c ∈ S, ω c * ⟪g, x_c c - x_i⟫ ^ 2 := by
  rw [inner_lsqNormalMap_left]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

theorem inner_lsqRhs_left (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i : E)
    (u_c : ι → ℝ) (u_i : ℝ) (h : E) :
    ⟪lsqRhs S ω x_c x_i u_c u_i, h⟫ =
      ∑ c ∈ S, ω c * (u_c c - u_i) * ⟪h, x_c c - x_i⟫ := by
  rw [lsqRhs_def, sum_inner]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (x_c c - x_i) h]

/-- The LSQ normal operator `lsqNormalMap S ω x_c x_i` is symmetric with respect to the inner
product on `E`. -/
theorem inner_lsqNormalMap_symm (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i g h : E) :
    ⟪lsqNormalMap S ω x_c x_i g, h⟫ = ⟪g, lsqNormalMap S ω x_c x_i h⟫ := by
  rw [real_inner_comm _ g, inner_lsqNormalMap_left, inner_lsqNormalMap_left]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Under nonnegative stencil weights, `lsqNormalMap S ω x_c x_i` is positive semidefinite. -/
theorem inner_lsqNormalMap_self_nonneg {S : Finset ι} {ω : ι → ℝ} (hω : ∀ c ∈ S, 0 ≤ ω c)
    (x_c : ι → E) (x_i g : E) :
    0 ≤ ⟪lsqNormalMap S ω x_c x_i g, g⟫ := by
  rw [inner_lsqNormalMap_self]
  exact Finset.sum_nonneg fun c hc ↦ mul_nonneg (hω c hc) (sq_nonneg _)

/-- Under nonnegative stencil weights, the LSQ objective is everywhere nonnegative. -/
theorem lsqObjective_nonneg {S : Finset ι} {ω : ι → ℝ} (hω : ∀ c ∈ S, 0 ≤ ω c)
    (x_c : ι → E) (x_i : E) (u_c : ι → ℝ) (u_i : ℝ) (g : E) :
    0 ≤ lsqObjective S ω x_c x_i u_c u_i g :=
  Finset.sum_nonneg fun c hc ↦ mul_nonneg (hω c hc) (sq_nonneg _)

/-- When all stencil weights are strictly positive, a vector `g` lies in the kernel of
`lsqNormalMap` if and only if `g` is orthogonal to every stencil offset `x_c c - x_i` (`c ∈ S`). -/
theorem lsqNormalMap_eq_zero_iff {S : Finset ι} {ω : ι → ℝ} (hω : ∀ c ∈ S, 0 < ω c)
    (x_c : ι → E) (x_i g : E) :
    lsqNormalMap S ω x_c x_i g = 0 ↔ ∀ c ∈ S, ⟪g, x_c c - x_i⟫ = 0 := by
  constructor
  · intro hg
    have h0 : ∑ c ∈ S, ω c * ⟪g, x_c c - x_i⟫ ^ 2 = 0 := by
      rw [← inner_lsqNormalMap_self, hg, inner_zero_left]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c hc ↦ mul_nonneg (hω c hc).le (sq_nonneg _))).mp h0
    intro c hc
    have hmul := hall c hc
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (hω c hc).ne')
  · intro hg
    rw [lsqNormalMap_apply]
    exact Finset.sum_eq_zero fun c hc ↦ by simp [hg c hc]

/-- Under strictly positive stencil weights, the kernel of `lsqNormalMap S ω x_c x_i` equals the
orthogonal complement of the ℝ-span of the stencil displacement vectors `{x_c c - x_i | c ∈ S}`. -/
theorem mem_ker_lsqNormalMap_iff {S : Finset ι} {ω : ι → ℝ} (hω : ∀ c ∈ S, 0 < ω c)
    (x_c : ι → E) (x_i g : E) :
    g ∈ LinearMap.ker (lsqNormalMap S ω x_c x_i) ↔
      g ∈ (Submodule.span ℝ ((fun c ↦ x_c c - x_i) '' (S : Set ι)))ᗮ := by
  rw [LinearMap.mem_ker, lsqNormalMap_eq_zero_iff hω, Submodule.mem_orthogonal]
  constructor
  · intro hg v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨c, hc, rfl⟩
      rw [real_inner_comm, hg c hc]
    · exact inner_zero_left g
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro r x _ hx
      rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
  · intro hg c hc
    rw [real_inner_comm]
    exact hg (x_c c - x_i) (Submodule.subset_span ⟨c, hc, rfl⟩)

/-- If all stencil weights are strictly positive and the orthogonal complement of the span of
stencil displacements is trivial, then `lsqNormalMap S ω x_c x_i` is injective. -/
theorem lsqNormalMap_injective_of_orthogonal_eq_bot {S : Finset ι} {ω : ι → ℝ}
    (hω : ∀ c ∈ S, 0 < ω c) {x_c : ι → E} {x_i : E}
    (hspan : (Submodule.span ℝ ((fun c ↦ x_c c - x_i) '' (S : Set ι)))ᗮ = ⊥) :
    Function.Injective (lsqNormalMap S ω x_c x_i) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro g hg
  rw [mem_ker_lsqNormalMap_iff hω, hspan] at hg
  exact (Submodule.mem_bot ℝ).mp hg

/-- If all stencil weights are strictly positive and the stencil displacements span `E`, then
`lsqNormalMap S ω x_c x_i` is injective. -/
theorem lsqNormalMap_injective_of_span_eq_top {S : Finset ι} {ω : ι → ℝ}
    (hω : ∀ c ∈ S, 0 < ω c) {x_c : ι → E} {x_i : E}
    (hspan : Submodule.span ℝ ((fun c ↦ x_c c - x_i) '' (S : Set ι)) = ⊤) :
    Function.Injective (lsqNormalMap S ω x_c x_i) :=
  lsqNormalMap_injective_of_orthogonal_eq_bot hω (by rw [hspan, Submodule.top_orthogonal_eq_bot])

/-- Exact quadratic expansion of `lsqObjective` around any candidate gradient `g`. -/
theorem lsqObjective_eq_quadratic (S : Finset ι) (ω : ι → ℝ) (x_c : ι → E) (x_i : E)
    (u_c : ι → ℝ) (u_i : ℝ) (g h : E) :
    lsqObjective S ω x_c x_i u_c u_i h =
      lsqObjective S ω x_c x_i u_c u_i g -
        2 * ⟪lsqRhs S ω x_c x_i u_c u_i - lsqNormalMap S ω x_c x_i g, h - g⟫ +
        ⟪lsqNormalMap S ω x_c x_i (h - g), h - g⟫ := by
  rw [lsqObjective_def, lsqObjective_def, inner_sub_left, inner_lsqRhs_left,
    inner_lsqNormalMap_left, inner_lsqNormalMap_self, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlin : ⟪h, x_c c - x_i⟫ = ⟪g, x_c c - x_i⟫ + ⟪h - g, x_c c - x_i⟫ := by
    rw [← inner_add_left, add_sub_cancel]
  rw [hlin]
  ring

/-- When `g` satisfies the normal equations `lsqNormalMap ... g = lsqRhs ...`, the LSQ objective at
any `h` splits orthogonally into `lsqObjective ... g + ⟪lsqNormalMap ... (h - g), h - g⟫`. -/
theorem lsqObjective_eq_add_of_normalEq {S : Finset ι} {ω : ι → ℝ} {x_c : ι → E} {x_i : E}
    {u_c : ι → ℝ} {u_i : ℝ} {g : E}
    (hnorm : lsqNormalMap S ω x_c x_i g = lsqRhs S ω x_c x_i u_c u_i) (h : E) :
    lsqObjective S ω x_c x_i u_c u_i h =
      lsqObjective S ω x_c x_i u_c u_i g + ⟪lsqNormalMap S ω x_c x_i (h - g), h - g⟫ := by
  rw [lsqObjective_eq_quadratic _ _ _ _ _ _ g h, hnorm, sub_self, inner_zero_left, mul_zero,
    sub_zero]

/-- Global variational optimality of LSQ normal equations: under nonnegative stencil weights, any
solution `g` of `lsqNormalMap S ω x_c x_i g = lsqRhs S ω x_c x_i u_c u_i` globally minimizes
`lsqObjective`. -/
theorem lsqObjective_le_of_normalEq {S : Finset ι} {ω : ι → ℝ} (hω : ∀ c ∈ S, 0 ≤ ω c)
    {x_c : ι → E} {x_i : E} {u_c : ι → ℝ} {u_i : ℝ} {g : E}
    (hnorm : lsqNormalMap S ω x_c x_i g = lsqRhs S ω x_c x_i u_c u_i) (h : E) :
    lsqObjective S ω x_c x_i u_c u_i g ≤ lsqObjective S ω x_c x_i u_c u_i h := by
  rw [lsqObjective_eq_add_of_normalEq hnorm h]
  linarith [inner_lsqNormalMap_self_nonneg hω x_c x_i (h - g)]

/-- Equivalence between the LSQ normal equations and global minimization of `lsqObjective` under
nonnegative stencil weights. -/
theorem lsqNormalMap_eq_lsqRhs_iff_forall_lsqObjective_le {S : Finset ι} {ω : ι → ℝ}
    (hω : ∀ c ∈ S, 0 ≤ ω c) (x_c : ι → E) (x_i : E) (u_c : ι → ℝ) (u_i : ℝ) (g : E) :
    lsqNormalMap S ω x_c x_i g = lsqRhs S ω x_c x_i u_c u_i ↔
      ∀ h : E, lsqObjective S ω x_c x_i u_c u_i g ≤ lsqObjective S ω x_c x_i u_c u_i h := by
  refine ⟨fun hnorm h ↦ lsqObjective_le_of_normalEq hω hnorm h, fun hmin ↦ ?_⟩
  set r : E := lsqRhs S ω x_c x_i u_c u_i - lsqNormalMap S ω x_c x_i g
  by_contra hne
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hr_pos : 0 < ⟪r, r⟫ := real_inner_self_pos.mpr hr_ne
  set a : ℝ := ⟪lsqNormalMap S ω x_c x_i r, r⟫
  set t : ℝ := ⟪r, r⟫ / (a + 1)
  have ha_nonneg : 0 ≤ a := inner_lsqNormalMap_self_nonneg hω x_c x_i r
  have ht_pos : 0 < t := div_pos hr_pos (by linarith)
  have hquad := hmin (g + t • r)
  rw [lsqObjective_eq_quadratic _ _ _ _ _ _ g (g + t • r), add_sub_cancel_left] at hquad
  have h1 : ⟪r, t • r⟫ = t * ⟪r, r⟫ := by rw [inner_smul_right]
  have h2 : ⟪lsqNormalMap S ω x_c x_i (t • r), t • r⟫ = t ^ 2 * a := by
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [h1, h2] at hquad
  have hineq : 0 ≤ t * (-2 * ⟪r, r⟫ + t * a) := by linarith
  have hneg : -2 * ⟪r, r⟫ + t * a < 0 := by
    have hta : t * a < ⟪r, r⟫ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hlt : t * (-2 * ⟪r, r⟫ + t * a) < 0 := mul_neg_of_pos_of_neg ht_pos hneg
  linarith

/-- Strict variational optimality of LSQ normal equations: when `∀ c ∈ S, 0 ≤ ω c`,
`lsqNormalMap S ω x_c x_i` is injective, and `g` solves the normal equations, every `h ≠ g` has
strictly larger LSQ objective. -/
theorem lsqObjective_lt_of_normalEq {S : Finset ι} {ω : ι → ℝ} (hω : ∀ c ∈ S, 0 ≤ ω c)
    {x_c : ι → E} {x_i : E} (hinj : Function.Injective (lsqNormalMap S ω x_c x_i))
    {u_c : ι → ℝ} {u_i : ℝ} {g h : E}
    (hnorm : lsqNormalMap S ω x_c x_i g = lsqRhs S ω x_c x_i u_c u_i) (hne : g ≠ h) :
    lsqObjective S ω x_c x_i u_c u_i g < lsqObjective S ω x_c x_i u_c u_i h := by
  rw [lsqObjective_eq_add_of_normalEq hnorm h]
  have hnonneg := inner_lsqNormalMap_self_nonneg hω x_c x_i (h - g)
  have hpos : 0 < ⟪lsqNormalMap S ω x_c x_i (h - g), h - g⟫ := by
    refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
    rw [eq_comm, inner_lsqNormalMap_self] at heq
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c hc ↦ mul_nonneg (hω c hc) (sq_nonneg _))).mp heq
    have hzero : lsqNormalMap S ω x_c x_i (h - g) = 0 := by
      rw [lsqNormalMap_apply]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rcases mul_eq_zero.mp (hall c hc) with hω0 | hsq0
      · simp [hω0]
      · simp [sq_eq_zero_iff.mp hsq0]
    exact hne (sub_eq_zero.mp (hinj (hzero.trans (map_zero _).symm))).symm
  linarith

private lemma fderiv_continuousAffineMap_sub {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (w : F →ᴬ[ℝ] W) (x p q : F) :
    fderiv ℝ w x (p - q) = w p - w q := by
  rw [w.fderiv]
  simpa [vsub_eq_sub] using w.contLinear_apply_vsub p q

private lemma gradient_continuousAffineMap [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ) (x : E) :
    gradient u x = (InnerProductSpace.toDual ℝ E).symm u.contLinear := by
  rw [gradient, u.fderiv]

private lemma gradient_continuousAffineMap_eq [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ) (x y : E) :
    gradient u x = gradient u y := by
  rw [gradient_continuousAffineMap, gradient_continuousAffineMap]

private lemma inner_gradient_continuousAffineMap_sub [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    (x p q : E) :
    ⟪gradient u x, p - q⟫ = u p - u q := by
  rw [inner_gradient_left, fderiv_continuousAffineMap_sub]

/-- At the exact gradient of a continuous affine scalar field `u : E →ᴬ[ℝ] ℝ`, the LSQ objective
vanishes identically for any stencil and weights. -/
@[simp]
theorem lsqObjective_gradient_eq_zero [CompleteSpace E] (S : Finset ι) (ω : ι → ℝ)
    (x_c : ι → E) (x_i : E) (u : E →ᴬ[ℝ] ℝ) :
    lsqObjective S ω x_c x_i (fun c ↦ u (x_c c)) (u x_i) (gradient u x_i) = 0 := by
  rw [lsqObjective_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [inner_gradient_continuousAffineMap_sub, sub_self, zero_pow two_ne_zero, mul_zero]

/-- Linear exactness of LSQ normal equations: for any continuous affine scalar function
`u : E →ᴬ[ℝ] ℝ`, `gradient u x_i` satisfies `lsqNormalMap ... (gradient u x_i) = lsqRhs ...` for
arbitrary stencil weights and geometry. -/
theorem lsqNormalMap_gradient_eq_lsqRhs [CompleteSpace E] (S : Finset ι) (ω : ι → ℝ)
    (x_c : ι → E) (x_i : E) (u : E →ᴬ[ℝ] ℝ) :
    lsqNormalMap S ω x_c x_i (gradient u x_i) =
      lsqRhs S ω x_c x_i (fun c ↦ u (x_c c)) (u x_i) := by
  rw [lsqNormalMap_apply, lsqRhs_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [inner_gradient_continuousAffineMap_sub]

/-- Uniqueness of LSQ nodal gradient reconstruction on continuous affine functions: when all
stencil weights are strictly positive and the orthogonal complement of the stencil displacement
span is `⊥`, `gradient u x_i` is the unique solution of the LSQ normal equations. -/
theorem lsqNormalMap_eq_lsqRhs_iff_eq_gradient [CompleteSpace E] {S : Finset ι} {ω : ι → ℝ}
    (hω : ∀ c ∈ S, 0 < ω c) {x_c : ι → E} {x_i : E}
    (hspan : (Submodule.span ℝ ((fun c ↦ x_c c - x_i) '' (S : Set ι)))ᗮ = ⊥)
    (u : E →ᴬ[ℝ] ℝ) (g : E) :
    lsqNormalMap S ω x_c x_i g = lsqRhs S ω x_c x_i (fun c ↦ u (x_c c)) (u x_i) ↔
      g = gradient u x_i := by
  rw [← lsqNormalMap_gradient_eq_lsqRhs S ω x_c x_i u]
  exact (lsqNormalMap_injective_of_orthogonal_eq_bot hω hspan).eq_iff

/-- Existence and uniqueness (`∃!`) of the LSQ nodal gradient on continuous affine scalar fields
under positive weights and non-degenerate stencil offsets. -/
theorem existsUnique_lsqNormalMap_eq_lsqRhs [CompleteSpace E] {S : Finset ι} {ω : ι → ℝ}
    (hω : ∀ c ∈ S, 0 < ω c) {x_c : ι → E} {x_i : E}
    (hspan : (Submodule.span ℝ ((fun c ↦ x_c c - x_i) '' (S : Set ι)))ᗮ = ⊥)
    (u : E →ᴬ[ℝ] ℝ) :
    ∃! g : E, lsqNormalMap S ω x_c x_i g = lsqRhs S ω x_c x_i (fun c ↦ u (x_c c)) (u x_i) := by
  refine ⟨gradient u x_i, lsqNormalMap_gradient_eq_lsqRhs S ω x_c x_i u, fun g hg ↦ ?_⟩
  exact (lsqNormalMap_eq_lsqRhs_iff_eq_gradient hω hspan u g).mp hg

/-- Geometric non-vacuity of the LSQ spanning condition on a full-dimensional `d`-simplex: if
`vectorSpan ℝ (Set.range s.points) = ⊤`, then the offsets from any vertex `s.points i` to the
remaining `d` vertices `{i}ᶜ` span `E` (hence have trivial orthogonal complement and injective
`lsqNormalMap` for any positive weights). -/
theorem span_simplex_vertex_offsets_eq_top {d : ℕ} (s : Affine.Simplex ℝ E d)
    (hfull : vectorSpan ℝ (Set.range s.points) = ⊤) (i : Fin (d + 1)) :
    Submodule.span ℝ
        ((fun c : Fin (d + 1) ↦ s.points c - s.points i) ''
          (({i}ᶜ : Finset (Fin (d + 1))) : Set (Fin (d + 1)))) = ⊤ := by
  rw [eq_top_iff, ← hfull,
    vectorSpan_eq_span_vsub_set_right_ne ℝ (Set.mem_range_self i), Submodule.span_le]
  rintro _ ⟨p, ⟨⟨c, rfl⟩, hne⟩, rfl⟩
  have hci : c ≠ i := fun h ↦ hne (congrArg s.points h)
  exact Submodule.subset_span ⟨c, Finset.mem_coe.mpr (Finset.mem_compl.mpr
    (Finset.notMem_singleton.mpr hci)), rfl⟩

end LeastSquares

/-! ### 4. Face-Averaged Nodal Gradients and F-ANG Linear Reconstruction -/

section FangReconstruction

/-- Arithmetic average `(#nodes)⁻¹ • ∑_{v ∈ nodes} grad v` of nodal gradients over a finite set of
face (or cell) nodes. -/
def faceAvgGrad {ι G : Type*} [AddCommGroup G] [Module ℝ G]
    (nodes : Finset ι) (grad : ι → G) : G :=
  (nodes.card : ℝ)⁻¹ • ∑ v ∈ nodes, grad v

theorem faceAvgGrad_def {ι G : Type*} [AddCommGroup G] [Module ℝ G]
    (nodes : Finset ι) (grad : ι → G) :
    faceAvgGrad nodes grad = (nodes.card : ℝ)⁻¹ • ∑ v ∈ nodes, grad v :=
  rfl

@[simp]
theorem faceAvgGrad_empty {ι G : Type*} [AddCommGroup G] [Module ℝ G] (grad : ι → G) :
    faceAvgGrad (∅ : Finset ι) grad = 0 := by
  simp [faceAvgGrad]

@[simp]
theorem faceAvgGrad_singleton {ι G : Type*} [AddCommGroup G] [Module ℝ G] (a : ι) (grad : ι → G) :
    faceAvgGrad {a} grad = grad a := by
  simp [faceAvgGrad]

theorem faceAvgGrad_eq_of_forall_eq {ι G : Type*} [AddCommGroup G] [Module ℝ G]
    {nodes : Finset ι} (hnodes : nodes.Nonempty) {grad : ι → G} {g : G}
    (hg : ∀ v ∈ nodes, grad v = g) :
    faceAvgGrad nodes grad = g := by
  have hcard : (nodes.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnodes.card_ne_zero
  rw [faceAvgGrad_def, Finset.sum_congr rfl hg, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hcard, one_smul]

@[simp]
theorem faceAvgGrad_const {ι G : Type*} [AddCommGroup G] [Module ℝ G]
    {nodes : Finset ι} (hnodes : nodes.Nonempty) (g : G) :
    faceAvgGrad nodes (fun _ ↦ g) = g :=
  faceAvgGrad_eq_of_forall_eq hnodes fun _ _ ↦ rfl

/-- On a 2-node edge face `{a, b}` (`a ≠ b`), `faceAvgGrad` reduces to
`(1 / 2) • (grad a + grad b)`. -/
@[simp]
theorem faceAvgGrad_pair {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Module ℝ G]
    {a b : ι} (hab : a ≠ b) (grad : ι → G) :
    faceAvgGrad {a, b} grad = (2 : ℝ)⁻¹ • (grad a + grad b) := by
  rw [faceAvgGrad_def, Finset.card_pair hab, Finset.sum_pair hab, Nat.cast_ofNat]

/-- Two-node face-averaged nodal gradient `(1 / 2) • (grad_l + grad_r)` across the left and right
nodes of a 2D cell interface. -/
def edgeFaceAvgGrad {G : Type*} [AddCommGroup G] [Module ℝ G] (grad_l grad_r : G) : G :=
  (2 : ℝ)⁻¹ • (grad_l + grad_r)

theorem edgeFaceAvgGrad_def {G : Type*} [AddCommGroup G] [Module ℝ G] (grad_l grad_r : G) :
    edgeFaceAvgGrad grad_l grad_r = (2 : ℝ)⁻¹ • (grad_l + grad_r) :=
  rfl

@[simp]
theorem edgeFaceAvgGrad_self {G : Type*} [AddCommGroup G] [Module ℝ G] (g : G) :
    edgeFaceAvgGrad g g = g := by
  rw [edgeFaceAvgGrad_def, ← two_smul ℝ, smul_smul]
  norm_num

theorem edgeFaceAvgGrad_comm {G : Type*} [AddCommGroup G] [Module ℝ G] (grad_l grad_r : G) :
    edgeFaceAvgGrad grad_l grad_r = edgeFaceAvgGrad grad_r grad_l := by
  rw [edgeFaceAvgGrad_def, edgeFaceAvgGrad_def, add_comm]

/-- Bridge between general `faceAvgGrad` on a two-node face `{a, b}` and `edgeFaceAvgGrad`. -/
theorem faceAvgGrad_pair_eq_edgeFaceAvgGrad {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [Module ℝ G] {a b : ι} (hab : a ≠ b) (grad : ι → G) :
    faceAvgGrad {a, b} grad = edgeFaceAvgGrad (grad a) (grad b) :=
  faceAvgGrad_pair hab grad

/-- Scalar F-ANG linearly reconstructed left interface state `u_j + ⟪grad_f, x_m - x_j⟫` from cell
centroid `x_j` to face midpoint/centroid `x_m`. -/
def fangLeftScalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_j : ℝ) (grad_f x_j x_m : E) : ℝ :=
  u_j + ⟪grad_f, x_m - x_j⟫

theorem fangLeftScalar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_j : ℝ) (grad_f x_j x_m : E) :
    fangLeftScalar u_j grad_f x_j x_m = u_j + ⟪grad_f, x_m - x_j⟫ :=
  rfl

/-- Scalar F-ANG linearly reconstructed right interface state `u_k + ⟪grad_f, x_m - x_k⟫` from cell
centroid `x_k` to face midpoint/centroid `x_m`. -/
def fangRightScalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_k : ℝ) (grad_f x_k x_m : E) : ℝ :=
  u_k + ⟪grad_f, x_m - x_k⟫

theorem fangRightScalar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_k : ℝ) (grad_f x_k x_m : E) :
    fangRightScalar u_k grad_f x_k x_m = u_k + ⟪grad_f, x_m - x_k⟫ :=
  rfl

/-- Midpoint-independent jump identity for scalar F-ANG reconstruction: `u_R - u_L` depends only on
`u_k - u_j` and the inter-cell centroid vector `x_k - x_j`. -/
theorem fangRightScalar_sub_fangLeftScalar {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_j u_k : ℝ) (grad_f x_j x_k x_m : E) :
    fangRightScalar u_k grad_f x_k x_m - fangLeftScalar u_j grad_f x_j x_m =
      (u_k - u_j) - ⟪grad_f, x_k - x_j⟫ := by
  rw [fangRightScalar_def, fangLeftScalar_def]
  have hsub : (x_m - x_k) - (x_m - x_j) = -(x_k - x_j) := by abel
  have hinner : ⟪grad_f, x_m - x_k⟫ - ⟪grad_f, x_m - x_j⟫ = -⟪grad_f, x_k - x_j⟫ := by
    rw [← inner_sub_right, hsub, inner_neg_right]
  linarith

/-- Vector / primitive-variable F-ANG linearly reconstructed left interface state
`w_j + grad_f (x_m - x_j)` for a state space `W` (such as `w = (ρ, v, T)`). -/
def fangLeftState {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w_j : W) (grad_f : E →L[ℝ] W) (x_j x_m : E) : W :=
  w_j + grad_f (x_m - x_j)

theorem fangLeftState_def {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w_j : W) (grad_f : E →L[ℝ] W) (x_j x_m : E) :
    fangLeftState w_j grad_f x_j x_m = w_j + grad_f (x_m - x_j) :=
  rfl

/-- Vector / primitive-variable F-ANG linearly reconstructed right interface state
`w_k + grad_f (x_m - x_k)` for a state space `W`. -/
def fangRightState {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w_k : W) (grad_f : E →L[ℝ] W) (x_k x_m : E) : W :=
  w_k + grad_f (x_m - x_k)

theorem fangRightState_def {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w_k : W) (grad_f : E →L[ℝ] W) (x_k x_m : E) :
    fangRightState w_k grad_f x_k x_m = w_k + grad_f (x_m - x_k) :=
  rfl

/-- Midpoint-independent jump identity for vector F-ANG reconstruction: `w_R - w_L` equals
`(w_k - w_j) - grad_f (x_k - x_j)`. -/
theorem fangRightState_sub_fangLeftState {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w_j w_k : W) (grad_f : E →L[ℝ] W) (x_j x_k x_m : E) :
    fangRightState w_k grad_f x_k x_m - fangLeftState w_j grad_f x_j x_m =
      (w_k - w_j) - grad_f (x_k - x_j) := by
  rw [fangRightState_def, fangLeftState_def]
  have hsub : (x_m - x_k) - (x_m - x_j) = -(x_k - x_j) := by abel
  have hmap : grad_f (x_m - x_k) - grad_f (x_m - x_j) = -grad_f (x_k - x_j) := by
    rw [← map_sub, hsub, map_neg]
  calc
    (w_k + grad_f (x_m - x_k)) - (w_j + grad_f (x_m - x_j))
        = (w_k - w_j) + (grad_f (x_m - x_k) - grad_f (x_m - x_j)) := by abel
    _ = (w_k - w_j) - grad_f (x_k - x_j) := by rw [hmap, ← sub_eq_add_neg]

/-- Linear exactness of `faceAvgGrad` for continuous affine scalar fields: when nodal gradients on
a nonempty node set `S` equal the exact gradients `gradient u (nodePos v)`, their face average
reproduces `gradient u x_m`. -/
theorem faceAvgGrad_eq_gradient {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Finset ι} (hS : S.Nonempty) (u : E →ᴬ[ℝ] ℝ)
    (nodePos : ι → E) {grad : ι → E} (hgrad : ∀ v ∈ S, grad v = gradient u (nodePos v))
    (x_m : E) :
    faceAvgGrad S grad = gradient u x_m :=
  faceAvgGrad_eq_of_forall_eq hS fun v hv ↦
    (hgrad v hv).trans (gradient_continuousAffineMap_eq u (nodePos v) x_m)

theorem edgeFaceAvgGrad_eq_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ) (x_l x_r x_m : E) :
    edgeFaceAvgGrad (gradient u x_l) (gradient u x_r) = gradient u x_m := by
  rw [gradient_continuousAffineMap_eq u x_l x_m, gradient_continuousAffineMap_eq u x_r x_m,
    edgeFaceAvgGrad_self]

/-- Linear exactness of `fangLeftScalar`: for any continuous affine scalar field `u : E →ᴬ[ℝ] ℝ`,
if nodal gradients on `S` (`S.Nonempty`) match `gradient u`, the reconstructed left state equals the
exact face-midpoint value `u x_m`. -/
theorem fangLeftScalar_exact {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Finset ι} (hS : S.Nonempty) (u : E →ᴬ[ℝ] ℝ)
    (nodePos : ι → E) {grad : ι → E} (hgrad : ∀ v ∈ S, grad v = gradient u (nodePos v))
    (x_j x_m : E) :
    fangLeftScalar (u x_j) (faceAvgGrad S grad) x_j x_m = u x_m := by
  rw [fangLeftScalar_def, faceAvgGrad_eq_gradient hS u nodePos hgrad x_m,
    inner_gradient_continuousAffineMap_sub, add_sub_cancel]

/-- Linear exactness of `fangRightScalar`: for any continuous affine scalar field `u : E →ᴬ[ℝ] ℝ`,
if nodal gradients on `S` (`S.Nonempty`) match `gradient u`, the reconstructed right state equals
the exact face-midpoint value `u x_m`. -/
theorem fangRightScalar_exact {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Finset ι} (hS : S.Nonempty) (u : E →ᴬ[ℝ] ℝ)
    (nodePos : ι → E) {grad : ι → E} (hgrad : ∀ v ∈ S, grad v = gradient u (nodePos v))
    (x_k x_m : E) :
    fangRightScalar (u x_k) (faceAvgGrad S grad) x_k x_m = u x_m := by
  rw [fangRightScalar_def, faceAvgGrad_eq_gradient hS u nodePos hgrad x_m,
    inner_gradient_continuousAffineMap_sub, add_sub_cancel]

/-- Vanishing interfacial jump for scalar F-ANG linear reconstruction on continuous affine fields.
-/
theorem fangScalar_jump_eq_zero {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Finset ι} (hS : S.Nonempty) (u : E →ᴬ[ℝ] ℝ)
    (nodePos : ι → E) {grad : ι → E} (hgrad : ∀ v ∈ S, grad v = gradient u (nodePos v))
    (x_j x_k x_m : E) :
    fangRightScalar (u x_k) (faceAvgGrad S grad) x_k x_m -
      fangLeftScalar (u x_j) (faceAvgGrad S grad) x_j x_m = 0 := by
  rw [fangRightScalar_exact hS u nodePos hgrad x_k x_m,
    fangLeftScalar_exact hS u nodePos hgrad x_j x_m, sub_self]

/-- Linear exactness of `faceAvgGrad` for continuous affine vector/primitive-state fields
`w : E →ᴬ[ℝ] W`: averaging exact Fréchet derivatives over `S` (`S.Nonempty`) reproduces
`fderiv ℝ w x_m`. -/
theorem faceAvgGrad_eq_fderiv {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Finset ι} (hS : S.Nonempty)
    (w : E →ᴬ[ℝ] W) (nodePos : ι → E) {grad : ι → E →L[ℝ] W}
    (hgrad : ∀ v ∈ S, grad v = fderiv ℝ w (nodePos v)) (x_m : E) :
    faceAvgGrad S grad = fderiv ℝ w x_m :=
  faceAvgGrad_eq_of_forall_eq hS fun v hv ↦ by rw [hgrad v hv, w.fderiv, w.fderiv]

theorem edgeFaceAvgGrad_eq_fderiv {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (w : E →ᴬ[ℝ] W) (x_l x_r x_m : E) :
    edgeFaceAvgGrad (fderiv ℝ w x_l) (fderiv ℝ w x_r) = fderiv ℝ w x_m := by
  rw [w.fderiv, w.fderiv, w.fderiv, edgeFaceAvgGrad_self]

/-- Linear exactness of `fangLeftState`: for any continuous affine state field `w : E →ᴬ[ℝ] W`, if
nodal derivatives on `S` (`S.Nonempty`) match `fderiv ℝ w`, the reconstructed left state equals
`w x_m`. -/
theorem fangLeftState_exact {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Finset ι} (hS : S.Nonempty)
    (w : E →ᴬ[ℝ] W) (nodePos : ι → E) {grad : ι → E →L[ℝ] W}
    (hgrad : ∀ v ∈ S, grad v = fderiv ℝ w (nodePos v)) (x_j x_m : E) :
    fangLeftState (w x_j) (faceAvgGrad S grad) x_j x_m = w x_m := by
  rw [fangLeftState_def, faceAvgGrad_eq_fderiv hS w nodePos hgrad x_m,
    fderiv_continuousAffineMap_sub, add_sub_cancel]

/-- Linear exactness of `fangRightState`: for any continuous affine state field `w : E →ᴬ[ℝ] W`, if
nodal derivatives on `S` (`S.Nonempty`) match `fderiv ℝ w`, the reconstructed right state equals
`w x_m`. -/
theorem fangRightState_exact {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Finset ι} (hS : S.Nonempty)
    (w : E →ᴬ[ℝ] W) (nodePos : ι → E) {grad : ι → E →L[ℝ] W}
    (hgrad : ∀ v ∈ S, grad v = fderiv ℝ w (nodePos v)) (x_k x_m : E) :
    fangRightState (w x_k) (faceAvgGrad S grad) x_k x_m = w x_m := by
  rw [fangRightState_def, faceAvgGrad_eq_fderiv hS w nodePos hgrad x_m,
    fderiv_continuousAffineMap_sub, add_sub_cancel]

/-- Vanishing interfacial jump for vector F-ANG linear reconstruction on continuous affine state
fields `w : E →ᴬ[ℝ] W`. -/
theorem fangState_jump_eq_zero {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Finset ι} (hS : S.Nonempty)
    (w : E →ᴬ[ℝ] W) (nodePos : ι → E) {grad : ι → E →L[ℝ] W}
    (hgrad : ∀ v ∈ S, grad v = fderiv ℝ w (nodePos v)) (x_j x_k x_m : E) :
    fangRightState (w x_k) (faceAvgGrad S grad) x_k x_m -
      fangLeftState (w x_j) (faceAvgGrad S grad) x_j x_m = 0 := by
  rw [fangRightState_exact hS w nodePos hgrad x_k x_m,
    fangLeftState_exact hS w nodePos hgrad x_j x_m, sub_self]

/-- End-to-end LSQ-to-F-ANG linear exactness: if at each face node `v ∈ S` (`S.Nonempty`), `grad v`
solves the weighted LSQ normal equations from cell centroids `x_c` with positive weights and
spanning stencil offsets, then F-ANG reconstruction reproduces `u x_m` exactly on both left and
right sides of the face. -/
theorem fangLeftScalar_lsq_exact {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Finset ι} (hS : S.Nonempty) (u : E →ᴬ[ℝ] ℝ)
    (stencil : ι → Finset κ) (ω : ι → κ → ℝ) (x_c : κ → E) (nodePos : ι → E)
    {grad : ι → E}
    (hω : ∀ v ∈ S, ∀ c ∈ stencil v, 0 < ω v c)
    (hspan : ∀ v ∈ S,
      (Submodule.span ℝ ((fun c ↦ x_c c - nodePos v) '' (stencil v : Set κ)))ᗮ = ⊥)
    (hlsq : ∀ v ∈ S,
      lsqNormalMap (stencil v) (ω v) x_c (nodePos v) (grad v) =
        lsqRhs (stencil v) (ω v) x_c (nodePos v) (fun c ↦ u (x_c c)) (u (nodePos v)))
    (x_j x_m : E) :
    fangLeftScalar (u x_j) (faceAvgGrad S grad) x_j x_m = u x_m :=
  fangLeftScalar_exact hS u nodePos
    (fun v hv ↦ (lsqNormalMap_eq_lsqRhs_iff_eq_gradient (hω v hv) (hspan v hv) u (grad v)).mp
      (hlsq v hv))
    x_j x_m

/-- End-to-end LSQ-to-F-ANG right-state linear exactness under positive weights and spanning nodal
stencils. -/
theorem fangRightScalar_lsq_exact {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Finset ι} (hS : S.Nonempty) (u : E →ᴬ[ℝ] ℝ)
    (stencil : ι → Finset κ) (ω : ι → κ → ℝ) (x_c : κ → E) (nodePos : ι → E)
    {grad : ι → E}
    (hω : ∀ v ∈ S, ∀ c ∈ stencil v, 0 < ω v c)
    (hspan : ∀ v ∈ S,
      (Submodule.span ℝ ((fun c ↦ x_c c - nodePos v) '' (stencil v : Set κ)))ᗮ = ⊥)
    (hlsq : ∀ v ∈ S,
      lsqNormalMap (stencil v) (ω v) x_c (nodePos v) (grad v) =
        lsqRhs (stencil v) (ω v) x_c (nodePos v) (fun c ↦ u (x_c c)) (u (nodePos v)))
    (x_k x_m : E) :
    fangRightScalar (u x_k) (faceAvgGrad S grad) x_k x_m = u x_m :=
  fangRightScalar_exact hS u nodePos
    (fun v hv ↦ (lsqNormalMap_eq_lsqRhs_iff_eq_gradient (hω v hv) (hspan v hv) u (grad v)).mp
      (hlsq v hv))
    x_k x_m

end FangReconstruction

end Papers.arxiv_2101_11475
