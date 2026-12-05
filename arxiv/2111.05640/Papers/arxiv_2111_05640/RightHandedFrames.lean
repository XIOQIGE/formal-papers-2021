module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Obojska, "A Quaternionic Map Causing
   Bipartite Entanglement", arXiv:2111.05640 (v1), https://arxiv.org/abs/2111.05640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05640.RealRotations

/-!
# Right-Handed Pure Frames, Four-Dimensional Plane Decomposition, and Spatial Rotations

This module formalizes the real-quaternionic rotation geometry of Section 2.3 ("Rotations in terms
of Quaternions", Eqs. (28)–(30), ``, lines 269–296) of Lidia Obojska, *"A
Quaternionic Map Causing Bipartite Entanglement"* (`arXiv:2111.05640v1`), on `ℍ[ℝ]`
(`Quaternion ℝ`) under standard Lean axioms:

1. **Right-handed pure frames, left/right plane rotations, and 4D decomposition (Eqs. (28)–(29))**:
   `IsRightHandedPureFrame v w u` (`w = u * v`), its cyclic Hamilton product table and standard
   basis witnesses, counterclockwise rotation by `θ` in `(v, w)` under `quatLeftMul`,
   counterclockwise rotation in `(1, u)` and clockwise rotation in `(v, w)` under `quatRightMul`,
   orthogonality of `Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ])` and
   `Submodule.span ℝ ({v, w} : Set ℍ[ℝ])`, and `x = (⟪x, 1⟫ • 1 + ⟪x, u⟫ • u) + (⟪x, v⟫ • v +
   ⟪x, w⟫ • w)`.
2. **Spatial rotation `quatConjRot` and `SpatialRotation` bridges (Eq. (30), ``)**:
   `quatConjRot q x = q * x * q⁻¹`, `quatConjRot_eq_mul_star` for unit `q`, pointwise fixation of
   `a • 1 + b • u`, double-angle `2 * θ` rotation on `a • v + b • w`, and bridges to
   `Quaternion.rotateVec` and `Quaternion.axisAngleQuat`.

## Main declarations

* `IsRightHandedPureFrame`, `isRightHandedPureFrame_basisJ_basisK_basisI`,
  `isRightHandedPureFrame_basisI_basisJ_basisK`, `isRightHandedPureFrame_basisK_basisI_basisJ`:
  right-handed mutually orthogonal triples of unit pure quaternions and standard basis frames.
* `IsRightHandedPureFrame.cos_add_sin_smul_mul_v`, `IsRightHandedPureFrame.cos_add_sin_smul_mul_w`,
  `one_add_smul_mul_cos_add_sin_smul_of_isUnitPure`,
  `IsRightHandedPureFrame.vw_comb_mul_cos_add_sin_smul`,
  `IsRightHandedPureFrame.isQuatOrthogonal_planes`, `IsRightHandedPureFrame.eq_plane_decomp`:
  Eqs. (28)–(29), left/right plane rotations, and 4D orthogonal plane decomposition.
* `quatConjRot`, `quatConjRot_eq_mul_star`, `quatConjRot_one_add_smul_of_isUnitPure`,
  `IsRightHandedPureFrame.quatConjRot_vw_comb`, `quatConjRot_ofVec_eq_ofVec_rotateVec`,
  `axisAngleQuat_vecPart_eq_cos_add_sin`, `quatConjRot_axisAngleQuat_ofVec`:
  Eq. (30) spatial rotation, double-angle plane formula, and bridges to `Quaternion.rotateVec` and
  `Quaternion.axisAngleQuat`.

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex`
  (Section 2.3 "Rotations in terms of Quaternions", lines 269–296, `arXiv:2111.05640v1`):
  - Right-handed pure frames, Eqs. (28)–(29), right multiplication, and 4D decomposition
    (lines 269–286): `IsRightHandedPureFrame`, `isRightHandedPureFrame_def`,
    `isRightHandedPureFrame_iff`, `IsRightHandedPureFrame.isUnitPure_v`, `..._u`, `..._w`,
    `IsRightHandedPureFrame.orthogonal_u_v`, `..._v_u`, `..._v_w`, `..._w_v`, `..._w_u`, `..._u_w`,
    `IsRightHandedPureFrame.inner_u_v`, `..._v_u`, `..._v_w`, `..._w_u`,
    `IsRightHandedPureFrame.u_mul_v`, `..._v_mul_u`, `..._u_mul_w`, `..._w_mul_u`, `..._w_mul_v`,
    `..._v_mul_w`, `isRightHandedPureFrame_basisJ_basisK_basisI`, `..._basisI_basisJ_basisK`,
    `..._basisK_basisI_basisJ`, `IsRightHandedPureFrame.cos_add_sin_smul_mul_v`, `..._mul_w`,
    `..._mul_vw_comb`, `IsRightHandedPureFrame.quatLeftMul_mem_span_vw`,
    `one_mul_cos_add_sin_smul`, `mul_cos_add_sin_smul_self_of_isUnitPure`,
    `one_add_smul_mul_cos_add_sin_smul_of_isUnitPure`,
    `quatRightMul_mem_span_one_unitPure_of_isUnitPure`,
    `IsRightHandedPureFrame.v_mul_cos_add_sin_smul`, `..._w_mul_cos_add_sin_smul`,
    `..._vw_comb_mul_cos_add_sin_smul`, `IsRightHandedPureFrame.quatRightMul_mem_span_vw`,
    `IsRightHandedPureFrame.isQuatOrthogonal_planes`, `IsRightHandedPureFrame.eq_plane_decomp`.
  - Eq. (30) (``) spatial rotation and `SpatialRotation` bridges (lines 288–296):
    `quatConjRot`, `quatConjRot_def`, `quatConjRot_apply`,
    `quatConjRot_eq_quatRightMul_quatLeftMul`, `quatConjRot_eq_mul_star`,
    `inv_cos_add_sin_smul_real_of_isUnitPure`,
    `one_add_smul_mul_inv_cos_add_sin_smul_of_isUnitPure`,
    `IsRightHandedPureFrame.vw_comb_mul_inv_cos_add_sin_smul`,
    `quatConjRot_one_add_smul_of_isUnitPure`, `quatConjRot_one_of_isUnitPure`,
    `quatConjRot_self_of_isUnitPure`, `IsRightHandedPureFrame.quatConjRot_one_add_smul`,
    `IsRightHandedPureFrame.quatConjRot_vw_comb`, `..._v`, `..._w`,
    `quatConjRot_ofVec_eq_ofVec_rotateVec`, `axisAngleQuat_vecPart_eq_cos_add_sin`,
    `quatConjRot_axisAngleQuat_ofVec`, `norm_vecPart_of_isUnitPure`,
    `vecPart_quatConjRot_eq_rotateVec_vecPart`,
    `vecPart_quatConjRot_cos_add_sin_smul_eq_rotateVec_axisAngleQuat`.
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Right-handed orthogonal pure frames, plane rotations, and 4D decomposition -/

section RightHandedPureFrame

/-- A triple `(v, w, u)` of real quaternions forms a right-handed, mutually orthogonal system of
unit pure quaternions with `u * v = w` if `v` and `u` are orthogonal unit pure quaternions and
`w = u * v`. -/
def IsRightHandedPureFrame (v w u : ℍ[ℝ]) : Prop :=
  v.IsUnitPure ∧ u.IsUnitPure ∧ IsQuatOrthogonal u v ∧ w = u * v

/-- Explicit defining equivalence for `IsRightHandedPureFrame`. -/
theorem isRightHandedPureFrame_def (v w u : ℍ[ℝ]) :
    IsRightHandedPureFrame v w u ↔
      v.IsUnitPure ∧ u.IsUnitPure ∧ IsQuatOrthogonal u v ∧ w = u * v := by rfl

/-- Characterization of `IsRightHandedPureFrame`. -/
@[simp, grind =]
theorem isRightHandedPureFrame_iff {v w u : ℍ[ℝ]} :
    IsRightHandedPureFrame v w u ↔
      v.IsUnitPure ∧ u.IsUnitPure ∧ IsQuatOrthogonal u v ∧ w = u * v := by rfl

/-- In a right-handed pure frame `(v, w, u)`, `v` is a unit pure quaternion. -/
theorem IsRightHandedPureFrame.isUnitPure_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : v.IsUnitPure := h.1

/-- In a right-handed pure frame `(v, w, u)`, `u` is a unit pure quaternion. -/
theorem IsRightHandedPureFrame.isUnitPure_u {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : u.IsUnitPure := h.2.1

/-- In a right-handed pure frame `(v, w, u)`, `u` and `v` are orthogonal. -/
theorem IsRightHandedPureFrame.orthogonal_u_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : IsQuatOrthogonal u v := h.2.2.1

/-- In a right-handed pure frame `(v, w, u)`, `v` and `u` are orthogonal. -/
theorem IsRightHandedPureFrame.orthogonal_v_u {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : IsQuatOrthogonal v u := h.orthogonal_u_v.symm

/-- In a right-handed pure frame `(v, w, u)`, `⟪u, v⟫ = 0`. -/
theorem IsRightHandedPureFrame.inner_u_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : ⟪u, v⟫ = 0 :=
  isQuatOrthogonal_iff_inner_eq_zero.mp h.orthogonal_u_v

/-- In a right-handed pure frame `(v, w, u)`, `⟪v, u⟫ = 0`. -/
theorem IsRightHandedPureFrame.inner_v_u {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : ⟪v, u⟫ = 0 :=
  isQuatOrthogonal_iff_inner_eq_zero.mp h.orthogonal_v_u

/-- Defining product relation `u * v = w` in a right-handed pure frame. -/
theorem IsRightHandedPureFrame.u_mul_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : u * v = w := h.2.2.2.symm

/-- Anti-commutation relation `v * u = -w` in a right-handed pure frame. -/
theorem IsRightHandedPureFrame.v_mul_u {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : v * u = -w := by
  have hanti : u * v = -v * u :=
    (h.isUnitPure_u.isPure.inner_eq_zero_iff_mul_eq_neg_mul h.isUnitPure_v.isPure).mp h.inner_u_v
  rw [neg_mul] at hanti; rw [← h.u_mul_v, hanti, neg_neg]

/-- In a right-handed pure frame `(v, w, u)`, `w` is a unit pure quaternion. -/
theorem IsRightHandedPureFrame.isUnitPure_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : w.IsUnitPure := by
  rw [isUnitPure_iff, ← h.u_mul_v]
  refine ⟨?_, ?_⟩
  · have h0 : (u * star v).re = 0 := isQuatOrthogonal_iff.mp h.orthogonal_u_v
    rwa [h.isUnitPure_v.isPure.star_eq_neg, mul_neg, re_neg, neg_eq_zero] at h0
  · rw [map_mul, h.isUnitPure_u.normSq_eq_one, h.isUnitPure_v.normSq_eq_one, mul_one]

/-- Product relation `u * w = -v` in a right-handed pure frame. -/
theorem IsRightHandedPureFrame.u_mul_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : u * w = -v := by
  rw [← h.u_mul_v, ← mul_assoc, ← sq, h.isUnitPure_u.sq_eq_neg_one, neg_one_mul]

/-- Product relation `w * u = v` in a right-handed pure frame. -/
theorem IsRightHandedPureFrame.w_mul_u {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : w * u = v := by
  have h1 : w * u = -(v * u) * u := by rw [h.v_mul_u, neg_neg]
  rw [h1, neg_mul, mul_assoc, ← sq, h.isUnitPure_u.sq_eq_neg_one, mul_neg, mul_one, neg_neg]

/-- Product relation `w * v = -u` in a right-handed pure frame. -/
theorem IsRightHandedPureFrame.w_mul_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : w * v = -u := by
  rw [← h.u_mul_v, mul_assoc, ← sq, h.isUnitPure_v.sq_eq_neg_one, mul_neg, mul_one]

/-- Product relation `v * w = u` in a right-handed pure frame. -/
theorem IsRightHandedPureFrame.v_mul_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : v * w = u := by
  rw [← h.u_mul_v, ← mul_assoc, h.v_mul_u, neg_mul, h.w_mul_v, neg_neg]

/-- In a right-handed pure frame `(v, w, u)`, `v` and `w` are orthogonal. -/
theorem IsRightHandedPureFrame.orthogonal_v_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : IsQuatOrthogonal v w := by
  rw [← h.u_mul_v]; exact isQuatOrthogonal_mul_left_of_isUnitPure h.isUnitPure_u v

/-- In a right-handed pure frame `(v, w, u)`, `w` and `v` are orthogonal. -/
theorem IsRightHandedPureFrame.orthogonal_w_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : IsQuatOrthogonal w v := h.orthogonal_v_w.symm

/-- In a right-handed pure frame `(v, w, u)`, `w` and `u` are orthogonal. -/
theorem IsRightHandedPureFrame.orthogonal_w_u {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : IsQuatOrthogonal w u := by
  rw [isQuatOrthogonal_iff, h.isUnitPure_u.isPure.star_eq_neg, mul_neg, h.w_mul_u, re_neg,
    h.isUnitPure_v.isPure.re_eq_zero, neg_zero]

/-- In a right-handed pure frame `(v, w, u)`, `u` and `w` are orthogonal. -/
theorem IsRightHandedPureFrame.orthogonal_u_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : IsQuatOrthogonal u w := h.orthogonal_w_u.symm

/-- In a right-handed pure frame `(v, w, u)`, `⟪v, w⟫ = 0`. -/
theorem IsRightHandedPureFrame.inner_v_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : ⟪v, w⟫ = 0 :=
  isQuatOrthogonal_iff_inner_eq_zero.mp h.orthogonal_v_w

/-- In a right-handed pure frame `(v, w, u)`, `⟪w, u⟫ = 0`. -/
theorem IsRightHandedPureFrame.inner_w_u {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) : ⟪w, u⟫ = 0 :=
  isQuatOrthogonal_iff_inner_eq_zero.mp h.orthogonal_w_u

/-- Standard basis right-handed pure frame `(basisJ ℝ, basisK ℝ, basisI ℝ)`. -/
theorem isRightHandedPureFrame_basisJ_basisK_basisI :
    IsRightHandedPureFrame (basisJ ℝ) (basisK ℝ) (basisI ℝ) := by
  refine ⟨isUnitPure_basisJ, isUnitPure_basisI, ?_, basisI_mul_basisJ.symm⟩
  rw [isQuatOrthogonal_iff]; simp

/-- Standard basis right-handed pure frame `(basisI ℝ, basisJ ℝ, basisK ℝ)`. -/
theorem isRightHandedPureFrame_basisI_basisJ_basisK :
    IsRightHandedPureFrame (basisI ℝ) (basisJ ℝ) (basisK ℝ) := by
  refine ⟨isUnitPure_basisI, isUnitPure_basisK, ?_, basisK_mul_basisI.symm⟩
  rw [isQuatOrthogonal_iff]; simp

/-- Standard basis right-handed pure frame `(basisK ℝ, basisI ℝ, basisJ ℝ)`. -/
theorem isRightHandedPureFrame_basisK_basisI_basisJ :
    IsRightHandedPureFrame (basisK ℝ) (basisI ℝ) (basisJ ℝ) := by
  refine ⟨isUnitPure_basisK, isUnitPure_basisJ, ?_, basisJ_mul_basisK.symm⟩
  rw [isQuatOrthogonal_iff]; simp

/-- Left multiplication of `v` by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` in a right-handed pure
frame `(v, w, u)`. -/
theorem IsRightHandedPureFrame.cos_add_sin_smul_mul_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ : ℝ) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * v = Real.cos θ • v + Real.sin θ • w := by
  rw [cos_add_sin_smul_mul, h.u_mul_v]

/-- Left multiplication of `w` by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` in a right-handed pure
frame `(v, w, u)`. -/
theorem IsRightHandedPureFrame.cos_add_sin_smul_mul_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ : ℝ) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * w = -Real.sin θ • v + Real.cos θ • w := by
  rw [cos_add_sin_smul_mul, h.u_mul_w, smul_neg, neg_smul, add_comm]

/-- Left multiplication by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` rotates `a • v + b • w`
counterclockwise through angle `θ`. -/
theorem IsRightHandedPureFrame.cos_add_sin_smul_mul_vw_comb {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ a b : ℝ) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * (a • v + b • w) =
      (a * Real.cos θ - b * Real.sin θ) • v + (a * Real.sin θ + b * Real.cos θ) • w := by
  rw [← h.u_mul_v]; exact cos_add_sin_smul_mul_plane_comb_of_isUnitPure h.isUnitPure_u θ a b v

/-- Invariance of `Submodule.span ℝ ({v, w} : Set ℍ[ℝ])` under `quatLeftMul` by
`(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`. -/
theorem IsRightHandedPureFrame.quatLeftMul_mem_span_vw {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ : ℝ) {y : ℍ[ℝ]}
    (hy : y ∈ Submodule.span ℝ ({v, w} : Set ℍ[ℝ])) :
    quatLeftMul ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) y ∈
      Submodule.span ℝ ({v, w} : Set ℍ[ℝ]) := by
  rw [← h.u_mul_v] at hy ⊢; exact quatLeftMul_mem_span_pair_of_isUnitPure h.isUnitPure_u θ v hy

/-- Right multiplication of `1 : ℍ[ℝ]` by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`. -/
theorem one_mul_cos_add_sin_smul (u : ℍ[ℝ]) (θ : ℝ) :
    (1 : ℍ[ℝ]) * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) =
      Real.cos θ • (1 : ℍ[ℝ]) + Real.sin θ • u := by ext <;> simp

/-- Right multiplication of unit pure `u` by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`. -/
theorem mul_cos_add_sin_smul_self_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) :
    u * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) =
      -Real.sin θ • (1 : ℍ[ℝ]) + Real.cos θ • u := by
  rw [mul_add, mul_coe_eq_smul, Algebra.mul_smul_comm, ← sq, hu.sq_eq_neg_one, smul_neg, neg_smul,
    add_comm]

/-- Right multiplication by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` rotates `a • (1 : ℍ[ℝ]) + b • u`
counterclockwise through angle `θ` for unit pure `u`. -/
theorem one_add_smul_mul_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure)
    (θ a b : ℝ) :
    (a • (1 : ℍ[ℝ]) + b • u) * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) =
      (a * Real.cos θ - b * Real.sin θ) • (1 : ℍ[ℝ]) +
        (a * Real.sin θ + b * Real.cos θ) • u := by
  rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul_cos_add_sin_smul,
    mul_cos_add_sin_smul_self_of_isUnitPure hu]
  module

/-- Invariance of `Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ])` under `quatRightMul` by
`(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` for unit pure `u`. -/
theorem quatRightMul_mem_span_one_unitPure_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ)
    {y : ℍ[ℝ]} (hy : y ∈ Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ])) :
    quatRightMul ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) y ∈
      Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ]) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [quatRightMul_apply, one_add_smul_mul_cos_add_sin_smul_of_isUnitPure hu]
  exact Submodule.mem_span_pair.mpr ⟨a * Real.cos θ - b * Real.sin θ,
    a * Real.sin θ + b * Real.cos θ, rfl⟩

/-- Right multiplication of `v` by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` in a right-handed pure
frame `(v, w, u)`. -/
theorem IsRightHandedPureFrame.v_mul_cos_add_sin_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ : ℝ) :
    v * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) = Real.cos θ • v - Real.sin θ • w := by
  rw [mul_add, mul_coe_eq_smul, Algebra.mul_smul_comm, h.v_mul_u, smul_neg, sub_eq_add_neg]

/-- Right multiplication of `w` by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` in a right-handed pure
frame `(v, w, u)`. -/
theorem IsRightHandedPureFrame.w_mul_cos_add_sin_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ : ℝ) :
    w * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) = Real.sin θ • v + Real.cos θ • w := by
  rw [mul_add, mul_coe_eq_smul, Algebra.mul_smul_comm, h.w_mul_u, add_comm]

/-- Right multiplication by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` rotates `a • v + b • w`
clockwise through angle `θ` (counterclockwise through `-θ`). -/
theorem IsRightHandedPureFrame.vw_comb_mul_cos_add_sin_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ a b : ℝ) :
    (a • v + b • w) * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) =
      (a * Real.cos θ + b * Real.sin θ) • v + (-a * Real.sin θ + b * Real.cos θ) • w := by
  rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, h.v_mul_cos_add_sin_smul,
    h.w_mul_cos_add_sin_smul]
  module

/-- Invariance of `Submodule.span ℝ ({v, w} : Set ℍ[ℝ])` under `quatRightMul` by
`(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`. -/
theorem IsRightHandedPureFrame.quatRightMul_mem_span_vw {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ : ℝ) {y : ℍ[ℝ]}
    (hy : y ∈ Submodule.span ℝ ({v, w} : Set ℍ[ℝ])) :
    quatRightMul ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) y ∈
      Submodule.span ℝ ({v, w} : Set ℍ[ℝ]) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [quatRightMul_apply, h.vw_comb_mul_cos_add_sin_smul]
  exact Submodule.mem_span_pair.mpr ⟨a * Real.cos θ + b * Real.sin θ,
    -a * Real.sin θ + b * Real.cos θ, rfl⟩

/-- Orthogonality of any element in the `(1, u)` scalar-axis plane and any element in the `(v, w)`
pure plane for a right-handed pure frame `(v, w, u)`. -/
theorem IsRightHandedPureFrame.isQuatOrthogonal_planes {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (a b c d : ℝ) :
    IsQuatOrthogonal (a • (1 : ℍ[ℝ]) + b • u) (c • v + d • w) := by
  rw [isQuatOrthogonal_iff_inner_eq_zero, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have h1v : ⟪(1 : ℍ[ℝ]), v⟫ = 0 := by
    simpa only [coe_one] using h.isUnitPure_v.isPure.inner_coe_left 1
  have h1w : ⟪(1 : ℍ[ℝ]), w⟫ = 0 := by
    simpa only [coe_one] using h.isUnitPure_w.isPure.inner_coe_left 1
  have huw : ⟪u, w⟫ = 0 := isQuatOrthogonal_iff_inner_eq_zero.mp h.orthogonal_u_w
  rw [h1v, h1w, h.inner_u_v, huw]; ring

private lemma frame_coord_decomp (x₁ x₂ x₃ u₁ u₂ u₃ v₁ v₂ v₃ : ℝ)
    (hNu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) (hNv : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = 1)
    (hD : u₁ * v₁ + u₂ * v₂ + u₃ * v₃ = 0) :
    x₁ = (x₁ * u₁ + x₂ * u₂ + x₃ * u₃) * u₁ + (x₁ * v₁ + x₂ * v₂ + x₃ * v₃) * v₁ +
      (x₁ * (u₂ * v₃ - u₃ * v₂) + x₂ * (u₃ * v₁ - u₁ * v₃) + x₃ * (u₁ * v₂ - u₂ * v₁)) *
        (u₂ * v₃ - u₃ * v₂) := by
  linear_combination
    (-x₁ * (v₂ ^ 2 + v₃ ^ 2) + x₂ * v₁ * v₂ + x₃ * v₁ * v₃) * hNu +
    (-x₁ * (1 - u₁ ^ 2) + x₂ * u₁ * u₂ + x₃ * u₁ * u₃) * hNv +
    (x₁ * (u₂ * v₂ + u₃ * v₃ - u₁ * v₁) - x₂ * (u₁ * v₂ + u₂ * v₁) -
      x₃ * (u₁ * v₃ + u₃ * v₁)) * hD

/-- Four-dimensional orthogonal plane decomposition of `x : ℍ[ℝ]` into its `(1, u)` and `(v, w)`
plane projections: `x = (⟪x, 1⟫ • 1 + ⟪x, u⟫ • u) + (⟪x, v⟫ • v + ⟪x, w⟫ • w)`. -/
theorem IsRightHandedPureFrame.eq_plane_decomp {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (x : ℍ[ℝ]) :
    x = (⟪x, (1 : ℍ[ℝ])⟫ • (1 : ℍ[ℝ]) + ⟪x, u⟫ • u) + (⟪x, v⟫ • v + ⟪x, w⟫ • w) := by
  have hu_re : u.re = 0 := h.isUnitPure_u.isPure.re_eq_zero
  have hv_re : v.re = 0 := h.isUnitPure_v.isPure.re_eq_zero
  have hw_re : w.re = 0 := h.isUnitPure_w.isPure.re_eq_zero
  have hNu : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    rw [← h.isUnitPure_u.isPure.normSq_eq_imI_sq_add_imJ_sq_add_imK_sq,
      h.isUnitPure_u.normSq_eq_one]
  have hNv : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
    rw [← h.isUnitPure_v.isPure.normSq_eq_imI_sq_add_imJ_sq_add_imK_sq,
      h.isUnitPure_v.normSq_eq_one]
  have hD : u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK = 0 := by
    have h0 := h.inner_u_v; rwa [inner_eq_re_mul_add, hu_re, hv_re, zero_mul, zero_add] at h0
  have hwI : w.imI = u.imJ * v.imK - u.imK * v.imJ := by
    rw [← h.u_mul_v, imI_mul, hu_re, hv_re]; ring
  have hwJ : w.imJ = u.imK * v.imI - u.imI * v.imK := by
    rw [← h.u_mul_v, imJ_mul, hu_re, hv_re]; ring
  have hwK : w.imK = u.imI * v.imJ - u.imJ * v.imI := by
    rw [← h.u_mul_v, imK_mul, hu_re, hv_re]; ring
  ext
  · simp [inner_eq_re_mul_add, hu_re, hv_re, hw_re]
  · simp only [inner_eq_re_mul_add, re_one, imI_one, imJ_one, imK_one, hu_re, hv_re, hw_re,
      imI_add, imI_smul, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, hwI, hwJ, hwK]
    linear_combination frame_coord_decomp x.imI x.imJ x.imK u.imI u.imJ u.imK v.imI v.imJ v.imK
      hNu hNv hD
  · simp only [inner_eq_re_mul_add, re_one, imI_one, imJ_one, imK_one, hu_re, hv_re, hw_re,
      imJ_add, imJ_smul, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, hwI, hwJ, hwK]
    linear_combination frame_coord_decomp x.imJ x.imK x.imI u.imJ u.imK u.imI v.imJ v.imK v.imI
      (by linear_combination hNu) (by linear_combination hNv) (by linear_combination hD)
  · simp only [inner_eq_re_mul_add, re_one, imI_one, imJ_one, imK_one, hu_re, hv_re, hw_re,
      imK_add, imK_smul, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, hwI, hwJ, hwK]
    linear_combination frame_coord_decomp x.imK x.imI x.imJ u.imK u.imI u.imJ v.imK v.imI v.imJ
      (by linear_combination hNu) (by linear_combination hNv) (by linear_combination hD)

end RightHandedPureFrame

/-! ### 2. Three-dimensional spatial rotation `quatConjRot` and `SpatialRotation` bridges -/

section SpatialRotationInH

/-- Conjugation rotation map sending `x` to `q * x * q⁻¹` on real quaternions `ℍ[ℝ]`. -/
noncomputable def quatConjRot (q x : ℍ[ℝ]) : ℍ[ℝ] := q * x * q⁻¹

/-- Explicit defining formula for `quatConjRot`. -/
theorem quatConjRot_def (q x : ℍ[ℝ]) : quatConjRot q x = q * x * q⁻¹ := by rfl

/-- Evaluation of `quatConjRot` as two-sided conjugation `q * x * q⁻¹`. -/
@[simp, grind =]
theorem quatConjRot_apply (q x : ℍ[ℝ]) : quatConjRot q x = q * x * q⁻¹ := by rfl

/-- `quatConjRot q` is the composition of left multiplication `quatLeftMul q` followed by right
multiplication `quatRightMul q⁻¹`. -/
theorem quatConjRot_eq_quatRightMul_quatLeftMul (q x : ℍ[ℝ]) :
    quatConjRot q x = quatRightMul q⁻¹ (quatLeftMul q x) := by
  rw [quatConjRot_apply, quatRightMul_apply, quatLeftMul_apply]

private lemma inv_eq_star_of_normSq_eq_one {q : ℍ[ℝ]} (hq : q.normSq = 1) : q⁻¹ = star q := by
  rw [inv_def, hq, inv_one, one_smul]

/-- For a unit real quaternion (`q.normSq = 1`), `quatConjRot q x = q * x * star q`. -/
theorem quatConjRot_eq_mul_star {q : ℍ[ℝ]} (hq : q.normSq = 1) (x : ℍ[ℝ]) :
    quatConjRot q x = q * x * star q := by
  rw [quatConjRot_apply, inv_eq_star_of_normSq_eq_one hq]

/-- For any unit pure quaternion `u : ℍ[ℝ]` (`u.IsUnitPure`) and angle `θ : ℝ`, the inverse of
`(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` is `(Real.cos (-θ) : ℍ[ℝ]) + Real.sin (-θ) • u`. -/
theorem inv_cos_add_sin_smul_real_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)⁻¹ =
      (Real.cos (-θ) : ℍ[ℝ]) + Real.sin (-θ) • u := by
  rw [inv_eq_star_of_normSq_eq_one (normSq_cos_add_sin_smul_real_of_isUnitPure hu θ),
    star_cos_add_sin_smul_real_of_isUnitPure hu, Real.cos_neg, Real.sin_neg, neg_smul,
    sub_eq_add_neg]

/-- Right multiplication by `((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)⁻¹` rotates elements
`a • (1 : ℍ[ℝ]) + b • u` clockwise through angle `θ` for unit pure `u`. -/
theorem one_add_smul_mul_inv_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure)
    (θ a b : ℝ) :
    (a • (1 : ℍ[ℝ]) + b • u) * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)⁻¹ =
      (a * Real.cos θ + b * Real.sin θ) • (1 : ℍ[ℝ]) +
        (-a * Real.sin θ + b * Real.cos θ) • u := by
  rw [inv_cos_add_sin_smul_real_of_isUnitPure hu,
    one_add_smul_mul_cos_add_sin_smul_of_isUnitPure hu (-θ), Real.cos_neg, Real.sin_neg]
  module

/-- Right multiplication by `((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)⁻¹` rotates elements
`a • v + b • w` counterclockwise through angle `θ` in a right-handed pure frame `(v, w, u)`. -/
theorem IsRightHandedPureFrame.vw_comb_mul_inv_cos_add_sin_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ a b : ℝ) :
    (a • v + b • w) * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)⁻¹ =
      (a * Real.cos θ - b * Real.sin θ) • v +
        (a * Real.sin θ + b * Real.cos θ) • w := by
  rw [inv_cos_add_sin_smul_real_of_isUnitPure h.isUnitPure_u,
    h.vw_comb_mul_cos_add_sin_smul (-θ), Real.cos_neg, Real.sin_neg]
  module

/-- Conjugation `quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)` fixes every element
`a • (1 : ℍ[ℝ]) + b • u` in the `(1, u)` axis plane for unit pure `u`. -/
theorem quatConjRot_one_add_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ a b : ℝ) :
    quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) (a • (1 : ℍ[ℝ]) + b • u) =
      a • (1 : ℍ[ℝ]) + b • u := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [quatConjRot_apply, cos_add_sin_smul_mul_one_add_smul_of_isUnitPure hu,
    one_add_smul_mul_inv_cos_add_sin_smul_of_isUnitPure hu]
  have h1 : (a * Real.cos θ - b * Real.sin θ) * Real.cos θ +
      (a * Real.sin θ + b * Real.cos θ) * Real.sin θ = a := by linear_combination a * hcs
  have h2 : -(a * Real.cos θ - b * Real.sin θ) * Real.sin θ +
      (a * Real.sin θ + b * Real.cos θ) * Real.cos θ = b := by linear_combination b * hcs
  rw [h1, h2]

/-- Conjugation `quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)` fixes `1 : ℍ[ℝ]` for unit pure
`u`. -/
theorem quatConjRot_one_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) :
    quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) 1 = 1 := by
  simpa using quatConjRot_one_add_smul_of_isUnitPure hu θ 1 0

/-- Conjugation `quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)` fixes the rotation axis `u`
for unit pure `u`. -/
theorem quatConjRot_self_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) :
    quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) u = u := by
  simpa using quatConjRot_one_add_smul_of_isUnitPure hu θ 0 1

/-- In a right-handed pure frame `(v, w, u)`, conjugation by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`
fixes every element `a • (1 : ℍ[ℝ]) + b • u` in the `(1, u)` axis plane. -/
theorem IsRightHandedPureFrame.quatConjRot_one_add_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ a b : ℝ) :
    quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) (a • (1 : ℍ[ℝ]) + b • u) =
      a • (1 : ℍ[ℝ]) + b • u :=
  quatConjRot_one_add_smul_of_isUnitPure h.isUnitPure_u θ a b

/-- In a right-handed pure frame `(v, w, u)`, conjugation by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`
rotates elements `a • v + b • w` in the orthogonal pure plane counterclockwise through the double
angle `2 * θ`. -/
theorem IsRightHandedPureFrame.quatConjRot_vw_comb {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ a b : ℝ) :
    quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) (a • v + b • w) =
      (a * Real.cos (2 * θ) - b * Real.sin (2 * θ)) • v +
        (a * Real.sin (2 * θ) + b * Real.cos (2 * θ)) • w := by
  rw [quatConjRot_apply, h.cos_add_sin_smul_mul_vw_comb, h.vw_comb_mul_inv_cos_add_sin_smul,
    Real.cos_two_mul' θ, Real.sin_two_mul θ]
  module

/-- In a right-handed pure frame `(v, w, u)`, conjugation by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`
sends `v` to `Real.cos (2 * θ) • v + Real.sin (2 * θ) • w`. -/
theorem IsRightHandedPureFrame.quatConjRot_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ : ℝ) :
    quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) v =
      Real.cos (2 * θ) • v + Real.sin (2 * θ) • w := by
  simpa using h.quatConjRot_vw_comb θ 1 0

/-- In a right-handed pure frame `(v, w, u)`, conjugation by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`
sends `w` to `-Real.sin (2 * θ) • v + Real.cos (2 * θ) • w`. -/
theorem IsRightHandedPureFrame.quatConjRot_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ : ℝ) :
    quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) w =
      -Real.sin (2 * θ) • v + Real.cos (2 * θ) • w := by
  simpa using h.quatConjRot_vw_comb θ 0 1

/-- For any unit quaternion `q : ℍ[ℝ]` (`q.normSq = 1`) and vector `v : EuclideanSpace ℝ (Fin 3)`,
conjugation `quatConjRot q` on `ofVec v` agrees with `ofVec (rotateVec q v)`. -/
theorem quatConjRot_ofVec_eq_ofVec_rotateVec {q : ℍ[ℝ]} (hq : q.normSq = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatConjRot q (ofVec v) = ofVec (rotateVec q v) := by
  rw [quatConjRot_eq_mul_star hq, ofVec_rotateVec]

/-- For a unit pure quaternion `u : ℍ[ℝ]` (`u.IsUnitPure`) and half-angle `θ : ℝ`, the canonical
axis-angle quaternion `axisAngleQuat u.vecPart θ` equals `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`. -/
theorem axisAngleQuat_vecPart_eq_cos_add_sin {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) :
    axisAngleQuat u.vecPart θ = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • u := by
  rw [eq_coe_re_add_ofVec_vecPart (axisAngleQuat u.vecPart θ), re_axisAngleQuat,
    vecPart_axisAngleQuat, ofVec_smul, ofVec_vecPart, ← hu.isPure.eq_im]

/-- Conjugation by `axisAngleQuat u.vecPart θ` for unit pure `u` acts on `ofVec v` as
`ofVec (rotateVec (axisAngleQuat u.vecPart θ) v)`. -/
theorem quatConjRot_axisAngleQuat_ofVec {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatConjRot (axisAngleQuat u.vecPart θ) (ofVec v) =
      ofVec (rotateVec (axisAngleQuat u.vecPart θ) v) := by
  have hq : (axisAngleQuat u.vecPart θ).normSq = 1 := by
    rw [axisAngleQuat_vecPart_eq_cos_add_sin hu, normSq_cos_add_sin_smul_real_of_isUnitPure hu]
  exact quatConjRot_ofVec_eq_ofVec_rotateVec hq v

/-- The Euclidean vector part `u.vecPart` of a unit pure quaternion `u : ℍ[ℝ]` has unit norm. -/
theorem norm_vecPart_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) : ‖u.vecPart‖ = 1 := by
  have hsq : ‖u.vecPart‖ ^ 2 = 1 := by
    rw [← normSq_ofVec, ofVec_vecPart, ← hu.isPure.eq_im, hu.normSq_eq_one]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsqrt

/-- For any unit quaternion `q` (`q.normSq = 1`) and `x : ℍ[ℝ]`, the vector part of
`quatConjRot q x` equals `rotateVec q x.vecPart`. -/
theorem vecPart_quatConjRot_eq_rotateVec_vecPart {q : ℍ[ℝ]} (hq : q.normSq = 1) (x : ℍ[ℝ]) :
    (quatConjRot q x).vecPart = rotateVec q x.vecPart := by
  have hx : quatConjRot q x = x.re • (1 : ℍ[ℝ]) + ofVec (rotateVec q x.vecPart) := by
    conv_lhs => rw [quatConjRot_eq_mul_star hq, eq_coe_re_add_ofVec_vecPart x]
    rw [mul_add, add_mul, mul_coe_eq_smul, Algebra.smul_mul_assoc, self_mul_star, hq, coe_one,
      ofVec_rotateVec]
  rw [hx, vecPart_add, vecPart_smul, vecPart_one, smul_zero, zero_add, vecPart_ofVec]

/-- For unit pure `u` (`u.IsUnitPure`), conjugation by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`
rotates the vector part `x.vecPart` of any `x : ℍ[ℝ]` about the unit axis `u.vecPart` through the
double angle `2 * θ` via `rotateVec (axisAngleQuat u.vecPart θ)`. -/
theorem vecPart_quatConjRot_cos_add_sin_smul_eq_rotateVec_axisAngleQuat {u : ℍ[ℝ]}
    (hu : u.IsUnitPure) (θ : ℝ) (x : ℍ[ℝ]) :
    (quatConjRot ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) x).vecPart =
      rotateVec (axisAngleQuat u.vecPart θ) x.vecPart := by
  rw [← axisAngleQuat_vecPart_eq_cos_add_sin hu,
    vecPart_quatConjRot_eq_rotateVec_vecPart
      (normSq_axisAngleQuat (norm_vecPart_of_isUnitPure hu) θ)]

end SpatialRotationInH

end Papers.arxiv_2111_05640

end
