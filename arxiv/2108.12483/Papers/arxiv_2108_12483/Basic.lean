module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnna Farnham, Thomas C. Hull, Aubrey
   Rumbolt, "Rigid folding equations of degree-6 origami vertices", arXiv:2108.12483v2,
   https://arxiv.org/abs/2108.12483, DOI: https://doi.org/10.1098/rspa.2022.0051. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OptimalSubalgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rigid Folding Foundations: `SO(3)` Crease Rotations, `F(ρ) = I₃`, and Weierstrass Identities

Foundational geometric and trigonometric infrastructure for single-vertex rigid origami
(`arXiv:2108.12483v2`, Section 2):

1. **Right-handed `SO(3)` coordinate and crease rotations**: `rotX`, `rotZ`, and
   `creaseRot θ ρ = rotZ θ * rotX ρ * rotZ (-θ)` built on
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ` via `LieAlgebra.Orthogonal.rotAxis`, with entrywise
   formulas, matrix-vector actions, and axis-fixation properties.
2. **Single-vertex crease patterns, rigid folded states, and Belcastro--Hull closure**:
   `CreasePattern n` (positive sector angles summing to `2π`), `planarSector` and
   `planarSectorInterior` in `EuclideanSpace ℝ (Fin 2)`, piecewise-isometric non-self-intersecting
   folded maps `IsRigidFoldedState P ρ f` into `EuclideanSpace ℝ (Fin 3)`, configuration space
   `InConfigSpace P ρ`, and the Belcastro--Hull theorem `F(ρ) = I₃`
   (`belcastroHullProduct_eq_one_of_isRigidFoldedState`).
3. **Weierstrass and half-angle identities**: rational `tan(θ/2)` formulas for `cos θ`, `sin θ`,
   and tangent addition/subtraction identities.

## Main declarations

- `Papers.arxiv_2108_12483.rotX`, `rotZ`, `creaseRot`, `coe_rotX_apply`, `coe_rotZ_apply`,
  `rotX_mulVec`, `rotZ_mulVec`, `rotZ_mulVec_xyVec`, `creaseRot_mulVec_xyVec`.
- `Papers.arxiv_2108_12483.CreasePattern`, `creaseAngle`, `planarDir`, `xyVec`, `xyUnitVec`,
  `embedXY`, `applySO3`, `planarSector`, `planarSectorInterior`, `IsRigidFoldedState`,
  `InConfigSpace`, `belcastroHullProduct`, `creaseRotProduct`,
  `creaseRotProduct_eq_belcastroHullProduct`, `belcastroHullProduct_eq_one_of_isRigidFoldedState`.
- `Papers.arxiv_2108_12483.cos_eq_weierstrass`, `sin_eq_weierstrass`, `cos_two_mul_arctan`,
  `sin_two_mul_arctan`, `tan_add_div_two`, `tan_sub_div_two`.

## Source correspondence

Section 2 of `FHR-degree-6-origami-2.tex` (``):
- Rigid folded state and configuration space `\mathcal{C}(G)`: `CreasePattern`, `planarSector`,
  `planarSectorInterior`, `IsRigidFoldedState`, `InConfigSpace`.
- `` (Belcastro--Hull closure): `belcastroHullProduct`, `creaseRotProduct`,
  `creaseRotProduct_eq_belcastroHullProduct`, `belcastroHullProduct_eq_one_of_isRigidFoldedState`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix LieAlgebra.Orthogonal

/-! ### 1. Right-handed 3D coordinate rotations and crease rotations in `SO(3)` -/

/-- Right-handed rotation by `θ` radians about the `x`-axis in `SO(3)`. -/
noncomputable def rotX (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotAxis 0 (-θ)

/-- Definitional unfolding of `rotX`. -/
theorem rotX_def (θ : ℝ) : rotX θ = rotAxis 0 (-θ) := (rfl)

/-- Right-handed rotation by `θ` radians about the `z`-axis in `SO(3)`. -/
noncomputable def rotZ (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotAxis 2 (-θ)

/-- Definitional unfolding of `rotZ`. -/
theorem rotZ_def (θ : ℝ) : rotZ θ = rotAxis 2 (-θ) := (rfl)

/-- Matrix entries of `(rotX θ : Matrix (Fin 3) (Fin 3) ℝ)`. -/
@[simp]
theorem coe_rotX_apply (θ : ℝ) (i j : Fin 3) :
    ((rotX θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j =
      match i, j with
      | 0, 0 => 1 | 1, 1 => Real.cos θ | 1, 2 => -Real.sin θ
      | 2, 1 => Real.sin θ | 2, 2 => Real.cos θ | _, _ => 0 := by
  rw [rotX_def, coe_rotAxis_zero_idx]
  have hcol : rotMat0 (-θ) i j = (rotMat0 (-θ) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec_single]
  rw [hcol, rotMat0_mulVec]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]

/-- Matrix entries of `(rotZ θ : Matrix (Fin 3) (Fin 3) ℝ)`. -/
@[simp]
theorem coe_rotZ_apply (θ : ℝ) (i j : Fin 3) :
    ((rotZ θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j =
      match i, j with
      | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ
      | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ | 2, 2 => 1 | _, _ => 0 := by
  rw [rotZ_def, coe_rotAxis_two_idx]
  have hcol : rotMat2 (-θ) i j = (rotMat2 (-θ) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec_single]
  rw [hcol, rotMat2_mulVec]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]

/-- Rotation by `0` about the `x`-axis is the identity. -/
@[simp]
theorem rotX_zero : rotX 0 = 1 := by
  rw [rotX_def, neg_zero, rotAxis_zero]

/-- Rotation by `0` about the `z`-axis is the identity. -/
@[simp]
theorem rotZ_zero : rotZ 0 = 1 := by
  rw [rotZ_def, neg_zero, rotAxis_zero]

/-- Additivity of `x`-axis rotations in `SO(3)`. -/
theorem rotX_add (a b : ℝ) : rotX (a + b) = rotX a * rotX b := by
  rw [rotX_def, neg_add, rotAxis_add]; rfl

/-- Additivity of `z`-axis rotations in `SO(3)`. -/
theorem rotZ_add (a b : ℝ) : rotZ (a + b) = rotZ a * rotZ b := by
  rw [rotZ_def, neg_add, rotAxis_add]; rfl

/-- Inverse of `rotX θ` is `rotX (-θ)`. -/
@[simp]
theorem rotX_neg (θ : ℝ) : rotX (-θ) = (rotX θ)⁻¹ := by
  refine mul_eq_one_iff_eq_inv.mp ?_
  rw [← rotX_add, neg_add_cancel, rotX_zero]

/-- Inverse of `rotZ θ` is `rotZ (-θ)`. -/
@[simp]
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)⁻¹ := by
  refine mul_eq_one_iff_eq_inv.mp ?_
  rw [← rotZ_add, neg_add_cancel, rotZ_zero]

/-- Full rotation by `2π` about the `x`-axis is the identity. -/
@[simp]
theorem rotX_two_pi : rotX (2 * Real.pi) = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.cos_two_pi, Real.sin_two_pi]

/-- Full rotation by `2π` about the `z`-axis is the identity. -/
@[simp]
theorem rotZ_two_pi : rotZ (2 * Real.pi) = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.cos_two_pi, Real.sin_two_pi]

/-- Periodicity of `rotZ` by `2π`. -/
@[simp]
theorem rotZ_add_two_pi (θ : ℝ) : rotZ (θ + 2 * Real.pi) = rotZ θ := by
  rw [rotZ_add, rotZ_two_pi, mul_one]

/-- Periodicity of `rotZ` by `-2π`. -/
@[simp]
theorem rotZ_sub_two_pi (θ : ℝ) : rotZ (θ - 2 * Real.pi) = rotZ θ := by
  rw [sub_eq_add_neg, rotZ_add, rotZ_neg, rotZ_two_pi, inv_one, mul_one]

/-- Action of `rotX θ` on a vector in `Fin 3 → ℝ`. -/
@[simp]
theorem rotX_mulVec (θ : ℝ) (v : Fin 3 → ℝ) :
    ((rotX θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
      ![v 0, Real.cos θ * v 1 - Real.sin θ * v 2,
        Real.sin θ * v 1 + Real.cos θ * v 2] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- Action of `rotZ θ` on a vector in `Fin 3 → ℝ`. -/
@[simp]
theorem rotZ_mulVec (θ : ℝ) (v : Fin 3 → ℝ) :
    ((rotZ θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
      ![Real.cos θ * v 0 - Real.sin θ * v 1,
        Real.sin θ * v 0 + Real.cos θ * v 1, v 2] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- Rotation in `SO(3)` by folding angle `ρ` about the `xy`-plane ray at planar angle `θ`. -/
noncomputable def creaseRot (θ ρ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotZ θ * rotX ρ * rotZ (-θ)

/-- Definitional unfolding of `creaseRot`. -/
theorem creaseRot_def (θ ρ : ℝ) : creaseRot θ ρ = rotZ θ * rotX ρ * rotZ (-θ) := (rfl)

/-- Zero folding angle yields the identity rotation. -/
@[simp]
theorem creaseRot_zero_angle (θ : ℝ) : creaseRot θ 0 = 1 := by
  rw [creaseRot_def, rotX_zero, mul_one, rotZ_neg, mul_inv_cancel]

/-- A crease along the positive `x`-axis (`θ = 0`) rotates by `rotX ρ`. -/
@[simp]
theorem creaseRot_zero_dir (ρ : ℝ) : creaseRot 0 ρ = rotX ρ := by
  rw [creaseRot_def, neg_zero, rotZ_zero, one_mul, mul_one]

/-- Additivity in the folding angle for rotations about a fixed crease ray. -/
theorem creaseRot_add_angle (θ ρ₁ ρ₂ : ℝ) :
    creaseRot θ (ρ₁ + ρ₂) = creaseRot θ ρ₁ * creaseRot θ ρ₂ := by
  simp only [creaseRot_def, rotX_add, mul_assoc]
  have hcancel : rotZ (-θ) * (rotZ θ * (rotX ρ₂ * rotZ (-θ))) = rotX ρ₂ * rotZ (-θ) := by
    rw [← mul_assoc (rotZ (-θ)) (rotZ θ), rotZ_neg, inv_mul_cancel, one_mul]
  rw [hcancel]

/-- Inverse of `creaseRot θ ρ` is `creaseRot θ (-ρ)`. -/
@[simp]
theorem creaseRot_neg_angle (θ ρ : ℝ) : creaseRot θ (-ρ) = (creaseRot θ ρ)⁻¹ := by
  refine mul_eq_one_iff_eq_inv.mp ?_
  rw [← creaseRot_add_angle, neg_add_cancel, creaseRot_zero_angle]

/-- Periodicity of `creaseRot` in `θ` by `2π`. -/
@[simp]
theorem creaseRot_add_dir_two_pi (θ ρ : ℝ) : creaseRot (θ + 2 * Real.pi) ρ = creaseRot θ ρ := by
  simp only [creaseRot_def, rotZ_add_two_pi, neg_add, ← sub_eq_add_neg, rotZ_sub_two_pi]

/-- Unit vector in `Fin 3 → ℝ` along the `xy`-plane ray at angle `θ`. -/
noncomputable def xyVec (θ : ℝ) : Fin 3 → ℝ := ![Real.cos θ, Real.sin θ, 0]

/-- Definitional unfolding of `xyVec`. -/
theorem xyVec_def (θ : ℝ) : xyVec θ = ![Real.cos θ, Real.sin θ, 0] := (rfl)

/-- Coordinate evaluations of `xyVec`. -/
@[simp] theorem xyVec_zero (θ : ℝ) : xyVec θ 0 = Real.cos θ := by rw [xyVec_def]; rfl
/-- Coordinate evaluations of `xyVec`. -/
@[simp] theorem xyVec_one (θ : ℝ) : xyVec θ 1 = Real.sin θ := by rw [xyVec_def]; rfl
/-- Coordinate evaluations of `xyVec`. -/
@[simp] theorem xyVec_two (θ : ℝ) : xyVec θ 2 = 0 := by rw [xyVec_def]; rfl

/-- Rotating `xyVec θ` about the `z`-axis by `α` gives `xyVec (θ + α)`. -/
theorem rotZ_mulVec_xyVec (α θ : ℝ) :
    ((rotZ α : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        xyVec θ = xyVec (θ + α) := by
  ext i; fin_cases i <;> simp [xyVec_def, Real.cos_add, Real.sin_add] <;> ring

/-- `creaseRot θ ρ` fixes the crease direction vector `xyVec θ`. -/
@[simp]
theorem creaseRot_mulVec_xyVec (θ ρ : ℝ) :
    ((creaseRot θ ρ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        xyVec θ = xyVec θ := by
  rw [creaseRot_def, Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, rotZ_mulVec_xyVec, add_neg_cancel]
  have h0 : ((rotX ρ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      xyVec 0 = xyVec 0 := by
    ext i; fin_cases i <;> simp [xyVec_def]
  rw [h0, rotZ_mulVec_xyVec, zero_add]

/-! ### 2. Single-vertex crease patterns, rigid folded states, and Belcastro--Hull closure -/

/-- A single-vertex planar crease pattern with `n` sectors of positive angles summing to `2π`. -/
@[ext]
structure CreasePattern (n : ℕ) where
  /-- Planar sector angle between crease `i` and crease `i + 1` in counterclockwise order. -/
  sectorAngle : Fin n → ℝ
  /-- Every sector angle is strictly positive. -/
  sectorAngle_pos : ∀ i : Fin n, 0 < sectorAngle i
  /-- Sector angles around an interior vertex sum to `2π`. -/
  sum_sectorAngle : ∑ i : Fin n, sectorAngle i = 2 * Real.pi

/-- Cumulative planar angle `θ_i = ∑_{j < i} α_j` of the `i`-th crease ray around the origin,
with `c₀` along the positive `x`-axis (`θ₀ = 0`). -/
noncomputable def creaseAngle {n : ℕ} (P : CreasePattern n) (i : Fin n) : ℝ :=
  ∑ j : Fin n, if j.1 < i.1 then P.sectorAngle j else 0

/-- Definitional unfolding of `creaseAngle`. -/
theorem creaseAngle_def {n : ℕ} (P : CreasePattern n) (i : Fin n) :
    creaseAngle P i = ∑ j : Fin n, if j.1 < i.1 then P.sectorAngle j else 0 := (rfl)

/-- The initial crease `0` lies along angle `0`. -/
@[simp]
theorem creaseAngle_zero {n : ℕ} [NeZero n] (P : CreasePattern n) : creaseAngle P 0 = 0 := by
  simp [creaseAngle_def]

/-- Cumulative angle step:
`creaseAngle P ⟨k + 1, _⟩ = creaseAngle P ⟨k, _⟩ + P.sectorAngle ⟨k, _⟩`. -/
theorem creaseAngle_succ {n : ℕ} (P : CreasePattern n) {k : ℕ} (hk : k + 1 < n) :
    creaseAngle P ⟨k + 1, hk⟩ =
      creaseAngle P ⟨k, Nat.lt_of_succ_lt hk⟩ + P.sectorAngle ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp only [creaseAngle_def]
  calc ∑ j : Fin n, (if j.1 < k + 1 then P.sectorAngle j else 0)
      = ∑ j : Fin n, ((if j.1 < k then P.sectorAngle j else 0) +
          (if j = ⟨k, Nat.lt_of_succ_lt hk⟩ then P.sectorAngle j else 0)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : j.1 < k
        · have hne : j ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun h ↦ by
            have hv : j.1 = k := congrArg Fin.val h; omega
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : j.1 = k
          · have hj : j = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext heq
            simp [hj]
          · have hn : ¬ j.1 < k + 1 := by omega
            have hne : j ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun h ↦
              heq (congrArg Fin.val h)
            simp [hlt, hn, hne]
    _ = (∑ j : Fin n, if j.1 < k then P.sectorAngle j else 0) +
          P.sectorAngle ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        rw [Finset.sum_add_distrib]; simp

/-- The last cumulative angle plus the last sector angle equals `2π`. -/
theorem creaseAngle_last_add {n : ℕ} [NeZero n] (P : CreasePattern n) :
    creaseAngle P ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ +
      P.sectorAngle ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ = 2 * Real.pi := by
  rw [creaseAngle_def, ← P.sum_sectorAngle]
  have hpos : 0 < n := NeZero.pos n
  calc (∑ j : Fin n, if j.1 < n - 1 then P.sectorAngle j else 0) +
        P.sectorAngle ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩
      = ∑ j : Fin n, ((if j.1 < n - 1 then P.sectorAngle j else 0) +
          (if j = ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩ then P.sectorAngle j else 0)) := by
        rw [Finset.sum_add_distrib]; simp
    _ = ∑ j : Fin n, P.sectorAngle j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjlt : j.1 < n := j.2
        rcases lt_trichotomy j.1 (n - 1) with hlt | heq | hgt
        · have hne : j ≠ ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩ := fun h ↦ by
            have hv : j.1 = n - 1 := congrArg Fin.val h; omega
          simp [hlt, hne]
        · have hj : j = ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩ := Fin.ext heq
          simp [hj]
        · exfalso; omega

/-- Unit vector in `EuclideanSpace ℝ (Fin 2)` at planar polar angle `θ`. -/
noncomputable def planarDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `planarDir`. -/
theorem planarDir_def (θ : ℝ) : planarDir θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := (rfl)

/-- Coordinate evaluation of `planarDir`. -/
@[simp] theorem planarDir_apply_zero (θ : ℝ) : (planarDir θ) 0 = Real.cos θ := by
  rw [planarDir_def]; rfl

/-- Coordinate evaluation of `planarDir`. -/
@[simp] theorem planarDir_apply_one (θ : ℝ) : (planarDir θ) 1 = Real.sin θ := by
  rw [planarDir_def]; rfl

/-- `planarDir θ` has unit Euclidean norm. -/
@[simp]
theorem norm_planarDir (θ : ℝ) : ‖planarDir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Unit vector in `EuclideanSpace ℝ (Fin 3)` along the `xy`-plane ray at angle `θ`. -/
noncomputable def xyUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (xyVec θ)

/-- Isometric linear embedding of `EuclideanSpace ℝ (Fin 2)` into the `xy`-plane
of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def embedXY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0, p 1, 0]

/-- Definitional unfolding of `embedXY`. -/
theorem embedXY_def (p : EuclideanSpace ℝ (Fin 2)) :
    embedXY p = WithLp.toLp 2 ![p 0, p 1, 0] := (rfl)

/-- Action of `Q ∈ SO(3)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def applySO3 (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)

/-- Definitional unfolding of `applySO3`. -/
theorem applySO3_def (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    applySO3 Q v = WithLp.toLp 2 ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) := (rfl)

/-- `embedXY` preserves Euclidean norms. -/
@[simp]
theorem norm_embedXY (p : EuclideanSpace ℝ (Fin 2)) : ‖embedXY p‖ = ‖p‖ := by
  simp [EuclideanSpace.norm_eq, embedXY_def, Fin.sum_univ_three, Fin.sum_univ_two]

/-- `embedXY` as an `ℝ`-linear map. -/
noncomputable def embedXYLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := embedXY
  map_add' p q := by ext i; fin_cases i <;> simp [embedXY_def]
  map_smul' r p := by ext i; fin_cases i <;> simp [embedXY_def]

/-- `embedXY` is an isometry. -/
theorem isometry_embedXY : Isometry embedXY :=
  AddMonoidHomClass.isometry_of_norm embedXYLinear norm_embedXY

/-- Every `Q ∈ SO(3)` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem norm_applySO3 (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖applySO3 Q v‖ = ‖v‖ := by
  have hQTQ : (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 := Q.2.1.1
  have hsq : ∑ i : Fin 3, ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) i ^ 2 =
      ∑ i : Fin 3, v.ofLp i ^ 2 := by
    have hvec : (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp =
        v.ofLp ᵥ* (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
      have h := Matrix.mulVec_transpose (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ v.ofLp
      simpa using h
    have hdot : dotProduct ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)
        ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) = dotProduct v.ofLp v.ofLp := by
      calc dotProduct ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)
              ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)
          = ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) ᵥ* (Q : Matrix (Fin 3) (Fin 3) ℝ) ⬝ᵥ
              v.ofLp := Matrix.dotProduct_mulVec _ _ _
        _ = (v.ofLp ᵥ* (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) ᵥ* (Q : Matrix (Fin 3) (Fin 3) ℝ) ⬝ᵥ
              v.ofLp := by rw [hvec]
        _ = (v.ofLp ᵥ* ((Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ))) ⬝ᵥ
              v.ofLp := by rw [Matrix.vecMul_vecMul]
        _ = v.ofLp ⬝ᵥ v.ofLp := by rw [hQTQ, Matrix.vecMul_one]
    simpa [dotProduct, sq] using hdot
  simp only [EuclideanSpace.norm_eq, applySO3_def, Real.norm_eq_abs, sq_abs]
  rw [hsq]

/-- Linear map backing `applySO3 Q`. -/
noncomputable def applySO3Linear (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := applySO3 Q
  map_add' u v := by ext i; simp [applySO3_def, Matrix.mulVec_add]
  map_smul' r u := by ext i; simp [applySO3_def, Matrix.mulVec_smul]

/-- Every `Q ∈ SO(3)` induces an isometry on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isometry_applySO3 (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Isometry (applySO3 Q) :=
  AddMonoidHomClass.isometry_of_norm (applySO3Linear Q) (norm_applySO3 Q)

/-- Composition law for `applySO3`. -/
@[simp]
theorem applySO3_mul (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    applySO3 (Q₁ * Q₂) v = applySO3 Q₁ (applySO3 Q₂ v) := by
  ext i; simp [applySO3_def, Submonoid.coe_mul, Matrix.mulVec_mulVec]

/-- Identity law for `applySO3`. -/
@[simp]
theorem applySO3_one (v : EuclideanSpace ℝ (Fin 3)) : applySO3 1 v = v := by
  ext i; simp [applySO3_def]

/-- `embedXY` maps `0` to `0`. -/
@[simp]
theorem embedXY_zero : embedXY 0 = 0 := by
  ext i; fin_cases i <;> simp [embedXY_def]

/-- `embedXY` commutes with scalar multiplication. -/
@[simp]
theorem embedXY_smul (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    embedXY (r • p) = r • embedXY p :=
  embedXYLinear.map_smul r p

/-- `embedXY` commutes with addition. -/
@[simp]
theorem embedXY_add (p q : EuclideanSpace ℝ (Fin 2)) :
    embedXY (p + q) = embedXY p + embedXY q :=
  embedXYLinear.map_add p q

/-- `applySO3 Q` maps `0` to `0`. -/
@[simp]
theorem applySO3_zero (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    applySO3 Q 0 = 0 :=
  (applySO3Linear Q).map_zero

/-- `applySO3 Q` commutes with scalar multiplication. -/
@[simp]
theorem applySO3_smul (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    applySO3 Q (r • v) = r • applySO3 Q v :=
  (applySO3Linear Q).map_smul r v

/-- `applySO3 Q` commutes with addition. -/
@[simp]
theorem applySO3_add (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    applySO3 Q (u + v) = applySO3 Q u + applySO3 Q v :=
  (applySO3Linear Q).map_add u v

/-- Closed planar sector `S_i` between crease `i` and crease `i + 1`. -/
def planarSector {n : ℕ} (P : CreasePattern n) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ r : ℝ, 0 ≤ r ∧
    ∃ φ ∈ Set.Icc (creaseAngle P i) (creaseAngle P i + P.sectorAngle i),
      p = r • planarDir φ}

/-- Membership characterization for `planarSector`. -/
@[simp]
theorem mem_planarSector_iff {n : ℕ} (P : CreasePattern n) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarSector P i ↔ ∃ r : ℝ, 0 ≤ r ∧
      ∃ φ ∈ Set.Icc (creaseAngle P i) (creaseAngle P i + P.sectorAngle i),
        p = r • planarDir φ := Iff.rfl

/-- Open interior of sector `S_i` strictly away from the vertex and crease rays. -/
def planarSectorInterior {n : ℕ} (P : CreasePattern n) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ r : ℝ, 0 < r ∧
    ∃ φ ∈ Set.Ioo (creaseAngle P i) (creaseAngle P i + P.sectorAngle i),
      p = r • planarDir φ}

/-- Membership characterization for `planarSectorInterior`. -/
@[simp]
theorem mem_planarSectorInterior_iff {n : ℕ} (P : CreasePattern n) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarSectorInterior P i ↔ ∃ r : ℝ, 0 < r ∧
      ∃ φ ∈ Set.Ioo (creaseAngle P i) (creaseAngle P i + P.sectorAngle i),
        p = r • planarDir φ := Iff.rfl

/-- A continuous map `f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` is a
single-vertex rigid folded state of `P : CreasePattern n` with folding angles
`ρ : Fin n → ℝ` when:
1. every folding angle satisfies `-π ≤ ρ i ≤ π`;
2. `f` acts on each sector `S_i` by an orientation-preserving rigid isometry
   `applySO3 (frames i) ∘ embedXY`, where successive sector frames differ across crease `i` by
   `creaseRot (creaseAngle P i) (ρ i)`;
3. distinct sector interiors have disjoint folded images. -/
def IsRigidFoldedState {n : ℕ} [NeZero n] (P : CreasePattern n) (ρ : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Continuous f ∧ (∀ i : Fin n, ρ i ∈ Set.Icc (-Real.pi) Real.pi) ∧
    (∃ frames : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (∀ i : Fin n, frames i = frames (i - 1) * creaseRot (creaseAngle P i) (ρ i)) ∧
      (∀ i : Fin n, ∀ p ∈ planarSector P i, f p = applySO3 (frames i) (embedXY p))) ∧
    (∀ i j : Fin n, i ≠ j → Disjoint (f '' planarSectorInterior P i)
      (f '' planarSectorInterior P j))

/-- Definitional iff characterization of `IsRigidFoldedState`. -/
theorem isRigidFoldedState_iff {n : ℕ} [NeZero n] (P : CreasePattern n) (ρ : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsRigidFoldedState P ρ f ↔
      Continuous f ∧ (∀ i : Fin n, ρ i ∈ Set.Icc (-Real.pi) Real.pi) ∧
        (∃ frames : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (∀ i : Fin n, frames i = frames (i - 1) * creaseRot (creaseAngle P i) (ρ i)) ∧
          (∀ i : Fin n, ∀ p ∈ planarSector P i, f p = applySO3 (frames i) (embedXY p))) ∧
        (∀ i j : Fin n, i ≠ j → Disjoint (f '' planarSectorInterior P i)
          (f '' planarSectorInterior P j)) := Iff.rfl

/-- On every sector `S_i`, a rigid folded state preserves distances between all points of `S_i`. -/
theorem IsRigidFoldedState.dist_eq_on_sector {n : ℕ} [NeZero n] {P : CreasePattern n}
    {ρ : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsRigidFoldedState P ρ f) (i : Fin n) :
    ∀ p ∈ planarSector P i, ∀ q ∈ planarSector P i, dist (f p) (f q) = dist p q := by
  obtain ⟨_, _, ⟨frames, _, hsec⟩, _⟩ := hf
  intro p hp q hq
  rw [hsec i p hp, hsec i q hq]
  exact ((isometry_applySO3 (frames i)).comp isometry_embedXY).dist_eq p q

/-- The configuration space `InConfigSpace P` consists of folding angle tuples `ρ ∈ [-π, π]^n`
realized by at least one non-self-intersecting rigid folded state. -/
def InConfigSpace {n : ℕ} [NeZero n] (P : CreasePattern n) (ρ : Fin n → ℝ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), IsRigidFoldedState P ρ f

/-- Definitional iff characterization of `InConfigSpace`. -/
theorem inConfigSpace_iff {n : ℕ} [NeZero n] (P : CreasePattern n) (ρ : Fin n → ℝ) :
    InConfigSpace P ρ ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), IsRigidFoldedState P ρ f :=
  Iff.rfl

/-- Product of `creaseRot (creaseAngle P i) (ρ i)` around the vertex. -/
noncomputable def creaseRotProduct {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (List.ofFn fun i : Fin n ↦ creaseRot (creaseAngle P i) (ρ i)).prod

/-- Belcastro--Hull folding matrix product `F(ρ) = ∏_{i=0}^{n-1} R_x(ρ_i) R_z(α_i)` (`eq:R=I`). -/
noncomputable def belcastroHullProduct {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (List.ofFn fun i : Fin n ↦ rotX (ρ i) * rotZ (P.sectorAngle i)).prod

/-- Definitional unfolding of `creaseRotProduct`. -/
theorem creaseRotProduct_def {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) :
    creaseRotProduct P ρ = (List.ofFn fun i : Fin n ↦ creaseRot (creaseAngle P i) (ρ i)).prod :=
  (rfl)

/-- Definitional unfolding of `belcastroHullProduct`. -/
theorem belcastroHullProduct_def {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) :
    belcastroHullProduct P ρ =
      (List.ofFn fun i : Fin n ↦ rotX (ρ i) * rotZ (P.sectorAngle i)).prod := (rfl)

private noncomputable def foldCreaseList (θ₀ : ℝ) :
    List (ℝ × ℝ) → Matrix.specialOrthogonalGroup (Fin 3) ℝ
  | [] => 1
  | (α, ρ) :: rest => creaseRot θ₀ ρ * foldCreaseList (θ₀ + α) rest

private noncomputable def foldBelcastroList :
    List (ℝ × ℝ) → Matrix.specialOrthogonalGroup (Fin 3) ℝ
  | [] => 1
  | (α, ρ) :: rest => (rotX ρ * rotZ α) * foldBelcastroList rest

private lemma foldCreaseList_eq (θ₀ : ℝ) (l : List (ℝ × ℝ)) :
    foldCreaseList θ₀ l =
      rotZ θ₀ * foldBelcastroList l * rotZ (-(θ₀ + (l.map Prod.fst).sum)) := by
  induction l generalizing θ₀ with
  | nil => simp [foldCreaseList, foldBelcastroList]
  | cons hd rest ih =>
    rcases hd with ⟨α, ρ⟩
    simp only [foldCreaseList, foldBelcastroList, List.map_cons, List.sum_cons]
    rw [ih (θ₀ + α), creaseRot_def]
    have hmid : rotZ (-θ₀) * rotZ (θ₀ + α) = rotZ α := by
      rw [← rotZ_add, show -θ₀ + (θ₀ + α) = α by ring]
    calc (rotZ θ₀ * rotX ρ * rotZ (-θ₀)) *
          (rotZ (θ₀ + α) * foldBelcastroList rest * rotZ (-(θ₀ + α + (rest.map Prod.fst).sum)))
        = rotZ θ₀ * (rotX ρ * (rotZ (-θ₀) * rotZ (θ₀ + α)) * foldBelcastroList rest) *
            rotZ (-(θ₀ + (α + (rest.map Prod.fst).sum))) := by
          simp only [mul_assoc, add_assoc]
      _ = rotZ θ₀ * ((rotX ρ * rotZ α) * foldBelcastroList rest) *
            rotZ (-(θ₀ + (α + (rest.map Prod.fst).sum))) := by
          rw [hmid]

private lemma list_ofFn_eq_foldCrease {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (θ₀ : ℝ),
      θ₀ = ∑ j : Fin n, (if j.1 < n - k then P.sectorAngle j else 0) →
        (List.ofFn fun i : Fin k ↦
            creaseRot (creaseAngle P ⟨n - k + i.1, by omega⟩) (ρ ⟨n - k + i.1, by omega⟩)).prod =
          foldCreaseList θ₀ (List.ofFn fun i : Fin k ↦
            (P.sectorAngle ⟨n - k + i.1, by omega⟩, ρ ⟨n - k + i.1, by omega⟩)) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _; simp [foldCreaseList]
  | succ k ih =>
    intro hk θ₀ hθ₀
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, foldCreaseList]
    have hlt0 : n - (k + 1) < n := by omega
    have hidx0 : (⟨n - (k + 1) + (0 : Fin (k + 1)).1, by omega⟩ : Fin n) =
        ⟨n - (k + 1), hlt0⟩ := Fin.ext (by simp)
    have hangle0 : creaseAngle P ⟨n - (k + 1), hlt0⟩ = θ₀ := by
      rw [hθ₀, creaseAngle_def]
    have hstep : θ₀ + P.sectorAngle ⟨n - (k + 1), hlt0⟩ =
        ∑ j : Fin n, if j.1 < n - k then P.sectorAngle j else 0 := by
      rw [hθ₀]
      calc (∑ j : Fin n, if j.1 < n - (k + 1) then P.sectorAngle j else 0) +
            P.sectorAngle ⟨n - (k + 1), hlt0⟩
          = ∑ j : Fin n, ((if j.1 < n - (k + 1) then P.sectorAngle j else 0) +
              (if j = ⟨n - (k + 1), hlt0⟩ then P.sectorAngle j else 0)) := by
            rw [Finset.sum_add_distrib]; simp
        _ = ∑ j : Fin n, if j.1 < n - k then P.sectorAngle j else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hjlt : j.1 < n := j.2
            by_cases hlt1 : j.1 < n - (k + 1)
            · have hlt2 : j.1 < n - k := by omega
              have hne : j ≠ ⟨n - (k + 1), hlt0⟩ := fun h ↦ by
                have hv : j.1 = n - (k + 1) := congrArg Fin.val h; omega
              simp [hlt1, hlt2, hne]
            · by_cases heq : j.1 = n - (k + 1)
              · have hj : j = ⟨n - (k + 1), hlt0⟩ := Fin.ext heq
                subst hj
                have hn2 : n - (k + 1) < n - k := by omega
                simp [hn2]
              · have hne : j ≠ ⟨n - (k + 1), hlt0⟩ := fun h ↦ heq (congrArg Fin.val h)
                have hnlt2 : ¬ j.1 < n - k := by omega
                simp [hlt1, hne, hnlt2]
    have hidx : ∀ i : Fin k, n - (k + 1) + (i.1 + 1) = n - k + i.1 := fun i ↦ by omega
    have htail :
        (List.ofFn fun i : Fin k ↦
            creaseRot (creaseAngle P ⟨n - (k + 1) + i.succ.1, by omega⟩)
              (ρ ⟨n - (k + 1) + i.succ.1, by omega⟩)).prod =
          foldCreaseList (θ₀ + P.sectorAngle ⟨n - (k + 1), hlt0⟩)
            (List.ofFn fun i : Fin k ↦
              (P.sectorAngle ⟨n - (k + 1) + i.succ.1, by omega⟩,
               ρ ⟨n - (k + 1) + i.succ.1, by omega⟩)) := by
      have h1 : (fun i : Fin k ↦
            creaseRot (creaseAngle P ⟨n - (k + 1) + i.succ.1, by omega⟩)
              (ρ ⟨n - (k + 1) + i.succ.1, by omega⟩)) =
          (fun i : Fin k ↦
            creaseRot (creaseAngle P ⟨n - k + i.1, by omega⟩) (ρ ⟨n - k + i.1, by omega⟩)) := by
        funext i; simp only [Fin.val_succ, hidx i]
      have h2 : (fun i : Fin k ↦
            (P.sectorAngle ⟨n - (k + 1) + i.succ.1, by omega⟩,
             ρ ⟨n - (k + 1) + i.succ.1, by omega⟩)) =
          (fun i : Fin k ↦
            (P.sectorAngle ⟨n - k + i.1, by omega⟩, ρ ⟨n - k + i.1, by omega⟩)) := by
        funext i; simp only [Fin.val_succ, hidx i]
      rw [h1, h2]
      exact ih (by omega) _ hstep
    rw [hidx0, hangle0, htail]

private lemma list_ofFn_eq_foldBelcastro {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) :
    (List.ofFn fun i : Fin n ↦ rotX (ρ i) * rotZ (P.sectorAngle i)).prod =
      foldBelcastroList (List.ofFn fun i : Fin n ↦ (P.sectorAngle i, ρ i)) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ n),
      (List.ofFn fun i : Fin k ↦
          rotX (ρ ⟨n - k + i.1, by omega⟩) * rotZ (P.sectorAngle ⟨n - k + i.1, by omega⟩)).prod =
        foldBelcastroList (List.ofFn fun i : Fin k ↦
          (P.sectorAngle ⟨n - k + i.1, by omega⟩, ρ ⟨n - k + i.1, by omega⟩)) := by
    intro k; induction k with
    | zero => intro _; simp [foldBelcastroList]
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, foldBelcastroList]
      congr 1
      have hidx : ∀ i : Fin k, n - (k + 1) + (i.1 + 1) = n - k + i.1 := fun i ↦ by omega
      have h1 : (fun i : Fin k ↦
            rotX (ρ ⟨n - (k + 1) + i.succ.1, by omega⟩) *
              rotZ (P.sectorAngle ⟨n - (k + 1) + i.succ.1, by omega⟩)) =
          (fun i : Fin k ↦
            rotX (ρ ⟨n - k + i.1, by omega⟩) *
              rotZ (P.sectorAngle ⟨n - k + i.1, by omega⟩)) := by
        funext i; simp only [Fin.val_succ, hidx i]
      have h2 : (fun i : Fin k ↦
            (P.sectorAngle ⟨n - (k + 1) + i.succ.1, by omega⟩,
             ρ ⟨n - (k + 1) + i.succ.1, by omega⟩)) =
          (fun i : Fin k ↦
            (P.sectorAngle ⟨n - k + i.1, by omega⟩, ρ ⟨n - k + i.1, by omega⟩)) := by
        funext i; simp only [Fin.val_succ, hidx i]
      rw [h1, h2]
      exact ih (by omega)
  simpa using hgen n (le_refl n)

/-- Equivalence between the rotated-crease product `∏ R(c_i, ρ_i)` and the Belcastro--Hull
sector-angle product `F(ρ) = ∏ R_x(ρ_i) R_z(α_i)` (`eq:R=I`). -/
theorem creaseRotProduct_eq_belcastroHullProduct {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) :
    creaseRotProduct P ρ = belcastroHullProduct P ρ := by
  rw [creaseRotProduct_def, belcastroHullProduct_def]
  have hc := list_ofFn_eq_foldCrease P ρ n (le_refl n) 0 (by simp)
  have hb := list_ofFn_eq_foldBelcastro P ρ
  simp only [Nat.sub_self, zero_add] at hc
  have hsum : ((List.ofFn fun i : Fin n ↦ (P.sectorAngle i, ρ i)).map Prod.fst).sum =
      2 * Real.pi := by
    have hmap : (List.ofFn fun i : Fin n ↦ (P.sectorAngle i, ρ i)).map Prod.fst =
        List.ofFn P.sectorAngle := by
      simp [List.map_ofFn, Function.comp_def]
    rw [hmap, List.sum_ofFn, P.sum_sectorAngle]
  rw [hc, foldCreaseList_eq, hsum, zero_add, rotZ_zero, one_mul, rotZ_neg, rotZ_two_pi,
    inv_one, mul_one, ← hb]

private lemma list_prod_ofFn_snoc_mul {G : Type*} [Monoid G] (m : ℕ) (f : Fin (m + 1) → G) :
    (List.ofFn f).prod = (List.ofFn (fun i : Fin m ↦ f i.castSucc)).prod * f (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ f i.succ)]
    rw [List.ofFn_succ (f := fun i : Fin (m + 1) ↦ f i.castSucc), List.prod_cons, mul_assoc]
    rfl

/-- **Belcastro--Hull necessary condition (`eq:R=I`)**: every rigid folded state of a
single-vertex crease pattern satisfies `F(ρ) = I₃`. -/
theorem belcastroHullProduct_eq_one_of_isRigidFoldedState {n : ℕ} [NeZero n]
    {P : CreasePattern n} {ρ : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsRigidFoldedState P ρ f) :
    belcastroHullProduct P ρ = 1 := by
  rw [← creaseRotProduct_eq_belcastroHullProduct, creaseRotProduct_def]
  revert P ρ f hf
  cases n with
  | zero =>
    intro hP _ _ _
    exact absurd rfl (NeZero.ne 0)
  | succ m =>
    intro P ρ f hf
    obtain ⟨_, _, ⟨frames, hstep, _⟩, _⟩ := hf
    let lastIdx : Fin (m + 1) := Fin.last m
    have hprefix : ∀ (k : ℕ) (hk : k < m + 1),
        frames ⟨k, hk⟩ = frames lastIdx * (List.ofFn fun i : Fin (k + 1) ↦
          creaseRot (creaseAngle P ⟨i.1, by omega⟩) (ρ ⟨i.1, by omega⟩)).prod := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        have h0 : (0 : Fin (m + 1)) - 1 = lastIdx := by
          ext; simp [lastIdx]
        simpa [h0] using hstep 0
      | succ k ih =>
        intro hk
        have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
        have hprev : (⟨k + 1, hk⟩ : Fin (m + 1)) - 1 = ⟨k, hk'⟩ := by
          have hadd : (⟨k, hk'⟩ : Fin (m + 1)) + 1 = ⟨k + 1, hk⟩ := by
            ext; simp [Fin.add_def, Nat.mod_eq_of_lt hk]
          rw [← hadd, add_sub_cancel_right]
        have hprod := list_prod_ofFn_snoc_mul (k + 1) fun i : Fin (k + 2) ↦
          creaseRot (creaseAngle P ⟨i.1, by omega⟩) (ρ ⟨i.1, by omega⟩)
        simp only [Fin.val_castSucc, Fin.val_last] at hprod
        rw [hstep ⟨k + 1, hk⟩, hprev, ih hk', hprod, mul_assoc]
    have hlast := hprefix m (Nat.lt_succ_self m)
    have hcast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = lastIdx := rfl
    have hfull :
        (List.ofFn fun i : Fin (m + 1) ↦
            creaseRot (creaseAngle P ⟨i.1, by omega⟩) (ρ ⟨i.1, by omega⟩)).prod =
          (List.ofFn fun i : Fin (m + 1) ↦ creaseRot (creaseAngle P i) (ρ i)).prod := rfl
    rw [hcast, hfull] at hlast
    exact mul_left_cancel (a := frames lastIdx) (by simpa using hlast.symm)

/-! ### 3. Weierstrass and half-angle trigonometric identities -/

/-- Weierstrass substitution for `cos θ`: when `cos(θ / 2) ≠ 0`,
`cos θ = (1 - tan(θ / 2)^2) / (1 + tan(θ / 2)^2)`. -/
theorem cos_eq_weierstrass {θ : ℝ} (hc : Real.cos (θ / 2) ≠ 0) :
    Real.cos θ = (1 - Real.tan (θ / 2) ^ 2) / (1 + Real.tan (θ / 2) ^ 2) := by
  have hθ : θ = 2 * (θ / 2) := by ring
  conv_lhs => rw [hθ, Real.cos_two_mul']
  rw [Real.tan_eq_sin_div_cos]
  have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  field_simp [hc]
  calc (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) *
        (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2)
      = (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) * 1 := by rw [h1]
    _ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := mul_one _

/-- Weierstrass substitution for `sin θ`: when `cos(θ / 2) ≠ 0`,
`sin θ = 2 * tan(θ / 2) / (1 + tan(θ / 2)^2)`. -/
theorem sin_eq_weierstrass {θ : ℝ} (hc : Real.cos (θ / 2) ≠ 0) :
    Real.sin θ = 2 * Real.tan (θ / 2) / (1 + Real.tan (θ / 2) ^ 2) := by
  have hθ : θ = 2 * (θ / 2) := by ring
  conv_lhs => rw [hθ, Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos]
  have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  field_simp [hc]
  calc Real.sin (θ / 2) * (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2)
      = Real.sin (θ / 2) * 1 := by rw [h1]
    _ = Real.sin (θ / 2) := mul_one _

/-- Evaluation `cos (2 * arctan t) = (1 - t^2) / (1 + t^2)`. -/
theorem cos_two_mul_arctan (t : ℝ) : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hc : Real.cos (Real.arctan t) ≠ 0 := (Real.cos_arctan_pos t).ne'
  simpa using cos_eq_weierstrass (θ := 2 * Real.arctan t) (by simpa using hc)

/-- Evaluation `sin (2 * arctan t) = 2 * t / (1 + t^2)`. -/
theorem sin_two_mul_arctan (t : ℝ) : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  have hc : Real.cos (Real.arctan t) ≠ 0 := (Real.cos_arctan_pos t).ne'
  simpa using sin_eq_weierstrass (θ := 2 * Real.arctan t) (by simpa using hc)

/-- Tangent addition identity at half angles. -/
theorem tan_add_div_two {a b : ℝ} (ha : Real.cos (a / 2) ≠ 0) (hb : Real.cos (b / 2) ≠ 0)
    (hab : Real.cos ((a + b) / 2) ≠ 0) :
    Real.tan ((a + b) / 2) =
      (Real.tan (a / 2) + Real.tan (b / 2)) / (1 - Real.tan (a / 2) * Real.tan (b / 2)) := by
  rw [show (a + b) / 2 = a / 2 + b / 2 by ring] at hab ⊢
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.sin_add, Real.cos_add]
  have hden : Real.cos (a / 2) * Real.cos (b / 2) - Real.sin (a / 2) * Real.sin (b / 2) ≠ 0 := by
    simpa [Real.cos_add] using hab
  have hden2 : 1 - Real.sin (a / 2) / Real.cos (a / 2) *
      (Real.sin (b / 2) / Real.cos (b / 2)) ≠ 0 := by
    intro hz
    apply hden
    have h0 := congrArg (· * (Real.cos (a / 2) * Real.cos (b / 2))) hz
    have h1 : (1 - Real.sin (a / 2) / Real.cos (a / 2) *
        (Real.sin (b / 2) / Real.cos (b / 2))) *
        (Real.cos (a / 2) * Real.cos (b / 2)) =
        Real.cos (a / 2) * Real.cos (b / 2) - Real.sin (a / 2) * Real.sin (b / 2) := by
      field_simp [ha, hb]
    simpa [h1] using h0
  field_simp [ha, hb, hden, hden2]

/-- Tangent subtraction identity at half angles. -/
theorem tan_sub_div_two {a b : ℝ} (ha : Real.cos (a / 2) ≠ 0) (hb : Real.cos (b / 2) ≠ 0)
    (hab : Real.cos ((a - b) / 2) ≠ 0) :
    Real.tan ((a - b) / 2) =
      (Real.tan (a / 2) - Real.tan (b / 2)) / (1 + Real.tan (a / 2) * Real.tan (b / 2)) := by
  have hb' : Real.cos ((-b) / 2) ≠ 0 := by simpa [neg_div] using hb
  have hab' : Real.cos ((a + -b) / 2) ≠ 0 := by
    simpa [show (a + -b) / 2 = (a - b) / 2 by ring] using hab
  have h := tan_add_div_two ha hb' hab'
  have h1 : (a + -b) / 2 = (a - b) / 2 := by ring
  have h2 : (-b) / 2 = -(b / 2) := by ring
  rw [h1, h2, Real.tan_neg] at h
  simpa [sub_eq_add_neg] using h

end Papers.arxiv_2108_12483
