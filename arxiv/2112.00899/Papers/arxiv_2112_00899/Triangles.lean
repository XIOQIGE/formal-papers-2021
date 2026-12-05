module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Michael Hendriksen, Laurence
   Park, "On the enumeration of integer tetrahedra", arXiv:2112.00899,
   https://arxiv.org/abs/2112.00899. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Simplex

import PaperLib.Geometry.Euclidean.Tetrahedron
import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Tactic

/-!
# Integer Triangles, Enumeration, and Altitude Bounds

Formalization under standard Lean axioms of the integer-triangle foundations used throughout
East–Hendriksen–Park, *"On the enumeration of integer tetrahedra"* (`arXiv:2112.00899`):

1. **Genuine Euclidean carrier (`IntegerTriangle`)**: nondegenerate `2`-simplices in
   `EuclideanSpace ℝ (Fin 2)` with positive integer side lengths, congruence modulo affine
   isometries of `ℝ²` and vertex permutations (`TriangleCongruent`, `TriangleClass`), perimeter
   and diameter subspaces (`TriangleClassPerimeter`, `TriangleClassDiameter`), explicit coordinate
   realization of ordered side triples `1 ≤ a ≤ b ≤ c` with `c < a + b` (`OrderedIntegerTriangle`),
   and canonical equivalences between congruence classes and ordered triples.
2. **Perimeter and diameter enumeration**: Honsberger's nearest-integer theorem for integer
   triangles of perimeter `n`, proven via Ravi substitution into three-part integer partitions,
   together with the exact diameter count `⌊(d + 1)² / 4⌋`.
3. **Altitude bounds and sharp cases**: Heron's formula via the `2 × 2` Gram determinant, the
   strict universal lower bound `1 / √2 < h`, the bound `1 < h` when all sides are at least `2`,
   the exact identity `h² = 1 - 1 / (4d²)` on `(1, d, d)` triangles from a side of length `d`, and
   the sharp non-strict lower bound `√3 / 2 ≤ h` attained at `(1, 1, 1)`.

## Main declarations

- `IntegerTriangle`, `IntegerTriangle.side`, `IntegerTriangle.perimeter`,
  `IntegerTriangle.diameter`, `IntegerTriangle.minSide`
- `TriangleCongruent`, `TriangleClass`, `TriangleClassPerimeter`, `TriangleClassDiameter`
- `OrderedIntegerTriangle`, `OrderedIntegerTriangle.toIntegerTriangle`,
  `triangleClassEquivOrdered`, `triangleClassPerimeterEquiv`, `triangleClassDiameterEquiv`
- `honsbergerTarget`, `honsbergerCount`, `card_triangleClassPerimeter`,
  `card_triangleClassPerimeter_nearest_int`, `round_honsbergerTarget_eq_card`,
  `card_triangleClassDiameter`
- `altitude_gt_inv_sqrt_two`, `altitude_gt_one_of_two_le`, `height_sq_of_isosceles_one`,
  `isoscelesOneTriangle`, `sqrt_three_div_two_le_altitude`

## Source correspondence

- Section :
  - Theorem : `card_triangleClassPerimeter`,
    `card_triangleClassPerimeter_nearest_int`, `round_honsbergerTarget_eq_card`.
  - Diameter enumeration (OEIS A002620): `card_triangleClassDiameter`.
- Subsection :
  - Lemma : `altitude_gt_inv_sqrt_two`.
  - Remark : `altitude_gt_one_of_two_le`, `height_sq_of_isosceles_one`,
    `isoscelesOneTriangle`, `height_isoscelesOneTriangle_sq`, `sqrt_three_div_two_le_altitude`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00899

open scoped RealInnerProductSpace

/-! ### 1. Integer triangles, congruence classes, and ordered side triples -/

/-- A nondegenerate triangle in `ℝ²` whose side lengths are positive integers. -/
@[ext]
structure IntegerTriangle where
  /-- The underlying nondegenerate affine `2`-simplex in `ℝ²`. -/
  simplex : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  /-- Every pair of distinct vertices has positive integer Euclidean distance. -/
  sidePosInt : ∀ i j : Fin 3, i ≠ j →
    ∃ d : ℕ, 0 < d ∧ dist (simplex.points i) (simplex.points j) = (d : ℝ)

namespace IntegerTriangle

/-- The integer distance between vertices `i` and `j` of an integer triangle (`0` if `i = j`). -/
noncomputable def side (T : IntegerTriangle) (i j : Fin 3) : ℕ :=
  Nat.floor (dist (T.simplex.points i) (T.simplex.points j))

/-- Definitional unfolding of `IntegerTriangle.side`. -/
theorem side_def (T : IntegerTriangle) (i j : Fin 3) :
    T.side i j = Nat.floor (dist (T.simplex.points i) (T.simplex.points j)) := rfl

/-- The natural-number side length casts to the Euclidean distance between vertices. -/
@[simp, grind =]
theorem side_eq_dist (T : IntegerTriangle) (i j : Fin 3) :
    (T.side i j : ℝ) = dist (T.simplex.points i) (T.simplex.points j) := by
  rw [side_def]
  by_cases hij : i = j
  · subst hij; simp
  · obtain ⟨d, _, hd⟩ := T.sidePosInt i j hij
    rw [hd, Nat.floor_natCast]

/-- Self-distance on an integer triangle is `0`. -/
@[simp, grind =]
theorem side_self (T : IntegerTriangle) (i : Fin 3) : T.side i i = 0 := by
  simp [side_def]

/-- Side lengths between distinct vertices of an integer triangle are strictly positive. -/
theorem side_pos (T : IntegerTriangle) {i j : Fin 3} (hij : i ≠ j) : 0 < T.side i j := by
  obtain ⟨d, hdpos, hd⟩ := T.sidePosInt i j hij
  have hcast : (T.side i j : ℝ) = (d : ℝ) := by rw [T.side_eq_dist i j, hd]
  have heq : T.side i j = d := Nat.cast_injective hcast
  omega

/-- Side lengths are symmetric in the vertex indices. -/
theorem side_comm (T : IntegerTriangle) (i j : Fin 3) : T.side i j = T.side j i := by
  apply Nat.cast_injective (R := ℝ)
  rw [side_eq_dist, side_eq_dist, dist_comm]

/-- The perimeter of an integer triangle (sum of its three side lengths). -/
noncomputable def perimeter (T : IntegerTriangle) : ℕ :=
  T.side 0 1 + T.side 1 2 + T.side 2 0

/-- Definitional unfolding of `IntegerTriangle.perimeter`. -/
theorem perimeter_def (T : IntegerTriangle) :
    T.perimeter = T.side 0 1 + T.side 1 2 + T.side 2 0 := rfl

/-- The diameter of an integer triangle (maximum of its three side lengths). -/
noncomputable def diameter (T : IntegerTriangle) : ℕ :=
  max (T.side 0 1) (max (T.side 1 2) (T.side 2 0))

/-- Definitional unfolding of `IntegerTriangle.diameter`. -/
theorem diameter_def (T : IntegerTriangle) :
    T.diameter = max (T.side 0 1) (max (T.side 1 2) (T.side 2 0)) := rfl

/-- The shortest side length of an integer triangle. -/
noncomputable def minSide (T : IntegerTriangle) : ℕ :=
  min (T.side 0 1) (min (T.side 1 2) (T.side 2 0))

/-- Definitional unfolding of `IntegerTriangle.minSide`. -/
theorem minSide_def (T : IntegerTriangle) :
    T.minSide = min (T.side 0 1) (min (T.side 1 2) (T.side 2 0)) := rfl

/-- Base case `(0, 1, 2)` of Heron's squared-area identity via the `2 × 2` Gram determinant. -/
private lemma sixteen_mul_volume_sq_base {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) :
    16 * t.volume ^ 2 =
      let a := dist (t.points 1) (t.points 2)
      let b := dist (t.points 0) (t.points 2)
      let c := dist (t.points 0) (t.points 1)
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  let v : Fin 2 → V := fun k ↦ t.points k.succ -ᵥ t.points 0
  have hgram : (Matrix.gram ℝ v).det = 4 * t.volume ^ 2 := by
    have hdet := Affine.Simplex.det_gram_eq_factorial_mul_volume_sq t
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hdet
    nlinarith [hdet]
  rw [Matrix.det_fin_two] at hgram
  simp only [Matrix.gram_apply] at hgram
  have hv0 : ⟪v 0, v 0⟫ = dist (t.points 1) (t.points 0) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V]; rfl
  have hv1 : ⟪v 1, v 1⟫ = dist (t.points 2) (t.points 0) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V]; rfl
  have hv01 : 2 * ⟪v 0, v 1⟫ =
      dist (t.points 1) (t.points 0) ^ 2 + dist (t.points 2) (t.points 0) ^ 2 -
        dist (t.points 1) (t.points 2) ^ 2 := by
    have hsub : v 0 - v 1 = t.points 1 -ᵥ t.points 2 := by simp [v]
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, hsub]
    dsimp only [v]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← dist_eq_norm_vsub V, ← sq]
    ring
  have h16 : 16 * t.volume ^ 2 =
      4 * (⟪v 0, v 0⟫ * ⟪v 1, v 1⟫) - (2 * ⟪v 0, v 1⟫) ^ 2 := by
    have hsym : ⟪v 1, v 0⟫ = ⟪v 0, v 1⟫ := real_inner_comm (v 0) (v 1)
    calc
      16 * t.volume ^ 2 = 4 * (4 * t.volume ^ 2) := by ring
      _ = 4 * (⟪v 0, v 0⟫ * ⟪v 1, v 1⟫ - ⟪v 0, v 1⟫ * ⟪v 0, v 1⟫) := by
            rw [← hgram, hsym]
      _ = 4 * (⟪v 0, v 0⟫ * ⟪v 1, v 1⟫) - (2 * ⟪v 0, v 1⟫) ^ 2 := by ring
  rw [h16, hv0, hv1, hv01, dist_comm (t.points 1) (t.points 0),
    dist_comm (t.points 2) (t.points 0)]
  dsimp only
  ring

/-- Heron's squared-area identity for any Euclidean triangle in terms of its side lengths. -/
private lemma sixteen_mul_volume_sq_general {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃)
    (h₂₃ : i₂ ≠ i₃) :
    16 * t.volume ^ 2 =
      let a := dist (t.points i₂) (t.points i₃)
      let b := dist (t.points i₁) (t.points i₃)
      let c := dist (t.points i₁) (t.points i₂)
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  rw [sixteen_mul_volume_sq_base t]
  dsimp only
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h₁₂ h₁₃ h₂₃ ⊢
  all_goals try exact (h₁₂ rfl).elim
  all_goals try exact (h₁₃ rfl).elim
  all_goals try exact (h₂₃ rfl).elim
  all_goals
    (try rw [dist_comm (t.points 1) (t.points 0)]);
    (try rw [dist_comm (t.points 2) (t.points 0)]);
    (try rw [dist_comm (t.points 2) (t.points 1)]);
    ring

/-- Strict triangle inequality for the integer side lengths of any integer triangle. -/
theorem side_lt_add (T : IntegerTriangle) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    T.side i k < T.side i j + T.side j k := by
  have hvol_pos : 0 < 16 * T.simplex.volume ^ 2 := by positivity
  have hheron := sixteen_mul_volume_sq_general T.simplex hij hik hjk
  rw [hheron] at hvol_pos
  set a : ℝ := dist (T.simplex.points j) (T.simplex.points k)
  set b : ℝ := dist (T.simplex.points i) (T.simplex.points k)
  set c : ℝ := dist (T.simplex.points i) (T.simplex.points j)
  have ha_pos : 0 < a := by
    dsimp [a]; rw [← T.side_eq_dist j k]; exact Nat.cast_pos.mpr (T.side_pos hjk)
  have hb_pos : 0 < b := by
    dsimp [b]; rw [← T.side_eq_dist i k]; exact Nat.cast_pos.mpr (T.side_pos hik)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [← T.side_eq_dist i j]; exact Nat.cast_pos.mpr (T.side_pos hij)
  by_contra hle
  push Not at hle
  have hle_real : (T.side i j : ℝ) + (T.side j k : ℝ) ≤ (T.side i k : ℝ) := by
    exact_mod_cast hle
  rw [T.side_eq_dist i j, T.side_eq_dist j k, T.side_eq_dist i k] at hle_real
  have hca : c + a ≤ b := hle_real
  have hf1 : 0 < a + b + c := by linarith
  have hf2 : 0 < a + b - c := by linarith
  have hf3 : a - b + c ≤ 0 := by linarith
  have hf4 : 0 < -a + b + c := by linarith
  have h12 : 0 ≤ (a + b + c) * (a + b - c) := mul_nonneg hf1.le hf2.le
  have h123 : (a + b + c) * (a + b - c) * (a - b + c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h12 hf3
  have hprod : (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h123 hf4.le
  linarith

end IntegerTriangle

/-- Two integer triangles are congruent if an affine isometry of `ℝ²` maps the vertices of one
onto a permutation of the vertices of the other. -/
def TriangleCongruent (T₁ T₂ : IntegerTriangle) : Prop :=
  ∃ (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin 3)),
    ∀ i : Fin 3, f (T₁.simplex.points i) = T₂.simplex.points (σ i)

/-- Definitional unfolding of `TriangleCongruent`. -/
theorem triangleCongruent_def (T₁ T₂ : IntegerTriangle) :
    TriangleCongruent T₁ T₂ ↔
      ∃ (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin 3)),
        ∀ i : Fin 3, f (T₁.simplex.points i) = T₂.simplex.points (σ i) := Iff.rfl

/-- `TriangleCongruent` is reflexive. -/
theorem triangleCongruent_refl (T : IntegerTriangle) : TriangleCongruent T T :=
  ⟨AffineIsometryEquiv.refl ℝ _, 1, fun _ ↦ rfl⟩

/-- `TriangleCongruent` is symmetric. -/
theorem triangleCongruent_symm {T₁ T₂ : IntegerTriangle} (h : TriangleCongruent T₁ T₂) :
    TriangleCongruent T₂ T₁ := by
  rcases h with ⟨f, σ, hmap⟩
  refine ⟨f.symm, σ.symm, fun j ↦ ?_⟩
  have hj := hmap (σ.symm j)
  rw [σ.apply_symm_apply] at hj
  rw [← hj, f.symm_apply_apply]

/-- `TriangleCongruent` is transitive. -/
theorem triangleCongruent_trans {T₁ T₂ T₃ : IntegerTriangle}
    (h₁₂ : TriangleCongruent T₁ T₂) (h₂₃ : TriangleCongruent T₂ T₃) :
    TriangleCongruent T₁ T₃ := by
  rcases h₁₂ with ⟨f₁, σ₁, h1⟩
  rcases h₂₃ with ⟨f₂, σ₂, h2⟩
  refine ⟨f₁.trans f₂, σ₂ * σ₁, fun i ↦ ?_⟩
  change f₂ (f₁ (T₁.simplex.points i)) = T₃.simplex.points (σ₂ (σ₁ i))
  rw [h1 i, h2 (σ₁ i)]

/-- `TriangleCongruent` is an equivalence relation on `IntegerTriangle`. -/
theorem triangleCongruent_equivalence : Equivalence TriangleCongruent :=
  ⟨triangleCongruent_refl, triangleCongruent_symm, triangleCongruent_trans⟩

/-- Congruence of integer triangles is equivalent to equality of side lengths up to a vertex
permutation. -/
theorem triangleCongruent_iff_exists_perm_side_eq (T₁ T₂ : IntegerTriangle) :
    TriangleCongruent T₁ T₂ ↔
      ∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3, T₁.side i j = T₂.side (σ i) (σ j) := by
  constructor
  · rintro ⟨f, σ, hmap⟩
    refine ⟨σ, fun i j ↦ ?_⟩
    apply Nat.cast_injective (R := ℝ)
    rw [T₁.side_eq_dist, T₂.side_eq_dist, ← hmap i, ← hmap j, f.dist_map]
  · rintro ⟨σ, hside⟩
    have hdist : ∀ i j : Fin 3,
        dist (T₁.simplex.points i) (T₁.simplex.points j) =
          dist (T₂.simplex.points (σ i)) (T₂.simplex.points (σ j)) := by
      intro i j
      rw [← T₁.side_eq_dist, ← T₂.side_eq_dist, hside i j]
    obtain ⟨f, hmap⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
      T₁.simplex.points (fun i ↦ T₂.simplex.points (σ i)) hdist
    exact ⟨f, σ, hmap⟩

private lemma side_le_diameter (T : IntegerTriangle) (i j : Fin 3) :
    T.side i j ≤ T.diameter := by
  rw [IntegerTriangle.diameter_def]
  have h01 : T.side 1 0 = T.side 0 1 := T.side_comm 1 0
  have h12 : T.side 2 1 = T.side 1 2 := T.side_comm 2 1
  have h20 : T.side 0 2 = T.side 2 0 := T.side_comm 0 2
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      IntegerTriangle.side_self, h01, h12, h20] <;> omega

private lemma minSide_le_side (T : IntegerTriangle) {i j : Fin 3} (hij : i ≠ j) :
    T.minSide ≤ T.side i j := by
  rw [IntegerTriangle.minSide_def]
  have h01 : T.side 1 0 = T.side 0 1 := T.side_comm 1 0
  have h12 : T.side 2 1 = T.side 1 2 := T.side_comm 2 1
  have h20 : T.side 0 2 = T.side 2 0 := T.side_comm 0 2
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h01, h12, h20] at hij ⊢ <;>
    first | exact (hij rfl).elim | omega

private lemma two_mul_perimeter_eq_sum_side (T : IntegerTriangle) :
    2 * T.perimeter = ∑ i : Fin 3, ∑ j : Fin 3, T.side i j := by
  simp only [Fin.sum_univ_three, IntegerTriangle.perimeter_def, IntegerTriangle.side_self]
  rw [T.side_comm 1 0, T.side_comm 2 0, T.side_comm 2 1]
  omega

/-- Congruent integer triangles have the same perimeter. -/
theorem perimeter_eq_of_congruent {T₁ T₂ : IntegerTriangle} (h : TriangleCongruent T₁ T₂) :
    T₁.perimeter = T₂.perimeter := by
  obtain ⟨σ, hside⟩ := (triangleCongruent_iff_exists_perm_side_eq T₁ T₂).mp h
  have hsum : 2 * T₁.perimeter = 2 * T₂.perimeter := by
    rw [two_mul_perimeter_eq_sum_side, two_mul_perimeter_eq_sum_side]
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, T₁.side i j
          = ∑ i : Fin 3, ∑ j : Fin 3, T₂.side (σ i) (σ j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hside i j
      _ = ∑ i : Fin 3, ∑ j : Fin 3, T₂.side i (σ j) :=
            Fintype.sum_equiv σ _ (fun i ↦ ∑ j : Fin 3, T₂.side i (σ j)) (fun _ ↦ rfl)
      _ = ∑ i : Fin 3, ∑ j : Fin 3, T₂.side i j :=
            Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv σ _ (fun j ↦ T₂.side i j) (fun _ ↦ rfl)
  omega

/-- Congruent integer triangles have the same diameter. -/
theorem diameter_eq_of_congruent {T₁ T₂ : IntegerTriangle} (h : TriangleCongruent T₁ T₂) :
    T₁.diameter = T₂.diameter := by
  obtain ⟨σ, hside⟩ := (triangleCongruent_iff_exists_perm_side_eq T₁ T₂).mp h
  have hle (A B : IntegerTriangle) (τ : Equiv.Perm (Fin 3))
      (hs : ∀ i j, A.side i j = B.side (τ i) (τ j)) : A.diameter ≤ B.diameter := by
    rw [IntegerTriangle.diameter_def]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [hs 0 1]; exact side_le_diameter B _ _
    · rw [hs 1 2]; exact side_le_diameter B _ _
    · rw [hs 2 0]; exact side_le_diameter B _ _
  exact le_antisymm (hle T₁ T₂ σ hside) (hle T₂ T₁ σ⁻¹ fun i j ↦ by
    simpa using (hside (σ⁻¹ i) (σ⁻¹ j)).symm)

/-- Congruent integer triangles have the same shortest side length. -/
theorem minSide_eq_of_congruent {T₁ T₂ : IntegerTriangle} (h : TriangleCongruent T₁ T₂) :
    T₁.minSide = T₂.minSide := by
  obtain ⟨σ, hside⟩ := (triangleCongruent_iff_exists_perm_side_eq T₁ T₂).mp h
  have hle (A B : IntegerTriangle) (τ : Equiv.Perm (Fin 3))
      (hs : ∀ i j, A.side i j = B.side (τ i) (τ j)) : A.minSide ≤ B.minSide := by
    rw [IntegerTriangle.minSide_def]
    refine le_min ?_ (le_min ?_ ?_)
    · have hs01 : A.side (τ⁻¹ 0) (τ⁻¹ 1) = B.side 0 1 := by simpa using hs (τ⁻¹ 0) (τ⁻¹ 1)
      rw [← hs01]; exact minSide_le_side A (τ⁻¹.injective.ne (by decide))
    · have hs12 : A.side (τ⁻¹ 1) (τ⁻¹ 2) = B.side 1 2 := by simpa using hs (τ⁻¹ 1) (τ⁻¹ 2)
      rw [← hs12]; exact minSide_le_side A (τ⁻¹.injective.ne (by decide))
    · have hs20 : A.side (τ⁻¹ 2) (τ⁻¹ 0) = B.side 2 0 := by simpa using hs (τ⁻¹ 2) (τ⁻¹ 0)
      rw [← hs20]; exact minSide_le_side A (τ⁻¹.injective.ne (by decide))
  exact le_antisymm (hle T₁ T₂ σ hside) (hle T₂ T₁ σ⁻¹ fun i j ↦ by
    simpa using (hside (σ⁻¹ i) (σ⁻¹ j)).symm)

/-- Setoid of integer triangles modulo Euclidean congruence. -/
instance integerTriangleSetoid : Setoid IntegerTriangle where
  r := TriangleCongruent
  iseqv := triangleCongruent_equivalence

/-- Equivalence classes of integer triangles up to congruence in `ℝ²`. -/
abbrev TriangleClass : Type := Quotient integerTriangleSetoid

namespace TriangleClass

/-- The perimeter of a congruence class of integer triangles. -/
noncomputable def perimeter : TriangleClass → ℕ :=
  Quotient.lift IntegerTriangle.perimeter (fun _ _ h ↦ perimeter_eq_of_congruent h)

/-- Definitional unfolding of `TriangleClass.perimeter`. -/
theorem perimeter_def :
    perimeter = Quotient.lift IntegerTriangle.perimeter (fun _ _ h ↦ perimeter_eq_of_congruent h) :=
  rfl

/-- Evaluation of `TriangleClass.perimeter` on a representative. -/
@[simp, grind =]
theorem perimeter_mk (T : IntegerTriangle) : perimeter ⟦T⟧ = T.perimeter := rfl

/-- The diameter of a congruence class of integer triangles. -/
noncomputable def diameter : TriangleClass → ℕ :=
  Quotient.lift IntegerTriangle.diameter (fun _ _ h ↦ diameter_eq_of_congruent h)

/-- Definitional unfolding of `TriangleClass.diameter`. -/
theorem diameter_def :
    diameter = Quotient.lift IntegerTriangle.diameter (fun _ _ h ↦ diameter_eq_of_congruent h) :=
  rfl

/-- Evaluation of `TriangleClass.diameter` on a representative. -/
@[simp, grind =]
theorem diameter_mk (T : IntegerTriangle) : diameter ⟦T⟧ = T.diameter := rfl

end TriangleClass

/-- Congruence classes of integer triangles of perimeter `n`. -/
def TriangleClassPerimeter (n : ℕ) : Type :=
  { c : TriangleClass // c.perimeter = n }

/-- Definitional unfolding of `TriangleClassPerimeter`. -/
theorem triangleClassPerimeter_def (n : ℕ) :
    TriangleClassPerimeter n = { c : TriangleClass // c.perimeter = n } := rfl

/-- Congruence classes of integer triangles of diameter `d`. -/
def TriangleClassDiameter (d : ℕ) : Type :=
  { c : TriangleClass // c.diameter = d }

/-- Definitional unfolding of `TriangleClassDiameter`. -/
theorem triangleClassDiameter_def (d : ℕ) :
    TriangleClassDiameter d = { c : TriangleClass // c.diameter = d } := rfl

/-- Ordered positive integer side triples `(a, b, c)` satisfying `1 ≤ a ≤ b ≤ c` and `c < a + b`. -/
abbrev OrderedIntegerTriangle : Type :=
  { t : ℕ × ℕ × ℕ // 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < t.1 + t.2.1 }

namespace OrderedIntegerTriangle

/-- The `x`-coordinate of the apex in the canonical coordinate embedding of `(a, b, c)`. -/
noncomputable def apexX (t : OrderedIntegerTriangle) : ℝ :=
  ((t.1.2.2 : ℝ) ^ 2 + (t.1.1 : ℝ) ^ 2 - (t.1.2.1 : ℝ) ^ 2) / (2 * (t.1.2.2 : ℝ))

/-- Definitional unfolding of `OrderedIntegerTriangle.apexX`. -/
theorem apexX_def (t : OrderedIntegerTriangle) :
    t.apexX = ((t.1.2.2 : ℝ) ^ 2 + (t.1.1 : ℝ) ^ 2 - (t.1.2.1 : ℝ) ^ 2) / (2 * (t.1.2.2 : ℝ)) :=
  rfl

/-- Positivity of `a² - x²` for the canonical coordinate embedding of an ordered integer
triangle. -/
private lemma apexY_sq_pos (t : OrderedIntegerTriangle) :
    0 < (t.1.1 : ℝ) ^ 2 - t.apexX ^ 2 := by
  obtain ⟨⟨a, b, c⟩, ha, hab, hbc, hlt⟩ := t
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (lt_of_lt_of_le ha hab)
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (lt_of_lt_of_le (lt_of_lt_of_le ha hab) hbc)
  have hc_ne : (c : ℝ) ≠ 0 := hc_pos.ne'
  have hab_r : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have hbc_r : (b : ℝ) ≤ c := Nat.cast_le.mpr hbc
  have hlt_r : (c : ℝ) < a + b := by exact_mod_cast hlt
  have heq : (a : ℝ) ^ 2 - (OrderedIntegerTriangle.apexX ⟨(a, b, c), ha, hab, hbc, hlt⟩) ^ 2 =
      ((a : ℝ) + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) / (4 * (c : ℝ) ^ 2) := by
    rw [apexX_def]
    dsimp only
    field_simp [hc_ne]
    ring
  rw [heq]
  have hf1 : (0 : ℝ) < a + b + c := by linarith
  have hf2 : (0 : ℝ) < a + b - c := by linarith
  have hf3 : (0 : ℝ) < a - b + c := by linarith
  have hf4 : (0 : ℝ) < -a + b + c := by linarith
  positivity

/-- The `y`-coordinate (altitude above the longest side) of the canonical embedding of
`(a, b, c)`. -/
noncomputable def apexY (t : OrderedIntegerTriangle) : ℝ :=
  Real.sqrt ((t.1.1 : ℝ) ^ 2 - t.apexX ^ 2)

/-- Definitional unfolding of `OrderedIntegerTriangle.apexY`. -/
theorem apexY_def (t : OrderedIntegerTriangle) :
    t.apexY = Real.sqrt ((t.1.1 : ℝ) ^ 2 - t.apexX ^ 2) := rfl

/-- The apex `y`-coordinate is strictly positive. -/
theorem apexY_pos (t : OrderedIntegerTriangle) : 0 < t.apexY :=
  Real.sqrt_pos.mpr (apexY_sq_pos t)

/-- Canonical planar vertices realizing an ordered integer triple `(a, b, c)` with distances
`dist p₀ p₁ = c`, `dist p₀ p₂ = a`, and `dist p₁ p₂ = b`. -/
noncomputable def vertices (t : OrderedIntegerTriangle) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[(t.1.2.2 : ℝ), 0], !₂[t.apexX, t.apexY]]

/-- Definitional unfolding of `OrderedIntegerTriangle.vertices`. -/
theorem vertices_def (t : OrderedIntegerTriangle) :
    t.vertices = ![!₂[0, 0], !₂[(t.1.2.2 : ℝ), 0], !₂[t.apexX, t.apexY]] := rfl

/-- The canonical vertices realizing an ordered integer triangle are affinely independent. -/
theorem affineIndependent_vertices (t : OrderedIntegerTriangle) :
    AffineIndependent ℝ t.vertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have hc_pos : (0 : ℝ) < t.1.2.2 := by
    have h0c : 0 < t.1.2.2 := lt_of_lt_of_le (lt_of_lt_of_le t.2.1 t.2.2.1) t.2.2.2.1
    exact Nat.cast_pos.mpr h0c
  have hy_pos : 0 < t.apexY := apexY_pos t
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 0}),
    g x • (t.vertices x -ᵥ t.vertices 0) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have h1 : g ⟨2, by decide⟩ = 0 := by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [vertices, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul, sub_zero, mul_zero, zero_add, PiLp.zero_apply] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_right hy_pos.ne'
  have h0 : g ⟨1, by decide⟩ = 0 := by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    simp only [vertices, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul, sub_zero, h1, zero_mul, add_zero, PiLp.zero_apply] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_right hc_pos.ne'
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact h0
  · exact h1

private lemma vertices_dist_01 (t : OrderedIntegerTriangle) :
    dist (t.vertices 0) (t.vertices 1) = (t.1.2.2 : ℝ) := by
  refine (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [vertices, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  ring

private lemma vertices_dist_02 (t : OrderedIntegerTriangle) :
    dist (t.vertices 0) (t.vertices 2) = (t.1.1 : ℝ) := by
  have hy_sq : t.apexY ^ 2 = (t.1.1 : ℝ) ^ 2 - t.apexX ^ 2 := by
    rw [apexY_def, Real.sq_sqrt (apexY_sq_pos t).le]
  refine (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [vertices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.dist_eq, zero_sub, sq_abs, neg_sq]
  linarith [hy_sq]

private lemma vertices_dist_12 (t : OrderedIntegerTriangle) :
    dist (t.vertices 1) (t.vertices 2) = (t.1.2.1 : ℝ) := by
  have hy_sq : t.apexY ^ 2 = (t.1.1 : ℝ) ^ 2 - t.apexX ^ 2 := by
    rw [apexY_def, Real.sq_sqrt (apexY_sq_pos t).le]
  have hc_pos : 0 < t.1.2.2 := lt_of_lt_of_le (lt_of_lt_of_le t.2.1 t.2.2.1) t.2.2.2.1
  have hx_mul : 2 * (t.1.2.2 : ℝ) * t.apexX =
      (t.1.2.2 : ℝ) ^ 2 + (t.1.1 : ℝ) ^ 2 - (t.1.2.1 : ℝ) ^ 2 := by
    have hc_ne : (t.1.2.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc_pos).ne'
    rw [apexX_def]
    field_simp [hc_ne]
  refine (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [vertices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.dist_eq, sq_abs]
  linarith [hy_sq, hx_mul]

/-- Realize an ordered integer side triple `(a, b, c)` as an `IntegerTriangle` in `ℝ²` with
`side 0 2 = a`, `side 1 2 = b`, and `side 0 1 = c`. -/
noncomputable def toIntegerTriangle (t : OrderedIntegerTriangle) : IntegerTriangle where
  simplex := ⟨t.vertices, affineIndependent_vertices t⟩
  sidePosInt i j hij := by
    have ha_pos : 0 < t.1.1 := t.2.1
    have hb_pos : 0 < t.1.2.1 := lt_of_lt_of_le t.2.1 t.2.2.1
    have hc_pos : 0 < t.1.2.2 := lt_of_lt_of_le hb_pos t.2.2.2.1
    fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    · exact ⟨t.1.2.2, hc_pos, vertices_dist_01 t⟩
    · exact ⟨t.1.1, ha_pos, vertices_dist_02 t⟩
    · exact ⟨t.1.2.2, hc_pos, by rw [dist_comm]; exact vertices_dist_01 t⟩
    · exact ⟨t.1.2.1, hb_pos, vertices_dist_12 t⟩
    · exact ⟨t.1.1, ha_pos, by rw [dist_comm]; exact vertices_dist_02 t⟩
    · exact ⟨t.1.2.1, hb_pos, by rw [dist_comm]; exact vertices_dist_12 t⟩

/-- Definitional unfolding of `OrderedIntegerTriangle.toIntegerTriangle`. -/
theorem toIntegerTriangle_def (t : OrderedIntegerTriangle) :
    t.toIntegerTriangle.simplex = ⟨t.vertices, affineIndependent_vertices t⟩ := rfl

/-- The `(0, 1)` side length of `t.toIntegerTriangle` is `t.1.2.2` (`c`). -/
@[simp, grind =]
theorem toIntegerTriangle_side_01 (t : OrderedIntegerTriangle) :
    t.toIntegerTriangle.side 0 1 = t.1.2.2 := by
  apply Nat.cast_injective (R := ℝ)
  rw [IntegerTriangle.side_eq_dist]
  exact vertices_dist_01 t

/-- The `(0, 2)` side length of `t.toIntegerTriangle` is `t.1.1` (`a`). -/
@[simp, grind =]
theorem toIntegerTriangle_side_02 (t : OrderedIntegerTriangle) :
    t.toIntegerTriangle.side 0 2 = t.1.1 := by
  apply Nat.cast_injective (R := ℝ)
  rw [IntegerTriangle.side_eq_dist]
  exact vertices_dist_02 t

/-- The `(1, 2)` side length of `t.toIntegerTriangle` is `t.1.2.1` (`b`). -/
@[simp, grind =]
theorem toIntegerTriangle_side_12 (t : OrderedIntegerTriangle) :
    t.toIntegerTriangle.side 1 2 = t.1.2.1 := by
  apply Nat.cast_injective (R := ℝ)
  rw [IntegerTriangle.side_eq_dist]
  exact vertices_dist_12 t

/-- The perimeter of `t.toIntegerTriangle` is `a + b + c`. -/
@[simp, grind =]
theorem toIntegerTriangle_perimeter (t : OrderedIntegerTriangle) :
    t.toIntegerTriangle.perimeter = t.1.1 + t.1.2.1 + t.1.2.2 := by
  rw [IntegerTriangle.perimeter_def, toIntegerTriangle_side_01, toIntegerTriangle_side_12,
    IntegerTriangle.side_comm _ 2 0, toIntegerTriangle_side_02]
  omega

/-- The diameter of `t.toIntegerTriangle` is `c`. -/
@[simp, grind =]
theorem toIntegerTriangle_diameter (t : OrderedIntegerTriangle) :
    t.toIntegerTriangle.diameter = t.1.2.2 := by
  rw [IntegerTriangle.diameter_def, toIntegerTriangle_side_01, toIntegerTriangle_side_12,
    IntegerTriangle.side_comm _ 2 0, toIntegerTriangle_side_02]
  have hab : t.1.1 ≤ t.1.2.1 := t.2.2.1
  have hbc : t.1.2.1 ≤ t.1.2.2 := t.2.2.2.1
  omega

end OrderedIntegerTriangle

/-- Extract the sorted side triple `(a, b, c)` (`a ≤ b ≤ c`) of an integer triangle. -/
noncomputable def IntegerTriangle.toOrdered (T : IntegerTriangle) : OrderedIntegerTriangle :=
  ⟨(T.minSide, T.perimeter - T.minSide - T.diameter, T.diameter), by
    have h01 : 0 < T.side 0 1 := T.side_pos (by decide)
    have h12 : 0 < T.side 1 2 := T.side_pos (by decide)
    have h20 : 0 < T.side 2 0 := T.side_pos (by decide)
    have ht1 : T.side 0 1 < T.side 1 2 + T.side 2 0 := by
      have h := T.side_lt_add (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      rw [T.side_comm 0 2, T.side_comm 2 1, add_comm] at h
      exact h
    have ht2 : T.side 1 2 < T.side 0 1 + T.side 2 0 := by
      have h := T.side_lt_add (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
      rw [T.side_comm 1 0, T.side_comm 0 2] at h
      exact h
    have ht3 : T.side 2 0 < T.side 0 1 + T.side 1 2 := by
      have h := T.side_lt_add (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
      rw [T.side_comm 2 1, T.side_comm 1 0, add_comm] at h
      exact h
    rw [IntegerTriangle.minSide_def, IntegerTriangle.perimeter_def, IntegerTriangle.diameter_def]
    dsimp only
    omega⟩

/-- Definitional unfolding of `IntegerTriangle.toOrdered`. -/
theorem IntegerTriangle.toOrdered_def (T : IntegerTriangle) :
    T.toOrdered.1 = (T.minSide, T.perimeter - T.minSide - T.diameter, T.diameter) := rfl

/-- Congruent integer triangles produce equal ordered side triples. -/
theorem toOrdered_eq_of_congruent {T₁ T₂ : IntegerTriangle} (h : TriangleCongruent T₁ T₂) :
    T₁.toOrdered = T₂.toOrdered := by
  ext
  · simp [IntegerTriangle.toOrdered_def, minSide_eq_of_congruent h]
  · simp [IntegerTriangle.toOrdered_def, perimeter_eq_of_congruent h, minSide_eq_of_congruent h,
      diameter_eq_of_congruent h]
  · simp [IntegerTriangle.toOrdered_def, diameter_eq_of_congruent h]

/-- Extracting the ordered triple from `t.toIntegerTriangle` recovers `t`. -/
theorem toOrdered_toIntegerTriangle (t : OrderedIntegerTriangle) :
    t.toIntegerTriangle.toOrdered = t := by
  ext
  · rw [IntegerTriangle.toOrdered_def, IntegerTriangle.minSide_def]
    simp only [OrderedIntegerTriangle.toIntegerTriangle_side_01,
      OrderedIntegerTriangle.toIntegerTriangle_side_12,
      IntegerTriangle.side_comm _ 2 0, OrderedIntegerTriangle.toIntegerTriangle_side_02]
    have hab := t.2.2.1
    have hbc := t.2.2.2.1
    omega
  · rw [IntegerTriangle.toOrdered_def, IntegerTriangle.minSide_def,
      IntegerTriangle.perimeter_def, IntegerTriangle.diameter_def]
    simp only [OrderedIntegerTriangle.toIntegerTriangle_side_01,
      OrderedIntegerTriangle.toIntegerTriangle_side_12,
      IntegerTriangle.side_comm _ 2 0, OrderedIntegerTriangle.toIntegerTriangle_side_02]
    have hab := t.2.2.1
    have hbc := t.2.2.2.1
    omega
  · rw [IntegerTriangle.toOrdered_def]
    simp only [OrderedIntegerTriangle.toIntegerTriangle_diameter]

private lemma check_ordered_perm (T : IntegerTriangle) (b₀ b₁ b₂ : Fin 3)
    (h01 : b₀ ≠ b₁) (h02 : b₀ ≠ b₂) (h12 : b₁ ≠ b₂)
    (hs01 : T.side b₀ b₁ = T.toOrdered.1.2.2)
    (hs02 : T.side b₀ b₂ = T.toOrdered.1.1)
    (hs12 : T.side b₁ b₂ = T.toOrdered.1.2.1) :
    ∃ σ : Equiv.Perm (Fin 3),
      ∀ i j : Fin 3, T.side i j = T.toOrdered.toIntegerTriangle.side (σ i) (σ j) := by
  let f : Fin 3 → Fin 3 := ![b₀, b₁, b₂]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [f, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hab ⊢
  let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hτ0 : τ 0 = b₀ := rfl
  have hτ1 : τ 1 = b₁ := rfl
  have hτ2 : τ 2 = b₂ := rfl
  refine ⟨τ⁻¹, fun i j ↦ ?_⟩
  have hpair (a b : Fin 3) : T.side (τ a) (τ b) = T.toOrdered.toIntegerTriangle.side a b := by
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hτ0, hτ1, hτ2]
    · simp
    · simp [hs01]
    · simp [hs02]
    · rw [T.side_comm, IntegerTriangle.side_comm _ 1 0]; simp [hs01]
    · simp
    · simp [hs12]
    · rw [T.side_comm, IntegerTriangle.side_comm _ 2 0]; simp [hs02]
    · rw [T.side_comm, IntegerTriangle.side_comm _ 2 1]; simp [hs12]
    · simp
  simpa using hpair (τ⁻¹ i) (τ⁻¹ j)

/-- Every integer triangle is congruent to the canonical realization of `T.toOrdered`. -/
theorem congruent_toIntegerTriangle_toOrdered (T : IntegerTriangle) :
    TriangleCongruent T T.toOrdered.toIntegerTriangle := by
  rw [triangleCongruent_iff_exists_perm_side_eq]
  set x := T.side 0 1
  set y := T.side 1 2
  set z := T.side 2 0
  have ha : T.toOrdered.1.1 = min x (min y z) := rfl
  have hb : T.toOrdered.1.2.1 = (x + y + z) - min x (min y z) - max x (max y z) := rfl
  have hc : T.toOrdered.1.2.2 = max x (max y z) := rfl
  have hz0 : T.side 0 2 = z := T.side_comm 0 2
  have hx1 : T.side 1 0 = x := T.side_comm 1 0
  have hy2 : T.side 2 1 = y := T.side_comm 2 1
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · refine check_ordered_perm T 0 2 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
      · rw [hz0, hc]; dsimp [x, y, z]; omega
      · rw [ha]; dsimp [x, y, z]; omega
      · rw [hy2, hb]; dsimp [x, y, z]; omega
    · rcases le_total x z with hxz | hzx
      · refine check_ordered_perm T 1 2 0 (by decide) (by decide) (by decide) ?_ ?_ ?_
        · rw [hc]; dsimp [x, y, z]; omega
        · rw [hx1, ha]; dsimp [x, y, z]; omega
        · rw [hb]; dsimp [x, y, z]; omega
      · refine check_ordered_perm T 2 1 0 (by decide) (by decide) (by decide) ?_ ?_ ?_
        · rw [hy2, hc]; dsimp [x, y, z]; omega
        · rw [ha]; dsimp [x, y, z]; omega
        · rw [hx1, hb]; dsimp [x, y, z]; omega
  · rcases le_total x z with hxz | hzx
    · refine check_ordered_perm T 2 0 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
      · rw [hc]; dsimp [x, y, z]; omega
      · rw [hy2, ha]; dsimp [x, y, z]; omega
      · rw [hb]; dsimp [x, y, z]; omega
    · rcases le_total y z with hyz | hzy
      · refine check_ordered_perm T 1 0 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
        · rw [hx1, hc]; dsimp [x, y, z]; omega
        · rw [ha]; dsimp [x, y, z]; omega
        · rw [hz0, hb]; dsimp [x, y, z]; omega
      · refine check_ordered_perm T 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
        · rw [hc]; dsimp [x, y, z]; omega
        · rw [hz0, ha]; dsimp [x, y, z]; omega
        · rw [hb]; dsimp [x, y, z]; omega

/-- Explicit equivalence between congruence classes of integer triangles and ordered integer side
triples `1 ≤ a ≤ b ≤ c` with `c < a + b`. -/
noncomputable def triangleClassEquivOrdered : TriangleClass ≃ OrderedIntegerTriangle where
  toFun := Quotient.lift IntegerTriangle.toOrdered (fun _ _ h ↦ toOrdered_eq_of_congruent h)
  invFun t := ⟦t.toIntegerTriangle⟧
  left_inv c := by
    refine Quotient.inductionOn c fun T ↦ Quotient.sound ?_
    exact triangleCongruent_symm (congruent_toIntegerTriangle_toOrdered T)
  right_inv t := toOrdered_toIntegerTriangle t

/-- Definitional unfolding of `triangleClassEquivOrdered` on a representative. -/
@[simp, grind =]
theorem triangleClassEquivOrdered_mk (T : IntegerTriangle) :
    triangleClassEquivOrdered ⟦T⟧ = T.toOrdered := rfl

/-- Evaluation of the inverse of `triangleClassEquivOrdered`. -/
@[simp, grind =]
theorem triangleClassEquivOrdered_symm_apply (t : OrderedIntegerTriangle) :
    triangleClassEquivOrdered.symm t = ⟦t.toIntegerTriangle⟧ := rfl

/-- Explicit equivalence between congruence classes of integer triangles of perimeter `n` and
ordered integer triples summing to `n`. -/
noncomputable def triangleClassPerimeterEquiv (n : ℕ) :
    TriangleClassPerimeter n ≃
      { t : OrderedIntegerTriangle // t.1.1 + t.1.2.1 + t.1.2.2 = n } where
  toFun c := ⟨triangleClassEquivOrdered c.1, by
    rcases c with ⟨c, hc⟩
    refine Quotient.inductionOn c (fun T hT ↦ ?_) hc
    change T.perimeter = n at hT
    rw [triangleClassEquivOrdered_mk, IntegerTriangle.toOrdered_def]
    have hle : T.minSide + T.diameter ≤ T.perimeter := by
      rw [IntegerTriangle.minSide_def, IntegerTriangle.perimeter_def, IntegerTriangle.diameter_def]
      omega
    dsimp only
    omega⟩
  invFun t := ⟨triangleClassEquivOrdered.symm t.1, by
    rw [triangleClassEquivOrdered_symm_apply, TriangleClass.perimeter_mk,
      OrderedIntegerTriangle.toIntegerTriangle_perimeter, t.2]⟩
  left_inv c := Subtype.ext (triangleClassEquivOrdered.left_inv c.1)
  right_inv t := Subtype.ext (triangleClassEquivOrdered.right_inv t.1)

/-- Explicit equivalence between congruence classes of integer triangles of diameter `d` and
ordered integer triples with largest side `d`. -/
noncomputable def triangleClassDiameterEquiv (d : ℕ) :
    TriangleClassDiameter d ≃ { t : OrderedIntegerTriangle // t.1.2.2 = d } where
  toFun c := ⟨triangleClassEquivOrdered c.1, by
    rcases c with ⟨c, hc⟩
    refine Quotient.inductionOn c (fun T hT ↦ ?_) hc
    change T.diameter = d at hT
    simpa [triangleClassEquivOrdered_mk, IntegerTriangle.toOrdered_def] using hT⟩
  invFun t := ⟨triangleClassEquivOrdered.symm t.1, by
    rw [triangleClassEquivOrdered_symm_apply, TriangleClass.diameter_mk,
      OrderedIntegerTriangle.toIntegerTriangle_diameter, t.2]⟩
  left_inv c := Subtype.ext (triangleClassEquivOrdered.left_inv c.1)
  right_inv t := Subtype.ext (triangleClassEquivOrdered.right_inv t.1)

/-- There are finitely many congruence classes of integer triangles of perimeter `n`. -/
instance finite_triangleClassPerimeter (n : ℕ) : Finite (TriangleClassPerimeter n) := by
  let f : { t : OrderedIntegerTriangle // t.1.1 + t.1.2.1 + t.1.2.2 = n } →
      Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
    fun t ↦ (⟨t.1.1.1, by omega⟩, ⟨t.1.1.2.1, by omega⟩, ⟨t.1.1.2.2, by omega⟩)
  have hfin : Finite { t : OrderedIntegerTriangle // t.1.1 + t.1.2.1 + t.1.2.2 = n } := by
    refine Finite.of_injective f ?_
    intro ⟨⟨⟨a₁, b₁, c₁⟩, _⟩, _⟩ ⟨⟨⟨a₂, b₂, c₂⟩, _⟩, _⟩ h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    ext <;> simp [h]
  exact Finite.of_equiv _ (triangleClassPerimeterEquiv n).symm

/-- There are finitely many congruence classes of integer triangles of diameter `d`. -/
instance finite_triangleClassDiameter (d : ℕ) : Finite (TriangleClassDiameter d) := by
  let f : { t : OrderedIntegerTriangle // t.1.2.2 = d } →
      Fin (d + 1) × Fin (d + 1) :=
    fun t ↦ (⟨t.1.1.1, by have h := t.1.2.2.1; have h2 := t.1.2.2.2.1; have hd := t.2; omega⟩,
      ⟨t.1.1.2.1, by have h2 := t.1.2.2.2.1; have hd := t.2; omega⟩)
  have hfin : Finite { t : OrderedIntegerTriangle // t.1.2.2 = d } := by
    refine Finite.of_injective f ?_
    intro ⟨⟨⟨a₁, b₁, c₁⟩, _⟩, h1⟩ ⟨⟨⟨a₂, b₂, c₂⟩, _⟩, h2⟩ h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    ext
    · exact h.1
    · exact h.2
    · exact h1.trans h2.symm
  exact Finite.of_equiv _ (triangleClassDiameterEquiv d).symm

/-! ### 2. Honsberger's theorem and enumeration by diameter -/

/-- The real target in Honsberger's theorem: `n² / 48` when `n` is even and `(n + 3)² / 48` when
`n` is odd. -/
noncomputable def honsbergerTarget (n : ℕ) : ℝ :=
  if Even n then (n : ℝ) ^ 2 / 48 else ((n : ℝ) + 3) ^ 2 / 48

/-- Definitional unfolding of `honsbergerTarget`. -/
theorem honsbergerTarget_def (n : ℕ) :
    honsbergerTarget n = if Even n then (n : ℝ) ^ 2 / 48 else ((n : ℝ) + 3) ^ 2 / 48 := rfl

/-- The exact integer value of the nearest integer in Honsberger's theorem:
`⌊(n² + 24) / 48⌋` when `n` is even and `⌊((n + 3)² + 24) / 48⌋` when `n` is odd. -/
def honsbergerCount (n : ℕ) : ℕ :=
  if Even n then (n ^ 2 + 24) / 48 else ((n + 3) ^ 2 + 24) / 48

/-- Definitional unfolding of `honsbergerCount`. -/
theorem honsbergerCount_def (n : ℕ) :
    honsbergerCount n = if Even n then (n ^ 2 + 24) / 48 else ((n + 3) ^ 2 + 24) / 48 := rfl

private lemma honsbergerTarget_eq_div_twelve (n : ℕ) :
    honsbergerTarget n = ((if Even n then n / 2 else (n + 3) / 2 : ℕ) : ℝ) ^ 2 / 12 := by
  rw [honsbergerTarget_def]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    push_cast
    ring
  · have hmod : n % 2 = 1 := Nat.not_even_iff_odd.mp hn |> Nat.odd_iff.mp
    have hcast : ((n + 3) / 2 : ℕ) = ((n : ℝ) + 3) / 2 := by
      have heven : 2 ∣ n + 3 := by omega
      have hmul : (2 : ℝ) * (((n + 3) / 2 : ℕ) : ℝ) = (n : ℝ) + 3 := by
        exact_mod_cast Nat.mul_div_cancel' heven
      linarith
    rw [hcast]
    ring

private lemma honsbergerCount_eq_div_twelve (n : ℕ) :
    honsbergerCount n = ((if Even n then n / 2 else (n + 3) / 2) ^ 2 + 6) / 12 := by
  rw [honsbergerCount_def]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    have h4 : (m + m) ^ 2 + 24 = 4 * (m ^ 2 + 6) := by ring
    rw [h4, show (48 : ℕ) = 4 * 12 by decide, Nat.mul_div_mul_left _ _ (by decide)]
  · have hmod : n % 2 = 1 := Nat.not_even_iff_odd.mp hn |> Nat.odd_iff.mp
    set m := (n + 3) / 2
    have hm : n + 3 = 2 * m := by omega
    have h4 : (n + 3) ^ 2 + 24 = 4 * (m ^ 2 + 6) := by rw [hm]; ring
    rw [h4, show (48 : ℕ) = 4 * 12 by decide, Nat.mul_div_mul_left _ _ (by decide)]

/-- The difference between `honsbergerCount n` and `honsbergerTarget n` has absolute value at most
`1 / 3` (in fact `m² mod 12 ∈ {0, 1, 4, 9}`). -/
theorem abs_honsbergerCount_sub_honsbergerTarget_le (n : ℕ) :
    |(honsbergerCount n : ℝ) - honsbergerTarget n| ≤ 1 / 3 := by
  rw [honsbergerCount_eq_div_twelve, honsbergerTarget_eq_div_twelve]
  set m : ℕ := if Even n then n / 2 else (n + 3) / 2
  set q : ℕ := m / 6
  set r : ℕ := m % 6
  have hm : m = 6 * q + r := (Nat.div_add_mod m 6).symm
  have hr : r < 6 := Nat.mod_lt m (by decide)
  have hsq : m ^ 2 + 6 = 12 * (3 * q ^ 2 + q * r) + (r ^ 2 + 6) := by rw [hm]; ring
  have hdiv : (m ^ 2 + 6) / 12 = (3 * q ^ 2 + q * r) + (r ^ 2 + 6) / 12 := by
    rw [hsq, Nat.mul_add_div (by decide)]
  have hdiff : (((m ^ 2 + 6) / 12 : ℕ) : ℝ) - (m : ℝ) ^ 2 / 12 =
      ((((r ^ 2 + 6) / 12 : ℕ) : ℝ) * 12 - (r : ℝ) ^ 2) / 12 := by
    rw [hdiv, hm]
    push_cast
    ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), div_le_iff₀ (by norm_num)]
  norm_num only
  interval_cases r <;> norm_num

/-- `honsbergerTarget n` is strictly within `1 / 2` of `honsbergerCount n`. -/
theorem abs_honsbergerCount_sub_honsbergerTarget_lt_half (n : ℕ) :
    |(honsbergerCount n : ℝ) - honsbergerTarget n| < 1 / 2 :=
  lt_of_le_of_lt (abs_honsbergerCount_sub_honsbergerTarget_le n) (by norm_num)

/-- `round (honsbergerTarget n)` equals `honsbergerCount n`. -/
theorem round_honsbergerTarget (n : ℕ) :
    round (honsbergerTarget n) = (honsbergerCount n : ℤ) := by
  have h := abs_honsbergerCount_sub_honsbergerTarget_lt_half n
  rw [abs_sub_lt_iff] at h
  rw [round_eq]
  norm_cast
  have hlo : (honsbergerCount n : ℝ) ≤ honsbergerTarget n + 1 / 2 := by linarith
  have hhi : honsbergerTarget n + 1 / 2 < (honsbergerCount n : ℝ) + 1 := by linarith
  exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Partitions of `m` into three ordered positive parts `1 ≤ u ≤ v ≤ w`. -/
private abbrev TriPart (m : ℕ) : Type :=
  { p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = m }

private lemma finite_triPart (m : ℕ) : Finite (TriPart m) := by
  let f : TriPart m → Fin (m + 1) × Fin (m + 1) × Fin (m + 1) :=
    fun p ↦ (⟨p.1.1, by omega⟩, ⟨p.1.2.1, by omega⟩, ⟨p.1.2.2, by omega⟩)
  refine Finite.of_injective f ?_
  intro ⟨⟨u₁, v₁, w₁⟩, _⟩ ⟨⟨u₂, v₂, w₂⟩, _⟩ h
  simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
  ext <;> simp [h]

private def orderedPerimeterEquivTriPart (n : ℕ) :
    { t : OrderedIntegerTriangle // t.1.1 + t.1.2.1 + t.1.2.2 = n } ≃
      TriPart (if Even n then n / 2 else (n + 3) / 2) := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    set m := n / 2
    have hm : 2 * m = n := by rcases hn with ⟨k, rfl⟩; dsimp [m]; omega
    refine
      { toFun := fun ⟨⟨⟨a, b, c⟩, ha, hab, hbc, hlt⟩, hsum⟩ ↦
          by dsimp only at ha hab hbc hlt hsum; exact ⟨(m - c, m - b, m - a),
            by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩
        invFun := fun ⟨⟨u, v, w⟩, hu, huv, hvw, hsum⟩ ↦
          by dsimp only at hu huv hvw hsum; exact ⟨⟨(u + v, u + w, v + w),
            by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
        left_inv := fun ⟨⟨⟨a, b, c⟩, ha, hab, hbc, hlt⟩, hsum⟩ ↦ by
          dsimp only at ha hab hbc hlt hsum; ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨u, v, w⟩, hu, huv, hvw, hsum⟩ ↦ by
          dsimp only at hu huv hvw hsum; ext <;> dsimp only <;> omega }
  · simp only [hn, ↓reduceIte]
    set m := (n + 3) / 2
    have hm : 2 * m = n + 3 := by
      have hmod : n % 2 = 1 := Nat.not_even_iff_odd.mp hn |> Nat.odd_iff.mp
      dsimp [m]; omega
    refine
      { toFun := fun ⟨⟨⟨a, b, c⟩, ha, hab, hbc, hlt⟩, hsum⟩ ↦
          by dsimp only at ha hab hbc hlt hsum; exact ⟨(m - 1 - c, m - 1 - b, m - 1 - a),
            by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩
        invFun := fun ⟨⟨u, v, w⟩, hu, huv, hvw, hsum⟩ ↦
          by dsimp only at hu huv hvw hsum; exact ⟨⟨(u + v - 1, u + w - 1, v + w - 1),
            by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
        left_inv := fun ⟨⟨⟨a, b, c⟩, ha, hab, hbc, hlt⟩, hsum⟩ ↦ by
          dsimp only at ha hab hbc hlt hsum; ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨u, v, w⟩, hu, huv, hvw, hsum⟩ ↦ by
          dsimp only at hu huv hvw hsum; ext <;> dsimp only <;> omega }

private lemma card_triPart_add_three (m : ℕ) :
    Nat.card (TriPart (m + 3)) = Nat.card (TriPart m) + (m + 2) / 2 := by
  have : Finite (TriPart (m + 3)) := finite_triPart (m + 3)
  have : Finite (TriPart m) := finite_triPart m
  let e : TriPart (m + 3) ≃ Fin ((m + 2) / 2) ⊕ TriPart m :=
    { toFun := fun ⟨⟨u, v, w⟩, hu, huv, hvw, hsum⟩ ↦ by
        dsimp only at hu huv hvw hsum
        exact if hu1 : u = 1 then Sum.inl ⟨v - 1, by omega⟩
        else Sum.inr ⟨(u - 1, v - 1, w - 1),
          by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      invFun
        | Sum.inl k => ⟨(1, k.1 + 1, m + 1 - k.1),
            by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩
        | Sum.inr ⟨⟨u, v, w⟩, hu, huv, hvw, hsum⟩ => by
            dsimp only at hu huv hvw hsum
            exact ⟨(u + 1, v + 1, w + 1),
              by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega⟩
      left_inv := fun ⟨⟨u, v, w⟩, hu, huv, hvw, hsum⟩ ↦ by
        dsimp only at hu huv hvw hsum ⊢
        split_ifs with hu1 <;> dsimp only <;> ext <;> dsimp only <;> omega
      right_inv := fun x ↦ by
        rcases x with k | ⟨⟨u, v, w⟩, hu, huv, hvw, hsum⟩
        · simp
        · dsimp only at hu huv hvw hsum ⊢
          split_ifs with hu1
          · omega
          · refine congrArg Sum.inr ?_
            ext <;> dsimp only <;> omega }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_fin, add_comm]

private lemma card_triPart_eq (m : ℕ) : Nat.card (TriPart m) = (m ^ 2 + 6) / 12 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hlt3 (k : ℕ) (hk : k < 3) : Nat.card (TriPart k) = 0 := by
      have hemp : IsEmpty (TriPart k) := ⟨fun ⟨⟨u, v, w⟩, _⟩ ↦ by dsimp only at *; omega⟩
      exact Nat.card_eq_zero.mpr (Or.inl hemp)
    rcases Nat.lt_or_ge m 6 with hm6 | hm6
    · interval_cases m
      · simp [hlt3 0 (by decide)]
      · simp [hlt3 1 (by decide)]
      · simp [hlt3 2 (by decide)]
      · simpa [hlt3 0 (by decide)] using card_triPart_add_three 0
      · simpa [hlt3 1 (by decide)] using card_triPart_add_three 1
      · simpa [hlt3 2 (by decide)] using card_triPart_add_three 2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm6
      have h6 : Nat.card (TriPart (k + 6)) = Nat.card (TriPart k) + (k + 3) := by
        rw [show k + 6 = (k + 3) + 3 by omega, card_triPart_add_three, card_triPart_add_three]
        omega
      have ihk := ih k (by omega)
      have hsq : (k + 6) ^ 2 + 6 = 12 * (k + 3) + (k ^ 2 + 6) := by ring
      rw [h6, ihk, hsq, Nat.mul_add_div (by decide)]
      omega

/-- **Honsberger's theorem (exact closed form)**: the number of congruence classes of integer
triangles of perimeter `n` equals `honsbergerCount n`. -/
theorem card_triangleClassPerimeter (n : ℕ) :
    Nat.card (TriangleClassPerimeter n) = honsbergerCount n := by
  rw [Nat.card_congr (triangleClassPerimeterEquiv n),
    Nat.card_congr (orderedPerimeterEquivTriPart n), card_triPart_eq, honsbergerCount_eq_div_twelve]

/-- **Honsberger's theorem (strict nearest-integer formulation)**: for every `n : ℕ`, the count
`Nat.card (TriangleClassPerimeter n)` is the unique integer strictly closer to `honsbergerTarget n`
than every other integer. -/
theorem card_triangleClassPerimeter_nearest_int (n : ℕ) (m : ℤ)
    (hm : m ≠ (Nat.card (TriangleClassPerimeter n) : ℤ)) :
    |(Nat.card (TriangleClassPerimeter n) : ℝ) - honsbergerTarget n| <
      |(m : ℝ) - honsbergerTarget n| := by
  rw [card_triangleClassPerimeter]
  have h1 : |(honsbergerCount n : ℝ) - honsbergerTarget n| ≤ 1 / 3 :=
    abs_honsbergerCount_sub_honsbergerTarget_le n
  have hne : m ≠ (honsbergerCount n : ℤ) := by
    rw [← card_triangleClassPerimeter n]
    exact hm
  have hgap : (1 : ℝ) ≤ |(m : ℝ) - (honsbergerCount n : ℝ)| := by
    have hint : (1 : ℤ) ≤ |m - (honsbergerCount n : ℤ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast hint
  have htri : |(m : ℝ) - (honsbergerCount n : ℝ)| ≤
      |(m : ℝ) - honsbergerTarget n| + |(honsbergerCount n : ℝ) - honsbergerTarget n| := by
    calc
      |(m : ℝ) - (honsbergerCount n : ℝ)|
          = |((m : ℝ) - honsbergerTarget n) - ((honsbergerCount n : ℝ) - honsbergerTarget n)| := by
            ring_nf
      _ ≤ |(m : ℝ) - honsbergerTarget n| + |(honsbergerCount n : ℝ) - honsbergerTarget n| :=
            abs_sub _ _
  linarith

/-- `round (honsbergerTarget n)` equals `Nat.card (TriangleClassPerimeter n)`. -/
theorem round_honsbergerTarget_eq_card (n : ℕ) :
    round (honsbergerTarget n) = (Nat.card (TriangleClassPerimeter n) : ℤ) := by
  rw [card_triangleClassPerimeter, round_honsbergerTarget]

/-- Pairs `(a, b)` corresponding to ordered integer triangles of diameter `d`. -/
private abbrev DiamPair (d : ℕ) : Type :=
  { p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ d ∧ d < p.1 + p.2 }

private lemma finite_diamPair (d : ℕ) : Finite (DiamPair d) := by
  let f : DiamPair d → Fin (d + 1) × Fin (d + 1) :=
    fun p ↦ (⟨p.1.1, by omega⟩, ⟨p.1.2, by omega⟩)
  refine Finite.of_injective f ?_
  intro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ h
  simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
  ext <;> simp [h]

private lemma card_diamPair_add_two (d : ℕ) :
    Nat.card (DiamPair (d + 2)) = Nat.card (DiamPair d) + (d + 2) := by
  have : Finite (DiamPair (d + 2)) := finite_diamPair (d + 2)
  have : Finite (DiamPair d) := finite_diamPair d
  let e : DiamPair (d + 2) ≃ Fin (d + 2) ⊕ DiamPair d :=
    { toFun := fun ⟨⟨a, b⟩, ha, hab, hbd, hlt⟩ ↦ by
        dsimp only at ha hab hbd hlt
        exact if htop : b = d + 2 then Sum.inl ⟨a - 1, by omega⟩
        else Sum.inr ⟨(a - 1, b - 1),
          by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      invFun
        | Sum.inl k => ⟨(k.1 + 1, d + 2),
            by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩
        | Sum.inr ⟨⟨a, b⟩, ha, hab, hbd, hlt⟩ => by
            dsimp only at ha hab hbd hlt
            exact ⟨(a + 1, b + 1),
              by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega⟩
      left_inv := fun ⟨⟨a, b⟩, ha, hab, hbd, hlt⟩ ↦ by
        dsimp only at ha hab hbd hlt ⊢
        split_ifs with htop <;> dsimp only <;> ext <;> dsimp only <;> omega
      right_inv := fun x ↦ by
        rcases x with k | ⟨⟨a, b⟩, ha, hab, hbd, hlt⟩
        · simp
        · dsimp only at ha hab hbd hlt ⊢
          split_ifs with htop
          · omega
          · refine congrArg Sum.inr ?_
            ext <;> dsimp only <;> omega }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_fin, add_comm]

/-- **Diameter enumeration**: the number of congruence classes of integer triangles of diameter
`d` equals `⌊(d + 1)² / 4⌋`. -/
theorem card_triangleClassDiameter (d : ℕ) :
    Nat.card (TriangleClassDiameter d) = (d + 1) ^ 2 / 4 := by
  let e : { t : OrderedIntegerTriangle // t.1.2.2 = d } ≃ DiamPair d :=
    { toFun := fun ⟨⟨⟨a, b, c⟩, ha, hab, hbc, hlt⟩, hc⟩ ↦
        ⟨(a, b), ha, hab, hc ▸ hbc, hc ▸ hlt⟩
      invFun := fun ⟨⟨a, b⟩, ha, hab, hbd, hlt⟩ ↦
        ⟨⟨(a, b, d), ha, hab, hbd, hlt⟩, rfl⟩
      left_inv := fun ⟨⟨⟨a, b, c⟩, ha, hab, hbc, hlt⟩, hc⟩ ↦ by subst hc; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (triangleClassDiameterEquiv d), Nat.card_congr e]
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · interval_cases d
      · have hemp : IsEmpty (DiamPair 0) := ⟨fun ⟨⟨a, b⟩, _⟩ ↦ by dsimp only at *; omega⟩
        exact Nat.card_eq_zero.mpr (Or.inl hemp)
      · let e1 : DiamPair 1 ≃ Unit :=
          { toFun := fun _ ↦ ()
            invFun := fun _ ↦ ⟨(1, 1), by decide, by decide, by decide, by decide⟩
            left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by ext <;> dsimp only at * <;> omega
            right_inv := fun _ ↦ rfl }
        simp [Nat.card_congr e1]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2
      rw [card_diamPair_add_two, ih k (by omega)]
      have hsq : (k + 2 + 1) ^ 2 = 4 * (k + 2) + (k + 1) ^ 2 := by ring
      rw [hsq, Nat.mul_add_div (by decide)]
      omega

/-! ### 3. Altitude bounds and sharp `(1, d, d)` triangles -/

private lemma height_sq_eq_heron (T : IntegerTriangle) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    T.simplex.height i₁ ^ 2 =
      let x := (T.side i₂ i₃ : ℝ)
      let y := (T.side i₁ i₃ : ℝ)
      let z := (T.side i₁ i₂ : ℝ)
      (x + y + z) * (x + y - z) * (x - y + z) * (-x + y + z) / (4 * x ^ 2) := by
  have hvol := T.simplex.volume_eq_height_mul h₁₂ h₁₃ h₂₃
  have hheron := IntegerTriangle.sixteen_mul_volume_sq_general T.simplex h₁₂ h₁₃ h₂₃
  have hx_pos : (0 : ℝ) < T.side i₂ i₃ := Nat.cast_pos.mpr (T.side_pos h₂₃)
  have hx_ne : (T.side i₂ i₃ : ℝ) ≠ 0 := hx_pos.ne'
  rw [← T.side_eq_dist i₂ i₃] at hvol
  simp only [← T.side_eq_dist] at hheron
  have h16 : 16 * T.simplex.volume ^ 2 =
      4 * (T.simplex.height i₁ ^ 2 * (T.side i₂ i₃ : ℝ) ^ 2) := by
    rw [hvol]
    ring
  rw [h16] at hheron
  dsimp only
  field_simp [hx_ne]
  linarith

private lemma sum_map_sides (T : IntegerTriangle) (f : ℕ → ℕ) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    f (T.side i₂ i₃) + f (T.side i₁ i₃) + f (T.side i₁ i₂) =
      f T.minSide + f (T.perimeter - T.minSide - T.diameter) + f T.diameter := by
  have h012 : f (T.side i₂ i₃) + f (T.side i₁ i₃) + f (T.side i₁ i₂) =
      f (T.side 0 1) + f (T.side 1 2) + f (T.side 2 0) := by
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h₁₂ h₁₃ h₂₃ ⊢
    all_goals try exact (h₁₂ rfl).elim
    all_goals try exact (h₁₃ rfl).elim
    all_goals try exact (h₂₃ rfl).elim
    all_goals
      ((try rw [T.side_comm 1 0]); (try rw [T.side_comm 2 1]); (try rw [T.side_comm 0 2]))
    all_goals ring
  rw [h012, IntegerTriangle.minSide_def, IntegerTriangle.perimeter_def,
    IntegerTriangle.diameter_def]
  set x := T.side 0 1
  set y := T.side 1 2
  set z := T.side 2 0
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · rw [show min x (min y z) = x by omega, show max x (max y z) = z by omega,
        show x + y + z - x - z = y by omega]
    · rcases le_total x z with hxz | hzx
      · rw [show min x (min y z) = x by omega, show max x (max y z) = y by omega,
          show x + y + z - x - y = z by omega]; omega
      · rw [show min x (min y z) = z by omega, show max x (max y z) = y by omega,
          show x + y + z - z - y = x by omega]; omega
  · rcases le_total x z with hxz | hzx
    · rw [show min x (min y z) = y by omega, show max x (max y z) = z by omega,
        show x + y + z - y - z = x by omega]; omega
    · rcases le_total y z with hyz | hzy
      · rw [show min x (min y z) = y by omega, show max x (max y z) = x by omega,
          show x + y + z - y - x = z by omega]; omega
      · rw [show min x (min y z) = z by omega, show max x (max y z) = x by omega,
          show x + y + z - z - x = y by omega]; omega

private lemma sorted_heron_bounds (T : IntegerTriangle) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    let a := (T.minSide : ℝ)
    let b := ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ)
    let d := (T.diameter : ℝ)
    (a + b + d) * (a + b - d) * (a - b + d) * (-a + b + d) / (4 * d ^ 2) ≤
      T.simplex.height i₁ ^ 2 ∧
      (2 * d + 1) * 1 * a * d ≤ (a + b + d) * (a + b - d) * (a - b + d) * (-a + b + d) := by
  have ht := T.toOrdered.2
  dsimp only [IntegerTriangle.toOrdered_def] at ht
  have ha_nat : 1 ≤ T.minSide := ht.1
  have hab_nat : T.minSide ≤ T.perimeter - T.minSide - T.diameter := ht.2.1
  have hbc_nat : T.perimeter - T.minSide - T.diameter ≤ T.diameter := ht.2.2.1
  have htri_nat : T.diameter < T.minSide + (T.perimeter - T.minSide - T.diameter) := ht.2.2.2
  have hx_le_d : T.side i₂ i₃ ≤ T.diameter := side_le_diameter T i₂ i₃
  have hx_pos : (0 : ℝ) < T.side i₂ i₃ := Nat.cast_pos.mpr (T.side_pos h₂₃)
  have hd_pos : (0 : ℝ) < T.diameter := by
    have : 0 < T.diameter := by omega
    exact Nat.cast_pos.mpr this
  have hnum_eq :
      let x := (T.side i₂ i₃ : ℝ)
      let y := (T.side i₁ i₃ : ℝ)
      let z := (T.side i₁ i₂ : ℝ)
      let a := (T.minSide : ℝ)
      let b := ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ)
      let d := (T.diameter : ℝ)
      (x + y + z) * (x + y - z) * (x - y + z) * (-x + y + z) =
        (a + b + d) * (a + b - d) * (a - b + d) * (-a + b + d) := by
    have hsum2 : (T.side i₂ i₃ : ℝ) ^ 2 + (T.side i₁ i₃ : ℝ) ^ 2 + (T.side i₁ i₂ : ℝ) ^ 2 =
        (T.minSide : ℝ) ^ 2 + ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) ^ 2 +
          (T.diameter : ℝ) ^ 2 := by
      exact_mod_cast sum_map_sides T (· ^ 2) h₁₂ h₁₃ h₂₃
    have hsum4 : (T.side i₂ i₃ : ℝ) ^ 4 + (T.side i₁ i₃ : ℝ) ^ 4 + (T.side i₁ i₂ : ℝ) ^ 4 =
        (T.minSide : ℝ) ^ 4 + ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) ^ 4 +
          (T.diameter : ℝ) ^ 4 := by
      exact_mod_cast sum_map_sides T (· ^ 4) h₁₂ h₁₃ h₂₃
    have hid (u v w : ℝ) : (u + v + w) * (u + v - w) * (u - v + w) * (-u + v + w) =
        (u ^ 2 + v ^ 2 + w ^ 2) ^ 2 - 2 * (u ^ 4 + v ^ 4 + w ^ 4) := by ring
    dsimp only
    rw [hid, hid, hsum2, hsum4]
  have ha_r : (1 : ℝ) ≤ T.minSide := by exact_mod_cast ha_nat
  have hab_r : (T.minSide : ℝ) ≤ ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) := by
    exact_mod_cast hab_nat
  have hbc_r : ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) ≤ T.diameter := by
    exact_mod_cast hbc_nat
  have htri_r : (T.diameter : ℝ) + 1 ≤
      (T.minSide : ℝ) + ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) := by
    exact_mod_cast htri_nat
  set a : ℝ := (T.minSide : ℝ)
  set b : ℝ := ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ)
  set d : ℝ := (T.diameter : ℝ)
  have hf1 : 2 * d + 1 ≤ a + b + d := by linarith
  have hf2 : 1 ≤ a + b - d := by linarith
  have hf3 : a ≤ a - b + d := by linarith
  have hf4 : d ≤ -a + b + d := by linarith
  have hprod : (2 * d + 1) * 1 * a * d ≤
      (a + b + d) * (a + b - d) * (a - b + d) * (-a + b + d) := by
    have h12 : (2 * d + 1) * 1 ≤ (a + b + d) * (a + b - d) := by nlinarith
    have h34 : a * d ≤ (a - b + d) * (-a + b + d) := by nlinarith
    have hmul := mul_le_mul h12 h34 (by positivity) (by positivity)
    linarith [hmul]
  refine ⟨?_, hprod⟩
  rw [height_sq_eq_heron T h₁₂ h₁₃ h₂₃]
  dsimp only
  rw [hnum_eq]
  have hnum_pos : 0 < (a + b + d) * (a + b - d) * (a - b + d) * (-a + b + d) := by
    have hpos : 0 < (2 * d + 1) * 1 * a * d := by positivity
    linarith
  have hden_le : 4 * (T.side i₂ i₃ : ℝ) ^ 2 ≤ 4 * d ^ 2 := by
    have hle : (T.side i₂ i₃ : ℝ) ≤ d := Nat.cast_le.mpr hx_le_d
    nlinarith
  exact div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden_le

private lemma exists_other_two (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma height_sq_gt_of_minSide_ge (T : IntegerTriangle) (i : Fin 3) {k : ℕ}
    (hk : k ≤ T.minSide) :
    (k : ℝ) / 2 < T.simplex.height i ^ 2 := by
  obtain ⟨j, l, hij, hil, hjl⟩ := exists_other_two i
  have ⟨hge, hprod⟩ := sorted_heron_bounds T hij hil hjl
  have ht := T.toOrdered.2
  dsimp only [IntegerTriangle.toOrdered_def] at ht
  have ha_ge : (k : ℝ) ≤ T.minSide := by exact_mod_cast hk
  have ha_pos : (0 : ℝ) < T.minSide := by exact_mod_cast ht.1
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd_pos : (0 : ℝ) < T.diameter := by
    have : 0 < T.diameter := by omega
    exact Nat.cast_pos.mpr this
  have hnum_gt : 2 * (k : ℝ) * (T.diameter : ℝ) ^ 2 <
      (2 * (T.diameter : ℝ) + 1) * 1 * (T.minSide : ℝ) * (T.diameter : ℝ) := by
    have h1 : 2 * (T.diameter : ℝ) ^ 2 < (2 * (T.diameter : ℝ) + 1) * (T.diameter : ℝ) := by
      nlinarith
    have hstep1 : 2 * (k : ℝ) * (T.diameter : ℝ) ^ 2 ≤
        2 * (T.minSide : ℝ) * (T.diameter : ℝ) ^ 2 := by
      have hdsq : (0 : ℝ) ≤ (T.diameter : ℝ) ^ 2 := by positivity
      have h2k : 2 * (k : ℝ) ≤ 2 * (T.minSide : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h2k hdsq
    have hstep2 : 2 * (T.minSide : ℝ) * (T.diameter : ℝ) ^ 2 <
        (2 * (T.diameter : ℝ) + 1) * 1 * (T.minSide : ℝ) * (T.diameter : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right h1 ha_pos
      linarith [hmul]
    linarith
  have hdiv_gt : (k : ℝ) / 2 <
      ((T.minSide : ℝ) + ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) + T.diameter) *
        ((T.minSide : ℝ) + ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) - T.diameter) *
        ((T.minSide : ℝ) - ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) + T.diameter) *
        (-(T.minSide : ℝ) + ((T.perimeter - T.minSide - T.diameter : ℕ) : ℝ) + T.diameter) /
        (4 * (T.diameter : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-- Every altitude of an integer triangle is strictly greater than `1 / √2`. -/
theorem altitude_gt_inv_sqrt_two (T : IntegerTriangle) (i : Fin 3) :
    1 / Real.sqrt 2 < T.simplex.height i := by
  have ht := T.toOrdered.2
  dsimp only [IntegerTriangle.toOrdered_def] at ht
  have hlt := height_sq_gt_of_minSide_ge T i ht.1
  have hsq : (1 / Real.sqrt 2) ^ 2 < T.simplex.height i ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    simpa using hlt
  nlinarith [T.simplex.height_pos i, Real.sqrt_nonneg 2,
    div_nonneg zero_le_one (Real.sqrt_nonneg 2)]

/-- If every side of an integer triangle has length at least `2`, then every altitude is strictly
greater than `1`. -/
theorem altitude_gt_one_of_two_le (T : IntegerTriangle)
    (hmin : ∀ a b : Fin 3, a ≠ b → 2 ≤ T.side a b) (i : Fin 3) :
    1 < T.simplex.height i := by
  have hk : 2 ≤ T.minSide := by
    rw [IntegerTriangle.minSide_def]
    exact le_min (hmin 0 1 (by decide)) (le_min (hmin 1 2 (by decide)) (hmin 2 0 (by decide)))
  have hlt := height_sq_gt_of_minSide_ge T i hk
  have hlt1 : 1 < T.simplex.height i ^ 2 := by
    have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    linarith
  nlinarith [T.simplex.height_pos i]

/-- For a `(1, d, d)` integer triangle, the altitude measured from either side of length `d` has
square `1 - 1 / (4 * d²)`. -/
theorem height_sq_of_isosceles_one (T : IntegerTriangle) (d : ℕ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hside : T.side j k = d)
    (hlegs : (T.side i j = 1 ∧ T.side i k = d) ∨ (T.side i j = d ∧ T.side i k = 1)) :
    T.simplex.height i ^ 2 = 1 - 1 / (4 * (d : ℝ) ^ 2) ∧ T.simplex.height i < 1 := by
  have hd_pos : 0 < d := by rw [← hside]; exact T.side_pos hjk
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
  have hsq : T.simplex.height i ^ 2 = 1 - 1 / (4 * (d : ℝ) ^ 2) := by
    rw [height_sq_eq_heron T hij hik hjk, hside]
    rcases hlegs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> push_cast <;> field_simp [hd_ne] <;>
      ring
  have hlt1 : T.simplex.height i ^ 2 < 1 := by
    rw [hsq]
    have hpos : 0 < 1 / (4 * (d : ℝ) ^ 2) := by positivity
    linarith
  refine ⟨hsq, ?_⟩
  nlinarith [T.simplex.height_pos i]

/-- Explicit `(1, d, d)` integer triangle for any `d ≥ 1`, with sides `side 0 1 = d`,
`side 1 2 = d`, and `side 0 2 = 1`. -/
noncomputable def isoscelesOneTriangle (d : ℕ) (hd : 1 ≤ d) : IntegerTriangle :=
  OrderedIntegerTriangle.toIntegerTriangle
    ⟨(1, d, d), by dsimp only; omega, hd, le_rfl, by dsimp only; omega⟩

/-- Definitional unfolding of `isoscelesOneTriangle`. -/
theorem isoscelesOneTriangle_def (d : ℕ) (hd : 1 ≤ d) :
    isoscelesOneTriangle d hd = OrderedIntegerTriangle.toIntegerTriangle
      ⟨(1, d, d), by dsimp only; omega, hd, le_rfl, by dsimp only; omega⟩ := rfl

/-- The altitude of `isoscelesOneTriangle d hd` from vertex `2` (opposite side `(0, 1)` of length
`d`) has squared length `1 - 1 / (4 * d²)`. -/
theorem height_isoscelesOneTriangle_sq (d : ℕ) (hd : 1 ≤ d) :
    (isoscelesOneTriangle d hd).simplex.height 2 ^ 2 = 1 - 1 / (4 * (d : ℝ) ^ 2) := by
  have h := height_sq_of_isosceles_one (isoscelesOneTriangle d hd) d (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
    (by simp [isoscelesOneTriangle_def])
    (Or.inl ⟨by simp [isoscelesOneTriangle_def, IntegerTriangle.side_comm],
      by simp [isoscelesOneTriangle_def, IntegerTriangle.side_comm]⟩)
  exact h.1

/-- At `d = 1`, `isoscelesOneTriangle 1 le_rfl` is the `(1, 1, 1)` equilateral triangle with
altitude `√3 / 2`, showing the bound `√3 / 2 ≤ h` is sharp (not strict). -/
theorem height_isoscelesOneTriangle_one :
    (isoscelesOneTriangle 1 le_rfl).simplex.height 2 = Real.sqrt 3 / 2 := by
  have hsq : (isoscelesOneTriangle 1 le_rfl).simplex.height 2 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [height_isoscelesOneTriangle_sq 1 le_rfl, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos := (isoscelesOneTriangle 1 le_rfl).simplex.height_pos 2
  have hrhs : 0 ≤ Real.sqrt 3 / 2 := by positivity
  exact (sq_eq_sq₀ hpos.le hrhs).mp hsq

/-- Sharp non-strict lower bound: every altitude of every integer triangle is at least `√3 / 2`. -/
theorem sqrt_three_div_two_le_altitude (T : IntegerTriangle) (i : Fin 3) :
    Real.sqrt 3 / 2 ≤ T.simplex.height i := by
  by_cases ha : 2 ≤ T.minSide
  · have h1 : 1 < T.simplex.height i :=
      altitude_gt_one_of_two_le T (fun x y hxy ↦ le_trans ha (minSide_le_side T hxy)) i
    have hsqrt : Real.sqrt 3 / 2 < 1 := by
      have hs : Real.sqrt 3 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    linarith
  · have ht := T.toOrdered.2
    dsimp only [IntegerTriangle.toOrdered_def] at ht
    have ha1 : T.minSide = 1 := by omega
    have hbc : T.perimeter - T.minSide - T.diameter = T.diameter := by omega
    have hbc' : T.perimeter - 1 - T.diameter = T.diameter := by rw [← ha1]; exact hbc
    obtain ⟨j, k, hij, hik, hjk⟩ := exists_other_two i
    have ⟨hge, _⟩ := sorted_heron_bounds T hij hik hjk
    rw [ha1, hbc'] at hge
    have hd_ge : (1 : ℝ) ≤ T.diameter := by
      have : 1 ≤ T.diameter := by omega
      exact_mod_cast this
    have hd_pos : (0 : ℝ) < T.diameter := by linarith
    have hnum :
        ((1 : ℕ) + (T.diameter : ℝ) + T.diameter) * ((1 : ℕ) + (T.diameter : ℝ) - T.diameter) *
          ((1 : ℕ) - (T.diameter : ℝ) + T.diameter) *
          (-((1 : ℕ) : ℝ) + T.diameter + T.diameter) / (4 * (T.diameter : ℝ) ^ 2) =
          1 - 1 / (4 * (T.diameter : ℝ) ^ 2) := by
      have hd_ne : (T.diameter : ℝ) ≠ 0 := hd_pos.ne'
      push_cast
      field_simp [hd_ne]
      ring
    have hge' : 3 / 4 ≤ T.simplex.height i ^ 2 := by
      have hsub : 3 / 4 ≤ 1 - 1 / (4 * (T.diameter : ℝ) ^ 2) := by
        have h4d : (4 : ℝ) ≤ 4 * (T.diameter : ℝ) ^ 2 := by nlinarith
        have hinv : 1 / (4 * (T.diameter : ℝ) ^ 2) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) h4d
        linarith
      push_cast at hge hnum ⊢
      linarith
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ T.simplex.height i ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num at hge' ⊢
      exact hge'
    nlinarith [T.simplex.height_pos i, Real.sqrt_nonneg 3]

end Papers.arxiv_2112_00899
