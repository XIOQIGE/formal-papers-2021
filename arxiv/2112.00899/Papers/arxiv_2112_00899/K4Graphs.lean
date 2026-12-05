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

public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import PaperLib.Geometry.Euclidean.Tetrahedron

import Mathlib.Geometry.Euclidean.Congruence

/-!
# Integer Tetrahedra, Edge-Labelled `K₄` Graphs, and Congruence Classes

Foundational geometric and combinatorial objects from East–Hendriksen–Park,
*"On the enumeration of integer tetrahedra"* (`arXiv:2112.00899`), under standard Lean axioms:

1. **Integer tetrahedra (`IntegerTetrahedron`)**: nondegenerate `3`-simplices in `ℝ³` with positive
   integer side lengths, orientation determinant `simplexOrientDet`, and determinant scaling under
   affine isometries and vertex permutations.
2. **Edge-labelled `K₄` graphs (`K4EdgeGraph`)**: complete graphs on `Fin 4` with positive integer
   weights `(A, B, C, a, b, c)`, the natural `Perm (Fin 4)` action, the forgetful map
   `IntegerTetrahedron.toK4EdgeGraph`, affine-isometry rigidity, and the Coxeter type-`D₃`
   isomorphism `typeDSubgroupThreeEquivPermFour : SignedPerm.typeDSubgroup 3 ≃* Perm (Fin 4)`.
3. **Congruence quotients (`TetClass`, `TetProperClass`)**: full congruence modulo affine
   isometries and vertex permutations, and proper (orientation-preserving) congruence modulo
   determinant-`1` affine isometries, with perimeter and diameter subtypes.

## Main declarations

- `IntegerTetrahedron`, `IntegerTetrahedron.side`, `IntegerTetrahedron.perimeter`,
  `IntegerTetrahedron.diameter`, `simplexOrientDet`,
  `simplexOrientDet_comp_affineIsometryEquiv_perm`
- `K4EdgeGraph`, `K4EdgeGraph.edge`, `K4EdgeGraph.perimeter`, `K4EdgeGraph.diameter`,
  `K4EdgeGraph.pairTuple`, `K4EdgeGraph.permSmul`, `K4EdgeGraph.instMulActionPerm`
- `IntegerTetrahedron.toK4EdgeGraph`, `exists_affineIsometryEquiv_of_toK4EdgeGraph_eq`,
  `typeDSubgroupThreeEquivPermFour`, `typeDSubgroupThreeEquivPermFour_smul_pairTuple`
- `TetCongruent`, `tetCongruentSetoid`, `TetClass`, `TetClassPerimeter`, `TetClassDiameter`,
  `TetClassPerimDiam`
- `TetProperCongruent`, `tetProperCongruentSetoid`, `TetProperClass`,
  `TetProperClassPerimeter`, `TetProperClassDiameter`, `TetProperClassPerimDiam`

## Source correspondence

- Section : `IntegerTetrahedron`, `K4EdgeGraph`, `Perm (Fin 4)` action,
  `TetCongruent`, `TetClass`, `TetProperCongruent`, and `TetProperClass`.
- Subsection : `K4EdgeGraph.pairTuple`, `typeDSubgroupThreeEquivPermFour`,
  and `typeDSubgroupThreeEquivPermFour_smul_pairTuple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00899

open scoped RealInnerProductSpace

/-! ### 1. Integer tetrahedra and orientation determinant -/

/-- A nondegenerate tetrahedron in `ℝ³` with positive integer side lengths. -/
@[ext]
structure IntegerTetrahedron where
  /-- The underlying nondegenerate affine `3`-simplex in `ℝ³`. -/
  simplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3
  /-- Every pair of distinct vertices has positive integer Euclidean distance. -/
  sidePosInt : ∀ i j : Fin 4, i ≠ j →
    ∃ d : ℕ, 0 < d ∧ dist (simplex.points i) (simplex.points j) = (d : ℝ)

namespace IntegerTetrahedron

/-- The integer side length between vertices `i` and `j` of an integer tetrahedron (`0` if equal).
-/
@[expose] noncomputable def side (T : IntegerTetrahedron) (i j : Fin 4) : ℕ :=
  if h : i = j then 0 else Classical.choose (T.sidePosInt i j h)

/-- Definitional unfolding of `IntegerTetrahedron.side`. -/
theorem side_def (T : IntegerTetrahedron) (i j : Fin 4) :
    T.side i j = if h : i = j then 0 else Classical.choose (T.sidePosInt i j h) := rfl

/-- Self-distance on an integer tetrahedron is `0`. -/
@[simp, grind =] theorem side_self (T : IntegerTetrahedron) (i : Fin 4) : T.side i i = 0 := by
  simp [side_def]

/-- Side lengths between distinct vertices of an integer tetrahedron are strictly positive. -/
theorem side_pos (T : IntegerTetrahedron) {i j : Fin 4} (hij : i ≠ j) : 0 < T.side i j := by
  simpa [side_def, hij] using (Classical.choose_spec (T.sidePosInt i j hij)).1

/-- The natural-number side length casts to the Euclidean distance between vertices. -/
@[simp, grind =] theorem cast_side_eq_dist (T : IntegerTetrahedron) (i j : Fin 4) :
    (T.side i j : ℝ) = dist (T.simplex.points i) (T.simplex.points j) := by
  by_cases hij : i = j
  · subst hij; simp
  · simpa [side_def, hij] using (Classical.choose_spec (T.sidePosInt i j hij)).2.symm

/-- Side lengths are symmetric in the vertex indices. -/
theorem side_comm (T : IntegerTetrahedron) (i j : Fin 4) : T.side i j = T.side j i := by
  apply Nat.cast_injective (R := ℝ); rw [T.cast_side_eq_dist, T.cast_side_eq_dist, dist_comm]

/-- The perimeter of an integer tetrahedron (sum of its six edge lengths). -/
@[expose] noncomputable def perimeter (T : IntegerTetrahedron) : ℕ :=
  T.side 1 2 + T.side 0 2 + T.side 0 1 + T.side 0 3 + T.side 1 3 + T.side 2 3

/-- Definitional unfolding of `IntegerTetrahedron.perimeter`. -/
theorem perimeter_def (T : IntegerTetrahedron) : T.perimeter =
    T.side 1 2 + T.side 0 2 + T.side 0 1 + T.side 0 3 + T.side 1 3 + T.side 2 3 := rfl

/-- The diameter of an integer tetrahedron (maximum of its six edge lengths). -/
@[expose] noncomputable def diameter (T : IntegerTetrahedron) : ℕ :=
  max (T.side 1 2) (max (T.side 0 2) (max (T.side 0 1)
    (max (T.side 0 3) (max (T.side 1 3) (T.side 2 3)))))

/-- Definitional unfolding of `IntegerTetrahedron.diameter`. -/
theorem diameter_def (T : IntegerTetrahedron) : T.diameter = max (T.side 1 2) (max (T.side 0 2)
    (max (T.side 0 1) (max (T.side 0 3) (max (T.side 1 3) (T.side 2 3))))) := rfl

/-- Every side length of an integer tetrahedron is at most its diameter. -/
theorem side_le_diameter (T : IntegerTetrahedron) (i j : Fin 4) :
    T.side i j ≤ T.diameter := by
  fin_cases i <;> fin_cases j <;> simp [diameter_def, le_max_iff, side_self]
  all_goals simp [T.side_comm 1 0, T.side_comm 2 0, T.side_comm 2 1,
    T.side_comm 3 0, T.side_comm 3 1, T.side_comm 3 2]

private lemma eq_of_eq_max6 {d x₁ x₂ x₃ x₄ x₅ x₆ : ℕ}
    (h : d = max x₁ (max x₂ (max x₃ (max x₄ (max x₅ x₆))))) :
    d = x₁ ∨ d = x₂ ∨ d = x₃ ∨ d = x₄ ∨ d = x₅ ∨ d = x₆ := by omega

/-- Some pair of distinct vertices attains the diameter of an integer tetrahedron. -/
theorem exists_side_eq_diameter (T : IntegerTetrahedron) :
    ∃ i j : Fin 4, i ≠ j ∧ T.side i j = T.diameter := by
  rcases eq_of_eq_max6 T.diameter_def with h | h | h | h | h | h <;> first
    | exact ⟨1, 2, (by decide : (1 : Fin 4) ≠ 2), h.symm⟩
    | exact ⟨0, 2, (by decide : (0 : Fin 4) ≠ 2), h.symm⟩
    | exact ⟨0, 1, (by decide : (0 : Fin 4) ≠ 1), h.symm⟩
    | exact ⟨0, 3, (by decide : (0 : Fin 4) ≠ 3), h.symm⟩
    | exact ⟨1, 3, (by decide : (1 : Fin 4) ≠ 3), h.symm⟩
    | exact ⟨2, 3, (by decide : (2 : Fin 4) ≠ 3), h.symm⟩

end IntegerTetrahedron

private def fin3EquivNeZero : Fin 3 ≃ { x : Fin 4 // x ≠ 0 } where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun x := x.1.pred x.2
  left_inv i := Fin.pred_succ i
  right_inv x := Subtype.ext (Fin.succ_pred x.1 x.2)

/-- Signed orientation determinant `det (p 1 - p 0, p 2 - p 0, p 3 - p 0)` in `ℝ³`. -/
@[expose] noncomputable def simplexOrientDet (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i : Fin 3 ↦ p i.succ - p 0)

/-- Definitional unfolding of `simplexOrientDet`. -/
theorem simplexOrientDet_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    simplexOrientDet p =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i : Fin 3 ↦ p i.succ - p 0) := rfl

/-- Express `simplexOrientDet` as the determinant of the `3 × 3` row matrix `(p i.succ - p 0) k`.
-/
theorem simplexOrientDet_eq_det_sub (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    simplexOrientDet p = (Matrix.of fun i k : Fin 3 ↦ (p i.succ - p 0) k).det := by
  rw [simplexOrientDet_def, Module.Basis.det_apply, ← Matrix.det_transpose]; rfl

/-- Four points in `ℝ³` with nonzero `simplexOrientDet` are affinely independent. -/
theorem affineIndependent_of_simplexOrientDet_ne_zero
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (h : simplexOrientDet p ≠ 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
  have hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun i : Fin 3 ↦ p i.succ -ᵥ p 0) ≠ 0 := by
    simp only [vsub_eq_sub]; rw [← simplexOrientDet_def]; exact h
  have hli3 := ((Module.Basis.is_basis_iff_det
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).mpr (isUnit_iff_ne_zero.mpr hdet)).1
  convert hli3.comp fin3EquivNeZero.symm fin3EquivNeZero.symm.injective using 2
  ext x; simp [fin3EquivNeZero]

private noncomputable def homCoordMatrix
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun k ↦ p i k) j

private lemma homCoordMatrix_det (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (homCoordMatrix p).det = simplexOrientDet p := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    (if i = j then 1 else 0) - if i ≠ 0 ∧ j = 0 then 1 else 0
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E fun i j hij ↦ by
      have hlt : i < j := hij
      simp [E, ne_of_lt hlt, ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)]]
    exact Finset.prod_eq_one fun i _ ↦ by by_cases hi0 : i = 0 <;> simp [E, hi0]
  let M : Matrix (Fin 4) (Fin 4) ℝ := E * homCoordMatrix p
  have hM_col0 (i : Fin 4) : M i 0 = if i = 0 then 1 else 0 := by
    rw [show M = E * homCoordMatrix p from rfl, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [E, homCoordMatrix]
  have hM_exp : M.det = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ ↦ by
      simp [hM_col0, Fin.succ_ne_zero i]), add_zero, hM_col0 0]; simp [Fin.succAbove_zero]
  rw [← show M.det = (homCoordMatrix p).det by simp [M, Matrix.det_mul, hE_det], hM_exp,
    show M.submatrix Fin.succ Fin.succ = Matrix.of fun i k : Fin 3 ↦ (p i.succ - p 0) k from
      Matrix.ext fun i k ↦ by
        rw [Matrix.submatrix_apply, show M = E * homCoordMatrix p from rfl, Matrix.mul_apply,
          Fin.sum_univ_four]; fin_cases i <;> simp [E, homCoordMatrix] <;> ring,
    ← simplexOrientDet_eq_det_sub]

/-- Affine isometry and vertex permutation scale `simplexOrientDet` by `det f * sign σ`. -/
theorem simplexOrientDet_comp_affineIsometryEquiv_perm
    (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : Equiv.Perm (Fin 4)) (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    simplexOrientDet (fun i ↦ f (p (σ i))) =
      LinearMap.det f.linearIsometryEquiv.toLinearMap *
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * simplexOrientDet p := by
  have hperm : simplexOrientDet (fun i ↦ p (σ i)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * simplexOrientDet p := by
    rw [← homCoordMatrix_det, ← homCoordMatrix_det,
      show homCoordMatrix (fun i ↦ p (σ i)) = (homCoordMatrix p).submatrix σ id from
        Matrix.ext fun i j ↦ by simp [homCoordMatrix], Matrix.det_permute]
  have hlin : simplexOrientDet (fun i ↦ f (p (σ i))) =
      LinearMap.det f.linearIsometryEquiv.toLinearMap * simplexOrientDet (fun i ↦ p (σ i)) := by
    rw [simplexOrientDet_def, simplexOrientDet_def]
    have hcomp : (fun i : Fin 3 ↦ f (p (σ i.succ)) - f (p (σ 0))) =
        f.linearIsometryEquiv.toLinearMap ∘ (fun i : Fin 3 ↦ p (σ i.succ) - p (σ 0)) := by
      funext i; exact (f.map_vsub (p (σ i.succ)) (p (σ 0))).symm
    rw [hcomp, Module.Basis.det_comp]
  rw [hlin, hperm]; ring

/-- Every nondegenerate `3`-simplex in `ℝ³` has nonzero orientation determinant. -/
theorem simplexOrientDet_ne_zero (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    simplexOrientDet s.points ≠ 0 := by
  have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent
  have hli : LinearIndependent ℝ (fun i : Fin 3 ↦ s.points i.succ - s.points 0) := by
    convert hli0.comp fin3EquivNeZero fin3EquivNeZero.injective using 2
    ext x; simp [vsub_eq_sub, fin3EquivNeZero]
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin 3 ↦ s.points i.succ - s.points 0)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  exact ((Module.Basis.is_basis_iff_det
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).mp ⟨hli, hspan⟩).ne_zero

/-- Any linear isometry equivalence of `ℝ³` has determinant `1` or `-1`. -/
theorem linearIsometryEquiv_det_eq_one_or_neg_one
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det L.toLinearMap = 1 ∨ LinearMap.det L.toLinearMap = -1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdet_sq := (Matrix.det_of_mem_unitary (L.toMatrix_mem_unitaryGroup b b)).2
  rw [star_trivial, LinearMap.det_toMatrix b.toBasis L.toLinearMap, ← sq] at hdet_sq
  exact sq_eq_one_iff.mp hdet_sq

/-! ### 2. Edge-labelled $K_4$ graphs, $\mathfrak{S}_4$-action, and type $D_3$ isomorphism -/

/-- Edge-labelled complete graph on `4` vertices `{0, 1, 2, 3}` with positive integer weights,
where opposite edges are `(A, a) = ({1, 2}, {0, 3})`, `(B, b) = ({0, 2}, {1, 3})`, and
`(C, c) = ({0, 1}, {2, 3})`. -/
@[ext]
structure K4EdgeGraph where
  /-- Edge label on `{1, 2}`. -/
  A : ℕ
  /-- Edge label on `{0, 2}`. -/
  B : ℕ
  /-- Edge label on `{0, 1}`. -/
  C : ℕ
  /-- Edge label on `{0, 3}`. -/
  a : ℕ
  /-- Edge label on `{1, 3}`. -/
  b : ℕ
  /-- Edge label on `{2, 3}`. -/
  c : ℕ
  /-- Strict positivity of edge label `A`. -/
  hA : 0 < A
  /-- Strict positivity of edge label `B`. -/
  hB : 0 < B
  /-- Strict positivity of edge label `C`. -/
  hC : 0 < C
  /-- Strict positivity of edge label `a`. -/
  ha : 0 < a
  /-- Strict positivity of edge label `b`. -/
  hb : 0 < b
  /-- Strict positivity of edge label `c`. -/
  hc : 0 < c

namespace K4EdgeGraph

instance instDecidableEq : DecidableEq K4EdgeGraph := fun G₁ G₂ ↦
  decidable_of_iff
    (G₁.A = G₂.A ∧ G₁.B = G₂.B ∧ G₁.C = G₂.C ∧ G₁.a = G₂.a ∧ G₁.b = G₂.b ∧ G₁.c = G₂.c)
    ⟨fun ⟨hA, hB, hC, ha, hb, hc⟩ ↦ K4EdgeGraph.ext hA hB hC ha hb hc,
     fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Symmetric edge weight on vertex pair `(i, j)` of a `K4EdgeGraph` (`0` when `i = j`). -/
@[expose] def edge (G : K4EdgeGraph) (i j : Fin 4) : ℕ :=
  match i, j with
  | 0, 1 => G.C | 1, 0 => G.C | 0, 2 => G.B | 2, 0 => G.B
  | 1, 2 => G.A | 2, 1 => G.A | 0, 3 => G.a | 3, 0 => G.a
  | 1, 3 => G.b | 3, 1 => G.b | 2, 3 => G.c | 3, 2 => G.c
  | _, _ => 0

/-- Definitional unfolding of `K4EdgeGraph.edge`. -/
theorem edge_def (G : K4EdgeGraph) (i j : Fin 4) :
    G.edge i j = match i, j with
      | 0, 1 => G.C | 1, 0 => G.C | 0, 2 => G.B | 2, 0 => G.B
      | 1, 2 => G.A | 2, 1 => G.A | 0, 3 => G.a | 3, 0 => G.a
      | 1, 3 => G.b | 3, 1 => G.b | 2, 3 => G.c | 3, 2 => G.c
      | _, _ => 0 := rfl

/-- Diagonal edge weight `G.edge i i` is `0`. -/
@[simp, grind =] theorem edge_self (G : K4EdgeGraph) (i : Fin 4) : G.edge i i = 0 := by
  fin_cases i <;> rfl
/-- Edge weight on `(0, 1)` is `G.C`. -/
@[simp, grind =] theorem edge_0_1 (G : K4EdgeGraph) : G.edge 0 1 = G.C := rfl
/-- Edge weight on `(1, 0)` is `G.C`. -/
@[simp, grind =] theorem edge_1_0 (G : K4EdgeGraph) : G.edge 1 0 = G.C := rfl
/-- Edge weight on `(0, 2)` is `G.B`. -/
@[simp, grind =] theorem edge_0_2 (G : K4EdgeGraph) : G.edge 0 2 = G.B := rfl
/-- Edge weight on `(2, 0)` is `G.B`. -/
@[simp, grind =] theorem edge_2_0 (G : K4EdgeGraph) : G.edge 2 0 = G.B := rfl
/-- Edge weight on `(1, 2)` is `G.A`. -/
@[simp, grind =] theorem edge_1_2 (G : K4EdgeGraph) : G.edge 1 2 = G.A := rfl
/-- Edge weight on `(2, 1)` is `G.A`. -/
@[simp, grind =] theorem edge_2_1 (G : K4EdgeGraph) : G.edge 2 1 = G.A := rfl
/-- Edge weight on `(0, 3)` is `G.a`. -/
@[simp, grind =] theorem edge_0_3 (G : K4EdgeGraph) : G.edge 0 3 = G.a := rfl
/-- Edge weight on `(3, 0)` is `G.a`. -/
@[simp, grind =] theorem edge_3_0 (G : K4EdgeGraph) : G.edge 3 0 = G.a := rfl
/-- Edge weight on `(1, 3)` is `G.b`. -/
@[simp, grind =] theorem edge_1_3 (G : K4EdgeGraph) : G.edge 1 3 = G.b := rfl
/-- Edge weight on `(3, 1)` is `G.b`. -/
@[simp, grind =] theorem edge_3_1 (G : K4EdgeGraph) : G.edge 3 1 = G.b := rfl
/-- Edge weight on `(2, 3)` is `G.c`. -/
@[simp, grind =] theorem edge_2_3 (G : K4EdgeGraph) : G.edge 2 3 = G.c := rfl
/-- Edge weight on `(3, 2)` is `G.c`. -/
@[simp, grind =] theorem edge_3_2 (G : K4EdgeGraph) : G.edge 3 2 = G.c := rfl

/-- Edge weights are symmetric in the vertex indices. -/
theorem edge_comm (G : K4EdgeGraph) (i j : Fin 4) : G.edge i j = G.edge j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Edge weights between distinct vertices are strictly positive. -/
theorem edge_pos_of_ne (G : K4EdgeGraph) {i j : Fin 4} (hij : i ≠ j) : 0 < G.edge i j := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact G.hA | exact G.hB | exact G.hC |
      exact G.ha | exact G.hb | exact G.hc

/-- Two `K4EdgeGraph`s with equal edge weights on all vertex pairs are equal. -/
theorem ext_edge {G₁ G₂ : K4EdgeGraph} (h : ∀ i j : Fin 4, G₁.edge i j = G₂.edge i j) :
    G₁ = G₂ := K4EdgeGraph.ext (h 1 2) (h 0 2) (h 0 1) (h 0 3) (h 1 3) (h 2 3)

/-- Sum of the six edge labels of a `K4EdgeGraph`. -/
@[expose] def perimeter (G : K4EdgeGraph) : ℕ := G.A + G.B + G.C + G.a + G.b + G.c

/-- Definitional unfolding of `K4EdgeGraph.perimeter`. -/
theorem perimeter_def (G : K4EdgeGraph) :
    G.perimeter = G.A + G.B + G.C + G.a + G.b + G.c := rfl

/-- Maximum of the six edge labels of a `K4EdgeGraph`. -/
@[expose] def diameter (G : K4EdgeGraph) : ℕ :=
  max G.A (max G.B (max G.C (max G.a (max G.b G.c))))

/-- Definitional unfolding of `K4EdgeGraph.diameter`. -/
theorem diameter_def (G : K4EdgeGraph) :
    G.diameter = max G.A (max G.B (max G.C (max G.a (max G.b G.c)))) := rfl

/-- Every edge weight of a `K4EdgeGraph` is at most its diameter. -/
theorem edge_le_diameter (G : K4EdgeGraph) (i j : Fin 4) : G.edge i j ≤ G.diameter := by
  fin_cases i <;> fin_cases j <;> simp [diameter_def]

/-- Some pair of distinct vertices attains the diameter of a `K4EdgeGraph`. -/
theorem exists_edge_eq_diameter (G : K4EdgeGraph) :
    ∃ i j : Fin 4, i ≠ j ∧ G.edge i j = G.diameter := by
  rcases IntegerTetrahedron.eq_of_eq_max6 G.diameter_def with h | h | h | h | h | h
  · exact ⟨1, 2, by decide, h.symm⟩
  · exact ⟨0, 2, by decide, h.symm⟩
  · exact ⟨0, 1, by decide, h.symm⟩
  · exact ⟨0, 3, by decide, h.symm⟩
  · exact ⟨1, 3, by decide, h.symm⟩
  · exact ⟨2, 3, by decide, h.symm⟩

/-- Triple of opposite edge pairs `[(A, a), (B, b), (C, c)]` of a `K4EdgeGraph`. -/
@[expose] def pairTuple (G : K4EdgeGraph) : Fin 3 → ℕ × ℕ :=
  ![(G.A, G.a), (G.B, G.b), (G.C, G.c)]

/-- Definitional unfolding of `K4EdgeGraph.pairTuple`. -/
theorem pairTuple_def (G : K4EdgeGraph) :
    G.pairTuple = ![(G.A, G.a), (G.B, G.b), (G.C, G.c)] := rfl
/-- The `0`-th opposite edge pair is `(G.A, G.a)`. -/
@[simp, grind =] theorem pairTuple_zero (G : K4EdgeGraph) : G.pairTuple 0 = (G.A, G.a) := rfl
/-- The `1`-st opposite edge pair is `(G.B, G.b)`. -/
@[simp, grind =] theorem pairTuple_one (G : K4EdgeGraph) : G.pairTuple 1 = (G.B, G.b) := rfl
/-- The `2`-nd opposite edge pair is `(G.C, G.c)`. -/
@[simp, grind =] theorem pairTuple_two (G : K4EdgeGraph) : G.pairTuple 2 = (G.C, G.c) := rfl

/-- Left action of `Perm (Fin 4)` on `K4EdgeGraph` defined by `(σ • G).edge i j = G.edge (σ⁻¹ i)
(σ⁻¹ j)`. -/
@[expose] def permSmul (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) : K4EdgeGraph :=
  ⟨G.edge (σ⁻¹ 1) (σ⁻¹ 2), G.edge (σ⁻¹ 0) (σ⁻¹ 2), G.edge (σ⁻¹ 0) (σ⁻¹ 1),
    G.edge (σ⁻¹ 0) (σ⁻¹ 3), G.edge (σ⁻¹ 1) (σ⁻¹ 3), G.edge (σ⁻¹ 2) (σ⁻¹ 3),
    G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
    G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
    G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
    G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
    G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
    G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide))⟩

/-- Definitional unfolding of `K4EdgeGraph.permSmul`. -/
theorem permSmul_def (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    permSmul σ G =
      ⟨G.edge (σ⁻¹ 1) (σ⁻¹ 2), G.edge (σ⁻¹ 0) (σ⁻¹ 2), G.edge (σ⁻¹ 0) (σ⁻¹ 1),
        G.edge (σ⁻¹ 0) (σ⁻¹ 3), G.edge (σ⁻¹ 1) (σ⁻¹ 3), G.edge (σ⁻¹ 2) (σ⁻¹ 3),
        G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
        G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
        G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
        G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
        G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide)),
        G.edge_pos_of_ne (σ⁻¹.injective.ne (by decide))⟩ := rfl

private lemma permSmul_edge (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) (i j : Fin 4) :
    (permSmul σ G).edge i j = G.edge (σ⁻¹ i) (σ⁻¹ j) := by
  fin_cases i <;> fin_cases j <;> first | exact (G.edge_comm _ _).symm | simp [permSmul]

instance instMulActionPerm : MulAction (Equiv.Perm (Fin 4)) K4EdgeGraph where
  smul := permSmul
  one_smul G := K4EdgeGraph.ext rfl rfl rfl rfl rfl rfl
  mul_smul σ τ G := ext_edge fun i j ↦ by
    change (permSmul (σ * τ) G).edge i j = (permSmul σ (permSmul τ G)).edge i j
    simp [permSmul_edge, Equiv.Perm.mul_apply]

/-- Scalar multiplication on `K4EdgeGraph` acts on edges by precomposition with `σ⁻¹`. -/
@[simp, grind =] theorem smul_edge (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) (i j : Fin 4) :
    (σ • G).edge i j = G.edge (σ⁻¹ i) (σ⁻¹ j) := permSmul_edge σ G i j
/-- Label `A` of `σ • G` is `G.edge (σ⁻¹ 1) (σ⁻¹ 2)`. -/
@[simp, grind =] theorem smul_A (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).A = G.edge (σ⁻¹ 1) (σ⁻¹ 2) := rfl
/-- Label `B` of `σ • G` is `G.edge (σ⁻¹ 0) (σ⁻¹ 2)`. -/
@[simp, grind =] theorem smul_B (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).B = G.edge (σ⁻¹ 0) (σ⁻¹ 2) := rfl
/-- Label `C` of `σ • G` is `G.edge (σ⁻¹ 0) (σ⁻¹ 1)`. -/
@[simp, grind =] theorem smul_C (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).C = G.edge (σ⁻¹ 0) (σ⁻¹ 1) := rfl
/-- Label `a` of `σ • G` is `G.edge (σ⁻¹ 0) (σ⁻¹ 3)`. -/
@[simp, grind =] theorem smul_a (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).a = G.edge (σ⁻¹ 0) (σ⁻¹ 3) := rfl
/-- Label `b` of `σ • G` is `G.edge (σ⁻¹ 1) (σ⁻¹ 3)`. -/
@[simp, grind =] theorem smul_b (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).b = G.edge (σ⁻¹ 1) (σ⁻¹ 3) := rfl
/-- Label `c` of `σ • G` is `G.edge (σ⁻¹ 2) (σ⁻¹ 3)`. -/
@[simp, grind =] theorem smul_c (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).c = G.edge (σ⁻¹ 2) (σ⁻¹ 3) := rfl

/-- Perimeter is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =]
theorem smul_perimeter (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).perimeter = G.perimeter := by
  have hsum : ∀ H : K4EdgeGraph, 2 * H.perimeter = ∑ i : Fin 4, ∑ j : Fin 4, H.edge i j := by
    intro H; rw [perimeter_def]; simp [Fin.sum_univ_four]; omega
  have h2 : 2 * (σ • G).perimeter = 2 * G.perimeter := by
    rw [hsum (σ • G), hsum G]; simp_rw [smul_edge]
    rw [Fintype.sum_equiv σ⁻¹ _ (fun i ↦ ∑ j : Fin 4, G.edge i (σ⁻¹ j)) (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv σ⁻¹ _ (fun j ↦ G.edge i j) (fun _ ↦ rfl)
  omega

/-- Diameter is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =]
theorem smul_diameter (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).diameter = G.diameter := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, j, _, hij⟩ := (σ • G).exists_edge_eq_diameter
    rw [← hij, smul_edge]; exact G.edge_le_diameter (σ⁻¹ i) (σ⁻¹ j)
  · obtain ⟨i, j, _, hij⟩ := G.exists_edge_eq_diameter
    rw [← hij, show G.edge i j = (σ • G).edge (σ i) (σ j) by simp]
    exact (σ • G).edge_le_diameter (σ i) (σ j)

/-- Explicit action of the `3`-cycle `(0 1 2)` on `K4EdgeGraph`. -/
theorem cycle012_smul (G : K4EdgeGraph) : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) • G =
    ⟨G.C, G.A, G.B, G.c, G.a, G.b, G.hC, G.hA, G.hB, G.hc, G.ha, G.hb⟩ := by
  ext <;> simp [Equiv.Perm.inv_def, Equiv.swap_apply_def]
/-- Explicit action of the double transposition `(0 3)(1 2)` on `K4EdgeGraph`. -/
theorem swap03_swap12_smul (G : K4EdgeGraph) : (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2) • G =
    ⟨G.A, G.b, G.c, G.a, G.B, G.C, G.hA, G.hb, G.hc, G.ha, G.hB, G.hC⟩ := by
  ext <;> simp [Equiv.Perm.inv_def, Equiv.swap_apply_def]
/-- Explicit action of the `4`-cycle `(0 1 3 2)` on `K4EdgeGraph`. -/
theorem cycle0132_smul (G : K4EdgeGraph) :
    (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3 * Equiv.swap 2 3) • G =
      ⟨G.a, G.c, G.B, G.A, G.C, G.b, G.ha, G.hc, G.hB, G.hA, G.hC, G.hb⟩ := by
  ext <;> simp [Equiv.Perm.inv_def, Equiv.swap_apply_def]
/-- Explicit action of the transposition `(1 2)` on `K4EdgeGraph`. -/
theorem swap12_smul (G : K4EdgeGraph) : Equiv.swap (1 : Fin 4) 2 • G =
    ⟨G.A, G.C, G.B, G.a, G.c, G.b, G.hA, G.hC, G.hB, G.ha, G.hc, G.hb⟩ := by
  ext <;> simp [Equiv.Perm.inv_def, Equiv.swap_apply_def]

end K4EdgeGraph

/-- Forgetful map sending an integer tetrahedron to its underlying edge-labelled `K4EdgeGraph`. -/
@[expose] noncomputable def IntegerTetrahedron.toK4EdgeGraph (T : IntegerTetrahedron) :
    K4EdgeGraph :=
  ⟨T.side 1 2, T.side 0 2, T.side 0 1, T.side 0 3, T.side 1 3, T.side 2 3,
    T.side_pos (by decide), T.side_pos (by decide), T.side_pos (by decide),
    T.side_pos (by decide), T.side_pos (by decide), T.side_pos (by decide)⟩

/-- Definitional unfolding of `IntegerTetrahedron.toK4EdgeGraph`. -/
theorem IntegerTetrahedron.toK4EdgeGraph_def (T : IntegerTetrahedron) : T.toK4EdgeGraph =
    ⟨T.side 1 2, T.side 0 2, T.side 0 1, T.side 0 3, T.side 1 3, T.side 2 3,
      T.side_pos (by decide), T.side_pos (by decide), T.side_pos (by decide),
      T.side_pos (by decide), T.side_pos (by decide), T.side_pos (by decide)⟩ := rfl

/-- Edge weights of `T.toK4EdgeGraph` equal the corresponding side lengths of `T`. -/
@[simp, grind =]
theorem IntegerTetrahedron.toK4EdgeGraph_edge (T : IntegerTetrahedron) (i j : Fin 4) :
    T.toK4EdgeGraph.edge i j = T.side i j := by
  fin_cases i <;> fin_cases j <;> dsimp [toK4EdgeGraph] <;> first | rfl | exact T.side_comm _ _

/-- The perimeter of `T.toK4EdgeGraph` equals `T.perimeter`. -/
@[simp, grind =]
theorem IntegerTetrahedron.toK4EdgeGraph_perimeter (T : IntegerTetrahedron) :
    T.toK4EdgeGraph.perimeter = T.perimeter := rfl

/-- The diameter of `T.toK4EdgeGraph` equals `T.diameter`. -/
@[simp, grind =]
theorem IntegerTetrahedron.toK4EdgeGraph_diameter (T : IntegerTetrahedron) :
    T.toK4EdgeGraph.diameter = T.diameter := rfl

/-- Two integer tetrahedra whose edge graphs differ by `σ` are related by an affine isometry. -/
theorem exists_affineIsometryEquiv_of_toK4EdgeGraph_eq {T₁ T₂ : IntegerTetrahedron}
    {σ : Equiv.Perm (Fin 4)} (h : σ • T₁.toK4EdgeGraph = T₂.toK4EdgeGraph) :
    ∃ f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ i : Fin 4, f (T₁.simplex.points i) = T₂.simplex.points (σ i) := by
  apply EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
    T₁.simplex.points (fun i ↦ T₂.simplex.points (σ i))
  intro i j
  have hedge : T₁.side i j = T₂.side (σ i) (σ j) := by
    have h1 := congrArg (fun G : K4EdgeGraph ↦ G.edge (σ i) (σ j)) h
    simpa [K4EdgeGraph.smul_edge] using h1
  simpa only [IntegerTetrahedron.cast_side_eq_dist] using congrArg (Nat.cast : ℕ → ℝ) hedge

section TypeDIsomorphism

private def cubeTetVert : Fin 4 → (Fin 3 → ℤ)
  | 0 => ![1, -1, -1]
  | 1 => ![-1, 1, -1]
  | 2 => ![-1, -1, 1]
  | 3 => ![1, 1, 1]

private def signedPermActVec (a : SignedPerm 3) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun j ↦ (if a.sign (a.perm⁻¹ j) then (-1 : ℤ) else 1) * v (a.perm⁻¹ j)

private lemma signedPermActVec_mul (a b : SignedPerm 3) (v : Fin 3 → ℤ) :
    signedPermActVec (a * b) v = signedPermActVec a (signedPermActVec b v) := by
  ext j
  simp only [signedPermActVec, SignedPerm.mul_perm, Equiv.Perm.mul_apply, mul_inv_rev,
    SignedPerm.mul_sign]
  cases ha : a.sign (a.perm⁻¹ j) <;>
    cases hb : b.sign (b.perm⁻¹ (a.perm⁻¹ j)) <;> simp_all

private lemma signedPermActVec_one (v : Fin 3 → ℤ) :
    signedPermActVec (1 : SignedPerm 3) v = v := by ext j; simp [signedPermActVec]

private lemma cubeTetVert_injective : Function.Injective cubeTetVert := by
  intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp [cubeTetVert] at h ⊢

private lemma signedPermActVec_cubeTetVert (a : SignedPerm 3)
    (ha : a ∈ SignedPerm.typeDSubgroup 3) (i : Fin 4) :
    ∃ k : Fin 4, signedPermActVec a (cubeTetVert i) = cubeTetVert k := by
  have hprod : ∏ j : Fin 3, signedPermActVec a (cubeTetVert i) j = 1 := by
    have hsp : (SignedPerm.signProdHom 3 a : ℤ) = 1 := by
      rw [SignedPerm.typeDSubgroup_def, MonoidHom.mem_ker] at ha; rw [ha]; rfl
    have hperm : (∏ j : Fin 3, if a.sign (a.perm⁻¹ j) then (-1 : ℤ) else 1) =
        (SignedPerm.signProdHom 3 a : ℤ) := by
      rw [SignedPerm.signProdHom_def, Units.coe_prod]
      simp only [apply_ite Units.val, Units.val_neg, Units.val_one]
      refine Fintype.prod_equiv a.perm⁻¹ _ (fun k ↦ if a.IsNegative k then (-1 : ℤ) else 1)
        fun j ↦ ?_
      by_cases hs : a.sign (a.perm⁻¹ j) = true <;> simp [SignedPerm.isNegative_iff]
    have hv : ∏ j : Fin 3, cubeTetVert i (a.perm⁻¹ j) = 1 :=
      (Fintype.prod_equiv a.perm⁻¹ _ (cubeTetVert i) (fun _ ↦ rfl)).symm ▸
        (by fin_cases i <;> decide : ∏ j : Fin 3, cubeTetVert i j = 1)
    calc ∏ j : Fin 3, signedPermActVec a (cubeTetVert i) j
        = (∏ j : Fin 3, if a.sign (a.perm⁻¹ j) then (-1 : ℤ) else 1) *
            (∏ j : Fin 3, cubeTetVert i (a.perm⁻¹ j)) := Finset.prod_mul_distrib
      _ = 1 := by rw [hperm, hv, hsp, mul_one]
  have hpm : ∀ j : Fin 3, signedPermActVec a (cubeTetVert i) j = 1 ∨
      signedPermActVec a (cubeTetVert i) j = -1 := fun j ↦ by
    have hvi : cubeTetVert i (a.perm.symm j) = 1 ∨ cubeTetVert i (a.perm.symm j) = -1 := by
      generalize a.perm.symm j = k; fin_cases i <;> fin_cases k <;> decide
    dsimp only [signedPermActVec, Equiv.Perm.inv_def]
    cases a.sign (a.perm.symm j) <;> rcases hvi with h | h <;> simp [h]
  rw [Fin.prod_univ_three] at hprod
  rcases hpm 0 with h0 | h0 <;> rcases hpm 1 with h1 | h1 <;> rcases hpm 2 with h2 | h2 <;>
    try (exfalso; rw [h0, h1, h2] at hprod; omega)
  · exact ⟨3, by ext j; fin_cases j <;> [exact h0; exact h1; exact h2]⟩
  · exact ⟨0, by ext j; fin_cases j <;> [exact h0; exact h1; exact h2]⟩
  · exact ⟨1, by ext j; fin_cases j <;> [exact h0; exact h1; exact h2]⟩
  · exact ⟨2, by ext j; fin_cases j <;> [exact h0; exact h1; exact h2]⟩

private noncomputable def typeDToPermFourFun (a : SignedPerm.typeDSubgroup 3) :
    Equiv.Perm (Fin 4) := by
  classical
  let f : Fin 4 → Fin 4 := fun i ↦ Classical.choose (signedPermActVec_cubeTetVert a.1 a.2 i)
  have hf_spec : ∀ i : Fin 4, signedPermActVec a.1 (cubeTetVert i) = cubeTetVert (f i) :=
    fun i ↦ Classical.choose_spec (signedPermActVec_cubeTetVert a.1 a.2 i)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦
    cubeTetVert_injective (by
      have hi1 := congrArg (signedPermActVec a.1⁻¹)
        ((hf_spec i₁).trans ((congrArg cubeTetVert h).trans (hf_spec i₂).symm))
      rw [← signedPermActVec_mul, ← signedPermActVec_mul, inv_mul_cancel,
        signedPermActVec_one, signedPermActVec_one] at hi1; exact hi1))

private lemma typeDToPermFourFun_spec (a : SignedPerm.typeDSubgroup 3) (i : Fin 4) :
    signedPermActVec a.1 (cubeTetVert i) = cubeTetVert (typeDToPermFourFun a i) := by
  classical
  exact Classical.choose_spec (signedPermActVec_cubeTetVert a.1 a.2 i)

/-- Group isomorphism between the Coxeter group of type `D₃` (`SignedPerm.typeDSubgroup 3`) and
`Equiv.Perm (Fin 4)`, induced by the action on the regular cube-inscribed tetrahedron. -/
noncomputable def typeDSubgroupThreeEquivPermFour :
    SignedPerm.typeDSubgroup 3 ≃* Equiv.Perm (Fin 4) := by
  let φ : SignedPerm.typeDSubgroup 3 →* Equiv.Perm (Fin 4) :=
    { toFun := typeDToPermFourFun
      map_one' := Equiv.Perm.ext fun i ↦ cubeTetVert_injective
        (by rw [← typeDToPermFourFun_spec 1 i]; exact signedPermActVec_one (cubeTetVert i))
      map_mul' := fun a b ↦ Equiv.Perm.ext fun i ↦ cubeTetVert_injective (by
        rw [Equiv.Perm.mul_apply, ← typeDToPermFourFun_spec a (typeDToPermFourFun b i),
          ← typeDToPermFourFun_spec b i, ← typeDToPermFourFun_spec (a * b) i]
        exact signedPermActVec_mul a.1 b.1 (cubeTetVert i)) }
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have hab' : typeDToPermFourFun a = typeDToPermFourFun b := hab
    let c := a.1⁻¹ * b.1
    have hfix : ∀ i : Fin 4, signedPermActVec c (cubeTetVert i) = cubeTetVert i := fun i ↦ by
      have heq : signedPermActVec a.1 (cubeTetVert i) = signedPermActVec b.1 (cubeTetVert i) := by
        rw [typeDToPermFourFun_spec a i, typeDToPermFourFun_spec b i, hab']
      dsimp [c]
      rw [signedPermActVec_mul, ← heq, ← signedPermActVec_mul, inv_mul_cancel, signedPermActVec_one]
    have hsign : ∀ j : Fin 3, c.sign (c.perm⁻¹ j) = false := fun j ↦ by
      have h3 := congrArg (fun v : Fin 3 → ℤ ↦ v j) (hfix 3)
      have h31 : cubeTetVert 3 (c.perm⁻¹ j) = 1 := by generalize c.perm⁻¹ j = r; fin_cases r <;> rfl
      have h3j : cubeTetVert 3 j = 1 := by fin_cases j <;> rfl
      change (if c.sign (c.perm⁻¹ j) then (-1 : ℤ) else 1) * cubeTetVert 3 (c.perm⁻¹ j) =
        cubeTetVert 3 j at h3
      rw [h31, mul_one, h3j] at h3
      cases hs : c.sign (c.perm⁻¹ j)
      · rfl
      · exfalso; have h3' : c.sign (c.perm⁻¹ j) = false := by simpa using h3
        rw [hs] at h3'; cases h3'
    have hperm : ∀ k : Fin 3, c.perm⁻¹ k = k := fun k ↦ by
      have hk := congrArg (fun v : Fin 3 → ℤ ↦ v k) (hfix k.castSucc)
      change (if c.sign (c.perm⁻¹ k) then (-1 : ℤ) else 1) *
          cubeTetVert k.castSucc (c.perm⁻¹ k) = cubeTetVert k.castSucc k at hk
      rw [hsign k] at hk; simp only [Bool.false_eq_true, ite_false, one_mul] at hk
      generalize hm : c.perm⁻¹ k = m at hk ⊢
      fin_cases k <;> fin_cases m <;> simp [cubeTetVert] at hk ⊢
    have hc1 : a⁻¹ * b = 1 := by
      apply Subtype.ext; apply SignedPerm.eq_one_of_forall_signedVal; intro k
      have hsk : c.sign k = false := by simpa [hperm k] using hsign k
      have hpk : c.perm k = k := by simpa using (congrArg c.perm (hperm k)).symm
      change (if c.sign k then (-1 : ℤ) else 1) * ((c.perm k : ℕ) + 1 : ℤ) = (k : ℕ) + 1
      rw [hpk, hsk]; simp
    simpa [mul_assoc] using (congrArg (a * ·) hc1).symm
  have hcard : Fintype.card (SignedPerm.typeDSubgroup 3) = Fintype.card (Equiv.Perm (Fin 4)) := by
    rw [SignedPerm.card_typeDSubgroup (by decide), Fintype.card_perm, Fintype.card_fin]; decide
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)

private lemma K4EdgeGraph_pair_of_cube (G : K4EdgeGraph) (j : Fin 3) :
    ∀ u₁ u₂ v₁ v₂ : Fin 4, u₁ ≠ u₂ → v₁ ≠ v₂ →
      cubeTetVert u₁ j = -1 → cubeTetVert u₂ j = -1 →
      cubeTetVert v₁ j = 1 → cubeTetVert v₂ j = 1 →
      (G.edge u₁ u₂, G.edge v₁ v₂) = G.pairTuple j := by
  intro u₁ u₂ v₁ v₂ hu hv hu₁ hu₂ hv₁ hv₂
  fin_cases j <;> fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;>
    simp [cubeTetVert] at hu hv hu₁ hu₂ hv₁ hv₂ <;> rfl

/-- Under `typeDSubgroupThreeEquivPermFour`, a type-`D₃` signed permutation acts on `G.pairTuple`
by permuting the three opposite-edge pairs and swapping those whose sign bit is set. -/
theorem typeDSubgroupThreeEquivPermFour_smul_pairTuple
    (τ : SignedPerm.typeDSubgroup 3) (G : K4EdgeGraph) (j : Fin 3) :
    ((typeDSubgroupThreeEquivPermFour τ) • G).pairTuple j =
      if (τ.1⁻¹).sign j then (G.pairTuple ((τ.1⁻¹).perm j)).swap
      else G.pairTuple ((τ.1⁻¹).perm j) := by
  let σ : Equiv.Perm (Fin 4) := typeDSubgroupThreeEquivPermFour τ
  let k : Fin 3 := (τ.1⁻¹).perm j
  have hsign_def : (τ.1⁻¹).sign j = τ.1.sign k := rfl
  have hcube_inv : ∀ i : Fin 4, cubeTetVert (σ⁻¹ i) k =
      (if τ.1.sign k then (-1 : ℤ) else 1) * cubeTetVert i j := fun i ↦ by
    have hspec := typeDToPermFourFun_spec τ (σ⁻¹ i)
    rw [show typeDToPermFourFun τ (σ⁻¹ i) = σ (σ.symm i) from rfl, σ.apply_symm_apply] at hspec
    have hj := congrArg (fun v : Fin 3 → ℤ ↦ v j) hspec
    change (if τ.1.sign k then (-1 : ℤ) else 1) * cubeTetVert (σ⁻¹ i) k = cubeTetVert i j at hj
    cases hs : τ.1.sign k <;> simp [hs] at hj ⊢ <;> omega
  obtain ⟨u₁, u₂, v₁, v₂, hu, hv, hu₁, hu₂, hv₁, hv₂⟩ :
      ∃ u₁ u₂ v₁ v₂ : Fin 4, u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ cubeTetVert u₁ j = -1 ∧
        cubeTetVert u₂ j = -1 ∧ cubeTetVert v₁ j = 1 ∧ cubeTetVert v₂ j = 1 := by
    fin_cases j <;> first | exact ⟨1, 2, 0, 3, by decide, by decide, rfl, rfl, rfl, rfl⟩ |
      exact ⟨0, 2, 1, 3, by decide, by decide, rfl, rfl, rfl, rfl⟩ |
      exact ⟨0, 1, 2, 3, by decide, by decide, rfl, rfl, rfl, rfl⟩
  rw [← K4EdgeGraph_pair_of_cube (σ • G) j u₁ u₂ v₁ v₂ hu hv hu₁ hu₂ hv₁ hv₂,
    K4EdgeGraph.smul_edge, K4EdgeGraph.smul_edge, hsign_def]
  have hu₁' := hcube_inv u₁; have hu₂' := hcube_inv u₂
  have hv₁' := hcube_inv v₁; have hv₂' := hcube_inv v₂
  rw [hu₁] at hu₁'; rw [hu₂] at hu₂'; rw [hv₁] at hv₁'; rw [hv₂] at hv₂'
  cases hs : τ.1.sign k
  · simp only [hs, Bool.false_eq_true, ite_false, one_mul] at hu₁' hu₂' hv₁' hv₂' ⊢
    exact K4EdgeGraph_pair_of_cube G k (σ⁻¹ u₁) (σ⁻¹ u₂) (σ⁻¹ v₁) (σ⁻¹ v₂)
      (σ⁻¹.injective.ne hu) (σ⁻¹.injective.ne hv) hu₁' hu₂' hv₁' hv₂'
  · simp only [hs, ite_true, mul_neg, mul_one, neg_neg] at hu₁' hu₂' hv₁' hv₂' ⊢
    rw [← K4EdgeGraph_pair_of_cube G k (σ⁻¹ v₁) (σ⁻¹ v₂) (σ⁻¹ u₁) (σ⁻¹ u₂)
      (σ⁻¹.injective.ne hv) (σ⁻¹.injective.ne hu) hv₁' hv₂' hu₁' hu₂']; rfl

end TypeDIsomorphism

/-! ### 3. Full and proper congruence classes of integer tetrahedra -/

/-- Congruence of integer tetrahedra up to arbitrary affine isometries of `ℝ³` and vertex
permutations. -/
@[expose] def TetCongruent (T₁ T₂ : IntegerTetrahedron) : Prop :=
  ∃ (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) (σ : Equiv.Perm (Fin 4)),
    ∀ i : Fin 4, f (T₁.simplex.points i) = T₂.simplex.points (σ i)

/-- Definitional unfolding of `TetCongruent`. -/
theorem tetCongruent_def (T₁ T₂ : IntegerTetrahedron) :
    TetCongruent T₁ T₂ =
      (∃ (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
        (σ : Equiv.Perm (Fin 4)),
        ∀ i : Fin 4, f (T₁.simplex.points i) = T₂.simplex.points (σ i)) := rfl

/-- Two integer tetrahedra are congruent iff their `K4EdgeGraph`s lie in the same `Perm (Fin 4)`
orbit. -/
theorem tetCongruent_iff_exists_perm_smul_eq (T₁ T₂ : IntegerTetrahedron) :
    TetCongruent T₁ T₂ ↔ ∃ σ : Equiv.Perm (Fin 4), σ • T₁.toK4EdgeGraph = T₂.toK4EdgeGraph := by
  constructor
  · rintro ⟨f, σ, hf⟩
    refine ⟨σ, K4EdgeGraph.ext_edge fun i j ↦ Nat.cast_injective (R := ℝ) ?_⟩
    rw [K4EdgeGraph.smul_edge, IntegerTetrahedron.toK4EdgeGraph_edge,
      IntegerTetrahedron.toK4EdgeGraph_edge, T₁.cast_side_eq_dist, T₂.cast_side_eq_dist,
      ← f.dist_map (T₁.simplex.points (σ⁻¹ i)) (T₁.simplex.points (σ⁻¹ j)),
      hf (σ⁻¹ i), hf (σ⁻¹ j)]; simp
  · rintro ⟨σ, hσ⟩
    obtain ⟨f, hf⟩ := exists_affineIsometryEquiv_of_toK4EdgeGraph_eq hσ; exact ⟨f, σ, hf⟩

/-- `TetCongruent` is an equivalence relation on `IntegerTetrahedron`. -/
theorem tetCongruent_equivalence : Equivalence TetCongruent where
  refl T := ⟨AffineIsometryEquiv.refl ℝ _, 1, fun _ ↦ rfl⟩
  symm := by rintro T₁ T₂ ⟨f, σ, hf⟩; refine ⟨f.symm, σ⁻¹, fun i ↦ ?_⟩
             rw [f.symm_apply_eq, hf (σ⁻¹ i)]; simp
  trans := by
    rintro T₁ T₂ T₃ ⟨f₁, σ₁, hf₁⟩ ⟨f₂, σ₂, hf₂⟩; refine ⟨f₁.trans f₂, σ₂ * σ₁, fun i ↦ ?_⟩
    change f₂ (f₁ (T₁.simplex.points i)) = T₃.simplex.points (σ₂ (σ₁ i))
    rw [hf₁ i, hf₂ (σ₁ i)]

/-- Setoid of full Euclidean congruence on `IntegerTetrahedron`. -/
@[expose] def tetCongruentSetoid : Setoid IntegerTetrahedron :=
  ⟨TetCongruent, tetCongruent_equivalence⟩

/-- Congruence classes of integer tetrahedra (up to rotations, translations, and reflections). -/
abbrev TetClass : Type := Quotient tetCongruentSetoid

/-- Congruent integer tetrahedra have equal perimeters. -/
theorem TetCongruent.perimeter_eq {T₁ T₂ : IntegerTetrahedron} (h : TetCongruent T₁ T₂) :
    T₁.perimeter = T₂.perimeter := by
  obtain ⟨σ, hσ⟩ := (tetCongruent_iff_exists_perm_smul_eq T₁ T₂).mp h
  rw [← T₁.toK4EdgeGraph_perimeter, ← T₂.toK4EdgeGraph_perimeter, ← hσ, K4EdgeGraph.smul_perimeter]

/-- Congruent integer tetrahedra have equal diameters. -/
theorem TetCongruent.diameter_eq {T₁ T₂ : IntegerTetrahedron} (h : TetCongruent T₁ T₂) :
    T₁.diameter = T₂.diameter := by
  obtain ⟨σ, hσ⟩ := (tetCongruent_iff_exists_perm_smul_eq T₁ T₂).mp h
  rw [← T₁.toK4EdgeGraph_diameter, ← T₂.toK4EdgeGraph_diameter, ← hσ, K4EdgeGraph.smul_diameter]

/-- Well-defined perimeter of a full congruence class of integer tetrahedra. -/
@[expose] noncomputable def TetClass.perimeter (C : TetClass) : ℕ :=
  Quotient.liftOn C IntegerTetrahedron.perimeter (fun _ _ h ↦ h.perimeter_eq)

/-- Definitional unfolding of `TetClass.perimeter`. -/
theorem TetClass.perimeter_def (C : TetClass) :
    C.perimeter = Quotient.liftOn C IntegerTetrahedron.perimeter (fun _ _ h ↦ h.perimeter_eq) :=
  rfl

/-- Perimeter of the congruence class of `T` equals `T.perimeter`. -/
@[simp, grind =]
theorem TetClass.perimeter_mk (T : IntegerTetrahedron) :
    TetClass.perimeter (Quotient.mk tetCongruentSetoid T) = T.perimeter := rfl

/-- Well-defined diameter of a full congruence class of integer tetrahedra. -/
@[expose] noncomputable def TetClass.diameter (C : TetClass) : ℕ :=
  Quotient.liftOn C IntegerTetrahedron.diameter (fun _ _ h ↦ h.diameter_eq)

/-- Definitional unfolding of `TetClass.diameter`. -/
theorem TetClass.diameter_def (C : TetClass) :
    C.diameter = Quotient.liftOn C IntegerTetrahedron.diameter (fun _ _ h ↦ h.diameter_eq) := rfl

/-- Diameter of the congruence class of `T` equals `T.diameter`. -/
@[simp, grind =]
theorem TetClass.diameter_mk (T : IntegerTetrahedron) :
    TetClass.diameter (Quotient.mk tetCongruentSetoid T) = T.diameter := rfl

/-- Full congruence classes of integer tetrahedra of perimeter `n`. -/
abbrev TetClassPerimeter (n : ℕ) : Type := { C : TetClass // C.perimeter = n }
/-- Full congruence classes of integer tetrahedra of diameter `d`. -/
abbrev TetClassDiameter (d : ℕ) : Type := { C : TetClass // C.diameter = d }
/-- Full congruence classes of integer tetrahedra of perimeter `n` and diameter `d`. -/
abbrev TetClassPerimDiam (n d : ℕ) : Type := { C : TetClass // C.perimeter = n ∧ C.diameter = d }

/-- Proper (orientation-preserving) congruence of integer tetrahedra modulo determinant-`1` affine
isometries of `ℝ³` and vertex permutations. -/
@[expose] def TetProperCongruent (T₁ T₂ : IntegerTetrahedron) : Prop :=
  ∃ (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) (σ : Equiv.Perm (Fin 4)),
    LinearMap.det f.linearIsometryEquiv.toLinearMap = 1 ∧
      ∀ i : Fin 4, f (T₁.simplex.points i) = T₂.simplex.points (σ i)

/-- Definitional unfolding of `TetProperCongruent`. -/
theorem tetProperCongruent_def (T₁ T₂ : IntegerTetrahedron) :
    TetProperCongruent T₁ T₂ =
      (∃ (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
        (σ : Equiv.Perm (Fin 4)),
        LinearMap.det f.linearIsometryEquiv.toLinearMap = 1 ∧
          ∀ i : Fin 4, f (T₁.simplex.points i) = T₂.simplex.points (σ i)) := rfl

/-- Every proper congruence is a full congruence. -/
theorem TetProperCongruent.toTetCongruent {T₁ T₂ : IntegerTetrahedron}
    (h : TetProperCongruent T₁ T₂) : TetCongruent T₁ T₂ :=
  let ⟨f, σ, _, hf⟩ := h; ⟨f, σ, hf⟩

/-- `TetProperCongruent` is an equivalence relation on `IntegerTetrahedron`. -/
theorem tetProperCongruent_equivalence : Equivalence TetProperCongruent where
  refl T := ⟨AffineIsometryEquiv.refl ℝ _, 1,
    by change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1; simp,
    fun _ ↦ rfl⟩
  symm := by
    rintro T₁ T₂ ⟨f, σ, hdet, hf⟩
    have hinv : f.symm.linearIsometryEquiv.toLinearMap ∘ₗ f.linearIsometryEquiv.toLinearMap =
        LinearMap.id := LinearMap.ext fun x ↦ f.linear.symm_apply_apply x
    have hmul := congrArg LinearMap.det hinv
    rw [LinearMap.det_comp, LinearMap.det_id, hdet, mul_one] at hmul
    refine ⟨f.symm, σ⁻¹, hmul, fun i ↦ ?_⟩
    rw [f.symm_apply_eq, hf (σ⁻¹ i), Equiv.Perm.inv_def, σ.apply_symm_apply]
  trans := by
    rintro T₁ T₂ T₃ ⟨f₁, σ₁, hdet₁, hf₁⟩ ⟨f₂, σ₂, hdet₂, hf₂⟩
    have hcomp : (f₁.trans f₂).linearIsometryEquiv.toLinearMap =
        f₂.linearIsometryEquiv.toLinearMap ∘ₗ f₁.linearIsometryEquiv.toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    refine ⟨f₁.trans f₂, σ₂ * σ₁, by rw [hcomp, LinearMap.det_comp, hdet₂, hdet₁, mul_one],
      fun i ↦ ?_⟩
    change f₂ (f₁ (T₁.simplex.points i)) = T₃.simplex.points (σ₂ (σ₁ i))
    rw [hf₁ i, hf₂ (σ₁ i)]

/-- Setoid of proper (orientation-preserving) congruence on `IntegerTetrahedron`. -/
@[expose] def tetProperCongruentSetoid : Setoid IntegerTetrahedron :=
  ⟨TetProperCongruent, tetProperCongruent_equivalence⟩

/-- Proper congruence classes of integer tetrahedra (up to rotations and translations). -/
abbrev TetProperClass : Type := Quotient tetProperCongruentSetoid

/-- Well-defined perimeter of a proper congruence class of integer tetrahedra. -/
@[expose] noncomputable def TetProperClass.perimeter (C : TetProperClass) : ℕ :=
  Quotient.liftOn C IntegerTetrahedron.perimeter (fun _ _ h ↦ h.toTetCongruent.perimeter_eq)

/-- Definitional unfolding of `TetProperClass.perimeter`. -/
theorem TetProperClass.perimeter_def (C : TetProperClass) :
    C.perimeter = Quotient.liftOn C IntegerTetrahedron.perimeter
      (fun _ _ h ↦ h.toTetCongruent.perimeter_eq) := rfl

/-- Perimeter of the proper congruence class of `T` equals `T.perimeter`. -/
@[simp, grind =]
theorem TetProperClass.perimeter_mk (T : IntegerTetrahedron) :
    TetProperClass.perimeter (Quotient.mk tetProperCongruentSetoid T) = T.perimeter := rfl

/-- Well-defined diameter of a proper congruence class of integer tetrahedra. -/
@[expose] noncomputable def TetProperClass.diameter (C : TetProperClass) : ℕ :=
  Quotient.liftOn C IntegerTetrahedron.diameter (fun _ _ h ↦ h.toTetCongruent.diameter_eq)

/-- Definitional unfolding of `TetProperClass.diameter`. -/
theorem TetProperClass.diameter_def (C : TetProperClass) :
    C.diameter = Quotient.liftOn C IntegerTetrahedron.diameter
      (fun _ _ h ↦ h.toTetCongruent.diameter_eq) := rfl

/-- Diameter of the proper congruence class of `T` equals `T.diameter`. -/
@[simp, grind =]
theorem TetProperClass.diameter_mk (T : IntegerTetrahedron) :
    TetProperClass.diameter (Quotient.mk tetProperCongruentSetoid T) = T.diameter := rfl

/-- Proper congruence classes of integer tetrahedra of perimeter `n`. -/
abbrev TetProperClassPerimeter (n : ℕ) : Type := { C : TetProperClass // C.perimeter = n }
/-- Proper congruence classes of integer tetrahedra of diameter `d`. -/
abbrev TetProperClassDiameter (d : ℕ) : Type := { C : TetProperClass // C.diameter = d }
/-- Proper congruence classes of integer tetrahedra of perimeter `n` and diameter `d`. -/
abbrev TetProperClassPerimDiam (n d : ℕ) : Type :=
  { C : TetProperClass // C.perimeter = n ∧ C.diameter = d }

end Papers.arxiv_2112_00899
