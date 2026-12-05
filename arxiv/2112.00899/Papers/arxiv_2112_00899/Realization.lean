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

public import Papers.arxiv_2112_00899.K4Graphs
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import PaperLib.Geometry.Metric.MengerEmbedding.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.Geometry.Metric.MengerEmbedding.Embedding
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Realization Conditions, Cayley–Menger Criterion, and Orbit Bijections

Realization theory and orbit bijections from East–Hendriksen–Park, *"On the enumeration of
integer tetrahedra"* (`arXiv:2112.00899`), under standard Lean axioms: predicates `CondT1`,
`CondT1'`, `CondT2`–`CondT6`, `CondT6Int`, `CondT2_T6`, finite spaces `Tn`, `Td`, `Tnd`,
folding coordinates and circle-gap equivalence (`condT6_iff_circle_gap`), Cayley–Menger criterion
(`exists_pos_orient_integerTetrahedron_of_T2_T3_T6`,
`exists_integerTetrahedron_iff_abstractCayleyMenger`), orbit bijections `tetClassPerimeterEquiv`..
`tetProperClassPerimDiamEquiv` (Proposition , Remark ), and
witness graphs (`triRectGraph`, `triRectTet`, `rotSymGraph`, `nonTriangleGraph`,
`nonFoldableGraph`).

## Main declarations

- `CondT1`, `CondT1'`, `CondT2`, `CondT3`, `CondT4`, `CondT5`, `CondT6`, `CondT6Int`, `CondT2_T6`
- `Tn`, `Td`, `Tnd`, `cayleyMengerMatrix6`, `cayleyMengerDet6`
- `exists_pos_orient_integerTetrahedron_of_T2_T3_T6`,
  `T2_T3_T6_iff_T2_and_cayleyMengerDet6_pos`, `exists_integerTetrahedron_iff_T2_T6`,
  `T2_T3_T6_iff_T2_T3_T4_T5_T6`, `exists_integerTetrahedron_iff_abstractCayleyMenger`
- `tetClassPerimeterEquiv`, `tetProperClassPerimeterEquiv`, `tetClassDiameterEquiv`,
  `tetProperClassDiameterEquiv`, `tetClassPerimDiamEquiv`, `tetProperClassPerimDiamEquiv`
- `triRectGraph`, `triRectTet`, `rotSymGraph`, `nonTriangleGraph`, `nonFoldableGraph`

## Source correspondence

- Section  and Figure : `triRectTet`, `rotSymGraph`.
- Section :
  - Proposition  and Section  orbit identification:
    `CondT1`, `CondT2`–`CondT6`, `Tn`, `exists_pos_orient_integerTetrahedron_of_T2_T3_T6`,
    `exists_integerTetrahedron_iff_T2_T6`, `tetClassPerimeterEquiv`,
    `tetProperClassPerimeterEquiv`.
  - Figures , , :
    `triRectGraph`, `rotSymGraph`, `nonTriangleGraph`, `nonFoldableGraph`.
  - Remark after Proposition :
    `T2_T3_T6_iff_T2_T3_T4_T5_T6`, `T2_T3_T6_iff_T2_and_cayleyMengerDet6_pos`,
    `cayleyMengerDet6_eq_abstractCayleyMengerDet`,
    `exists_integerTetrahedron_iff_abstractCayleyMenger`.
  - Remark :
    `CondT1'`, `Td`, `Tnd`, `tetClassDiameterEquiv`, `tetProperClassDiameterEquiv`,
    `tetClassPerimDiamEquiv`, `tetProperClassPerimDiamEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00899

open PaperLib
open scoped RealInnerProductSpace

/-! ### 4. Realization conditions, folding construction, and Cayley–Menger criterion -/

/-- Perimeter condition `(T1)`: `A + B + C + a + b + c = n`. -/
@[expose] def CondT1 (n : ℕ) (G : K4EdgeGraph) : Prop := G.perimeter = n
/-- Diameter condition `(T1')`: `max {A, B, C, a, b, c} = d`. -/
@[expose] def CondT1' (d : ℕ) (G : K4EdgeGraph) : Prop := G.diameter = d
/-- Triangle condition `(T2)` on face `(A, B, C)`. -/
@[expose] def CondT2 (G : K4EdgeGraph) : Prop := G.A + G.B + G.C > 2 * max G.A (max G.B G.C)
/-- Triangle condition `(T3)` on face `(A, b, c)`. -/
@[expose] def CondT3 (G : K4EdgeGraph) : Prop := G.A + G.b + G.c > 2 * max G.A (max G.b G.c)
/-- Triangle condition `(T4)` on face `(a, B, c)`. -/
@[expose] def CondT4 (G : K4EdgeGraph) : Prop := G.a + G.B + G.c > 2 * max G.a (max G.B G.c)
/-- Triangle condition `(T5)` on face `(a, b, C)`. -/
@[expose] def CondT5 (G : K4EdgeGraph) : Prop := G.a + G.b + G.C > 2 * max G.a (max G.b G.C)

theorem condT1_def (n : ℕ) (G : K4EdgeGraph) : CondT1 n G = (G.perimeter = n) := rfl
theorem condT1'_def (d : ℕ) (G : K4EdgeGraph) : CondT1' d G = (G.diameter = d) := rfl
theorem condT2_def (G : K4EdgeGraph) :
    CondT2 G = (G.A + G.B + G.C > 2 * max G.A (max G.B G.C)) := rfl
theorem condT3_def (G : K4EdgeGraph) :
    CondT3 G = (G.A + G.b + G.c > 2 * max G.A (max G.b G.c)) := rfl
theorem condT4_def (G : K4EdgeGraph) :
    CondT4 G = (G.a + G.B + G.c > 2 * max G.a (max G.B G.c)) := rfl
theorem condT5_def (G : K4EdgeGraph) :
    CondT5 G = (G.a + G.b + G.C > 2 * max G.a (max G.b G.C)) := rfl

instance instDecidableCondT1 (n : ℕ) (G : K4EdgeGraph) : Decidable (CondT1 n G) := Nat.decEq _ _
instance instDecidableCondT1' (d : ℕ) (G : K4EdgeGraph) : Decidable (CondT1' d G) := Nat.decEq _ _
instance instDecidableCondT2 (G : K4EdgeGraph) : Decidable (CondT2 G) := Nat.decLt _ _
instance instDecidableCondT3 (G : K4EdgeGraph) : Decidable (CondT3 G) := Nat.decLt _ _
instance instDecidableCondT4 (G : K4EdgeGraph) : Decidable (CondT4 G) := Nat.decLt _ _
instance instDecidableCondT5 (G : K4EdgeGraph) : Decidable (CondT5 G) := Nat.decLt _ _

/-- Folding coordinate `x₁ = (A² + B² - C²) / (2A)` of the `(A, B, C)` triangle. -/
@[expose] noncomputable def foldX1 (G : K4EdgeGraph) : ℝ :=
  ((G.A : ℝ) ^ 2 + (G.B : ℝ) ^ 2 - (G.C : ℝ) ^ 2) / (2 * (G.A : ℝ))
/-- Folding coordinate `x₂ = (A² + c² - b²) / (2A)` of the `(A, b, c)` triangle. -/
@[expose] noncomputable def foldX2 (G : K4EdgeGraph) : ℝ :=
  ((G.A : ℝ) ^ 2 + (G.c : ℝ) ^ 2 - (G.b : ℝ) ^ 2) / (2 * (G.A : ℝ))
/-- Squared altitude `Y₁ = B² - x₁²` of the `(A, B, C)` triangle above edge `A`. -/
@[expose] noncomputable def foldY1Sq (G : K4EdgeGraph) : ℝ := (G.B : ℝ) ^ 2 - foldX1 G ^ 2
/-- Squared altitude `Y₂ = c² - x₂²` of the `(A, b, c)` triangle above edge `A`. -/
@[expose] noncomputable def foldY2Sq (G : K4EdgeGraph) : ℝ := (G.c : ℝ) ^ 2 - foldX2 G ^ 2
/-- Folding altitude `y₁ = √Y₁` of the `(A, B, C)` triangle above edge `A`. -/
@[expose] noncomputable def foldY1 (G : K4EdgeGraph) : ℝ := Real.sqrt (foldY1Sq G)
/-- Folding altitude `y₂ = √Y₂` of the `(A, b, c)` triangle above edge `A`. -/
@[expose] noncomputable def foldY2 (G : K4EdgeGraph) : ℝ := Real.sqrt (foldY2Sq G)

theorem foldX1_def (G : K4EdgeGraph) :
    foldX1 G = ((G.A : ℝ) ^ 2 + (G.B : ℝ) ^ 2 - (G.C : ℝ) ^ 2) / (2 * (G.A : ℝ)) := rfl
theorem foldX2_def (G : K4EdgeGraph) :
    foldX2 G = ((G.A : ℝ) ^ 2 + (G.c : ℝ) ^ 2 - (G.b : ℝ) ^ 2) / (2 * (G.A : ℝ)) := rfl
theorem foldY1Sq_def (G : K4EdgeGraph) : foldY1Sq G = (G.B : ℝ) ^ 2 - foldX1 G ^ 2 := rfl
theorem foldY2Sq_def (G : K4EdgeGraph) : foldY2Sq G = (G.c : ℝ) ^ 2 - foldX2 G ^ 2 := rfl
theorem foldY1_def (G : K4EdgeGraph) : foldY1 G = Real.sqrt (foldY1Sq G) := rfl
theorem foldY2_def (G : K4EdgeGraph) : foldY2 G = Real.sqrt (foldY2Sq G) := rfl

/-- Real folding realizability condition `(T6)`. -/
@[expose] def CondT6 (G : K4EdgeGraph) : Prop :=
  ((G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 - (G.c : ℝ) ^ 2 + 2 * foldX1 G * foldX2 G) ^ 2 <
    4 * foldY1Sq G * foldY2Sq G
theorem condT6_def (G : K4EdgeGraph) : CondT6 G = (((G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 -
    (G.c : ℝ) ^ 2 + 2 * foldX1 G * foldX2 G) ^ 2 < 4 * foldY1Sq G * foldY2Sq G) := rfl

/-- Integer-arithmetic equivalent of `(T6)` cleared of denominators. -/
@[expose] def CondT6Int (G : K4EdgeGraph) : Prop :=
  let A : ℤ := G.A; let B : ℤ := G.B; let C : ℤ := G.C
  let a : ℤ := G.a; let b : ℤ := G.b; let c : ℤ := G.c
  (2 * A ^ 2 * (a ^ 2 - B ^ 2 - c ^ 2) + (A ^ 2 + B ^ 2 - C ^ 2) * (A ^ 2 + c ^ 2 - b ^ 2)) ^ 2 <
    (4 * A ^ 2 * B ^ 2 - (A ^ 2 + B ^ 2 - C ^ 2) ^ 2) *
      (4 * A ^ 2 * c ^ 2 - (A ^ 2 + c ^ 2 - b ^ 2) ^ 2)

theorem condT6Int_def (G : K4EdgeGraph) : CondT6Int G =
    ((2 * (G.A : ℤ) ^ 2 * ((G.a : ℤ) ^ 2 - (G.B : ℤ) ^ 2 - (G.c : ℤ) ^ 2) +
        ((G.A : ℤ) ^ 2 + (G.B : ℤ) ^ 2 - (G.C : ℤ) ^ 2) *
          ((G.A : ℤ) ^ 2 + (G.c : ℤ) ^ 2 - (G.b : ℤ) ^ 2)) ^ 2 <
      (4 * (G.A : ℤ) ^ 2 * (G.B : ℤ) ^ 2 - ((G.A : ℤ) ^ 2 + (G.B : ℤ) ^ 2 - (G.C : ℤ) ^ 2) ^ 2) *
        (4 * (G.A : ℤ) ^ 2 * (G.c : ℤ) ^ 2 -
          ((G.A : ℤ) ^ 2 + (G.c : ℤ) ^ 2 - (G.b : ℤ) ^ 2) ^ 2)) := rfl
instance instDecidableCondT6Int (G : K4EdgeGraph) : Decidable (CondT6Int G) := Int.decLt _ _

/-- Equivalence between `CondT6` and the decidable integer predicate `CondT6Int`. -/
theorem condT6_iff_condT6Int (G : K4EdgeGraph) : CondT6 G ↔ CondT6Int G := by
  have hA : (G.A : ℝ) ≠ 0 := (Nat.cast_pos.mpr G.hA).ne'
  have hlhs : 4 * (G.A : ℝ) ^ 4 * ((G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 - (G.c : ℝ) ^ 2 +
        2 * foldX1 G * foldX2 G) ^ 2 = (2 * (G.A : ℝ) ^ 2 *
      ((G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 - (G.c : ℝ) ^ 2) + ((G.A : ℝ) ^ 2 + (G.B : ℝ) ^ 2 -
        (G.C : ℝ) ^ 2) * ((G.A : ℝ) ^ 2 + (G.c : ℝ) ^ 2 - (G.b : ℝ) ^ 2)) ^ 2 := by
    rw [foldX1_def, foldX2_def]; field_simp [hA]; ring
  have hrhs : 4 * (G.A : ℝ) ^ 4 * (4 * foldY1Sq G * foldY2Sq G) =
      (4 * (G.A : ℝ) ^ 2 * (G.B : ℝ) ^ 2 - ((G.A : ℝ) ^ 2 + (G.B : ℝ) ^ 2 - (G.C : ℝ) ^ 2) ^ 2) *
        (4 * (G.A : ℝ) ^ 2 * (G.c : ℝ) ^ 2 -
          ((G.A : ℝ) ^ 2 + (G.c : ℝ) ^ 2 - (G.b : ℝ) ^ 2) ^ 2) := by
    rw [foldY1Sq_def, foldY2Sq_def, foldX1_def, foldX2_def]; field_simp [hA]; ring
  rw [condT6_def, condT6Int_def, ← mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 4 * G.A ^ 4),
    hlhs, hrhs]; exact_mod_cast Iff.rfl

instance instDecidableCondT6 (G : K4EdgeGraph) : Decidable (CondT6 G) :=
  decidable_of_iff (CondT6Int G) (condT6_iff_condT6Int G).symm

/-- Combined tetrahedral realizability conditions `(T2)` through `(T6)` on `K4EdgeGraph`. -/
@[expose] def CondT2_T6 (G : K4EdgeGraph) : Prop :=
  CondT2 G ∧ CondT3 G ∧ CondT4 G ∧ CondT5 G ∧ CondT6 G
theorem condT2_T6_def (G : K4EdgeGraph) :
    CondT2_T6 G = (CondT2 G ∧ CondT3 G ∧ CondT4 G ∧ CondT5 G ∧ CondT6 G) := rfl
instance instDecidableCondT2_T6 (G : K4EdgeGraph) : Decidable (CondT2_T6 G) :=
  inferInstanceAs (Decidable (CondT2 G ∧ CondT3 G ∧ CondT4 G ∧ CondT5 G ∧ CondT6 G))

/-- Edge-labelled `K₄` graphs realizing integer tetrahedra of perimeter `n`. -/
abbrev Tn (n : ℕ) : Type := { G : K4EdgeGraph // CondT1 n G ∧ CondT2_T6 G }
/-- Edge-labelled `K₄` graphs realizing integer tetrahedra of diameter `d`. -/
abbrev Td (d : ℕ) : Type := { G : K4EdgeGraph // CondT1' d G ∧ CondT2_T6 G }
/-- Edge-labelled `K₄` graphs realizing integer tetrahedra of perimeter `n` and diameter `d`. -/
abbrev Tnd (n d : ℕ) : Type := { G : K4EdgeGraph // CondT1 n G ∧ CondT1' d G ∧ CondT2_T6 G }

@[instance_reducible]
private def fintypeOfBounded {M : ℕ} {P : K4EdgeGraph → Prop} [DecidablePred P]
    (hM : ∀ G : K4EdgeGraph, P G →
      G.A ≤ M ∧ G.B ≤ M ∧ G.C ≤ M ∧ G.a ≤ M ∧ G.b ≤ M ∧ G.c ≤ M) :
    Fintype { G : K4EdgeGraph // P G } :=
  let B := { f : Fin 6 → Fin (M + 1) // ∀ i : Fin 6, 0 < (f i).val }
  let toG (f : B) : K4EdgeGraph := ⟨(f.1 0).val, (f.1 1).val, (f.1 2).val, (f.1 3).val,
    (f.1 4).val, (f.1 5).val, f.2 0, f.2 1, f.2 2, f.2 3, f.2 4, f.2 5⟩
  Fintype.ofEquiv { f : B // P (toG f) }
    ⟨fun f ↦ ⟨toG f.1, f.2⟩, fun G ↦ ⟨⟨![⟨G.1.A, Nat.lt_succ_of_le (hM G.1 G.2).1⟩,
        ⟨G.1.B, Nat.lt_succ_of_le (hM G.1 G.2).2.1⟩, ⟨G.1.C, Nat.lt_succ_of_le (hM G.1 G.2).2.2.1⟩,
        ⟨G.1.a, Nat.lt_succ_of_le (hM G.1 G.2).2.2.2.1⟩,
        ⟨G.1.b, Nat.lt_succ_of_le (hM G.1 G.2).2.2.2.2.1⟩,
        ⟨G.1.c, Nat.lt_succ_of_le (hM G.1 G.2).2.2.2.2.2⟩], fun i ↦ by
      fin_cases i <;> [exact G.1.hA; exact G.1.hB; exact G.1.hC;
        exact G.1.ha; exact G.1.hb; exact G.1.hc]⟩, G.2⟩,
    fun _ ↦ Subtype.ext (Subtype.ext (by ext i; fin_cases i <;> rfl)),
    fun _ ↦ Subtype.ext (by ext <;> rfl)⟩

@[no_expose] instance instFintypeTn (n : ℕ) : Fintype (Tn n) := fintypeOfBounded (M := n)
  fun G h ↦ by have hp := h.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp; omega
@[no_expose] instance instFintypeTd (d : ℕ) : Fintype (Td d) := fintypeOfBounded (M := d)
  fun G h ↦ by have hd := h.1; rw [condT1'_def, K4EdgeGraph.diameter_def] at hd; omega
@[no_expose] instance instFintypeTnd (n d : ℕ) : Fintype (Tnd n d) := fintypeOfBounded (M := n)
  fun G h ↦ by have hp := h.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp; omega

/-- Bordered `5 × 5` Cayley–Menger matrix of a `K4EdgeGraph` (vertices ordered `1, 2, 0, 3`). -/
@[expose] noncomputable def cayleyMengerMatrix6 (G : K4EdgeGraph) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 | 1, 0 => (G.A : ℝ) ^ 2 | 0, 2 | 2, 0 => (G.C : ℝ) ^ 2
    | 0, 3 | 3, 0 => (G.b : ℝ) ^ 2 | 1, 2 | 2, 1 => (G.B : ℝ) ^ 2
    | 1, 3 | 3, 1 => (G.c : ℝ) ^ 2 | 2, 3 | 3, 2 => (G.a : ℝ) ^ 2
    | 0, 4 | 4, 0 | 1, 4 | 4, 1 | 2, 4 | 4, 2 | 3, 4 | 4, 3 => 1 | _, _ => 0

/-- The `5 × 5` Cayley–Menger determinant of a `K4EdgeGraph`. -/
@[expose] noncomputable def cayleyMengerDet6 (G : K4EdgeGraph) : ℝ := (cayleyMengerMatrix6 G).det

theorem cayleyMengerMatrix6_def (G : K4EdgeGraph) : cayleyMengerMatrix6 G =
    Matrix.of fun i j ↦ match i, j with
      | 0, 1 | 1, 0 => (G.A : ℝ) ^ 2 | 0, 2 | 2, 0 => (G.C : ℝ) ^ 2
      | 0, 3 | 3, 0 => (G.b : ℝ) ^ 2 | 1, 2 | 2, 1 => (G.B : ℝ) ^ 2
      | 1, 3 | 3, 1 => (G.c : ℝ) ^ 2 | 2, 3 | 3, 2 => (G.a : ℝ) ^ 2
      | 0, 4 | 4, 0 | 1, 4 | 4, 1 | 2, 4 | 4, 2 | 3, 4 | 4, 3 => 1 | _, _ => 0 := rfl
theorem cayleyMengerDet6_def (G : K4EdgeGraph) :
    cayleyMengerDet6 G = (cayleyMengerMatrix6 G).det := rfl

/-- `cayleyMengerDet6 G` agrees with `abstractCayleyMengerDet` of squared edge lengths. -/
theorem cayleyMengerDet6_eq_abstractCayleyMengerDet (G : K4EdgeGraph) :
    cayleyMengerDet6 G =
      EuclideanGeometry.abstractCayleyMengerDet (fun i j : Fin 4 ↦ (G.edge i j : ℝ) ^ 2) := by
  let e : Fin 5 ≃ Option (Fin 4) :=
    ⟨![some 1, some 2, some 0, some 3, none], Option.rec 4 ![2, 0, 1, 3],
      fun i ↦ by fin_cases i <;> rfl,
      fun x ↦ by rcases x with _ | i <;> [rfl; (fin_cases i <;> rfl)]⟩
  have hmat : (EuclideanGeometry.abstractCayleyMengerMatrix
      (fun i j : Fin 4 ↦ (G.edge i j : ℝ) ^ 2)).submatrix e e = cayleyMengerMatrix6 G := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, cayleyMengerMatrix6, K4EdgeGraph.edge_def]
  rw [cayleyMengerDet6_def, EuclideanGeometry.abstractCayleyMengerDet_def, ← hmat,
    Matrix.det_submatrix_equiv_self]

/-- On `T.toK4EdgeGraph`, `cayleyMengerDet6` equals `T.simplex.cayleyMengerDet`. -/
theorem cayleyMengerDet6_eq_simplex (T : IntegerTetrahedron) :
    cayleyMengerDet6 T.toK4EdgeGraph = T.simplex.cayleyMengerDet := by
  rw [cayleyMengerDet6_eq_abstractCayleyMengerDet,
    ← EuclideanGeometry.abstractCayleyMengerDet_dist_sq_eq_cayleyMengerDet T.simplex]
  congr 2; ext i j; rw [← T.cast_side_eq_dist, IntegerTetrahedron.toK4EdgeGraph_edge]

/-- Cleared-denominator polynomial identity relating `cayleyMengerDet6` and `(T6)`. -/
theorem two_mul_A_sq_mul_cayleyMengerDet6 (G : K4EdgeGraph) :
    2 * (G.A : ℝ) ^ 2 * cayleyMengerDet6 G =
      (4 * (G.A : ℝ) ^ 2 * (G.B : ℝ) ^ 2 - ((G.A : ℝ) ^ 2 + (G.B : ℝ) ^ 2 - (G.C : ℝ) ^ 2) ^ 2) *
        (4 * (G.A : ℝ) ^ 2 * (G.c : ℝ) ^ 2 -
          ((G.A : ℝ) ^ 2 + (G.c : ℝ) ^ 2 - (G.b : ℝ) ^ 2) ^ 2) -
      (2 * (G.A : ℝ) ^ 2 * ((G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 - (G.c : ℝ) ^ 2) +
        ((G.A : ℝ) ^ 2 + (G.B : ℝ) ^ 2 - (G.C : ℝ) ^ 2) *
          ((G.A : ℝ) ^ 2 + (G.c : ℝ) ^ 2 - (G.b : ℝ) ^ 2)) ^ 2 := by
  let z : Fin 4 → Fin 4 → ℝ := fun i j ↦ (G.edge i j : ℝ) ^ 2
  have hcm := EuclideanGeometry.abstractCayleyMengerDet_eq_centeredGramMatrix_det
    (fun i ↦ show (G.edge i i : ℝ) ^ 2 = 0 by simp)
    (fun i j ↦ show (G.edge i j : ℝ) ^ 2 = (G.edge j i : ℝ) ^ 2 by simp [G.edge_comm])
    (2 : Fin 4) (k := 3) (by decide)
  let e : Fin 3 ≃ {i : Fin 4 // i ≠ 2} :=
    ⟨![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩],
      fun i ↦ if i.1 = 1 then 0 else if i.1 = 0 then 1 else 2,
      fun k ↦ by fin_cases k <;> rfl,
      fun ⟨i, hi⟩ ↦ by fin_cases i <;> [rfl; rfl; exact absurd rfl hi; rfl]⟩
  rw [cayleyMengerDet6_eq_abstractCayleyMengerDet, hcm, ← Matrix.det_submatrix_equiv_self e]
  change 2 * (G.A : ℝ) ^ 2 * ((-1 : ℝ) ^ 4 * 2 ^ 3 *
      ((EuclideanGeometry.centeredGramMatrix z 2).submatrix e e).det) = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, EuclideanGeometry.centeredGramMatrix_apply]
  dsimp [e, z]; simp only [K4EdgeGraph.edge_self]; ring

/-- Factorization of `cayleyMengerDet6 G` in terms of folding coordinates. -/
theorem cayleyMengerDet6_eq_two_mul_A_sq_mul (G : K4EdgeGraph) :
    cayleyMengerDet6 G = 2 * (G.A : ℝ) ^ 2 * (4 * foldY1Sq G * foldY2Sq G -
      ((G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 - (G.c : ℝ) ^ 2 + 2 * foldX1 G * foldX2 G) ^ 2) := by
  have hA : (G.A : ℝ) ≠ 0 := (Nat.cast_pos.mpr G.hA).ne'
  apply mul_left_cancel₀ (by positivity : 2 * (G.A : ℝ) ^ 2 ≠ 0)
  rw [two_mul_A_sq_mul_cayleyMengerDet6, foldY1Sq_def, foldY2Sq_def, foldX1_def, foldX2_def]
  field_simp [hA]; ring

private lemma strict_triangle_iff_pos_prod {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x + y + z > 2 * max x (max y z) ↔
      0 < (x + y + z) * (x + y - z) * (x + z - y) * (y + z - x) := by
  have htri : x + y + z > 2 * max x (max y z) ↔ y + z > x ∧ x + z > y ∧ x + y > z := by
    refine ⟨fun h ↦ ⟨by linarith [le_max_left x (max y z)],
        by linarith [le_trans (le_max_left y z) (le_max_right x (max y z))],
        by linarith [le_trans (le_max_right y z) (le_max_right x (max y z))]⟩,
      fun ⟨h1, h2, h3⟩ ↦ ?_⟩
    rcases max_choice x (max y z) with h | h <;>
      [rw [h]; (rw [h]; rcases max_choice y z with hyz | hyz <;> rw [hyz])] <;> linarith
  rw [htri]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (by linarith)) (by linarith), fun _ ↦ ?_⟩
  by_contra hnot
  have hle : y + z - x ≤ 0 ∨ x + z - y ≤ 0 ∨ x + y - z ≤ 0 := by
    by_contra hpos; push Not at hpos; exact hnot ⟨by linarith, by linarith, by linarith⟩
  rcases hle with h | h | h <;> nlinarith [mul_pos (by linarith : 0 < x + y + z)
    (by first | exact mul_pos (by linarith : 0 < x + y - z) (by linarith : 0 < x + z - y) |
      exact mul_pos (by linarith : 0 < x + y - z) (by linarith : 0 < y + z - x) |
      exact mul_pos (by linarith : 0 < x + z - y) (by linarith : 0 < y + z - x))]

/-- Strict triangle inequality on `(A, B, C)` iff `B² - ((A² + B² - C²) / (2A))² > 0`. -/
theorem cond_triangle_iff_fold_pos {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    A + B + C > 2 * max A (max B C) ↔
      0 < (B : ℝ) ^ 2 - (((A : ℝ) ^ 2 + (B : ℝ) ^ 2 - (C : ℝ) ^ 2) / (2 * (A : ℝ))) ^ 2 := by
  have hAr : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hiff := strict_triangle_iff_pos_prod hAr (Nat.cast_pos.mpr hB) (Nat.cast_pos.mpr hC)
  have hfac : 4 * (A : ℝ) ^ 2 *
      ((B : ℝ) ^ 2 - (((A : ℝ) ^ 2 + (B : ℝ) ^ 2 - (C : ℝ) ^ 2) / (2 * (A : ℝ))) ^ 2) =
      ((A : ℝ) + B + C) * ((A : ℝ) + B - C) * ((A : ℝ) + C - B) * ((B : ℝ) + C - A) := by
    field_simp [hAr.ne']; ring
  rw [← hfac, mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 4 * (A : ℝ) ^ 2)] at hiff
  exact (by exact_mod_cast Iff.rfl : A + B + C > 2 * max A (max B C) ↔
    (A : ℝ) + B + C > 2 * max (A : ℝ) (max (B : ℝ) (C : ℝ))).trans hiff

/-- Condition `(T2)` holds iff `foldY1Sq G > 0`. -/
theorem condT2_iff_foldY1Sq_pos (G : K4EdgeGraph) : CondT2 G ↔ 0 < foldY1Sq G :=
  cond_triangle_iff_fold_pos G.hA G.hB G.hC
/-- Condition `(T3)` holds iff `foldY2Sq G > 0`. -/
theorem condT3_iff_foldY2Sq_pos (G : K4EdgeGraph) : CondT3 G ↔ 0 < foldY2Sq G := by
  rw [condT3_def, add_right_comm G.A G.b G.c, max_comm G.b G.c]
  exact cond_triangle_iff_fold_pos G.hA G.hc G.hb

/-- Under `(T2)`, `foldY1 G > 0`. -/
theorem foldY1_pos_of_condT2 {G : K4EdgeGraph} (h2 : CondT2 G) : 0 < foldY1 G :=
  Real.sqrt_pos.mpr ((condT2_iff_foldY1Sq_pos G).mp h2)
/-- Under `(T3)`, `foldY2 G > 0`. -/
theorem foldY2_pos_of_condT3 {G : K4EdgeGraph} (h3 : CondT3 G) : 0 < foldY2 G :=
  Real.sqrt_pos.mpr ((condT3_iff_foldY2Sq_pos G).mp h3)
/-- Under `(T2)`, `(foldY1 G) ^ 2 = foldY1Sq G`. -/
theorem foldY1_sq_of_condT2 {G : K4EdgeGraph} (h2 : CondT2 G) : foldY1 G ^ 2 = foldY1Sq G :=
  Real.sq_sqrt ((condT2_iff_foldY1Sq_pos G).mp h2).le
/-- Under `(T3)`, `(foldY2 G) ^ 2 = foldY2Sq G`. -/
theorem foldY2_sq_of_condT3 {G : K4EdgeGraph} (h3 : CondT3 G) : foldY2 G ^ 2 = foldY2Sq G :=
  Real.sq_sqrt ((condT3_iff_foldY2Sq_pos G).mp h3).le

/-- Under `(T2)`, `(foldX1 G, foldY1 G)` lies on the circle `x² + y² = B²`. -/
theorem foldX1_sq_add_foldY1_sq {G : K4EdgeGraph} (h2 : CondT2 G) :
    foldX1 G ^ 2 + foldY1 G ^ 2 = (G.B : ℝ) ^ 2 := by
  rw [foldY1_sq_of_condT2 h2, foldY1Sq_def]; ring
/-- Under `(T2)`, `(foldX1 G, foldY1 G)` lies on the circle `(x - A)² + y² = C²`. -/
theorem foldX1_sub_A_sq_add_foldY1_sq {G : K4EdgeGraph} (h2 : CondT2 G) :
    (foldX1 G - G.A) ^ 2 + foldY1 G ^ 2 = (G.C : ℝ) ^ 2 := by
  have hA : (G.A : ℝ) ≠ 0 := (Nat.cast_pos.mpr G.hA).ne'
  rw [foldY1_sq_of_condT2 h2, foldY1Sq_def, foldX1_def]; field_simp [hA]; ring
/-- Under `(T3)`, `(foldX2 G, foldY2 G)` lies on the circle `x² + y² = c²`. -/
theorem foldX2_sq_add_foldY2_sq {G : K4EdgeGraph} (h3 : CondT3 G) :
    foldX2 G ^ 2 + foldY2 G ^ 2 = (G.c : ℝ) ^ 2 := by
  rw [foldY2_sq_of_condT3 h3, foldY2Sq_def]; ring
/-- Under `(T3)`, `(foldX2 G, foldY2 G)` lies on the circle `(x - A)² + y² = b²`. -/
theorem foldX2_sub_A_sq_add_foldY2_sq {G : K4EdgeGraph} (h3 : CondT3 G) :
    (foldX2 G - G.A) ^ 2 + foldY2 G ^ 2 = (G.b : ℝ) ^ 2 := by
  have hA : (G.A : ℝ) ≠ 0 := (Nat.cast_pos.mpr G.hA).ne'
  rw [foldY2_sq_of_condT3 h3, foldY2Sq_def, foldX2_def]; field_simp [hA]; ring

/-- Under `(T2)` and `(T3)`, `(T6)` is equivalent to `|a² - B² - c² + 2 x₁ x₂| < 2 y₁ y₂`. -/
theorem condT6_iff_abs_lt {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) :
    CondT6 G ↔ |(G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 - (G.c : ℝ) ^ 2 + 2 * foldX1 G * foldX2 G| <
      2 * foldY1 G * foldY2 G := by
  have hpos : 0 < 2 * foldY1 G * foldY2 G :=
    mul_pos (mul_pos two_pos (foldY1_pos_of_condT2 h2)) (foldY2_pos_of_condT3 h3)
  have hrhs : 4 * foldY1Sq G * foldY2Sq G = (2 * foldY1 G * foldY2 G) ^ 2 := by
    rw [← foldY1_sq_of_condT2 h2, ← foldY2_sq_of_condT3 h3]; ring
  rw [condT6_def, hrhs, sq_lt_sq, abs_of_pos hpos]

/-- Under `(T2)` and `(T3)`, `(T6)` holds iff `|PQ|² < a² < |PR|²` for `P = (x₁, y₁)`,
`Q = (x₂, y₂)`, and `R = (x₂, -y₂)`. -/
theorem condT6_iff_circle_gap {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) :
    CondT6 G ↔ (foldX1 G - foldX2 G) ^ 2 + (foldY1 G - foldY2 G) ^ 2 < (G.a : ℝ) ^ 2 ∧
      (G.a : ℝ) ^ 2 < (foldX1 G - foldX2 G) ^ 2 + (foldY1 G + foldY2 G) ^ 2 := by
  have hB := foldX1_sq_add_foldY1_sq h2; have hc := foldX2_sq_add_foldY2_sq h3
  rw [condT6_iff_abs_lt h2 h3, abs_lt]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> nlinarith

/-- Distance form `|PQ| < a < |PR|` of `condT6_iff_circle_gap`. -/
theorem condT6_iff_dist_gap {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) :
    CondT6 G ↔ Real.sqrt ((foldX1 G - foldX2 G) ^ 2 + (foldY1 G - foldY2 G) ^ 2) < (G.a : ℝ) ∧
      (G.a : ℝ) < Real.sqrt ((foldX1 G - foldX2 G) ^ 2 + (foldY1 G + foldY2 G) ^ 2) := by
  have ha : (0 : ℝ) ≤ G.a := Nat.cast_nonneg G.a
  rw [condT6_iff_circle_gap h2 h3, ← sq_lt_sq₀ (Real.sqrt_nonneg _) ha,
    Real.sq_sqrt (by positivity), ← sq_lt_sq₀ ha (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

private lemma sq_sub_le_sq_dist2d {u₁ v₁ u₂ v₂ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : u₁ ^ 2 + v₁ ^ 2 = r₁ ^ 2) (h₂ : u₂ ^ 2 + v₂ ^ 2 = r₂ ^ 2) :
    (r₁ - r₂) ^ 2 ≤ (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
  have hcs : (u₁ * u₂ + v₁ * v₂) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
    rw [mul_pow, ← h₁, ← h₂]; nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
  have hle : u₁ * u₂ + v₁ * v₂ ≤ r₁ * r₂ := (abs_le_of_sq_le_sq' hcs (mul_nonneg hr₁ hr₂)).right
  nlinarith

private lemma natAbs_sub_lt_of_sq_lt {m k a : ℕ} (h : ((m : ℝ) - (k : ℝ)) ^ 2 < (a : ℝ) ^ 2) :
    Int.natAbs ((m : ℤ) - k) < a := by
  have hsq : ((Int.natAbs ((m : ℤ) - k) : ℤ) ^ 2) < (a : ℤ) ^ 2 := by
    rw [Int.natAbs_sq]; exact_mod_cast h
  have hnat : Int.natAbs ((m : ℤ) - k) ^ 2 < a ^ 2 := by exact_mod_cast hsq
  by_contra hnot; nlinarith

/-- Reverse triangle inequality `(B - c)² ≤ |PQ|²` on the circles centered at `(0, 0)`. -/
theorem sq_sub_le_fold_dist_sq {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) :
    ((G.B : ℝ) - (G.c : ℝ)) ^ 2 ≤ (foldX1 G - foldX2 G) ^ 2 + (foldY1 G - foldY2 G) ^ 2 :=
  sq_sub_le_sq_dist2d (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (foldX1_sq_add_foldY1_sq h2) (foldX2_sq_add_foldY2_sq h3)
/-- Reverse triangle inequality `(C - b)² ≤ |PQ|²` on the circles centered at `(A, 0)`. -/
theorem sq_sub_opp_le_fold_dist_sq {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) :
    ((G.C : ℝ) - (G.b : ℝ)) ^ 2 ≤ (foldX1 G - foldX2 G) ^ 2 + (foldY1 G - foldY2 G) ^ 2 := by
  have h := sq_sub_le_sq_dist2d (Nat.cast_nonneg G.C) (Nat.cast_nonneg G.b)
    (foldX1_sub_A_sq_add_foldY1_sq h2) (foldX2_sub_A_sq_add_foldY2_sq h3); linarith
/-- Under `(T2)`, `(T3)`, and `(T6)`, `(B - c)² < a²`. -/
theorem B_sub_c_sq_lt_a_sq {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) (h6 : CondT6 G) :
    ((G.B : ℝ) - (G.c : ℝ)) ^ 2 < (G.a : ℝ) ^ 2 :=
  lt_of_le_of_lt (sq_sub_le_fold_dist_sq h2 h3) ((condT6_iff_circle_gap h2 h3).mp h6).1
/-- Under `(T2)`, `(T3)`, and `(T6)`, `(C - b)² < a²`. -/
theorem C_sub_b_sq_lt_a_sq {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) (h6 : CondT6 G) :
    ((G.C : ℝ) - (G.b : ℝ)) ^ 2 < (G.a : ℝ) ^ 2 :=
  lt_of_le_of_lt (sq_sub_opp_le_fold_dist_sq h2 h3) ((condT6_iff_circle_gap h2 h3).mp h6).1
/-- Under `(T2)`, `(T3)`, and `(T6)`, `|(B : ℤ) - c| < a`. -/
theorem natAbs_B_sub_c_lt_a {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) (h6 : CondT6 G) :
    Int.natAbs ((G.B : ℤ) - G.c) < G.a := natAbs_sub_lt_of_sq_lt (B_sub_c_sq_lt_a_sq h2 h3 h6)
/-- Under `(T2)`, `(T3)`, and `(T6)`, `|(C : ℤ) - b| < a`. -/
theorem natAbs_C_sub_b_lt_a {G : K4EdgeGraph} (h2 : CondT2 G) (h3 : CondT3 G) (h6 : CondT6 G) :
    Int.natAbs ((G.C : ℤ) - G.b) < G.a := natAbs_sub_lt_of_sq_lt (C_sub_b_sq_lt_a_sq h2 h3 h6)

/-- Explicit positively oriented realization of any `K4EdgeGraph` satisfying `(T2)`, `(T3)`,
and `(T6)` as an `IntegerTetrahedron` via triangle folding. -/
theorem exists_pos_orient_integerTetrahedron_of_T2_T3_T6 {G : K4EdgeGraph}
    (h2 : CondT2 G) (h3 : CondT3 G) (h6 : CondT6 G) :
    ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = G ∧ 0 < simplexOrientDet T.simplex.points := by
  have hA : (0 : ℝ) < G.A := Nat.cast_pos.mpr G.hA
  have hB : (0 : ℝ) < G.B := Nat.cast_pos.mpr G.hB; have hC : (0 : ℝ) < G.C := Nat.cast_pos.mpr G.hC
  have ha : (0 : ℝ) < G.a := Nat.cast_pos.mpr G.ha; have hb : (0 : ℝ) < G.b := Nat.cast_pos.mpr G.hb
  have hc : (0 : ℝ) < G.c := Nat.cast_pos.mpr G.hc
  let x1 : ℝ := foldX1 G; let x2 : ℝ := foldX2 G
  let y1 : ℝ := foldY1 G; let y2 : ℝ := foldY2 G
  have hy1_pos : 0 < y1 := foldY1_pos_of_condT2 h2; have hy2_pos : 0 < y2 := foldY2_pos_of_condT3 h3
  let num : ℝ := (G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 - (G.c : ℝ) ^ 2 + 2 * x1 * x2
  let cosθ : ℝ := num / (2 * y1 * y2)
  have hden_pos : 0 < 2 * y1 * y2 := by positivity
  have hcos_sq_lt : cosθ ^ 2 < 1 := by
    have hnum_lt : num ^ 2 < (2 * y1 * y2) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hden_pos]; exact (condT6_iff_abs_lt h2 h3).mp h6)
    have hdiv := (div_lt_one (pow_pos hden_pos 2)).mpr hnum_lt; rwa [← div_pow] at hdiv
  let sinθ : ℝ := Real.sqrt (1 - cosθ ^ 2)
  have hsin_pos : 0 < sinθ := Real.sqrt_pos.mpr (by linarith)
  have htrig : cosθ ^ 2 + sinθ ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  let p : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[x1, y1, 0], !₂[(G.A : ℝ), 0, 0], !₂[0, 0, 0], !₂[x2, -y2 * cosθ, -y2 * sinθ]]
  have horient : 0 < simplexOrientDet p := by
    rw [show simplexOrientDet p = (G.A : ℝ) * y1 * y2 * sinθ by
      rw [simplexOrientDet_eq_det_sub, Matrix.det_fin_three]; simp [p]; ring]; positivity
  have hdist_sq (u v : EuclideanSpace ℝ (Fin 3)) :
      dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]
  have h12 : dist (p 1) (p 2) = (G.A : ℝ) := (sq_eq_sq₀ dist_nonneg hA.le).mp (by
    rw [hdist_sq]; change ((G.A : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = _; ring)
  have h02 : dist (p 0) (p 2) = (G.B : ℝ) := (sq_eq_sq₀ dist_nonneg hB.le).mp (by
    rw [hdist_sq]; change (x1 - 0) ^ 2 + (y1 - 0) ^ 2 + (0 - 0) ^ 2 = _
    simpa [sub_zero] using foldX1_sq_add_foldY1_sq h2)
  have h01 : dist (p 0) (p 1) = (G.C : ℝ) := (sq_eq_sq₀ dist_nonneg hC.le).mp (by
    rw [hdist_sq]; change (x1 - G.A) ^ 2 + (y1 - 0) ^ 2 + (0 - 0) ^ 2 = _
    simpa [sub_zero] using foldX1_sub_A_sq_add_foldY1_sq h2)
  have hrad : y2 ^ 2 * (cosθ ^ 2 + sinθ ^ 2) = y2 ^ 2 := by rw [htrig, mul_one]
  have h23 : dist (p 2) (p 3) = (G.c : ℝ) := (sq_eq_sq₀ dist_nonneg hc.le).mp (by
    rw [hdist_sq]; change (0 - x2) ^ 2 + (0 - -y2 * cosθ) ^ 2 + (0 - -y2 * sinθ) ^ 2 = _
    rw [show (0 - x2) ^ 2 + (0 - -y2 * cosθ) ^ 2 + (0 - -y2 * sinθ) ^ 2 =
      x2 ^ 2 + y2 ^ 2 * (cosθ ^ 2 + sinθ ^ 2) by ring, hrad]; exact foldX2_sq_add_foldY2_sq h3)
  have h13 : dist (p 1) (p 3) = (G.b : ℝ) := (sq_eq_sq₀ dist_nonneg hb.le).mp (by
    rw [hdist_sq]; change ((G.A : ℝ) - x2) ^ 2 + (0 - -y2 * cosθ) ^ 2 + (0 - -y2 * sinθ) ^ 2 = _
    rw [show ((G.A : ℝ) - x2) ^ 2 + (0 - -y2 * cosθ) ^ 2 + (0 - -y2 * sinθ) ^ 2 =
      (x2 - G.A) ^ 2 + y2 ^ 2 * (cosθ ^ 2 + sinθ ^ 2) by ring, hrad]
    exact foldX2_sub_A_sq_add_foldY2_sq h3)
  have h03 : dist (p 0) (p 3) = (G.a : ℝ) := (sq_eq_sq₀ dist_nonneg ha.le).mp (by
    rw [hdist_sq]; change (x1 - x2) ^ 2 + (y1 - -y2 * cosθ) ^ 2 + (0 - -y2 * sinθ) ^ 2 = _
    have hcos : 2 * y1 * y2 * cosθ = num := by dsimp [cosθ]; field_simp [hden_pos.ne']
    rw [show (x1 - x2) ^ 2 + (y1 - -y2 * cosθ) ^ 2 + (0 - -y2 * sinθ) ^ 2 = (x1 ^ 2 + y1 ^ 2) +
      (x2 ^ 2 + y2 ^ 2 * (cosθ ^ 2 + sinθ ^ 2)) - 2 * x1 * x2 + 2 * y1 * y2 * cosθ by ring,
      hrad, foldX1_sq_add_foldY1_sq h2, foldX2_sq_add_foldY2_sq h3, hcos]; dsimp [num]; ring)
  have hdist_eq : ∀ i j : Fin 4, dist (p i) (p j) = (G.edge i j : ℝ) := fun i j ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      first | (simp; done) | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 |
        exact h23 | (rw [dist_comm]; exact h01) | (rw [dist_comm]; exact h02) |
        (rw [dist_comm]; exact h03) | (rw [dist_comm]; exact h12) |
        (rw [dist_comm]; exact h13) | (rw [dist_comm]; exact h23)
  let T : IntegerTetrahedron :=
    { simplex := ⟨p, affineIndependent_of_simplexOrientDet_ne_zero horient.ne'⟩
      sidePosInt := fun i j hij ↦ ⟨G.edge i j, G.edge_pos_of_ne hij, hdist_eq i j⟩ }
  refine ⟨T, K4EdgeGraph.ext_edge fun i j ↦ Nat.cast_injective (R := ℝ) ?_, horient⟩
  rw [IntegerTetrahedron.toK4EdgeGraph_edge, T.cast_side_eq_dist]; exact hdist_eq i j

private lemma condT2_of_triangle_sides {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (h12 : dist (t.points 1) (t.points 2) = (x : ℝ))
    (h02 : dist (t.points 0) (t.points 2) = (y : ℝ))
    (h01 : dist (t.points 0) (t.points 1) = (z : ℝ)) : x + y + z > 2 * max x (max y z) := by
  have hcm := t.cayleyMengerDet_eq_gram; have htwo := t.cayleyMengerDet_two
  have hvol : -16 * t.volume ^ 2 < 0 := by have hv := sq_pos_of_pos t.volume_pos; linarith
  have h01_inn : ⟪t.points 1 -ᵥ t.points 0, t.points 2 -ᵥ t.points 0⟫ =
      ((z : ℝ) ^ 2 + (y : ℝ) ^ 2 - (x : ℝ) ^ 2) / 2 := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
    simp only [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub']
    rw [dist_comm (t.points 2) (t.points 1), h01, h02, h12]; ring
  have h10_inn : ⟪t.points 2 -ᵥ t.points 0, t.points 1 -ᵥ t.points 0⟫ =
      ((z : ℝ) ^ 2 + (y : ℝ) ^ 2 - (x : ℝ) ^ 2) / 2 := by rw [real_inner_comm]; exact h01_inn
  have hgram : (Matrix.gram ℝ (fun i : Fin 2 ↦ t.points i.succ -ᵥ t.points 0)).det =
      (z : ℝ) ^ 2 * (y : ℝ) ^ 2 - (((z : ℝ) ^ 2 + (y : ℝ) ^ 2 - (x : ℝ) ^ 2) / 2) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub', h01, h02, h01_inn, h10_inn]; ring
  have hcomb := hcm.symm.trans htwo
  rw [show (-1 : ℝ) ^ (2 + 1) = (-1 : ℝ) ^ 3 by rfl, hgram] at hcomb
  have hprod : 0 < ((x : ℝ) + y + z) * ((x : ℝ) + y - z) *
      ((x : ℝ) + z - y) * ((y : ℝ) + z - x) := by linarith
  exact_mod_cast (strict_triangle_iff_pos_prod (Nat.cast_pos.mpr hx)
    (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr hz)).mpr hprod

private lemma condT2_T5_of_integerTetrahedron {G : K4EdgeGraph} (T : IntegerTetrahedron)
    (hT : T.toK4EdgeGraph = G) : CondT2 G ∧ CondT3 G ∧ CondT4 G ∧ CondT5 G := by
  have ftri (l : Fin 4) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (e12 : G.edge (l.succAbove 1) (l.succAbove 2) = x)
      (e02 : G.edge (l.succAbove 0) (l.succAbove 2) = y)
      (e01 : G.edge (l.succAbove 0) (l.succAbove 1) = z) :
      x + y + z > 2 * max x (max y z) := by
    have fd (a b : Fin 3) : dist ((T.simplex.faceOpposite l).points a)
        ((T.simplex.faceOpposite l).points b) =
        (G.edge (l.succAbove a) (l.succAbove b) : ℝ) := by
      simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove, ← T.cast_side_eq_dist,
        ← T.toK4EdgeGraph_edge, hT]
    exact condT2_of_triangle_sides hx hy hz _ (by rw [fd, e12]) (by rw [fd, e02]) (by rw [fd, e01])
  exact ⟨ftri 3 G.hA G.hB G.hC rfl rfl rfl,
    by have := ftri 0 G.hc G.hb G.hA rfl rfl rfl; rw [condT3_def]; omega,
    by have := ftri 1 G.hc G.ha G.hB rfl rfl rfl; rw [condT4_def]; omega,
    by have := ftri 2 G.hb G.ha G.hC rfl rfl rfl; rw [condT5_def]; omega⟩

/-- Equivalence between `(T2) ∧ (T3) ∧ (T6)` and `(T2) ∧ 0 < cayleyMengerDet6 G`. -/
theorem T2_T3_T6_iff_T2_and_cayleyMengerDet6_pos (G : K4EdgeGraph) :
    (CondT2 G ∧ CondT3 G ∧ CondT6 G) ↔ (CondT2 G ∧ 0 < cayleyMengerDet6 G) := by
  have h2A_pos : 0 < 2 * (G.A : ℝ) ^ 2 := by
    have hA : (0 : ℝ) < G.A := Nat.cast_pos.mpr G.hA; positivity
  constructor
  · rintro ⟨h2, _, h6⟩
    exact ⟨h2, by rw [cayleyMengerDet6_eq_two_mul_A_sq_mul]; exact mul_pos h2A_pos (sub_pos.mpr h6)⟩
  · rintro ⟨h2, hcm⟩; rw [cayleyMengerDet6_eq_two_mul_A_sq_mul] at hcm
    have hsub : ((G.a : ℝ) ^ 2 - (G.B : ℝ) ^ 2 - (G.c : ℝ) ^ 2 + 2 * foldX1 G * foldX2 G) ^ 2 <
        4 * foldY1Sq G * foldY2Sq G := by have := pos_of_mul_pos_right hcm h2A_pos.le; linarith
    have hY2 : 0 < foldY2Sq G := pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) hsub)
      (by have := (condT2_iff_foldY1Sq_pos G).mp h2; linarith)
    exact ⟨h2, (condT3_iff_foldY2Sq_pos G).mpr hY2, hsub⟩

/-- A `K4EdgeGraph` comes from an integer tetrahedron iff conditions `(T2)`–`(T6)` hold. -/
theorem exists_integerTetrahedron_iff_T2_T6 (G : K4EdgeGraph) :
    (∃ T : IntegerTetrahedron, T.toK4EdgeGraph = G) ↔ CondT2_T6 G := by
  constructor
  · rintro ⟨T, rfl⟩; obtain ⟨h2, h3, h4, h5⟩ := condT2_T5_of_integerTetrahedron T rfl
    have hcm_pos : 0 < cayleyMengerDet6 T.toK4EdgeGraph := by
      rw [cayleyMengerDet6_eq_simplex]; exact T.simplex.cayleyMengerDet_three_pos
    exact ⟨h2, h3, h4, h5,
      ((T2_T3_T6_iff_T2_and_cayleyMengerDet6_pos T.toK4EdgeGraph).mpr ⟨h2, hcm_pos⟩).2.2⟩
  · rintro ⟨h2, h3, _, _, h6⟩
    obtain ⟨T, hT, _⟩ := exists_pos_orient_integerTetrahedron_of_T2_T3_T6 h2 h3 h6; exact ⟨T, hT⟩

/-- Conditions `(T2)`, `(T3)`, and `(T6)` already imply `(T4)` and `(T5)`. -/
theorem T2_T3_T6_iff_T2_T3_T4_T5_T6 (G : K4EdgeGraph) :
    (CondT2 G ∧ CondT3 G ∧ CondT6 G) ↔ CondT2_T6 G :=
  ⟨fun ⟨h2, h3, h6⟩ ↦ (exists_integerTetrahedron_iff_T2_T6 G).mp
      ⟨_, (exists_pos_orient_integerTetrahedron_of_T2_T3_T6 h2 h3 h6).choose_spec.1⟩,
   fun ⟨h2, h3, _, _, h6⟩ ↦ ⟨h2, h3, h6⟩⟩

/-- Membership in `Tn n` iff `G` arises from an integer tetrahedron of perimeter `n`. -/
theorem mem_Tn_iff_exists_integerTetrahedron (n : ℕ) (G : K4EdgeGraph) :
    (CondT1 n G ∧ CondT2_T6 G) ↔ ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = G ∧ T.perimeter = n :=
  ⟨fun ⟨h1, h26⟩ ↦ let ⟨T, hT⟩ := (exists_integerTetrahedron_iff_T2_T6 G).mpr h26
     ⟨T, hT, by rw [← T.toK4EdgeGraph_perimeter, hT]; exact h1⟩,
   fun ⟨T, hT, hp⟩ ↦ ⟨hT ▸ hp, (exists_integerTetrahedron_iff_T2_T6 G).mp ⟨T, hT⟩⟩⟩
/-- Membership in `Td d` iff `G` arises from an integer tetrahedron of diameter `d`. -/
theorem mem_Td_iff_exists_integerTetrahedron (d : ℕ) (G : K4EdgeGraph) :
    (CondT1' d G ∧ CondT2_T6 G) ↔ ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = G ∧ T.diameter = d :=
  ⟨fun ⟨h1', h26⟩ ↦ let ⟨T, hT⟩ := (exists_integerTetrahedron_iff_T2_T6 G).mpr h26
     ⟨T, hT, by rw [← T.toK4EdgeGraph_diameter, hT]; exact h1'⟩,
   fun ⟨T, hT, hd⟩ ↦ ⟨hT ▸ hd, (exists_integerTetrahedron_iff_T2_T6 G).mp ⟨T, hT⟩⟩⟩
/-- Membership in `Tnd n d` iff `G` arises from an integer tetrahedron of perimeter `n` and
diameter `d`. -/
theorem mem_Tnd_iff_exists_integerTetrahedron (n d : ℕ) (G : K4EdgeGraph) :
    (CondT1 n G ∧ CondT1' d G ∧ CondT2_T6 G) ↔
      ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = G ∧ T.perimeter = n ∧ T.diameter = d :=
  ⟨fun ⟨h1, h1', h26⟩ ↦ let ⟨T, hT⟩ := (exists_integerTetrahedron_iff_T2_T6 G).mpr h26
     ⟨T, hT, by rw [← T.toK4EdgeGraph_perimeter, hT]; exact h1,
      by rw [← T.toK4EdgeGraph_diameter, hT]; exact h1'⟩,
   fun ⟨T, hT, hp, hd⟩ ↦ ⟨hT ▸ hp, hT ▸ hd, (exists_integerTetrahedron_iff_T2_T6 G).mp ⟨T, hT⟩⟩⟩

private def fin3EquivNeZero : Fin 3 ≃ { x : Fin 4 // x ≠ 0 } :=
  ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, fun x ↦ x.1.pred x.2, fun i ↦ Fin.pred_succ i,
   fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2)⟩

/-- Menger embedding characterization of integer-tetrahedral realizability in terms of signed
Cayley–Menger minor inequalities. -/
theorem exists_integerTetrahedron_iff_abstractCayleyMenger (G : K4EdgeGraph) :
    (∃ T : IntegerTetrahedron, T.toK4EdgeGraph = G) ↔
      let z : Fin 4 → Fin 4 → ℝ := fun i j ↦ (G.edge i j : ℝ) ^ 2
      (∀ s : Finset (Fin 4), s.card ≤ 4 →
        0 ≤ (-1 : ℝ) ^ s.card *
          EuclideanGeometry.abstractCayleyMengerDet (fun x y : ↥s ↦ z x.1 y.1)) ∧
      (∃ s₀ : Finset (Fin 4), s₀.card = 4 ∧
        0 < (-1 : ℝ) ^ 4 *
          EuclideanGeometry.abstractCayleyMengerDet (fun x y : ↥s₀ ↦ z x.1 y.1)) := by
  let z : Fin 4 → Fin 4 → ℝ := fun i j ↦ (G.edge i j : ℝ) ^ 2
  have hmenger := EuclideanGeometry.exists_dist_sq_eq_iff_abstractCayleyMenger
    (α := Fin 4) (d := 3) (by decide) (fun i ↦ show (G.edge i i : ℝ) ^ 2 = 0 by simp)
    (fun i j ↦ show (G.edge i j : ℝ) ^ 2 = (G.edge j i : ℝ) ^ 2 by simp [G.edge_comm])
    (fun _ _ ↦ sq_nonneg _)
  have hvac : ∀ s : Finset (Fin 4), s.card = 5 ∨ s.card = 6 →
      EuclideanGeometry.abstractCayleyMengerDet (fun x y : ↥s ↦ z x.1 y.1) = 0 := fun s _ ↦ by
    have hle := s.card_le_univ; rw [Fintype.card_fin] at hle; omega
  constructor
  · rintro ⟨T, rfl⟩
    have hr := hmenger.mp ⟨T.simplex.points, T.simplex.affineSpan_eq_top (by simp),
      fun i j ↦ by rw [IntegerTetrahedron.toK4EdgeGraph_edge, T.cast_side_eq_dist]⟩
    exact ⟨hr.1, hr.2.1⟩
  · rintro ⟨hminor, hsimp⟩; obtain ⟨p, hspan, hdist⟩ := hmenger.mpr ⟨hminor, hsimp, hvac⟩
    have hspan_v : Submodule.span ℝ (Set.range (fun i : Fin 3 ↦ p i.succ -ᵥ p 0)) = ⊤ := by
      rw [eq_top_iff, ← AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan,
        vectorSpan_range_eq_span_range_vsub_right ℝ p 0, Submodule.span_le]
      rintro _ ⟨j, rfl⟩; exact Fin.cases (by simp) (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) j
    have haff : AffineIndependent ℝ p := by
      have hli3 := linearIndependent_of_top_le_span_of_card_eq_finrank hspan_v.ge (by simp)
      rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
      convert hli3.comp fin3EquivNeZero.symm fin3EquivNeZero.symm.injective using 2
      ext x; simp [fin3EquivNeZero]
    have hdist_eq : ∀ i j : Fin 4, dist (p i) (p j) = (G.edge i j : ℝ) := fun i j ↦
      (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp (hdist i j)
    let T : IntegerTetrahedron := ⟨⟨p, haff⟩,
      fun i j hij ↦ ⟨G.edge i j, G.edge_pos_of_ne hij, hdist_eq i j⟩⟩
    exact ⟨T, K4EdgeGraph.ext_edge fun i j ↦ Nat.cast_injective (R := ℝ)
      (by rw [IntegerTetrahedron.toK4EdgeGraph_edge, T.cast_side_eq_dist]; exact hdist_eq i j)⟩

/-- Condition `(T1)` is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =] theorem condT1_smul_iff (n : ℕ) (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    CondT1 n (σ • G) ↔ CondT1 n G := by simp [condT1_def]
/-- Condition `(T1')` is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =] theorem condT1'_smul_iff (d : ℕ) (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    CondT1' d (σ • G) ↔ CondT1' d G := by simp [condT1'_def]

/-- Realizability `CondT2_T6` is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =] theorem condT2_T6_smul_iff (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    CondT2_T6 (σ • G) ↔ CondT2_T6 G := by
  have hfwd : ∀ (π : Equiv.Perm (Fin 4)) (H : K4EdgeGraph),
      CondT2_T6 H → CondT2_T6 (π • H) := fun π H hH ↦ by
    obtain ⟨T, rfl⟩ := (exists_integerTetrahedron_iff_T2_T6 H).mpr hH
    let T' : IntegerTetrahedron := ⟨T.simplex.reindex π, fun i j hij ↦
      ⟨T.side (π⁻¹ i) (π⁻¹ j), T.side_pos (π⁻¹.injective.ne hij),
        by simp [Affine.Simplex.reindex_points]⟩⟩
    refine (exists_integerTetrahedron_iff_T2_T6 (π • T.toK4EdgeGraph)).mp ⟨T',
      K4EdgeGraph.ext_edge fun i j ↦ Nat.cast_injective (R := ℝ) ?_⟩
    rw [IntegerTetrahedron.toK4EdgeGraph_edge, T'.cast_side_eq_dist, K4EdgeGraph.smul_edge,
      IntegerTetrahedron.toK4EdgeGraph_edge, T.cast_side_eq_dist]
    simp [T', Affine.Simplex.reindex_points]
  exact ⟨fun h ↦ by simpa using hfwd σ⁻¹ (σ • G) h, hfwd σ G⟩

instance instMulActionPermTn (n : ℕ) : MulAction (Equiv.Perm (Fin 4)) (Tn n) where
  smul σ G := ⟨σ • G.1, (condT1_smul_iff n σ G.1).mpr G.2.1, (condT2_T6_smul_iff σ G.1).mpr G.2.2⟩
  one_smul G := Subtype.ext (one_smul _ G.1); mul_smul σ τ G := Subtype.ext (mul_smul σ τ G.1)
instance instMulActionPermTd (d : ℕ) : MulAction (Equiv.Perm (Fin 4)) (Td d) where
  smul σ G := ⟨σ • G.1, (condT1'_smul_iff d σ G.1).mpr G.2.1, (condT2_T6_smul_iff σ G.1).mpr G.2.2⟩
  one_smul G := Subtype.ext (one_smul _ G.1); mul_smul σ τ G := Subtype.ext (mul_smul σ τ G.1)
instance instMulActionPermTnd (n d : ℕ) : MulAction (Equiv.Perm (Fin 4)) (Tnd n d) where
  smul σ G := ⟨σ • G.1, (condT1_smul_iff n σ G.1).mpr G.2.1,
    (condT1'_smul_iff d σ G.1).mpr G.2.2.1, (condT2_T6_smul_iff σ G.1).mpr G.2.2.2⟩
  one_smul G := Subtype.ext (one_smul _ G.1); mul_smul σ τ G := Subtype.ext (mul_smul σ τ G.1)

@[simp] theorem smul_tn_coe {n : ℕ} (σ : Equiv.Perm (Fin 4)) (G : Tn n) : (σ • G).1 = σ • G.1 := rfl
@[simp] theorem smul_td_coe {d : ℕ} (σ : Equiv.Perm (Fin 4)) (G : Td d) : (σ • G).1 = σ • G.1 := rfl
@[simp] theorem smul_tnd_coe {n d : ℕ} (σ : Equiv.Perm (Fin 4)) (G : Tnd n d) :
    (σ • G).1 = σ • G.1 := rfl

/-! ### 5. Orbit bijections for $\mathfrak{S}_4$ and $\mathfrak{A}_4$ -/

private lemma tetProperCongruent_of_toK4EdgeGraph_eq
    {T₁ T₂ : IntegerTetrahedron} {σ : Equiv.Perm (Fin 4)}
    (hσ : σ • T₁.toK4EdgeGraph = T₂.toK4EdgeGraph)
    (hsign : (0 < simplexOrientDet T₂.simplex.points ∧ 0 < simplexOrientDet T₁.simplex.points ∧
        Equiv.Perm.sign σ = 1) ∨ (0 < simplexOrientDet T₂.simplex.points ∧
        simplexOrientDet T₁.simplex.points < 0 ∧ Equiv.Perm.sign σ = -1)) :
    TetProperCongruent T₁ T₂ := by
  obtain ⟨f, hf⟩ := exists_affineIsometryEquiv_of_toK4EdgeGraph_eq hσ
  have hp2 : T₂.simplex.points = fun i ↦ f (T₁.simplex.points (σ⁻¹ i)) := by
    ext i k; rw [hf (σ⁻¹ i)]; simp
  have hdet_eq := simplexOrientDet_comp_affineIsometryEquiv_perm f σ⁻¹ T₁.simplex.points
  rw [← hp2, Equiv.Perm.sign_inv] at hdet_eq; refine ⟨f, σ, ?_, hf⟩
  rcases linearIsometryEquiv_det_eq_one_or_neg_one f.linearIsometryEquiv with h1 | hm1
  · exact h1
  · exfalso; rcases hsign with ⟨_, _, hsp⟩ | ⟨_, _, hsp⟩ <;> rw [hm1, hsp] at hdet_eq <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, neg_mul,
        one_mul, neg_neg] at hdet_eq <;> linarith

private noncomputable def orbitQuotientEquiv {Γ : Type} [Group Γ] (P : K4EdgeGraph → Prop)
    [MulAction Γ { G : K4EdgeGraph // P G }]
    (S : Setoid IntegerTetrahedron) (og : IntegerTetrahedron → K4EdgeGraph)
    (fC : Quotient S → Prop) (hfC : ∀ T, fC (Quotient.mk S T) ↔ P T.toK4EdgeGraph)
    (hogP : ∀ {T}, fC (Quotient.mk S T) → P (og T))
    (hog_wd : ∀ {T₁ T₂} (h₁ : fC (Quotient.mk S T₁)) (h₂ : fC (Quotient.mk S T₂)),
      S.r T₁ T₂ → ∃ g : Γ, g • (⟨og T₁, hogP h₁⟩ : { G : K4EdgeGraph // P G }) = ⟨og T₂, hogP h₂⟩)
    (wit : { G : K4EdgeGraph // P G } → IntegerTetrahedron)
    (hwitP : ∀ x, P (wit x).toK4EdgeGraph)
    (hwit_wd : ∀ {x₁ x₂}, (∃ g : Γ, g • x₂ = x₁) → S.r (wit x₁) (wit x₂))
    (hleft : ∀ {T} (hT : fC (Quotient.mk S T)), S.r (wit ⟨og T, hogP hT⟩) T)
    (hright : ∀ x (hq : fC (Quotient.mk S (wit x))),
      ∃ g : Γ, g • x = (⟨og (wit x), hogP hq⟩ : { G : K4EdgeGraph // P G })) :
    { C : Quotient S // fC C } ≃ MulAction.orbitRel.Quotient Γ { G : K4EdgeGraph // P G } := by
  classical
  let Q (T : IntegerTetrahedron) : Prop := fC (Quotient.mk S T)
  have hQc : ∀ {T₁ T₂}, S.r T₁ T₂ → (Q T₁ ↔ Q T₂) := fun h ↦ by dsimp [Q]; rw [Quotient.sound h]
  refine ⟨fun C ↦ Quotient.liftOn C.1
      (fun T ↦ if hQ : Q T then Quotient.mk'' ⟨og T, hogP hQ⟩
        else Quotient.mk'' ⟨C.1.out.toK4EdgeGraph, (hfC C.1.out).mp
          (by have hC := C.2; rwa [← Quotient.out_eq C.1] at hC)⟩)
      (fun T₁ T₂ h ↦ by
        by_cases hQ₁ : Q T₁
        · have hQ₂ : Q T₂ := (hQc h).mp hQ₁; simp only [hQ₁, ↓reduceDIte, hQ₂]; apply Quotient.sound
          change (MulAction.orbitRel Γ { G : K4EdgeGraph // P G }) _ _
          rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
          exact hog_wd hQ₂ hQ₁ (Setoid.symm h)
        · simp only [hQ₁, ↓reduceDIte, show ¬ Q T₂ from fun h2 ↦ hQ₁ ((hQc h).mpr h2)]),
    fun q ↦ Quotient.liftOn q (fun x ↦ ⟨Quotient.mk S (wit x), (hfC _).mpr (hwitP x)⟩)
      (fun _ _ h ↦ Subtype.ext (Quotient.sound (hwit_wd
        (MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h))))),
    fun ⟨C, hC⟩ ↦ by induction C using Quotient.ind with | _ T =>
      have hQT : Q T := hC; apply Subtype.ext; dsimp only; rw [Quotient.liftOn_mk]; split_ifs
      rw [Quotient.mk''_eq_mk, Quotient.liftOn_mk]; exact Quotient.sound (hleft hQT),
    fun q ↦ by induction q using Quotient.ind with | _ x =>
      dsimp only; rw [Quotient.liftOn_mk]; dsimp only; rw [Quotient.liftOn_mk]; split_ifs with hq
      · apply Quotient.sound; change (MulAction.orbitRel Γ { G : K4EdgeGraph // P G }) _ _
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; exact hright x hq
      · exact absurd ((hfC _).mpr (hwitP x)) hq⟩

private noncomputable def fullEquivVia (P : K4EdgeGraph → Prop)
    [MulAction (Equiv.Perm (Fin 4)) { G : K4EdgeGraph // P G }]
    (hsmul : ∀ (σ : Equiv.Perm (Fin 4)) (x : { G : K4EdgeGraph // P G }), (σ • x).1 = σ • x.1)
    (hP_real : ∀ G, P G → CondT2_T6 G) (fC : TetClass → Prop)
    (hfC : ∀ T : IntegerTetrahedron, fC (Quotient.mk _ T) ↔ P T.toK4EdgeGraph) :
    { C : TetClass // fC C } ≃
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) { G : K4EdgeGraph // P G } :=
  let ex (x : { G : K4EdgeGraph // P G }) :=
    (exists_integerTetrahedron_iff_T2_T6 x.1).mpr (hP_real x.1 x.2)
  orbitQuotientEquiv P tetCongruentSetoid IntegerTetrahedron.toK4EdgeGraph fC hfC
    (fun h ↦ (hfC _).mp h)
    (fun _ _ h ↦ let ⟨σ, hσ⟩ := (tetCongruent_iff_exists_perm_smul_eq _ _).mp h
      ⟨σ, Subtype.ext (by rw [hsmul, hσ])⟩)
    (fun x ↦ Classical.choose (ex x)) (fun x ↦ (Classical.choose_spec (ex x)).symm ▸ x.2)
    (fun ⟨σ, hσ⟩ ↦ (tetCongruent_iff_exists_perm_smul_eq _ _).mpr ⟨σ⁻¹, by
      rw [Classical.choose_spec (ex _), Classical.choose_spec (ex _), ← hsmul, ← hσ]; simp⟩)
    (fun _ ↦ (tetCongruent_iff_exists_perm_smul_eq _ _).mpr
      ⟨1, by rw [one_smul]; exact Classical.choose_spec (ex _)⟩)
    (fun x _ ↦ ⟨1, Subtype.ext (by rw [one_smul]; exact (Classical.choose_spec (ex x)).symm)⟩)

private lemma orient_orbit_of_properCongr {τ₀ : Equiv.Perm (Fin 4)}
    (hτ₀_sign : Equiv.Perm.sign τ₀ = -1) (hτ₀_sq : τ₀ * τ₀ = 1)
    {T₁ T₂ : IntegerTetrahedron} (h : TetProperCongruent T₁ T₂) :
    let og (T : IntegerTetrahedron) : K4EdgeGraph :=
      if 0 < simplexOrientDet T.simplex.points then T.toK4EdgeGraph else τ₀ • T.toK4EdgeGraph
    ∃ γ : alternatingGroup (Fin 4), (γ : Equiv.Perm (Fin 4)) • og T₁ = og T₂ := by
  obtain ⟨f, σ, hdet, hf⟩ := h
  have hG₂ : T₂.toK4EdgeGraph = σ • T₁.toK4EdgeGraph := by
    apply K4EdgeGraph.ext_edge; intro i j; apply Nat.cast_injective (R := ℝ)
    rw [IntegerTetrahedron.toK4EdgeGraph_edge, K4EdgeGraph.smul_edge,
      IntegerTetrahedron.toK4EdgeGraph_edge, T₁.cast_side_eq_dist, T₂.cast_side_eq_dist,
      ← f.dist_map (T₁.simplex.points (σ⁻¹ i)) (T₁.simplex.points (σ⁻¹ j)),
      hf (σ⁻¹ i), hf (σ⁻¹ j)]; simp
  have hp2 : T₂.simplex.points = fun i ↦ f (T₁.simplex.points (σ⁻¹ i)) := by
    ext i k; rw [hf (σ⁻¹ i)]; simp
  have hdet_eq := simplexOrientDet_comp_affineIsometryEquiv_perm f σ⁻¹ T₁.simplex.points
  rw [← hp2, hdet, one_mul, Equiv.Perm.sign_inv] at hdet_eq
  rcases lt_or_gt_of_ne (simplexOrientDet_ne_zero T₁.simplex) with h1n | h1p <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsp | hsn
  · have h2n : ¬ 0 < simplexOrientDet T₂.simplex.points := by rw [hdet_eq, hsp]; simp; linarith
    exact ⟨⟨τ₀ * σ * τ₀, by simp [Equiv.Perm.mem_alternatingGroup, hτ₀_sign, hsp]⟩, by
      simp only [not_lt.mpr h1n.le, ↓reduceIte, h2n, hG₂, ← mul_smul, mul_assoc, hτ₀_sq, mul_one]⟩
  · have h2p : 0 < simplexOrientDet T₂.simplex.points := by rw [hdet_eq, hsn]; simp; linarith
    exact ⟨⟨σ * τ₀, by simp [Equiv.Perm.mem_alternatingGroup, hsn, hτ₀_sign]⟩, by
      simp only [not_lt.mpr h1n.le, ↓reduceIte, h2p, hG₂, ← mul_smul, mul_assoc, hτ₀_sq, mul_one]⟩
  · have h2p : 0 < simplexOrientDet T₂.simplex.points := by
      rw [hdet_eq, hsp]; simp only [Units.val_one, Int.cast_one, one_mul]; exact h1p
    exact ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hsp⟩, by simp only [h1p, ↓reduceIte, h2p, hG₂]⟩
  · have h2n : ¬ 0 < simplexOrientDet T₂.simplex.points := by rw [hdet_eq, hsn]; simp; linarith
    exact ⟨⟨τ₀ * σ, by simp [Equiv.Perm.mem_alternatingGroup, hτ₀_sign, hsn]⟩, by
      simp only [h1p, ↓reduceIte, h2n, hG₂, mul_smul]⟩

private noncomputable def properEquivVia (P : K4EdgeGraph → Prop)
    [MulAction (Equiv.Perm (Fin 4)) { G : K4EdgeGraph // P G }]
    (hsmul : ∀ (σ : Equiv.Perm (Fin 4)) (x : { G : K4EdgeGraph // P G }), (σ • x).1 = σ • x.1)
    (hP_smul : ∀ (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph), P (σ • G) ↔ P G)
    (hP_real : ∀ G, P G → CondT2_T6 G) (fC : TetProperClass → Prop)
    (hfC : ∀ T : IntegerTetrahedron, fC (Quotient.mk _ T) ↔ P T.toK4EdgeGraph) :
    { C : TetProperClass // fC C } ≃
      MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) { G : K4EdgeGraph // P G } :=
  let τ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hτ₀_sign : Equiv.Perm.sign τ₀ = -1 := Equiv.Perm.sign_swap (by decide)
  let og (T : IntegerTetrahedron) : K4EdgeGraph :=
    if 0 < simplexOrientDet T.simplex.points then T.toK4EdgeGraph else τ₀ • T.toK4EdgeGraph
  let ex (x : { G : K4EdgeGraph // P G }) := let h26 := hP_real x.1 x.2
    exists_pos_orient_integerTetrahedron_of_T2_T3_T6 h26.1 h26.2.1 h26.2.2.2.2
  have hogP : ∀ {T}, fC (Quotient.mk _ T) → P (og T) := fun {T} hT ↦ by
    dsimp [og]; split_ifs <;> [exact (hfC _).mp hT; exact (hP_smul τ₀ _).mpr ((hfC _).mp hT)]
  orbitQuotientEquiv P tetProperCongruentSetoid og fC hfC hogP
    (fun _ _ h ↦ let ⟨γ, hγ⟩ := orient_orbit_of_properCongr hτ₀_sign (Equiv.swap_mul_self 0 1) h
      ⟨γ, Subtype.ext (by rw [Subgroup.smul_def, hsmul]; exact hγ)⟩)
    (fun x ↦ Classical.choose (ex x)) (fun x ↦ (Classical.choose_spec (ex x)).1.symm ▸ x.2)
    (fun {x₁ x₂} ⟨γ, hγ⟩ ↦ by
      have hsmul' : (γ : Equiv.Perm (Fin 4)) • (Classical.choose (ex x₂)).toK4EdgeGraph =
          (Classical.choose (ex x₁)).toK4EdgeGraph := by
        rw [(Classical.choose_spec (ex x₂)).1, (Classical.choose_spec (ex x₁)).1,
          ← hsmul (γ : Equiv.Perm (Fin 4)) x₂]
        exact congrArg Subtype.val hγ
      exact tetProperCongruent_equivalence.symm (tetProperCongruent_of_toK4EdgeGraph_eq hsmul'
        (Or.inl ⟨(Classical.choose_spec (ex x₁)).2, (Classical.choose_spec (ex x₂)).2,
          Equiv.Perm.mem_alternatingGroup.mp γ.2⟩)))
    (fun {T} hT ↦ by
      have hT' := Classical.choose_spec (ex ⟨og T, hogP hT⟩)
      by_cases hpos : 0 < simplexOrientDet T.simplex.points
      · exact tetProperCongruent_of_toK4EdgeGraph_eq
          (by rw [one_smul, hT'.1]; simp [og, hpos]) (Or.inl ⟨hpos, hT'.2, by simp⟩)
      · exact tetProperCongruent_equivalence.symm (tetProperCongruent_of_toK4EdgeGraph_eq (σ := τ₀)
          (by rw [hT'.1]; simp [og, hpos]) (Or.inr ⟨hT'.2,
            lt_of_le_of_ne (not_lt.mp hpos) (simplexOrientDet_ne_zero T.simplex), hτ₀_sign⟩)))
    (fun x _ ↦ ⟨1, Subtype.ext (by
      have hT := Classical.choose_spec (ex x); simp [og, hT.2, hT.1])⟩)

private lemma integerTetrahedron_condT2_T6 (T : IntegerTetrahedron) : CondT2_T6 T.toK4EdgeGraph :=
  (exists_integerTetrahedron_iff_T2_T6 T.toK4EdgeGraph).mp ⟨T, rfl⟩

/-- Equivalence between full congruence classes of perimeter `n` and `S₄`-orbits on `Tn n`. -/
noncomputable def tetClassPerimeterEquiv (n : ℕ) :
    TetClassPerimeter n ≃ MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tn n) :=
  fullEquivVia (fun G ↦ CondT1 n G ∧ CondT2_T6 G) (fun _ _ ↦ rfl) (fun _ h ↦ h.2)
    (fun C ↦ C.perimeter = n) fun T ↦ ⟨fun hp ↦ ⟨hp, integerTetrahedron_condT2_T6 T⟩, fun h ↦ h.1⟩
/-- Equivalence between proper congruence classes of perimeter `n` and `A₄`-orbits on `Tn n`. -/
noncomputable def tetProperClassPerimeterEquiv (n : ℕ) :
    TetProperClassPerimeter n ≃ MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Tn n) :=
  properEquivVia (fun G ↦ CondT1 n G ∧ CondT2_T6 G) (fun _ _ ↦ rfl)
    (fun σ G ↦ and_congr (condT1_smul_iff n σ G) (condT2_T6_smul_iff σ G)) (fun _ h ↦ h.2)
    (fun C ↦ C.perimeter = n) fun T ↦ ⟨fun hp ↦ ⟨hp, integerTetrahedron_condT2_T6 T⟩, fun h ↦ h.1⟩
/-- Equivalence between full congruence classes of diameter `d` and `S₄`-orbits on `Td d`. -/
noncomputable def tetClassDiameterEquiv (d : ℕ) :
    TetClassDiameter d ≃ MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Td d) :=
  fullEquivVia (fun G ↦ CondT1' d G ∧ CondT2_T6 G) (fun _ _ ↦ rfl) (fun _ h ↦ h.2)
    (fun C ↦ C.diameter = d) fun T ↦ ⟨fun hd ↦ ⟨hd, integerTetrahedron_condT2_T6 T⟩, fun h ↦ h.1⟩
/-- Equivalence between proper congruence classes of diameter `d` and `A₄`-orbits on `Td d`. -/
noncomputable def tetProperClassDiameterEquiv (d : ℕ) :
    TetProperClassDiameter d ≃ MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Td d) :=
  properEquivVia (fun G ↦ CondT1' d G ∧ CondT2_T6 G) (fun _ _ ↦ rfl)
    (fun σ G ↦ and_congr (condT1'_smul_iff d σ G) (condT2_T6_smul_iff σ G)) (fun _ h ↦ h.2)
    (fun C ↦ C.diameter = d) fun T ↦ ⟨fun hd ↦ ⟨hd, integerTetrahedron_condT2_T6 T⟩, fun h ↦ h.1⟩
/-- Equivalence between full congruence classes of perimeter `n` and diameter `d` and `S₄`-orbits
on `Tnd n d`. -/
noncomputable def tetClassPerimDiamEquiv (n d : ℕ) :
    TetClassPerimDiam n d ≃ MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tnd n d) :=
  fullEquivVia (fun G ↦ CondT1 n G ∧ CondT1' d G ∧ CondT2_T6 G) (fun _ _ ↦ rfl) (fun _ h ↦ h.2.2)
    (fun C ↦ C.perimeter = n ∧ C.diameter = d)
    fun T ↦ ⟨fun ⟨hp, hd⟩ ↦ ⟨hp, hd, integerTetrahedron_condT2_T6 T⟩, fun ⟨hp, hd, _⟩ ↦ ⟨hp, hd⟩⟩
/-- Equivalence between proper congruence classes of perimeter `n` and diameter `d` and
`A₄`-orbits on `Tnd n d`. -/
noncomputable def tetProperClassPerimDiamEquiv (n d : ℕ) :
    TetProperClassPerimDiam n d ≃
      MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Tnd n d) :=
  properEquivVia (fun G ↦ CondT1 n G ∧ CondT1' d G ∧ CondT2_T6 G) (fun _ _ ↦ rfl)
    (fun σ G ↦ and_congr (condT1_smul_iff n σ G)
      (and_congr (condT1'_smul_iff d σ G) (condT2_T6_smul_iff σ G)))
    (fun _ h ↦ h.2.2) (fun C ↦ C.perimeter = n ∧ C.diameter = d)
    fun T ↦ ⟨fun ⟨hp, hd⟩ ↦ ⟨hp, hd, integerTetrahedron_condT2_T6 T⟩, fun ⟨hp, hd, _⟩ ↦ ⟨hp, hd⟩⟩

/-! ### 6. Concrete tetrahedral and non-tetrahedral graph witnesses -/

/-- Tri-rectangular integer tetrahedron edge graph `(373, 348, 365, 240, 275, 252)`. -/
@[expose] def triRectGraph : K4EdgeGraph :=
  ⟨373, 348, 365, 240, 275, 252, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem triRectGraph_def : triRectGraph = ⟨373, 348, 365, 240, 275, 252,
    by decide, by decide, by decide, by decide, by decide, by decide⟩ := rfl
@[simp, grind =] theorem triRectGraph_A : triRectGraph.A = 373 := rfl
@[simp, grind =] theorem triRectGraph_B : triRectGraph.B = 348 := rfl
@[simp, grind =] theorem triRectGraph_C : triRectGraph.C = 365 := rfl
@[simp, grind =] theorem triRectGraph_a : triRectGraph.a = 240 := rfl
@[simp, grind =] theorem triRectGraph_b : triRectGraph.b = 275 := rfl
@[simp, grind =] theorem triRectGraph_c : triRectGraph.c = 252 := rfl
@[simp, grind =] theorem triRectGraph_perimeter : triRectGraph.perimeter = 1853 := rfl
@[simp, grind =] theorem triRectGraph_diameter : triRectGraph.diameter = 373 := rfl

private noncomputable def triRectPoints : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 240], !₂[275, 0, 0], !₂[0, 252, 0], !₂[0, 0, 0]]
private lemma triRectPoints_dist_sq (i j : Fin 4) :
    dist (triRectPoints i) (triRectPoints j) ^ 2 = (triRectGraph.edge i j : ℝ) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp [triRectPoints] <;> norm_num
private lemma affineIndependent_triRectPoints : AffineIndependent ℝ triRectPoints := by
  apply affineIndependent_of_simplexOrientDet_ne_zero
  rw [simplexOrientDet_eq_det_sub, Matrix.det_fin_three]; simp [triRectPoints]

/-- Concrete tri-rectangular integer tetrahedron in `ℝ³` with edges `240, 252, 275`. -/
noncomputable def triRectTet : IntegerTetrahedron :=
  ⟨⟨triRectPoints, affineIndependent_triRectPoints⟩, fun i j hij ↦
    ⟨triRectGraph.edge i j, triRectGraph.edge_pos_of_ne hij,
      (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp (triRectPoints_dist_sq i j)⟩⟩
/-- `triRectTet.toK4EdgeGraph` equals `triRectGraph`. -/
theorem triRectTet_toK4EdgeGraph : triRectTet.toK4EdgeGraph = triRectGraph := by
  apply K4EdgeGraph.ext_edge; intro i j; apply Nat.cast_injective (R := ℝ)
  rw [IntegerTetrahedron.toK4EdgeGraph_edge, triRectTet.cast_side_eq_dist]
  exact (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp (triRectPoints_dist_sq i j)
/-- `triRectGraph` belongs to `Tn 1853`. -/
theorem triRectGraph_mem_Tn : CondT1 1853 triRectGraph ∧ CondT2_T6 triRectGraph := by decide

/-- `120°`-rotationally symmetric tetrahedral graph `(275, 275, 275, 365, 365, 365)`. -/
@[expose] def rotSymGraph : K4EdgeGraph :=
  ⟨275, 275, 275, 365, 365, 365, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem rotSymGraph_def : rotSymGraph = ⟨275, 275, 275, 365, 365, 365,
    by decide, by decide, by decide, by decide, by decide, by decide⟩ := rfl
@[simp, grind =] theorem rotSymGraph_A : rotSymGraph.A = 275 := rfl
@[simp, grind =] theorem rotSymGraph_B : rotSymGraph.B = 275 := rfl
@[simp, grind =] theorem rotSymGraph_C : rotSymGraph.C = 275 := rfl
@[simp, grind =] theorem rotSymGraph_a : rotSymGraph.a = 365 := rfl
@[simp, grind =] theorem rotSymGraph_b : rotSymGraph.b = 365 := rfl
@[simp, grind =] theorem rotSymGraph_c : rotSymGraph.c = 365 := rfl
@[simp, grind =] theorem rotSymGraph_perimeter : rotSymGraph.perimeter = 1920 := rfl
@[simp, grind =] theorem rotSymGraph_diameter : rotSymGraph.diameter = 365 := rfl
/-- `rotSymGraph` belongs to `Tn 1920`. -/
theorem rotSymGraph_mem_Tn : CondT1 1920 rotSymGraph ∧ CondT2_T6 rotSymGraph := by decide
/-- `rotSymGraph` is realized by an integer tetrahedron. -/
theorem exists_integerTetrahedron_rotSymGraph :
    ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = rotSymGraph :=
  (exists_integerTetrahedron_iff_T2_T6 rotSymGraph).mpr rotSymGraph_mem_Tn.2

/-- Non-realizable graph `(2, 1, 1, 1, 1, 1)` failing `(T2)` and `(T3)`. -/
@[expose] def nonTriangleGraph : K4EdgeGraph :=
  ⟨2, 1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem nonTriangleGraph_def : nonTriangleGraph = ⟨2, 1, 1, 1, 1, 1,
    by decide, by decide, by decide, by decide, by decide, by decide⟩ := rfl
@[simp, grind =] theorem nonTriangleGraph_A : nonTriangleGraph.A = 2 := rfl
@[simp, grind =] theorem nonTriangleGraph_B : nonTriangleGraph.B = 1 := rfl
@[simp, grind =] theorem nonTriangleGraph_C : nonTriangleGraph.C = 1 := rfl
@[simp, grind =] theorem nonTriangleGraph_a : nonTriangleGraph.a = 1 := rfl
@[simp, grind =] theorem nonTriangleGraph_b : nonTriangleGraph.b = 1 := rfl
@[simp, grind =] theorem nonTriangleGraph_c : nonTriangleGraph.c = 1 := rfl
@[simp, grind =] theorem nonTriangleGraph_perimeter : nonTriangleGraph.perimeter = 7 := rfl
@[simp, grind =] theorem nonTriangleGraph_diameter : nonTriangleGraph.diameter = 2 := rfl
/-- `nonTriangleGraph` fails `(T2)` and `(T3)`, satisfies `(T4)` and `(T5)`, and is not realized
by any integer tetrahedron. -/
theorem nonTriangleGraph_properties :
    ¬ CondT2 nonTriangleGraph ∧ ¬ CondT3 nonTriangleGraph ∧ CondT4 nonTriangleGraph ∧
      CondT5 nonTriangleGraph ∧ ¬ ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = nonTriangleGraph := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [exists_integerTetrahedron_iff_T2_T6]; decide

/-- Non-realizable graph `(7, 7, 7, 4, 4, 4)` satisfying `(T2)`–`(T5)` while failing `(T6)`. -/
@[expose] def nonFoldableGraph : K4EdgeGraph :=
  ⟨7, 7, 7, 4, 4, 4, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem nonFoldableGraph_def : nonFoldableGraph = ⟨7, 7, 7, 4, 4, 4,
    by decide, by decide, by decide, by decide, by decide, by decide⟩ := rfl
@[simp, grind =] theorem nonFoldableGraph_A : nonFoldableGraph.A = 7 := rfl
@[simp, grind =] theorem nonFoldableGraph_B : nonFoldableGraph.B = 7 := rfl
@[simp, grind =] theorem nonFoldableGraph_C : nonFoldableGraph.C = 7 := rfl
@[simp, grind =] theorem nonFoldableGraph_a : nonFoldableGraph.a = 4 := rfl
@[simp, grind =] theorem nonFoldableGraph_b : nonFoldableGraph.b = 4 := rfl
@[simp, grind =] theorem nonFoldableGraph_c : nonFoldableGraph.c = 4 := rfl
@[simp, grind =] theorem nonFoldableGraph_perimeter : nonFoldableGraph.perimeter = 33 := rfl
@[simp, grind =] theorem nonFoldableGraph_diameter : nonFoldableGraph.diameter = 7 := rfl
/-- `nonFoldableGraph` satisfies `(T2)`–`(T5)` while failing `(T6)`, so it is not realized by any
integer tetrahedron. -/
theorem nonFoldableGraph_properties :
    CondT2 nonFoldableGraph ∧ CondT3 nonFoldableGraph ∧ CondT4 nonFoldableGraph ∧
      CondT5 nonFoldableGraph ∧ ¬ CondT6 nonFoldableGraph ∧
      ¬ ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = nonFoldableGraph := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [exists_integerTetrahedron_iff_T2_T6]; decide

end Papers.arxiv_2112_00899
