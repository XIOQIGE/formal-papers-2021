module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Compositions and decompositions of binary relations",
arXiv:2111.06282 (v1), https://arxiv.org/abs/2111.06282. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Rel
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Incidence Matrices and the Semiring of Binary Relations

This module formalizes the incidence-matrix calculus and unitary semiring isomorphism for binary
relations on an arbitrary index type `I` (finite or infinite) from Ivan Chajda and Helmut Länger,
*Compositions and decompositions of binary relations* (`arXiv:2111.06282v1`).

Given any type `I`, we equip `Matrix I I (Fin 2)` with the `{0, 1}`-valued Kronecker delta
`Matrix.kroneckerDelta`, zero matrix `Matrix.boolZero`, identity matrix `Matrix.boolOne`,
entrywise maximum addition `Matrix.boolAdd` (`A ⊕ B`), and supremum-product multiplication
`Matrix.boolMul` (`A ⊙ B`, defined via the complete linear order on `Fin 2` so that arbitrary
possibly infinite index types `I` are supported without finiteness or decidable-equality
hypotheses). For binary relations `R : SetRel I I`, we define the incidence matrix
`SetRel.incidenceMatrix` (`M_R`) and inverse map `SetRel.ofIncidenceMatrix`, prove that
relational composition corresponds to Boolean matrix multiplication, construct the unitary
semiring structures `SetRel.relSemiring` and `Matrix.boolSemiring`, and package `R ↦ M_R` as the
semiring isomorphism `SetRel.incidenceMatrixRingEquiv` together with converse/transpose duality.

## Main declarations

* `Matrix.kroneckerDelta`: Kronecker delta `δ_{ij} : Fin 2` on an arbitrary type `I`.
* `Matrix.boolZero`, `Matrix.boolOne`: zero matrix `M_0 = [0]` and identity matrix
  `M_1 = [δ_{ij}]` in `Matrix I I (Fin 2)`.
* `Matrix.boolAdd`: entrywise maximum `A ⊕ B` on `Matrix I I (Fin 2)`.
* `Matrix.boolMul`: Boolean matrix product `A ⊙ B` with `(A ⊙ B)_{ij} = ⨆ k : I, A_{ik} * B_{kj}`.
* `Matrix.boolMul_assoc`, `Matrix.boolAdd_boolMul`, `Matrix.boolMul_boolAdd`: associativity of `⊙`
  and left/right distributivity over `⊕`.
* `Matrix.boolSemiring`: unitary semiring structure `(Matrix I I (Fin 2), ⊕, ⊙, M_0, M_1)`
  (defined as a `def` rather than a global instance to avoid colliding with `Matrix.add`).
* `SetRel.incidenceMatrix`, `SetRel.ofIncidenceMatrix`, `SetRel.incidenceMatrixEquiv`: the
  incidence matrix `M_R : Matrix I I (Fin 2)` of `R : SetRel I I`, its inverse, and the bundled
  equivalence `SetRel I I ≃ Matrix I I (Fin 2)`.
* `SetRel.incidenceMatrix_comp`: `M_{R ○ S} = M_R ⊙ M_S`.
* `SetRel.incidenceMatrix_inv`: converse/transpose duality `M_{R.inv} = (M_R)ᵀ`.
* `SetRel.relSemiring`: unitary semiring structure `(SetRel I I, ∪, ○, ∅, SetRel.id)`.
* `SetRel.incidenceMatrixRingEquiv`, `SetRel.incidenceMatrixRingEquiv_map_zero_and_one`: the
  bundled semiring isomorphism `R ↦ M_R` from `SetRel.relSemiring I` to `Matrix.boolSemiring I`
  preserving addition, multiplication, zero, and one.

## Source correspondence

* Introductory definitions (`main.tex`, lines 68–92, 113–117): `Matrix.kroneckerDelta`,
  `SetRel.incidenceMatrix`, `Matrix.boolMul`, `Matrix.boolAdd`, `Matrix.boolZero`,
  `Matrix.boolOne`.
* Proposition 1 (`main.tex`, lines 96–111): `SetRel.incidenceMatrix_comp`.
* Theorem 2(i) (`main.tex`, lines 129–132, 140): `SetRel.relSemiring`.
* Theorem 2(ii) (`main.tex`, lines 133–134, 141–151): `SetRel.incidenceMatrix_union`,
  `SetRel.incidenceMatrix_empty`, `SetRel.incidenceMatrix_id`, `Matrix.boolSemiring`,
  `SetRel.incidenceMatrixRingEquiv`, `SetRel.incidenceMatrixRingEquiv_map_zero_and_one`.
* Remark 3 (`main.tex`, lines 154–156): `Matrix.boolMul_assoc`, `Matrix.boolAdd_boolMul`,
  `Matrix.boolMul_boolAdd`.
* Final remark on converse duality (`main.tex`, lines 570–572): `SetRel.incidenceMatrix_inv`,
  `Matrix.transpose_boolAdd`, `Matrix.transpose_boolMul`.
-/

public section

open scoped SetRel

namespace Papers.arxiv_2111_06282

namespace Matrix

private lemma fin2_eq_zero_or_eq_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin2_ne_one_iff_eq_zero {x : Fin 2} : x ≠ 1 ↔ x = 0 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_eq_iff {a b : Fin 2} : a = b ↔ (a = 1 ↔ b = 1) := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma ext_eq_one_iff {I : Type*} {A B : Matrix I I (Fin 2)}
    (h : ∀ i j, A i j = 1 ↔ B i j = 1) : A = B :=
  Matrix.ext fun i j ↦ fin2_eq_iff.mpr (h i j)

private lemma fin2_max_eq_one_iff {a b : Fin 2} : max a b = 1 ↔ a = 1 ∨ b = 1 := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma fin2_max_eq_zero_iff {a b : Fin 2} : max a b = 0 ↔ a = 0 ∧ b = 0 := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma fin2_mul_eq_one_iff {a b : Fin 2} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma fin2_mul_eq_zero_iff {a b : Fin 2} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma fin2_le_one (x : Fin 2) : x ≤ 1 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_zero_le (x : Fin 2) : 0 ≤ x := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_iSup_eq_one_iff {I : Type*} {f : I → Fin 2} :
    (⨆ k : I, f k) = 1 ↔ ∃ k : I, f k = 1 := by
  constructor
  · intro h
    by_contra! hne
    have hle : (⨆ k : I, f k) ≤ 0 := by
      refine iSup_le fun k ↦ ?_
      rw [fin2_ne_one_iff_eq_zero.mp (hne k)]
    rw [h] at hle
    exact absurd hle (by decide)
  · rintro ⟨k, hk⟩
    exact le_antisymm (fin2_le_one _) (hk ▸ le_iSup f k)

private lemma fin2_iSup_eq_zero_iff {I : Type*} {f : I → Fin 2} :
    (⨆ k : I, f k) = 0 ↔ ∀ k : I, f k = 0 := by
  rw [← fin2_ne_one_iff_eq_zero, Ne, fin2_iSup_eq_one_iff]
  push Not
  exact forall_congr' fun _ ↦ fin2_ne_one_iff_eq_zero

/-- The `{0, 1}`-valued Kronecker delta on `I`, equal to `1` when `i = j` and `0` otherwise. -/
noncomputable def kroneckerDelta {I : Type*} (i j : I) : Fin 2 :=
  @ite (Fin 2) (i = j) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `Matrix.kroneckerDelta`. -/
theorem kroneckerDelta_def {I : Type*} (i j : I) :
    kroneckerDelta i j = @ite (Fin 2) (i = j) (Classical.propDecidable _) 1 0 := by
  rfl

/-- On the diagonal `i = j`, `Matrix.kroneckerDelta i i` equals `1`. -/
@[simp]
theorem kroneckerDelta_self {I : Type*} (i : I) : kroneckerDelta i i = 1 := by
  classical
  simp only [kroneckerDelta, ↓reduceIte]

/-- Off the diagonal (`i ≠ j`), `Matrix.kroneckerDelta i j` equals `0`. -/
theorem kroneckerDelta_of_ne {I : Type*} {i j : I} (h : i ≠ j) : kroneckerDelta i j = 0 := by
  classical
  simp only [kroneckerDelta, h, ↓reduceIte]

/-- `Matrix.kroneckerDelta i j` equals `1` if and only if `i = j`. -/
@[simp, grind =]
theorem kroneckerDelta_eq_one_iff {I : Type*} {i j : I} :
    kroneckerDelta i j = 1 ↔ i = j := by
  classical
  by_cases h : i = j
  · subst h
    simp only [kroneckerDelta_self]
  · simp only [kroneckerDelta_of_ne h, h]
    decide

/-- `Matrix.kroneckerDelta i j` equals `0` if and only if `i ≠ j`. -/
@[simp, grind =]
theorem kroneckerDelta_eq_zero_iff {I : Type*} {i j : I} :
    kroneckerDelta i j = 0 ↔ i ≠ j := by
  rw [← fin2_ne_one_iff_eq_zero, Ne, kroneckerDelta_eq_one_iff]

/-- Symmetry of the Kronecker delta: `δ_{ij} = δ_{ji}`. -/
theorem kroneckerDelta_comm {I : Type*} (i j : I) :
    kroneckerDelta i j = kroneckerDelta j i :=
  fin2_eq_iff.mpr (by rw [kroneckerDelta_eq_one_iff, kroneckerDelta_eq_one_iff, eq_comm])

/-- The Boolean zero matrix `M_0 = [0]` in `Matrix I I (Fin 2)`. -/
def boolZero (I : Type*) : Matrix I I (Fin 2) :=
  0

/-- Definitional unfolding of `Matrix.boolZero`. -/
theorem boolZero_def (I : Type*) : boolZero I = (0 : Matrix I I (Fin 2)) := by
  rfl

/-- Every entry of `Matrix.boolZero I` is `0`. -/
@[simp, grind =]
theorem boolZero_apply (I : Type*) (i j : I) : boolZero I i j = 0 := by
  rfl

/-- The Boolean identity matrix `M_1 = [δ_{ij}]` in `Matrix I I (Fin 2)`. -/
noncomputable def boolOne (I : Type*) : Matrix I I (Fin 2) :=
  Matrix.of fun i j ↦ kroneckerDelta i j

/-- Definitional unfolding of `Matrix.boolOne`. -/
theorem boolOne_def (I : Type*) :
    boolOne I = Matrix.of fun i j ↦ kroneckerDelta i j := by
  rfl

/-- Entry `(i, j)` of `Matrix.boolOne I` is `Matrix.kroneckerDelta i j`. -/
@[simp, grind =]
theorem boolOne_apply (I : Type*) (i j : I) : boolOne I i j = kroneckerDelta i j := by
  rfl

/-- Entrywise Boolean matrix addition `A ⊕ B` on `Matrix I I (Fin 2)`, defined by
`(A ⊕ B)_{ij} = max(A_{ij}, B_{ij})`. -/
def boolAdd {I : Type*} (A B : Matrix I I (Fin 2)) : Matrix I I (Fin 2) :=
  Matrix.of fun i j ↦ max (A i j) (B i j)

/-- Definitional unfolding of `Matrix.boolAdd`. -/
theorem boolAdd_def {I : Type*} (A B : Matrix I I (Fin 2)) :
    boolAdd A B = Matrix.of fun i j ↦ max (A i j) (B i j) := by
  rfl

/-- Entry `(i, j)` of `Matrix.boolAdd A B` is `max (A i j) (B i j)`. -/
@[simp, grind =]
theorem boolAdd_apply {I : Type*} (A B : Matrix I I (Fin 2)) (i j : I) :
    boolAdd A B i j = max (A i j) (B i j) := by
  rfl

/-- Entry `(i, j)` of `Matrix.boolAdd A B` equals `1` iff `A i j = 1` or `B i j = 1`. -/
@[grind =]
theorem boolAdd_apply_eq_one_iff {I : Type*} (A B : Matrix I I (Fin 2)) (i j : I) :
    boolAdd A B i j = 1 ↔ A i j = 1 ∨ B i j = 1 :=
  fin2_max_eq_one_iff

/-- Entry `(i, j)` of `Matrix.boolAdd A B` equals `0` iff `A i j = 0` and `B i j = 0`. -/
@[grind =]
theorem boolAdd_apply_eq_zero_iff {I : Type*} (A B : Matrix I I (Fin 2)) (i j : I) :
    boolAdd A B i j = 0 ↔ A i j = 0 ∧ B i j = 0 :=
  fin2_max_eq_zero_iff

/-- Commutativity of `Matrix.boolAdd`. -/
theorem boolAdd_comm {I : Type*} (A B : Matrix I I (Fin 2)) :
    boolAdd A B = boolAdd B A :=
  Matrix.ext fun i j ↦ max_comm (A i j) (B i j)

/-- Associativity of `Matrix.boolAdd`. -/
theorem boolAdd_assoc {I : Type*} (A B C : Matrix I I (Fin 2)) :
    boolAdd (boolAdd A B) C = boolAdd A (boolAdd B C) :=
  Matrix.ext fun i j ↦ max_assoc (A i j) (B i j) (C i j)

/-- Idempotence of `Matrix.boolAdd`: `A ⊕ A = A`. -/
@[simp]
theorem boolAdd_self {I : Type*} (A : Matrix I I (Fin 2)) : boolAdd A A = A :=
  Matrix.ext fun i j ↦ max_self (A i j)

/-- Right identity law for `Matrix.boolAdd` with `Matrix.boolZero`. -/
@[simp]
theorem boolAdd_boolZero {I : Type*} (A : Matrix I I (Fin 2)) :
    boolAdd A (boolZero I) = A :=
  Matrix.ext fun i j ↦ max_eq_left (fin2_zero_le (A i j))

/-- Left identity law for `Matrix.boolAdd` with `Matrix.boolZero`. -/
@[simp]
theorem boolZero_boolAdd {I : Type*} (A : Matrix I I (Fin 2)) :
    boolAdd (boolZero I) A = A :=
  Matrix.ext fun i j ↦ max_eq_right (fin2_zero_le (A i j))

/-- Matrix transposition distributes over `Matrix.boolAdd`. -/
@[simp]
theorem transpose_boolAdd {I : Type*} (A B : Matrix I I (Fin 2)) :
    (boolAdd A B).transpose = boolAdd A.transpose B.transpose := by
  rfl

/-- Boolean matrix multiplication `A ⊙ B` on `Matrix I I (Fin 2)`, defined entrywise by
`(A ⊙ B)_{ij} = ⨆ k : I, A_{ik} * B_{kj}`. -/
noncomputable def boolMul {I : Type*} (A B : Matrix I I (Fin 2)) : Matrix I I (Fin 2) :=
  Matrix.of fun i j ↦ ⨆ k : I, A i k * B k j

/-- Definitional unfolding of `Matrix.boolMul`. -/
theorem boolMul_def {I : Type*} (A B : Matrix I I (Fin 2)) :
    boolMul A B = Matrix.of fun i j ↦ ⨆ k : I, A i k * B k j := by
  rfl

/-- Entry `(i, j)` of `Matrix.boolMul A B` is `⨆ k : I, A i k * B k j`. -/
@[simp, grind =]
theorem boolMul_apply {I : Type*} (A B : Matrix I I (Fin 2)) (i j : I) :
    boolMul A B i j = ⨆ k : I, A i k * B k j := by
  rfl

/-- Entry `(i, j)` of `Matrix.boolMul A B` equals `1` if and only if there exists `k : I` such that
`A i k = 1` and `B k j = 1`. -/
@[grind =]
theorem boolMul_apply_eq_one_iff {I : Type*} (A B : Matrix I I (Fin 2)) (i j : I) :
    boolMul A B i j = 1 ↔ ∃ k : I, A i k = 1 ∧ B k j = 1 := by
  rw [boolMul_apply, fin2_iSup_eq_one_iff]
  exact exists_congr fun k ↦ fin2_mul_eq_one_iff

/-- Entry `(i, j)` of `Matrix.boolMul A B` equals `0` if and only if for every `k : I`, either
`A i k = 0` or `B k j = 0`. -/
@[grind =]
theorem boolMul_apply_eq_zero_iff {I : Type*} (A B : Matrix I I (Fin 2)) (i j : I) :
    boolMul A B i j = 0 ↔ ∀ k : I, A i k = 0 ∨ B k j = 0 := by
  rw [boolMul_apply, fin2_iSup_eq_zero_iff]
  exact forall_congr' fun k ↦ fin2_mul_eq_zero_iff

/-- Associativity of Boolean matrix multiplication `Matrix.boolMul`:
`(A ⊙ B) ⊙ C = A ⊙ (B ⊙ C)`. -/
theorem boolMul_assoc {I : Type*} (A B C : Matrix I I (Fin 2)) :
    boolMul (boolMul A B) C = boolMul A (boolMul B C) := by
  refine ext_eq_one_iff fun i j ↦ ?_
  rw [boolMul_apply_eq_one_iff, boolMul_apply_eq_one_iff]
  constructor
  · rintro ⟨l, hl, hC⟩
    rw [boolMul_apply_eq_one_iff] at hl
    rcases hl with ⟨k, hA, hB⟩
    exact ⟨k, hA, (boolMul_apply_eq_one_iff B C k j).mpr ⟨l, hB, hC⟩⟩
  · rintro ⟨k, hA, hk⟩
    rw [boolMul_apply_eq_one_iff] at hk
    rcases hk with ⟨l, hB, hC⟩
    exact ⟨l, (boolMul_apply_eq_one_iff A B i l).mpr ⟨k, hA, hB⟩, hC⟩

/-- Right distributivity of `Matrix.boolMul` over `Matrix.boolAdd`:
`(A ⊕ B) ⊙ C = (A ⊙ C) ⊕ (B ⊙ C)`. -/
theorem boolAdd_boolMul {I : Type*} (A B C : Matrix I I (Fin 2)) :
    boolMul (boolAdd A B) C = boolAdd (boolMul A C) (boolMul B C) := by
  refine ext_eq_one_iff fun i j ↦ ?_
  rw [boolMul_apply_eq_one_iff, boolAdd_apply_eq_one_iff, boolMul_apply_eq_one_iff,
    boolMul_apply_eq_one_iff]
  constructor
  · rintro ⟨k, hk, hC⟩
    rcases (boolAdd_apply_eq_one_iff A B i k).mp hk with hA | hB
    · exact Or.inl ⟨k, hA, hC⟩
    · exact Or.inr ⟨k, hB, hC⟩
  · rintro (⟨k, hA, hC⟩ | ⟨k, hB, hC⟩)
    · exact ⟨k, (boolAdd_apply_eq_one_iff A B i k).mpr (Or.inl hA), hC⟩
    · exact ⟨k, (boolAdd_apply_eq_one_iff A B i k).mpr (Or.inr hB), hC⟩

/-- Left distributivity of `Matrix.boolMul` over `Matrix.boolAdd`:
`A ⊙ (B ⊕ C) = (A ⊙ B) ⊕ (A ⊙ C)`. -/
theorem boolMul_boolAdd {I : Type*} (A B C : Matrix I I (Fin 2)) :
    boolMul A (boolAdd B C) = boolAdd (boolMul A B) (boolMul A C) := by
  refine ext_eq_one_iff fun i j ↦ ?_
  rw [boolMul_apply_eq_one_iff, boolAdd_apply_eq_one_iff, boolMul_apply_eq_one_iff,
    boolMul_apply_eq_one_iff]
  constructor
  · rintro ⟨k, hA, hk⟩
    rcases (boolAdd_apply_eq_one_iff B C k j).mp hk with hB | hC
    · exact Or.inl ⟨k, hA, hB⟩
    · exact Or.inr ⟨k, hA, hC⟩
  · rintro (⟨k, hA, hB⟩ | ⟨k, hA, hC⟩)
    · exact ⟨k, hA, (boolAdd_apply_eq_one_iff B C k j).mpr (Or.inl hB)⟩
    · exact ⟨k, hA, (boolAdd_apply_eq_one_iff B C k j).mpr (Or.inr hC)⟩

/-- Right multiplicative identity law for `Matrix.boolMul` with `Matrix.boolOne`: `A ⊙ M_1 = A`. -/
@[simp]
theorem boolMul_boolOne {I : Type*} (A : Matrix I I (Fin 2)) :
    boolMul A (boolOne I) = A := by
  refine ext_eq_one_iff fun i j ↦ ?_
  rw [boolMul_apply_eq_one_iff]
  simp only [boolOne_apply, kroneckerDelta_eq_one_iff, exists_eq_right]

/-- Left multiplicative identity law for `Matrix.boolMul` with `Matrix.boolOne`: `M_1 ⊙ A = A`. -/
@[simp]
theorem boolOne_boolMul {I : Type*} (A : Matrix I I (Fin 2)) :
    boolMul (boolOne I) A = A := by
  refine ext_eq_one_iff fun i j ↦ ?_
  rw [boolMul_apply_eq_one_iff]
  simp only [boolOne_apply, kroneckerDelta_eq_one_iff, exists_eq_left']

/-- Right annihilation law for `Matrix.boolMul` with `Matrix.boolZero`: `A ⊙ M_0 = M_0`. -/
@[simp]
theorem boolMul_boolZero {I : Type*} (A : Matrix I I (Fin 2)) :
    boolMul A (boolZero I) = boolZero I := by
  refine ext_eq_one_iff fun i j ↦ ?_
  rw [boolMul_apply_eq_one_iff]
  simp only [boolZero_apply, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, and_false, exists_false]

/-- Left annihilation law for `Matrix.boolMul` with `Matrix.boolZero`: `M_0 ⊙ A = M_0`. -/
@[simp]
theorem boolZero_boolMul {I : Type*} (A : Matrix I I (Fin 2)) :
    boolMul (boolZero I) A = boolZero I := by
  refine ext_eq_one_iff fun i j ↦ ?_
  rw [boolMul_apply_eq_one_iff]
  simp only [boolZero_apply, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, false_and, exists_false]

/-- Matrix transposition reverses Boolean matrix multiplication: `(A ⊙ B)ᵀ = Bᵀ ⊙ Aᵀ`. -/
@[simp]
theorem transpose_boolMul {I : Type*} (A B : Matrix I I (Fin 2)) :
    (boolMul A B).transpose = boolMul B.transpose A.transpose := by
  refine ext_eq_one_iff fun i j ↦ ?_
  rw [Matrix.transpose_apply, boolMul_apply_eq_one_iff, boolMul_apply_eq_one_iff]
  exact exists_congr fun k ↦ by
    rw [Matrix.transpose_apply, Matrix.transpose_apply, and_comm]

/-- The unitary semiring structure `(Matrix I I (Fin 2), ⊕, ⊙, M_0, M_1)` of `{0, 1}`-matrices
indexed by `I`. Declared as a `def` rather than a global `instance` so that it does not conflict
with standard entrywise `Fin 2` addition and matrix multiplication on `Matrix I I (Fin 2)`. -/
@[instance_reducible]
noncomputable def boolSemiring (I : Type*) : Semiring (Matrix I I (Fin 2)) where
  add := boolAdd
  add_assoc := boolAdd_assoc
  zero := boolZero I
  zero_add := boolZero_boolAdd
  add_zero := boolAdd_boolZero
  nsmul n A := Nat.rec (boolZero I) (fun _ acc ↦ boolAdd acc A) n
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  add_comm := boolAdd_comm
  mul := boolMul
  mul_assoc := boolMul_assoc
  one := boolOne I
  one_mul := boolOne_boolMul
  mul_one := boolMul_boolOne
  npow n A := Nat.rec (boolOne I) (fun _ acc ↦ boolMul acc A) n
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl
  natCast n := Nat.rec (boolZero I) (fun _ acc ↦ boolAdd acc (boolOne I)) n
  natCast_zero := by rfl
  natCast_succ _ := by rfl
  zero_mul := boolZero_boolMul
  mul_zero := boolMul_boolZero
  left_distrib := boolMul_boolAdd
  right_distrib := boolAdd_boolMul

/-- Addition in `Matrix.boolSemiring I` is `Matrix.boolAdd`. -/
@[simp]
theorem boolSemiring_add (I : Type*) : (boolSemiring I).add = boolAdd := by
  rfl

/-- Multiplication in `Matrix.boolSemiring I` is `Matrix.boolMul`. -/
@[simp]
theorem boolSemiring_mul (I : Type*) : (boolSemiring I).mul = boolMul := by
  rfl

/-- The additive identity of `Matrix.boolSemiring I` is `Matrix.boolZero I`. -/
@[simp]
theorem boolSemiring_zero (I : Type*) : (boolSemiring I).zero = boolZero I := by
  rfl

/-- The multiplicative identity of `Matrix.boolSemiring I` is `Matrix.boolOne I`. -/
@[simp]
theorem boolSemiring_one (I : Type*) : (boolSemiring I).one = boolOne I := by
  rfl

end Matrix

namespace SetRel

private lemma fin2_eq_zero_or_eq_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin2_ne_one_iff_eq_zero {x : Fin 2} : x ≠ 1 ↔ x = 0 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_eq_iff {a b : Fin 2} : a = b ↔ (a = 1 ↔ b = 1) := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

/-- The `{0, 1}`-valued incidence matrix `M_R : Matrix I I (Fin 2)` of a binary relation
`R : SetRel I I`, with entry `(i, j)` equal to `1` if `(i, j) ∈ R` and `0` otherwise. -/
noncomputable def incidenceMatrix {I : Type*} (R : SetRel I I) : Matrix I I (Fin 2) :=
  Matrix.of fun i j ↦ @ite (Fin 2) ((i, j) ∈ R) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `SetRel.incidenceMatrix`. -/
theorem incidenceMatrix_def {I : Type*} (R : SetRel I I) :
    incidenceMatrix R =
      Matrix.of fun i j ↦ @ite (Fin 2) ((i, j) ∈ R) (Classical.propDecidable _) 1 0 := by
  rfl

/-- If `(i, j) ∈ R`, then entry `(i, j)` of `SetRel.incidenceMatrix R` is `1`. -/
theorem incidenceMatrix_apply_of_mem {I : Type*} {R : SetRel I I} {i j : I} (h : (i, j) ∈ R) :
    incidenceMatrix R i j = 1 := by
  classical
  simp only [incidenceMatrix, Matrix.of_apply, h, ↓reduceIte]

/-- If `(i, j) ∉ R`, then entry `(i, j)` of `SetRel.incidenceMatrix R` is `0`. -/
theorem incidenceMatrix_apply_of_notMem {I : Type*} {R : SetRel I I} {i j : I} (h : (i, j) ∉ R) :
    incidenceMatrix R i j = 0 := by
  classical
  simp only [incidenceMatrix, Matrix.of_apply, h, ↓reduceIte]

/-- Entry `(i, j)` of `SetRel.incidenceMatrix R` equals `1` if and only if `(i, j) ∈ R`. -/
@[simp, grind =]
theorem incidenceMatrix_apply_eq_one_iff {I : Type*} {R : SetRel I I} {i j : I} :
    incidenceMatrix R i j = 1 ↔ (i, j) ∈ R := by
  classical
  by_cases h : (i, j) ∈ R
  · simp only [incidenceMatrix_apply_of_mem h, h]
  · simp only [incidenceMatrix_apply_of_notMem h, h]
    decide

/-- Entry `(i, j)` of `SetRel.incidenceMatrix R` equals `0` if and only if `(i, j) ∉ R`. -/
@[simp, grind =]
theorem incidenceMatrix_apply_eq_zero_iff {I : Type*} {R : SetRel I I} {i j : I} :
    incidenceMatrix R i j = 0 ↔ (i, j) ∉ R := by
  rw [← fin2_ne_one_iff_eq_zero, Ne, incidenceMatrix_apply_eq_one_iff]

/-- The binary relation `SetRel I I` reconstructed from a `{0, 1}`-matrix `A : Matrix I I (Fin 2)`,
consisting of all pairs `p` with `A p.1 p.2 = 1`. -/
def ofIncidenceMatrix {I : Type*} (A : Matrix I I (Fin 2)) : SetRel I I :=
  {p : I × I | A p.1 p.2 = 1}

/-- Definitional unfolding of `SetRel.ofIncidenceMatrix`. -/
theorem ofIncidenceMatrix_def {I : Type*} (A : Matrix I I (Fin 2)) :
    ofIncidenceMatrix A = {p : I × I | A p.1 p.2 = 1} := by
  rfl

/-- Membership characterization for `SetRel.ofIncidenceMatrix`. -/
@[simp, grind =]
theorem mem_ofIncidenceMatrix {I : Type*} {A : Matrix I I (Fin 2)} {i j : I} :
    (i, j) ∈ ofIncidenceMatrix A ↔ A i j = 1 := by
  rfl

/-- Reconstructing a relation from its incidence matrix recovers the original relation. -/
@[simp]
theorem ofIncidenceMatrix_incidenceMatrix {I : Type*} (R : SetRel I I) :
    ofIncidenceMatrix (incidenceMatrix R) = R :=
  Set.ext fun ⟨i, j⟩ ↦ by rw [mem_ofIncidenceMatrix, incidenceMatrix_apply_eq_one_iff]

/-- Taking the incidence matrix of `SetRel.ofIncidenceMatrix A` recovers `A`. -/
@[simp]
theorem incidenceMatrix_ofIncidenceMatrix {I : Type*} (A : Matrix I I (Fin 2)) :
    incidenceMatrix (ofIncidenceMatrix A) = A :=
  Matrix.ext fun i j ↦ fin2_eq_iff.mpr (by
    rw [incidenceMatrix_apply_eq_one_iff, mem_ofIncidenceMatrix])

/-- The incidence-matrix assignment `R ↦ M_R` on `SetRel I I` is injective. -/
theorem incidenceMatrix_injective (I : Type*) : Function.Injective (@incidenceMatrix I) :=
  Function.LeftInverse.injective ofIncidenceMatrix_incidenceMatrix

/-- Two binary relations on `I` have equal incidence matrices if and only if they are equal. -/
@[simp]
theorem incidenceMatrix_inj {I : Type*} {R S : SetRel I I} :
    incidenceMatrix R = incidenceMatrix S ↔ R = S :=
  (incidenceMatrix_injective I).eq_iff

/-- The bijection `R ↦ M_R` between binary relations `SetRel I I` and `{0, 1}`-matrices
`Matrix I I (Fin 2)`. -/
noncomputable def incidenceMatrixEquiv (I : Type*) : SetRel I I ≃ Matrix I I (Fin 2) where
  toFun := incidenceMatrix
  invFun := ofIncidenceMatrix
  left_inv := ofIncidenceMatrix_incidenceMatrix
  right_inv := incidenceMatrix_ofIncidenceMatrix

/-- Forward application of `SetRel.incidenceMatrixEquiv I` is `SetRel.incidenceMatrix`. -/
@[simp]
theorem incidenceMatrixEquiv_apply {I : Type*} (R : SetRel I I) :
    incidenceMatrixEquiv I R = incidenceMatrix R := by
  rfl

/-- Inverse application of `SetRel.incidenceMatrixEquiv I` is `SetRel.ofIncidenceMatrix`. -/
@[simp]
theorem incidenceMatrixEquiv_symm_apply {I : Type*} (A : Matrix I I (Fin 2)) :
    (incidenceMatrixEquiv I).symm A = ofIncidenceMatrix A := by
  rfl

/-- The incidence matrix of the empty relation `∅` is `Matrix.boolZero I`. -/
@[simp]
theorem incidenceMatrix_empty (I : Type*) :
    incidenceMatrix (∅ : SetRel I I) = Matrix.boolZero I :=
  Matrix.ext fun i j ↦ fin2_eq_iff.mpr (by
    rw [incidenceMatrix_apply_eq_one_iff, Matrix.boolZero_apply]
    exact ⟨fun h ↦ False.elim h, fun h ↦ absurd h (by decide)⟩)

/-- The incidence matrix of the diagonal relation `SetRel.id` is `Matrix.boolOne I`. -/
@[simp]
theorem incidenceMatrix_id (I : Type*) :
    incidenceMatrix (SetRel.id : SetRel I I) = Matrix.boolOne I :=
  Matrix.ext fun i j ↦ fin2_eq_iff.mpr (by
    rw [incidenceMatrix_apply_eq_one_iff, _root_.SetRel.mem_id, Matrix.boolOne_apply,
      Matrix.kroneckerDelta_eq_one_iff])

/-- The incidence matrix of a union `R ∪ S` is `Matrix.boolAdd (incidenceMatrix R)
(incidenceMatrix S)`. -/
@[simp]
theorem incidenceMatrix_union {I : Type*} (R S : SetRel I I) :
    incidenceMatrix (R ∪ S) = Matrix.boolAdd (incidenceMatrix R) (incidenceMatrix S) :=
  Matrix.ext fun i j ↦ fin2_eq_iff.mpr (by
    rw [incidenceMatrix_apply_eq_one_iff, Set.mem_union, Matrix.boolAdd_apply_eq_one_iff,
      incidenceMatrix_apply_eq_one_iff, incidenceMatrix_apply_eq_one_iff])

/-- The incidence matrix of the converse relation `R.inv` is the transpose of
`SetRel.incidenceMatrix R`. -/
@[simp]
theorem incidenceMatrix_inv {I : Type*} (R : SetRel I I) :
    incidenceMatrix R.inv = (incidenceMatrix R).transpose :=
  Matrix.ext fun i j ↦ fin2_eq_iff.mpr (by
    rw [incidenceMatrix_apply_eq_one_iff, _root_.SetRel.mem_inv, Matrix.transpose_apply,
      incidenceMatrix_apply_eq_one_iff])

/-- The incidence matrix of the relational composition `R ○ S` equals the Boolean matrix product
`Matrix.boolMul (incidenceMatrix R) (incidenceMatrix S)`. -/
@[simp]
theorem incidenceMatrix_comp {I : Type*} (R S : SetRel I I) :
    incidenceMatrix (R ○ S) = Matrix.boolMul (incidenceMatrix R) (incidenceMatrix S) := by
  refine Matrix.ext fun i j ↦ fin2_eq_iff.mpr ?_
  rw [Matrix.boolMul_apply_eq_one_iff, incidenceMatrix_apply_eq_one_iff, _root_.SetRel.mem_comp]
  exact exists_congr fun k ↦ by
    rw [incidenceMatrix_apply_eq_one_iff, incidenceMatrix_apply_eq_one_iff]

/-- The unitary semiring `(SetRel I I, ∪, ○, ∅, SetRel.id)` of binary relations on `I`. Declared as
a `def` rather than a global `instance` so that `SetRel I I` retains its standard `Set` operations
unambiguously. -/
@[instance_reducible]
def relSemiring (I : Type*) : Semiring (SetRel I I) where
  add := (· ∪ ·)
  add_assoc := Set.union_assoc
  zero := ∅
  zero_add := Set.empty_union
  add_zero := Set.union_empty
  nsmul n R := Nat.rec ∅ (fun _ acc ↦ acc ∪ R) n
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  add_comm := Set.union_comm
  mul := SetRel.comp
  mul_assoc := SetRel.comp_assoc
  one := SetRel.id
  one_mul := SetRel.id_comp
  mul_one := SetRel.comp_id
  npow n R := Nat.rec SetRel.id (fun _ acc ↦ acc ○ R) n
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl
  natCast n := Nat.rec ∅ (fun _ acc ↦ acc ∪ SetRel.id) n
  natCast_zero := by rfl
  natCast_succ _ := by rfl
  zero_mul := SetRel.empty_comp
  mul_zero := SetRel.comp_empty
  left_distrib R S T := Set.ext fun ⟨_, _⟩ ↦
    ⟨fun ⟨k, hR, hST⟩ ↦
        hST.elim (fun hS ↦ Or.inl ⟨k, hR, hS⟩) (fun hT ↦ Or.inr ⟨k, hR, hT⟩),
      fun h ↦
        h.elim (fun ⟨k, hR, hS⟩ ↦ ⟨k, hR, Or.inl hS⟩)
          (fun ⟨k, hR, hT⟩ ↦ ⟨k, hR, Or.inr hT⟩)⟩
  right_distrib R S T := Set.ext fun ⟨_, _⟩ ↦
    ⟨fun ⟨k, hRS, hT⟩ ↦
        hRS.elim (fun hR ↦ Or.inl ⟨k, hR, hT⟩) (fun hS ↦ Or.inr ⟨k, hS, hT⟩),
      fun h ↦
        h.elim (fun ⟨k, hR, hT⟩ ↦ ⟨k, Or.inl hR, hT⟩)
          (fun ⟨k, hS, hT⟩ ↦ ⟨k, Or.inr hS, hT⟩)⟩

/-- Addition in `SetRel.relSemiring I` is set union `(· ∪ ·)`. -/
@[simp]
theorem relSemiring_add (I : Type*) : (relSemiring I).add = (· ∪ ·) := by
  rfl

/-- Multiplication in `SetRel.relSemiring I` is relational composition `SetRel.comp`. -/
@[simp]
theorem relSemiring_mul (I : Type*) : (relSemiring I).mul = SetRel.comp := by
  rfl

/-- The additive identity of `SetRel.relSemiring I` is the empty relation `∅`. -/
@[simp]
theorem relSemiring_zero (I : Type*) : (relSemiring I).zero = ∅ := by
  rfl

/-- The multiplicative identity of `SetRel.relSemiring I` is `SetRel.id`. -/
@[simp]
theorem relSemiring_one (I : Type*) : (relSemiring I).one = SetRel.id := by
  rfl

/-- The incidence-matrix assignment `R ↦ M_R` as a semiring isomorphism from
`SetRel.relSemiring I` to `Matrix.boolSemiring I`. -/
noncomputable def incidenceMatrixRingEquiv (I : Type*) :
    @RingEquiv (SetRel I I) (Matrix I I (Fin 2))
      (relSemiring I).toMul (Matrix.boolSemiring I).toMul
      (relSemiring I).toAdd (Matrix.boolSemiring I).toAdd :=
  @RingEquiv.mk (SetRel I I) (Matrix I I (Fin 2))
    (relSemiring I).toMul (Matrix.boolSemiring I).toMul
    (relSemiring I).toAdd (Matrix.boolSemiring I).toAdd
    (incidenceMatrixEquiv I)
    (fun R S ↦ incidenceMatrix_comp R S)
    (fun R S ↦ incidenceMatrix_union R S)

/-- Forward application of `SetRel.incidenceMatrixRingEquiv I` is `SetRel.incidenceMatrix`. -/
@[simp]
theorem incidenceMatrixRingEquiv_apply {I : Type*} (R : SetRel I I) :
    incidenceMatrixRingEquiv I R = incidenceMatrix R := by
  rfl

/-- Inverse application of `SetRel.incidenceMatrixRingEquiv I` is `SetRel.ofIncidenceMatrix`. -/
@[simp]
theorem incidenceMatrixRingEquiv_symm_apply {I : Type*} (A : Matrix I I (Fin 2)) :
    (@RingEquiv.symm (SetRel I I) (Matrix I I (Fin 2))
      (relSemiring I).toMul (Matrix.boolSemiring I).toMul
      (relSemiring I).toAdd (Matrix.boolSemiring I).toAdd
      (incidenceMatrixRingEquiv I)) A = ofIncidenceMatrix A := by
  rfl

/-- `SetRel.incidenceMatrixRingEquiv I` maps the additive and multiplicative identities `(∅, Δ)` of
`SetRel.relSemiring I` to `(M_0, M_1)` of `Matrix.boolSemiring I`. -/
theorem incidenceMatrixRingEquiv_map_zero_and_one (I : Type*) :
    incidenceMatrixRingEquiv I (relSemiring I).zero = (Matrix.boolSemiring I).zero ∧
      incidenceMatrixRingEquiv I (relSemiring I).one = (Matrix.boolSemiring I).one := by
  simp only [relSemiring_zero, incidenceMatrixRingEquiv_apply, incidenceMatrix_empty,
    Matrix.boolSemiring_zero, relSemiring_one, incidenceMatrix_id, Matrix.boolSemiring_one,
    and_self]

end SetRel

end Papers.arxiv_2111_06282
