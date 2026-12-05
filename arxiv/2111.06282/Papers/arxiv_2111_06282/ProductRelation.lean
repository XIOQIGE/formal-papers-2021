module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Compositions and decompositions of binary relations",
arXiv:2111.06282 (v1), https://arxiv.org/abs/2111.06282. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2111_06282.IncidenceSemiring

/-!
# Cartesian Products of Binary Relations and Their Incidence Matrices

This module formalizes the Cartesian product of an arbitrary family of binary relations over
possibly distinct base sets, the infimum formula for the incidence matrix of a product relation,
its specialization to binary Cartesian products, and the concrete `2 × 3` worked example from
Ivan Chajda and Helmut Länger, *Compositions and decompositions of binary relations*
(`arXiv:2111.06282v1`).

Given an arbitrary index type `K` and a family of binary relations `R : ∀ k : K, SetRel (I k) (I k)`
on base types `I k`, the product relation `SetRel.piRel R` on `∀ k : K, I k` relates `i` to `j`
precisely when `(i k, j k) ∈ R k` for all `k : K`. Using the complete linear order on `Fin 2`, we
prove `SetRel.incidenceMatrix_piRel` without finiteness, nonemptiness, or decidable-equality
assumptions: entry `(i, j)` of `SetRel.incidenceMatrix (SetRel.piRel R)` equals the infimum
`⨅ k : K, SetRel.incidenceMatrix (R k) (i k) (j k)`. We also provide the binary Cartesian product
relation `SetRel.prodRel` on `I × J` with `SetRel.incidenceMatrix_prodRel` expressing its incidence
matrix via `min`, and formalize the worked example on `Fin 2` and `Fin 3` together with its
lexicographically reindexed `6 × 6` incidence matrix.

## Main declarations

* `SetRel.piRel`: Cartesian product `∏ k : K, R k` of a family of binary relations
  `R : ∀ k : K, SetRel (I k) (I k)` on `∀ k : K, I k`.
* `SetRel.mem_piRel`: membership characterization `(i, j) ∈ piRel R ↔ ∀ k : K, (i k, j k) ∈ R k`.
* `SetRel.incidenceMatrix_piRel`: entry `(i, j)` of `incidenceMatrix (piRel R)` equals
  `⨅ k : K, incidenceMatrix (R k) (i k) (j k)`.
* `SetRel.prodRel`: binary Cartesian product `R × S : SetRel (I × J) (I × J)` of `R : SetRel I I`
  and `S : SetRel J J`.
* `SetRel.mem_prodRel`: membership characterization for `SetRel.prodRel`.
* `SetRel.incidenceMatrix_prodRel`: entry `(p, q)` of `incidenceMatrix (prodRel R S)` equals
  `min (incidenceMatrix R p.1 q.1) (incidenceMatrix S p.2 q.2)`.
* `SetRel.prodExampleR`, `SetRel.prodExampleS`, `SetRel.prodExampleT`, `SetRel.prodExampleOrder`:
  concrete relations on `Fin 2`, `Fin 3`, and `Fin 2 × Fin 3` and the lexicographic bijection
  `Fin 6 ≃ Fin 2 × Fin 3`.
* `SetRel.incidenceMatrix_prodExampleR`, `SetRel.incidenceMatrix_prodExampleS`,
  `SetRel.prodExampleT_eq`, `SetRel.incidenceMatrix_prodExampleT_submatrix`,
  `SetRel.incidenceMatrix_prodExampleT_submatrix_apply_eq_one_iff`,
  `SetRel.incidenceMatrix_prodExampleT_submatrix_apply_eq_zero_iff`: explicit characterizations of
  the factor incidence matrices, product relation, and reindexed `6 × 6` incidence matrix.

## Source correspondence

* Product of an arbitrary family of binary relations (`main.tex`, lines 220–223): `SetRel.piRel`,
  `SetRel.piRel_def`, `SetRel.mem_piRel`.
* Unlabelled theorem on the incidence matrix of a product relation (`main.tex`, lines 225–246):
  `SetRel.incidenceMatrix_piRel`, together with binary specialization `SetRel.prodRel`,
  `SetRel.prodRel_def`, `SetRel.mem_prodRel`, `SetRel.incidenceMatrix_prodRel`.
* Unlabelled worked example on `{1, 2} × {1, 2, 3}` (`main.tex`, lines 248–284):
  `SetRel.prodExampleR`, `SetRel.prodExampleS`, `SetRel.prodExampleT`, `SetRel.prodExampleOrder`,
  `SetRel.incidenceMatrix_prodExampleR`, `SetRel.incidenceMatrix_prodExampleS`,
  `SetRel.prodExampleT_eq`, `SetRel.prodExampleOrder_values`,
  `SetRel.incidenceMatrix_prodExampleT_submatrix`,
  `SetRel.incidenceMatrix_prodExampleT_submatrix_apply_eq_one_iff`,
  `SetRel.incidenceMatrix_prodExampleT_submatrix_apply_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2111_06282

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

private lemma fin2_le_one (x : Fin 2) : x ≤ 1 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_min_eq_one_iff {a b : Fin 2} : min a b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma fin2_iInf_eq_one_iff {K : Type*} {f : K → Fin 2} :
    (⨅ k : K, f k) = 1 ↔ ∀ k : K, f k = 1 := by
  constructor
  · intro h k
    have hle : (⨅ k' : K, f k') ≤ f k := iInf_le f k
    rw [h] at hle
    exact le_antisymm (fin2_le_one (f k)) hle
  · intro h
    refine le_antisymm (fin2_le_one _) (le_iInf fun k ↦ ?_)
    rw [h k]

private lemma ite_one_zero_eq_one_iff {P : Prop} [Decidable P] :
    (if P then (1 : Fin 2) else 0) = 1 ↔ P := by
  split_ifs with h
  · simp only [h]
  · simp only [h]
    decide

/-! ### Arbitrary Cartesian products of binary relations -/

/-- The Cartesian product of a family of binary relations `R : ∀ k : K, SetRel (I k) (I k)` on the
dependent product type `∀ k : K, I k`, consisting of pairs `(i, j)` with `(i k, j k) ∈ R k` for
every `k : K`. -/
def piRel {K : Type*} {I : K → Type*} (R : ∀ k : K, SetRel (I k) (I k)) :
    SetRel (∀ k : K, I k) (∀ k : K, I k) :=
  {p | ∀ k : K, (p.1 k, p.2 k) ∈ R k}

/-- Definitional unfolding of `SetRel.piRel`. -/
theorem piRel_def {K : Type*} {I : K → Type*} (R : ∀ k : K, SetRel (I k) (I k)) :
    piRel R = {p | ∀ k : K, (p.1 k, p.2 k) ∈ R k} := by
  rfl

/-- A pair `(i, j)` belongs to `SetRel.piRel R` if and only if `(i k, j k) ∈ R k` for every
`k : K`. -/
@[simp, grind =]
theorem mem_piRel {K : Type*} {I : K → Type*} {R : ∀ k : K, SetRel (I k) (I k)}
    {i j : ∀ k : K, I k} :
    (i, j) ∈ piRel R ↔ ∀ k : K, (i k, j k) ∈ R k := by
  rfl

/-- Entry `(i, j)` of the incidence matrix of the product relation `SetRel.piRel R` equals the
infimum `⨅ k : K, SetRel.incidenceMatrix (R k) (i k) (j k)` in `Fin 2`. -/
@[simp, grind =]
theorem incidenceMatrix_piRel {K : Type*} {I : K → Type*} (R : ∀ k : K, SetRel (I k) (I k))
    (i j : ∀ k : K, I k) :
    incidenceMatrix (piRel R) i j = ⨅ k : K, incidenceMatrix (R k) (i k) (j k) := by
  refine fin2_eq_iff.mpr ?_
  rw [incidenceMatrix_apply_eq_one_iff, mem_piRel, fin2_iInf_eq_one_iff]
  exact forall_congr' fun k ↦ incidenceMatrix_apply_eq_one_iff.symm

/-! ### Binary Cartesian product specialization -/

/-- The binary Cartesian product of relations `R : SetRel I I` and `S : SetRel J J`, defined on
`I × J` by relating `p` to `q` when `(p.1, q.1) ∈ R` and `(p.2, q.2) ∈ S`. -/
def prodRel {I J : Type*} (R : SetRel I I) (S : SetRel J J) : SetRel (I × J) (I × J) :=
  {p | (p.1.1, p.2.1) ∈ R ∧ (p.1.2, p.2.2) ∈ S}

/-- Definitional unfolding of `SetRel.prodRel`. -/
theorem prodRel_def {I J : Type*} (R : SetRel I I) (S : SetRel J J) :
    prodRel R S = {p | (p.1.1, p.2.1) ∈ R ∧ (p.1.2, p.2.2) ∈ S} := by
  rfl

/-- A pair `(p, q)` belongs to `SetRel.prodRel R S` if and only if `(p.1, q.1) ∈ R` and
`(p.2, q.2) ∈ S`. -/
@[simp, grind =]
theorem mem_prodRel {I J : Type*} {R : SetRel I I} {S : SetRel J J} {p q : I × J} :
    (p, q) ∈ prodRel R S ↔ (p.1, q.1) ∈ R ∧ (p.2, q.2) ∈ S := by
  rfl

/-- Entry `(p, q)` of the incidence matrix of `SetRel.prodRel R S` equals the minimum of entry
`(p.1, q.1)` of `SetRel.incidenceMatrix R` and entry `(p.2, q.2)` of `SetRel.incidenceMatrix S`. -/
@[simp, grind =]
theorem incidenceMatrix_prodRel {I J : Type*} (R : SetRel I I) (S : SetRel J J) (p q : I × J) :
    incidenceMatrix (prodRel R S) p q =
      min (incidenceMatrix R p.1 q.1) (incidenceMatrix S p.2 q.2) := by
  refine fin2_eq_iff.mpr ?_
  rw [incidenceMatrix_apply_eq_one_iff, mem_prodRel, fin2_min_eq_one_iff,
    incidenceMatrix_apply_eq_one_iff, incidenceMatrix_apply_eq_one_iff]

/-! ### Worked concrete example on `Fin 2` and `Fin 3` -/

/-- Concrete binary relation `{(0, 0), (1, 0)}` on `Fin 2` (representing `{(1, 1), (2, 1)}` on
`{1, 2}`). -/
def prodExampleR : SetRel (Fin 2) (Fin 2) :=
  {(0, 0), (1, 0)}

/-- Definitional unfolding of `SetRel.prodExampleR`. -/
theorem prodExampleR_def : prodExampleR = ({(0, 0), (1, 0)} : SetRel (Fin 2) (Fin 2)) := by
  rfl

/-- Membership characterization for `SetRel.prodExampleR`. -/
@[simp, grind =]
theorem mem_prodExampleR {i j : Fin 2} :
    (i, j) ∈ prodExampleR ↔ (i, j) = (0, 0) ∨ (i, j) = (1, 0) := by
  simp only [prodExampleR, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Entry `(i, j)` of `SetRel.incidenceMatrix SetRel.prodExampleR` equals `1` if and only if
`(i, j)` is `(0, 0)` or `(1, 0)`. -/
@[grind =]
theorem incidenceMatrix_prodExampleR_apply_eq_one_iff (i j : Fin 2) :
    incidenceMatrix prodExampleR i j = 1 ↔ (i, j) = (0, 0) ∨ (i, j) = (1, 0) := by
  rw [incidenceMatrix_apply_eq_one_iff, mem_prodExampleR]

/-- Entry `(i, j)` of `SetRel.incidenceMatrix SetRel.prodExampleR` equals `0` if and only if
`(i, j)` is `(0, 1)` or `(1, 1)`. -/
@[grind =]
theorem incidenceMatrix_prodExampleR_apply_eq_zero_iff (i j : Fin 2) :
    incidenceMatrix prodExampleR i j = 0 ↔ (i, j) = (0, 1) ∨ (i, j) = (1, 1) := by
  rw [← fin2_ne_one_iff_eq_zero, Ne, incidenceMatrix_prodExampleR_apply_eq_one_iff]
  exact (by decide : ∀ a b : Fin 2, ¬((a, b) = (0, 0) ∨ (a, b) = (1, 0)) ↔
    (a, b) = (0, 1) ∨ (a, b) = (1, 1)) i j

/-- Explicit `2 × 2` matrix representation of `SetRel.incidenceMatrix SetRel.prodExampleR`, having
first column `1` and second column `0`. -/
theorem incidenceMatrix_prodExampleR :
    incidenceMatrix prodExampleR =
      Matrix.of fun (i j : Fin 2) ↦ if (i, j) = (0, 0) ∨ (i, j) = (1, 0) then 1 else 0 := by
  refine Matrix.ext fun i j ↦ fin2_eq_iff.mpr ?_
  rw [incidenceMatrix_prodExampleR_apply_eq_one_iff, Matrix.of_apply, ite_one_zero_eq_one_iff]

/-- Concrete binary relation `{(2, 1), (2, 2)}` on `Fin 3` (representing `{(3, 2), (3, 3)}` on
`{1, 2, 3}`). -/
def prodExampleS : SetRel (Fin 3) (Fin 3) :=
  {(2, 1), (2, 2)}

/-- Definitional unfolding of `SetRel.prodExampleS`. -/
theorem prodExampleS_def : prodExampleS = ({(2, 1), (2, 2)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- Membership characterization for `SetRel.prodExampleS`. -/
@[simp, grind =]
theorem mem_prodExampleS {i j : Fin 3} :
    (i, j) ∈ prodExampleS ↔ (i, j) = (2, 1) ∨ (i, j) = (2, 2) := by
  simp only [prodExampleS, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Entry `(i, j)` of `SetRel.incidenceMatrix SetRel.prodExampleS` equals `1` if and only if
`(i, j)` is `(2, 1)` or `(2, 2)`. -/
@[grind =]
theorem incidenceMatrix_prodExampleS_apply_eq_one_iff (i j : Fin 3) :
    incidenceMatrix prodExampleS i j = 1 ↔ (i, j) = (2, 1) ∨ (i, j) = (2, 2) := by
  rw [incidenceMatrix_apply_eq_one_iff, mem_prodExampleS]

/-- Entry `(i, j)` of `SetRel.incidenceMatrix SetRel.prodExampleS` equals `0` if and only if
`(i, j)` is neither `(2, 1)` nor `(2, 2)`. -/
@[grind =]
theorem incidenceMatrix_prodExampleS_apply_eq_zero_iff (i j : Fin 3) :
    incidenceMatrix prodExampleS i j = 0 ↔ (i, j) ≠ (2, 1) ∧ (i, j) ≠ (2, 2) := by
  rw [← fin2_ne_one_iff_eq_zero, Ne, incidenceMatrix_prodExampleS_apply_eq_one_iff, not_or]

/-- Explicit `3 × 3` matrix representation of `SetRel.incidenceMatrix SetRel.prodExampleS`, having
`1` at `(2, 1)` and `(2, 2)` and `0` elsewhere. -/
theorem incidenceMatrix_prodExampleS :
    incidenceMatrix prodExampleS =
      Matrix.of fun (i j : Fin 3) ↦ if (i, j) = (2, 1) ∨ (i, j) = (2, 2) then 1 else 0 := by
  refine Matrix.ext fun i j ↦ fin2_eq_iff.mpr ?_
  rw [incidenceMatrix_prodExampleS_apply_eq_one_iff, Matrix.of_apply, ite_one_zero_eq_one_iff]

/-- Concrete binary product relation `SetRel.prodRel SetRel.prodExampleR SetRel.prodExampleS` on
`Fin 2 × Fin 3`. -/
def prodExampleT : SetRel (Fin 2 × Fin 3) (Fin 2 × Fin 3) :=
  prodRel prodExampleR prodExampleS

/-- Definitional unfolding of `SetRel.prodExampleT`. -/
theorem prodExampleT_def : prodExampleT = prodRel prodExampleR prodExampleS := by
  rfl

/-- Explicit four-element enumeration of the product relation `SetRel.prodExampleT` on
`Fin 2 × Fin 3`. -/
theorem prodExampleT_eq :
    prodExampleT =
      {((0, 2), (0, 1)), ((0, 2), (0, 2)), ((1, 2), (0, 1)), ((1, 2), (0, 2))} := by
  ext ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
  rw [prodExampleT_def, mem_prodRel, mem_prodExampleR, mem_prodExampleS]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact (by decide : ∀ (a₁ b₁ : Fin 2) (a₂ b₂ : Fin 3),
    (((a₁, b₁) = (0, 0) ∨ (a₁, b₁) = (1, 0)) ∧
      ((a₂, b₂) = (2, 1) ∨ (a₂, b₂) = (2, 2))) ↔
      ((a₁, a₂), (b₁, b₂)) = ((0, 2), (0, 1)) ∨ ((a₁, a₂), (b₁, b₂)) = ((0, 2), (0, 2)) ∨
        ((a₁, a₂), (b₁, b₂)) = ((1, 2), (0, 1)) ∨
        ((a₁, a₂), (b₁, b₂)) = ((1, 2), (0, 2))) p₁ q₁ p₂ q₂

/-- Membership characterization for `SetRel.prodExampleT`. -/
@[simp, grind =]
theorem mem_prodExampleT {p q : Fin 2 × Fin 3} :
    (p, q) ∈ prodExampleT ↔
      (p, q) = ((0, 2), (0, 1)) ∨ (p, q) = ((0, 2), (0, 2)) ∨
        (p, q) = ((1, 2), (0, 1)) ∨ (p, q) = ((1, 2), (0, 2)) := by
  rw [prodExampleT_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The lexicographic bijection `Fin 6 ≃ Fin 2 × Fin 3` enumerating `Fin 2 × Fin 3` in row-major
order `0 ↦ (0, 0)`, `1 ↦ (0, 1)`, `2 ↦ (0, 2)`, `3 ↦ (1, 0)`, `4 ↦ (1, 1)`, `5 ↦ (1, 2)`. -/
def prodExampleOrder : Fin 6 ≃ Fin 2 × Fin 3 :=
  (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6).symm

/-- Definitional unfolding of `SetRel.prodExampleOrder`. -/
theorem prodExampleOrder_def :
    prodExampleOrder = (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6).symm := by
  rfl

/-- Forward application of `SetRel.prodExampleOrder` decomposes `r : Fin 6` into quotient and
remainder modulo `3`. -/
@[simp]
theorem prodExampleOrder_apply (r : Fin 6) :
    prodExampleOrder r =
      (⟨r.1 / 3, by omega⟩, ⟨r.1 % 3, Nat.mod_lt r.1 (by decide)⟩) := by
  rfl

/-- Inverse application of `SetRel.prodExampleOrder` is `finProdFinEquiv`. -/
@[simp]
theorem prodExampleOrder_symm_apply (p : Fin 2 × Fin 3) :
    prodExampleOrder.symm p = finProdFinEquiv p := by
  rfl

/-- Explicit values of `SetRel.prodExampleOrder` on all six indices `0, 1, 2, 3, 4, 5 : Fin 6`. -/
theorem prodExampleOrder_values :
    prodExampleOrder 0 = (0, 0) ∧
      prodExampleOrder 1 = (0, 1) ∧
      prodExampleOrder 2 = (0, 2) ∧
      prodExampleOrder 3 = (1, 0) ∧
      prodExampleOrder 4 = (1, 1) ∧
      prodExampleOrder 5 = (1, 2) := by
  decide

/-- Under the lexicographic reindexing `SetRel.prodExampleOrder : Fin 6 ≃ Fin 2 × Fin 3`, the
`6 × 6` incidence matrix of `SetRel.prodExampleT` has entry `1` precisely at `(2, 1)`, `(2, 2)`,
`(5, 1)`, and `(5, 2)`. -/
@[grind =]
theorem incidenceMatrix_prodExampleT_submatrix_apply_eq_one_iff (r c : Fin 6) :
    (incidenceMatrix prodExampleT).submatrix prodExampleOrder prodExampleOrder r c = 1 ↔
      (r, c) = (2, 1) ∨ (r, c) = (2, 2) ∨ (r, c) = (5, 1) ∨ (r, c) = (5, 2) := by
  rw [Matrix.submatrix_apply, prodExampleT_def, incidenceMatrix_prodRel, fin2_min_eq_one_iff,
    incidenceMatrix_prodExampleR_apply_eq_one_iff, incidenceMatrix_prodExampleS_apply_eq_one_iff]
  exact (by decide : ∀ a b : Fin 6,
    ((((prodExampleOrder a).1, (prodExampleOrder b).1) = (0, 0) ∨
        ((prodExampleOrder a).1, (prodExampleOrder b).1) = (1, 0)) ∧
      (((prodExampleOrder a).2, (prodExampleOrder b).2) = (2, 1) ∨
        ((prodExampleOrder a).2, (prodExampleOrder b).2) = (2, 2))) ↔
      (a, b) = (2, 1) ∨ (a, b) = (2, 2) ∨ (a, b) = (5, 1) ∨ (a, b) = (5, 2)) r c

/-- Under the lexicographic reindexing `SetRel.prodExampleOrder : Fin 6 ≃ Fin 2 × Fin 3`, the
`6 × 6` incidence matrix of `SetRel.prodExampleT` has entry `0` everywhere outside `(2, 1)`,
`(2, 2)`, `(5, 1)`, and `(5, 2)`. -/
@[grind =]
theorem incidenceMatrix_prodExampleT_submatrix_apply_eq_zero_iff (r c : Fin 6) :
    (incidenceMatrix prodExampleT).submatrix prodExampleOrder prodExampleOrder r c = 0 ↔
      (r, c) ≠ (2, 1) ∧ (r, c) ≠ (2, 2) ∧ (r, c) ≠ (5, 1) ∧ (r, c) ≠ (5, 2) := by
  rw [← fin2_ne_one_iff_eq_zero, Ne, incidenceMatrix_prodExampleT_submatrix_apply_eq_one_iff]
  push Not
  rfl

/-- Explicit `6 × 6` matrix formula for `(SetRel.incidenceMatrix SetRel.prodExampleT).submatrix
SetRel.prodExampleOrder SetRel.prodExampleOrder`, equal to `1` at `(2, 1)`, `(2, 2)`, `(5, 1)`,
`(5, 2)` and `0` everywhere else. -/
theorem incidenceMatrix_prodExampleT_submatrix :
    (incidenceMatrix prodExampleT).submatrix prodExampleOrder prodExampleOrder =
      Matrix.of fun (r c : Fin 6) ↦
        if (r, c) = (2, 1) ∨ (r, c) = (2, 2) ∨ (r, c) = (5, 1) ∨ (r, c) = (5, 2) then 1
        else 0 := by
  refine Matrix.ext fun r c ↦ fin2_eq_iff.mpr ?_
  rw [incidenceMatrix_prodExampleT_submatrix_apply_eq_one_iff, Matrix.of_apply,
    ite_one_zero_eq_one_iff]

end SetRel

end Papers.arxiv_2111_06282
