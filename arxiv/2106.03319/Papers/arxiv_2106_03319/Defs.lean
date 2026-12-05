module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van The, Le Anh Vinh, "A point-plane
   incidence theorem in matrix rings", arXiv:2106.03319, https://arxiv.org/abs/2106.03319.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Definitions for the Matrix-Ring Point-Plane Incidence Theorem

Core definitions for `arXiv:2106.03319` ("A point-plane incidence theorem in matrix rings" by
Nguyen Van The and Le Anh Vinh), formalized under standard Lean axioms: hyperplanes and lines in
matrix rings, point-hyperplane and point-line incidence counts, sum-product solution counts, the
sum-product digraph `sumProductDigraph`, block-column matrix concatenations `rowBlockMatrix` /
`colBlockMatrix`, common out- and in-neighbor finsets, the auxiliary rank-stratified graphs
`sumProductGraphF` ($\mathcal{G}_{m,k}$), `sumProductGraphH` ($H_{m,k}$), and `sumProductGraphE`
($\mathcal{GP}_{m,k}$), and the solvable matrix-equation rank count
`solvableMatrixRankPairCount` ($\mathcal{T}_{m,k}$).

## Main declarations

- `Papers.arxiv_2106_03319.SumProductVertex`: vertex space `(Fin d → Matrix (Fin n) (Fin n) F) ×
  Matrix (Fin n) (Fin n) F` ($M_n(F)^{d+1}$).
- `Papers.arxiv_2106_03319.hyperplane`, `Papers.arxiv_2106_03319.IsHyperplane`,
  `Papers.arxiv_2106_03319.hyperplane_injective`,
  `Papers.arxiv_2106_03319.hyperplaneIncidenceCount`,
  `Papers.arxiv_2106_03319.pairHyperplaneIncidenceCount`,
  `Papers.arxiv_2106_03319.matrixLine`, `Papers.arxiv_2106_03319.IsMatrixLine`,
  `Papers.arxiv_2106_03319.matrixLine_injective`,
  `Papers.arxiv_2106_03319.incidenceCount`, `Papers.arxiv_2106_03319.pairIncidenceCount`.
- `Papers.arxiv_2106_03319.sumProductCount`: cardinality of solutions to
  `∑ i, A_i B_i = E + F` over `Finset` families.
- `Papers.arxiv_2106_03319.sumProductDigraph`: directed graph on `SumProductVertex d n F` with
  arcs `(A, E) → (B, F')` iff `∑ i, A_i B_i = E + F'`.
- `Papers.arxiv_2106_03319.commonOutNeighbors`, `Papers.arxiv_2106_03319.commonInNeighbors`.
- `Papers.arxiv_2106_03319.rowBlockMatrix`, `Papers.arxiv_2106_03319.colBlockMatrix`,
  `Papers.arxiv_2106_03319.rowBlockMatrix_mul_colBlockMatrix`.
- `Papers.arxiv_2106_03319.sumProductGraphF`, `Papers.arxiv_2106_03319.sumProductGraphH`,
  `Papers.arxiv_2106_03319.sumProductGraphE`,
  `Papers.arxiv_2106_03319.solvableMatrixRankPairCount`.

## Source correspondence

- `main.tex` (`arXiv:2106.03319`):
  - ``: `hyperplane`, `IsHyperplane`, `hyperplaneIncidenceCount`,
    `pairHyperplaneIncidenceCount`, `matrixLine`, `IsMatrixLine`, `incidenceCount`,
    `pairIncidenceCount`.
  - Section 1 (``): `sumProductCount`.
  - Section 2: `commonOutNeighbors`, `commonInNeighbors`.
  - Section 3 (``, ``): `SumProductVertex`,
    `sumProductDigraph`, `solvableMatrixRankPairCount`, `rowBlockMatrix`, `colBlockMatrix`,
    `sumProductGraphF`, `sumProductGraphH`, `sumProductGraphE`.

## Formalization Notes

None in this definitions module (see `README.md#formalization-notes` for paper errata).
-/

public section

namespace Papers.arxiv_2106_03319

open Finset

/-! ### Hyperplanes, Lines, Incidence Counts, and Sum-Product Counts -/

section GeometryAndCounting

variable {d n : ℕ} {F : Type*}

/-- Vertex carrier $M_n(F)^d \times M_n(F) \cong M_n(F)^{d+1}$ for hyperplanes and the
sum-product digraph. -/
abbrev SumProductVertex (d n : ℕ) (F : Type*) : Type _ :=
  (Fin d → Matrix (Fin n) (Fin n) F) × Matrix (Fin n) (Fin n) F

/-- Cardinality of `Matrix (Fin m) (Fin k) F` equals `|F| ^ (m * k)`. -/
theorem card_fin_matrix [Fintype F] (m k : ℕ) :
    Fintype.card (Matrix (Fin m) (Fin k) F) = Fintype.card F ^ (m * k) := by
  change Fintype.card (Fin m → Fin k → F) = Fintype.card F ^ (m * k)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    mul_comm k m]

/-- Cardinality of `SumProductVertex d n F` equals `(|F| ^ ((d + 1) * n ^ 2))`. -/
theorem card_sumProductVertex [Fintype F] :
    Fintype.card (SumProductVertex d n F) = Fintype.card F ^ ((d + 1) * n ^ 2) := by
  rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_fin_matrix, ← pow_mul, ← pow_add, sq]
  congr 1
  ring

/-- The hyperplane in $M_n(F)^{d+1}$ formed by `A : Fin d → Matrix (Fin n) (Fin n) F` and
`B : Matrix (Fin n) (Fin n) F`: the set of points `(X, Y)` satisfying
`∑ i, A i * X i + B = Y`. -/
def hyperplane [Semiring F] (A : Fin d → Matrix (Fin n) (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Set (SumProductVertex d n F) :=
  {p | (∑ i : Fin d, A i * p.1 i) + B = p.2}

lemma hyperplane_def [Semiring F] (A : Fin d → Matrix (Fin n) (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) :
    hyperplane A B = {p | (∑ i : Fin d, A i * p.1 i) + B = p.2} := by
  unfold hyperplane; rfl

@[simp, grind =]
theorem mem_hyperplane_iff [Semiring F] {A : Fin d → Matrix (Fin n) (Fin n) F}
    {B : Matrix (Fin n) (Fin n) F} {X : Fin d → Matrix (Fin n) (Fin n) F}
    {Y : Matrix (Fin n) (Fin n) F} :
    (X, Y) ∈ hyperplane A B ↔ (∑ i : Fin d, A i * X i) + B = Y := by
  unfold hyperplane; rfl

/-- Parameterizing a hyperplane by `(A, B)` over any ring `F` is injective. -/
theorem hyperplane_injective [Ring F] :
    Function.Injective (fun p : (Fin d → Matrix (Fin n) (Fin n) F) × Matrix (Fin n) (Fin n) F ↦
      hyperplane p.1 p.2) := by
  classical
  rintro ⟨A, B⟩ ⟨A', B'⟩ h
  dsimp only at h
  have hB : B = B' := by
    have h0 : ((fun _ : Fin d ↦ (0 : Matrix (Fin n) (Fin n) F)), B) ∈ hyperplane A B := by simp
    rw [h, mem_hyperplane_iff] at h0
    simpa using h0.symm
  subst hB
  have hA : A = A' := by
    ext i r c
    let X : Fin d → Matrix (Fin n) (Fin n) F := fun j ↦ if j = i then 1 else 0
    have hmem : (X, A i + B) ∈ hyperplane A B := by
      rw [mem_hyperplane_iff, Finset.sum_eq_single i]
      · simp [X]
      · intro j _ hji; simp [X, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h, mem_hyperplane_iff] at hmem
    have hsum : (∑ j : Fin d, A' j * X j) = A' i := by
      rw [Finset.sum_eq_single i]
      · simp [X]
      · intro j _ hji; simp [X, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, add_left_inj] at hmem
    exact congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M r c) hmem.symm
  exact Prod.ext hA rfl

/-- Predicate identifying subsets of $M_n(F)^{d+1}$ that are hyperplanes
`∑ i, A i * X i + B = Y`. -/
def IsHyperplane [Semiring F] (S : Set (SumProductVertex d n F)) : Prop :=
  ∃ (A : Fin d → Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin n) F), S = hyperplane A B

lemma isHyperplane_def [Semiring F] (S : Set (SumProductVertex d n F)) :
    IsHyperplane S = ∃ (A : Fin d → Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin n) F),
      S = hyperplane A B := by
  unfold IsHyperplane; rfl

@[simp, grind =]
theorem isHyperplane_iff [Semiring F] {S : Set (SumProductVertex d n F)} :
    IsHyperplane S ↔ ∃ (A : Fin d → Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin n) F),
      S = hyperplane A B := by
  unfold IsHyperplane; rfl

/-- Point-hyperplane incidence count between a finite set of points `P` and a finite set of
hyperplanes `H` in $M_n(F)^{d+1}$. -/
noncomputable def hyperplaneIncidenceCount
    (P : Finset (SumProductVertex d n F))
    (H : Finset (Set (SumProductVertex d n F))) : ℕ := by
  classical
  exact ((P ×ˢ H).filter fun ph ↦ ph.1 ∈ ph.2).card

lemma hyperplaneIncidenceCount_def
    (P : Finset (SumProductVertex d n F))
    (H : Finset (Set (SumProductVertex d n F)))
    [DecidablePred fun ph : SumProductVertex d n F × Set (SumProductVertex d n F) ↦
      ph.1 ∈ ph.2] :
    hyperplaneIncidenceCount P H = ((P ×ˢ H).filter fun ph ↦ ph.1 ∈ ph.2).card := by
  classical
  unfold hyperplaneIncidenceCount
  congr 1; ext ph; simp

/-- Point-hyperplane incidence count indexed directly by parameter pairs `(A, B)` of hyperplanes
`∑ i, A i * X i + B = Y`. -/
noncomputable def pairHyperplaneIncidenceCount [Semiring F]
    (P H : Finset (SumProductVertex d n F)) : ℕ := by
  classical
  exact ((P ×ˢ H).filter fun p ↦ (∑ i : Fin d, p.2.1 i * p.1.1 i) + p.2.2 = p.1.2).card

lemma pairHyperplaneIncidenceCount_def [Semiring F]
    (P H : Finset (SumProductVertex d n F))
    [DecidableEq (Matrix (Fin n) (Fin n) F)] :
    pairHyperplaneIncidenceCount P H =
      ((P ×ˢ H).filter fun p ↦ (∑ i : Fin d, p.2.1 i * p.1.1 i) + p.2.2 = p.1.2).card := by
  classical
  unfold pairHyperplaneIncidenceCount
  congr 1; ext p; simp

/-- For a set of parameter pairs `H₀`, `hyperplaneIncidenceCount P (H₀.image fun q ↦ hyperplane
q.1 q.2)` agrees with `pairHyperplaneIncidenceCount P H₀` over any ring `F`. -/
theorem hyperplaneIncidenceCount_image_hyperplane [Ring F]
    (P H₀ : Finset (SumProductVertex d n F)) :
    hyperplaneIncidenceCount P (H₀.image fun q ↦ hyperplane q.1 q.2) =
      pairHyperplaneIncidenceCount P H₀ := by
  classical
  rw [hyperplaneIncidenceCount_def, pairHyperplaneIncidenceCount_def]
  symm
  refine Finset.card_bij (fun p _ ↦ (p.1, hyperplane p.2.1 p.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hmem.1.1, Finset.mem_image.mpr ⟨y, hmem.1.2, rfl⟩⟩, ?_⟩
    rw [mem_hyperplane_iff]
    exact hmem.2
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    exact Prod.ext hx (hyperplane_injective hy)
  · rintro ⟨x, S⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    obtain ⟨y, hyH, rfl⟩ := Finset.mem_image.mp hmem.1.2
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.1.1, hyH⟩, ?_⟩, rfl⟩
    exact mem_hyperplane_iff.mp hmem.2

/-- A line in $M_n(F) \times M_n(F)$ formed by `A, B : Matrix (Fin n) (Fin n) F`: the set of
points `(X, Y)` satisfying `A * X + B = Y` (the `d = 1` case of `hyperplane`). -/
def matrixLine [Semiring F] (A B : Matrix (Fin n) (Fin n) F) :
    Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :=
  {p | A * p.1 + B = p.2}

lemma matrixLine_def [Semiring F] (A B : Matrix (Fin n) (Fin n) F) :
    matrixLine A B = {p | A * p.1 + B = p.2} := by
  unfold matrixLine; rfl

@[simp, grind =]
theorem mem_matrixLine_iff [Semiring F] {A B X Y : Matrix (Fin n) (Fin n) F} :
    (X, Y) ∈ matrixLine A B ↔ A * X + B = Y := by
  unfold matrixLine; rfl

/-- Predicate identifying subsets of $M_n(F) \times M_n(F)$ that are matrix lines `A * X + B = Y`.
-/
def IsMatrixLine [Semiring F]
    (S : Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)) : Prop :=
  ∃ A B : Matrix (Fin n) (Fin n) F, S = matrixLine A B

lemma isMatrixLine_def [Semiring F]
    (S : Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)) :
    IsMatrixLine S = ∃ A B : Matrix (Fin n) (Fin n) F, S = matrixLine A B := by
  unfold IsMatrixLine; rfl

@[simp, grind =]
theorem isMatrixLine_iff [Semiring F]
    {S : Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)} :
    IsMatrixLine S ↔ ∃ A B : Matrix (Fin n) (Fin n) F, S = matrixLine A B := by
  unfold IsMatrixLine; rfl

/-- Two pairs `(A, B)` and `(A', B')` define the same matrix line `A * X + B = Y` if and only if
they are equal. -/
theorem matrixLine_injective [Ring F] :
    Function.Injective (fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ↦
      matrixLine p.1 p.2) := by
  rintro ⟨A, B⟩ ⟨A', B'⟩ h
  dsimp only at h
  have h0 : ((0 : Matrix (Fin n) (Fin n) F), B) ∈ matrixLine A B := by simp
  rw [h, mem_matrixLine_iff, mul_zero, zero_add] at h0
  subst h0
  have h1 : ((1 : Matrix (Fin n) (Fin n) F), A + B') ∈ matrixLine A B' := by simp
  rw [h, mem_matrixLine_iff, mul_one, add_left_inj] at h1
  exact Prod.ext h1.symm rfl

/-- Point-line incidence count `I(\mathcal{P}, \mathcal{L})` between a finite set of points `P`
and a finite set of lines `L` in $M_n(F) \times M_n(F)$. -/
noncomputable def incidenceCount
    (P : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (L : Finset (Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))) : ℕ := by
  classical
  exact ((P ×ˢ L).filter fun pl ↦ pl.1 ∈ pl.2).card

lemma incidenceCount_def
    (P : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (L : Finset (Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)))
    [DecidablePred fun pl :
        (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) ×
          Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) ↦ pl.1 ∈ pl.2] :
    incidenceCount P L = ((P ×ˢ L).filter fun pl ↦ pl.1 ∈ pl.2).card := by
  classical
  unfold incidenceCount
  congr 1; ext pl; simp

/-- Point-line incidence count indexed directly by parameter pairs `(A, B)` of lines
`A * X + B = Y`. -/
noncomputable def pairIncidenceCount [Semiring F]
    (P L : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)) : ℕ := by
  classical
  exact ((P ×ˢ L).filter fun p ↦ p.2.1 * p.1.1 + p.2.2 = p.1.2).card

lemma pairIncidenceCount_def [Semiring F]
    (P L : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    [DecidableEq (Matrix (Fin n) (Fin n) F)] :
    pairIncidenceCount P L =
      ((P ×ˢ L).filter fun p ↦ p.2.1 * p.1.1 + p.2.2 = p.1.2).card := by
  classical
  unfold pairIncidenceCount
  congr 1; ext p; simp

/-- For a set of parameter pairs `L₀`, `incidenceCount P (L₀.image fun q ↦ matrixLine q.1 q.2)`
agrees with `pairIncidenceCount P L₀` over any ring `F`. -/
theorem incidenceCount_image_matrixLine [Ring F]
    (P L₀ : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)) :
    incidenceCount P (L₀.image fun q ↦ matrixLine q.1 q.2) = pairIncidenceCount P L₀ := by
  classical
  rw [incidenceCount_def, pairIncidenceCount_def]
  symm
  refine Finset.card_bij (fun p _ ↦ (p.1, matrixLine p.2.1 p.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hmem.1.1, Finset.mem_image.mpr ⟨y, hmem.1.2, rfl⟩⟩, ?_⟩
    rw [mem_matrixLine_iff]
    exact hmem.2
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    exact Prod.ext hx (matrixLine_injective hy)
  · rintro ⟨x, S⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    obtain ⟨y, hyL, rfl⟩ := Finset.mem_image.mp hmem.1.2
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.1.1, hyL⟩, ?_⟩, rfl⟩
    exact mem_matrixLine_iff.mp hmem.2

/-- Number of solutions `(A, B, E, F')` with `A i ∈ \mathcal{A}_i`, `B i ∈ \mathcal{B}_i`,
`E ∈ \mathcal{E}`, `F' ∈ \mathcal{F}` to the sum-product equation
`A_1 B_1 + ⋯ + A_d B_d = E + F'`. -/
noncomputable def sumProductCount [Semiring F]
    (A B : Fin d → Finset (Matrix (Fin n) (Fin n) F))
    (E Fset : Finset (Matrix (Fin n) (Fin n) F)) : ℕ := by
  classical
  exact (((Fintype.piFinset A ×ˢ E) ×ˢ (Fintype.piFinset B ×ˢ Fset)).filter
    fun p ↦ ∑ i : Fin d, p.1.1 i * p.2.1 i = p.1.2 + p.2.2).card

lemma sumProductCount_def [DecidableEq F] [Semiring F]
    (A B : Fin d → Finset (Matrix (Fin n) (Fin n) F))
    (E Fset : Finset (Matrix (Fin n) (Fin n) F)) :
    sumProductCount A B E Fset =
      (((Fintype.piFinset A ×ˢ E) ×ˢ (Fintype.piFinset B ×ˢ Fset)).filter
        fun p ↦ ∑ i : Fin d, p.1.1 i * p.2.1 i = p.1.2 + p.2.2).card := by
  classical
  unfold sumProductCount
  congr 1; ext p; simp

end GeometryAndCounting

/-! ### Sum-Product Digraph and Common Neighborhoods -/

section SumProductDigraph

variable {d n : ℕ} {F : Type*}

/-- The sum-product digraph `G = (V, E)` on `V = SumProductVertex d n F` with a directed edge from
`(A, E)` to `(B, F')` if and only if `∑ i : Fin d, A i * B i = E + F'`. -/
def sumProductDigraph (d n : ℕ) (F : Type*) [Semiring F] :
    Digraph (SumProductVertex d n F) where
  Adj u v := ∑ i : Fin d, u.1 i * v.1 i = u.2 + v.2

lemma sumProductDigraph_def (d n : ℕ) (F : Type*) [Semiring F] :
    sumProductDigraph d n F = ⟨fun u v ↦ ∑ i : Fin d, u.1 i * v.1 i = u.2 + v.2⟩ := by
  unfold sumProductDigraph; rfl

@[simp, grind =]
theorem sumProductDigraph_adj [Semiring F] (u v : SumProductVertex d n F) :
    (sumProductDigraph d n F).Adj u v ↔ ∑ i : Fin d, u.1 i * v.1 i = u.2 + v.2 := by
  unfold sumProductDigraph; rfl

/-- Decidability of adjacency in `sumProductDigraph d n F` when `F` has decidable equality. -/
instance instDecidableRelSumProductDigraph [Semiring F] [DecidableEq F] :
    DecidableRel (sumProductDigraph d n F).Adj :=
  fun u v ↦ decidable_of_iff (∑ i : Fin d, u.1 i * v.1 i = u.2 + v.2)
    (sumProductDigraph_adj u v).symm

/-- `sumProductCount A B E Fset` equals the number of interedges in `sumProductDigraph d n F`
between `Fintype.piFinset A ×ˢ E` and `Fintype.piFinset B ×ˢ Fset`. -/
theorem sumProductCount_eq_card_interedges [Semiring F]
    (A B : Fin d → Finset (Matrix (Fin n) (Fin n) F))
    (E Fset : Finset (Matrix (Fin n) (Fin n) F)) :
    sumProductCount A B E Fset =
      #((sumProductDigraph d n F).interedges
        (Fintype.piFinset A ×ˢ E) (Fintype.piFinset B ×ˢ Fset)) := by
  classical
  rw [sumProductCount_def, (sumProductDigraph d n F).interedges_def]
  simp only [Rel.interedges, sumProductDigraph_adj]

/-- Common out-neighbors `N⁺(x, y)` of two vertices `x, y` in a finite digraph `D`: vertices `z`
with arcs `x → z` and `y → z`. -/
noncomputable def commonOutNeighbors {V : Type*} [Fintype V] (D : Digraph V) (x y : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ D.Adj x z ∧ D.Adj y z

lemma commonOutNeighbors_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (x y : V) :
    commonOutNeighbors D x y = Finset.univ.filter fun z ↦ D.Adj x z ∧ D.Adj y z := by
  classical
  unfold commonOutNeighbors
  congr 1

@[simp, grind =]
theorem mem_commonOutNeighbors {V : Type*} [Fintype V] {D : Digraph V} {x y z : V} :
    z ∈ commonOutNeighbors D x y ↔ D.Adj x z ∧ D.Adj y z := by
  classical
  unfold commonOutNeighbors
  simp

/-- Common in-neighbors `N⁻(x, y)` of two vertices `x, y` in a finite digraph `D`: vertices `z`
with arcs `z → x` and `z → y`. -/
noncomputable def commonInNeighbors {V : Type*} [Fintype V] (D : Digraph V) (x y : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ D.Adj z x ∧ D.Adj z y

lemma commonInNeighbors_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (x y : V) :
    commonInNeighbors D x y = Finset.univ.filter fun z ↦ D.Adj z x ∧ D.Adj z y := by
  classical
  unfold commonInNeighbors
  congr 1

@[simp, grind =]
theorem mem_commonInNeighbors {V : Type*} [Fintype V] {D : Digraph V} {x y z : V} :
    z ∈ commonInNeighbors D x y ↔ D.Adj z x ∧ D.Adj z y := by
  classical
  unfold commonInNeighbors
  simp

end SumProductDigraph

/-! ### Block-Column Matrices and Auxiliary Rank Graphs -/

section BlockMatricesAndAuxGraphs

variable {d n : ℕ} {F : Type*}

/-- Horizontal concatenation `(A₀ | A₁ | ⋯ | A_{d-1})` of `d` square `n × n` matrices into an
`n × (d * n)` matrix indexed by `Fin n` and `Fin d × Fin n`. -/
def rowBlockMatrix (A : Fin d → Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin d × Fin n) F :=
  Matrix.of fun r p ↦ A p.1 r p.2

lemma rowBlockMatrix_def (A : Fin d → Matrix (Fin n) (Fin n) F) :
    rowBlockMatrix A = Matrix.of fun r p ↦ A p.1 r p.2 := by
  unfold rowBlockMatrix; rfl

@[simp, grind =]
theorem rowBlockMatrix_apply (A : Fin d → Matrix (Fin n) (Fin n) F) (r : Fin n)
    (p : Fin d × Fin n) : rowBlockMatrix A r p = A p.1 r p.2 := by
  unfold rowBlockMatrix; rfl

/-- Vertical concatenation `(B₀ᵀ | ⋯ | B_{d-1}ᵀ)ᵀ` of `d` square `n × n` matrices into a
`(d * n) × n` matrix indexed by `Fin d × Fin n` and `Fin n`. -/
def colBlockMatrix (B : Fin d → Matrix (Fin n) (Fin n) F) :
    Matrix (Fin d × Fin n) (Fin n) F :=
  Matrix.of fun p c ↦ B p.1 p.2 c

lemma colBlockMatrix_def (B : Fin d → Matrix (Fin n) (Fin n) F) :
    colBlockMatrix B = Matrix.of fun p c ↦ B p.1 p.2 c := by
  unfold colBlockMatrix; rfl

@[simp, grind =]
theorem colBlockMatrix_apply (B : Fin d → Matrix (Fin n) (Fin n) F) (p : Fin d × Fin n)
    (c : Fin n) : colBlockMatrix B p c = B p.1 p.2 c := by
  unfold colBlockMatrix; rfl

/-- `rowBlockMatrix` is injective on tuples of matrices. -/
theorem rowBlockMatrix_injective : Function.Injective (rowBlockMatrix (d := d) (n := n) (F := F)) :=
  fun _ _ h ↦ funext fun i ↦ Matrix.ext fun r c ↦
    congrArg (fun M : Matrix (Fin n) (Fin d × Fin n) F ↦ M r (i, c)) h

/-- `colBlockMatrix` is injective on tuples of matrices. -/
theorem colBlockMatrix_injective : Function.Injective (colBlockMatrix (d := d) (n := n) (F := F)) :=
  fun _ _ h ↦ funext fun i ↦ Matrix.ext fun r c ↦
    congrArg (fun M : Matrix (Fin d × Fin n) (Fin n) F ↦ M (i, r) c) h

/-- Every `n × (d * n)` matrix `M` equals `rowBlockMatrix A` for a unique `d`-tuple `A`. -/
def rowBlockEquiv (d n : ℕ) (F : Type*) :
    (Fin d → Matrix (Fin n) (Fin n) F) ≃ Matrix (Fin n) (Fin d × Fin n) F where
  toFun := rowBlockMatrix
  invFun M i := Matrix.of fun r c ↦ M r (i, c)
  left_inv A := by ext i r c; simp
  right_inv M := by ext r p; simp

@[simp]
theorem rowBlockEquiv_apply (A : Fin d → Matrix (Fin n) (Fin n) F) :
    rowBlockEquiv d n F A = rowBlockMatrix A := by
  unfold rowBlockEquiv; rfl

@[simp]
theorem rowBlockEquiv_symm_apply (M : Matrix (Fin n) (Fin d × Fin n) F) (i : Fin d)
    (r c : Fin n) : (rowBlockEquiv d n F).symm M i r c = M r (i, c) := by
  unfold rowBlockEquiv; rfl

/-- Every `(d * n) × n` matrix `X` equals `colBlockMatrix B` for a unique `d`-tuple `B`. -/
def colBlockEquiv (d n : ℕ) (F : Type*) :
    (Fin d → Matrix (Fin n) (Fin n) F) ≃ Matrix (Fin d × Fin n) (Fin n) F where
  toFun := colBlockMatrix
  invFun X i := Matrix.of fun r c ↦ X (i, r) c
  left_inv B := by ext i r c; simp
  right_inv X := by ext p c; simp

@[simp]
theorem colBlockEquiv_apply (B : Fin d → Matrix (Fin n) (Fin n) F) :
    colBlockEquiv d n F B = colBlockMatrix B := by
  unfold colBlockEquiv; rfl

@[simp]
theorem colBlockEquiv_symm_apply (X : Matrix (Fin d × Fin n) (Fin n) F) (i : Fin d)
    (r c : Fin n) : (colBlockEquiv d n F).symm X i r c = X (i, r) c := by
  unfold colBlockEquiv; rfl

/-- Subtraction distributes over `rowBlockMatrix`. -/
@[simp]
theorem rowBlockMatrix_sub [Sub F] (A A' : Fin d → Matrix (Fin n) (Fin n) F) :
    rowBlockMatrix (A - A') = rowBlockMatrix A - rowBlockMatrix A' := by
  ext r p; simp

/-- Negation commutes with `rowBlockMatrix`. -/
@[simp]
theorem rowBlockMatrix_neg [Neg F] (A : Fin d → Matrix (Fin n) (Fin n) F) :
    rowBlockMatrix (-A) = -rowBlockMatrix A := by
  ext r p; simp

/-- Matrix product `rowBlockMatrix A * colBlockMatrix B` equals the matrix sum
`∑ i : Fin d, A i * B i`. -/
@[simp]
theorem rowBlockMatrix_mul_colBlockMatrix [Semiring F]
    (A B : Fin d → Matrix (Fin n) (Fin n) F) :
    rowBlockMatrix A * colBlockMatrix B = ∑ i : Fin d, A i * B i := by
  ext r c
  simp only [Matrix.mul_apply, rowBlockMatrix_apply, colBlockMatrix_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

/-- Adjacency relation for the rank-difference graph $\mathcal{G}_{m,k}$ (`F_{m,k}`):
two vertices `(A, E)` and `(A', E')` are adjacent iff `rowBlockMatrix (A - A')` has rank `m` and
`E - E'` has rank `k`. -/
noncomputable def sumProductGraphF [Field F] (d n m k : ℕ) :
    Digraph (SumProductVertex d n F) where
  Adj u v := (rowBlockMatrix (u.1 - v.1)).rank = m ∧ (u.2 - v.2).rank = k

lemma sumProductGraphF_def [Field F] (d n m k : ℕ) :
    sumProductGraphF (F := F) d n m k =
      ⟨fun u v ↦ (rowBlockMatrix (u.1 - v.1)).rank = m ∧ (u.2 - v.2).rank = k⟩ := by
  unfold sumProductGraphF; rfl

@[simp, grind =]
theorem sumProductGraphF_adj [Field F] {d n m k : ℕ} {u v : SumProductVertex d n F} :
    (sumProductGraphF (F := F) d n m k).Adj u v ↔
      (rowBlockMatrix (u.1 - v.1)).rank = m ∧ (u.2 - v.2).rank = k := by
  unfold sumProductGraphF; rfl

/-- Adjacency relation for the unsolvable rank-difference graph $H_{m,k}$:
`rowBlockMatrix (A - A')` has rank `m`, `E - E'` has rank `k`, and the augmented matrix
`(rowBlockMatrix (A - A') | E - E')` has rank strictly greater than `m`. -/
noncomputable def sumProductGraphH [Field F] (d n m k : ℕ) :
    Digraph (SumProductVertex d n F) where
  Adj u v :=
    (rowBlockMatrix (u.1 - v.1)).rank = m ∧
      (u.2 - v.2).rank = k ∧
      m < (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank

lemma sumProductGraphH_def [Field F] (d n m k : ℕ) :
    sumProductGraphH (F := F) d n m k =
      ⟨fun u v ↦
        (rowBlockMatrix (u.1 - v.1)).rank = m ∧
          (u.2 - v.2).rank = k ∧
          m < (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank⟩ := by
  unfold sumProductGraphH; rfl

@[simp, grind =]
theorem sumProductGraphH_adj [Field F] {d n m k : ℕ} {u v : SumProductVertex d n F} :
    (sumProductGraphH (F := F) d n m k).Adj u v ↔
      (rowBlockMatrix (u.1 - v.1)).rank = m ∧
        (u.2 - v.2).rank = k ∧
        m < (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank := by
  unfold sumProductGraphH; rfl

/-- Adjacency relation for the solvable rank-difference graph $\mathcal{GP}_{m,k}$ (`E_{m,k}`):
`rowBlockMatrix (A - A')` has rank `m`, `E - E'` has rank `k`, and the augmented matrix
`(rowBlockMatrix (A - A') | E - E')` has rank `m`. -/
noncomputable def sumProductGraphE [Field F] (d n m k : ℕ) :
    Digraph (SumProductVertex d n F) where
  Adj u v :=
    (rowBlockMatrix (u.1 - v.1)).rank = m ∧
      (u.2 - v.2).rank = k ∧
      (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank = m

lemma sumProductGraphE_def [Field F] (d n m k : ℕ) :
    sumProductGraphE (F := F) d n m k =
      ⟨fun u v ↦
        (rowBlockMatrix (u.1 - v.1)).rank = m ∧
          (u.2 - v.2).rank = k ∧
          (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank = m⟩ := by
  unfold sumProductGraphE; rfl

@[simp, grind =]
theorem sumProductGraphE_adj [Field F] {d n m k : ℕ} {u v : SumProductVertex d n F} :
    (sumProductGraphE (F := F) d n m k).Adj u v ↔
      (rowBlockMatrix (u.1 - v.1)).rank = m ∧
        (u.2 - v.2).rank = k ∧
        (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank = m := by
  unfold sumProductGraphE; rfl

/-- Count $\mathcal{T}_{m,k}$ of pairs `(M, C)` with `M : Matrix (Fin m₀) (Fin t) F`,
`C : Matrix (Fin m₀) (Fin m₀) F`, `M.rank = m`, `C.rank = k`, such that `M * Z = C` admits a
solution `Z : Matrix (Fin t) (Fin m₀) F`. -/
noncomputable def solvableMatrixRankPairCount (F : Type*) [Field F] [Fintype F]
    (m₀ t m k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Matrix (Fin m₀) (Fin t) F × Matrix (Fin m₀) (Fin m₀) F)).filter
    fun p ↦ p.1.rank = m ∧ p.2.rank = k ∧
      ∃ Z : Matrix (Fin t) (Fin m₀) F, (p.1 * Z : Matrix (Fin m₀) (Fin m₀) F) = p.2).card

lemma solvableMatrixRankPairCount_def (F : Type*) [Field F] [Fintype F]
    (m₀ t m k : ℕ)
    [DecidablePred fun p : Matrix (Fin m₀) (Fin t) F × Matrix (Fin m₀) (Fin m₀) F ↦
      p.1.rank = m ∧ p.2.rank = k ∧
        ∃ Z : Matrix (Fin t) (Fin m₀) F, (p.1 * Z : Matrix (Fin m₀) (Fin m₀) F) = p.2] :
    solvableMatrixRankPairCount F m₀ t m k =
      ((Finset.univ : Finset (Matrix (Fin m₀) (Fin t) F × Matrix (Fin m₀) (Fin m₀) F)).filter
        fun p ↦ p.1.rank = m ∧ p.2.rank = k ∧
          ∃ Z : Matrix (Fin t) (Fin m₀) F,
            (p.1 * Z : Matrix (Fin m₀) (Fin m₀) F) = p.2).card := by
  classical
  unfold solvableMatrixRankPairCount
  congr 1
  ext p
  simp

end BlockMatricesAndAuxGraphs

end Papers.arxiv_2106_03319
