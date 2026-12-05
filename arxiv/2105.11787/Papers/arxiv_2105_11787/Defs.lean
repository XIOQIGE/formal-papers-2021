module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songpon Sriwongsa and Pawaton Kaemawichanurat, "Quasi-strongly regular graphs of grade three with
diameter two", arXiv:2105.11787 (v1), https://arxiv.org/abs/2105.11787. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.QuasiStronglyRegular

/-!
# Extremal Graphs and Core Definitions for Grade-3 SQSR Graphs (`arXiv:2105.11787v1`)

Defines the concrete extremal graphs `Papers.arxiv_2105_11787.sqsrG1` (on `Fin 11`) and
`Papers.arxiv_2105_11787.sqsrG2`
(on `Fin 12`) from Figures 1 and 2 of Sriwongsa and Kaemawichanurat (*Quasi-strongly regular graphs
of grade three with diameter two*, `SQSR.tex`, `fig1.tex`,
`fig2.tex`), proves that `sqsrG1` is `SQSR(11, 4, 0; 3, 2, 1)` (isomorphic to the circulant graph
`circulant11OneThree`) and `sqsrG2` is `SQSR(12, 4, 0; 3, 2, 1)`, and provides neighborhood
partition, double-counting, and triangle-freeness lemmas used throughout the upper- and lower-bound
characterizations.

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThreeTuple`, `Papers.arxiv_2105_11787.sqsrG1`,
  `Papers.arxiv_2105_11787.sqsrG2`:
  the parameter tuple `![k - 1, k - 2, k - 3]` and explicit extremal graphs on `Fin 11` and
  `Fin 12`.
- `Papers.arxiv_2105_11787.isSQSRWith_sqsrG1`, `Papers.arxiv_2105_11787.sqsrG1IsoCirculant`,
  `Papers.arxiv_2105_11787.isSQSRWith_sqsrG2`: exact parameter verification and circulant
  isomorphism.
- `Papers.arxiv_2105_11787.sqsrGradeThree_ediam_eq_two`: diameter `2` for `SQSR(n, k, 0; k - 1, k
  - 2, k - 3)`
  when `k ≥ 4`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_sum_counts`,
  `Papers.arxiv_2105_11787.sqsrGradeThree_sum_weighted_counts`,
  `Papers.arxiv_2105_11787.sqsrGradeThree_sum_coeff_counts`: Goldberg's counting identities and
  `t₁ + 2 * t₂ + 3 * t₃ = k * (n - 2 * k)`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_indep_neighborFinset`,
  `Papers.arxiv_2105_11787.sqsrGradeThree_nadj_of_commonNeighbor`,
  `Papers.arxiv_2105_11787.sqsrGradeThree_card_neighbor_inter_nonNeighbor`,
  `Papers.arxiv_2105_11787.sqsrGradeThree_sum_edges_neighbor_nonNeighbor`,
  `Papers.arxiv_2105_11787.sum_card_neighborFinset_inter_eq`:
  neighborhood independence (`a = 0`), bipartite double counting, and the `k * (k - 1)`
  edge-count identity.

## Source correspondence

From `SQSR.tex`:
- Section 1 (Introduction): `sqsrGradeThree_ediam_eq_two`, `sqsrGradeThree_connected`.
- Section 2 (`fig1.tex` ``, `fig2.tex` ``): `sqsrG1`, `sqsrG1IsoCirculant`,
  `isSQSRWith_sqsrG1`, `sqsrG2`, `isSQSRWith_sqsrG2`.
- Section 3 (``): Proposition 1 (``: `sqsrGradeThree_sum_counts`,
  ``: `sqsrGradeThree_sum_weighted_counts`), linear combination (``,
  ``: `sqsrGradeThree_sum_coeff_counts`), and Subsection 3.2 Lemma 5 (``:
  `sqsrGradeThree_sum_edges_neighbor_nonNeighbor`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

/-- The grade-3 non-adjacent common-neighbor parameter tuple `(k - 1, k - 2, k - 3)` of
`SQSR(n, k, 0; k - 1, k - 2, k - 3)`. -/
def sqsrGradeThreeTuple (k : ℕ) : Fin 3 → ℕ := ![k - 1, k - 2, k - 3]

/-- Definitional unfolding of `Papers.arxiv_2105_11787.sqsrGradeThreeTuple`. -/
theorem sqsrGradeThreeTuple_def (k : ℕ) :
    sqsrGradeThreeTuple k = ![k - 1, k - 2, k - 3] :=
  rfl

@[simp, grind =]
theorem sqsrGradeThreeTuple_zero (k : ℕ) : sqsrGradeThreeTuple k 0 = k - 1 := rfl

@[simp, grind =]
theorem sqsrGradeThreeTuple_one (k : ℕ) : sqsrGradeThreeTuple k 1 = k - 2 := rfl

@[simp, grind =]
theorem sqsrGradeThreeTuple_two (k : ℕ) : sqsrGradeThreeTuple k 2 = k - 3 := rfl

/-- Lower bound `k - 3 ≤ sqsrGradeThreeTuple k i` for every index `i : Fin 3`. -/
theorem le_sqsrGradeThreeTuple (k : ℕ) (i : Fin 3) : k - 3 ≤ sqsrGradeThreeTuple k i := by
  fin_cases i <;> simp <;> omega

/-- Upper bound `sqsrGradeThreeTuple k i ≤ k - 1` for every index `i : Fin 3`. -/
theorem sqsrGradeThreeTuple_le (k : ℕ) (i : Fin 3) : sqsrGradeThreeTuple k i ≤ k - 1 := by
  fin_cases i <;> simp <;> omega

/-- Injectivity of `sqsrGradeThreeTuple k` for `k ≥ 3`. -/
theorem sqsrGradeThreeTuple_injective {k : ℕ} (hk : 3 ≤ k) :
    Function.Injective (sqsrGradeThreeTuple k) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

private lemma isRegularOfDegree_iff_forall_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.IsRegularOfDegree k ↔ ∀ v : V, (Finset.univ.filter fun w ↦ G.Adj v w).card = k := by
  classical
  refine forall_congr' fun v ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  simp [neighborFinset_def]

private lemma card_commonNeighbors_eq_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) =
      (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext w
  simp [mem_commonNeighbors]

/-- Symmetric adjacency Boolean predicate on `Fin 11` for the `11`-vertex extremal graph `sqsrG1`.
Vertices `0..10` correspond to the planar coordinates `0 = (-6,-2)`, `1 = (-4,1)`, `2 = (-4,-1)`,
`3 = (-4,-3)`, `4 = (-4,-5)`, `5 = (-2,3)`, `6 = (0,2)`, `7 = (-2,-7)`, `8 = (0,-6)`,
`9 = (2,1)`, `10 = (2,-5)`. -/
def sqsrG1Rel (i j : Fin 11) : Bool :=
  let a := min i.1 j.1
  let b := max i.1 j.1
  (a == 0 && (b == 1 || b == 2 || b == 3 || b == 4)) ||
  (a == 1 && (b == 5 || b == 6 || b == 9)) ||
  (a == 2 && (b == 5 || b == 6 || b == 7)) ||
  (a == 3 && (b == 5 || b == 7 || b == 10)) ||
  (a == 4 && (b == 7 || b == 8 || b == 10)) ||
  (a == 5 && b == 8) ||
  (a == 6 && (b == 8 || b == 10)) ||
  (a == 7 && b == 9) ||
  (a == 8 && b == 9) ||
  (a == 9 && b == 10)

/-- Definitional unfolding of `Papers.arxiv_2105_11787.sqsrG1Rel`. -/
theorem sqsrG1Rel_def (i j : Fin 11) :
    sqsrG1Rel i j =
      (let a := min i.1 j.1
       let b := max i.1 j.1
       (a == 0 && (b == 1 || b == 2 || b == 3 || b == 4)) ||
       (a == 1 && (b == 5 || b == 6 || b == 9)) ||
       (a == 2 && (b == 5 || b == 6 || b == 7)) ||
       (a == 3 && (b == 5 || b == 7 || b == 10)) ||
       (a == 4 && (b == 7 || b == 8 || b == 10)) ||
       (a == 5 && b == 8) ||
       (a == 6 && (b == 8 || b == 10)) ||
       (a == 7 && b == 9) ||
       (a == 8 && b == 9) ||
       (a == 9 && b == 10)) :=
  rfl

/-- The `11`-vertex extremal `SQSR(11, 4, 0; 3, 2, 1)` graph on `Fin 11` achieving the lower
order bound `n = 2 * k + 3` for `k = 4`. -/
def sqsrG1 : SimpleGraph (Fin 11) :=
  SimpleGraph.fromRel fun i j ↦ sqsrG1Rel i j = true

/-- Definitional unfolding of `Papers.arxiv_2105_11787.sqsrG1`. -/
theorem sqsrG1_def : sqsrG1 = SimpleGraph.fromRel fun i j ↦ sqsrG1Rel i j = true := rfl

/-- Decidability of the adjacency relation of `Papers.arxiv_2105_11787.sqsrG1`. -/
instance instDecidableRelSqsrG1Adj : DecidableRel sqsrG1.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

/-- Adjacency characterization for `Papers.arxiv_2105_11787.sqsrG1`. -/
@[simp, grind =]
theorem sqsrG1_adj_iff (i j : Fin 11) :
    sqsrG1.Adj i j ↔ i ≠ j ∧ (sqsrG1Rel i j = true ∨ sqsrG1Rel j i = true) :=
  Iff.rfl

/-- Decidable non-adjacency lookup for `sqsrG1`. -/
theorem sqsrG1_not_adj_of_decide {i j : Fin 11} (h : decide (sqsrG1.Adj i j) = false) :
    ¬ sqsrG1.Adj i j := by
  simpa using h

/-- Explicit graph isomorphism from `sqsrG1` to the circulant graph `circulant11OneThree` on
`ZMod 11`, mapping `(0..10) ↦ (0, 3, 1, 10, 8, 2, 4, 9, 5, 6, 7)`. -/
def sqsrG1IsoCirculant : sqsrG1 ≃g circulant11OneThree where
  toFun i := ![0, 3, 1, 10, 8, 2, 4, 9, 5, 6, 7] i
  invFun z := ![0, 2, 5, 1, 6, 8, 9, 10, 4, 7, 3] ⟨z.1, z.2⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv z := by fin_cases z <;> rfl
  map_rel_iff' := by decide

@[simp, grind =]
theorem sqsrG1IsoCirculant_apply (i : Fin 11) :
    sqsrG1IsoCirculant i = (![0, 3, 1, 10, 8, 2, 4, 9, 5, 6, 7] : Fin 11 → ZMod 11) i :=
  rfl

@[simp, grind =]
theorem sqsrG1IsoCirculant_symm_apply (z : ZMod 11) :
    sqsrG1IsoCirculant.symm z =
      (![0, 2, 5, 1, 6, 8, 9, 10, 4, 7, 3] : Fin 11 → Fin 11) ⟨z.1, z.2⟩ :=
  rfl

/-- `sqsrG1` is an `SQSR(11, 4, 0; 3, 2, 1)` graph. -/
theorem isSQSRWith_sqsrG1 : sqsrG1.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4) := by
  have hcirc : circulant11OneThree.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4) := by
    rw [sqsrGradeThreeTuple_def]
    exact isSQSRWith_circulant11OneThree
  exact (sqsrG1IsoCirculant.isSQSRWith_iff).mpr hcirc

/-- Symmetric adjacency Boolean predicate on `Fin 12` for the `12`-vertex extremal graph `sqsrG2`.
Vertices `0..11` correspond to the planar coordinates `0 = (-1,4)`, `1 = (1,4)`, `2 = (-4,2)`,
`3 = (-2,2)`, `4 = (0,2)`, `5 = (2,2)`, `6 = (4,2)`, `7 = (-6,0)`, `8 = (-4,-2)`, `9 = (0,-2)`,
`10 = (4,-2)`, `11 = (6,0)`. -/
def sqsrG2Rel (i j : Fin 12) : Bool :=
  let a := min i.1 j.1
  let b := max i.1 j.1
  (a == 0 && (b == 2 || b == 3 || b == 4 || b == 5)) ||
  (a == 1 && (b == 3 || b == 4 || b == 5 || b == 6)) ||
  (a == 2 && (b == 6 || b == 7 || b == 8)) ||
  (a == 3 && (b == 7 || b == 9)) ||
  (a == 4 && (b == 8 || b == 10)) ||
  (a == 5 && (b == 9 || b == 11)) ||
  (a == 6 && (b == 10 || b == 11)) ||
  (a == 7 && (b == 10 || b == 11)) ||
  (a == 8 && (b == 9 || b == 11)) ||
  (a == 9 && b == 10)

/-- Definitional unfolding of `Papers.arxiv_2105_11787.sqsrG2Rel`. -/
theorem sqsrG2Rel_def (i j : Fin 12) :
    sqsrG2Rel i j =
      (let a := min i.1 j.1
       let b := max i.1 j.1
       (a == 0 && (b == 2 || b == 3 || b == 4 || b == 5)) ||
       (a == 1 && (b == 3 || b == 4 || b == 5 || b == 6)) ||
       (a == 2 && (b == 6 || b == 7 || b == 8)) ||
       (a == 3 && (b == 7 || b == 9)) ||
       (a == 4 && (b == 8 || b == 10)) ||
       (a == 5 && (b == 9 || b == 11)) ||
       (a == 6 && (b == 10 || b == 11)) ||
       (a == 7 && (b == 10 || b == 11)) ||
       (a == 8 && (b == 9 || b == 11)) ||
       (a == 9 && b == 10)) :=
  rfl

/-- The `12`-vertex extremal `SQSR(12, 4, 0; 3, 2, 1)` graph on `Fin 12` achieving the upper
order bound `n = k ^ 2 - 4` for `k = 4`. -/
def sqsrG2 : SimpleGraph (Fin 12) :=
  SimpleGraph.fromRel fun i j ↦ sqsrG2Rel i j = true

/-- Definitional unfolding of `Papers.arxiv_2105_11787.sqsrG2`. -/
theorem sqsrG2_def : sqsrG2 = SimpleGraph.fromRel fun i j ↦ sqsrG2Rel i j = true := rfl

/-- Decidability of the adjacency relation of `Papers.arxiv_2105_11787.sqsrG2`. -/
instance instDecidableRelSqsrG2Adj : DecidableRel sqsrG2.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

/-- Adjacency characterization for `Papers.arxiv_2105_11787.sqsrG2`. -/
@[simp, grind =]
theorem sqsrG2_adj_iff (i j : Fin 12) :
    sqsrG2.Adj i j ↔ i ≠ j ∧ (sqsrG2Rel i j = true ∨ sqsrG2Rel j i = true) :=
  Iff.rfl

/-- Decidable non-adjacency lookup for `sqsrG2`. -/
theorem sqsrG2_not_adj_of_decide {i j : Fin 12} (h : decide (sqsrG2.Adj i j) = false) :
    ¬ sqsrG2.Adj i j := by
  simpa using h

/-- `sqsrG2` is an `SQSR(12, 4, 0; 3, 2, 1)` graph. -/
theorem isSQSRWith_sqsrG2 : sqsrG2.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4) := by
  refine ⟨⟨⟨by simp, ?_, ?_, ?_⟩, ?_⟩, sqsrGradeThreeTuple_injective (by decide), ?_⟩
  · rw [isRegularOfDegree_iff_forall_filter]; decide
  · intro u v hadj; rw [card_commonNeighbors_eq_filter]; revert u v hadj; decide
  · intro u v hne hna
    have hcard :
        (Finset.univ.filter fun w ↦ sqsrG2.Adj u w ∧ sqsrG2.Adj v w).card = 3 ∨
        (Finset.univ.filter fun w ↦ sqsrG2.Adj u w ∧ sqsrG2.Adj v w).card = 2 ∨
        (Finset.univ.filter fun w ↦ sqsrG2.Adj u w ∧ sqsrG2.Adj v w).card = 1 := by
      revert u v hne hna; decide
    rcases hcard with h3 | h2 | h1
    · exact ⟨0, (card_commonNeighbors_eq_filter _ _ _).trans h3⟩
    · exact ⟨1, (card_commonNeighbors_eq_filter _ _ _).trans h2⟩
    · exact ⟨2, (card_commonNeighbors_eq_filter _ _ _).trans h1⟩
  · intro i
    fin_cases i
    · refine ⟨0, 1, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter]; decide
    · refine ⟨0, 7, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter]; decide
    · refine ⟨0, 6, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter]; decide
  · intro i; fin_cases i <;> decide

section BipartiteDoubleCount

/-- Double-counting the edges of a simple graph `G` between any two vertex finsets `A` and `B`:
the sum of `|N(a) ∩ B|` over `a ∈ A` equals the sum of `|N(b) ∩ A|` over `b ∈ B`. -/
theorem sum_card_neighborFinset_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h1 : ∀ a ∈ A, (G.neighborFinset a ∩ B).card =
      ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro a _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext b; simp [mem_neighborFinset, and_comm]) fun _ _ ↦ rfl
  have h2 : ∀ b ∈ B, (G.neighborFinset b ∩ A).card =
      ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    intro b _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext a; simp [mem_neighborFinset, adj_comm, and_comm]) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ (h2 b hb).symm

end BipartiteDoubleCount

section StructuralProps

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k : ℕ}

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` has extended diameter `2`. -/
theorem sqsrGradeThree_ediam_eq_two (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k))
    (hk : 4 ≤ k) : G.ediam = 2 := by
  refine hG.isProperQSRWith.ediam_eq_two (by decide) fun i ↦ ?_
  fin_cases i <;> simp <;> omega

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` is connected. -/
theorem sqsrGradeThree_connected (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k))
    (hk : 4 ≤ k) : G.Connected := by
  refine hG.isProperQSRWith.connected (by decide) fun i ↦ ?_
  fin_cases i <;> simp <;> omega

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph has nonempty vertex type. -/
theorem sqsrGradeThree_nonempty (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) :
    Nonempty V := by
  obtain ⟨u, _, _, _, _⟩ := hG.isProperQSRWith.exists_not_adj 0
  exact ⟨u⟩

/-- In any `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph, two vertices sharing a common neighbor
cannot be adjacent (triangle-freeness from `a = 0`). -/
theorem sqsrGradeThree_nadj_of_commonNeighbor
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) {p q w : V}
    (hpw : G.Adj p w) (hqw : G.Adj q w) : ¬ G.Adj p q := by
  intro hadj
  have hcn := hG.isQSRWith.of_adj hadj
  have hpos : 0 < Fintype.card (G.commonNeighbors p q) :=
    Fintype.card_pos_iff.mpr ⟨⟨w, G.mem_commonNeighbors.mpr ⟨hpw, hqw⟩⟩⟩
  omega

/-- In any `SQSR(n, k, 0; 3, 2, 1)` graph (`k = 4`), any two distinct non-adjacent vertices share
at least one common neighbor. -/
theorem sqsrGradeThree_four_exists_commonNeighbor
    (hG : G.IsSQSRWith n 4 0 (sqsrGradeThreeTuple 4)) {p q : V}
    (hpq : p ≠ q) (hna : ¬ G.Adj p q) : ∃ w : V, G.Adj p w ∧ G.Adj q w := by
  obtain ⟨idx, hidx⟩ := hG.isQSRWith.of_not_adj hpq hna
  have hpos : 0 < Fintype.card (G.commonNeighbors p q) := by
    rw [hidx]; fin_cases idx <;> simp
  obtain ⟨⟨w, hwp, hwq⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨w, hwp, hwq⟩

/-- In any `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph, every open neighborhood `N(u)` is an
independent set (pairwise non-adjacent). -/
theorem sqsrGradeThree_indep_neighborFinset
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (u : V) :
    (G.neighborFinset u : Set V).Pairwise fun x y ↦ ¬ G.Adj x y := by
  classical
  intro x hx y hy _
  rw [Finset.mem_coe, mem_neighborFinset] at hx hy
  exact sqsrGradeThree_nadj_of_commonNeighbor hG hx.symm hy.symm

/-- Because `a = 0`, every neighbor `w` of `u` has all `k - 1` of its other neighbors inside
`G.nonNeighborFinset u`. -/
theorem sqsrGradeThree_card_neighbor_inter_nonNeighbor [DecidableEq V]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) {u w : V} (huw : G.Adj u w) :
    (G.neighborFinset w ∩ G.nonNeighborFinset u).card = k - 1 := by
  simpa using hG.isQSRWith.card_neighborFinset_inter_nonNeighborFinset huw

/-- In any `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 3`, the non-neighbor multiplicity
counts `tᵢ = G.nonNeighborCommonCount u (k - i)` satisfy `t₁ + t₂ + t₃ = n - k - 1`. -/
theorem sqsrGradeThree_sum_counts [DecidableEq V]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 3 ≤ k) (u : V) :
    G.nonNeighborCommonCount u (k - 1) + G.nonNeighborCommonCount u (k - 2) +
      G.nonNeighborCommonCount u (k - 3) = n - k - 1 := by
  have hsum := hG.isQSRWith.sum_nonNeighborCommonCount (sqsrGradeThreeTuple_injective hk) u
  simpa [Fin.sum_univ_three, add_assoc] using hsum

/-- In any `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 3`, the weighted non-neighbor
multiplicity counts satisfy `(k - 1) * t₁ + (k - 2) * t₂ + (k - 3) * t₃ = k * (k - 1)`. -/
theorem sqsrGradeThree_sum_weighted_counts [DecidableEq V]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 3 ≤ k) (u : V) :
    (k - 1) * G.nonNeighborCommonCount u (k - 1) +
      (k - 2) * G.nonNeighborCommonCount u (k - 2) +
      (k - 3) * G.nonNeighborCommonCount u (k - 3) = k * (k - 1) := by
  have hsum := hG.isQSRWith.sum_mul_nonNeighborCommonCount_zero (sqsrGradeThreeTuple_injective hk) u
  simpa [Fin.sum_univ_three, add_assoc] using hsum

/-- Lower bound `2 * k + 1 ≤ n` (equivalently `k ≤ n - k - 1`) for any
`SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 3`. -/
theorem sqsrGradeThree_two_mul_add_one_le_n
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 3 ≤ k) :
    2 * k + 1 ≤ n := by
  classical
  obtain ⟨u⟩ := sqsrGradeThree_nonempty hG
  let _ : Nonempty V := ⟨u⟩
  have hk_lt : k < n := hG.isQSRWith.k_lt_n
  have h1 := sqsrGradeThree_sum_counts hG hk u
  have h2 := sqsrGradeThree_sum_weighted_counts hG hk u
  set t₁ := G.nonNeighborCommonCount u (k - 1)
  set t₂ := G.nonNeighborCommonCount u (k - 2)
  set t₃ := G.nonNeighborCommonCount u (k - 3)
  have hle_mul : (k - 1) * k ≤ (k - 1) * (n - k - 1) := by
    calc (k - 1) * k
        = k * (k - 1) := Nat.mul_comm _ _
      _ = (k - 1) * t₁ + (k - 2) * t₂ + (k - 3) * t₃ := h2.symm
      _ ≤ (k - 1) * t₁ + (k - 1) * t₂ + (k - 1) * t₃ := by gcongr <;> omega
      _ = (k - 1) * (t₁ + t₂ + t₃) := by
        rw [← Nat.mul_add, ← Nat.mul_add, add_assoc]
      _ = (k - 1) * (n - k - 1) := by rw [h1]
  have hk_le : k ≤ n - k - 1 := Nat.le_of_mul_le_mul_left hle_mul (by omega)
  omega

/-- Linear combination identity `t₁ + 2 * t₂ + 3 * t₃ = k * (n - 2 * k)` for any
`SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 3`. -/
theorem sqsrGradeThree_sum_coeff_counts [DecidableEq V]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 3 ≤ k) (u : V) :
    G.nonNeighborCommonCount u (k - 1) + 2 * G.nonNeighborCommonCount u (k - 2) +
      3 * G.nonNeighborCommonCount u (k - 3) = k * (n - 2 * k) := by
  have h1 := sqsrGradeThree_sum_counts hG hk u
  have h2 := sqsrGradeThree_sum_weighted_counts hG hk u
  have hbase := sqsrGradeThree_two_mul_add_one_le_n hG hk
  set t₁ := G.nonNeighborCommonCount u (k - 1)
  set t₂ := G.nonNeighborCommonCount u (k - 2)
  set t₃ := G.nonNeighborCommonCount u (k - 3)
  have hk1 : k * t₁ = (k - 1) * t₁ + t₁ := by
    calc k * t₁ = ((k - 1) + 1) * t₁ := by rw [Nat.sub_add_cancel (by omega)]
      _ = (k - 1) * t₁ + t₁ := by rw [Nat.add_mul, Nat.one_mul]
  have hk2 : k * t₂ = (k - 2) * t₂ + 2 * t₂ := by
    calc k * t₂ = ((k - 2) + 2) * t₂ := by rw [Nat.sub_add_cancel (by omega)]
      _ = (k - 2) * t₂ + 2 * t₂ := by rw [Nat.add_mul]
  have hk3 : k * t₃ = (k - 3) * t₃ + 3 * t₃ := by
    calc k * t₃ = ((k - 3) + 3) * t₃ := by rw [Nat.sub_add_cancel (by omega)]
      _ = (k - 3) * t₃ + 3 * t₃ := by rw [Nat.add_mul]
  have hsumk : k * (n - k - 1) = k * (k - 1) + (t₁ + 2 * t₂ + 3 * t₃) := by
    rw [← h1, Nat.mul_add, Nat.mul_add, hk1, hk2, hk3, ← h2]
    omega
  have hkn : k * (n - k - 1) = k * (k - 1) + k * (n - 2 * k) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  exact Nat.add_left_cancel (hsumk.symm.trans hkn)

/-- In any `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph, the total number of edges between `N(u)` and
`V \ N[u]` equals `k * (k - 1)`. -/
theorem sqsrGradeThree_sum_edges_neighbor_nonNeighbor [DecidableEq V]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (u : V) :
    ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.nonNeighborFinset u).card =
      k * (k - 1) := by
  calc
    ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.nonNeighborFinset u).card
        = ∑ _w ∈ G.neighborFinset u, (k - 1) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          exact sqsrGradeThree_card_neighbor_inter_nonNeighbor hG
            ((mem_neighborFinset G u w).mp hw)
    _ = k * (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hG.isQSRWith.card_neighborFinset_eq u]

end StructuralProps

end Papers.arxiv_2105_11787
