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

public import Papers.arxiv_2106_03319.MatrixRankBounds
public import Papers.arxiv_2106_03319.SpectralDigraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Common Out-Neighbors and Rank Decomposition of `A_G * A_Gᵀ`

This module formalizes the common out-neighbor analysis and the `A_G * A_Gᵀ` rank-stratum matrix
decomposition from Section 3 (``) of `arXiv:2106.03319` ("A point-plane
incidence theorem in matrix rings" by Nguyen Van The and Le Anh Vinh) under standard Lean axioms:

- Exact bijection between `commonOutNeighbors (sumProductDigraph d n F) u v` and solutions
  `B : Fin d → Matrix (Fin n) (Fin n) F` to `∑ i, (u.1 i - v.1 i) * B i = u.2 - v.2`, together
  with the diagonal count `|F| ^ (d * n ^ 2)` and the rank-stratified solution counts across full
  row rank, rank deficiency, unsolvable augmented rank, and solvable augmented rank.
- Inhabited witness `exists_vertices_rank_eq_commonOutNeighbors_gt_one` showing that whenever
  `2 ≤ d` and `1 ≤ n`, there exist distinct vertices `u ≠ v` with `(rowBlockMatrix (u.1 - v.1))`
  of full rank `n` and `|F| ^ ((d - 1) * n ^ 2) > 1` common out-neighbors.
- Repaired `A_G * A_Gᵀ` decompositions `adjMatrix_mul_transpose_sumProductDigraph` (extending the
  solvable stratum `sumProductGraphE` to `m ≤ n` with weight `q ^ (n * (d * n - m)) - 1`) and
  `adjMatrix_mul_transpose_sumProductDigraph_partitioned` (isolating `m < n` by scaling the baseline
  all-ones block by `q ^ ((d - 1) * n ^ 2)`), valid directly without assuming normality.
- Concrete counterexample `adjMatrix_mul_transpose_ne_literal_formula` at `d = 2`, `n = 2`,
  `F = ZMod 3` disproving the unadjusted `A_G * A_Gᵀ` identity printed in Section 3.

## Main declarations

- `Papers.arxiv_2106_03319.commonOutNeighbors_sumProductDigraph_eq_natCard`
- `Papers.arxiv_2106_03319.commonOutNeighbors_sumProductDigraph_card_self`
- `Papers.arxiv_2106_03319.commonOutNeighbors_sumProductDigraph_card_of_rank_eq`
- `Papers.arxiv_2106_03319.one_lt_commonOutNeighbors_of_rank_eq`
- `Papers.arxiv_2106_03319.exists_vertices_rank_eq_commonOutNeighbors_gt_one`
- `Papers.arxiv_2106_03319.commonOutNeighbors_sumProductDigraph_card_eq_zero_of_rank_lt`
- `Papers.arxiv_2106_03319.commonOutNeighbors_sumProductDigraph_card_eq_zero_of_rank_fromCols_gt`
- `Papers.arxiv_2106_03319.commonOutNeighbors_sumProductDigraph_card_of_rank_fromCols_eq`
- `Papers.arxiv_2106_03319.adjMatrix_mul_transpose_sumProductDigraph`
- `Papers.arxiv_2106_03319.adjMatrix_mul_transpose_sumProductDigraph_partitioned`
- `Papers.arxiv_2106_03319.adjMatrix_mul_transpose_ne_literal_formula`

## Source correspondence

- `main.tex` (`arXiv:2106.03319`):
  - Section 3 (``, ``, ``):
    `commonOutNeighbors_sumProductDigraph_eq_natCard`,
    `commonOutNeighbors_sumProductDigraph_card_self`.
  - Section 3 (`` Case 1–3 common out-neighbor counts):
    `commonOutNeighbors_sumProductDigraph_card_of_rank_eq`,
    `one_lt_commonOutNeighbors_of_rank_eq`,
    `exists_vertices_rank_eq_commonOutNeighbors_gt_one`,
    `commonOutNeighbors_sumProductDigraph_card_eq_zero_of_rank_lt`,
    `commonOutNeighbors_sumProductDigraph_card_eq_zero_of_rank_fromCols_gt`,
    `commonOutNeighbors_sumProductDigraph_card_of_rank_fromCols_eq`.
  - Section 3 (`` `A_G * A_Gᵀ` identity, line 189):
    `adjMatrix_mul_transpose_sumProductDigraph`,
    `adjMatrix_mul_transpose_sumProductDigraph_partitioned`,
    `adjMatrix_mul_transpose_ne_literal_formula`.

## Formalization Notes

In Section 3 (`arXiv:2106.03319`, lines 168 and 189), Case 1 states that when `M` (`n × d n`) has
rank `n`, the equation `M X = Y` has a unique solution (`1` common out-neighbor), and the displayed
decomposition of `A_G A_G^t` omits the `m = n` excess over `J` while writing coefficient
`q ^ (n * (n - m)) - 1` in place of `q ^ (n * (d * n - m)) - 1`. For `2 ≤ d` and `1 ≤ n`, the
right kernel of a rank-`n` `n × d n` matrix has dimension `(d - 1) * n > 0`, giving
`q ^ ((d - 1) * n ^ 2)` solutions (`exists_vertices_rank_eq_commonOutNeighbors_gt_one`) and
refuting the literal matrix identity at `d = 2, n = 2, F = ZMod 3`
(`adjMatrix_mul_transpose_ne_literal_formula`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_03319

open Finset
open scoped Matrix

/-! ### Common Out-Neighbors of `sumProductDigraph` -/

private lemma card_commonOutNeighbors_eq_ncard {V : Type*} [Fintype V] (D : Digraph V) (x y : V) :
    #(commonOutNeighbors D x y) = (D.outNeighborSet x ∩ D.outNeighborSet y).ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext z; simp

private lemma rank_le_rank_fromCols {F m t r : Type*} [Field F] [Fintype t] [Fintype r]
    (M : Matrix m t F) (Y : Matrix m r F) : M.rank ≤ (Matrix.fromCols M Y).rank := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨Sum.elim v 0, by rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim]; simp⟩

private lemma mul_sub_self_eq_sub_one_mul_sq (d n : ℕ) :
    n * (d * n - n) = (d - 1) * n ^ 2 := by
  calc n * (d * n - n) = (d * n - 1 * n) * n := by rw [one_mul, mul_comm]
    _ = (d - 1) * n ^ 2 := by rw [← Nat.sub_mul, mul_assoc, ← sq]

/-- The common out-neighbor count `#(commonOutNeighbors (sumProductDigraph d n F) u v)` equals
the cardinality of solutions `B : Fin d → Matrix (Fin n) (Fin n) F` to
`∑ i, (u.1 i - v.1 i) * B i = u.2 - v.2`. -/
theorem commonOutNeighbors_sumProductDigraph_eq_natCard {d n : ℕ} {F : Type*} [Ring F] [Fintype F]
    (u v : SumProductVertex d n F) :
    #(commonOutNeighbors (sumProductDigraph d n F) u v) =
      Nat.card {B : Fin d → Matrix (Fin n) (Fin n) F //
        ∑ i : Fin d, (u.1 i - v.1 i) * B i = u.2 - v.2} := by
  classical
  let e : {B : Fin d → Matrix (Fin n) (Fin n) F //
        ∑ i : Fin d, (u.1 i - v.1 i) * B i = u.2 - v.2} ≃
      commonOutNeighbors (sumProductDigraph d n F) u v :=
    { toFun := fun B ↦ ⟨(B.1, (∑ i : Fin d, u.1 i * B.1 i) - u.2), by
        rw [mem_commonOutNeighbors, sumProductDigraph_adj, sumProductDigraph_adj]
        refine ⟨(add_sub_cancel u.2 _).symm, ?_⟩
        have hs : (∑ i : Fin d, u.1 i * B.1 i) - (∑ i : Fin d, v.1 i * B.1 i) = u.2 - v.2 := by
          rw [← Finset.sum_sub_distrib]; simpa only [sub_mul] using B.2
        rw [show (∑ i, u.1 i * B.1 i) - u.2 = (∑ i, v.1 i * B.1 i) - v.2 by
          calc (∑ i, u.1 i * B.1 i) - u.2
              = (∑ i, u.1 i * B.1 i) - (∑ i, v.1 i * B.1 i) +
                  (∑ i, v.1 i * B.1 i) - u.2 := by abel
            _ = (∑ i, v.1 i * B.1 i) - v.2 := by rw [hs]; abel, add_sub_cancel]⟩
      invFun := fun w ↦ ⟨w.1.1, by
        have hm := mem_commonOutNeighbors.mp w.2
        rw [sumProductDigraph_adj, sumProductDigraph_adj] at hm
        simp_rw [sub_mul, Finset.sum_sub_distrib, hm.1, hm.2]; abel⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun w ↦ Subtype.ext (Prod.ext rfl (by
        have hm := (mem_commonOutNeighbors.mp w.2).1; rw [sumProductDigraph_adj] at hm
        change (∑ i : Fin d, u.1 i * w.1.1 i) - u.2 = w.1.2; rw [hm, add_sub_cancel_left])) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr e).symm

private lemma commonOutNeighbors_card_of_exists_mul {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    {u v : SumProductVertex d n F}
    (hsol : ∃ Z₀ : Matrix (Fin d × Fin n) (Fin n) F,
      rowBlockMatrix (u.1 - v.1) * Z₀ = u.2 - v.2) :
    #(commonOutNeighbors (sumProductDigraph d n F) u v) =
      Fintype.card F ^ (n * (d * n - (rowBlockMatrix (u.1 - v.1)).rank)) := by
  rw [commonOutNeighbors_sumProductDigraph_eq_natCard]
  obtain ⟨Z₀, hZ₀⟩ := hsol
  exact natCard_sum_mul_sub_eq_of_exists rfl ⟨(colBlockEquiv d n F).symm Z₀, by
    rwa [← rowBlockMatrix_mul_colBlockMatrix, ← colBlockEquiv_apply,
      (colBlockEquiv d n F).apply_symm_apply]⟩

/-- Every vertex `u` of `sumProductDigraph d n F` has `|F| ^ (d * n ^ 2)` common out-neighbors
with itself. -/
theorem commonOutNeighbors_sumProductDigraph_card_self {d n : ℕ} {F : Type*} [Ring F] [Fintype F]
    (u : SumProductVertex d n F) :
    #(commonOutNeighbors (sumProductDigraph d n F) u u) = Fintype.card F ^ (d * n ^ 2) := by
  classical
  rw [card_commonOutNeighbors_eq_ncard, Set.inter_self, ← Digraph.outDegree_eq_ncard]
  exact (sumProductDigraph_isRegularOfDegree d n F u).1

/-- If `rowBlockMatrix (u.1 - v.1)` has full row rank `n`, then `u` and `v` have
`|F| ^ (n * (d * n - n))` common out-neighbors in `sumProductDigraph d n F` (`1` when `d = 1`,
and strictly exceeding `1` when `2 ≤ d` and `1 ≤ n`). -/
theorem commonOutNeighbors_sumProductDigraph_card_of_rank_eq {d n : ℕ} {F : Type*} [Field F]
    [Fintype F] {u v : SumProductVertex d n F}
    (hrank : (rowBlockMatrix (u.1 - v.1)).rank = n) :
    #(commonOutNeighbors (sumProductDigraph d n F) u v) = Fintype.card F ^ (n * (d * n - n)) := by
  have hc := commonOutNeighbors_card_of_exists_mul
    (exists_mul_eq_of_rank_eq (hrank.trans (Fintype.card_fin n).symm) (u.2 - v.2))
  rwa [hrank] at hc

/-- When `2 ≤ d`, `1 ≤ n`, and `rowBlockMatrix (u.1 - v.1)` has full row rank `n` over a finite
field `F`, the vertices `u` and `v` have strictly more than `1` common out-neighbor in
`sumProductDigraph d n F`. -/
theorem one_lt_commonOutNeighbors_of_rank_eq {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hd : 2 ≤ d) (hn : 1 ≤ n) {u v : SumProductVertex d n F}
    (hrank : (rowBlockMatrix (u.1 - v.1)).rank = n) :
    1 < #(commonOutNeighbors (sumProductDigraph d n F) u v) := by
  rw [commonOutNeighbors_sumProductDigraph_card_of_rank_eq hrank]
  exact one_lt_pow₀ Fintype.one_lt_card (Nat.mul_pos hn (Nat.sub_pos_of_lt (by nlinarith))).ne'

/-- For `2 ≤ d`, `1 ≤ n`, and any finite field `F`, there exist distinct vertices `u ≠ v` of
`sumProductDigraph d n F` such that `rowBlockMatrix (u.1 - v.1)` has full row rank `n` and
`#(commonOutNeighbors (sumProductDigraph d n F) u v) = |F| ^ ((d - 1) * n ^ 2) > 1`. -/
theorem exists_vertices_rank_eq_commonOutNeighbors_gt_one {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (F : Type*) [Field F] [Fintype F] :
    ∃ u v : SumProductVertex d n F,
      u ≠ v ∧
      (rowBlockMatrix (u.1 - v.1)).rank = n ∧
      #(commonOutNeighbors (sumProductDigraph d n F) u v) =
        Fintype.card F ^ ((d - 1) * n ^ 2) ∧
      1 < #(commonOutNeighbors (sumProductDigraph d n F) u v) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let r₀ : Fin n := ⟨0, hn⟩
  let u : SumProductVertex d n F := (fun i ↦ if i = i₀ then 1 else 0, 0)
  let v : SumProductVertex d n F := (0, 0)
  have huv : u ≠ v := fun h ↦ by
    have h10 : (1 : F) = 0 := by
      simpa [u, v] using congrArg (fun x : SumProductVertex d n F ↦ x.1 i₀ r₀ r₀) h
    exact one_ne_zero h10
  have hsurj : (rowBlockMatrix (u.1 - v.1)).mulVec.Surjective := fun w ↦ by
    refine ⟨fun p ↦ if p.1 = i₀ then w p.2 else 0, ?_⟩
    ext r
    simp only [u, v, Matrix.mulVec, dotProduct, sub_zero, rowBlockMatrix_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte, Matrix.one_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hcr; simp [hcr.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro i _ hi; simp [hi]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  have hrank : (rowBlockMatrix (u.1 - v.1)).rank = n :=
    (Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj).trans (Fintype.card_fin n)
  refine ⟨u, v, huv, hrank, ?_, one_lt_commonOutNeighbors_of_rank_eq hd hn hrank⟩
  rw [commonOutNeighbors_sumProductDigraph_card_of_rank_eq hrank, mul_sub_self_eq_sub_one_mul_sq]

/-- If `rowBlockMatrix (u.1 - v.1)` has strictly smaller rank than `u.2 - v.2`, then `u` and `v`
have `0` common out-neighbors in `sumProductDigraph d n F`. -/
theorem commonOutNeighbors_sumProductDigraph_card_eq_zero_of_rank_lt {d n : ℕ} {F : Type*}
    [Field F] [Fintype F] {u v : SumProductVertex d n F}
    (hlt : (rowBlockMatrix (u.1 - v.1)).rank < (u.2 - v.2).rank) :
    #(commonOutNeighbors (sumProductDigraph d n F) u v) = 0 := by
  rw [commonOutNeighbors_sumProductDigraph_eq_natCard]
  have : IsEmpty {B : Fin d → Matrix (Fin n) (Fin n) F //
      ∑ i : Fin d, (u.1 i - v.1 i) * B i = u.2 - v.2} :=
    ⟨fun B ↦ not_exists_mul_eq_of_rank_lt hlt
      ⟨colBlockMatrix B.1, by rw [rowBlockMatrix_mul_colBlockMatrix]; exact B.2⟩⟩
  exact Nat.card_of_isEmpty

/-- If `(Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank` strictly exceeds
`(rowBlockMatrix (u.1 - v.1)).rank`, then `u` and `v` have `0` common out-neighbors in
`sumProductDigraph d n F`. -/
theorem commonOutNeighbors_sumProductDigraph_card_eq_zero_of_rank_fromCols_gt {d n : ℕ}
    {F : Type*} [Field F] [Fintype F] {u v : SumProductVertex d n F}
    (hgt : (rowBlockMatrix (u.1 - v.1)).rank <
      (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank) :
    #(commonOutNeighbors (sumProductDigraph d n F) u v) = 0 := by
  rw [commonOutNeighbors_sumProductDigraph_eq_natCard]
  have : IsEmpty {B : Fin d → Matrix (Fin n) (Fin n) F //
      ∑ i : Fin d, (u.1 i - v.1 i) * B i = u.2 - v.2} := ⟨fun B ↦ by
    have hsol : ∃ Z : Matrix (Fin d × Fin n) (Fin n) F,
        rowBlockMatrix (u.1 - v.1) * Z = u.2 - v.2 :=
      ⟨colBlockMatrix B.1, by rw [rowBlockMatrix_mul_colBlockMatrix]; exact B.2⟩
    rw [exists_mul_eq_iff_rank_fromCols_eq] at hsol; omega⟩
  exact Nat.card_of_isEmpty

/-- If `Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)` has the same rank `m` as
`rowBlockMatrix (u.1 - v.1)`, then `u` and `v` have `|F| ^ (n * (d * n - m))` common out-neighbors
in `sumProductDigraph d n F`. -/
theorem commonOutNeighbors_sumProductDigraph_card_of_rank_fromCols_eq {d n : ℕ} {F : Type*}
    [Field F] [Fintype F] {u v : SumProductVertex d n F}
    (heq : (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank =
      (rowBlockMatrix (u.1 - v.1)).rank) :
    #(commonOutNeighbors (sumProductDigraph d n F) u v) =
      Fintype.card F ^ (n * (d * n - (rowBlockMatrix (u.1 - v.1)).rank)) :=
  commonOutNeighbors_card_of_exists_mul ((exists_mul_eq_iff_rank_fromCols_eq _ _).mpr heq)

/-! ### Rank-Stratified Decomposition of `A_G * A_Gᵀ` -/

private lemma sum_rankDiff_eq_of {d n : ℕ} {F : Type*} [Field F]
    (D : ℕ → ℕ → Digraph (SumProductVertex d n F))
    (P : ℕ → ℕ → Matrix (Fin n) (Fin d × Fin n) F → Matrix (Fin n) (Fin n) F → Prop)
    (hD : ∀ m k u v, (D m k).Adj u v ↔
      (rowBlockMatrix (u.1 - v.1)).rank = m ∧ (u.2 - v.2).rank = k ∧
        P m k (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2))
    (s : Finset ℕ) (t : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (u v : SumProductVertex d n F)
    (hms : (rowBlockMatrix (u.1 - v.1)).rank ∈ s)
    (hkt : (u.2 - v.2).rank ∈ t (rowBlockMatrix (u.1 - v.1)).rank)
    (hP : P (rowBlockMatrix (u.1 - v.1)).rank (u.2 - v.2).rank
      (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)) :
    (∑ m ∈ s, ∑ k ∈ t m, w m k * (D m k).adjMatrix ℝ u v) =
      w (rowBlockMatrix (u.1 - v.1)).rank (u.2 - v.2).rank := by
  classical
  rw [Finset.sum_eq_single (rowBlockMatrix (u.1 - v.1)).rank,
    Finset.sum_eq_single (u.2 - v.2).rank]
  · rw [Digraph.adjMatrix_apply_of_adj ((hD _ _ u v).mpr ⟨rfl, rfl, hP⟩), mul_one]
  · intro k _ hkne
    rw [Digraph.adjMatrix_apply_of_not_adj (fun h ↦ hkne ((hD _ k u v).mp h).2.1.symm), mul_zero]
  · exact fun hk0 ↦ absurd hkt hk0
  · intro m _ hmne
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Digraph.adjMatrix_apply_of_not_adj (fun h ↦ hmne ((hD m k u v).mp h).1.symm), mul_zero]
  · exact fun hm0 ↦ absurd hms hm0

private lemma sum_rankDiff_eq_zero {d n : ℕ} {F : Type*} [Field F]
    (D : ℕ → ℕ → Digraph (SumProductVertex d n F))
    (P : ℕ → ℕ → Matrix (Fin n) (Fin d × Fin n) F → Matrix (Fin n) (Fin n) F → Prop)
    (hD : ∀ m k u v, (D m k).Adj u v ↔
      (rowBlockMatrix (u.1 - v.1)).rank = m ∧ (u.2 - v.2).rank = k ∧
        P m k (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2))
    (s : Finset ℕ) (t : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (u v : SumProductVertex d n F)
    (hnone : ¬ ((rowBlockMatrix (u.1 - v.1)).rank ∈ s ∧
      (u.2 - v.2).rank ∈ t (rowBlockMatrix (u.1 - v.1)).rank ∧
      P (rowBlockMatrix (u.1 - v.1)).rank (u.2 - v.2).rank
        (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2))) :
    (∑ m ∈ s, ∑ k ∈ t m, w m k * (D m k).adjMatrix ℝ u v) = 0 := by
  classical
  refine Finset.sum_eq_zero fun m hms ↦ Finset.sum_eq_zero fun k hkt ↦ ?_
  rw [Digraph.adjMatrix_apply_of_not_adj, mul_zero]
  intro hadj
  obtain ⟨hm, hk, hP⟩ := (hD m k u v).mp hadj
  subst hm; subst hk; exact hnone ⟨hms, hkt, hP⟩

private lemma adjMatrix_mul_transpose_common (d n : ℕ) (F : Type*) [Field F] [Fintype F]
    (c₀ : ℝ) (sE : Finset ℕ) (hsE : Finset.range n ⊆ sE)
    (hcase : (n ∈ sE ∧ c₀ = 1) ∨ (n ∉ sE ∧ c₀ = (Fintype.card F ^ ((d - 1) * n ^ 2) : ℝ))) :
    (sumProductDigraph d n F).adjMatrix ℝ * ((sumProductDigraph d n F).adjMatrix ℝ)ᵀ =
      (((Fintype.card F ^ (d * n ^ 2) : ℝ) - c₀) •
        (let _ := Classical.typeDecidableEq F;
          (1 : Matrix (SumProductVertex d n F) (SumProductVertex d n F) ℝ))) +
      c₀ • Matrix.of (fun _ _ ↦ (1 : ℝ)) -
      c₀ • ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Ico (m + 1) (n + 1),
        (sumProductGraphF (F := F) d n m k).adjMatrix ℝ -
      c₀ • ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else (sumProductGraphH (F := F) d n m k).adjMatrix ℝ) +
      ∑ m ∈ sE, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else
          ((Fintype.card F ^ (n * (d * n - m)) : ℝ) - c₀) •
            (sumProductGraphE (F := F) d n m k).adjMatrix ℝ) := by
  classical
  set q := Fintype.card F
  ext u v
  have hIuv : (let _ := Classical.typeDecidableEq F;
      (1 : Matrix (SumProductVertex d n F) (SumProductVertex d n F) ℝ)) u v =
      if u = v then 1 else 0 := by
    let _ := Classical.typeDecidableEq F
    rw [Matrix.one_apply]
    split_ifs <;> rfl
  rw [Digraph.adjMatrix_mul_transpose_apply, ← card_commonOutNeighbors_eq_ncard]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hIuv,
    Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  have hJuv : (Matrix.of fun (_ _ : SumProductVertex d n F) ↦ (1 : ℝ)) u v = 1 := rfl
  have hH_rw : (∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        c₀ * (if m = 0 ∧ k = 0 then (0 : Matrix _ _ ℝ) else
          (sumProductGraphH (F := F) d n m k).adjMatrix ℝ) u v) =
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else c₀) *
          (sumProductGraphH (F := F) d n m k).adjMatrix ℝ u v :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hE_rw : (∑ m ∈ sE, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then (0 : Matrix _ _ ℝ) else
          ((q ^ (n * (d * n - m)) : ℝ) - c₀) •
            (sumProductGraphE (F := F) d n m k).adjMatrix ℝ) u v) =
      ∑ m ∈ sE, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else (q ^ (n * (d * n - m)) : ℝ) - c₀) *
          (sumProductGraphE (F := F) d n m k).adjMatrix ℝ u v :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp [smul_eq_mul]
  rw [hJuv, hH_rw, hE_rw]
  set m := (rowBlockMatrix (u.1 - v.1)).rank
  set k := (u.2 - v.2).rank
  set r := (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank
  have hm_le : m ≤ n := by
    simpa only [Fintype.card_fin] using (rowBlockMatrix (u.1 - v.1)).rank_le_card_height
  have hk_le : k ≤ n := by simpa only [Fintype.card_fin] using (u.2 - v.2).rank_le_card_height
  have hmr : m ≤ r := rank_le_rank_fromCols _ _
  have hr_le : r ≤ n := by
    simpa only [Fintype.card_fin] using
      (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank_le_card_height
  let PF : ℕ → ℕ → Matrix (Fin n) (Fin d × Fin n) F → Matrix (Fin n) (Fin n) F → Prop :=
    fun _ _ _ _ ↦ True
  let PH : ℕ → ℕ → Matrix (Fin n) (Fin d × Fin n) F → Matrix (Fin n) (Fin n) F → Prop :=
    fun m' _ M Y ↦ m' < (Matrix.fromCols M Y).rank
  let PE : ℕ → ℕ → Matrix (Fin n) (Fin d × Fin n) F → Matrix (Fin n) (Fin n) F → Prop :=
    fun m' _ M Y ↦ (Matrix.fromCols M Y).rank = m'
  have hDF : ∀ m' k' u' v', (sumProductGraphF (F := F) d n m' k').Adj u' v' ↔
      (rowBlockMatrix (u'.1 - v'.1)).rank = m' ∧ (u'.2 - v'.2).rank = k' ∧
        PF m' k' (rowBlockMatrix (u'.1 - v'.1)) (u'.2 - v'.2) := fun _ _ _ _ ↦ by
    simp only [PF, sumProductGraphF_adj, and_true]
  have hDH : ∀ m' k' u' v', (sumProductGraphH (F := F) d n m' k').Adj u' v' ↔
      (rowBlockMatrix (u'.1 - v'.1)).rank = m' ∧ (u'.2 - v'.2).rank = k' ∧
        PH m' k' (rowBlockMatrix (u'.1 - v'.1)) (u'.2 - v'.2) := fun _ _ _ _ ↦
    sumProductGraphH_adj
  have hDE : ∀ m' k' u' v', (sumProductGraphE (F := F) d n m' k').Adj u' v' ↔
      (rowBlockMatrix (u'.1 - v'.1)).rank = m' ∧ (u'.2 - v'.2).rank = k' ∧
        PE m' k' (rowBlockMatrix (u'.1 - v'.1)) (u'.2 - v'.2) := fun _ _ _ _ ↦
    sumProductGraphE_adj
  by_cases huv : u = v
  · subst huv
    have hm0 : m = 0 := by dsimp only [m]; rw [rowBlockMatrix_sub, sub_self, Matrix.rank_zero]
    have hk0 : k = 0 := by dsimp only [k]; rw [sub_self, Matrix.rank_zero]
    have hF0 := sum_rankDiff_eq_zero (sumProductGraphF (F := F) d n) PF hDF
      (Finset.range n) (fun m' ↦ Finset.Ico (m' + 1) (n + 1)) (fun _ _ ↦ c₀) u u
      (fun h ↦ by simp only [Finset.mem_Ico] at h; omega)
    have hH0 : (∑ m' ∈ Finset.range n, ∑ k' ∈ Finset.range (m' + 1),
        (if m' = 0 ∧ k' = 0 then 0 else c₀) *
          (sumProductGraphH (F := F) d n m' k').adjMatrix ℝ u u) = 0 :=
      Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun k' _ ↦ by
        by_cases hmk : m' = 0 ∧ k' = 0
        · simp [hmk]
        · rw [Digraph.adjMatrix_apply_of_not_adj, mul_zero]; intro h
          rw [sumProductGraphH_adj] at h; exact hmk ⟨h.1.symm.trans hm0, h.2.1.symm.trans hk0⟩
    have hE0 : (∑ m' ∈ sE, ∑ k' ∈ Finset.range (m' + 1),
        (if m' = 0 ∧ k' = 0 then 0 else (q ^ (n * (d * n - m')) : ℝ) - c₀) *
          (sumProductGraphE (F := F) d n m' k').adjMatrix ℝ u u) = 0 :=
      Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun k' _ ↦ by
        by_cases hmk : m' = 0 ∧ k' = 0
        · simp [hmk]
        · rw [Digraph.adjMatrix_apply_of_not_adj, mul_zero]; intro h
          rw [sumProductGraphE_adj] at h; exact hmk ⟨h.1.symm.trans hm0, h.2.1.symm.trans hk0⟩
    rw [commonOutNeighbors_sumProductDigraph_card_self, hF0, hH0, hE0]
    simp only [↓reduceIte, mul_one, Nat.cast_pow]; ring
  · have hmk0 : ¬ (m = 0 ∧ k = 0) := fun ⟨hm0, hk0⟩ ↦
      huv (eq_of_rank_rowBlockMatrix_sub_eq_zero hm0 hk0)
    simp only [huv, ↓reduceIte, mul_zero, mul_one, zero_add]
    rcases lt_or_ge m k with hmk | hkm
    · have hmn : m < n := lt_of_lt_of_le hmk hk_le
      have hF1 := sum_rankDiff_eq_of (sumProductGraphF (F := F) d n) PF hDF
        (Finset.range n) (fun m' ↦ Finset.Ico (m' + 1) (n + 1)) (fun _ _ ↦ c₀) u v
        (Finset.mem_range.mpr hmn) (Finset.mem_Ico.mpr ⟨hmk, Nat.lt_succ_of_le hk_le⟩) trivial
      have hH0 := sum_rankDiff_eq_zero (sumProductGraphH (F := F) d n) PH hDH
        (Finset.range n) (fun m' ↦ Finset.range (m' + 1))
        (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else c₀) u v
        (fun h ↦ by simp only [Finset.mem_range] at h; omega)
      have hE0 := sum_rankDiff_eq_zero (sumProductGraphE (F := F) d n) PE hDE
        sE (fun m' ↦ Finset.range (m' + 1))
        (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else (q ^ (n * (d * n - m')) : ℝ) - c₀) u v
        (fun h ↦ by simp only [Finset.mem_range] at h; omega)
      rw [commonOutNeighbors_sumProductDigraph_card_eq_zero_of_rank_lt hmk, hF1, hH0, hE0]
      simp
    · have hF0 := sum_rankDiff_eq_zero (sumProductGraphF (F := F) d n) PF hDF
        (Finset.range n) (fun m' ↦ Finset.Ico (m' + 1) (n + 1)) (fun _ _ ↦ c₀) u v
        (fun h ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at h; omega)
      rw [hF0, sub_zero]
      rcases eq_or_lt_of_le hm_le with hmn | hm_lt
      · have hr_eq : r = n := le_antisymm hr_le (hmn ▸ hmr)
        have hH0 := sum_rankDiff_eq_zero (sumProductGraphH (F := F) d n) PH hDH
          (Finset.range n) (fun m' ↦ Finset.range (m' + 1))
          (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else c₀) u v
          (fun h ↦ by simp only [Finset.mem_range] at h; omega)
        rw [commonOutNeighbors_sumProductDigraph_card_of_rank_eq hmn, hH0, sub_zero]
        rcases hcase with ⟨hn_mem, hc0⟩ | ⟨hn_nmem, hc0⟩
        · have hE1 := sum_rankDiff_eq_of (sumProductGraphE (F := F) d n) PE hDE
            sE (fun m' ↦ Finset.range (m' + 1))
            (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else (q ^ (n * (d * n - m')) : ℝ) - c₀) u v
            (by simpa only [m, hmn] using hn_mem) (Finset.mem_range.mpr (by omega))
            (hr_eq.trans hmn.symm)
          rw [hE1, ite_eq_right_iff.mpr (fun h ↦ absurd h hmk0)]
          simp only [q, m, hmn, hc0, Nat.cast_pow]; ring
        · have hE0 := sum_rankDiff_eq_zero (sumProductGraphE (F := F) d n) PE hDE
            sE (fun m' ↦ Finset.range (m' + 1))
            (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else (q ^ (n * (d * n - m')) : ℝ) - c₀) u v
            (fun h ↦ hn_nmem (hmn ▸ h.1))
          rw [hE0, add_zero, hc0, mul_sub_self_eq_sub_one_mul_sq, Nat.cast_pow]
      · rcases eq_or_lt_of_le hmr with hrm | hrm
        · have hH0 := sum_rankDiff_eq_zero (sumProductGraphH (F := F) d n) PH hDH
            (Finset.range n) (fun m' ↦ Finset.range (m' + 1))
            (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else c₀) u v (fun h ↦ by dsimp [PH] at h; omega)
          have hE1 := sum_rankDiff_eq_of (sumProductGraphE (F := F) d n) PE hDE
            sE (fun m' ↦ Finset.range (m' + 1))
            (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else (q ^ (n * (d * n - m')) : ℝ) - c₀) u v
            (hsE (Finset.mem_range.mpr hm_lt)) (Finset.mem_range.mpr (by omega)) hrm.symm
          rw [commonOutNeighbors_sumProductDigraph_card_of_rank_fromCols_eq hrm.symm, hH0, hE1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmk0), Nat.cast_pow]; ring
        · have hH1 := sum_rankDiff_eq_of (sumProductGraphH (F := F) d n) PH hDH
            (Finset.range n) (fun m' ↦ Finset.range (m' + 1))
            (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else c₀) u v
            (Finset.mem_range.mpr hm_lt) (Finset.mem_range.mpr (by omega)) hrm
          have hE0 := sum_rankDiff_eq_zero (sumProductGraphE (F := F) d n) PE hDE
            sE (fun m' ↦ Finset.range (m' + 1))
            (fun m' k' ↦ if m' = 0 ∧ k' = 0 then 0 else (q ^ (n * (d * n - m')) : ℝ) - c₀) u v
            (fun h ↦ by dsimp [PE] at h; omega)
          rw [commonOutNeighbors_sumProductDigraph_card_eq_zero_of_rank_fromCols_gt hrm, hH1, hE0,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmk0)]; simp

/-- Exact decomposition of `A * Aᵀ` for `G = sumProductDigraph d n F` over `ℝ` into the identity
matrix `I`, the all-ones matrix `J`, and the rank-difference graph adjacency matrices
`sumProductGraphF`, `sumProductGraphH`, and `sumProductGraphE` (with coefficient
`q ^ (n * (d * n - m)) - 1` and `m` ranging up to `n` in `sumProductGraphE`). -/
theorem adjMatrix_mul_transpose_sumProductDigraph (d n : ℕ) (F : Type*) [Field F] [Fintype F] :
    let G := sumProductDigraph d n F
    let q := Fintype.card F
    let A := G.adjMatrix ℝ
    let I : Matrix (SumProductVertex d n F) (SumProductVertex d n F) ℝ :=
      let _ := Classical.typeDecidableEq F; 1
    let J : Matrix (SumProductVertex d n F) (SumProductVertex d n F) ℝ := Matrix.of fun _ _ ↦ 1
    A * Aᵀ = ((q ^ (d * n ^ 2) : ℝ) - 1) • I + J -
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Ico (m + 1) (n + 1),
        (sumProductGraphF (F := F) d n m k).adjMatrix ℝ -
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else (sumProductGraphH (F := F) d n m k).adjMatrix ℝ) +
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else
          ((q ^ (n * (d * n - m)) : ℝ) - 1) •
            (sumProductGraphE (F := F) d n m k).adjMatrix ℝ) := by
  have h := adjMatrix_mul_transpose_common d n F 1 (Finset.range (n + 1))
    (Finset.range_mono (Nat.le_succ n)) (Or.inl ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)
  simpa only [one_smul] using h

/-- Equivalent `m < n`-partitioned decomposition of `A * Aᵀ` for `G = sumProductDigraph d n F`
over `ℝ`, absorbing the full-rank `m = n` stratum into `q ^ ((d - 1) * n ^ 2) • J` minus the
diagonal and `m < n` rank strata. -/
theorem adjMatrix_mul_transpose_sumProductDigraph_partitioned (d n : ℕ) (F : Type*) [Field F]
    [Fintype F] :
    let G := sumProductDigraph d n F
    let q := Fintype.card F
    let A := G.adjMatrix ℝ
    let I : Matrix (SumProductVertex d n F) (SumProductVertex d n F) ℝ :=
      let _ := Classical.typeDecidableEq F; 1
    let J : Matrix (SumProductVertex d n F) (SumProductVertex d n F) ℝ := Matrix.of fun _ _ ↦ 1
    let c₀ : ℝ := (q ^ ((d - 1) * n ^ 2) : ℝ)
    A * Aᵀ = ((q ^ (d * n ^ 2) : ℝ) - c₀) • I + c₀ • J -
      c₀ • ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Ico (m + 1) (n + 1),
        (sumProductGraphF (F := F) d n m k).adjMatrix ℝ -
      c₀ • ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else (sumProductGraphH (F := F) d n m k).adjMatrix ℝ) +
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else
          ((q ^ (n * (d * n - m)) : ℝ) - c₀) •
            (sumProductGraphE (F := F) d n m k).adjMatrix ℝ) :=
  adjMatrix_mul_transpose_common d n F _ (Finset.range n) Subset.rfl
    (Or.inr ⟨Finset.notMem_range_self, rfl⟩)

/-- At `d = 2`, `n = 2`, and `F = ZMod 3`, `A * Aᵀ` for `G = sumProductDigraph 2 2 (ZMod 3)` is
not equal to the unadjusted linear combination of `1`, `J`, `sumProductGraphF`,
`sumProductGraphH`, and `sumProductGraphE` with `m < n` and weight `q ^ (n * (n - m)) - 1`. -/
theorem adjMatrix_mul_transpose_ne_literal_formula :
    let G := sumProductDigraph 2 2 (ZMod 3)
    let q := Fintype.card (ZMod 3)
    let A := G.adjMatrix ℝ
    let J : Matrix (SumProductVertex 2 2 (ZMod 3)) (SumProductVertex 2 2 (ZMod 3)) ℝ :=
      Matrix.of fun _ _ ↦ 1
    A * Aᵀ ≠ ((q ^ (2 * 2 ^ 2) : ℝ) - 1) • (1 : Matrix _ _ ℝ) + J -
      ∑ m ∈ Finset.range 2, ∑ k ∈ Finset.Ico (m + 1) (2 + 1),
        (sumProductGraphF (F := ZMod 3) 2 2 m k).adjMatrix ℝ -
      ∑ m ∈ Finset.range 2, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else
          (sumProductGraphH (F := ZMod 3) 2 2 m k).adjMatrix ℝ) +
      ∑ m ∈ Finset.range 2, ∑ k ∈ Finset.range (m + 1),
        (if m = 0 ∧ k = 0 then 0 else
          ((q ^ (2 * (2 - m)) : ℝ) - 1) •
            (sumProductGraphE (F := ZMod 3) 2 2 m k).adjMatrix ℝ) := by
  intro G q A J heq
  obtain ⟨u, v, huv, hrank, hcard, _⟩ :=
    exists_vertices_rank_eq_commonOutNeighbors_gt_one (d := 2) (n := 2) (by omega) (by omega)
      (ZMod 3)
  have huv_eq := congrArg (fun M ↦ M u v) heq
  have hlhs : (A * Aᵀ) u v = 81 := by
    dsimp only [A, G]
    rw [Digraph.adjMatrix_mul_transpose_apply, ← card_commonOutNeighbors_eq_ncard, hcard,
      ZMod.card]
    norm_num
  have hF0 : (∑ m ∈ Finset.range 2, ∑ k ∈ Finset.Ico (m + 1) (2 + 1),
      (sumProductGraphF (F := ZMod 3) 2 2 m k).adjMatrix ℝ) u v = 0 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Digraph.adjMatrix_apply_of_not_adj fun hadj ↦ ?_
    rw [sumProductGraphF_adj] at hadj
    rw [Finset.mem_range] at hm
    omega
  have hH0 : (∑ m ∈ Finset.range 2, ∑ k ∈ Finset.range (m + 1),
      (if m = 0 ∧ k = 0 then (0 : Matrix _ _ ℝ) else
        (sumProductGraphH (F := ZMod 3) 2 2 m k).adjMatrix ℝ)) u v = 0 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs
    · rfl
    · refine Digraph.adjMatrix_apply_of_not_adj fun hadj ↦ ?_
      rw [sumProductGraphH_adj] at hadj
      rw [Finset.mem_range] at hm
      omega
  have hE0 : (∑ m ∈ Finset.range 2, ∑ k ∈ Finset.range (m + 1),
      (if m = 0 ∧ k = 0 then (0 : Matrix _ _ ℝ) else
        ((q ^ (2 * (2 - m)) : ℝ) - 1) •
          (sumProductGraphE (F := ZMod 3) 2 2 m k).adjMatrix ℝ)) u v = 0 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs
    · rfl
    · rw [Matrix.smul_apply, smul_eq_mul, Digraph.adjMatrix_apply_of_not_adj, mul_zero]
      intro hadj
      rw [sumProductGraphE_adj] at hadj
      rw [Finset.mem_range] at hm
      omega
  have hJuv : J u v = 1 := rfl
  rw [hlhs, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_ne huv, smul_zero, zero_add, hJuv,
    hF0, hH0, hE0] at huv_eq
  norm_num at huv_eq

end Papers.arxiv_2106_03319
