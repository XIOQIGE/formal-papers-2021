module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Farnan, Franklin H. J. Kenter, "A
   Tale of Two Limits: An Extremal Pagerank Problem", arXiv:2104.07727,
   https://arxiv.org/abs/2104.07727. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07727.PageRank

/-!
# The Ladder Digraph $\Gamma(k)$, $\alpha = 1$ Limit, and Stationary Equations

This module formalizes the $k + 3$-vertex ladder digraph $\Gamma(k)$ of Section 2.1 of Farnan and
Kenter, *A Tale of Two Limits: An Extremal Pagerank Problem* (`arXiv:2104.07727`, 2021), its
exact vertex outdegrees, the $\alpha = 1$ absorbing PageRank distribution (`π_a = 1`) and Markov
chain convergence, and the exact stationary PageRank equations for $0 \le \alpha < 1$.

## Main declarations

- `Papers.arxiv_2104_07727.LadderVertex`, `Papers.arxiv_2104_07727.card_ladderVertex`,
  `Papers.arxiv_2104_07727.sum_ladderVertex`: the $k + 3$-element vertex type
  $\{C_1, C_2, B_1, \dots, B_k, A\}$ (with $B_1, \dots, B_k$ indexed by `i : Fin k`).
- `Papers.arxiv_2104_07727.ladderDigraph`: the directed graph $\Gamma(k)$ on `LadderVertex k`,
  together with exact outdegrees `outDegree_ladderDigraph_c1`, `outDegree_ladderDigraph_c2`,
  `outDegree_ladderDigraph_b`, `outDegree_ladderDigraph_a`, and
  `outDegree_ladderDigraph_ne_zero`.
- `Papers.arxiv_2104_07727.isUnichain_pageRankMatrix_ladderDigraph_one`,
  `Papers.arxiv_2104_07727.isPageRankConvergent_ladderDigraph_one`,
  `Papers.arxiv_2104_07727.pageRankVector_ladderDigraph_one`,
  `Papers.arxiv_2104_07727.isPageRankVector_ladderDigraph_one_iff`,
  `Papers.arxiv_2104_07727.tendsto_pageRankMatrix_ladderDigraph_one_pow`: Section 2.2.1
  characterization and convergence for $\alpha = 1$.
- `Papers.arxiv_2104_07727.ladder_stationary_sum_eq_one`,
  `Papers.arxiv_2104_07727.ladder_stationary_pos`,
  `Papers.arxiv_2104_07727.ladder_stationary_c2_pos`,
  `Papers.arxiv_2104_07727.ladder_stationary_b_pos`,
  `Papers.arxiv_2104_07727.ladder_stationary_eq_c1`,
  `Papers.arxiv_2104_07727.ladder_stationary_eq_c2`,
  `Papers.arxiv_2104_07727.ladder_stationary_c1_eq_c2`,
  `Papers.arxiv_2104_07727.ladder_stationary_c2_reduced`,
  `Papers.arxiv_2104_07727.ladder_stationary_eq_b_zero`,
  `Papers.arxiv_2104_07727.ladder_stationary_eq_b_succ`,
  `Papers.arxiv_2104_07727.ladder_stationary_eq_a`: exact stationary equations on $\Gamma(k)$
  for $1 \le k$ and $0 \le \alpha < 1$.

## Source correspondence

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`, Sections 2.1,
  2.2.1, and 2.2.3):
  - Section 2.1: `LadderVertex`, `card_ladderVertex`, `sum_ladderVertex`, `ladderDigraph`,
    `outDegree_ladderDigraph_c1`, `outDegree_ladderDigraph_c2`, `outDegree_ladderDigraph_b`,
    `outDegree_ladderDigraph_a`, `outDegree_ladderDigraph_ne_zero`.
  - Section 2.2.1: `isUnichain_pageRankMatrix_ladderDigraph_one`,
    `isPageRankConvergent_ladderDigraph_one`, `pageRankVector_ladderDigraph_one`,
    `isPageRankVector_ladderDigraph_one_iff`, `tendsto_pageRankMatrix_ladderDigraph_one_pow`.
  - Section 2.2.3: `ladder_stationary_sum_eq_one`, `ladder_stationary_pos`,
    `ladder_stationary_c2_pos`, `ladder_stationary_b_pos`, `ladder_stationary_eq_c1`,
    `ladder_stationary_eq_c2`, `ladder_stationary_c1_eq_c2`, `ladder_stationary_c2_reduced`,
    `ladder_stationary_eq_b_zero`, `ladder_stationary_eq_b_succ`, `ladder_stationary_eq_a`.

## Formalization Notes

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`, Section 2.2.3,
  lines 589, 598, and 614): the displayed equations for $\pi_{C_1}$ and $\Delta \pi_{C_1}$ omit
  the $\alpha = 1 - 1/k$ factor on the $\pi_{C_2}/3$ term (writing $\pi_{C_2}/3$ or
  $\pi_{C_1}/3$ instead of $(1 - 1/k)\pi_{C_2}/3$). Here `ladder_stationary_eq_c1` states the
  corrected equation with `α * π .c2 / 3`.
-/

public section

namespace Papers.arxiv_2104_07727

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Topology

section LadderDigraphDef

/-- The $k + 3$ vertices of the ladder digraph $\Gamma(k)$: `c1`, `c2`, `b i` for `i : Fin k`
(representing $B_{i+1}$), and `a`. -/
inductive LadderVertex (k : ℕ) : Type
  | c1
  | c2
  | b (i : Fin k)
  | a
  deriving DecidableEq

instance instNonemptyLadderVertex (k : ℕ) : Nonempty (LadderVertex k) := ⟨.c1⟩

/-- Explicit bijection between `LadderVertex k` and `Fin (k + 3)`. -/
def ladderVertexEquivFin (k : ℕ) : LadderVertex k ≃ Fin (k + 3) where
  toFun
    | .c1 => 0
    | .c2 => Fin.succ 0
    | .a => Fin.succ (Fin.succ 0)
    | .b i => Fin.succ (Fin.succ (Fin.succ i))
  invFun := Fin.cases .c1 (Fin.cases .c2 (Fin.cases .a LadderVertex.b))
  left_inv v := by cases v <;> rfl
  right_inv := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl))

instance instFintypeLadderVertex (k : ℕ) : Fintype (LadderVertex k) :=
  Fintype.ofEquiv (Fin (k + 3)) (ladderVertexEquivFin k).symm

/-- `LadderVertex k` has cardinality `k + 3`. -/
@[simp]
theorem card_ladderVertex (k : ℕ) : Fintype.card (LadderVertex k) = k + 3 := by
  rw [Fintype.card_congr (ladderVertexEquivFin k), Fintype.card_fin]

/-- Sum over `LadderVertex k` decomposes into `.c1`, `.c2`, the `k` vertices `.b i`, and `.a`. -/
theorem sum_ladderVertex (k : ℕ) (f : LadderVertex k → ℝ) :
    (∑ v : LadderVertex k, f v) = f .c1 + f .c2 + (∑ i : Fin k, f (.b i)) + f .a := by
  rw [← Equiv.sum_comp (ladderVertexEquivFin k).symm f,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  change f .c1 + (f .c2 + (f .a + ∑ i : Fin k, f (.b i))) = _
  ring

/-- Adjacency predicate for the $k + 3$-vertex ladder digraph $\Gamma(k)$. -/
@[expose] def ladderAdj (k : ℕ) : LadderVertex k → LadderVertex k → Prop
  | .c1, w => w = .c1 ∨ w = .c2
  | .c2, w => w = .c1 ∨ w = .c2 ∨ ∃ hk : 0 < k, w = .b ⟨0, hk⟩
  | .b i, w =>
      w = .c1 ∨ w = .c2 ∨
        (∃ hi : i.1 + 1 < k, w = .b ⟨i.1 + 1, hi⟩) ∨ (i.1 + 1 = k ∧ w = .a)
  | .a, w => w = .a

/-- The $k + 3$-vertex ladder digraph $\Gamma(k)$:
- `c1` has arcs to `c1` and `c2`;
- `c2` has arcs to `c1`, `c2`, and `b ⟨0, hk⟩` when `0 < k`;
- `b i` has arcs to `c1`, `c2`, and either `b ⟨i.1 + 1, hi⟩` (if `i.1 + 1 < k`) or `a`
  (if `i.1 + 1 = k`);
- `a` has a self-loop only to `a`. -/
@[expose] def ladderDigraph (k : ℕ) : Digraph (LadderVertex k) where
  Adj := ladderAdj k

/-- Adjacency from `c1` in `ladderDigraph k`. -/
@[simp]
theorem ladderDigraph_adj_c1 (k : ℕ) (w : LadderVertex k) :
    (ladderDigraph k).Adj .c1 w ↔ w = .c1 ∨ w = .c2 :=
  Iff.rfl

/-- Adjacency from `c2` in `ladderDigraph k`. -/
@[simp]
theorem ladderDigraph_adj_c2 (k : ℕ) (w : LadderVertex k) :
    (ladderDigraph k).Adj .c2 w ↔ w = .c1 ∨ w = .c2 ∨ ∃ hk : 0 < k, w = .b ⟨0, hk⟩ :=
  Iff.rfl

/-- Adjacency from `b i` in `ladderDigraph k`. -/
@[simp]
theorem ladderDigraph_adj_b (k : ℕ) (i : Fin k) (w : LadderVertex k) :
    (ladderDigraph k).Adj (.b i) w ↔
      w = .c1 ∨ w = .c2 ∨
        (∃ hi : i.1 + 1 < k, w = .b ⟨i.1 + 1, hi⟩) ∨ (i.1 + 1 = k ∧ w = .a) :=
  Iff.rfl

/-- Adjacency from `a` in `ladderDigraph k`. -/
@[simp]
theorem ladderDigraph_adj_a (k : ℕ) (w : LadderVertex k) :
    (ladderDigraph k).Adj .a w ↔ w = .a :=
  Iff.rfl

instance instDecidableRelLadderDigraphAdj (k : ℕ) : DecidableRel (ladderDigraph k).Adj
  | .c1, w => decidable_of_iff (w = .c1 ∨ w = .c2) (ladderDigraph_adj_c1 k w).symm
  | .c2, w =>
    if hk : 0 < k then
      decidable_of_iff (w = .c1 ∨ w = .c2 ∨ w = .b ⟨0, hk⟩) (by
        rw [ladderDigraph_adj_c2]
        exact or_congr_right (or_congr_right ⟨fun hb ↦ ⟨hk, hb⟩, fun ⟨_, hb⟩ ↦ hb⟩))
    else
      decidable_of_iff (w = .c1 ∨ w = .c2) (by
        rw [ladderDigraph_adj_c2]
        exact or_congr_right
          ⟨Or.inl, fun h ↦ h.elim id fun ⟨hk', _⟩ ↦ absurd hk' hk⟩)
  | .b i, w =>
    if hi : i.1 + 1 < k then
      decidable_of_iff (w = .c1 ∨ w = .c2 ∨ w = .b ⟨i.1 + 1, hi⟩) (by
        rw [ladderDigraph_adj_b]
        exact or_congr_right (or_congr_right
          ⟨fun hb ↦ Or.inl ⟨hi, hb⟩,
           fun h ↦ h.elim (fun ⟨_, hb⟩ ↦ hb)
             fun ⟨heq, _⟩ ↦ absurd heq (Nat.ne_of_lt hi)⟩))
    else
      decidable_of_iff (w = .c1 ∨ w = .c2 ∨ (i.1 + 1 = k ∧ w = .a)) (by
        rw [ladderDigraph_adj_b]
        exact or_congr_right (or_congr_right
          ⟨Or.inr, fun h ↦ h.elim (fun ⟨hi', _⟩ ↦ absurd hi' hi) id⟩))
  | .a, w => decidable_of_iff (w = .a) (ladderDigraph_adj_a k w).symm

/-- `c2` has an arc to `b i` in `ladderDigraph k` iff `i.1 = 0`. -/
theorem ladderDigraph_adj_c2_b (k : ℕ) (i : Fin k) :
    (ladderDigraph k).Adj .c2 (.b i) ↔ i.1 = 0 := by
  simp only [ladderDigraph_adj_c2, reduceCtorEq, false_or, LadderVertex.b.injEq, Fin.ext_iff]
  exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨i.pos, hi⟩⟩

/-- `b i` has an arc to `b j` in `ladderDigraph k` iff `j.1 = i.1 + 1`. -/
theorem ladderDigraph_adj_b_b (k : ℕ) (i j : Fin k) :
    (ladderDigraph k).Adj (.b i) (.b j) ↔ j.1 = i.1 + 1 := by
  simp only [ladderDigraph_adj_b, reduceCtorEq, false_or, and_false, or_false,
    LadderVertex.b.injEq, Fin.ext_iff]
  exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨hj ▸ j.isLt, hj⟩⟩

/-- `b i` has an arc to `a` in `ladderDigraph k` iff `i.1 + 1 = k`. -/
theorem ladderDigraph_adj_b_a (k : ℕ) (i : Fin k) :
    (ladderDigraph k).Adj (.b i) .a ↔ i.1 + 1 = k := by
  simp [ladderDigraph_adj_b]

/-- Outdegree of `c1` in `ladderDigraph k` is `2`. -/
theorem outDegree_ladderDigraph_c1 (k : ℕ) : (ladderDigraph k).outDegree .c1 = 2 := by
  rw [(ladderDigraph k).outDegree_eq_card_filter]
  have hset :
      {w ∈ (Finset.univ : Finset (LadderVertex k)) | (ladderDigraph k).Adj .c1 w} =
        {.c1, .c2} := by
    ext w
    cases w <;> simp
  rw [hset]
  simp

/-- Outdegree of `c2` in `ladderDigraph k` is `3` for `1 ≤ k`. -/
theorem outDegree_ladderDigraph_c2 {k : ℕ} (hk : 1 ≤ k) :
    (ladderDigraph k).outDegree .c2 = 3 := by
  rw [(ladderDigraph k).outDegree_eq_card_filter]
  have hset :
      {w ∈ (Finset.univ : Finset (LadderVertex k)) | (ladderDigraph k).Adj .c2 w} =
        {.c1, .c2, .b ⟨0, hk⟩} := by
    ext w
    cases w with
    | c1 | c2 | a => simp
    | b j => simp [Fin.ext_iff, j.pos]
  rw [hset]
  simp

/-- Outdegree of `b i` in `ladderDigraph k` is `3`. -/
theorem outDegree_ladderDigraph_b {k : ℕ} (i : Fin k) :
    (ladderDigraph k).outDegree (.b i) = 3 := by
  rw [(ladderDigraph k).outDegree_eq_card_filter]
  by_cases hi : i.1 + 1 < k
  · have hset :
        {w ∈ (Finset.univ : Finset (LadderVertex k)) | (ladderDigraph k).Adj (.b i) w} =
          {.c1, .c2, .b ⟨i.1 + 1, hi⟩} := by
      ext w
      cases w with
      | c1 | c2 => simp
      | b j => simp [Fin.ext_iff, hi]
      | a => simp [Nat.ne_of_lt hi]
    rw [hset]
    simp
  · have hik : i.1 + 1 = k := by omega
    have hset :
        {w ∈ (Finset.univ : Finset (LadderVertex k)) | (ladderDigraph k).Adj (.b i) w} =
          {.c1, .c2, .a} := by
      ext w
      cases w with
      | c1 | c2 => simp
      | b j => simp; omega
      | a => simp [hik]
    rw [hset]
    simp

/-- Outdegree of `a` in `ladderDigraph k` is `1`. -/
theorem outDegree_ladderDigraph_a (k : ℕ) : (ladderDigraph k).outDegree .a = 1 := by
  rw [(ladderDigraph k).outDegree_eq_card_filter]
  have hset :
      {w ∈ (Finset.univ : Finset (LadderVertex k)) | (ladderDigraph k).Adj .a w} = {.a} := by
    ext w
    cases w <;> simp
  rw [hset]
  simp

/-- Every vertex of `ladderDigraph k` has nonzero outdegree. -/
theorem outDegree_ladderDigraph_ne_zero {k : ℕ} (v : LadderVertex k) :
    (ladderDigraph k).outDegree v ≠ 0 := by
  cases v with
  | c1 => simp [outDegree_ladderDigraph_c1]
  | c2 =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [(ladderDigraph 0).outDegree_eq_card_filter]
      have hset :
          {w ∈ (Finset.univ : Finset (LadderVertex 0)) | (ladderDigraph 0).Adj .c2 w} =
            {.c1, .c2} := by
        ext w
        cases w <;> simp
      rw [hset]
      simp
    · simp [outDegree_ladderDigraph_c2 hk]
  | b i => simp [outDegree_ladderDigraph_b]
  | a => simp [outDegree_ladderDigraph_a]

end LadderDigraphDef

section AlphaOne

private lemma pageRankMatrix_one_transpose_nonneg (k : ℕ) (n : ℕ) (u v : LadderVertex k) :
    0 ≤ (((pageRankMatrix (ladderDigraph k) 1).transpose) ^ n) u v := by
  have hS := isStochasticMatrix_pageRankMatrix_transpose (ladderDigraph k) zero_le_one le_rfl
  induction n generalizing u v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hS.nonneg u z) (ih z v)

private lemma pageRankMatrix_one_transpose_pos_of_adj {k : ℕ}
    {u v : LadderVertex k} (hadj : (ladderDigraph k).Adj u v) :
    0 < (pageRankMatrix (ladderDigraph k) 1).transpose u v := by
  rw [Matrix.transpose_apply, pageRankMatrix_apply_of_adj 1 hadj]
  have hdeg : 0 < ((ladderDigraph k).outDegree u : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (outDegree_ladderDigraph_ne_zero u))
  simp only [sub_self, zero_div, add_zero]
  exact div_pos zero_lt_one hdeg

private lemma pageRankMatrix_one_transpose_pow_step {k : ℕ}
    {u v w : LadderVertex k} {n : ℕ} (hadj : (ladderDigraph k).Adj u v)
    (hpos : 0 < (((pageRankMatrix (ladderDigraph k) 1).transpose) ^ n) v w) :
    0 < (((pageRankMatrix (ladderDigraph k) 1).transpose) ^ (n + 1)) u w := by
  have hS := isStochasticMatrix_pageRankMatrix_transpose (ladderDigraph k) zero_le_one le_rfl
  rw [pow_succ', Matrix.mul_apply]
  refine Finset.sum_pos'
    (fun z _ ↦ mul_nonneg (hS.nonneg u z) (pageRankMatrix_one_transpose_nonneg k n z w))
    ⟨v, Finset.mem_univ v, mul_pos (pageRankMatrix_one_transpose_pos_of_adj hadj) hpos⟩

private lemma pageRankMatrix_one_transpose_pow_b_a {k : ℕ} :
    ∀ d : ℕ, ∀ i : Fin k, k - i.1 = d →
      0 < (((pageRankMatrix (ladderDigraph k) 1).transpose) ^ d) (.b i) .a
  | 0, i, hd => absurd hd (by omega)
  | 1, i, hd => by
    have hadj : (ladderDigraph k).Adj (.b i) .a := (ladderDigraph_adj_b_a k i).mpr (by omega)
    simpa using pageRankMatrix_one_transpose_pos_of_adj hadj
  | d + 2, i, hd => by
    have hi : i.1 + 1 < k := by omega
    let i' : Fin k := ⟨i.1 + 1, hi⟩
    have hadj : (ladderDigraph k).Adj (.b i) (.b i') := (ladderDigraph_adj_b_b k i i').mpr rfl
    exact pageRankMatrix_one_transpose_pow_step hadj
      (pageRankMatrix_one_transpose_pow_b_a (d + 1) i' (by dsimp [i']; omega))

/-- For `1 ≤ k` and `α = 1`, `(pageRankMatrix (ladderDigraph k) 1).transpose` is a finite
matrix unichain, since every vertex reaches the absorbing vertex `a` in at most `k + 2` steps. -/
theorem isUnichain_pageRankMatrix_ladderDigraph_one {k : ℕ} (hk : 1 ≤ k) :
    (pageRankMatrix (ladderDigraph k) 1).transpose.IsUnichain := by
  have hS := isStochasticMatrix_pageRankMatrix_transpose (ladderDigraph k) zero_le_one le_rfl
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hS]
  refine ⟨.a, fun x ↦ ?_⟩
  cases x with
  | a => exact ⟨0, by simp⟩
  | b i => exact ⟨k - i.1, pageRankMatrix_one_transpose_pow_b_a (k - i.1) i rfl⟩
  | c2 =>
    have hadj : (ladderDigraph k).Adj .c2 (.b ⟨0, hk⟩) :=
      (ladderDigraph_adj_c2_b k ⟨0, hk⟩).mpr rfl
    exact ⟨k + 1, pageRankMatrix_one_transpose_pow_step hadj
      (pageRankMatrix_one_transpose_pow_b_a k ⟨0, hk⟩ (by simp))⟩
  | c1 =>
    have hadj_c1 : (ladderDigraph k).Adj .c1 .c2 := by simp
    have hadj_c2 : (ladderDigraph k).Adj .c2 (.b ⟨0, hk⟩) :=
      (ladderDigraph_adj_c2_b k ⟨0, hk⟩).mpr rfl
    exact ⟨k + 2, pageRankMatrix_one_transpose_pow_step hadj_c1
      (pageRankMatrix_one_transpose_pow_step hadj_c2
        (pageRankMatrix_one_transpose_pow_b_a k ⟨0, hk⟩ (by simp)))⟩

private lemma pageRankMatrix_one_apply_a (k : ℕ) (v : LadderVertex k) :
    pageRankMatrix (ladderDigraph k) 1 v .a =
      (Pi.single .a (1 : ℝ) : LadderVertex k → ℝ) v := by
  have hdeg : (ladderDigraph k).outDegree .a ≠ 0 := by simp [outDegree_ladderDigraph_a]
  by_cases hv : v = .a
  · subst hv
    have hadj : (ladderDigraph k).Adj .a .a := by simp
    rw [pageRankMatrix_apply_of_adj 1 hadj, outDegree_ladderDigraph_a]
    simp
  · have hnadj : ¬ (ladderDigraph k).Adj .a v := by simp [hv]
    rw [pageRankMatrix_apply_of_not_adj 1 hdeg hnadj, Pi.single_eq_of_ne hv]
    simp

/-- When `α = 1` and `1 ≤ k`, the canonical PageRank vector of `ladderDigraph k` concentrates all
mass at `a` (`π_a = 1` and `π_v = 0` for `v ≠ a`). -/
theorem pageRankVector_ladderDigraph_one {k : ℕ} (hk : 1 ≤ k) :
    pageRankVector (ladderDigraph k) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hk) =
      Pi.single .a 1 := by
  symm
  refine eq_pageRankVector_of_isPageRankVector (isUnichain_pageRankMatrix_ladderDigraph_one hk) ?_
  rw [isPageRankVector_iff, isProbDist_iff]
  refine ⟨⟨fun v ↦ ?_, by simp⟩, ?_⟩
  · by_cases hv : v = .a <;> simp [hv]
  · ext v
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single .a (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one,
      pageRankMatrix_one_apply_a]

/-- Characterization of PageRank vectors of `ladderDigraph k` at `α = 1` for `1 ≤ k`. -/
theorem isPageRankVector_ladderDigraph_one_iff {k : ℕ} (hk : 1 ≤ k) (π : LadderVertex k → ℝ) :
    IsPageRankVector (ladderDigraph k) 1 π ↔ π = Pi.single .a 1 := by
  constructor
  · intro hπ
    exact (eq_pageRankVector_of_isPageRankVector
      (isUnichain_pageRankMatrix_ladderDigraph_one hk) hπ).trans
      (pageRankVector_ladderDigraph_one hk)
  · rintro rfl
    rw [← pageRankVector_ladderDigraph_one hk]
    exact isPageRankVector_pageRankVector _ _ _

private lemma pageRankMatrix_one_transpose_pow_a (k : ℕ) (m : ℕ) :
    (((pageRankMatrix (ladderDigraph k) 1).transpose) ^ m) .a .a = 1 ∧
      ∀ z : LadderVertex k, z ≠ .a →
        (((pageRankMatrix (ladderDigraph k) 1).transpose) ^ m) .a z = 0 := by
  induction m with
  | zero =>
    refine ⟨by simp, fun z hz ↦ ?_⟩
    simp [Ne.symm hz]
  | succ m ih =>
    obtain ⟨ih_a, ih_ne⟩ := ih
    have hrow (z : LadderVertex k) :
        (((pageRankMatrix (ladderDigraph k) 1).transpose) ^ (m + 1)) .a z =
          (pageRankMatrix (ladderDigraph k) 1).transpose .a z := by
      rw [pow_succ, Matrix.mul_apply,
        Finset.sum_eq_single .a (fun w _ hw ↦ by rw [ih_ne w hw, zero_mul])
          (fun ha ↦ absurd (Finset.mem_univ _) ha),
        ih_a, one_mul]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [hrow .a, Matrix.transpose_apply, pageRankMatrix_one_apply_a]
      simp
    · rw [hrow z, Matrix.transpose_apply, pageRankMatrix_one_apply_a, Pi.single_eq_of_ne hz]

private lemma uniqueClosedClass_pageRankMatrix_ladderDigraph_one {k : ℕ} (hk : 1 ≤ k) :
    (isUnichain_pageRankMatrix_ladderDigraph_one hk).uniqueClosedClass =
      ({.a} : Set (LadderVertex k)) := by
  symm
  refine (isUnichain_pageRankMatrix_ladderDigraph_one hk).uniqueClosedClass_eq
    ⟨⟨.a, ?_⟩, fun x hx z hz ↦ ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · subst h
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    · rintro ⟨⟨m, hm⟩, _⟩
      by_contra hz
      have h0 := (pageRankMatrix_one_transpose_pow_a k m).2 z hz
      linarith
  · rw [Set.mem_singleton_iff] at hx hz
    subst hx
    rw [Matrix.transpose_apply, pageRankMatrix_one_apply_a, Pi.single_eq_of_ne hz]

/-- For `1 ≤ k`, `ladderDigraph k` is PageRank-convergent at `α = 1`. -/
theorem isPageRankConvergent_ladderDigraph_one {k : ℕ} (hk : 1 ≤ k) :
    IsPageRankConvergent (ladderDigraph k) 1 := by
  refine ⟨isUnichain_pageRankMatrix_ladderDigraph_one hk, fun x hx ↦ ?_⟩
  rw [uniqueClosedClass_pageRankMatrix_ladderDigraph_one hk, Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨0, fun m _ ↦ by rw [(pageRankMatrix_one_transpose_pow_a k m).1]; exact zero_lt_one⟩

/-- Markov-chain limiting characterization at `α = 1` for `1 ≤ k`: every column of
`(pageRankMatrix (ladderDigraph k) 1) ^ t` converges to `Pi.single .a 1` as `t → ∞`. -/
theorem tendsto_pageRankMatrix_ladderDigraph_one_pow {k : ℕ} (hk : 1 ≤ k)
    (i j : LadderVertex k) :
    Tendsto (fun t : ℕ ↦ ((pageRankMatrix (ladderDigraph k) 1) ^ t) i j) atTop
      (𝓝 ((Pi.single .a (1 : ℝ) : LadderVertex k → ℝ) i)) := by
  simpa only [pageRankVector_ladderDigraph_one hk] using
    (isPageRankConvergent_ladderDigraph_one hk).tendsto_pow i j

end AlphaOne

section StationaryEquations

private lemma ladder_stationary_coord {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (v : LadderVertex k) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π v = (1 - α) / ((k : ℝ) + 3) +
      (if (ladderDigraph k).Adj .c1 v then α * π .c1 / 2 else 0) +
      (if (ladderDigraph k).Adj .c2 v then α * π .c2 / 3 else 0) +
      (∑ i : Fin k, if (ladderDigraph k).Adj (.b i) v then α * π (.b i) / 3 else 0) +
      (if (ladderDigraph k).Adj .a v then α * π .a else 0) := by
  intro π
  have hpr : IsPageRankVector (ladderDigraph k) α π := isPageRankVector_pageRankVector _ _ _
  have hstat := congrFun hpr.2 v
  simp only [Matrix.mulVec, dotProduct] at hstat
  have hcard : (Fintype.card (LadderVertex k) : ℝ) = (k : ℝ) + 3 := by
    rw [card_ladderVertex]
    push_cast
    ring
  have hterm (u : LadderVertex k) :
      pageRankMatrix (ladderDigraph k) α v u * π u =
        (if (ladderDigraph k).Adj u v then
          (α / ((ladderDigraph k).outDegree u : ℝ)) * π u else 0) +
        ((1 - α) / ((k : ℝ) + 3)) * π u := by
    by_cases hadj : (ladderDigraph k).Adj u v
    · rw [pageRankMatrix_apply_of_adj α hadj, hcard]
      split_ifs
      ring
    · rw [pageRankMatrix_apply_of_not_adj α (outDegree_ladderDigraph_ne_zero u) hadj, hcard]
      split_ifs
      ring
  rw [← hstat]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpr.1.sum_eq_one, mul_one, sum_ladderVertex]
  have hc1 :
      (if (ladderDigraph k).Adj .c1 v then
        (α / ((ladderDigraph k).outDegree .c1 : ℝ)) * π .c1 else 0) =
      if (ladderDigraph k).Adj .c1 v then α * π .c1 / 2 else 0 := by
    by_cases h : (ladderDigraph k).Adj .c1 v <;> simp [h, outDegree_ladderDigraph_c1]
    ring
  have hc2 :
      (if (ladderDigraph k).Adj .c2 v then
        (α / ((ladderDigraph k).outDegree .c2 : ℝ)) * π .c2 else 0) =
      if (ladderDigraph k).Adj .c2 v then α * π .c2 / 3 else 0 := by
    by_cases h : (ladderDigraph k).Adj .c2 v <;> simp [h, outDegree_ladderDigraph_c2 hk]
    ring
  have hb (i : Fin k) :
      (if (ladderDigraph k).Adj (.b i) v then
        (α / ((ladderDigraph k).outDegree (.b i) : ℝ)) * π (.b i) else 0) =
      if (ladderDigraph k).Adj (.b i) v then α * π (.b i) / 3 else 0 := by
    by_cases h : (ladderDigraph k).Adj (.b i) v <;> simp [h, outDegree_ladderDigraph_b i]
    ring
  have ha :
      (if (ladderDigraph k).Adj .a v then
        (α / ((ladderDigraph k).outDegree .a : ℝ)) * π .a else 0) =
      if (ladderDigraph k).Adj .a v then α * π .a else 0 := by
    rw [outDegree_ladderDigraph_a]
    simp
  rw [hc1, hc2, ha]
  simp_rw [hb]
  ring

/-- Normalization of the stationary PageRank vector on `ladderDigraph k` for `0 ≤ α < 1`:
`π .c1 + π .c2 + (∑ i : Fin k, π (.b i)) + π .a = 1`. -/
theorem ladder_stationary_sum_eq_one {k : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π .c1 + π .c2 + (∑ i : Fin k, π (.b i)) + π .a = 1 := by
  intro π
  rw [← sum_ladderVertex]
  exact (isPageRankVector_pageRankVector _ _ _).1.sum_eq_one

/-- Every entry of the stationary PageRank vector of `ladderDigraph k` is strictly positive for
`0 ≤ α < 1`. -/
theorem ladder_stationary_pos {k : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (v : LadderVertex k) :
    0 < pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁) v := by
  let π := pageRankVector (ladderDigraph k) α
    (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
  have hpr : IsPageRankVector (ladderDigraph k) α π := isPageRankVector_pageRankVector _ _ _
  have hstat := congrFun hpr.2 v
  simp only [Matrix.mulVec, dotProduct] at hstat
  change 0 < π v
  rw [← hstat]
  have hpos : ∀ u, 0 < pageRankMatrix (ladderDigraph k) α v u :=
    fun u ↦ pageRankMatrix_pos_of_lt_one (ladderDigraph k) hα₀ hα₁ v u
  have hex : ∃ u : LadderVertex k, 0 < π u := by
    by_contra hall
    push Not at hall
    have hsum : (∑ u : LadderVertex k, π u) ≤ 0 := Finset.sum_nonpos fun u _ ↦ hall u
    linarith [hpr.1.sum_eq_one]
  obtain ⟨u₀, hu₀⟩ := hex
  exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (hpos u).le (hpr.1.nonneg u))
    ⟨u₀, Finset.mem_univ u₀, mul_pos (hpos u₀) hu₀⟩

/-- Positivity of `π .c2` on `ladderDigraph k` for `0 ≤ α < 1`. -/
theorem ladder_stationary_c2_pos {k : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    0 < pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁) .c2 :=
  ladder_stationary_pos hα₀ hα₁ .c2

/-- Positivity of `π (.b i)` on `ladderDigraph k` for `0 ≤ α < 1`. -/
theorem ladder_stationary_b_pos {k : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (i : Fin k) :
    0 < pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁) (.b i) :=
  ladder_stationary_pos hα₀ hα₁ (.b i)

/-- Exact stationary equation at `c1` on `ladderDigraph k` for `1 ≤ k` and `0 ≤ α < 1`. -/
theorem ladder_stationary_eq_c1 {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π .c1 = (1 - α) / ((k : ℝ) + 3) + α * (∑ i : Fin k, π (.b i)) / 3 +
      α * π .c2 / 3 + α * π .c1 / 2 := by
  intro π
  have h := ladder_stationary_coord hk hα₀ hα₁ .c1
  dsimp only at h
  simp only [ladderDigraph_adj_c1, true_or, ↓reduceIte, ladderDigraph_adj_c2,
    ladderDigraph_adj_b, ladderDigraph_adj_a, reduceCtorEq] at h
  rw [← Finset.sum_div, ← Finset.mul_sum] at h
  dsimp only [π]
  nth_rw 1 [h]
  ring

/-- Exact stationary equation at `c2` on `ladderDigraph k` for `1 ≤ k` and `0 ≤ α < 1`. -/
theorem ladder_stationary_eq_c2 {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π .c2 = (1 - α) / ((k : ℝ) + 3) + α * (∑ i : Fin k, π (.b i)) / 3 +
      α * π .c2 / 3 + α * π .c1 / 2 := by
  intro π
  have h := ladder_stationary_coord hk hα₀ hα₁ .c2
  dsimp only at h
  simp only [ladderDigraph_adj_c1, or_true, ↓reduceIte, ladderDigraph_adj_c2, true_or,
    ladderDigraph_adj_b, ladderDigraph_adj_a, reduceCtorEq] at h
  rw [← Finset.sum_div, ← Finset.mul_sum] at h
  dsimp only [π]
  nth_rw 1 [h]
  ring

/-- Symmetry between `c1` and `c2` in the stationary distribution of `ladderDigraph k`:
`π .c1 = π .c2` for `1 ≤ k` and `0 ≤ α < 1`. -/
theorem ladder_stationary_c1_eq_c2 {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π .c1 = π .c2 :=
  (ladder_stationary_eq_c1 hk hα₀ hα₁).trans (ladder_stationary_eq_c2 hk hα₀ hα₁).symm

/-- Reduced stationary equation for `π .c2` on `ladderDigraph k` for `1 ≤ k` and `0 ≤ α < 1`:
`π .c2 = (1 - α) / (k + 3) + α * (∑ i : Fin k, π (.b i)) / 3 + 5 * α * π .c2 / 6`. -/
theorem ladder_stationary_c2_reduced {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π .c2 = (1 - α) / ((k : ℝ) + 3) + α * (∑ i : Fin k, π (.b i)) / 3 +
      5 * α * π .c2 / 6 := by
  intro π
  have hc2 := ladder_stationary_eq_c2 hk hα₀ hα₁
  have hc12 := ladder_stationary_c1_eq_c2 hk hα₀ hα₁
  dsimp only at hc2 hc12 ⊢
  rw [hc12] at hc2
  linarith

/-- Exact stationary equation at `b ⟨0, hk⟩` ($B_1$) on `ladderDigraph k` for `0 < k` and
`0 ≤ α < 1`. -/
theorem ladder_stationary_eq_b_zero {k : ℕ} (hk : 0 < k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π (.b ⟨0, hk⟩) = (1 - α) / ((k : ℝ) + 3) + α * π .c2 / 3 := by
  intro π
  have h := ladder_stationary_coord hk hα₀ hα₁ (.b ⟨0, hk⟩)
  dsimp only at h
  simp only [ladderDigraph_adj_c1, reduceCtorEq, or_self, ↓reduceIte,
    ladderDigraph_adj_c2_b, ladderDigraph_adj_b_b, Finset.sum_const_zero,
    ladderDigraph_adj_a] at h
  linarith

/-- Exact stationary recurrence at `b ⟨i + 1, hi⟩` ($B_{i+2}$) on `ladderDigraph k` for
`i + 1 < k` and `0 ≤ α < 1`. -/
theorem ladder_stationary_eq_b_succ {k : ℕ} {i : ℕ} (hi : i + 1 < k) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π (.b ⟨i + 1, hi⟩) =
      (1 - α) / ((k : ℝ) + 3) + α * π (.b ⟨i, Nat.lt_of_succ_lt hi⟩) / 3 := by
  intro π
  have hk : 1 ≤ k := by omega
  have h := ladder_stationary_coord hk hα₀ hα₁ (.b ⟨i + 1, hi⟩)
  dsimp only at h
  have hcond (j : Fin k) :
      (j = ⟨i, Nat.lt_of_succ_lt hi⟩) ↔ (ladderDigraph k).Adj (.b j) (.b ⟨i + 1, hi⟩) := by
    rw [ladderDigraph_adj_b_b, Fin.ext_iff]
    dsimp only
    omega
  simp only [ladderDigraph_adj_c1, reduceCtorEq, or_self, ↓reduceIte,
    ladderDigraph_adj_c2_b, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ladderDigraph_adj_a] at h
  simp_rw [← hcond] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  linarith

/-- Exact stationary equation at `a` on `ladderDigraph k` for `0 < k` and `0 ≤ α < 1`. -/
theorem ladder_stationary_eq_a {k : ℕ} (hk : 0 < k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π .a = (1 - α) / ((k : ℝ) + 3) + α * π .a +
      α * π (.b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) / 3 := by
  intro π
  have h := ladder_stationary_coord hk hα₀ hα₁ .a
  dsimp only at h
  have hcond (j : Fin k) :
      (j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) ↔ (ladderDigraph k).Adj (.b j) .a := by
    rw [ladderDigraph_adj_b_a, Fin.ext_iff]
    dsimp only
    omega
  simp only [ladderDigraph_adj_c1, reduceCtorEq, or_self, ↓reduceIte,
    ladderDigraph_adj_c2, exists_false, ladderDigraph_adj_a] at h
  simp_rw [← hcond] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  linarith

end StationaryEquations

end Papers.arxiv_2104_07727
