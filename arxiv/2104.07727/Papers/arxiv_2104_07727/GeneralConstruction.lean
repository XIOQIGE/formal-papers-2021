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

public import Papers.arxiv_2104_07727.LadderGraph
public import Papers.arxiv_2104_07727.PageRank

/-!
# Generalized Ladder Construction $\Gamma_{m, k}$, Heuristic Analysis, and Conjecture 2.2

This module formalizes Conjecture 2.2 and Section 3 of Farnan and Kenter, *A Tale of Two Limits:
An Extremal Pagerank Problem* (`arXiv:2104.07727`, 2021):

1. **Generalized ladder digraph $\Gamma_{m, k}$**: the `(m + k + 1)`-vertex directed graph on
   `GenLadderVertex m k` with `m` mutually bidirected/looped vertices `c j`, `k` ladder vertices
   `b i` feeding back to all `c j` and forward along the chain `b 0 → ⋯ → b (k - 1) → a`, and
   absorbing sink `a` with a self-loop (`genLadderDigraph m k`), together with exact outdegrees
   for every vertex class and the canonical isomorphism $\Gamma_{2, k} \cong \Gamma(k)$
   (`genLadderTwoIsoLadder`).
2. **Stationary analysis and $\ell_1/\ell_\infty$ extremal attainment**: exact coordinate
   recurrences on $\Gamma_{m, k}$ for $1 \le m$, $1 \le k$, and $0 \le \alpha < 1$, the closed
   form `genLadder_stationary_b_eq`, the upper bound `genLadder_stationary_a_lt` at
   $\alpha = 1 - 1/k$, convergence `π .a → 0`, and extremal attainment of the $\ell_1$ bound `2`
   and $\ell_\infty$ bound `1`.
3. **Heuristic $\ell_2$-norm optimization & uniform discrepancy**: algebraic simplification of the
   limiting squared norm formula `genLadderSqNormApprox m`, exact evaluations at `m = 1` (`1 / 3`,
   giving `√(4 / 3)`) and `m = 2` (`17 / 50`, giving `√(67 / 50)`), and the general uniform
   discrepancy bound `√(1 + 1 / |S|) ≤ √(4 / 3)` for `3 ≤ |S|`.
4. **Conjecture 2.2 (`FarnanKenterConjecture`)**: the conjectured strict upper bound `√(67 / 50)`
   on `‖π_{α₁} - π_{α₂}‖₂` across all finite nonempty directed graphs and jumping constants
   `α₁, α₂ ∈ [0, 1]`.

All proofs in this module are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2104_07727.GenLadderVertex`,
  `Papers.arxiv_2104_07727.genLadderVertexEquivFin`,
  `Papers.arxiv_2104_07727.card_genLadderVertex`, `Papers.arxiv_2104_07727.genLadderDigraph`,
  `Papers.arxiv_2104_07727.outDegree_genLadderDigraph_c_of_lt`,
  `Papers.arxiv_2104_07727.outDegree_genLadderDigraph_c_last`,
  `Papers.arxiv_2104_07727.outDegree_genLadderDigraph_b`,
  `Papers.arxiv_2104_07727.outDegree_genLadderDigraph_a`,
  `Papers.arxiv_2104_07727.genLadderTwoEquivLadder`,
  `Papers.arxiv_2104_07727.genLadderTwoIsoLadder`,
  `Papers.arxiv_2104_07727.isUnichain_pageRankMatrix_genLadderDigraph_one`,
  `Papers.arxiv_2104_07727.pageRankVector_genLadderDigraph_one`,
  `Papers.arxiv_2104_07727.isPageRankConvergent_genLadderDigraph_one`,
  `Papers.arxiv_2104_07727.genLadder_stationary_eq_b_zero`,
  `Papers.arxiv_2104_07727.genLadder_stationary_eq_b_succ`,
  `Papers.arxiv_2104_07727.genLadder_stationary_eq_a`,
  `Papers.arxiv_2104_07727.genLadder_stationary_b_eq`,
  `Papers.arxiv_2104_07727.genLadder_stationary_a_lt`,
  `Papers.arxiv_2104_07727.tendsto_genLadder_stationary_a`,
  `Papers.arxiv_2104_07727.tendsto_genLadder_diff_l1_norm`,
  `Papers.arxiv_2104_07727.tendsto_genLadder_diff_linf_norm`,
  `Papers.arxiv_2104_07727.genLadderSqNormApprox`,
  `Papers.arxiv_2104_07727.genLadderSqNormApprox_eq`,
  `Papers.arxiv_2104_07727.genLadderSqNormApprox_one`,
  `Papers.arxiv_2104_07727.sqrt_one_add_genLadderSqNormApprox_one`,
  `Papers.arxiv_2104_07727.genLadderSqNormApprox_two`,
  `Papers.arxiv_2104_07727.sqrt_one_add_genLadderSqNormApprox_two`,
  `Papers.arxiv_2104_07727.genLadderSqNormApprox_lt_two_of_ne`,
  `Papers.arxiv_2104_07727.genLadderSqNormApprox_le_two`,
  `Papers.arxiv_2104_07727.sqrt_one_add_genLadderSqNormApprox_le`,
  `Papers.arxiv_2104_07727.three_uniform_discrepancy_norm`,
  `Papers.arxiv_2104_07727.isProbDist_uniformOn`,
  `Papers.arxiv_2104_07727.uniform_discrepancy_l2_norm`,
  `Papers.arxiv_2104_07727.uniform_discrepancy_l2_norm_le_of_three_le`,
  `Papers.arxiv_2104_07727.FarnanKenterConjecture`

## Source correspondence

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`):
  - Conjecture 2.2: `FarnanKenterConjecture`.
  - Section 3 (`\label{sec:open}`, Figure `\ref{fig:generic}`): `GenLadderVertex`,
    `genLadderDigraph`, outdegrees, `genLadderTwoEquivLadder`, `genLadderTwoIsoLadder`,
    `isUnichain_pageRankMatrix_genLadderDigraph_one`, `pageRankVector_genLadderDigraph_one`,
    `isPageRankConvergent_genLadderDigraph_one`.
  - Section 3 ($\ell_1/\ell_\infty$ attainment on $\Gamma_{m, k}$):
    `genLadder_stationary_eq_b_zero`, `genLadder_stationary_eq_b_succ`,
    `genLadder_stationary_eq_a`, `genLadder_stationary_b_eq`, `genLadder_stationary_a_lt`,
    `tendsto_genLadder_stationary_a`, `tendsto_genLadder_diff_l1_norm`,
    `tendsto_genLadder_diff_linf_norm`.
  - Section 3 heuristic optimization & uniform discrepancy (Figure `\ref{fig:fgraph}`):
    `genLadderSqNormApprox`, `genLadderSqNormApprox_eq`, `genLadderSqNormApprox_one`,
    `sqrt_one_add_genLadderSqNormApprox_one`, `genLadderSqNormApprox_two`,
    `sqrt_one_add_genLadderSqNormApprox_two`, `genLadderSqNormApprox_lt_two_of_ne`,
    `genLadderSqNormApprox_le_two`, `sqrt_one_add_genLadderSqNormApprox_le`,
    `three_uniform_discrepancy_norm`, `isProbDist_uniformOn`, `uniform_discrepancy_l2_norm`,
    `uniform_discrepancy_l2_norm_le_of_three_le`.

## Formalization Notes

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`, Section 3,
  line 1073): concludes $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_1 \to 1$ after stating the $\ell_1$
  maximum is `2`; the actual limit is `2` (`tendsto_genLadder_diff_l1_norm`).
-/

public section

namespace Papers.arxiv_2104_07727

open Finset

section GenLadderDigraph

/-- Vertex set of the generalized ladder digraph $\Gamma_{m, k}$ on `m + k + 1` vertices:
`m` cluster vertices `c j`, `k` ladder vertices `b i`, and one absorbing sink `a`. -/
inductive GenLadderVertex (m k : ℕ) : Type
  | c (j : Fin m)
  | b (i : Fin k)
  | a
  deriving DecidableEq

/-- Explicit equivalence between `GenLadderVertex m k` and `Fin (m + k + 1)`. -/
def genLadderVertexEquivFin (m k : ℕ) : GenLadderVertex m k ≃ Fin (m + k + 1) where
  toFun
    | .c j => ⟨j.1, by omega⟩
    | .b i => ⟨m + i.1, by omega⟩
    | .a => ⟨m + k, by omega⟩
  invFun x :=
    if h₁ : x.1 < m then .c ⟨x.1, h₁⟩
    else if h₂ : x.1 < m + k then .b ⟨x.1 - m, by omega⟩
    else .a
  left_inv v := by
    cases v with
    | c j =>
      simp [j.2]
    | b i =>
      have h₁ : ¬ m + i.1 < m := by omega
      have h₂ : m + i.1 < m + k := by omega
      simp [h₁, h₂]
    | a =>
      have h₁ : ¬ m + k < m := by omega
      simp [h₁]
  right_inv x := by
    rcases x with ⟨x, hx⟩
    dsimp only
    split_ifs with h₁ h₂ <;> ext <;> dsimp <;> omega

instance instFintypeGenLadderVertex (m k : ℕ) : Fintype (GenLadderVertex m k) :=
  Fintype.ofEquiv (Fin (m + k + 1)) (genLadderVertexEquivFin m k).symm

instance instNonemptyGenLadderVertex (m k : ℕ) : Nonempty (GenLadderVertex m k) :=
  ⟨.a⟩

/-- `GenLadderVertex m k` has cardinality `m + k + 1`. -/
@[simp]
theorem card_genLadderVertex (m k : ℕ) :
    Fintype.card (GenLadderVertex m k) = m + k + 1 := by
  rw [Fintype.card_congr (genLadderVertexEquivFin m k), Fintype.card_fin]

/-- Directed adjacency relation of the generalized ladder digraph $\Gamma_{m, k}$:
- every `c j` has arcs to all `c j'` (including self-loops), and the last `c j` (`j.1 + 1 = m`)
  also has an arc to `b 0` when `0 < k`;
- every `b i` has arcs to all `c j`, and either to `b (i + 1)` (if `i + 1 < k`) or to `a`
  (if `i + 1 = k`);
- `a` has an arc only to itself. -/
@[expose] def genLadderAdj (m k : ℕ) : GenLadderVertex m k → GenLadderVertex m k → Prop
  | .c _, .c _ => True
  | .c j, .b i => j.1 + 1 = m ∧ i.1 = 0
  | .c _, .a => False
  | .b _, .c _ => True
  | .b i, .b i' => i'.1 = i.1 + 1
  | .b i, .a => i.1 + 1 = k
  | .a, .c _ => False
  | .a, .b _ => False
  | .a, .a => True

/-- The generalized ladder digraph $\Gamma_{m, k}$ on `m + k + 1` vertices. -/
@[expose] def genLadderDigraph (m k : ℕ) : Digraph (GenLadderVertex m k) where
  Adj := genLadderAdj m k

/-- Definitional unfolding of `genLadderDigraph`. -/
lemma genLadderDigraph_def (m k : ℕ) :
    genLadderDigraph m k = ⟨genLadderAdj m k⟩ :=
  rfl

@[simp]
theorem genLadderDigraph_adj_c_c {m k : ℕ} (j j' : Fin m) :
    (genLadderDigraph m k).Adj (.c j) (.c j') ↔ True :=
  .rfl

@[simp]
theorem genLadderDigraph_adj_c_b {m k : ℕ} (j : Fin m) (i : Fin k) :
    (genLadderDigraph m k).Adj (.c j) (.b i) ↔ j.1 + 1 = m ∧ i.1 = 0 :=
  .rfl

@[simp]
theorem genLadderDigraph_adj_c_a {m k : ℕ} (j : Fin m) :
    (genLadderDigraph m k).Adj (.c j) .a ↔ False :=
  .rfl

@[simp]
theorem genLadderDigraph_adj_b_c {m k : ℕ} (i : Fin k) (j : Fin m) :
    (genLadderDigraph m k).Adj (.b i) (.c j) ↔ True :=
  .rfl

@[simp]
theorem genLadderDigraph_adj_b_b {m k : ℕ} (i i' : Fin k) :
    (genLadderDigraph m k).Adj (.b i) (.b i') ↔ i'.1 = i.1 + 1 :=
  .rfl

@[simp]
theorem genLadderDigraph_adj_b_a {m k : ℕ} (i : Fin k) :
    (genLadderDigraph m k).Adj (.b i) .a ↔ i.1 + 1 = k :=
  .rfl

@[simp]
theorem genLadderDigraph_adj_a_c {m k : ℕ} (j : Fin m) :
    (genLadderDigraph m k).Adj .a (.c j) ↔ False :=
  .rfl

@[simp]
theorem genLadderDigraph_adj_a_b {m k : ℕ} (i : Fin k) :
    (genLadderDigraph m k).Adj .a (.b i) ↔ False :=
  .rfl

@[simp]
theorem genLadderDigraph_adj_a_a (m k : ℕ) :
    (genLadderDigraph m k).Adj .a .a ↔ True :=
  .rfl

instance instDecidableRelGenLadderDigraphAdj (m k : ℕ) :
    DecidableRel (genLadderDigraph m k).Adj
  | .c _, .c _ => inferInstanceAs (Decidable True)
  | .c j, .b i => inferInstanceAs (Decidable (j.1 + 1 = m ∧ i.1 = 0))
  | .c _, .a => inferInstanceAs (Decidable False)
  | .b _, .c _ => inferInstanceAs (Decidable True)
  | .b i, .b i' => inferInstanceAs (Decidable (i'.1 = i.1 + 1))
  | .b i, .a => inferInstanceAs (Decidable (i.1 + 1 = k))
  | .a, .c _ => inferInstanceAs (Decidable False)
  | .a, .b _ => inferInstanceAs (Decidable False)
  | .a, .a => inferInstanceAs (Decidable True)

private lemma injective_genLadderVertex_c (m k : ℕ) :
    Function.Injective (GenLadderVertex.c (m := m) (k := k)) :=
  fun _ _ h ↦ GenLadderVertex.c.inj h

/-- Each non-terminal cluster vertex `c j` (`j.1 + 1 < m`) has outdegree `m`. -/
theorem outDegree_genLadderDigraph_c_of_lt {m k : ℕ} (j : Fin m) (hj : j.1 + 1 < m) :
    (genLadderDigraph m k).outDegree (.c j) = m := by
  rw [(genLadderDigraph m k).outDegree_eq_card_filter (.c j)]
  have hfilter :
      (univ.filter fun w : GenLadderVertex m k ↦ (genLadderDigraph m k).Adj (.c j) w) =
        univ.image GenLadderVertex.c := by
    ext w
    cases w with
    | c j' => simp
    | b i =>
      simp only [mem_filter, mem_univ, true_and, genLadderDigraph_adj_c_b, mem_image,
        reduceCtorEq, and_false, exists_false, iff_false, not_and]
      intro heq
      omega
    | a => simp
  rw [hfilter, card_image_of_injective _ (injective_genLadderVertex_c m k), card_univ,
    Fintype.card_fin]

/-- When `1 ≤ k`, the terminal cluster vertex `c j` (`j.1 + 1 = m`) has outdegree `m + 1`. -/
theorem outDegree_genLadderDigraph_c_last {m k : ℕ} (hk : 1 ≤ k) (j : Fin m)
    (hj : j.1 + 1 = m) :
    (genLadderDigraph m k).outDegree (.c j) = m + 1 := by
  rw [(genLadderDigraph m k).outDegree_eq_card_filter (.c j)]
  have hfilter :
      (univ.filter fun w : GenLadderVertex m k ↦ (genLadderDigraph m k).Adj (.c j) w) =
        insert (.b ⟨0, hk⟩) (univ.image GenLadderVertex.c) := by
    ext w
    cases w with
    | c j' => simp
    | b i =>
      simp [hj, Fin.ext_iff]
    | a => simp
  have hnotmem :
      (GenLadderVertex.b ⟨0, hk⟩ : GenLadderVertex m k) ∉ univ.image GenLadderVertex.c := by
    simp
  rw [hfilter, card_insert_of_notMem hnotmem,
    card_image_of_injective _ (injective_genLadderVertex_c m k), card_univ, Fintype.card_fin]

/-- Every ladder vertex `b i` has outdegree `m + 1`. -/
theorem outDegree_genLadderDigraph_b (m k : ℕ) (i : Fin k) :
    (genLadderDigraph m k).outDegree (.b i) = m + 1 := by
  rw [(genLadderDigraph m k).outDegree_eq_card_filter (.b i)]
  let nextB : GenLadderVertex m k :=
    if hi : i.1 + 1 < k then .b ⟨i.1 + 1, hi⟩ else .a
  have hfilter :
      (univ.filter fun w : GenLadderVertex m k ↦ (genLadderDigraph m k).Adj (.b i) w) =
        insert nextB (univ.image GenLadderVertex.c) := by
    ext w
    cases w with
    | c j' => simp
    | b i' =>
      dsimp only [nextB]
      split_ifs with hi
      · simp [Fin.ext_iff]
      · simp only [mem_filter, mem_univ, true_and, genLadderDigraph_adj_b_b, mem_insert,
          reduceCtorEq, mem_image, and_false, exists_false, or_self, iff_false]
        omega
    | a =>
      dsimp only [nextB]
      split_ifs with hi
      · simp only [mem_filter, mem_univ, true_and, genLadderDigraph_adj_b_a, mem_insert,
          reduceCtorEq, mem_image, and_false, exists_false, or_self, iff_false]
        omega
      · simp only [mem_filter, mem_univ, true_and, genLadderDigraph_adj_b_a, mem_insert,
          mem_image, reduceCtorEq, and_false, exists_false, or_false, iff_true]
        omega
  have hnotmem : nextB ∉ univ.image GenLadderVertex.c := by
    dsimp only [nextB]
    split_ifs <;> simp
  rw [hfilter, card_insert_of_notMem hnotmem,
    card_image_of_injective _ (injective_genLadderVertex_c m k), card_univ, Fintype.card_fin]

/-- The absorbing vertex `a` has outdegree `1`. -/
theorem outDegree_genLadderDigraph_a (m k : ℕ) :
    (genLadderDigraph m k).outDegree .a = 1 := by
  rw [(genLadderDigraph m k).outDegree_eq_card_filter .a]
  have hfilter :
      (univ.filter fun w : GenLadderVertex m k ↦ (genLadderDigraph m k).Adj .a w) = {.a} := by
    ext w
    cases w <;> simp
  rw [hfilter, card_singleton]

end GenLadderDigraph

section IsoLadder

/-- Explicit vertex bijection between `GenLadderVertex 2 k` and `LadderVertex k`, sending
`.c ⟨0, _⟩ ↦ .c1`, `.c ⟨1, _⟩ ↦ .c2`, `.b i ↦ .b i`, and `.a ↦ .a`. -/
@[expose] def genLadderTwoEquivLadder (k : ℕ) : GenLadderVertex 2 k ≃ LadderVertex k where
  toFun
    | .c j => if j.1 = 0 then .c1 else .c2
    | .b i => .b i
    | .a => .a
  invFun
    | .c1 => .c 0
    | .c2 => .c 1
    | .b i => .b i
    | .a => .a
  left_inv v := by
    cases v with
    | c j => fin_cases j <;> rfl
    | b _ | a => rfl
  right_inv v := by cases v <;> rfl

/-- Graph isomorphism $\Gamma_{2, k} \cong \Gamma(k)$ between the $m = 2$ generalized ladder
digraph and `ladderDigraph k`. -/
@[expose] def genLadderTwoIsoLadder (k : ℕ) : (genLadderDigraph 2 k).Iso (ladderDigraph k) where
  toEquiv := genLadderTwoEquivLadder k
  map_rel_iff' {u v} := by
    cases u with
    | c j =>
      fin_cases j
      · cases v with
        | c j' => fin_cases j' <;> simp [genLadderTwoEquivLadder]
        | b _ | a => simp [genLadderTwoEquivLadder]
      · cases v with
        | c j' => fin_cases j' <;> simp [genLadderTwoEquivLadder]
        | b i =>
          change (ladderDigraph k).Adj .c2 (.b i) ↔ (genLadderDigraph 2 k).Adj (.c 1) (.b i)
          rw [ladderDigraph_adj_c2_b, genLadderDigraph_adj_c_b]
          exact ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
        | a => simp [genLadderTwoEquivLadder]
    | b i =>
      cases v with
      | c j' => fin_cases j' <;> simp [genLadderTwoEquivLadder]
      | b i' =>
        change (ladderDigraph k).Adj (.b i) (.b i') ↔ (genLadderDigraph 2 k).Adj (.b i) (.b i')
        rw [ladderDigraph_adj_b_b, genLadderDigraph_adj_b_b]
      | a => simp [genLadderTwoEquivLadder]
    | a =>
      cases v with
      | c j' => fin_cases j' <;> simp [genLadderTwoEquivLadder]
      | b _ | a => simp [genLadderTwoEquivLadder]

/-- Evaluation of `genLadderTwoIsoLadder k` on `.c 0`. -/
@[simp] theorem genLadderTwoIsoLadder_apply_c_zero (k : ℕ) :
    genLadderTwoIsoLadder k (.c 0) = .c1 := rfl

/-- Evaluation of `genLadderTwoIsoLadder k` on `.c 1`. -/
@[simp] theorem genLadderTwoIsoLadder_apply_c_one (k : ℕ) :
    genLadderTwoIsoLadder k (.c 1) = .c2 := rfl

/-- Evaluation of `genLadderTwoIsoLadder k` on `.b i`. -/
@[simp] theorem genLadderTwoIsoLadder_apply_b (k : ℕ) (i : Fin k) :
    genLadderTwoIsoLadder k (.b i) = .b i := rfl

/-- Evaluation of `genLadderTwoIsoLadder k` on `.a`. -/
@[simp] theorem genLadderTwoIsoLadder_apply_a (k : ℕ) :
    genLadderTwoIsoLadder k .a = .a := rfl

end IsoLadder

section AlphaOneAbsorption

private lemma pageRankMatrix_genLadderDigraph_one_pos_of_adj {m k : ℕ}
    {u v : GenLadderVertex m k} (hadj : (genLadderDigraph m k).Adj u v) :
    0 < (pageRankMatrix (genLadderDigraph m k) 1).transpose u v := by
  rw [Matrix.transpose_apply, pageRankMatrix_apply_of_adj 1 hadj, sub_self, zero_div, add_zero]
  have hpos : (0 : ℝ) < (genLadderDigraph m k).outDegree u :=
    Nat.cast_pos.mpr ((genLadderDigraph m k).outDegree_pos_iff.mpr ⟨v, hadj⟩)
  exact div_pos zero_lt_one hpos

private lemma matrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (n : ℕ) : ∀ i j, 0 ≤ (P ^ n) i j := by
  induction n with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih i z) (hP z j)

private lemma matrix_pow_succ_pos_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : ∀ i j, 0 ≤ P i j) {u w v : V} {n : ℕ}
    (huw : 0 < P u w) (hwv : 0 < (P ^ n) w v) : 0 < (P ^ (n + 1)) u v := by
  rw [pow_succ', Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos huw hwv)
    (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hP u z) (matrix_pow_nonneg hP n z v))
      (Finset.mem_univ w))

private lemma genLadder_b_pow_pos_a {m k : ℕ} :
    ∀ d : ℕ, ∀ i : Fin k, k - i.1 = d →
      ∃ n : ℕ, 0 < ((pageRankMatrix (genLadderDigraph m k) 1).transpose ^ n) (.b i) .a := by
  intro d; induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    intro i hi
    let P := (pageRankMatrix (genLadderDigraph m k) 1).transpose
    have hP_nn : ∀ u v, 0 ≤ P u v := fun u v ↦ pageRankMatrix_nonneg _ zero_le_one le_rfl v u
    by_cases hlast : i.1 + 1 = k
    · refine ⟨1, ?_⟩; rw [pow_one]
      exact pageRankMatrix_genLadderDigraph_one_pos_of_adj
        ((genLadderDigraph_adj_b_a i).mpr hlast)
    · have hlt : i.1 + 1 < k := by omega
      obtain ⟨n, hn⟩ := ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
      exact ⟨n + 1, matrix_pow_succ_pos_of_pos hP_nn
        (pageRankMatrix_genLadderDigraph_one_pos_of_adj
          (by simp : (genLadderDigraph m k).Adj (.b i) (.b ⟨i.1 + 1, hlt⟩))) hn⟩

/-- For `1 ≤ m` and `1 ≤ k`, the `α = 1` PageRank transition matrix of `genLadderDigraph m k` has
a unichain transpose: every vertex can reach the absorbing sink `a`. -/
theorem isUnichain_pageRankMatrix_genLadderDigraph_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (pageRankMatrix (genLadderDigraph m k) 1).transpose.IsUnichain := by
  let P := (pageRankMatrix (genLadderDigraph m k) 1).transpose
  have hStoch : ProbabilityTheory.IsStochasticMatrix P :=
    isStochasticMatrix_pageRankMatrix_transpose (genLadderDigraph m k) zero_le_one le_rfl
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨.a, fun x ↦ ?_⟩
  cases x with
  | a => exact ⟨0, by simp⟩
  | b i => exact genLadder_b_pow_pos_a (k - i.1) i rfl
  | c j =>
    let jLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    let b0 : Fin k := ⟨0, hk⟩
    obtain ⟨n, hn⟩ := genLadder_b_pow_pos_a (k - b0.1) b0 rfl
    have hadj₁ : (genLadderDigraph m k).Adj (.c j) (.c jLast) := by simp
    have hadj₂ : (genLadderDigraph m k).Adj (.c jLast) (.b b0) := by simp [jLast, b0]; omega
    exact ⟨n + 2, matrix_pow_succ_pos_of_pos hStoch.nonneg
      (pageRankMatrix_genLadderDigraph_one_pos_of_adj hadj₁)
      (matrix_pow_succ_pos_of_pos hStoch.nonneg
        (pageRankMatrix_genLadderDigraph_one_pos_of_adj hadj₂) hn)⟩

/-- For `1 ≤ m` and `1 ≤ k`, the unique `α = 1` PageRank vector on `genLadderDigraph m k`
concentrates all probability mass at the absorbing sink `a`. -/
theorem pageRankVector_genLadderDigraph_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    pageRankVector (genLadderDigraph m k) 1
        (isUnichain_pageRankMatrix_genLadderDigraph_one hm hk) = Pi.single .a 1 := by
  symm
  refine eq_pageRankVector_of_isPageRankVector
    (isUnichain_pageRankMatrix_genLadderDigraph_one hm hk) ?_
  rw [isPageRankVector_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨⟨fun v ↦ by by_cases hv : v = .a <;> simp [hv], by simp⟩, ?_⟩
  ext v
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hv : v = .a
  · subst hv
    rw [pageRankMatrix_apply_of_adj 1 (by simp : (genLadderDigraph m k).Adj .a .a),
      outDegree_genLadderDigraph_a]; norm_num
  · have hnadj : ¬ (genLadderDigraph m k).Adj .a v := by
      cases v with | c _ => simp | b _ => simp | a => exact (hv rfl).elim
    have hdeg : (genLadderDigraph m k).outDegree .a ≠ 0 := by
      rw [outDegree_genLadderDigraph_a]; exact one_ne_zero
    rw [pageRankMatrix_apply_of_not_adj 1 hdeg hnadj,
      ite_eq_right_iff.mpr fun h ↦ (hv h).elim]; norm_num

/-- For `1 ≤ m` and `1 ≤ k`, `genLadderDigraph m k` is PageRank-convergent at `α = 1`: its
unique closed communicating class is `{a}`, which is aperiodic due to the self-loop at `a`. -/
theorem isPageRankConvergent_genLadderDigraph_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsPageRankConvergent (genLadderDigraph m k) 1 := by
  let hU := isUnichain_pageRankMatrix_genLadderDigraph_one hm hk
  refine ⟨hU, fun x hx ↦ ?_⟩
  have hx_pos : 0 < hU.stationary x := (hU.stationary_pos_iff_mem_uniqueClosedClass x).mpr hx
  rw [← pageRankVector_def (genLadderDigraph m k) 1 hU,
    pageRankVector_genLadderDigraph_one hm hk] at hx_pos
  have hxa : x = .a := by by_contra hne; simp [hne] at hx_pos
  subst hxa
  refine ⟨0, fun t _ ↦ ?_⟩
  let P := (pageRankMatrix (genLadderDigraph m k) 1).transpose
  have hP_nn : ∀ u v, 0 ≤ P u v :=
    fun u v ↦ pageRankMatrix_nonneg (genLadderDigraph m k) zero_le_one le_rfl v u
  have hPaa : 0 < P .a .a :=
    pageRankMatrix_genLadderDigraph_one_pos_of_adj (by simp : (genLadderDigraph m k).Adj .a .a)
  induction t with
  | zero => simp
  | succ _ ih => exact matrix_pow_succ_pos_of_pos hP_nn hPaa (ih (Nat.zero_le _))

end AlphaOneAbsorption

section GenLadderStationary

open Filter Matrix ProbabilityTheory
open scoped BigOperators ENNReal Topology

private lemma sum_genLadderVertex (m k : ℕ) (f : GenLadderVertex m k → ℝ) :
    (∑ v : GenLadderVertex m k, f v) =
      (∑ j : Fin m, f (.c j)) + (∑ i : Fin k, f (.b i)) + f .a := by
  let e : GenLadderVertex m k ≃ Fin m ⊕ Fin k ⊕ Unit :=
    { toFun := fun | .c j => .inl j | .b i => .inr (.inl i) | .a => .inr (.inr ())
      invFun := fun | .inl j => .c j | .inr (.inl i) => .b i | .inr (.inr ()) => .a
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun v ↦ by rcases v with _ | (_ | ⟨⟩) <;> rfl }
  let g := Sum.elim (fun j ↦ f (.c j)) (Sum.elim (fun i ↦ f (.b i)) fun _ : Unit ↦ f .a)
  have hu : (∑ x : Unit, g (.inr (.inr x))) = f .a := by simp [g]
  rw [Fintype.sum_equiv e f g (fun v ↦ by cases v <;> rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, hu]
  dsimp [g]; ring

private lemma outDegree_genLadderDigraph_ne_zero {m k : ℕ} (v : GenLadderVertex m k) :
    (genLadderDigraph m k).outDegree v ≠ 0 := by
  cases v with
  | c j => exact Nat.ne_of_gt ((genLadderDigraph m k).outDegree_pos_iff.mpr ⟨.c j, by simp⟩)
  | b i => simp [outDegree_genLadderDigraph_b]
  | a => simp [outDegree_genLadderDigraph_a]

private lemma genLadder_stationary_coord {m k : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (v : GenLadderVertex m k) :
    let π := pageRankVector (genLadderDigraph m k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π v = (1 - α) / ((m : ℝ) + k + 1) +
      (∑ j : Fin m, if (genLadderDigraph m k).Adj (.c j) v then
        α * π (.c j) / ((genLadderDigraph m k).outDegree (.c j) : ℝ) else 0) +
      (∑ i : Fin k, if (genLadderDigraph m k).Adj (.b i) v then
        α * π (.b i) / ((m : ℝ) + 1) else 0) +
      (if (genLadderDigraph m k).Adj .a v then α * π .a else 0) := by
  intro π
  have hpr : IsPageRankVector (genLadderDigraph m k) α π := isPageRankVector_pageRankVector _ _ _
  have hstat := congrFun hpr.2 v
  simp only [Matrix.mulVec, dotProduct] at hstat
  have hcard : (Fintype.card (GenLadderVertex m k) : ℝ) = (m : ℝ) + k + 1 := by
    rw [card_genLadderVertex]; push_cast; ring
  have hterm (u : GenLadderVertex m k) :
      pageRankMatrix (genLadderDigraph m k) α v u * π u =
        (if (genLadderDigraph m k).Adj u v then
          (α / ((genLadderDigraph m k).outDegree u : ℝ)) * π u else 0) +
        ((1 - α) / ((m : ℝ) + k + 1)) * π u := by
    by_cases hadj : (genLadderDigraph m k).Adj u v
    · rw [pageRankMatrix_apply_of_adj α hadj, hcard]; split_ifs; ring
    · rw [pageRankMatrix_apply_of_not_adj α (outDegree_genLadderDigraph_ne_zero u) hadj, hcard]
      split_ifs; ring
  rw [← hstat]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpr.1.sum_eq_one, mul_one,
    sum_genLadderVertex]
  have hc (j : Fin m) : (if (genLadderDigraph m k).Adj (.c j) v then
      (α / ((genLadderDigraph m k).outDegree (.c j) : ℝ)) * π (.c j) else 0) =
      if (genLadderDigraph m k).Adj (.c j) v then
        α * π (.c j) / ((genLadderDigraph m k).outDegree (.c j) : ℝ) else 0 := by
    split_ifs <;> ring
  have hb (i : Fin k) : (if (genLadderDigraph m k).Adj (.b i) v then
      (α / ((genLadderDigraph m k).outDegree (.b i) : ℝ)) * π (.b i) else 0) =
      if (genLadderDigraph m k).Adj (.b i) v then α * π (.b i) / ((m : ℝ) + 1) else 0 := by
    by_cases h : (genLadderDigraph m k).Adj (.b i) v <;>
      simp [h, outDegree_genLadderDigraph_b]
    ring
  have ha : (if (genLadderDigraph m k).Adj .a v then
      (α / ((genLadderDigraph m k).outDegree .a : ℝ)) * π .a else 0) =
      if (genLadderDigraph m k).Adj .a v then α * π .a else 0 := by
    rw [outDegree_genLadderDigraph_a]; simp
  simp_rw [hc, hb]; rw [ha]; ring

/-- Exact stationary equation at `b ⟨0, hk⟩` on `genLadderDigraph m k` for `1 ≤ m`, `1 ≤ k`, and
`0 ≤ α < 1`. -/
theorem genLadder_stationary_eq_b_zero {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (genLadderDigraph m k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π (.b ⟨0, hk⟩) = (1 - α) / ((m : ℝ) + k + 1) +
      α * π (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) / ((m : ℝ) + 1) := by
  intro π
  have h := genLadder_stationary_coord (m := m) (k := k) hα₀ hα₁ (.b ⟨0, hk⟩); dsimp only at h
  have hcond (j : Fin m) : (j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) ↔
      (genLadderDigraph m k).Adj (.c j) (.b ⟨0, hk⟩) := by
    rw [genLadderDigraph_adj_c_b, Fin.ext_iff]; dsimp only; omega
  have hzero : (∑ i : Fin k, if (genLadderDigraph m k).Adj (.b i) (.b ⟨0, hk⟩) then
      α * π (.b i) / ((m : ℝ) + 1) else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp
  simp_rw [← hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [hzero, outDegree_genLadderDigraph_c_last hk ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    (by dsimp; omega)] at h
  simp only [genLadderDigraph_adj_a_b, ite_false] at h; push_cast at h; linarith

/-- Exact stationary recurrence at `b ⟨i + 1, hi⟩` on `genLadderDigraph m k` for `i + 1 < k`
and `0 ≤ α < 1`. -/
theorem genLadder_stationary_eq_b_succ {m k i : ℕ} (hi : i + 1 < k) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (genLadderDigraph m k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π (.b ⟨i + 1, hi⟩) = (1 - α) / ((m : ℝ) + k + 1) +
      α * π (.b ⟨i, Nat.lt_of_succ_lt hi⟩) / ((m : ℝ) + 1) := by
  intro π
  have h := genLadder_stationary_coord (m := m) (k := k) hα₀ hα₁ (.b ⟨i + 1, hi⟩); dsimp only at h
  have hcond (i' : Fin k) : (i' = ⟨i, Nat.lt_of_succ_lt hi⟩) ↔
      (genLadderDigraph m k).Adj (.b i') (.b ⟨i + 1, hi⟩) := by
    rw [genLadderDigraph_adj_b_b, Fin.ext_iff]; dsimp only; omega
  have hzero : (∑ j : Fin m, if (genLadderDigraph m k).Adj (.c j) (.b ⟨i + 1, hi⟩) then
      α * π (.c j) / ((genLadderDigraph m k).outDegree (.c j) : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  simp_rw [← hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [hzero] at h; simp only [genLadderDigraph_adj_a_b, ite_false] at h; linarith

/-- Exact stationary equation at `a` on `genLadderDigraph m k` for `1 ≤ k` and `0 ≤ α < 1`. -/
theorem genLadder_stationary_eq_a {m k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (genLadderDigraph m k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π .a = (1 - α) / ((m : ℝ) + k + 1) + α * π .a +
      α * π (.b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) / ((m : ℝ) + 1) := by
  intro π
  have h := genLadder_stationary_coord (m := m) (k := k) hα₀ hα₁ .a; dsimp only at h
  have hcond (i : Fin k) :
      (i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ↔ (genLadderDigraph m k).Adj (.b i) .a := by
    rw [genLadderDigraph_adj_b_a, Fin.ext_iff]; dsimp only; omega
  have hzero : (∑ j : Fin m, if (genLadderDigraph m k).Adj (.c j) .a then
      α * π (.c j) / ((genLadderDigraph m k).outDegree (.c j) : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  simp_rw [← hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [hzero] at h; simp only [genLadderDigraph_adj_a_a, ite_true] at h; linarith

/-- Closed-form expression for `π (.b i)` on `genLadderDigraph m k` for `1 ≤ m` and `0 ≤ α < 1`,
with geometric ratio `α / (m + 1)` and jump term `(1 - α) / (m + k + 1)`. -/
theorem genLadder_stationary_b_eq {m k : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (i : Fin k) :
    let π := pageRankVector (genLadderDigraph m k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π (.b i) = (α / ((m : ℝ) + 1)) ^ (i.1 + 1) * π (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) +
      ((1 - α) / ((m : ℝ) + k + 1)) *
        ∑ j ∈ Finset.range (i.1 + 1), (α / ((m : ℝ) + 1)) ^ j := by
  intro π
  suffices h : ∀ n : ℕ, ∀ hn : n < k, π (.b ⟨n, hn⟩) =
      (α / ((m : ℝ) + 1)) ^ (n + 1) * π (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) +
        ((1 - α) / ((m : ℝ) + k + 1)) *
          ∑ j ∈ Finset.range (n + 1), (α / ((m : ℝ) + 1)) ^ j from h i.1 i.isLt
  intro n; induction n with
  | zero =>
    intro hk; have h0 := genLadder_stationary_eq_b_zero hm hk hα₀ hα₁
    dsimp only at h0; dsimp only [π]; rw [h0, Finset.sum_range_one, pow_zero, pow_one]; ring
  | succ n ih =>
    intro hn; have hsucc := genLadder_stationary_eq_b_succ (m := m) hn hα₀ hα₁
    dsimp only at hsucc; dsimp only [π] at ih ⊢
    rw [hsucc, ih (Nat.lt_of_succ_lt hn)]; conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]; ring

/-- At `α = 1 - 1 / (k : ℝ)` with `1 ≤ m` and `1 ≤ k`,
`π .a < k / 2 ^ (k + 1) + 2 / (m + k + 1)`. -/
theorem genLadder_stationary_a_lt {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    pageRankVector (genLadderDigraph m k) (1 - 1 / (k : ℝ))
        (isUnichain_pageRankMatrix_transpose_of_lt_one _
          (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) (Nat.cast_nonneg k)))
          (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr hk)))) .a <
      (k : ℝ) / 2 ^ (k + 1) + 2 / ((m : ℝ) + k + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hα₀ : 0 ≤ 1 - 1 / (k : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) hkpos.le)
  have hα₁ : 1 - 1 / (k : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr hkpos)
  set α : ℝ := 1 - 1 / (k : ℝ)
  let π := pageRankVector (genLadderDigraph m k) α
    (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
  change π .a < _
  have ha := genLadder_stationary_eq_a (m := m) hk hα₀ hα₁
  have hb := genLadder_stationary_b_eq hm hα₀ hα₁ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  dsimp only at ha hb; rw [mul_div_right_comm] at ha; rw [Nat.sub_add_cancel hk] at hb
  set r : ℝ := α / ((m : ℝ) + 1)
  set cLast : ℝ := π (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
  have h1sub : 1 - α = 1 / (k : ℝ) := by dsimp [α]; ring
  have hmul : (1 / (k : ℝ)) * π .a = r ^ (k + 1) * cLast +
      ((1 / (k : ℝ)) / ((m : ℝ) + k + 1)) * ∑ j ∈ Finset.range (k + 1), r ^ j := by
    have ha' : (1 - α) * π .a =
        (1 - α) / ((m : ℝ) + k + 1) + r * π (.b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) := by
      dsimp only [r, π]; linarith
    dsimp only [π, cLast] at ha' ⊢
    rw [hb] at ha'; rw [← h1sub, ha']; conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]; ring
  have hπa_eq : π .a = (k : ℝ) * r ^ (k + 1) * cLast +
      (1 / ((m : ℝ) + k + 1)) * ∑ j ∈ Finset.range (k + 1), r ^ j := by
    have hmul' := congrArg (fun x ↦ (k : ℝ) * x) hmul
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    calc π .a = (k : ℝ) * ((1 / (k : ℝ)) * π .a) := by field_simp
      _ = (k : ℝ) * (r ^ (k + 1) * cLast +
            ((1 / (k : ℝ)) / ((m : ℝ) + k + 1)) * ∑ j ∈ Finset.range (k + 1), r ^ j) := hmul'
      _ = (k : ℝ) * r ^ (k + 1) * cLast +
            (1 / ((m : ℝ) + k + 1)) * ∑ j ∈ Finset.range (k + 1), r ^ j := by field_simp
  have hr₀ : 0 ≤ r := div_nonneg hα₀ (by positivity)
  have hr_lt : r < 1 / 2 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
      linarith [show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr hm]
    exact (div_lt_div_of_pos_right hα₁ (by positivity)).trans_le
      (one_div_le_one_div_of_le (by norm_num) hm2)
  have hpr : IsPageRankVector (genLadderDigraph m k) α π := isPageRankVector_pageRankVector _ _ _
  have hterm1 : (k : ℝ) * r ^ (k + 1) * cLast < (k : ℝ) / 2 ^ (k + 1) := by
    have hpow := pow_lt_pow_left₀ hr_lt hr₀ (Nat.succ_ne_zero k)
    calc (k : ℝ) * r ^ (k + 1) * cLast ≤ (k : ℝ) * r ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left (hpr.1.le_one _) (mul_nonneg hkpos.le (pow_nonneg hr₀ _))
      _ < (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [mul_one]; exact mul_lt_mul_of_pos_left hpow hkpos
      _ = (k : ℝ) / 2 ^ (k + 1) := by rw [one_div, inv_pow, div_eq_mul_inv]
  have hsum_lt : ∑ j ∈ Finset.range (k + 1), r ^ j < 2 := by
    have hle := Finset.sum_le_sum (s := Finset.range (k + 1))
      fun j _ ↦ pow_le_pow_left₀ hr₀ hr_lt.le j
    have hgeom : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j < 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hval : ((1 / 2 : ℝ) ^ (k + 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
      linarith
    exact lt_of_le_of_lt hle hgeom
  have hterm2 : (1 / ((m : ℝ) + k + 1)) * ∑ j ∈ Finset.range (k + 1), r ^ j <
      2 / ((m : ℝ) + k + 1) := by
    calc (1 / ((m : ℝ) + k + 1)) * ∑ j ∈ Finset.range (k + 1), r ^ j
        < (1 / ((m : ℝ) + k + 1)) * 2 := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = 2 / ((m : ℝ) + k + 1) := by ring
  rw [hπa_eq]; exact add_lt_add hterm1 hterm2

/-- For `1 ≤ m`, as `k → ∞` with `α = 1 - 1 / (k + 1)`, the stationary mass `π .a` converges
to `0`. -/
theorem tendsto_genLadder_stationary_a {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
      pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
        (isUnichain_pageRankMatrix_transpose_of_lt_one _
          (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
            (Nat.cast_nonneg _)))
          (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))) .a)
      atTop (𝓝 0) := by
  have hlim1 :
      Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((k + 1) + 1)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have hhalf : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((k + 1) + 1)) =
        fun k ↦ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) / 2 := by ext k; rw [pow_succ, div_div]
    rw [hhalf]; simpa using (hbase.comp (tendsto_add_atTop_nat 1)).div_const 2
  have hlim2 : Tendsto (fun k : ℕ ↦ 2 / ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hden : (fun k : ℕ ↦ (m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) =
        fun k ↦ ((m : ℝ) + 1) + ((k + 1 : ℕ) : ℝ) := by ext k; ring
    rw [hden]
    exact tendsto_const_nhds.add_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim1.add hlim2) (fun k ↦ ?_) (fun k ↦ ?_)
  · exact (isPageRankVector_pageRankVector (genLadderDigraph m (k + 1)) _ _).1.nonneg
      (GenLadderVertex.a : GenLadderVertex m (k + 1))
  · simpa using (genLadder_stationary_a_lt hm (Nat.succ_pos k)).le

/-- For `1 ≤ m`, the $\ell_1$-distance between the `α = 1` and `α = 1 - 1 / (k + 1)` PageRank
vectors of $\Gamma_{m, k + 1}$ converges to the theoretical upper bound `2` as `k → ∞`. -/
theorem tendsto_genLadder_diff_l1_norm {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp 1
        (pageRankVector (genLadderDigraph m (k + 1)) 1
            (isUnichain_pageRankMatrix_genLadderDigraph_one hm (Nat.succ_pos k)) -
          pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
            (isUnichain_pageRankMatrix_transpose_of_lt_one _
              (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
                (Nat.cast_nonneg _)))
              (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))))‖)
      atTop (𝓝 2) := by
  have hlim :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_genLadder_stationary_a hm)).const_mul 2
  rw [sub_zero, mul_one] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [pageRankVector_genLadderDigraph_one hm (Nat.succ_pos k)]
  exact (l1_norm_pi_single_sub (.a : GenLadderVertex m (k + 1))
    (isPageRankVector_pageRankVector (genLadderDigraph m (k + 1)) _ _).1).symm

/-- For `1 ≤ m`, the $\ell_\infty$-distance between the `α = 1` and `α = 1 - 1 / (k + 1)`
PageRank vectors of $\Gamma_{m, k + 1}$ converges to the theoretical upper bound `1` as `k → ∞`.
-/
theorem tendsto_genLadder_diff_linf_norm {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp (⊤ : ℝ≥0∞)
        (pageRankVector (genLadderDigraph m (k + 1)) 1
            (isUnichain_pageRankMatrix_genLadderDigraph_one hm (Nat.succ_pos k)) -
          pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
            (isUnichain_pageRankMatrix_transpose_of_lt_one _
              (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
                (Nat.cast_nonneg _)))
              (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))))‖)
      atTop (𝓝 1) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_genLadder_stationary_a hm)
  rw [sub_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [pageRankVector_genLadderDigraph_one hm (Nat.succ_pos k)]
  exact (piLp_top_norm_pi_single_sub (.a : GenLadderVertex m (k + 1))
    (isPageRankVector_pageRankVector (genLadderDigraph m (k + 1)) _ _).1).symm

end GenLadderStationary

section HeuristicOptimization

/-- Heuristic approximation to the limiting squared $\ell_2$-norm of the PageRank vector on
non-absorbing vertices of $\Gamma_{m, k}$ as $k \to \infty$ and $\alpha \to 1^-$. -/
@[expose] noncomputable def genLadderSqNormApprox (m : ℝ) : ℝ :=
  (m ^ 2 / (m ^ 2 + 1) ^ 2) * (m - 1 + 1 / (1 - 1 / (1 + m) ^ 2))

/-- Definitional unfolding of `genLadderSqNormApprox`. -/
lemma genLadderSqNormApprox_def (m : ℝ) :
    genLadderSqNormApprox m =
      (m ^ 2 / (m ^ 2 + 1) ^ 2) * (m - 1 + 1 / (1 - 1 / (1 + m) ^ 2)) := rfl

/-- Rational simplification of `genLadderSqNormApprox m` for `m ∉ {0, -1, -2}`. -/
theorem genLadderSqNormApprox_eq {m : ℝ} (hm0 : m ≠ 0) (hm1 : m ≠ -1) (hm2 : m ≠ -2) :
    genLadderSqNormApprox m = (m ^ 4 + 2 * m ^ 3 + m) / ((m + 2) * (m ^ 2 + 1) ^ 2) := by
  have hm1' : 1 + m ≠ 0 := by intro h; exact hm1 (by linarith)
  have hm2' : m + 2 ≠ 0 := by intro h; exact hm2 (by linarith)
  have hm_sq : m ^ 2 + 1 ≠ 0 := by positivity
  have hsub_eq : 1 - 1 / (1 + m) ^ 2 = (m * (m + 2)) / (1 + m) ^ 2 := by
    rw [one_sub_div (pow_ne_zero 2 hm1')]; congr 1; ring
  have hm2m : m * (m + 2) ≠ 0 := mul_ne_zero hm0 hm2'
  rw [genLadderSqNormApprox_def, hsub_eq]; field_simp; ring

/-- At `m = 1`, the heuristic squared norm evaluates to `1 / 3`. -/
theorem genLadderSqNormApprox_one : genLadderSqNormApprox 1 = 1 / 3 := by
  rw [genLadderSqNormApprox_def]; norm_num

/-- At `m = 1`, `√(1 + genLadderSqNormApprox 1) = √(4 / 3)`. -/
theorem sqrt_one_add_genLadderSqNormApprox_one :
    Real.sqrt (1 + genLadderSqNormApprox 1) = Real.sqrt (4 / 3) := by
  rw [genLadderSqNormApprox_one]; norm_num

/-- At `m = 2`, the heuristic squared norm evaluates to `17 / 50`. -/
theorem genLadderSqNormApprox_two : genLadderSqNormApprox 2 = 17 / 50 := by
  rw [genLadderSqNormApprox_def]; norm_num

/-- At `m = 2`, `√(1 + genLadderSqNormApprox 2) = √(67 / 50)`. -/
theorem sqrt_one_add_genLadderSqNormApprox_two :
    Real.sqrt (1 + genLadderSqNormApprox 2) = Real.sqrt (67 / 50) := by
  rw [genLadderSqNormApprox_two]; norm_num

/-- For `m ≥ 1` with `m ≠ 2`, the heuristic squared norm `genLadderSqNormApprox m` is strictly
less than its value at `m = 2` (`17 / 50`). -/
theorem genLadderSqNormApprox_lt_two_of_ne {m : ℕ} (hm : 1 ≤ m) (hm2 : m ≠ 2) :
    genLadderSqNormApprox (m : ℝ) < genLadderSqNormApprox 2 := by
  rcases Nat.lt_or_gt_of_ne hm2 with hm_lt | hm_gt
  · have hm1 : m = 1 := by omega
    subst hm1; rw [Nat.cast_one, genLadderSqNormApprox_one, genLadderSqNormApprox_two]; norm_num
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    set x : ℝ := (n : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg n
    have hm_cast : ((3 + n : ℕ) : ℝ) = x + 3 := by push_cast; ring
    rw [hm_cast, genLadderSqNormApprox_eq (by linarith) (by linarith) (by linarith),
      genLadderSqNormApprox_two, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hpoly : 50 * ((x + 3) ^ 4 + 2 * (x + 3) ^ 3 + (x + 3)) +
        (17 * x ^ 5 + 239 * x ^ 4 + 1272 * x ^ 3 + 3200 * x ^ 2 + 3750 * x + 1600) =
        17 * ((x + 3 + 2) * ((x + 3) ^ 2 + 1) ^ 2) := by ring
    have hpos :
        0 < 17 * x ^ 5 + 239 * x ^ 4 + 1272 * x ^ 3 + 3200 * x ^ 2 + 3750 * x + 1600 := by
      positivity
    linarith

/-- Over positive integers `m ≥ 1`, the heuristic squared norm `genLadderSqNormApprox m` attains
its maximum at `m = 2`. -/
theorem genLadderSqNormApprox_le_two (m : ℕ) (hm : 1 ≤ m) :
    genLadderSqNormApprox (m : ℝ) ≤ genLadderSqNormApprox 2 := by
  by_cases hm2 : m = 2
  · subst hm2; norm_num
  · exact (genLadderSqNormApprox_lt_two_of_ne hm hm2).le

/-- Over positive integers `m ≥ 1`, `√(1 + genLadderSqNormApprox m) ≤ √(67 / 50)`. -/
theorem sqrt_one_add_genLadderSqNormApprox_le (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt (1 + genLadderSqNormApprox (m : ℝ)) ≤ Real.sqrt (67 / 50) := by
  rw [← sqrt_one_add_genLadderSqNormApprox_two]
  exact Real.sqrt_le_sqrt (by linarith [genLadderSqNormApprox_le_two m hm])

/-- Concentrating all mass on vertex `0` versus spreading it uniformly over the remaining three
vertices of `Fin 4` yields an $\ell_2$-difference of `√(4 / 3)`. -/
theorem three_uniform_discrepancy_norm :
    ‖WithLp.toLp 2
      ((Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) -
        fun i : Fin 4 ↦ if i = 0 then 0 else 1 / 3)‖ = Real.sqrt (4 / 3) := by
  have hsq : ‖WithLp.toLp 2 ((Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) -
      fun i : Fin 4 ↦ if i = 0 then 0 else 1 / 3)‖ ^ 2 = 4 / 3 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]; simp; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- The uniform distribution supported on a nonempty finite set `S : Finset V` is a probability
distribution. -/
theorem isProbDist_uniformOn {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (hm : 1 ≤ S.card) :
    ProbabilityTheory.IsProbDist (fun v : V ↦ if v ∈ S then 1 / (S.card : ℝ) else 0) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun v ↦ by split_ifs <;> positivity, ?_⟩
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfilter : Finset.univ.filter (fun v : V ↦ v ∈ S) = S := by ext v; simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard]

/-- For `a ∉ S` and `1 ≤ S.card`, the $\ell_2$-distance between the Dirac distribution at `a` and
the uniform distribution supported on `S` equals `√(1 + 1 / S.card)`. -/
theorem uniform_discrepancy_l2_norm {V : Type*} [Fintype V] [DecidableEq V]
    (a : V) (S : Finset V) (ha : a ∉ S) (hm : 1 ≤ S.card) :
    let u : V → ℝ := fun v ↦ if v ∈ S then 1 / (S.card : ℝ) else 0
    ‖WithLp.toLp 2 ((Pi.single a (1 : ℝ) : V → ℝ) - u)‖ = Real.sqrt (1 + 1 / (S.card : ℝ)) := by
  intro u
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hua : u a = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ha
  have hfilter : Finset.univ.filter (fun v : V ↦ v ∈ S) = S := by ext v; simp
  have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 / (S.card : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm (v : V) : ‖u v‖ ^ 2 = if v ∈ S then (1 / (S.card : ℝ)) ^ 2 else 0 := by
      dsimp only [u]; split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]; field_simp
  have hsq :
      ‖WithLp.toLp 2 ((Pi.single a (1 : ℝ) : V → ℝ) - u)‖ ^ 2 = 1 + 1 / (S.card : ℝ) := by
    rw [l2_norm_sq_pi_single_sub, hua, hu_sq]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- For `a ∉ S` and `3 ≤ S.card`, the $\ell_2$-distance between the Dirac distribution at `a` and
the uniform distribution supported on `S` is at most `√(4 / 3)`. -/
theorem uniform_discrepancy_l2_norm_le_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (a : V) (S : Finset V) (ha : a ∉ S) (hm : 3 ≤ S.card) :
    let u : V → ℝ := fun v ↦ if v ∈ S then 1 / (S.card : ℝ) else 0
    ‖WithLp.toLp 2 ((Pi.single a (1 : ℝ) : V → ℝ) - u)‖ ≤ Real.sqrt (4 / 3) := by
  intro u; rw [uniform_discrepancy_l2_norm a S ha (by omega)]
  refine Real.sqrt_le_sqrt ?_
  have h3 : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hm
  linarith [one_div_le_one_div_of_le (by norm_num) h3]

end HeuristicOptimization

section Conjecture

/-- **Conjecture 2.2 (Farnan–Kenter, `arXiv:2104.07727`)**: for every nonempty finite directed
graph `D` on `Fin n` and any two jumping constants `α₁, α₂ ∈ [0, 1]` satisfying the Section 1.1
well-definedness conditions (`IsPageRankConvergent`, which holds automatically for `0 ≤ α < 1`
and ensures a unique stationary distribution and Markov-chain limit at `α = 1`, avoiding
multi-sink non-uniqueness), the canonical PageRank vectors satisfy
`‖π_{α₁} - π_{α₂}‖₂ < √(67 / 50)`. -/
@[expose] def FarnanKenterConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (D : Digraph (Fin n)) (α₁ α₂ : ℝ),
    α₁ ∈ Set.Icc 0 1 → α₂ ∈ Set.Icc 0 1 →
    ∀ (hC₁ : IsPageRankConvergent D α₁) (hC₂ : IsPageRankConvergent D α₂),
      ‖WithLp.toLp 2
          (pageRankVector D α₁ hC₁.isUnichain - pageRankVector D α₂ hC₂.isUnichain)‖ <
        Real.sqrt (67 / 50)

/-- Definitional unfolding of `FarnanKenterConjecture`. -/
lemma farnanKenterConjecture_def :
    FarnanKenterConjecture =
      (∀ (n : ℕ) [NeZero n] (D : Digraph (Fin n)) (α₁ α₂ : ℝ),
        α₁ ∈ Set.Icc 0 1 → α₂ ∈ Set.Icc 0 1 →
        ∀ (hC₁ : IsPageRankConvergent D α₁) (hC₂ : IsPageRankConvergent D α₂),
          ‖WithLp.toLp 2
              (pageRankVector D α₁ hC₁.isUnichain - pageRankVector D α₂ hC₂.isUnichain)‖ <
            Real.sqrt (67 / 50)) := rfl

/-- Unfolding equivalence for `FarnanKenterConjecture`. -/
@[simp] theorem farnanKenterConjecture_iff :
    FarnanKenterConjecture ↔
      ∀ (n : ℕ) [NeZero n] (D : Digraph (Fin n)) (α₁ α₂ : ℝ),
        α₁ ∈ Set.Icc 0 1 → α₂ ∈ Set.Icc 0 1 →
        ∀ (hC₁ : IsPageRankConvergent D α₁) (hC₂ : IsPageRankConvergent D α₂),
          ‖WithLp.toLp 2
              (pageRankVector D α₁ hC₁.isUnichain - pageRankVector D α₂ hC₂.isUnichain)‖ <
            Real.sqrt (67 / 50) := .rfl

end Conjecture

end Papers.arxiv_2104_07727
