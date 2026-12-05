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

public import Papers.arxiv_2104_07727.Asymptotics
public import Papers.arxiv_2104_07727.GeneralConstruction

/-!
# Source Discrepancy Counterexamples and Disproofs

This module provides formal counterexamples and disproofs, under standard Lean axioms, for all
repairable mathematical discrepancies in the compiled LaTeX source of Farnan and Kenter,
*A Tale of Two Limits: An Extremal Pagerank Problem* (`arXiv:2104.07727`, 2021). Every main
theorem and conjecture in the paper (Theorem 2.1 and Conjecture 2.2) remains completely intact
and is formally proved/formalized in the sibling modules.

## Main declarations

- `Papers.arxiv_2104_07727.erratum_pageRankMatrix_missing_adj`: Section 1.1 transition matrix
  display omits the arc condition `(j, i) ∈ E`, violating column-stochasticity.
- `Papers.arxiv_2104_07727.ladderPR_two_values`: exact stationary distribution of
  `ladderDigraph 2` at `α = 1 / 2`.
- `Papers.arxiv_2104_07727.erratum_deltaPi_a_eq_lines_497_503`,
  `Papers.arxiv_2104_07727.erratum_deltaPi_a_eq_line_536`: Section 2.2.2 $\Delta \pi_A$
  equations fail at `k = 2`.
- `Papers.arxiv_2104_07727.erratum_eq_pi_a2_line_552`: Section 2.2.2 Eq. (2.1) final equality
  fails for all `k`.
- `Papers.arxiv_2104_07727.erratum_pi_c1_lines_589_614`: Section 2.2.3 $\pi_{C_1}$ and
  $\Delta \pi_{C_1}$ equations omit `(1 - 1 / k)` on $\pi_{C_2} / 3$ and fail for all `k ≥ 1`.
- `Papers.arxiv_2104_07727.erratum_geom_sum_b_line_694`: Section 2.2.3 geometric sum omits the
  leading factor `(1 - 1 / k) / 3` and fails for all `k ≥ 1`.
- `Papers.arxiv_2104_07727.erratum_limit_strict_gt_line_807`: Section 2.2.4 strict limit
  inequality `1 > ...` fails since the right-hand limit equals `1`.
- `Papers.arxiv_2104_07727.erratum_pi_a_bound_implicit_line_842`,
  `Papers.arxiv_2104_07727.erratum_ineq_lines_842_847`,
  `Papers.arxiv_2104_07727.erratum_solve_pi_c2_line_850`: Section 2.2.4 `1 / (2 * k)`
  substitution breaks the $\pi_A$ bound (`k = 5`) and the displayed inequality (`k = 10`), and
  omitting `2 / 5` on `d` fails equivalence for all `d > 0`.
- `Papers.arxiv_2104_07727.erratum_l2_lower_line_885`,
  `Papers.arxiv_2104_07727.erratum_geom_sum_sq_line_887`: Section 2.2.5 omitted squares fail at
  `k = 2`, and the geometric-sum equality fails for all `k ≥ 2` even with squares restored.
- `Papers.arxiv_2104_07727.erratum_pi_b_eq_line_912`: Section 2.2.5 recurrence sum up to
  `i - 1` misses the direct-jump term for all `k ≥ 1` and `i`.
- `Papers.arxiv_2104_07727.erratum_pi_b_sq_line_922`: Section 2.2.5 omitted cross-term factor
  `2` fails at `k = 6`, `B_1`.
- `Papers.arxiv_2104_07727.erratum_l2_norm_sq_line_961`: Section 2.2.5 omitted square on the
  left-hand side fails at `k = 1`.
- `Papers.arxiv_2104_07727.erratum_l1_limit_line_1073`: Section 3 states `‖·‖₁ → 1`, whereas
  both `ladderDigraph` and `genLadderDigraph` converge to `2 ≠ 1`.

## Source correspondence

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`), lines
  185–188, 497, 503, 536, 552, 589, 591, 598, 614, 694, 807, 842, 847, 850, 852, 885, 887,
  912, 922, 961, and 1073.

## Formalization Notes

All items above are repairable intermediate statement/formula discrepancies logged in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_07727

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal Topology

section PageRankMatrixErratum

/-- **Section 1.1 (`ATaleOfLimitsPageRank.tex:185-188`)**: omitting the arc condition
`D.Adj j i` in the displayed PageRank transition matrix yields a matrix on `ladderDigraph 1` at
`α = 1 / 2` whose column `.a` sums to `5 / 2 ≠ 1`, violating column-stochasticity and
differing from `pageRankMatrix (ladderDigraph 1) (1 / 2)`. -/
theorem erratum_pageRankMatrix_missing_adj :
    let Rlit : Matrix (LadderVertex 1) (LadderVertex 1) ℝ := Matrix.of fun _ j ↦
      if (ladderDigraph 1).outDegree j ≠ 0 then
        (1 / 2 : ℝ) / ((ladderDigraph 1).outDegree j : ℝ) +
          (1 - 1 / 2) / (Fintype.card (LadderVertex 1) : ℝ)
      else
        1 / (Fintype.card (LadderVertex 1) : ℝ)
    (∑ i : LadderVertex 1, Rlit i .a) = 5 / 2 ∧
      Rlit ∉ Matrix.colStochastic ℝ (LadderVertex 1) ∧
      Rlit .c1 .a ≠ pageRankMatrix (ladderDigraph 1) (1 / 2) .c1 .a := by
  intro Rlit
  have hdeg : (ladderDigraph 1).outDegree .a = 1 := outDegree_ladderDigraph_a 1
  have hcard : Fintype.card (LadderVertex 1) = 4 := card_ladderVertex 1
  have hentry : ∀ i : LadderVertex 1, Rlit i .a = 5 / 8 := by
    intro i
    change (if (ladderDigraph 1).outDegree .a ≠ 0 then
      (1 / 2 : ℝ) / ((ladderDigraph 1).outDegree .a : ℝ) +
        (1 - 1 / 2) / (Fintype.card (LadderVertex 1) : ℝ)
      else 1 / (Fintype.card (LadderVertex 1) : ℝ)) = 5 / 8
    rw [hdeg, hcard]
    norm_num
  have hsum : (∑ i : LadderVertex 1, Rlit i .a) = 5 / 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ hentry i, Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  have hnot : Rlit ∉ Matrix.colStochastic ℝ (LadderVertex 1) := by
    intro hmem
    have hcol := (Matrix.mem_colStochastic_iff_sum.mp hmem).2 .a
    linarith
  have hnadj : ¬ (ladderDigraph 1).Adj .a .c1 := by
    simp [ladderDigraph_adj_a]
  have hpr : pageRankMatrix (ladderDigraph 1) (1 / 2) .c1 .a = 1 / 8 := by
    rw [pageRankMatrix_apply_of_not_adj (1 / 2) (outDegree_ladderDigraph_ne_zero .a) hnadj, hcard]
    norm_num
  refine ⟨hsum, hnot, ?_⟩
  rw [hentry .c1, hpr]
  norm_num

end PageRankMatrixErratum

section ExactLadderTwo

/-- Exact stationary PageRank values on `ladderDigraph 2` at `α = 1 - 1 / 2 = 1 / 2`:
`π .c1 = 21 / 85`, `π .c2 = 21 / 85`, `π (.b 0) = 12 / 85`, `π (.b 1) = 21 / 170`, and
`π .a = 41 / 170`. -/
theorem ladderPR_two_values :
    let π := ladderPR 2 (by decide)
    π .c1 = 21 / 85 ∧ π .c2 = 21 / 85 ∧
      π (.b ⟨0, by decide⟩) = 12 / 85 ∧
      π (.b ⟨1, by decide⟩) = 21 / 170 ∧
      π .a = 41 / 170 := by
  intro π
  have hsum := ladderPR_sum_eq_one (k := 2) (by decide)
  rw [Fin.sum_univ_two] at hsum
  have hc12 : π .c1 = π .c2 := ladderPR_c1_eq_c2 (by decide)
  have hb0 := ladder_stationary_eq_b_zero (k := 2) (by decide)
    (alphaSubOne_nonneg (k := 2) (by decide)) (alphaSubOne_lt_one (k := 2) (by decide))
  have hb1 := ladder_stationary_eq_b_succ (k := 2) (i := 0) (by decide)
    (alphaSubOne_nonneg (k := 2) (by decide)) (alphaSubOne_lt_one (k := 2) (by decide))
  have ha := ladder_stationary_eq_a (k := 2) (by decide)
    (alphaSubOne_nonneg (k := 2) (by decide)) (alphaSubOne_lt_one (k := 2) (by decide))
  dsimp only at hb0 hb1 ha
  rw [← ladderPR_def 2 (by decide), one_sub_alphaSubOne 2, alphaSubOne_apply] at hb0 hb1 ha
  simp only [Nat.cast_ofNat] at hb0 hb1 ha
  have hsum' : π .c1 + π .c2 + (π (.b ⟨0, by decide⟩) + π (.b ⟨1, by decide⟩)) + π .a = 1 :=
    hsum
  have hb0' : π (.b ⟨0, by decide⟩) = 1 / 2 / (2 + 3) + (1 - 1 / 2) * π .c2 / 3 := hb0
  have hb1' :
      π (.b ⟨1, by decide⟩) = 1 / 2 / (2 + 3) + (1 - 1 / 2) * π (.b ⟨0, by decide⟩) / 3 :=
    hb1
  have ha' :
      π .a = 1 / 2 / (2 + 3) + (1 - 1 / 2) * π .a + (1 - 1 / 2) * π (.b ⟨1, by decide⟩) / 3 :=
    ha
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ExactLadderTwo

section SectionTwoErrata

/-- **Section 2.2.2 (`ATaleOfLimitsPageRank.tex:497, 503`)**: the displayed expressions for
`Δπ_A` write `((1 - 1 / k) / 3) ^ k` instead of `^ (k + 1)` and omit the `B_1 → ⋯ → B_k → A`
term in the geometric sum. At `k = 2`, the displayed RHS evaluates to `1 / 340 ≠ 0`, whereas the
actual net change `deltaPi (ladderDigraph 2) (alphaSubOne 2) π .a` is `0`. -/
theorem erratum_deltaPi_a_eq_lines_497_503 :
    let π := ladderPR 2 (by decide)
    let rhs :=
      (1 - 1 / (2 : ℝ)) ^ 2 * π .c2 * (1 / 3 : ℝ) ^ 2 - (1 / 2 : ℝ) * π .a +
        ∑ i ∈ Finset.Icc 1 2,
          ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (2 - i) * (1 - 1 / (2 : ℝ)) ^ (2 - i)) / (3 + 2)
    rhs = 1 / 340 ∧ rhs ≠ deltaPi (ladderDigraph 2) (alphaSubOne 2) π .a := by
  intro π rhs
  have hval := ladderPR_two_values
  dsimp only at hval
  have hc2 : π .c2 = 21 / 85 := hval.2.1
  have ha : π .a = 41 / 170 := hval.2.2.2.2
  have hdelta : deltaPi (ladderDigraph 2) (alphaSubOne 2) π .a = 0 :=
    (isPageRankVector_ladderPR (k := 2) (by decide)).deltaPi_eq_zero .a
  have hsum : ∑ i ∈ Finset.Icc 1 2,
      ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (2 - i) * (1 - 1 / (2 : ℝ)) ^ (2 - i)) / (3 + 2) =
      7 / 60 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  have hrhs : rhs = 1 / 340 := by
    dsimp only [rhs]
    rw [hsum, hc2, ha]
    norm_num
  refine ⟨hrhs, ?_⟩
  rw [hrhs, hdelta]
  norm_num

/-- **Section 2.2.2 (`ATaleOfLimitsPageRank.tex:536`)**: the third displayed equation for
`Δπ_A` additionally replaces `(1 - 1 / k) ^ (k - i)` by `(1 - 1 / k) ^ k`. At `k = 2`, this
expression evaluates to `-41 / 510 ≠ 0`. -/
theorem erratum_deltaPi_a_eq_line_536 :
    let π := ladderPR 2 (by decide)
    let rhs :=
      (1 - 1 / (2 : ℝ)) ^ 2 * π .c2 * (1 / 3 : ℝ) ^ 2 - (1 / 2 : ℝ) * π .a +
        ∑ i ∈ Finset.Icc 1 2,
          ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (2 - i) * (1 - 1 / (2 : ℝ)) ^ 2) / (3 + 2)
    rhs = -41 / 510 ∧ rhs ≠ deltaPi (ladderDigraph 2) (alphaSubOne 2) π .a := by
  intro π rhs
  have hval := ladderPR_two_values
  dsimp only at hval
  have hc2 : π .c2 = 21 / 85 := hval.2.1
  have ha : π .a = 41 / 170 := hval.2.2.2.2
  have hdelta : deltaPi (ladderDigraph 2) (alphaSubOne 2) π .a = 0 :=
    (isPageRankVector_ladderPR (k := 2) (by decide)).deltaPi_eq_zero .a
  have hsum : ∑ i ∈ Finset.Icc 1 2,
      ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (2 - i) * (1 - 1 / (2 : ℝ)) ^ 2) / (3 + 2) = 1 / 30 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  have hrhs : rhs = -41 / 510 := by
    dsimp only [rhs]
    rw [hsum, hc2, ha]
    norm_num
  refine ⟨hrhs, ?_⟩
  rw [hrhs, hdelta]
  norm_num

/-- **Section 2.2.2 (`ATaleOfLimitsPageRank.tex:552`, Eq. (2.1))**: the final `=` replacing
`3 / (2 * (3 + k))` by `3 / (2 * (k + 1))` is strictly `<` (and hence `≠`) for every `k : ℕ`.
-/
theorem erratum_eq_pi_a2_line_552 (k : ℕ) :
    (1 / 3 : ℝ) ^ k / (1 / (k : ℝ)) + 3 / (2 * (3 + (k : ℝ))) <
        (k : ℝ) / 3 ^ k + 3 / (2 * ((k : ℝ) + 1)) ∧
      (1 / 3 : ℝ) ^ k / (1 / (k : ℝ)) + 3 / (2 * (3 + (k : ℝ))) ≠
        (k : ℝ) / 3 ^ k + 3 / (2 * ((k : ℝ) + 1)) := by
  have hpow : (1 / 3 : ℝ) ^ k / (1 / (k : ℝ)) = (k : ℝ) / 3 ^ k := by
    rw [one_div, one_div, inv_pow, div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  have hlt : 3 / (2 * (3 + (k : ℝ))) < 3 / (2 * ((k : ℝ) + 1)) := by
    refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
    linarith
  have hfull : (1 / 3 : ℝ) ^ k / (1 / (k : ℝ)) + 3 / (2 * (3 + (k : ℝ))) <
      (k : ℝ) / 3 ^ k + 3 / (2 * ((k : ℝ) + 1)) := by
    rw [hpow]
    linarith
  exact ⟨hfull, hfull.ne⟩

/-- **Section 2.2.3 (`ATaleOfLimitsPageRank.tex:589, 591, 598, 614`)**: the displayed
equations for `π_{C_1}`, `π_{C_2}`, and `Δπ_{C_1}` omit the factor `(1 - 1 / k)` on
`π_{C_2} / 3` (or write `π_{C_1} / 3`). Because `(1 / k) * π .c2 / 3 > 0`, all literal
equalities fail for every `k ≥ 1`. -/
theorem erratum_pi_c1_lines_589_614 {k : ℕ} (hk : 1 ≤ k) :
    let π := ladderPR k hk
    let s := ∑ i : Fin k, π (.b i)
    let rhs589 := (1 / (k : ℝ)) / (3 + (k : ℝ)) + (1 - 1 / (k : ℝ)) * (s / 3) +
      π .c1 / 3 + (1 - 1 / (k : ℝ)) * (π .c1 / 2)
    let rhs614 := (1 / (k : ℝ)) / (3 + (k : ℝ)) + (1 - 1 / (k : ℝ)) * (s / 3) +
      π .c2 / 3 + (1 - 1 / (k : ℝ)) * (π .c1 / 2)
    π .c1 < rhs589 ∧ π .c1 ≠ rhs589 ∧
      π .c1 < rhs614 ∧ π .c1 ≠ rhs614 ∧
      rhs614 - π .c1 ≠ deltaPi (ladderDigraph k) (alphaSubOne k) π .c1 := by
  intro π s rhs589 rhs614
  have hc1 := ladder_stationary_eq_c1 hk (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk)
  dsimp only at hc1
  rw [← ladderPR_def k hk, one_sub_alphaSubOne k, alphaSubOne_apply] at hc1
  have hc12 : π .c1 = π .c2 := ladderPR_c1_eq_c2 hk
  have hc2pos : 0 < π .c2 := ladderPR_pos hk .c2
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have herr : 0 < (1 / (k : ℝ)) * π .c2 / 3 := by positivity
  have hdiff614 : rhs614 - π .c1 = (1 / (k : ℝ)) * π .c2 / 3 := by
    dsimp only [rhs614, s, π]
    rw [show (3 : ℝ) + (k : ℝ) = (k : ℝ) + 3 by ring]
    linear_combination -hc1
  have h589_eq : rhs589 = rhs614 := by
    dsimp only [rhs589, rhs614]
    rw [hc12]
  have hdelta : deltaPi (ladderDigraph k) (alphaSubOne k) π .c1 = 0 :=
    (isPageRankVector_ladderPR hk).deltaPi_eq_zero .c1
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [hdiff614, hdelta]
  exact herr.ne'

/-- **Section 2.2.3 (`ATaleOfLimitsPageRank.tex:694`)**: the displayed geometric-series formula
for `∑_{i=1}^k ((1 - 1 / k) / 3) ^ i * π_{C_2}` starts at `i = 0` rather than `i = 1`, omitting
the leading factor `(1 - 1 / k) / 3`. The literal equality fails for every `k ≥ 1` (at `k = 1`,
the LHS is `0` while the RHS is `π .c2 = 1 / 4`). -/
theorem erratum_geom_sum_b_line_694 {k : ℕ} (hk : 1 ≤ k) :
    let π := ladderPR k hk
    let r := (1 - 1 / (k : ℝ)) / 3
    (∑ i ∈ Finset.Icc 1 k, (1 - 1 / (k : ℝ)) ^ i * (π .c2 / 3 ^ i)) <
        (π .c2 - π .c2 * r ^ k) / (1 - r) ∧
      (∑ i ∈ Finset.Icc 1 k, (1 - 1 / (k : ℝ)) ^ i * (π .c2 / 3 ^ i)) ≠
        (π .c2 - π .c2 * r ^ k) / (1 - r) := by
  intro π r
  have hr₀ : 0 ≤ r := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : r < 1 / 3 := div_lt_div_of_pos_right (alphaSubOne_lt_one hk) (by norm_num)
  have hrlt1 : r < 1 := lt_trans hr₁ (by norm_num)
  have h1mr : 0 < 1 - r := sub_pos.mpr hrlt1
  have hgeom : ∑ j ∈ Finset.range k, r ^ j = (r ^ k - 1) / (r - 1) :=
    geom_sum_eq hrlt1.ne k
  have hIcc : Finset.Icc 1 k = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx1, hxk⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨j, hjk, rfl⟩
      omega
  have hlhs_eq :
      (∑ i ∈ Finset.Icc 1 k, (1 - 1 / (k : ℝ)) ^ i * (π .c2 / 3 ^ i)) =
        r * ((π .c2 - π .c2 * r ^ k) / (1 - r)) := by
    rw [hIcc, Finset.sum_map]
    have hterm (j : ℕ) :
        (1 - 1 / (k : ℝ)) ^ (j + 1) * (π .c2 / 3 ^ (j + 1)) = (r * π .c2) * r ^ j := by
      simp only [r, div_pow, pow_succ']
      ring
    simp_rw [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, hterm, ← Finset.mul_sum, hgeom]
    have hne1 : 1 - r ≠ 0 := h1mr.ne'
    have hne2 : r - 1 ≠ 0 := sub_ne_zero.mpr hrlt1.ne
    field_simp
    ring
  have hrhs_pos : 0 < (π .c2 - π .c2 * r ^ k) / (1 - r) := by
    have hrk : r ^ k < 1 := pow_lt_one₀ hr₀ hrlt1 (Nat.ne_of_gt hk)
    have hc2 : 0 < π .c2 := ladderPR_pos hk .c2
    exact div_pos (by nlinarith) h1mr
  have hlt : r * ((π .c2 - π .c2 * r ^ k) / (1 - r)) < (π .c2 - π .c2 * r ^ k) / (1 - r) := by
    nlinarith
  rw [hlhs_eq]
  exact ⟨hlt, hlt.ne⟩

/-- **Section 2.2.4 (`ATaleOfLimitsPageRank.tex:807`)**: replacing `≥` by strict `>` in the limit
inequality fails because the right-hand side converges to `2 / 5 + (2 / 5) / (2 / 3) - 0 = 1`. -/
theorem erratum_limit_strict_gt_line_807 :
    let L1 : ℝ := 2 / 5
    let L2 : ℝ := (2 / 5 : ℝ) / (1 - 1 / 3)
    let L3 : ℝ := 0
    Tendsto (fun k : ℕ ↦ ladderPR (k + 1) (Nat.succ_pos k) .c2) atTop (𝓝 L1) ∧
      Tendsto (fun k : ℕ ↦
        ladderPR (k + 1) (Nat.succ_pos k) .c2 / (1 - alphaSubOne (k + 1) / 3))
        atTop (𝓝 L2) ∧
      Tendsto (fun k : ℕ ↦
        ladderPR (k + 1) (Nat.succ_pos k) .c2 * (alphaSubOne (k + 1) / 3) ^ (k + 1) /
          (1 - alphaSubOne (k + 1) / 3))
        atTop (𝓝 L3) ∧
      ¬ (1 > L1 + L2 - L3) := by
  have h1 : Tendsto (fun k : ℕ ↦ ladderPR (k + 1) (Nat.succ_pos k) .c2) atTop (𝓝 (2 / 5)) :=
    tendsto_ladder_stationary_c2
  have halpha : Tendsto (fun k : ℕ ↦ alphaSubOne (k + 1)) atTop (𝓝 1) := by
    simp only [alphaSubOne_apply]
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) _ _)
  have hden : Tendsto (fun k : ℕ ↦ 1 - alphaSubOne (k + 1) / 3) atTop (𝓝 (1 - 1 / 3)) :=
    tendsto_const_nhds.sub (halpha.div_const 3)
  have h2 :
      Tendsto (fun k : ℕ ↦
        ladderPR (k + 1) (Nat.succ_pos k) .c2 / (1 - alphaSubOne (k + 1) / 3))
        atTop (𝓝 ((2 / 5 : ℝ) / (1 - 1 / 3))) :=
    h1.div hden (by norm_num)
  have hpow : Tendsto (fun k : ℕ ↦ (alphaSubOne (k + 1) / 3) ^ (k + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (0 : ℝ))
      (h := fun k : ℕ ↦ (1 / 3 : ℝ) ^ (k + 1)) tendsto_const_nhds ?_ (fun k ↦ ?_) (fun k ↦ ?_)
    · have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ))
        (by norm_num) (by norm_num)
      simpa using (tendsto_add_atTop_iff_nat 1).mpr h0
    · exact pow_nonneg (div_nonneg (alphaSubOne_nonneg (Nat.succ_pos k)) (by norm_num)) _
    · exact pow_le_pow_left₀
        (div_nonneg (alphaSubOne_nonneg (Nat.succ_pos k)) (by norm_num))
        (div_le_div_of_nonneg_right (alphaSubOne_lt_one (Nat.succ_pos k)).le (by norm_num)) _
  have h3 :
      Tendsto (fun k : ℕ ↦
        ladderPR (k + 1) (Nat.succ_pos k) .c2 * (alphaSubOne (k + 1) / 3) ^ (k + 1) /
          (1 - alphaSubOne (k + 1) / 3))
        atTop (𝓝 0) := by
    have hnum := h1.mul hpow
    convert hnum.div hden (by norm_num) using 1
    norm_num
  refine ⟨h1, h2, h3, ?_⟩
  norm_num

/-- **Section 2.2.4 (`ATaleOfLimitsPageRank.tex:842`, implicit `π_A` bound)**: substituting
`1 / (2 * k)` for `3 / (2 * (k + 3))` breaks the upper bound `π_A < k / 3 ^ k + 1 / (2 * k)`
for `k = 5` (since `π_A > 1 / 8 > 5 / 243 + 1 / 10`). -/
theorem erratum_pi_a_bound_implicit_line_842 :
    (5 : ℝ) / 3 ^ 5 + 1 / (2 * 5) < ladderPR 5 (by decide) .a := by
  have ha := ladder_stationary_a_eq_alphaSubOne (k := 5) (by decide)
  have hc2 : 0 < ladderPR 5 (by decide) .c2 := ladderPR_pos (by decide) .c2
  have hr₀ : 0 ≤ alphaSubOne 5 / 3 := div_nonneg (alphaSubOne_nonneg (by decide)) (by norm_num)
  have hterm1 : 0 < (alphaSubOne 5 / 3) ^ (5 + 1) * ladderPR 5 (by decide) .c2 := by
    have hpos : 0 < alphaSubOne 5 := alphaSubOne_pos (by decide)
    positivity
  have hsum : 1 ≤ ∑ j ∈ Finset.range (5 + 1), (alphaSubOne 5 / 3) ^ j := by
    have h0 : 0 ∈ Finset.range (5 + 1) := Finset.mem_range.mpr (by decide)
    calc
      (1 : ℝ) = (alphaSubOne 5 / 3) ^ 0 := (pow_zero _).symm
      _ ≤ ∑ j ∈ Finset.range (5 + 1), (alphaSubOne 5 / 3) ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg hr₀ j) h0
  have ha_gt : (1 : ℝ) / 8 < ladderPR 5 (by decide) .a := by
    have h1 : (1 / (5 : ℝ)) / ((5 : ℝ) + 3) * 1 < (1 / (5 : ℝ)) * ladderPR 5 (by decide) .a := by
      have hmul : (1 / (5 : ℝ)) / ((5 : ℝ) + 3) * 1 ≤
          ((1 / (5 : ℝ)) / ((5 : ℝ) + 3)) *
            ∑ j ∈ Finset.range (5 + 1), (alphaSubOne 5 / 3) ^ j :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      linarith [ha]
    linarith
  linarith

/-- **Section 2.2.4 (`ATaleOfLimitsPageRank.tex:842, 847`)**: the literal inequality
`1 < 2 * π_{C_2} + k / 3 ^ k + 1 / (2 * k) +`
`(π_{C_2} / 6 + 5 * π_{C_2} / (6 * k)) * (3 / (1 - 1 / k))`
is itself false at `k = 10`, where the right-hand side is strictly less than `1`. -/
theorem erratum_ineq_lines_842_847 :
    let π := ladderPR 10 (by decide)
    2 * π .c2 + (10 : ℝ) / 3 ^ 10 + 1 / (2 * 10) +
        (π .c2 / 6 + 5 * π .c2 / (6 * 10)) * (3 / (1 - 1 / (10 : ℝ))) < 1 := by
  intro π
  have hsum := ladderPR_sum_eq_one (k := 10) (by decide)
  rw [ladderPR_c1_eq_c2 (k := 10) (by decide)] at hsum
  have hc2 := ladder_stationary_c2_reduced (k := 10) (by decide)
    (alphaSubOne_nonneg (k := 10) (by decide)) (alphaSubOne_lt_one (k := 10) (by decide))
  dsimp only at hc2
  rw [← ladderPR_def 10 (by decide), one_sub_alphaSubOne 10, alphaSubOne_apply] at hc2
  have hb_eq :
      ∑ i : Fin 10, π (.b i) =
        (π .c2 / 6 + 5 * π .c2 / (6 * 10)) * (3 / (1 - 1 / (10 : ℝ))) - 1 / 39 := by
    linarith [hc2]
  have ha := ladder_stationary_a_eq_alphaSubOne (k := 10) (by decide)
  have hr₀ : 0 ≤ alphaSubOne 10 / 3 := div_nonneg (alphaSubOne_nonneg (by decide)) (by norm_num)
  have hpos1 : 0 < (alphaSubOne 10 / 3) ^ (10 + 1) * π .c2 := by
    have hα : 0 < alphaSubOne 10 := alphaSubOne_pos (by decide)
    have hc2pos : 0 < π .c2 := ladderPR_pos (by decide) .c2
    positivity
  have hsum_ge : 1 ≤ ∑ j ∈ Finset.range (10 + 1), (alphaSubOne 10 / 3) ^ j := by
    have h0 : 0 ∈ Finset.range (10 + 1) := Finset.mem_range.mpr (by decide)
    calc
      (1 : ℝ) = (alphaSubOne 10 / 3) ^ 0 := (pow_zero _).symm
      _ ≤ ∑ j ∈ Finset.range (10 + 1), (alphaSubOne 10 / 3) ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg hr₀ j) h0
  have ha_gt : (1 : ℝ) / 13 < π .a := by
    have hlow : (1 / (10 : ℝ)) / ((10 : ℝ) + 3) * 1 ≤
        ((1 / (10 : ℝ)) / ((10 : ℝ) + 3)) *
          ∑ j ∈ Finset.range (10 + 1), (alphaSubOne 10 / 3) ^ j :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    linarith [ha]
  have hdiff :
      2 * π .c2 + (10 : ℝ) / 3 ^ 10 + 1 / (2 * 10) +
          (π .c2 / 6 + 5 * π .c2 / (6 * 10)) * (3 / (1 - 1 / (10 : ℝ))) - 1 =
        (10 : ℝ) / 3 ^ 10 + 1 / (2 * 10) + 1 / 39 - π .a := by
    linarith [hsum, hb_eq]
  have hnum : (10 : ℝ) / 3 ^ 10 + 1 / (2 * 10) + 1 / 39 < 1 / 13 := by
    norm_num
  linarith

/-- **Section 2.2.4 (`ATaleOfLimitsPageRank.tex:850, 852`)**: solving `1 < (5 / 2) * x + d`
yields `2 / 5 - (2 / 5) * d < x`, not `2 / 5 - d < x`. Whenever `0 < d`, `2 / 5 - d < x` fails to
imply `1 < (5 / 2) * x + d` (witnessed by `x = 2 / 5 - (3 / 5) * d`). -/
theorem erratum_solve_pi_c2_line_850 {d : ℝ} (hd : 0 < d) :
    (∀ x : ℝ, 1 < (5 / 2 : ℝ) * x + d ↔ 2 / 5 - (2 / 5 : ℝ) * d < x) ∧
      ∃ x : ℝ, 2 / 5 - d < x ∧ ¬ (1 < (5 / 2 : ℝ) * x + d) := by
  refine ⟨fun x ↦ ?_, 2 / 5 - (3 / 5 : ℝ) * d, by linarith, by linarith⟩
  constructor <;> intro h <;> linarith

/-- **Section 2.2.5 (`ATaleOfLimitsPageRank.tex:885`)**: omitting the squares on
`((1 - 1 / k) / 3) ^ i * π_{C_2}` reverses the strict inequality at `k = 2`. -/
theorem erratum_l2_lower_line_885 :
    let π := ladderPR 2 (by decide)
    ‖WithLp.toLp 2 π‖ ^ 2 <
      π .a ^ 2 + π .c1 ^ 2 + π .c2 ^ 2 +
        ∑ i ∈ Finset.Icc 1 2, (1 - 1 / (2 : ℝ)) ^ i * (π .c2 / 3 ^ i) := by
  intro π
  have hval := ladderPR_two_values
  dsimp only at hval
  have hc1 : π .c1 = 21 / 85 := hval.1
  have hc2 : π .c2 = 21 / 85 := hval.2.1
  have hb0 : π (.b 0) = 12 / 85 := hval.2.2.1
  have hb1 : π (.b 1) = 21 / 170 := hval.2.2.2.1
  have ha : π .a = 41 / 170 := hval.2.2.2.2
  have hnorm : ‖WithLp.toLp 2 π‖ ^ 2 = 3113 / 14450 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcongr : (∑ v : LadderVertex 2, ‖π v‖ ^ 2) = ∑ v : LadderVertex 2, π v ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hcongr, sum_ladderVertex, Fin.sum_univ_two, hc1, hc2, hb0, hb1, ha]
    norm_num
  have hsum :
      ∑ i ∈ Finset.Icc 1 2, (1 - 1 / (2 : ℝ)) ^ i * (π .c2 / 3 ^ i) = 49 / 1020 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), hc2]
    norm_num
  rw [hnorm, hsum, hc1, hc2, ha]
  norm_num

/-- **Section 2.2.5 (`ATaleOfLimitsPageRank.tex:887`)**: even after restoring the squares in
`∑_{i=1}^k ((1 - 1 / k) / 3) ^ (2 * i) * π_{C_2} ^ 2`, the equality to
`(π_{C_2} ^ 2 - π_{C_2} ^ 2 * ((1 - 1 / k) / 3) ^ (2 * k)) / (1 - ((1 - 1 / k) / 3) ^ 2)` omits
the `i = k` term and fails strictly for every `k ≥ 2`. -/
theorem erratum_geom_sum_sq_line_887 {k : ℕ} (hk : 2 ≤ k) :
    let hk1 : 1 ≤ k := Nat.le_of_succ_le hk
    let π := ladderPR k hk1
    let r := (1 - 1 / (k : ℝ)) / 3
    (π .a ^ 2 + π .c1 ^ 2 + (π .c2 ^ 2 - π .c2 ^ 2 * r ^ (2 * k)) / (1 - r ^ 2)) <
        (π .a ^ 2 + π .c1 ^ 2 + π .c2 ^ 2 +
          ∑ i ∈ Finset.Icc 1 k, (1 - 1 / (k : ℝ)) ^ (2 * i) * (π .c2 ^ 2 / 3 ^ (2 * i))) ∧
      (π .a ^ 2 + π .c1 ^ 2 + π .c2 ^ 2 +
          ∑ i ∈ Finset.Icc 1 k, (1 - 1 / (k : ℝ)) ^ (2 * i) * (π .c2 ^ 2 / 3 ^ (2 * i))) ≠
        (π .a ^ 2 + π .c1 ^ 2 + (π .c2 ^ 2 - π .c2 ^ 2 * r ^ (2 * k)) / (1 - r ^ 2)) := by
  intro hk1 π r
  have hrpos : 0 < r := div_pos (alphaSubOne_pos hk) (by norm_num)
  have hrlt1 : r < 1 := lt_trans (div_lt_div_of_pos_right (alphaSubOne_lt_one hk1) (by norm_num))
    (by norm_num)
  have hr2lt1 : r ^ 2 < 1 := by nlinarith
  have hgeom : ∑ j ∈ Finset.range (k + 1), (r ^ 2) ^ j =
      ((r ^ 2) ^ (k + 1) - 1) / (r ^ 2 - 1) :=
    geom_sum_eq hr2lt1.ne (k + 1)
  have hIcc : Finset.Icc 1 k = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx1, hxk⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨j, hjk, rfl⟩
      omega
  have hlhs_eq :
      π .c2 ^ 2 +
          ∑ i ∈ Finset.Icc 1 k, (1 - 1 / (k : ℝ)) ^ (2 * i) * (π .c2 ^ 2 / 3 ^ (2 * i)) =
        (π .c2 ^ 2 - π .c2 ^ 2 * r ^ (2 * k + 2)) / (1 - r ^ 2) := by
    rw [hIcc, Finset.sum_map]
    have hterm (j : ℕ) :
        (1 - 1 / (k : ℝ)) ^ (2 * (j + 1)) * (π .c2 ^ 2 / 3 ^ (2 * (j + 1))) =
          π .c2 ^ 2 * (r ^ 2) ^ (j + 1) := by
      simp only [r, div_pow, ← pow_mul]
      ring
    simp_rw [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, hterm]
    have hsum_shift :
        π .c2 ^ 2 + ∑ j ∈ Finset.range k, π .c2 ^ 2 * (r ^ 2) ^ (j + 1) =
          π .c2 ^ 2 * ∑ j ∈ Finset.range (k + 1), (r ^ 2) ^ j := by
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, Finset.mul_sum, add_comm]
    rw [hsum_shift, hgeom]
    have h1mr2 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2lt1.ne.symm
    have hr2m1 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2lt1.ne
    rw [show r ^ (2 * k + 2) = (r ^ 2) ^ (k + 1) by rw [← pow_mul, mul_add, mul_one]]
    field_simp
    ring
  have hc2pos : 0 < π .c2 := ladderPR_pos hk1 .c2
  have hpow : r ^ (2 * k + 2) < r ^ (2 * k) := by
    rw [pow_add]
    have hrk : 0 < r ^ (2 * k) := pow_pos hrpos _
    nlinarith
  have hfrac :
      (π .c2 ^ 2 - π .c2 ^ 2 * r ^ (2 * k)) / (1 - r ^ 2) <
        (π .c2 ^ 2 - π .c2 ^ 2 * r ^ (2 * k + 2)) / (1 - r ^ 2) := by
    refine div_lt_div_of_pos_right ?_ (sub_pos.mpr hr2lt1)
    nlinarith [sq_pos_of_pos hc2pos]
  have hfull :
      π .a ^ 2 + π .c1 ^ 2 + (π .c2 ^ 2 - π .c2 ^ 2 * r ^ (2 * k)) / (1 - r ^ 2) <
        π .a ^ 2 + π .c1 ^ 2 + π .c2 ^ 2 +
          ∑ i ∈ Finset.Icc 1 k, (1 - 1 / (k : ℝ)) ^ (2 * i) * (π .c2 ^ 2 / 3 ^ (2 * i)) := by
    have heq :
        π .a ^ 2 + π .c1 ^ 2 + π .c2 ^ 2 +
            ∑ i ∈ Finset.Icc 1 k, (1 - 1 / (k : ℝ)) ^ (2 * i) * (π .c2 ^ 2 / 3 ^ (2 * i)) =
          π .a ^ 2 + π .c1 ^ 2 + (π .c2 ^ 2 - π .c2 ^ 2 * r ^ (2 * k + 2)) / (1 - r ^ 2) := by
      linarith [hlhs_eq]
    linarith
  exact ⟨hfull, hfull.ne'⟩

/-- **Section 2.2.5 (`ATaleOfLimitsPageRank.tex:912`)**: summing only `n = 1 .. i - 1` omits
the `n = i` direct-jump term `(1 / k) / (3 + k) > 0`, making the literal equality false for
every `k ≥ 1` and every ladder vertex `i : Fin k` (with 1-based index `i.1 + 1`). -/
theorem erratum_pi_b_eq_line_912 {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    let π := ladderPR k hk
    let m := i.1 + 1
    let rhs :=
      (1 / 3 : ℝ) ^ m * π .c2 * (1 - 1 / (k : ℝ)) ^ m +
        ∑ n ∈ Finset.Icc 1 (m - 1),
          ((1 / 3 : ℝ) ^ (m - n) * (1 - 1 / (k : ℝ)) ^ (m - n) * (1 / (k : ℝ))) /
            (3 + (k : ℝ))
    rhs < π (.b i) ∧ rhs ≠ π (.b i) := by
  intro π m rhs
  have hbeq := ladder_stationary_b_eq (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk) i
  dsimp only at hbeq
  rw [← ladderPR_def k hk, one_sub_alphaSubOne k, alphaSubOne_apply] at hbeq
  have hIcc : Finset.Icc 1 i.1 =
      (Finset.range i.1).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx1, hxi⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨j, hji, rfl⟩
      omega
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 (m - 1),
        ((1 / 3 : ℝ) ^ (m - n) * (1 - 1 / (k : ℝ)) ^ (m - n) * (1 / (k : ℝ))) /
          (3 + (k : ℝ))) =
        ((1 / (k : ℝ)) / ((k : ℝ) + 3)) *
          ∑ t ∈ Finset.Icc 1 i.1, ((1 - 1 / (k : ℝ)) / 3) ^ t := by
    rw [show m - 1 = i.1 by omega, hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    have hreflect :
        ∑ j ∈ Finset.range i.1,
            ((1 / 3 : ℝ) ^ (m - (j + 1)) * (1 - 1 / (k : ℝ)) ^ (m - (j + 1)) *
              (1 / (k : ℝ))) / (3 + (k : ℝ)) =
          ∑ j ∈ Finset.range i.1,
            ((1 / (k : ℝ)) / ((k : ℝ) + 3)) * ((1 - 1 / (k : ℝ)) / 3) ^ (j + 1) := by
      rw [← Finset.sum_range_reflect (fun x ↦
        ((1 / 3 : ℝ) ^ (m - (x + 1)) * (1 - 1 / (k : ℝ)) ^ (m - (x + 1)) *
          (1 / (k : ℝ))) / (3 + (k : ℝ))) i.1]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j < i.1 := Finset.mem_range.mp hj
      have hexp : m - (i.1 - 1 - j + 1) = j + 1 := by omega
      rw [hexp]
      simp only [div_pow, one_pow, add_comm (3 : ℝ) (k : ℝ)]
      ring
    rw [hreflect, ← Finset.mul_sum, Finset.sum_map]
    rfl
  have hrange :
      ∑ t ∈ Finset.range (i.1 + 1), ((1 - 1 / (k : ℝ)) / 3) ^ t =
        1 + ∑ t ∈ Finset.Icc 1 i.1, ((1 - 1 / (k : ℝ)) / 3) ^ t := by
    rw [Finset.sum_range_succ', pow_zero, add_comm, hIcc, Finset.sum_map]
    rfl
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmiss : 0 < (1 / (k : ℝ)) / ((k : ℝ) + 3) := by positivity
  have hpi : π (.b i) = rhs + (1 / (k : ℝ)) / ((k : ℝ) + 3) := by
    dsimp only [rhs, π]
    rw [hsum_eq, hbeq, hrange]
    simp only [m, div_pow, one_pow]
    ring
  have hlt : rhs < π (.b i) := by linarith
  exact ⟨hlt, hlt.ne⟩

/-- **Section 2.2.5 (`ATaleOfLimitsPageRank.tex:922`)**: omitting the factor `2` in the
cross term when squaring the upper bound on `π_{B_i}` breaks the literal inequality at `k = 6`,
`i = ⟨0, _⟩` (`B_1`). -/
theorem erratum_pi_b_sq_line_922 :
    let π := ladderPR 6 (by decide)
    let r := (1 / 3 : ℝ) * (1 - 1 / (6 : ℝ))
    let B : ℝ := (3 / (6 : ℝ)) / (2 * (3 + 6))
    r ^ 2 * π .c2 ^ 2 + r * π .c2 * B + B ^ 2 < π (.b ⟨0, by decide⟩) ^ 2 := by
  intro π r B
  have hc2_gt := ladder_stationary_c2_gt (k := 6) (by decide)
  have hc2_sixth : 1 / 6 < π .c2 := by
    have hnum : (1 : ℝ) / 6 <
        (1 - ((6 : ℝ) / 3 ^ 6 + 3 / (2 * ((6 : ℝ) + 3)))) /
          (2 + (1 / 6 + 5 / (6 * (6 : ℝ))) * (3 / alphaSubOne 6)) := by
      rw [alphaSubOne_apply]
      norm_num
    exact lt_trans hnum hc2_gt
  have hb0 := ladder_stationary_eq_b_zero (k := 6) (by decide)
    (alphaSubOne_nonneg (k := 6) (by decide)) (alphaSubOne_lt_one (k := 6) (by decide))
  dsimp only at hb0
  rw [← ladderPR_def 6 (by decide), one_sub_alphaSubOne 6, alphaSubOne_apply] at hb0
  have hb_eq : π (.b ⟨0, by decide⟩) = r * π .c2 + 1 / 54 := by
    dsimp only [π, r]
    linarith [hb0]
  have hB_eq : B = 1 / 36 := by
    dsimp only [B]
    norm_num
  have hr_eq : r = 5 / 18 := by
    dsimp only [r]
    norm_num
  rw [hb_eq, hB_eq, hr_eq]
  nlinarith [hc2_sixth]

/-- **Section 2.2.5 (`ATaleOfLimitsPageRank.tex:961`)**: omitting the square on the left-hand
side of `‖π_{α=1} - π_{α=1-1/k}‖₂ = ∑ ... ^ 2` fails already at `k = 1`, where the
left-hand norm equals `√(3 / 4)` while the right-hand sum of squares equals `3 / 4`. -/
theorem erratum_l2_norm_sq_line_961 :
    let π₁ :=
      pageRankVector (ladderDigraph 1) 1 (isUnichain_pageRankMatrix_ladderDigraph_one le_rfl)
    let π₀ := ladderPR 1 le_rfl
    ‖WithLp.toLp 2 (π₁ - π₀)‖ ≠ ∑ v : LadderVertex 1, (π₁ v - π₀ v) ^ 2 := by
  intro π₁ π₀
  have h0 : ∀ v : LadderVertex 1, π₀ v = 1 / 4 := by
    intro v
    have halpha : alphaSubOne 1 = 0 := by rw [alphaSubOne_apply]; norm_num
    have hvec : π₀ = fun _ : LadderVertex 1 ↦ 1 / (Fintype.card (LadderVertex 1) : ℝ) := by
      have hpr : IsPageRankVector (ladderDigraph 1) 0 π₀ := by
        rw [← halpha]
        exact isPageRankVector_ladderPR le_rfl
      have heq := eq_pageRankVector_of_isPageRankVector
        (isUnichain_pageRankMatrix_transpose_of_lt_one (ladderDigraph 1) le_rfl zero_lt_one) hpr
      rw [heq, fact_alpha_zero_pageRankVector (ladderDigraph 1)]
    rw [hvec, card_ladderVertex]
    norm_num
  have hrhs : ∑ v : LadderVertex 1, (π₁ v - π₀ v) ^ 2 = 3 / 4 := by
    rw [sum_ladderVertex, Fin.sum_univ_one]
    simp only [π₁, pageRankVector_ladderDigraph_one le_rfl, Pi.single_apply, reduceCtorEq,
      ↓reduceIte, h0]
    norm_num
  have hlhs_sq : ‖WithLp.toLp 2 (π₁ - π₀)‖ ^ 2 = 3 / 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hrhs
  have hlhs : ‖WithLp.toLp 2 (π₁ - π₀)‖ = Real.sqrt (3 / 4) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hlhs_sq]
  intro heq
  rw [hlhs, hrhs] at heq
  have hsq : Real.sqrt (3 / 4) ^ 2 = (3 / 4 : ℝ) ^ 2 := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end SectionTwoErrata

section SectionThreeErrata

/-- **Section 3 (`ATaleOfLimitsPageRank.tex:1073`)**: the concluding display writes
`‖π_{α₁} - π_{α₂}‖₁ → 1` after stating that the `ℓ₁` maximum is `2`. Both `ladderDigraph` and
`genLadderDigraph` (`1 ≤ m`) converge to `2 ≠ 1`, so neither converges to `1`. -/
theorem erratum_l1_limit_line_1073 :
    ¬ Tendsto
        (fun k : ℕ ↦
          ‖WithLp.toLp 1
            (pageRankVector (ladderDigraph (k + 1)) 1
              (isUnichain_pageRankMatrix_ladderDigraph_one (Nat.succ_pos k)) -
              ladderPR (k + 1) (Nat.succ_pos k))‖)
        atTop (𝓝 1) ∧
      ∀ {m : ℕ} (hm : 1 ≤ m), ¬ Tendsto
        (fun k : ℕ ↦
          ‖WithLp.toLp 1
            (pageRankVector (genLadderDigraph m (k + 1)) 1
                (isUnichain_pageRankMatrix_genLadderDigraph_one hm (Nat.succ_pos k)) -
              pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
                (isUnichain_pageRankMatrix_transpose_of_lt_one _
                  (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
                    (Nat.cast_nonneg _)))
                  (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))))‖)
        atTop (𝓝 1) := by
  refine ⟨fun h1 ↦ ?_, fun hm h1 ↦ ?_⟩
  · have h := tendsto_nhds_unique tendsto_ladder_diff_l1_norm h1
    norm_num at h
  · have h := tendsto_nhds_unique (tendsto_genLadder_diff_l1_norm hm) h1
    norm_num at h

end SectionThreeErrata

end Papers.arxiv_2104_07727
