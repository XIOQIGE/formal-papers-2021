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

/-!
# Asymptotic Analysis of $\Gamma(k)$, Theorem 2.1 ($\sqrt{67/50}$), and Section 3 Limits

This module formalizes Sections 2.2.2–2.2.5, Theorem 2.1, and the Section 3
$\ell_1$ / $\ell_\infty$ extremal limits on the ladder digraph family $\Gamma(k)$ of Farnan and
Kenter, *A Tale of Two Limits: An Extremal Pagerank Problem* (`arXiv:2104.07727`, 2021), for
$\alpha_1 = 1$ and $\alpha_2 = 1 - 1 / k$.

## Main declarations

- `Papers.arxiv_2104_07727.alphaSubOne`: the jumping parameter $\alpha = 1 - 1 / k$, with basic
  positivity and boundary lemmas `alphaSubOne_nonneg`, `alphaSubOne_lt_one`, and
  `alphaSubOne_pos`.
- `Papers.arxiv_2104_07727.ladderPR`: the stationary PageRank vector on `ladderDigraph k` at
  $\alpha = 1 - 1 / k$, together with `isPageRankVector_ladderPR`, `ladderPR_pos`,
  `ladderPR_le_one`, `ladderPR_sum_eq_one`, and `ladderPR_c1_eq_c2`.
- `Papers.arxiv_2104_07727.ladder_stationary_b_eq`,
  `Papers.arxiv_2104_07727.ladder_stationary_a_eq_alphaSubOne`,
  `Papers.arxiv_2104_07727.ladder_stationary_a_lt_sharp`,
  `Papers.arxiv_2104_07727.ladder_stationary_a_lt`,
  `Papers.arxiv_2104_07727.ladder_stationary_a_lt_paper`,
  `Papers.arxiv_2104_07727.tendsto_ladder_stationary_a`,
  `Papers.arxiv_2104_07727.ladder_stationary_a_tendsto_eps`: Section 2.2.2 exact recurrence
  solution and proof that $\pi_A \to 0$.
- `Papers.arxiv_2104_07727.ladder_stationary_b_gt`,
  `Papers.arxiv_2104_07727.ladder_stationary_b_sum_gt`,
  `Papers.arxiv_2104_07727.ladder_c1_add_geom_lt_one`,
  `Papers.arxiv_2104_07727.ladder_stationary_b_sum_lt`,
  `Papers.arxiv_2104_07727.ladder_stationary_c2_lt`,
  `Papers.arxiv_2104_07727.ladder_stationary_c2_gt`,
  `Papers.arxiv_2104_07727.tendsto_ladder_stationary_c2`,
  `Papers.arxiv_2104_07727.tendsto_ladder_stationary_c1`: Sections 2.2.3–2.2.4 upper and lower
  bounds showing $\pi_{C_1} = \pi_{C_2} \to 2 / 5$.
- `Papers.arxiv_2104_07727.ladder_stationary_b_lt`,
  `Papers.arxiv_2104_07727.ladder_stationary_b_sq_lt`,
  `Papers.arxiv_2104_07727.ladder_l2_norm_sq_gt`,
  `Papers.arxiv_2104_07727.ladder_l2_norm_sq_lt`,
  `Papers.arxiv_2104_07727.tendsto_ladder_l2_norm_sq`,
  `Papers.arxiv_2104_07727.tendsto_ladder_diff_l2_norm_sq`,
  `Papers.arxiv_2104_07727.tendsto_ladder_diff_l2_norm`,
  `Papers.arxiv_2104_07727.ladder_diff_l2_norm_tendsto_eps`,
  `Papers.arxiv_2104_07727.theorem_mainresult`: Section 2.2.5 proof that
  $\|\pi_{\alpha=1-1/k}\|_2^2 \to 17 / 50$ and Theorem 2.1, attaining
  $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_2 \ge \sqrt{67 / 50} - \delta$ on a finite digraph.
- `Papers.arxiv_2104_07727.ladder_diff_l1_norm_eq`,
  `Papers.arxiv_2104_07727.tendsto_ladder_diff_l1_norm`,
  `Papers.arxiv_2104_07727.ladder_diff_l1_supremum`,
  `Papers.arxiv_2104_07727.ladder_diff_linf_norm_eq`,
  `Papers.arxiv_2104_07727.tendsto_ladder_diff_linf_norm`,
  `Papers.arxiv_2104_07727.ladder_diff_linf_supremum`: Section 3 extremal $\ell_1$ and
  $\ell_\infty$ attainment on $\Gamma(k)$.

## Source correspondence

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`):
  - Section 2.2.2 (lines 486–564, Eq. (2.1)): `ladder_stationary_b_eq`,
    `ladder_stationary_a_eq_alphaSubOne`, `ladder_stationary_a_lt_sharp`,
    `ladder_stationary_a_lt`, `ladder_stationary_a_lt_paper`, `tendsto_ladder_stationary_a`,
    `ladder_stationary_a_tendsto_eps`.
  - Sections 2.2.3–2.2.4 (lines 660–861, Eqs. (2.2)–(2.3)): `ladder_stationary_b_gt`,
    `ladder_stationary_b_sum_gt`, `ladder_c1_add_geom_lt_one`, `ladder_stationary_b_sum_lt`,
    `ladder_stationary_c2_lt`, `ladder_stationary_c2_gt`, `tendsto_ladder_stationary_c2`,
    `tendsto_ladder_stationary_c1`.
  - Section 2.2.5 and Theorem 2.1 (`\label{mainresult}`, lines 319–326 and 865–966):
    `ladder_stationary_b_lt`, `ladder_stationary_b_sq_lt`, `ladder_l2_norm_sq_gt`,
    `ladder_l2_norm_sq_lt`, `tendsto_ladder_l2_norm_sq`, `tendsto_ladder_diff_l2_norm_sq`,
    `tendsto_ladder_diff_l2_norm`, `ladder_diff_l2_norm_tendsto_eps`, `theorem_mainresult`.
  - Section 3 (lines 1069–1073): `ladder_diff_l1_norm_eq`, `tendsto_ladder_diff_l1_norm`,
    `ladder_diff_l1_supremum`, `ladder_diff_linf_norm_eq`, `tendsto_ladder_diff_linf_norm`,
    `ladder_diff_linf_supremum`.

## Formalization Notes

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`):
  - Section 2.2.2, lines 497, 503, and 536: the displayed equations for $\Delta \pi_A$ write
    $((1 - 1/k)/3)^k \pi_{C_2}$ instead of $((1 - 1/k)/3)^{k+1} \pi_{C_2}$ (since the path
    $C_2 \to B_1 \to \dots \to B_k \to A$ has $k + 1$ steps) and sum $k$ terms ($0 \le j \le k-1$)
    instead of $k + 1$ terms ($0 \le j \le k$, omitting the $B_1 \to \dots \to B_k \to A$ term),
    with line 536 also replacing $(1 - 1/k)^{k-i}$ by $(1 - 1/k)^k$. Here
    `ladder_stationary_a_eq_alphaSubOne` states the exact identity, from which
    `ladder_stationary_a_lt_sharp` and `ladder_stationary_a_lt` still follow.
  - Section 2.2.2, line 552 (Eq. (2.1)): writes $(1/3)^k/(1/k) + 3/(2(3+k)) = k/3^k + 3/(2(k+1))$,
    whereas $3/(2(3+k)) < 3/(2(k+1))$; the strict inequality $\pi_A < k/3^k + 3/(2(k+1))$ holds
    (`ladder_stationary_a_lt_paper`).
  - Section 2.2.3, line 694: evaluates $\sum_{i=1}^k ((1-1/k)/3)^i \pi_{C_2}$ as
    $(\pi_{C_2} - \pi_{C_2}((1-1/k)/3)^k)/(1 - (1-1/k)/3)$ (missing the leading factor
    $(1-1/k)/3$ for a sum starting at $i = 1$). The exact lower bound is formalized in
    `ladder_stationary_b_sum_gt`, while the shifted sum bound on line 795 remains valid and is
    formalized in `ladder_c1_add_geom_lt_one`.
  - Section 2.2.4, lines 842 and 850: line 842 substitutes $1/(2k)$ for $3/(2(k+3))$ in the bound
    on $\pi_A$, and line 850 solves $1 < (5/2)\pi_{C_2} + d$ as $\pi_{C_2} > 2/5 - d$ instead of
    $\pi_{C_2} > 2/5 - (2/5)d$. Here `ladder_stationary_c2_gt` proves the corrected lower bound.
  - Section 2.2.5, lines 885 and 887: line 885 omits the squares on the summands in
    $\sum_{i=1}^k ((1-1/k)/3)^i \pi_{C_2}$, and line 887 writes `$=$` for a geometric sum missing
    the $i = k$ term $\pi_{C_2}^2 ((1-1/k)/3)^{2k}$; the overall strict lower bound
    (`ladder_l2_norm_sq_gt`) still holds for all $1 \le k$.
  - Section 2.2.5, lines 912 and 922: line 912 sums $n = 1 \dots i - 1$ instead of including the
    direct-jump term $n = i$ (`ladder_stationary_b_eq` restores all $i + 1$ terms, and
    `ladder_stationary_b_lt` gives the resulting bound), and line 922 drops the factor of $2$
    in the cross term when squaring (though line 926, `ladder_stationary_b_sq_lt`, holds because
    $2((1-1/k)/3)^i \pi_{C_2} \le 2/3 < 1$).
  - Section 3, line 1073: concludes $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_1 \to 1$ after stating
    the $\ell_1$ maximum is $2$; the actual limit is $2$ (`tendsto_ladder_diff_l1_norm`,
    `ladder_diff_l1_supremum`).
-/

public section

namespace Papers.arxiv_2104_07727

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal Topology

section AlphaSubOneAndLadderPR

/-- Jumping parameter $\alpha = 1 - 1 / k$ used in the asymptotic family $\Gamma(k)$. -/
@[expose] noncomputable def alphaSubOne (k : ℕ) : ℝ :=
  1 - 1 / (k : ℝ)

/-- Definitional unfolding of `alphaSubOne`. -/
lemma alphaSubOne_def : alphaSubOne = fun k : ℕ ↦ 1 - 1 / (k : ℝ) :=
  rfl

/-- Evaluation of `alphaSubOne` at `k`. -/
@[simp]
theorem alphaSubOne_apply (k : ℕ) : alphaSubOne k = 1 - 1 / (k : ℝ) :=
  rfl

/-- For `1 ≤ k`, `0 ≤ alphaSubOne k`. -/
theorem alphaSubOne_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ alphaSubOne k := by
  rw [alphaSubOne_apply, sub_nonneg]
  exact div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg k)

/-- For `1 ≤ k`, `alphaSubOne k < 1`. -/
theorem alphaSubOne_lt_one {k : ℕ} (hk : 1 ≤ k) : alphaSubOne k < 1 := by
  rw [alphaSubOne_apply, sub_lt_self_iff]
  exact div_pos zero_lt_one (Nat.cast_pos.mpr hk)

/-- For `2 ≤ k`, `0 < alphaSubOne k`. -/
theorem alphaSubOne_pos {k : ℕ} (hk : 2 ≤ k) : 0 < alphaSubOne k := by
  rw [alphaSubOne_apply, sub_pos, div_lt_one (Nat.cast_pos.mpr (by omega))]
  exact_mod_cast (show 1 < k by omega)

/-- Identity `1 - alphaSubOne k = 1 / (k : ℝ)`. -/
theorem one_sub_alphaSubOne (k : ℕ) : 1 - alphaSubOne k = 1 / (k : ℝ) := by
  rw [alphaSubOne_apply]
  ring

private lemma tendsto_alphaSubOne :
    Tendsto (fun k : ℕ ↦ alphaSubOne (k + 1)) atTop (𝓝 1) := by
  simp only [alphaSubOne_apply]
  have hzero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub hzero

/-- Stationary PageRank vector of `ladderDigraph k` at jumping parameter `alphaSubOne k`
for `1 ≤ k`. -/
@[expose] noncomputable def ladderPR (k : ℕ) (hk : 1 ≤ k) : LadderVertex k → ℝ :=
  pageRankVector (ladderDigraph k) (alphaSubOne k)
    (isUnichain_pageRankMatrix_transpose_of_lt_one _ (alphaSubOne_nonneg hk)
      (alphaSubOne_lt_one hk))

/-- Definitional unfolding of `ladderPR`. -/
lemma ladderPR_def (k : ℕ) (hk : 1 ≤ k) :
    ladderPR k hk =
      pageRankVector (ladderDigraph k) (alphaSubOne k)
        (isUnichain_pageRankMatrix_transpose_of_lt_one _ (alphaSubOne_nonneg hk)
          (alphaSubOne_lt_one hk)) :=
  rfl

/-- `ladderPR k hk` is a stationary PageRank vector for `(ladderDigraph k, alphaSubOne k)`. -/
theorem isPageRankVector_ladderPR {k : ℕ} (hk : 1 ≤ k) :
    IsPageRankVector (ladderDigraph k) (alphaSubOne k) (ladderPR k hk) := by
  rw [ladderPR_def]
  exact isPageRankVector_pageRankVector _ _ _

/-- Every entry of `ladderPR k hk` is strictly positive. -/
theorem ladderPR_pos {k : ℕ} (hk : 1 ≤ k) (v : LadderVertex k) :
    0 < ladderPR k hk v := by
  rw [ladderPR_def]
  exact ladder_stationary_pos (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk) v

/-- Every entry of `ladderPR k hk` is at most `1`. -/
theorem ladderPR_le_one {k : ℕ} (hk : 1 ≤ k) (v : LadderVertex k) :
    ladderPR k hk v ≤ 1 :=
  (isPageRankVector_ladderPR hk).1.le_one v

/-- Normalization of `ladderPR k hk`: `π .c1 + π .c2 + (∑ i : Fin k, π (.b i)) + π .a = 1`. -/
theorem ladderPR_sum_eq_one {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .c1 + ladderPR k hk .c2 +
        (∑ i : Fin k, ladderPR k hk (.b i)) + ladderPR k hk .a = 1 := by
  rw [ladderPR_def]
  exact ladder_stationary_sum_eq_one (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk)

/-- Symmetry between `.c1` and `.c2` in `ladderPR k hk`: `π .c1 = π .c2`. -/
theorem ladderPR_c1_eq_c2 {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .c1 = ladderPR k hk .c2 := by
  rw [ladderPR_def]
  exact ladder_stationary_c1_eq_c2 hk (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk)

end AlphaSubOneAndLadderPR

section PiALimit

/-- Exact closed-form solution to the stationary recurrence along the ladder vertices `.b i`
for `0 ≤ α < 1`. -/
theorem ladder_stationary_b_eq {k : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (i : Fin k) :
    let π := pageRankVector (ladderDigraph k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π (.b i) = (α / 3) ^ (i.1 + 1) * π .c2 +
      ((1 - α) / ((k : ℝ) + 3)) * ∑ j ∈ Finset.range (i.1 + 1), (α / 3) ^ j := by
  intro π
  suffices h : ∀ (n : ℕ) (hn : n < k),
      π (.b ⟨n, hn⟩) = (α / 3) ^ (n + 1) * π .c2 +
        ((1 - α) / ((k : ℝ) + 3)) * ∑ j ∈ Finset.range (n + 1), (α / 3) ^ j by
    simpa using h i.1 i.2
  intro n
  induction n with
  | zero =>
    intro hn
    have hb0 := ladder_stationary_eq_b_zero hn hα₀ hα₁
    dsimp only at hb0
    change π (.b ⟨0, hn⟩) = _ at hb0
    rw [hb0, Finset.sum_range_one]
    ring
  | succ n ih =>
    intro hn
    have hbs := ladder_stationary_eq_b_succ hn hα₀ hα₁
    dsimp only at hbs
    change π (.b ⟨n + 1, hn⟩) =
      (1 - α) / ((k : ℝ) + 3) + α * π (.b ⟨n, Nat.lt_of_succ_lt hn⟩) / 3 at hbs
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), (α / 3) ^ j =
        (α / 3) * (∑ j ∈ Finset.range (n + 1), (α / 3) ^ j) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp only [pow_succ']
    rw [hbs, ih (Nat.lt_of_succ_lt hn), hsum]
    ring

/-- Exact stationary equation for `(1 / (k : ℝ)) * ladderPR k hk .a` at $\alpha = 1 - 1 / k$. -/
theorem ladder_stationary_a_eq_alphaSubOne {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ladderPR k hk .a =
      (alphaSubOne k / 3) ^ (k + 1) * ladderPR k hk .c2 +
        ((1 / (k : ℝ)) / ((k : ℝ) + 3)) *
          ∑ j ∈ Finset.range (k + 1), (alphaSubOne k / 3) ^ j := by
  let α := alphaSubOne k
  have hα₀ : 0 ≤ α := alphaSubOne_nonneg hk
  have hα₁ : α < 1 := alphaSubOne_lt_one hk
  have ha := ladder_stationary_eq_a hk hα₀ hα₁
  have hb := ladder_stationary_b_eq hα₀ hα₁ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  dsimp only at ha hb
  have hksub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hksub] at hb
  have hdiff : (1 - α) * ladderPR k hk .a =
      (1 - α) / ((k : ℝ) + 3) +
        (α / 3) * ladderPR k hk (.b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) := by
    rw [ladderPR_def]
    linarith [ha]
  dsimp only [α] at hb hdiff
  rw [← ladderPR_def k hk] at hb
  rw [hb, one_sub_alphaSubOne k] at hdiff
  have hsum : ∑ j ∈ Finset.range (k + 1), (alphaSubOne k / 3) ^ j =
      (alphaSubOne k / 3) * (∑ j ∈ Finset.range k, (alphaSubOne k / 3) ^ j) + 1 := by
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    simp only [pow_succ']
  rw [hsum, pow_succ']
  linear_combination hdiff

private lemma sum_range_pow_lt_three_halves {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 3) (m : ℕ) :
    ∑ j ∈ Finset.range m, r ^ j < 3 / 2 := by
  have hle : ∑ j ∈ Finset.range m, r ^ j ≤ ∑ j ∈ Finset.range m, (1 / 3 : ℝ) ^ j :=
    Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr₀ hr₁ j
  have hgeom : ∑ j ∈ Finset.range m, (1 / 3 : ℝ) ^ j =
      ((1 / 3 : ℝ) ^ m - 1) / ((1 / 3 : ℝ) - 1) :=
    geom_sum_eq (by norm_num) m
  have hval : ((1 / 3 : ℝ) ^ m - 1) / ((1 / 3 : ℝ) - 1) =
      (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ m) := by
    ring
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
  linarith

/-- Sharp finite-$k$ upper bound on `ladderPR k hk .a`. -/
theorem ladder_stationary_a_lt_sharp {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .a <
      (k : ℝ) * (alphaSubOne k / 3) ^ (k + 1) * ladderPR k hk .c2 +
        3 / (2 * ((k : ℝ) + 3)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  have hr₀ : 0 ≤ alphaSubOne k / 3 := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : alphaSubOne k / 3 ≤ 1 / 3 :=
    div_le_div_of_nonneg_right (alphaSubOne_lt_one hk).le (by norm_num)
  have hsum : ∑ j ∈ Finset.range (k + 1), (alphaSubOne k / 3) ^ j < 3 / 2 :=
    sum_range_pow_lt_three_halves hr₀ hr₁ (k + 1)
  have heq := congrArg ((k : ℝ) * ·) (ladder_stationary_a_eq_alphaSubOne hk)
  have hmain : ladderPR k hk .a =
      (k : ℝ) * (alphaSubOne k / 3) ^ (k + 1) * ladderPR k hk .c2 +
        (1 / ((k : ℝ) + 3)) *
          ∑ j ∈ Finset.range (k + 1), (alphaSubOne k / 3) ^ j := by
    calc
      ladderPR k hk .a = (k : ℝ) * ((1 / (k : ℝ)) * ladderPR k hk .a) := by
        field_simp
      _ = (k : ℝ) * ((alphaSubOne k / 3) ^ (k + 1) * ladderPR k hk .c2 +
          ((1 / (k : ℝ)) / ((k : ℝ) + 3)) *
            ∑ j ∈ Finset.range (k + 1), (alphaSubOne k / 3) ^ j) := heq
      _ = (k : ℝ) * (alphaSubOne k / 3) ^ (k + 1) * ladderPR k hk .c2 +
          (1 / ((k : ℝ) + 3)) *
            ∑ j ∈ Finset.range (k + 1), (alphaSubOne k / 3) ^ j := by
        field_simp
  have hk3 : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
  have hlt : (1 / ((k : ℝ) + 3)) * ∑ j ∈ Finset.range (k + 1), (alphaSubOne k / 3) ^ j <
      3 / (2 * ((k : ℝ) + 3)) := by
    calc
      (1 / ((k : ℝ) + 3)) * ∑ j ∈ Finset.range (k + 1), (alphaSubOne k / 3) ^ j
          < (1 / ((k : ℝ) + 3)) * (3 / 2) := mul_lt_mul_of_pos_left hsum hk3
      _ = 3 / (2 * ((k : ℝ) + 3)) := by
        have hk3ne : (k : ℝ) + 3 ≠ 0 := by positivity
        field_simp
  linarith

/-- Simplified upper bound on `ladderPR k hk .a`: `π .a < k / 3 ^ k + 3 / (2 * (k + 3))`. -/
theorem ladder_stationary_a_lt {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .a < (k : ℝ) / 3 ^ k + 3 / (2 * ((k : ℝ) + 3)) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hr₀ : 0 ≤ alphaSubOne k / 3 := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : alphaSubOne k / 3 ≤ 1 / 3 :=
    div_le_div_of_nonneg_right (alphaSubOne_lt_one hk).le (by norm_num)
  have hpow : (alphaSubOne k / 3) ^ (k + 1) ≤ (1 / 3 : ℝ) ^ k := by
    calc
      (alphaSubOne k / 3) ^ (k + 1) ≤ (1 / 3 : ℝ) ^ (k + 1) :=
        pow_le_pow_left₀ hr₀ hr₁ (k + 1)
      _ = (1 / 3 : ℝ) ^ k * (1 / 3) := pow_succ (1 / 3 : ℝ) k
      _ ≤ (1 / 3 : ℝ) ^ k * 1 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (1 / 3 : ℝ) ^ k := mul_one _
  have hc2_0 : 0 ≤ ladderPR k hk .c2 := (ladderPR_pos hk .c2).le
  have hc2_1 : ladderPR k hk .c2 ≤ 1 := ladderPR_le_one hk .c2
  have hterm : (k : ℝ) * (alphaSubOne k / 3) ^ (k + 1) * ladderPR k hk .c2 ≤
      (k : ℝ) / 3 ^ k := by
    calc
      (k : ℝ) * (alphaSubOne k / 3) ^ (k + 1) * ladderPR k hk .c2
          ≤ (k : ℝ) * (1 / 3 : ℝ) ^ k * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hk0) hc2_1 hc2_0 (by positivity)
      _ = (k : ℝ) / 3 ^ k := by rw [mul_one, one_div, inv_pow, div_eq_mul_inv]
  linarith [ladder_stationary_a_lt_sharp hk]

/-- Equation (2.1) bound (strict inequality): `π .a < k / 3 ^ k + 3 / (2 * (k + 1))`. -/
theorem ladder_stationary_a_lt_paper {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .a < (k : ℝ) / 3 ^ k + 3 / (2 * ((k : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hden : 2 * ((k : ℝ) + 1) < 2 * ((k : ℝ) + 3) := by linarith
  have hfrac : 3 / (2 * ((k : ℝ) + 3)) < 3 / (2 * ((k : ℝ) + 1)) :=
    div_lt_div_of_pos_left (by norm_num) hkpos hden
  linarith [ladder_stationary_a_lt hk]

private lemma nat_sq_le_three_pow (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> norm_num
    · have h1 : (n + 1) ^ 2 ≤ 3 * n ^ 2 := by nlinarith
      calc
        (n + 1) ^ 2 ≤ 3 * n ^ 2 := h1
        _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (n + 1) := by rw [pow_succ']

private lemma tendsto_nat_div_three_pow :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1)) atTop (𝓝 0) := by
  have hlow : ∀ k : ℕ, (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1) := fun k ↦ by positivity
  have hup : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hsq : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ (3 : ℝ) ^ (k + 1) := by
      exact_mod_cast nat_sq_le_three_pow (k + 1)
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc
      ((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1)
          ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hkpos.le (by positivity) hsq
      _ = 1 / ((k : ℝ) + 1) := by
        push_cast
        field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat hlow hup

private lemma tendsto_three_div_two_mul_add_four :
    Tendsto (fun k : ℕ ↦ 3 / (2 * (((k + 1 : ℕ) : ℝ) + 3))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 4))) atTop (𝓝 0) := by
    refine ((tendsto_add_atTop_iff_nat 3).mpr tendsto_one_div_add_atTop_nhds_zero_nat).congr
      fun k ↦ ?_
    push_cast
    ring
  have h2 : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) * (1 / ((k : ℝ) + 4))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul h1
  refine h2.congr fun k ↦ ?_
  push_cast
  field_simp
  ring

/-- As $k \to \infty$, $\pi_A \to 0$ on $\Gamma(k)$ at $\alpha = 1 - 1 / k$. -/
theorem tendsto_ladder_stationary_a :
    Tendsto (fun k : ℕ ↦ ladderPR (k + 1) (Nat.succ_pos k) .a) atTop (𝓝 0) := by
  have hlow : ∀ k : ℕ, (0 : ℝ) ≤ ladderPR (k + 1) (Nat.succ_pos k) .a :=
    fun k ↦ (ladderPR_pos (Nat.succ_pos k) .a).le
  have hup : ∀ k : ℕ, ladderPR (k + 1) (Nat.succ_pos k) .a ≤
      ((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1) + 3 / (2 * (((k + 1 : ℕ) : ℝ) + 3)) :=
    fun k ↦ (ladder_stationary_a_lt (Nat.succ_pos k)).le
  have hlim : Tendsto
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1) + 3 / (2 * (((k + 1 : ℕ) : ℝ) + 3)))
      atTop (𝓝 0) := by
    simpa using tendsto_nat_div_three_pow.add tendsto_three_div_two_mul_add_four
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup

/-- Unshifted $\varepsilon$-$K$ form of $\pi_A \to 0$ on $\Gamma(k)$. -/
theorem ladder_stationary_a_tendsto_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (k : ℕ) (hk : 1 ≤ k), K ≤ k → ladderPR k hk .a < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_ladder_stationary_a ε hε
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), fun k hk hKk ↦ ?_⟩
  cases k with
  | zero => exact absurd hk (by omega)
  | succ m =>
    have hm : N ≤ m := by omega
    have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (ladderPR_pos (Nat.succ_pos m) .a)] at hlt
    exact hlt

end PiALimit

section PiCLimit

/-- Equation (2.2) lower bound on each ladder vertex:
`(alphaSubOne k / 3) ^ (i.1 + 1) * ladderPR k hk .c2 < ladderPR k hk (.b i)`. -/
theorem ladder_stationary_b_gt {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (alphaSubOne k / 3) ^ (i.1 + 1) * ladderPR k hk .c2 < ladderPR k hk (.b i) := by
  have heq := ladder_stationary_b_eq (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk) i
  dsimp only at heq
  rw [ladderPR_def, heq, one_sub_alphaSubOne k]
  have hcoeff : 0 < (1 / (k : ℝ)) / ((k : ℝ) + 3) := by positivity
  have h0mem : 0 ∈ Finset.range (i.1 + 1) := Finset.mem_range.mpr (Nat.succ_pos i.1)
  have hge1 : 1 ≤ ∑ j ∈ Finset.range (i.1 + 1), (alphaSubOne k / 3) ^ j := by
    calc
      (1 : ℝ) = (alphaSubOne k / 3) ^ 0 := (pow_zero _).symm
      _ ≤ ∑ j ∈ Finset.range (i.1 + 1), (alphaSubOne k / 3) ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg
          (div_nonneg (alphaSubOne_nonneg hk) (by norm_num)) j) h0mem
  have hpos : 0 < ((1 / (k : ℝ)) / ((k : ℝ) + 3)) *
      ∑ j ∈ Finset.range (i.1 + 1), (alphaSubOne k / 3) ^ j :=
    mul_pos hcoeff (lt_of_lt_of_le zero_lt_one hge1)
  linarith

/-- Repaired lower bound on the sum of `.b i` weights in the ladder stationary distribution. -/
theorem ladder_stationary_b_sum_gt {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .c2 * (alphaSubOne k / 3 - (alphaSubOne k / 3) ^ (k + 1)) /
        (1 - alphaSubOne k / 3) <
      ∑ i : Fin k, ladderPR k hk (.b i) := by
  have hsum_lt :
      ∑ i : Fin k, (alphaSubOne k / 3) ^ (i.1 + 1) * ladderPR k hk .c2 <
        ∑ i : Fin k, ladderPR k hk (.b i) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      fun i _ ↦ ladder_stationary_b_gt hk i
  let r : ℝ := alphaSubOne k / 3
  have hr₁ : r < 1 := lt_trans
    (div_lt_div_of_pos_right (alphaSubOne_lt_one hk) (by norm_num)) (by norm_num)
  have hgeom : ∑ j ∈ Finset.range k, r ^ j = (r ^ k - 1) / (r - 1) :=
    geom_sum_eq hr₁.ne k
  have hr_eq :
      ∑ i : Fin k, r ^ (i.1 + 1) * ladderPR k hk .c2 =
        ladderPR k hk .c2 * (r - r ^ (k + 1)) / (1 - r) := by
    calc
      ∑ i : Fin k, r ^ (i.1 + 1) * ladderPR k hk .c2
          = (ladderPR k hk .c2 * r) * ∑ i : Fin k, r ^ i.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
        ring
      _ = (ladderPR k hk .c2 * r) * ∑ j ∈ Finset.range k, r ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ r ^ j)]
      _ = (ladderPR k hk .c2 * r) * ((r ^ k - 1) / (r - 1)) := by rw [hgeom]
      _ = ladderPR k hk .c2 * (r - r ^ (k + 1)) / (1 - r) := by
        have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr₁.ne.symm
        have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr₁.ne
        rw [pow_succ]
        field_simp
        ring
  dsimp only [r] at hr_eq
  exact hr_eq ▸ hsum_lt

/-- Shifted geometric-sum upper bound:
`π .c1 + (π .c2 - π .c2 * (alphaSubOne k / 3) ^ k) / (1 - alphaSubOne k / 3) < 1`. -/
theorem ladder_c1_add_geom_lt_one {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .c1 +
        (ladderPR k hk .c2 - ladderPR k hk .c2 * (alphaSubOne k / 3) ^ k) /
          (1 - alphaSubOne k / 3) <
      1 := by
  let r : ℝ := alphaSubOne k / 3
  have hr₀ : 0 ≤ r := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : r < 1 := lt_trans
    (div_lt_div_of_pos_right (alphaSubOne_lt_one hk) (by norm_num)) (by norm_num)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr₁
  have hpow : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr₀ hr₁.le (Nat.le_succ k)
  have hc2_pos : 0 < ladderPR k hk .c2 := ladderPR_pos hk .c2
  have hsplit :
      (ladderPR k hk .c2 - ladderPR k hk .c2 * r ^ k) / (1 - r) =
        ladderPR k hk .c2 + ladderPR k hk .c2 * (r - r ^ k) / (1 - r) := by
    have h1mr : 1 - r ≠ 0 := h1mr_pos.ne'
    field_simp
    ring
  have hle_b :
      ladderPR k hk .c2 * (r - r ^ k) / (1 - r) ≤
        ladderPR k hk .c2 * (r - r ^ (k + 1)) / (1 - r) := by
    refine div_le_div_of_nonneg_right ?_ h1mr_pos.le
    exact mul_le_mul_of_nonneg_left (by linarith) hc2_pos.le
  have hlt_b :
      ladderPR k hk .c2 * (r - r ^ k) / (1 - r) < ∑ i : Fin k, ladderPR k hk (.b i) :=
    lt_of_le_of_lt hle_b (ladder_stationary_b_sum_gt hk)
  have ha_pos : 0 < ladderPR k hk .a := ladderPR_pos hk .a
  have hsum1 := ladderPR_sum_eq_one hk
  rw [hsplit]
  linarith

/-- Equation (2.3) upper bound on `∑ i : Fin k, ladderPR k hk (.b i)` for `2 ≤ k`. -/
theorem ladder_stationary_b_sum_lt {k : ℕ} (hk : 2 ≤ k) :
    ∑ i : Fin k, ladderPR k (Nat.le_of_succ_le hk) (.b i) <
      (ladderPR k (Nat.le_of_succ_le hk) .c2 / 6 +
          5 * ladderPR k (Nat.le_of_succ_le hk) .c2 / (6 * (k : ℝ))) *
        (3 / alphaSubOne k) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hc2 := ladder_stationary_c2_reduced hk1 (alphaSubOne_nonneg hk1) (alphaSubOne_lt_one hk1)
  dsimp only at hc2
  rw [← ladderPR_def k hk1] at hc2
  have hjump : 0 < (1 - alphaSubOne k) / ((k : ℝ) + 3) := by
    rw [one_sub_alphaSubOne k]
    positivity
  have hlt : alphaSubOne k * (∑ i : Fin k, ladderPR k hk1 (.b i)) / 3 +
      5 * alphaSubOne k * ladderPR k hk1 .c2 / 6 < ladderPR k hk1 .c2 := by
    linarith
  have hαpos : 0 < alphaSubOne k := alphaSubOne_pos hk
  have hkne : (k : ℝ) ≠ 0 := by positivity
  have hsub :
      ladderPR k hk1 .c2 - 5 * alphaSubOne k * ladderPR k hk1 .c2 / 6 =
        ladderPR k hk1 .c2 / 6 + 5 * ladderPR k hk1 .c2 / (6 * (k : ℝ)) := by
    rw [alphaSubOne_apply]
    field_simp
    ring
  have hmul : alphaSubOne k * (∑ i : Fin k, ladderPR k hk1 (.b i)) / 3 <
      ladderPR k hk1 .c2 / 6 + 5 * ladderPR k hk1 .c2 / (6 * (k : ℝ)) := by
    linarith
  have hscale := mul_lt_mul_of_pos_left hmul (show 0 < 3 / alphaSubOne k by positivity)
  have hlhs : (3 / alphaSubOne k) * (alphaSubOne k * (∑ i : Fin k, ladderPR k hk1 (.b i)) / 3) =
      ∑ i : Fin k, ladderPR k hk1 (.b i) := by
    have hαne : alphaSubOne k ≠ 0 := hαpos.ne'
    field_simp
  rw [hlhs, mul_comm] at hscale
  exact hscale

/-- Finite-$k$ upper bound on `ladderPR k hk .c2` for `1 ≤ k`. -/
theorem ladder_stationary_c2_lt {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .c2 <
      (1 - alphaSubOne k / 3) / (2 - alphaSubOne k / 3 - (alphaSubOne k / 3) ^ k) := by
  let r : ℝ := alphaSubOne k / 3
  have hr₀ : 0 ≤ r := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : r < 1 / 3 := div_lt_div_of_pos_right (alphaSubOne_lt_one hk) (by norm_num)
  have h1mr_pos : 0 < 1 - r := by linarith
  have hrk_lt : r ^ k < 1 := pow_lt_one₀ hr₀ (by linarith) (Nat.ne_of_gt hk)
  have hden_pos : 0 < 2 - r - r ^ k := by linarith
  have h795 := ladder_c1_add_geom_lt_one hk
  rw [ladderPR_c1_eq_c2 hk] at h795
  have hfactor :
      ladderPR k hk .c2 + (ladderPR k hk .c2 - ladderPR k hk .c2 * r ^ k) / (1 - r) =
        ladderPR k hk .c2 * ((2 - r - r ^ k) / (1 - r)) := by
    have h1mr : 1 - r ≠ 0 := h1mr_pos.ne'
    field_simp
    ring
  rw [hfactor] at h795
  have hpos_coeff : 0 < (2 - r - r ^ k) / (1 - r) := div_pos hden_pos h1mr_pos
  calc
    ladderPR k hk .c2 = (ladderPR k hk .c2 * ((2 - r - r ^ k) / (1 - r))) /
        ((2 - r - r ^ k) / (1 - r)) := by
      field_simp [hden_pos.ne']
    _ < 1 / ((2 - r - r ^ k) / (1 - r)) := div_lt_div_of_pos_right h795 hpos_coeff
    _ = (1 - r) / (2 - r - r ^ k) := by
      have h1mr : 1 - r ≠ 0 := h1mr_pos.ne'
      field_simp

/-- Finite-$k$ lower bound on `ladderPR k hk .c2` for `2 ≤ k`. -/
theorem ladder_stationary_c2_gt {k : ℕ} (hk : 2 ≤ k) :
    (1 - ((k : ℝ) / 3 ^ k + 3 / (2 * ((k : ℝ) + 3)))) /
        (2 + (1 / 6 + 5 / (6 * (k : ℝ))) * (3 / alphaSubOne k)) <
      ladderPR k (Nat.le_of_succ_le hk) .c2 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsum := ladderPR_sum_eq_one hk1
  rw [ladderPR_c1_eq_c2 hk1] at hsum
  have ha := ladder_stationary_a_lt hk1
  have hb := ladder_stationary_b_sum_lt hk
  have hαpos : 0 < alphaSubOne k := alphaSubOne_pos hk
  have hden_pos : 0 < 2 + (1 / 6 + 5 / (6 * (k : ℝ))) * (3 / alphaSubOne k) := by positivity
  have hlt :
      1 < ladderPR k hk1 .c2 * (2 + (1 / 6 + 5 / (6 * (k : ℝ))) * (3 / alphaSubOne k)) +
        ((k : ℝ) / 3 ^ k + 3 / (2 * ((k : ℝ) + 3))) := by
    have hb' :
        (ladderPR k hk1 .c2 / 6 + 5 * ladderPR k hk1 .c2 / (6 * (k : ℝ))) * (3 / alphaSubOne k) =
          ladderPR k hk1 .c2 * ((1 / 6 + 5 / (6 * (k : ℝ))) * (3 / alphaSubOne k)) := by
      ring
    linarith
  exact (div_lt_iff₀ hden_pos).mpr (by linarith)

private lemma tendsto_alphaSubOne_div_three_pow :
    Tendsto (fun k : ℕ ↦ (alphaSubOne (k + 1) / 3) ^ (k + 1)) atTop (𝓝 0) := by
  have hlow : ∀ k : ℕ, (0 : ℝ) ≤ (alphaSubOne (k + 1) / 3) ^ (k + 1) := fun k ↦
    pow_nonneg (div_nonneg (alphaSubOne_nonneg (Nat.succ_pos k)) (by norm_num)) _
  have hup : ∀ k : ℕ, (alphaSubOne (k + 1) / 3) ^ (k + 1) ≤ (1 / 3 : ℝ) ^ (k + 1) := fun k ↦
    pow_le_pow_left₀ (div_nonneg (alphaSubOne_nonneg (Nat.succ_pos k)) (by norm_num))
      (div_le_div_of_nonneg_right (alphaSubOne_lt_one (Nat.succ_pos k)).le (by norm_num)) _
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have h0 :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    simpa using (tendsto_add_atTop_iff_nat 1).mpr h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup

/-- As $k \to \infty$, $\pi_{C_2} \to 2 / 5$ on $\Gamma(k)$ at $\alpha = 1 - 1 / k$. -/
theorem tendsto_ladder_stationary_c2 :
    Tendsto (fun k : ℕ ↦ ladderPR (k + 1) (Nat.succ_pos k) .c2) atTop (𝓝 (2 / 5)) := by
  have hr : Tendsto (fun k : ℕ ↦ alphaSubOne (k + 1) / 3) atTop (𝓝 (1 / 3)) :=
    tendsto_alphaSubOne.div_const 3
  have hup_lim :
      Tendsto (fun k : ℕ ↦
        (1 - alphaSubOne (k + 1) / 3) /
          (2 - alphaSubOne (k + 1) / 3 - (alphaSubOne (k + 1) / 3) ^ (k + 1)))
        atTop (𝓝 (2 / 5)) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).div
      (((tendsto_const_nhds (x := (2 : ℝ))).sub hr).sub tendsto_alphaSubOne_div_three_pow)
      (by norm_num)
    convert hlim using 1
    norm_num
  have hlow_lim :
      Tendsto (fun k : ℕ ↦
        (1 - (((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1) + 3 / (2 * (((k + 1 : ℕ) : ℝ) + 3)))) /
          (2 + (1 / 6 + 5 / (6 * ((k + 1 : ℕ) : ℝ))) * (3 / alphaSubOne (k + 1))))
        atTop (𝓝 (2 / 5)) := by
    have h1k : Tendsto (fun k : ℕ ↦ 5 / (6 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h :=
        (tendsto_const_nhds (x := (5 / 6 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
      refine (by simpa using h : Tendsto (fun k : ℕ ↦ (5 / 6 : ℝ) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0)).congr fun k ↦ ?_
      push_cast
      field_simp
    have hnum : Tendsto (fun k : ℕ ↦
        1 - (((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1) + 3 / (2 * (((k + 1 : ℕ) : ℝ) + 3))))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_nat_div_three_pow.add tendsto_three_div_two_mul_add_four)
    have hden : Tendsto (fun k : ℕ ↦
        2 + (1 / 6 + 5 / (6 * ((k + 1 : ℕ) : ℝ))) * (3 / alphaSubOne (k + 1)))
        atTop (𝓝 (5 / 2)) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).add
        (((tendsto_const_nhds (x := (1 / 6 : ℝ))).add h1k).mul
          ((tendsto_const_nhds (x := (3 : ℝ))).div tendsto_alphaSubOne one_ne_zero))
      convert h using 1
      norm_num
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have hle_up : ∀ᶠ k in atTop,
      ladderPR (k + 1) (Nat.succ_pos k) .c2 ≤
        (1 - alphaSubOne (k + 1) / 3) /
          (2 - alphaSubOne (k + 1) / 3 - (alphaSubOne (k + 1) / 3) ^ (k + 1)) :=
    Eventually.of_forall fun k ↦ (ladder_stationary_c2_lt (Nat.succ_pos k)).le
  have hge_low : ∀ᶠ k in atTop,
      (1 - (((k + 1 : ℕ) : ℝ) / 3 ^ (k + 1) + 3 / (2 * (((k + 1 : ℕ) : ℝ) + 3)))) /
          (2 + (1 / 6 + 5 / (6 * ((k + 1 : ℕ) : ℝ))) * (3 / alphaSubOne (k + 1))) ≤
        ladderPR (k + 1) (Nat.succ_pos k) .c2 :=
    eventually_atTop.mpr ⟨1, fun k hk ↦ (ladder_stationary_c2_gt (Nat.succ_le_succ hk)).le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim hge_low hle_up

/-- As $k \to \infty$, $\pi_{C_1} \to 2 / 5$ on $\Gamma(k)$ at $\alpha = 1 - 1 / k$. -/
theorem tendsto_ladder_stationary_c1 :
    Tendsto (fun k : ℕ ↦ ladderPR (k + 1) (Nat.succ_pos k) .c1) atTop (𝓝 (2 / 5)) :=
  tendsto_ladder_stationary_c2.congr fun k ↦ (ladderPR_c1_eq_c2 (Nat.succ_pos k)).symm

end PiCLimit

section MainResult

/-- Repaired upper bound on each `ladderPR k hk (.b i)`. -/
theorem ladder_stationary_b_lt {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    ladderPR k hk (.b i) <
      (alphaSubOne k / 3) ^ (i.1 + 1) * ladderPR k hk .c2 +
        3 / (2 * (k : ℝ) * ((k : ℝ) + 3)) := by
  have heq := ladder_stationary_b_eq (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk) i
  dsimp only at heq
  rw [← ladderPR_def k hk] at heq
  rw [heq, one_sub_alphaSubOne k]
  have hr₀ : 0 ≤ alphaSubOne k / 3 := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : alphaSubOne k / 3 ≤ 1 / 3 :=
    div_le_div_of_nonneg_right (alphaSubOne_lt_one hk).le (by norm_num)
  have hsum : ∑ j ∈ Finset.range (i.1 + 1), (alphaSubOne k / 3) ^ j < 3 / 2 :=
    sum_range_pow_lt_three_halves hr₀ hr₁ (i.1 + 1)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoeff : 0 < (1 / (k : ℝ)) / ((k : ℝ) + 3) := by positivity
  have hmul := mul_lt_mul_of_pos_left hsum hcoeff
  have hright :
      ((1 / (k : ℝ)) / ((k : ℝ) + 3)) * (3 / 2) = 3 / (2 * (k : ℝ) * ((k : ℝ) + 3)) := by
    field_simp
  rw [hright] at hmul
  linarith

/-- Squared upper bound on each `ladderPR k hk (.b i) ^ 2`. -/
theorem ladder_stationary_b_sq_lt {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    ladderPR k hk (.b i) ^ 2 <
      (alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2 +
        3 / (2 * (k : ℝ) * ((k : ℝ) + 3)) +
        (3 / (2 * (k : ℝ) * ((k : ℝ) + 3))) ^ 2 := by
  set a : ℝ := (alphaSubOne k / 3) ^ (i.1 + 1) * ladderPR k hk .c2
  set B : ℝ := 3 / (2 * (k : ℝ) * ((k : ℝ) + 3))
  have ha0 : 0 ≤ a := mul_nonneg
    (pow_nonneg (div_nonneg (alphaSubOne_nonneg hk) (by norm_num)) _)
    (ladderPR_pos hk .c2).le
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB : 0 < B := by positivity
  have hb0 : 0 ≤ ladderPR k hk (.b i) := (ladderPR_pos hk (.b i)).le
  have hblt : ladderPR k hk (.b i) < a + B := ladder_stationary_b_lt hk i
  have hsq : ladderPR k hk (.b i) ^ 2 < (a + B) ^ 2 := by nlinarith
  have hr₀ : 0 ≤ alphaSubOne k / 3 := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : alphaSubOne k / 3 ≤ 1 / 3 :=
    div_le_div_of_nonneg_right (alphaSubOne_lt_one hk).le (by norm_num)
  have hpow1 : (alphaSubOne k / 3) ^ (i.1 + 1) ≤ 1 / 3 := by
    calc
      (alphaSubOne k / 3) ^ (i.1 + 1) ≤ (1 / 3 : ℝ) ^ (i.1 + 1) :=
        pow_le_pow_left₀ hr₀ hr₁ (i.1 + 1)
      _ ≤ (1 / 3 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos i.1)
      _ = 1 / 3 := pow_one _
  have ha_le : a ≤ 1 / 3 := by
    calc
      a ≤ (1 / 3 : ℝ) * 1 :=
        mul_le_mul hpow1 (ladderPR_le_one hk .c2) (ladderPR_pos hk .c2).le (by norm_num)
      _ = 1 / 3 := mul_one _
  have hcross : 2 * a * B ≤ B := by nlinarith
  have ha_sq : a ^ 2 = (alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2 := by
    dsimp [a]
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  linarith [show (a + B) ^ 2 = a ^ 2 + 2 * a * B + B ^ 2 by ring]

private lemma ladder_l2_norm_sq_eq {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 2 (ladderPR k hk)‖ ^ 2 =
      ladderPR k hk .c1 ^ 2 + ladderPR k hk .c2 ^ 2 +
        (∑ i : Fin k, ladderPR k hk (.b i) ^ 2) + ladderPR k hk .a ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hcongr : (∑ v : LadderVertex k, ‖ladderPR k hk v‖ ^ 2) =
      ∑ v : LadderVertex k, ladderPR k hk v ^ 2 :=
    Finset.sum_congr rfl fun v _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hcongr, sum_ladderVertex]

/-- Lower bound on `‖ladderPR k hk‖₂ ^ 2` via the truncated geometric sum. -/
theorem ladder_l2_norm_sq_gt {k : ℕ} (hk : 1 ≤ k) :
    ladderPR k hk .a ^ 2 + ladderPR k hk .c1 ^ 2 +
        (ladderPR k hk .c2 ^ 2 - ladderPR k hk .c2 ^ 2 * (alphaSubOne k / 3) ^ (2 * k)) /
          (1 - (alphaSubOne k / 3) ^ 2) <
      ‖WithLp.toLp 2 (ladderPR k hk)‖ ^ 2 := by
  let r : ℝ := alphaSubOne k / 3
  have hr₀ : 0 ≤ r := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : r < 1 / 3 := div_lt_div_of_pos_right (alphaSubOne_lt_one hk) (by norm_num)
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hgeom : ∑ j ∈ Finset.range k, (r ^ 2) ^ j = ((r ^ 2) ^ k - 1) / (r ^ 2 - 1) :=
    geom_sum_eq hr2_lt.ne k
  have hsum_eq :
      (ladderPR k hk .c2 ^ 2 - ladderPR k hk .c2 ^ 2 * r ^ (2 * k)) / (1 - r ^ 2) =
        ladderPR k hk .c2 ^ 2 * ∑ j ∈ Finset.range k, (r ^ 2) ^ j := by
    rw [hgeom, ← pow_mul]
    have h1mr2 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2_lt.ne.symm
    have hr2m1 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_lt.ne
    field_simp
    ring
  have hdecomp :
      ladderPR k hk .c2 ^ 2 * ∑ j ∈ Finset.range k, (r ^ 2) ^ j =
        ladderPR k hk .c2 ^ 2 +
          ∑ j ∈ Finset.range (k - 1), (r ^ 2) ^ (j + 1) * ladderPR k hk .c2 ^ 2 := by
    have hrange :
        ∑ j ∈ Finset.range k, (r ^ 2) ^ j =
          (∑ j ∈ Finset.range (k - 1), (r ^ 2) ^ (j + 1)) + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, Finset.sum_range_succ', pow_zero]
    rw [hrange, mul_add, mul_one, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hle_sub :
      ∑ j ∈ Finset.range (k - 1), (r ^ 2) ^ (j + 1) * ladderPR k hk .c2 ^ 2 ≤
        ∑ j ∈ Finset.range k, (r ^ 2) ^ (j + 1) * ladderPR k hk .c2 ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le k 1))
      fun _ _ _ ↦ by positivity
  have hlt_b :
      ∑ j ∈ Finset.range k, (r ^ 2) ^ (j + 1) * ladderPR k hk .c2 ^ 2 <
        ∑ i : Fin k, ladderPR k hk (.b i) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (r ^ 2) ^ (j + 1) * ladderPR k hk .c2 ^ 2)]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
    have hbi := ladder_stationary_b_gt hk i
    have hlhs0 : 0 ≤ r ^ (i.1 + 1) * ladderPR k hk .c2 :=
      mul_nonneg (pow_nonneg hr₀ _) (ladderPR_pos hk .c2).le
    have hsq : (r ^ (i.1 + 1) * ladderPR k hk .c2) ^ 2 < ladderPR k hk (.b i) ^ 2 := by
      nlinarith
    simpa [mul_pow, ← pow_mul, mul_comm] using hsq
  rw [ladder_l2_norm_sq_eq hk, hsum_eq, hdecomp]
  linarith

/-- Upper bound on `‖ladderPR k hk‖₂ ^ 2` via the geometric series in `1 / 9`. -/
theorem ladder_l2_norm_sq_lt {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 2 (ladderPR k hk)‖ ^ 2 <
      ladderPR k hk .c1 ^ 2 + ladderPR k hk .c2 ^ 2 / (1 - 1 / 9) +
        (k : ℝ) *
          (3 / (2 * (k : ℝ) * ((k : ℝ) + 3)) +
            (3 / (2 * (k : ℝ) * ((k : ℝ) + 3))) ^ 2) +
        ladderPR k hk .a ^ 2 := by
  let B : ℝ := 3 / (2 * (k : ℝ) * ((k : ℝ) + 3))
  have hsum_b :
      ∑ i : Fin k, ladderPR k hk (.b i) ^ 2 <
        ∑ i : Fin k,
          ((alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2 + B + B ^ 2) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      fun i _ ↦ ladder_stationary_b_sq_lt hk i
  have hsplit :
      ∑ i : Fin k,
          ((alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2 + B + B ^ 2) =
        (∑ i : Fin k, (alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2) +
          (k : ℝ) * (B + B ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hr₀ : 0 ≤ alphaSubOne k / 3 := div_nonneg (alphaSubOne_nonneg hk) (by norm_num)
  have hr₁ : alphaSubOne k / 3 ≤ 1 / 3 :=
    div_le_div_of_nonneg_right (alphaSubOne_lt_one hk).le (by norm_num)
  have hterm_le (i : Fin k) :
      (alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2 ≤
        (1 / 9 : ℝ) ^ (i.1 + 1) * ladderPR k hk .c2 ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc
      (alphaSubOne k / 3) ^ (2 * (i.1 + 1))
          = ((alphaSubOne k / 3) ^ 2) ^ (i.1 + 1) := by rw [pow_mul]
      _ ≤ ((1 / 3 : ℝ) ^ 2) ^ (i.1 + 1) := by
        refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
        exact pow_le_pow_left₀ hr₀ hr₁ 2
      _ = (1 / 9 : ℝ) ^ (i.1 + 1) := by norm_num
  have hsum_geom :
      ladderPR k hk .c2 ^ 2 +
          ∑ i : Fin k, (alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2 <
        ladderPR k hk .c2 ^ 2 / (1 - 1 / 9) := by
    have hle1 :
        ladderPR k hk .c2 ^ 2 +
            ∑ i : Fin k, (alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2 ≤
          ladderPR k hk .c2 ^ 2 +
            ∑ i : Fin k, (1 / 9 : ℝ) ^ (i.1 + 1) * ladderPR k hk .c2 ^ 2 :=
      add_le_add_right (Finset.sum_le_sum fun i _ ↦ hterm_le i) _
    have heq2 :
        ladderPR k hk .c2 ^ 2 +
            ∑ i : Fin k, (1 / 9 : ℝ) ^ (i.1 + 1) * ladderPR k hk .c2 ^ 2 =
          ladderPR k hk .c2 ^ 2 * ∑ j ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ j := by
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ (1 / 9 : ℝ) ^ (j + 1)), Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hgeom :
        ∑ j ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ j =
          ((1 / 9 : ℝ) ^ (k + 1) - 1) / ((1 / 9 : ℝ) - 1) :=
      geom_sum_eq (by norm_num) (k + 1)
    have hc2sq : 0 < ladderPR k hk .c2 ^ 2 := sq_pos_of_pos (ladderPR_pos hk .c2)
    have hpowpos : (0 : ℝ) < (1 / 9 : ℝ) ^ (k + 1) := by positivity
    have hlt9 : ∑ j ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ j < 1 / (1 - 1 / 9 : ℝ) := by
      rw [hgeom]
      have h1 : ((1 / 9 : ℝ) ^ (k + 1) - 1) / ((1 / 9 : ℝ) - 1) =
          (9 / 8 : ℝ) * (1 - (1 / 9 : ℝ) ^ (k + 1)) := by ring
      have h2 : (1 / (1 - 1 / 9 : ℝ)) = 9 / 8 := by norm_num
      linarith
    calc
      ladderPR k hk .c2 ^ 2 +
          ∑ i : Fin k, (alphaSubOne k / 3) ^ (2 * (i.1 + 1)) * ladderPR k hk .c2 ^ 2
          ≤ ladderPR k hk .c2 ^ 2 * ∑ j ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ j :=
        hle1.trans_eq heq2
      _ < ladderPR k hk .c2 ^ 2 * (1 / (1 - 1 / 9 : ℝ)) :=
        mul_lt_mul_of_pos_left hlt9 hc2sq
      _ = ladderPR k hk .c2 ^ 2 / (1 - 1 / 9 : ℝ) := by ring
  rw [ladder_l2_norm_sq_eq hk]
  linarith [hsum_b, hsplit, hsum_geom]

private lemma tendsto_alphaSubOne_div_three_two_mul_pow :
    Tendsto (fun k : ℕ ↦ (alphaSubOne (k + 1) / 3) ^ (2 * (k + 1))) atTop (𝓝 0) := by
  have hlow : ∀ k : ℕ, (0 : ℝ) ≤ (alphaSubOne (k + 1) / 3) ^ (2 * (k + 1)) := fun k ↦
    pow_nonneg (div_nonneg (alphaSubOne_nonneg (Nat.succ_pos k)) (by norm_num)) _
  have hup : ∀ k : ℕ, (alphaSubOne (k + 1) / 3) ^ (2 * (k + 1)) ≤ (1 / 9 : ℝ) ^ (k + 1) := by
    intro k
    calc
      (alphaSubOne (k + 1) / 3) ^ (2 * (k + 1))
          = ((alphaSubOne (k + 1) / 3) ^ 2) ^ (k + 1) := by rw [pow_mul]
      _ ≤ (1 / 9 : ℝ) ^ (k + 1) := by
        refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
        have hr₀ : 0 ≤ alphaSubOne (k + 1) / 3 :=
          div_nonneg (alphaSubOne_nonneg (Nat.succ_pos k)) (by norm_num)
        have hr₁ : alphaSubOne (k + 1) / 3 ≤ 1 / 3 :=
          div_le_div_of_nonneg_right (alphaSubOne_lt_one (Nat.succ_pos k)).le (by norm_num)
        nlinarith
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 9 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have h0 :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
    simpa using (tendsto_add_atTop_iff_nat 1).mpr h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup

/-- As $k \to \infty$, `‖ladderPR (k + 1) _‖₂ ^ 2 → 17 / 50`. -/
theorem tendsto_ladder_l2_norm_sq :
    Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 (ladderPR (k + 1) (Nat.succ_pos k))‖ ^ 2)
      atTop (𝓝 (17 / 50)) := by
  have ha2 : Tendsto (fun k : ℕ ↦ ladderPR (k + 1) (Nat.succ_pos k) .a ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_ladder_stationary_a.pow 2
  have hc1_2 :
      Tendsto (fun k : ℕ ↦ ladderPR (k + 1) (Nat.succ_pos k) .c1 ^ 2)
        atTop (𝓝 ((2 / 5 : ℝ) ^ 2)) :=
    tendsto_ladder_stationary_c1.pow 2
  have hc2_2 :
      Tendsto (fun k : ℕ ↦ ladderPR (k + 1) (Nat.succ_pos k) .c2 ^ 2)
        atTop (𝓝 ((2 / 5 : ℝ) ^ 2)) :=
    tendsto_ladder_stationary_c2.pow 2
  have hlow_lim :
      Tendsto (fun k : ℕ ↦
        ladderPR (k + 1) (Nat.succ_pos k) .a ^ 2 +
          ladderPR (k + 1) (Nat.succ_pos k) .c1 ^ 2 +
          (ladderPR (k + 1) (Nat.succ_pos k) .c2 ^ 2 -
            ladderPR (k + 1) (Nat.succ_pos k) .c2 ^ 2 *
              (alphaSubOne (k + 1) / 3) ^ (2 * (k + 1))) /
            (1 - (alphaSubOne (k + 1) / 3) ^ 2))
        atTop (𝓝 (17 / 50)) := by
    have hr2 : Tendsto (fun k : ℕ ↦ 1 - (alphaSubOne (k + 1) / 3) ^ 2)
        atTop (𝓝 (1 - (1 / 3 : ℝ) ^ 2)) :=
      tendsto_const_nhds.sub ((tendsto_alphaSubOne.div_const 3).pow 2)
    have hnum : Tendsto (fun k : ℕ ↦
        ladderPR (k + 1) (Nat.succ_pos k) .c2 ^ 2 -
          ladderPR (k + 1) (Nat.succ_pos k) .c2 ^ 2 *
            (alphaSubOne (k + 1) / 3) ^ (2 * (k + 1)))
        atTop (𝓝 ((2 / 5 : ℝ) ^ 2 - (2 / 5 : ℝ) ^ 2 * 0)) :=
      hc2_2.sub (hc2_2.mul tendsto_alphaSubOne_div_three_two_mul_pow)
    have hfrac := hnum.div hr2 (by norm_num)
    have htot := (ha2.add hc1_2).add hfrac
    convert htot using 1
    norm_num
  have hup_lim :
      Tendsto (fun k : ℕ ↦
        ladderPR (k + 1) (Nat.succ_pos k) .c1 ^ 2 +
          ladderPR (k + 1) (Nat.succ_pos k) .c2 ^ 2 / (1 - 1 / 9) +
          ((k + 1 : ℕ) : ℝ) *
            (3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3)) +
              (3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3))) ^ 2) +
          ladderPR (k + 1) (Nat.succ_pos k) .a ^ 2)
        atTop (𝓝 (17 / 50)) := by
    have hB1 :
        Tendsto (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) * (3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3))))
          atTop (𝓝 0) := by
      refine tendsto_three_div_two_mul_add_four.congr fun k ↦ ?_
      have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hB2_aux :
        Tendsto (fun k : ℕ ↦ 3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3)))
          atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 0 / ((k : ℝ) + 1)) atTop (𝓝 0) := by simp
      have hup : ∀ k : ℕ, 3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3)) ≤
          3 / (2 * (((k + 1 : ℕ) : ℝ) + 3)) := by
        intro k
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hpos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) + 3) := by positivity
        nlinarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_three_div_two_mul_add_four (fun _ ↦ by positivity) hup
    have hB2 :
        Tendsto (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) *
            (3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3))) ^ 2)
          atTop (𝓝 0) := by
      have hprod :
          Tendsto (fun k : ℕ ↦
            (((k + 1 : ℕ) : ℝ) * (3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3)))) *
              (3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3))))
            atTop (𝓝 (0 * 0)) := hB1.mul hB2_aux
      simpa [mul_assoc, sq] using hprod
    have hB :
        Tendsto (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) *
            (3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3)) +
              (3 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3))) ^ 2))
          atTop (𝓝 0) := by
      simpa [mul_add] using hB1.add hB2
    have htot := ((hc1_2.add (hc2_2.div_const (1 - 1 / 9))).add hB).add ha2
    convert htot using 1
    norm_num
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim
    (fun k ↦ (ladder_l2_norm_sq_gt (Nat.succ_pos k)).le)
    (fun k ↦ (ladder_l2_norm_sq_lt (Nat.succ_pos k)).le)

private lemma ladder_diff_l2_norm_sq_eq {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 2
        (pageRankVector (ladderDigraph k) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hk) -
          ladderPR k hk)‖ ^ 2 =
      1 - 2 * ladderPR k hk .a + ‖WithLp.toLp 2 (ladderPR k hk)‖ ^ 2 := by
  rw [pageRankVector_ladderDigraph_one hk, l2_norm_sq_pi_single_sub .a (ladderPR k hk)]

/-- As $k \to \infty$, `‖π_{α=1} - π_{α=1-1/k}‖₂ ^ 2 → 67 / 50`. -/
theorem tendsto_ladder_diff_l2_norm_sq :
    Tendsto
      (fun k : ℕ ↦
        ‖WithLp.toLp 2
          (pageRankVector (ladderDigraph (k + 1)) 1
            (isUnichain_pageRankMatrix_ladderDigraph_one (Nat.succ_pos k)) -
            ladderPR (k + 1) (Nat.succ_pos k))‖ ^ 2)
      atTop (𝓝 (67 / 50)) := by
  have hlim :
      Tendsto
        (fun k : ℕ ↦
          1 - 2 * ladderPR (k + 1) (Nat.succ_pos k) .a +
            ‖WithLp.toLp 2 (ladderPR (k + 1) (Nat.succ_pos k))‖ ^ 2)
        atTop (𝓝 (1 - 2 * 0 + 17 / 50)) :=
    (tendsto_const_nhds.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
      tendsto_ladder_stationary_a)).add tendsto_ladder_l2_norm_sq
  have hlim' :
      Tendsto
        (fun k : ℕ ↦
          1 - 2 * ladderPR (k + 1) (Nat.succ_pos k) .a +
            ‖WithLp.toLp 2 (ladderPR (k + 1) (Nat.succ_pos k))‖ ^ 2)
        atTop (𝓝 (67 / 50)) := by
    convert hlim using 1
    norm_num
  exact hlim'.congr fun k ↦ (ladder_diff_l2_norm_sq_eq (Nat.succ_pos k)).symm

/-- **Theorem 2.1 (limit form)**: as $k \to \infty$,
`‖π_{α=1} - π_{α=1-1/k}‖₂ → √(67 / 50)` on `ladderDigraph (k + 1)`. -/
theorem tendsto_ladder_diff_l2_norm :
    Tendsto
      (fun k : ℕ ↦
        ‖WithLp.toLp 2
          (pageRankVector (ladderDigraph (k + 1)) 1
            (isUnichain_pageRankMatrix_ladderDigraph_one (Nat.succ_pos k)) -
            ladderPR (k + 1) (Nat.succ_pos k))‖)
      atTop (𝓝 (Real.sqrt (67 / 50))) := by
  have hsqrt := (Real.continuous_sqrt.tendsto (67 / 50)).comp tendsto_ladder_diff_l2_norm_sq
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Figure `fig:alphaplot` discontinuity at `α = 1`**: evaluating at `α₁ = α₂ = 1` gives
`‖π_{α=1} - π_{α=1}‖₂ = 0`, in contrast to the limit `√(67 / 50)` as `α₂ = 1 - 1 / k → 1⁻`. -/
theorem ladder_diff_l2_norm_at_one_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 2
      (pageRankVector (ladderDigraph k) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hk) -
        pageRankVector (ladderDigraph k) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hk))‖ =
      0 := by
  simp

/-- Unshifted $\varepsilon$-$K$ form of `tendsto_ladder_diff_l2_norm`. -/
theorem ladder_diff_l2_norm_tendsto_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (k : ℕ) (hk : 1 ≤ k), K ≤ k →
      |‖WithLp.toLp 2
          (pageRankVector (ladderDigraph k) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hk) -
            ladderPR k hk)‖ - Real.sqrt (67 / 50)| < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_ladder_diff_l2_norm ε hε
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), fun k hk hKk ↦ ?_⟩
  cases k with
  | zero => exact absurd hk (by omega)
  | succ m =>
    have hm : N ≤ m := by omega
    simpa [Real.dist_eq] using hN m hm

private lemma ladder_fin_transport {K : ℕ} (hK : 1 ≤ K) :
    ∃ (D : Digraph (Fin (K + 3))) (hC₁ : IsPageRankConvergent D 1)
      (hC₂ : IsPageRankConvergent D (alphaSubOne K)),
      (pageRankVector D 1 hC₁.isUnichain -
          pageRankVector D (alphaSubOne K) hC₂.isUnichain) ∘
        ladderVertexEquivFin K =
        pageRankVector (ladderDigraph K) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hK) -
          ladderPR K hK := by
  let e := ladderVertexEquivFin K
  let D : Digraph (Fin (K + 3)) := ⟨fun x y ↦ (ladderDigraph K).Adj (e.symm x) (e.symm y)⟩
  let φ : (ladderDigraph K).Iso D :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [D, e] }
  have hC₁ : IsPageRankConvergent D 1 :=
    (isPageRankConvergent_iso_iff φ zero_le_one le_rfl).mpr
      (isPageRankConvergent_ladderDigraph_one hK)
  have hC₂ : IsPageRankConvergent D (alphaSubOne K) :=
    (isPageRankConvergent_iso_iff φ (alphaSubOne_nonneg hK) (alphaSubOne_lt_one hK).le).mpr
      (isPageRankConvergent_of_lt_one _ (alphaSubOne_nonneg hK) (alphaSubOne_lt_one hK))
  refine ⟨D, hC₁, hC₂, ?_⟩
  ext v
  simp only [Function.comp_apply, Pi.sub_apply]
  have h1 := pageRankVector_iso φ (isUnichain_pageRankMatrix_ladderDigraph_one hK)
    hC₁.isUnichain v
  have h2 := pageRankVector_iso φ
    (isUnichain_pageRankMatrix_transpose_of_lt_one _ (alphaSubOne_nonneg hK)
      (alphaSubOne_lt_one hK))
    hC₂.isUnichain v
  change pageRankVector D 1 hC₁.isUnichain (φ v) -
      pageRankVector D (alphaSubOne K) hC₂.isUnichain (φ v) = _
  rw [h1, h2, ← ladderPR_def K hK]

/-- **Theorem 2.1**: for every `δ > 0`, there exist a finite nonempty
directed graph `D : Digraph (Fin n)` and jumping parameters `α₁ = 1` and `0 ≤ α₂ < 1`
(both PageRank-convergent on `D`) with `‖π_{α₁} - π_{α₂}‖₂ ≥ √(67 / 50) - δ`. -/
theorem theorem_mainresult {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Digraph (Fin n)) (α₂ : ℝ),
      0 ≤ α₂ ∧ α₂ < 1 ∧
        ∃ (hC₁ : IsPageRankConvergent D 1) (hC₂ : IsPageRankConvergent D α₂),
          Real.sqrt (67 / 50) - δ ≤
            ‖WithLp.toLp 2
              (pageRankVector D 1 hC₁.isUnichain - pageRankVector D α₂ hC₂.isUnichain)‖ := by
  obtain ⟨K, hK, hbound⟩ := ladder_diff_l2_norm_tendsto_eps hδ
  obtain ⟨D, hC₁, hC₂, hvec⟩ := ladder_fin_transport hK
  have hnorm_eq :
      ‖WithLp.toLp 2
          (pageRankVector D 1 hC₁.isUnichain -
            pageRankVector D (alphaSubOne K) hC₂.isUnichain)‖ =
        ‖WithLp.toLp 2
          (pageRankVector (ladderDigraph K) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hK) -
            ladderPR K hK)‖ := by
    rw [← piLp_two_norm_comp_equiv (ladderVertexEquivFin K), hvec]
  refine ⟨K + 3, inferInstance, D, alphaSubOne K, alphaSubOne_nonneg hK,
    alphaSubOne_lt_one hK, hC₁, hC₂, ?_⟩
  have hlt := hbound K hK le_rfl
  rw [abs_sub_lt_iff] at hlt
  linarith [hnorm_eq, hlt.2]

end MainResult

section SectionThreeSuprema

/-- Exact $\ell_1$-distance between `π_{α=1}` and `ladderPR k hk` on `ladderDigraph k`. -/
theorem ladder_diff_l1_norm_eq {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 1
        (pageRankVector (ladderDigraph k) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hk) -
          ladderPR k hk)‖ =
      2 * (1 - ladderPR k hk .a) := by
  rw [pageRankVector_ladderDigraph_one hk,
    l1_norm_pi_single_sub .a (isPageRankVector_ladderPR hk).1]

/-- **Section 3 ($\ell_1$ limit)**: as $k \to \infty$,
`‖π_{α=1} - π_{α=1-1/k}‖₁ → 2` on `ladderDigraph (k + 1)`. -/
theorem tendsto_ladder_diff_l1_norm :
    Tendsto
      (fun k : ℕ ↦
        ‖WithLp.toLp 1
          (pageRankVector (ladderDigraph (k + 1)) 1
            (isUnichain_pageRankMatrix_ladderDigraph_one (Nat.succ_pos k)) -
            ladderPR (k + 1) (Nat.succ_pos k))‖)
      atTop (𝓝 2) := by
  have hlim :
      Tendsto (fun k : ℕ ↦ 2 * (1 - ladderPR (k + 1) (Nat.succ_pos k) .a)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_ladder_stationary_a)
  exact hlim.congr fun k ↦ (ladder_diff_l1_norm_eq (Nat.succ_pos k)).symm

private lemma piLp_one_norm_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (f : W → ℝ) :
    ‖WithLp.toLp 1 (f ∘ e)‖ = ‖WithLp.toLp 1 f‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  exact Equiv.sum_comp e fun w ↦ ‖f w‖

/-- **Section 3 ($\ell_1$ supremum attainment)**: `ladderDigraph k` achieves $\ell_1$-differences
arbitrarily close to the global upper bound `2`. -/
theorem ladder_diff_l1_supremum {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Digraph (Fin n)) (α₂ : ℝ),
      0 ≤ α₂ ∧ α₂ < 1 ∧
        ∃ (hC₁ : IsPageRankConvergent D 1) (hC₂ : IsPageRankConvergent D α₂),
          2 - δ ≤
            ‖WithLp.toLp 1
              (pageRankVector D 1 hC₁.isUnichain - pageRankVector D α₂ hC₂.isUnichain)‖ := by
  obtain ⟨K, hK, hbound⟩ := ladder_stationary_a_tendsto_eps (half_pos hδ)
  obtain ⟨D, hC₁, hC₂, hvec⟩ := ladder_fin_transport hK
  have hnorm_eq :
      ‖WithLp.toLp 1
          (pageRankVector D 1 hC₁.isUnichain -
            pageRankVector D (alphaSubOne K) hC₂.isUnichain)‖ =
        ‖WithLp.toLp 1
          (pageRankVector (ladderDigraph K) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hK) -
            ladderPR K hK)‖ := by
    rw [← piLp_one_norm_comp_equiv (ladderVertexEquivFin K), hvec]
  refine ⟨K + 3, inferInstance, D, alphaSubOne K, alphaSubOne_nonneg hK,
    alphaSubOne_lt_one hK, hC₁, hC₂, ?_⟩
  rw [hnorm_eq, ladder_diff_l1_norm_eq hK]
  linarith [hbound K hK le_rfl]

/-- Exact $\ell_\infty$-distance between `π_{α=1}` and `ladderPR k hk` on `ladderDigraph k`. -/
theorem ladder_diff_linf_norm_eq {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞)
        (pageRankVector (ladderDigraph k) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hk) -
          ladderPR k hk)‖ =
      1 - ladderPR k hk .a := by
  rw [pageRankVector_ladderDigraph_one hk,
    piLp_top_norm_pi_single_sub .a (isPageRankVector_ladderPR hk).1]

/-- **Section 3 ($\ell_\infty$ limit)**: as $k \to \infty$,
`‖π_{α=1} - π_{α=1-1/k}‖_∞ → 1` on `ladderDigraph (k + 1)`. -/
theorem tendsto_ladder_diff_linf_norm :
    Tendsto
      (fun k : ℕ ↦
        ‖WithLp.toLp (⊤ : ℝ≥0∞)
          (pageRankVector (ladderDigraph (k + 1)) 1
            (isUnichain_pageRankMatrix_ladderDigraph_one (Nat.succ_pos k)) -
            ladderPR (k + 1) (Nat.succ_pos k))‖)
      atTop (𝓝 1) := by
  have hlim :
      Tendsto (fun k : ℕ ↦ 1 - ladderPR (k + 1) (Nat.succ_pos k) .a) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_ladder_stationary_a
  exact hlim.congr fun k ↦ (ladder_diff_linf_norm_eq (Nat.succ_pos k)).symm

private lemma piLp_top_norm_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (f : W → ℝ) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (f ∘ e)‖ = ‖WithLp.toLp (⊤ : ℝ≥0∞) f‖ := by
  rw [PiLp.norm_toLp, PiLp.norm_toLp]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
    intro v
    exact norm_le_pi_norm f (e v)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (f ∘ e))]
    intro w
    simpa using norm_le_pi_norm (f ∘ e) (e.symm w)

/-- **Section 3 ($\ell_\infty$ supremum attainment)**: `ladderDigraph k` achieves
$\ell_\infty$-differences arbitrarily close to the global upper bound `1`. -/
theorem ladder_diff_linf_supremum {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Digraph (Fin n)) (α₂ : ℝ),
      0 ≤ α₂ ∧ α₂ < 1 ∧
        ∃ (hC₁ : IsPageRankConvergent D 1) (hC₂ : IsPageRankConvergent D α₂),
          1 - δ ≤
            ‖WithLp.toLp (⊤ : ℝ≥0∞)
              (pageRankVector D 1 hC₁.isUnichain - pageRankVector D α₂ hC₂.isUnichain)‖ := by
  obtain ⟨K, hK, hbound⟩ := ladder_stationary_a_tendsto_eps hδ
  obtain ⟨D, hC₁, hC₂, hvec⟩ := ladder_fin_transport hK
  have hnorm_eq :
      ‖WithLp.toLp (⊤ : ℝ≥0∞)
          (pageRankVector D 1 hC₁.isUnichain -
            pageRankVector D (alphaSubOne K) hC₂.isUnichain)‖ =
        ‖WithLp.toLp (⊤ : ℝ≥0∞)
          (pageRankVector (ladderDigraph K) 1 (isUnichain_pageRankMatrix_ladderDigraph_one hK) -
            ladderPR K hK)‖ := by
    rw [← piLp_top_norm_comp_equiv (ladderVertexEquivFin K), hvec]
  refine ⟨K + 3, inferInstance, D, alphaSubOne K, alphaSubOne_nonneg hK,
    alphaSubOne_lt_one hK, hC₁, hC₂, ?_⟩
  rw [hnorm_eq, ladder_diff_linf_norm_eq hK]
  linarith [hbound K hK le_rfl]

end SectionThreeSuprema

end Papers.arxiv_2104_07727
