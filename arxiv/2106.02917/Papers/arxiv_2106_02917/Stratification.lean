module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Govindan, Wei Xie, "On the
   Stratification of Product Portfolios", arXiv:2106.02917, https://arxiv.org/abs/2106.02917.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.AbcdStratification
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cumulative Revenue Shares and ABCD Product Portfolio Stratification

Formalizes the cumulative revenue share curve and four-tier `ABCD` portfolio stratification from
the Introduction of Govindan and Xie, *On the Stratification of Product Portfolios*
(`arXiv:2106.02917v1`), under standard Lean axioms, reusing `Optimization.AbcdTier`,
`TauCeti.prefixSum`, `Optimization.prefixShare`, and `Optimization.abcdClassify`:

1. `ABCDClass` (`Optimization.AbcdTier`, pattern aliases `classA < classB < classC < classD`).
2. `totalRevenue`, `cumRevenue` (`TauCeti.prefixSum`), and `cumRevenueShare`
   (`Optimization.prefixShare`) with Equation (1) API.
3. Literal Equation (2) clauses (`IsLiteralAClause`–`IsLiteralDClause`), total sequential
   classifier `abcdClass` (`Optimization.abcdClassify`), counterexamples
   `eq2_literal_gap_counterexample` and `eq2_literal_overlap_counterexample`, and tie-free
   single-straddle equivalence `literalClauses_agree_with_abcdClass`.
4. Edge-case pull-ups (`abcdClass_zero_eq_classA`, `abcdClass_of_straddle_ta`,
   `abcdClass_of_straddle_tb`, `abcdClass_of_straddle_tc`), monotonicity (`abcdClass_mono`),
   contiguous prefix property, class-`A` share bound (`classA_revenue_share_ge`),
   standing-hypothesis
   non-vacuity witnesses (`first_item_classA_of_share_zero_point_four_witness`,
   `ninth_item_classA_of_straddle_example_witness`), and the antitone step bound
   $C_{k+1} - C_k \le C_k / k$ (`cumRevenueShare_succ_sub_le_div_of_antitone`, showing why
   `Antitone r` precludes $C_8 = 0.23, C_9 = 0.26$).
5. Table 1 exact and two-decimal rounded verifications (`table1Revenue`, `table1RoundedRevenue`).

## Formalization notes

1. **Boundary ties & multi-threshold straddles in Eq. (2)** (`arXiv:2106.02917v1`, lines 103–111):
   Strict lower bounds $t < C_{k-1}$ leave boundary ties unclassified
   (`eq2_literal_gap_counterexample`), and unprioritized straddle disjuncts overlap on double
   straddles (`eq2_literal_overlap_counterexample`). `Optimization.abcdClassify` resolves both and
   agrees with literal Eq. (2) on positive items when $C_i \notin \{t_a, t_b, t_c\}$ and
   $C_{i+1} - C_i \le \min(t_b - t_a, t_c - t_b)$.
2. **Item-9 straddle example (`C_8 = 0.23, C_9 = 0.26`) vs. sorting** (lines 118–120):
   `Antitone r` with $0 < R$ forces $C_9 - C_8 \le C_8 / 8 = 0.02875 < 0.03$
   (`not_antitone_of_share_zero_point_two_three_two_six`);
   `ninth_item_classA_of_straddle_example_witness` realizes the example on a positive portfolio.
3. **Table 1 two-decimal rounding** (lines 124–154): Exact $C_8 = 520 / 550 < 0.95 < C_9$ places
   Item 9 in class `C` (`abcdClass_table1Revenue`), whereas rounded $C_8 = 0.95$ yields the listed
   `A, A, B, B, B, C, C, C, D, D` column (`abcdClass_table1RoundedRevenue`).
-/

public section

namespace Papers.arxiv_2106_02917

/-! ### Priority-Ordered ABCD Classification Type -/

/-- Four priority tiers in `ABCD` portfolio stratification (`classA < classB < classC < classD`). -/
public abbrev ABCDClass : Type := Optimization.AbcdTier

/-- Highest priority class (`A`). -/
@[match_pattern] public abbrev ABCDClass.classA : ABCDClass := .tierA
/-- Second priority class (`B`). -/
@[match_pattern] public abbrev ABCDClass.classB : ABCDClass := .tierB
/-- Third priority class (`C`). -/
@[match_pattern] public abbrev ABCDClass.classC : ABCDClass := .tierC
/-- Lowest priority class (`D`). -/
@[match_pattern] public abbrev ABCDClass.classD : ABCDClass := .tierD

/-- Numerical priority rank in `Fin 4` (`classA ↦ 0`, `classB ↦ 1`, `classC ↦ 2`, `classD ↦ 3`). -/
public abbrev ABCDClass.rank : ABCDClass → Fin 4 := Optimization.AbcdTier.rank

/-- Priority rank of `classA`. -/
theorem ABCDClass.rank_classA : ABCDClass.classA.rank = 0 := Optimization.AbcdTier.rank_tierA
/-- Priority rank of `classB`. -/
theorem ABCDClass.rank_classB : ABCDClass.classB.rank = 1 := Optimization.AbcdTier.rank_tierB
/-- Priority rank of `classC`. -/
theorem ABCDClass.rank_classC : ABCDClass.classC.rank = 2 := Optimization.AbcdTier.rank_tierC
/-- Priority rank of `classD`. -/
theorem ABCDClass.rank_classD : ABCDClass.classD.rank = 3 := Optimization.AbcdTier.rank_tierD
/-- `ABCDClass.rank` is injective. -/
theorem ABCDClass.rank_injective : Function.Injective ABCDClass.rank :=
  Optimization.AbcdTier.rank_injective
/-- Cardinality of `ABCDClass` is `4`. -/
theorem ABCDClass.card : Fintype.card ABCDClass = 4 := Optimization.AbcdTier.card_abcdTier
/-- Order comparison on `ABCDClass` reduces to comparison of `ABCDClass.rank`. -/
theorem ABCDClass.le_iff_rank_le (x y : ABCDClass) : x ≤ y ↔ x.rank ≤ y.rank :=
  Optimization.AbcdTier.le_iff_rank_le x y
/-- Strict order comparison on `ABCDClass` reduces to strict comparison of `ABCDClass.rank`. -/
theorem ABCDClass.lt_iff_rank_lt (x y : ABCDClass) : x < y ↔ x.rank < y.rank :=
  Optimization.AbcdTier.lt_iff_rank_lt x y
/-- `classA` is the minimum element of `ABCDClass`. -/
theorem ABCDClass.classA_le (x : ABCDClass) : .classA ≤ x := Optimization.AbcdTier.tierA_le x
/-- `classD` is the maximum element of `ABCDClass`. -/
theorem ABCDClass.le_classD (x : ABCDClass) : x ≤ .classD := Optimization.AbcdTier.le_tierD x
/-- `classA` strictly precedes `classB`. -/
theorem ABCDClass.classA_lt_classB : ABCDClass.classA < .classB :=
  Optimization.AbcdTier.tierA_lt_tierB
/-- `classB` strictly precedes `classC`. -/
theorem ABCDClass.classB_lt_classC : ABCDClass.classB < .classC :=
  Optimization.AbcdTier.tierB_lt_tierC
/-- `classC` strictly precedes `classD`. -/
theorem ABCDClass.classC_lt_classD : ABCDClass.classC < .classD :=
  Optimization.AbcdTier.tierC_lt_tierD

/-! ### Total Revenue, Prefix Cumulative Revenue, and Cumulative Revenue Share -/

/-- Total portfolio revenue $\sum_{i=0}^{n-1} r_i$ across all $n$ items. -/
public abbrev totalRevenue {n : ℕ} (r : Fin n → ℝ) : ℝ := ∑ i : Fin n, r i

/-- Definitional unfolding of `totalRevenue`. -/
theorem totalRevenue_def {n : ℕ} (r : Fin n → ℝ) : totalRevenue r = ∑ i : Fin n, r i := rfl
/-- Total revenue of the identically zero portfolio is zero. -/
theorem totalRevenue_zero {n : ℕ} : totalRevenue (0 : Fin n → ℝ) = 0 := by
  rw [totalRevenue_def]; simp
/-- Total revenue of an empty portfolio (`n = 0`) is zero. -/
theorem totalRevenue_fin_zero (r : Fin 0 → ℝ) : totalRevenue r = 0 := by
  rw [totalRevenue_def]; simp
/-- Total revenue is nonnegative whenever every item has nonnegative revenue. -/
theorem totalRevenue_nonneg {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) : 0 ≤ totalRevenue r :=
  Finset.sum_nonneg fun i _ ↦ hr i
/-- Total revenue is strictly positive if all items are nonnegative and one item is positive. -/
theorem totalRevenue_pos_of_pos_at {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) {i : Fin n}
    (hri : 0 < r i) : 0 < totalRevenue r :=
  Finset.sum_pos' (fun j _ ↦ hr j) ⟨i, Finset.mem_univ i, hri⟩
/-- Total revenue of a nonempty portfolio with strictly positive item revenues is positive. -/
theorem totalRevenue_pos_of_pos {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n) (hr : ∀ i, 0 < r i) :
    0 < totalRevenue r :=
  totalRevenue_pos_of_pos_at (fun j ↦ le_of_lt (hr j)) (hr ⟨0, hn⟩)

/-- Prefix cumulative revenue $\sum_{i < k} r_i$, recalled from `TauCeti.prefixSum`. -/
public abbrev cumRevenue {n : ℕ} (r : Fin n → ℝ) (k : ℕ) : ℝ := TauCeti.prefixSum k r

/-- Definitional unfolding of `cumRevenue`. -/
theorem cumRevenue_def {n : ℕ} (r : Fin n → ℝ) (k : ℕ) :
    cumRevenue r k = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), r i :=
  TauCeti.prefixSum_def k r
/-- Prefix cumulative revenue of zero items is zero. -/
theorem cumRevenue_zero {n : ℕ} (r : Fin n → ℝ) : cumRevenue r 0 = 0 := TauCeti.prefixSum_zero r
/-- When $n \le k$, `cumRevenue r k` equals `totalRevenue r`. -/
theorem cumRevenue_of_le {n k : ℕ} {r : Fin n → ℝ} (hk : n ≤ k) :
    cumRevenue r k = totalRevenue r := TauCeti.prefixSum_of_le hk r
/-- Prefix cumulative revenue at $k = n$ equals `totalRevenue r`. -/
theorem cumRevenue_self {n : ℕ} (r : Fin n → ℝ) : cumRevenue r n = totalRevenue r :=
  TauCeti.prefixSum_of_le le_rfl r
/-- One-step recurrence `cumRevenue r (k + 1) = cumRevenue r k + r ⟨k, hk⟩` for $k < n$. -/
theorem cumRevenue_succ {n k : ℕ} {r : Fin n → ℝ} (hk : k < n) :
    cumRevenue r (k + 1) = cumRevenue r k + r ⟨k, hk⟩ := TauCeti.prefixSum_succ hk r
/-- First-item cumulative revenue equals $r_0$ when $0 < n$. -/
theorem cumRevenue_one {n : ℕ} (r : Fin n → ℝ) (hn : 0 < n) : cumRevenue r 1 = r ⟨0, hn⟩ := by
  rw [cumRevenue_succ hn, cumRevenue_zero, zero_add]
/-- Prefix cumulative revenue is nonnegative for nonnegative item revenues. -/
theorem cumRevenue_nonneg {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (k : ℕ) :
    0 ≤ cumRevenue r k := by rw [cumRevenue_def]; exact Finset.sum_nonneg fun i _ ↦ hr i
/-- Prefix cumulative revenue never exceeds total revenue for nonnegative item revenues. -/
theorem cumRevenue_le_totalRevenue {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (k : ℕ) :
    cumRevenue r k ≤ totalRevenue r := by
  rw [cumRevenue_def, totalRevenue_def]; exact Finset.sum_le_univ_sum_of_nonneg hr
/-- Prefix cumulative revenue is monotone in $k$ for nonnegative item revenues. -/
theorem cumRevenue_mono {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) : Monotone (cumRevenue r) :=
  TauCeti.monotone_prefixSum hr
/-- Prefix cumulative revenue strictly increases across an item with strictly positive revenue. -/
theorem cumRevenue_lt_succ {n k : ℕ} {r : Fin n → ℝ} (hk : k < n) (hrk : 0 < r ⟨k, hk⟩) :
    cumRevenue r k < cumRevenue r (k + 1) := by rw [cumRevenue_succ hk]; linarith

/-- Normalized cumulative revenue share $C_k = (\sum_{i < k} r_i) / (\sum_{i < n} r_i)$,
recalled from `Optimization.prefixShare`. -/
public noncomputable abbrev cumRevenueShare {n : ℕ} (r : Fin n → ℝ) (k : ℕ) : ℝ :=
  Optimization.prefixShare r k

/-- Definitional unfolding of `cumRevenueShare`. -/
theorem cumRevenueShare_def {n : ℕ} (r : Fin n → ℝ) (k : ℕ) :
    cumRevenueShare r k = cumRevenue r k / totalRevenue r := Optimization.prefixShare_def r k
/-- Cumulative revenue share at prefix length $0$ is $C_0 = 0$. -/
theorem cumRevenueShare_zero {n : ℕ} (r : Fin n → ℝ) : cumRevenueShare r 0 = 0 :=
  Optimization.prefixShare_zero r
/-- Cumulative revenue share for $n \le k$ equals $1$ whenever total revenue is nonzero. -/
theorem cumRevenueShare_of_le {n k : ℕ} {r : Fin n → ℝ} (hk : n ≤ k) (hR : totalRevenue r ≠ 0) :
    cumRevenueShare r k = 1 := Optimization.prefixShare_of_le hk hR
/-- Cumulative revenue share at $k = n$ equals $1$ whenever total revenue is nonzero. -/
theorem cumRevenueShare_self {n : ℕ} {r : Fin n → ℝ} (hR : totalRevenue r ≠ 0) :
    cumRevenueShare r n = 1 := Optimization.prefixShare_of_le le_rfl hR
/-- One-step additive increment of `cumRevenueShare`. -/
theorem cumRevenueShare_succ {n k : ℕ} {r : Fin n → ℝ} (hk : k < n) :
    cumRevenueShare r (k + 1) = cumRevenueShare r k + r ⟨k, hk⟩ / totalRevenue r :=
  Optimization.prefixShare_succ hk
/-- Increment $C_{i+1} - C_i$ equals the individual item revenue share $r_i / R$. -/
theorem cumRevenueShare_sub_prev {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    cumRevenueShare r (i.1 + 1) - cumRevenueShare r i.1 = r i / totalRevenue r := by
  rw [cumRevenueShare_succ i.isLt]; ring
/-- Cumulative revenue share is nonnegative for nonnegative item revenues. -/
theorem cumRevenueShare_nonneg {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (k : ℕ) :
    0 ≤ cumRevenueShare r k := Optimization.prefixShare_nonneg hr k
/-- Cumulative revenue share satisfies $C_k \le 1$ for nonnegative item revenues. -/
theorem cumRevenueShare_le_one {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (k : ℕ) :
    cumRevenueShare r k ≤ 1 := Optimization.prefixShare_le_one hr k
/-- Cumulative revenue share is monotone in $k$ for nonnegative item revenues. -/
theorem cumRevenueShare_mono {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) :
    Monotone (cumRevenueShare r) := Optimization.prefixShare_mono hr
/-- Cumulative revenue share strictly increases across a positive item when $0 < R$. -/
theorem cumRevenueShare_lt_succ {n k : ℕ} {r : Fin n → ℝ} (hk : k < n) (hrk : 0 < r ⟨k, hk⟩)
    (hR : 0 < totalRevenue r) : cumRevenueShare r k < cumRevenueShare r (k + 1) := by
  rw [cumRevenueShare_def, cumRevenueShare_def]
  exact div_lt_div_of_pos_right (cumRevenue_lt_succ hk hrk) hR

/-! ### Literal Piecewise Clauses vs. Repaired Total Sequential ABCD Classifier -/

/-- Literal class-`A` piecewise condition $(C_{i+1} \le t_a) \lor (C_i < t_a < C_{i+1})$. -/
def IsLiteralAClause {n : ℕ} (r : Fin n → ℝ) (ta : ℝ) (i : Fin n) : Prop :=
  cumRevenueShare r (i.1 + 1) ≤ ta ∨
    (cumRevenueShare r i.1 < ta ∧ ta < cumRevenueShare r (i.1 + 1))

/-- Literal class-`B` piecewise condition
$(t_a < C_i < C_{i+1} \le t_b) \lor (C_i < t_b < C_{i+1})$. -/
def IsLiteralBClause {n : ℕ} (r : Fin n → ℝ) (ta tb : ℝ) (i : Fin n) : Prop :=
  (ta < cumRevenueShare r i.1 ∧ cumRevenueShare r i.1 < cumRevenueShare r (i.1 + 1) ∧
      cumRevenueShare r (i.1 + 1) ≤ tb) ∨
    (cumRevenueShare r i.1 < tb ∧ tb < cumRevenueShare r (i.1 + 1))

/-- Literal class-`C` piecewise condition
$(t_b < C_i < C_{i+1} \le t_c) \lor (C_i < t_c < C_{i+1})$. -/
def IsLiteralCClause {n : ℕ} (r : Fin n → ℝ) (tb tc : ℝ) (i : Fin n) : Prop :=
  (tb < cumRevenueShare r i.1 ∧ cumRevenueShare r i.1 < cumRevenueShare r (i.1 + 1) ∧
      cumRevenueShare r (i.1 + 1) ≤ tc) ∨
    (cumRevenueShare r i.1 < tc ∧ tc < cumRevenueShare r (i.1 + 1))

/-- Literal class-`D` piecewise condition $t_c < C_i < C_{i+1}$. -/
def IsLiteralDClause {n : ℕ} (r : Fin n → ℝ) (tc : ℝ) (i : Fin n) : Prop :=
  tc < cumRevenueShare r i.1 ∧ cumRevenueShare r i.1 < cumRevenueShare r (i.1 + 1)

/-- Simp/grind unfolding equivalence for `IsLiteralAClause`. -/
@[simp, grind =]
theorem isLiteralAClause_iff {n : ℕ} (r : Fin n → ℝ) (ta : ℝ) (i : Fin n) :
    IsLiteralAClause r ta i ↔
      cumRevenueShare r (i.1 + 1) ≤ ta ∨
        (cumRevenueShare r i.1 < ta ∧ ta < cumRevenueShare r (i.1 + 1)) := by rfl

/-- Simp/grind unfolding equivalence for `IsLiteralBClause`. -/
@[simp, grind =]
theorem isLiteralBClause_iff {n : ℕ} (r : Fin n → ℝ) (ta tb : ℝ) (i : Fin n) :
    IsLiteralBClause r ta tb i ↔
      (ta < cumRevenueShare r i.1 ∧ cumRevenueShare r i.1 < cumRevenueShare r (i.1 + 1) ∧
          cumRevenueShare r (i.1 + 1) ≤ tb) ∨
        (cumRevenueShare r i.1 < tb ∧ tb < cumRevenueShare r (i.1 + 1)) := by rfl

/-- Simp/grind unfolding equivalence for `IsLiteralCClause`. -/
@[simp, grind =]
theorem isLiteralCClause_iff {n : ℕ} (r : Fin n → ℝ) (tb tc : ℝ) (i : Fin n) :
    IsLiteralCClause r tb tc i ↔
      (tb < cumRevenueShare r i.1 ∧ cumRevenueShare r i.1 < cumRevenueShare r (i.1 + 1) ∧
          cumRevenueShare r (i.1 + 1) ≤ tc) ∨
        (cumRevenueShare r i.1 < tc ∧ tc < cumRevenueShare r (i.1 + 1)) := by rfl

/-- Simp/grind unfolding equivalence for `IsLiteralDClause`. -/
@[simp, grind =]
theorem isLiteralDClause_iff {n : ℕ} (r : Fin n → ℝ) (tc : ℝ) (i : Fin n) :
    IsLiteralDClause r tc i ↔
      tc < cumRevenueShare r i.1 ∧ cumRevenueShare r i.1 < cumRevenueShare r (i.1 + 1) := by rfl

/-- Total sequential `ABCD` item classifier, recalled from `Optimization.abcdClassify`. -/
public noncomputable abbrev abcdClass {n : ℕ} (r : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    ABCDClass :=
  Optimization.abcdClassify r ta tb tc i

/-- Definitional unfolding of `abcdClass`. -/
theorem abcdClass_def {n : ℕ} (r : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    abcdClass r ta tb tc i =
      if cumRevenueShare r i.1 < ta then .classA
      else if cumRevenueShare r i.1 < tb then .classB
      else if cumRevenueShare r i.1 < tc then .classC
      else .classD :=
  Optimization.abcdClassify_def r ta tb tc i

/-- `abcdClass` assigns `.classA` iff the preceding cumulative share satisfies $C_i < t_a$. -/
theorem abcdClass_eq_classA_iff {n : ℕ} (r : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    abcdClass r ta tb tc i = .classA ↔ cumRevenueShare r i.1 < ta :=
  Optimization.abcdClassify_eq_tierA_iff r ta tb tc i

/-- `abcdClass` assigns `.classB` iff $t_a \le C_i < t_b$. -/
theorem abcdClass_eq_classB_iff {n : ℕ} (r : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    abcdClass r ta tb tc i = .classB ↔
      ta ≤ cumRevenueShare r i.1 ∧ cumRevenueShare r i.1 < tb :=
  Optimization.abcdClassify_eq_tierB_iff r ta tb tc i

/-- When $t_a \le t_b$, `abcdClass` assigns `.classC` iff $t_b \le C_i < t_c$. -/
theorem abcdClass_eq_classC_iff {n : ℕ} (r : Fin n → ℝ) {ta tb : ℝ} (hab : ta ≤ tb) (tc : ℝ)
    (i : Fin n) :
    abcdClass r ta tb tc i = .classC ↔
      tb ≤ cumRevenueShare r i.1 ∧ cumRevenueShare r i.1 < tc :=
  Optimization.abcdClassify_eq_tierC_iff r hab tc i

/-- When $t_a \le t_b \le t_c$, `abcdClass` assigns `.classD` iff $t_c \le C_i$. -/
theorem abcdClass_eq_classD_iff {n : ℕ} (r : Fin n → ℝ) {ta tb tc : ℝ} (hab : ta ≤ tb)
    (hbc : tb ≤ tc) (i : Fin n) :
    abcdClass r ta tb tc i = .classD ↔ tc ≤ cumRevenueShare r i.1 :=
  Optimization.abcdClassify_eq_tierD_iff r hab hbc i

/-- Class-`A` membership under `abcdClass` is invariant under changing $t_b$ and $t_c$. -/
theorem abcdClass_eq_classA_irrel {n : ℕ} (r : Fin n → ℝ) (ta tb tc tb' tc' : ℝ) (i : Fin n) :
    abcdClass r ta tb tc i = .classA ↔ abcdClass r ta tb' tc' i = .classA := by
  rw [abcdClass_eq_classA_iff, abcdClass_eq_classA_iff]

/-- On an item with strictly positive revenue in a positive-revenue portfolio, `IsLiteralAClause`
holds iff `abcdClass` assigns `.classA`. -/
theorem isLiteralAClause_iff_abcdClass_eq_classA {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ}
    {i : Fin n} (hri : 0 < r i) (hR : 0 < totalRevenue r) :
    IsLiteralAClause r ta i ↔ abcdClass r ta tb tc i = .classA := by
  have hlt := cumRevenueShare_lt_succ i.isLt hri hR
  rw [isLiteralAClause_iff, abcdClass_eq_classA_iff]
  constructor
  · rintro (hle | ⟨hprev, _⟩)
    · exact lt_of_lt_of_le hlt hle
    · exact hprev
  · intro hprev
    rcases le_or_gt (cumRevenueShare r (i.1 + 1)) ta with hle | hgt
    · exact Or.inl hle
    · exact Or.inr ⟨hprev, hgt⟩

/-! ### Counterexamples to Literal Piecewise Completeness and Disjointness -/

/-- Exact-threshold tie gap counterexample: for $r = (100, 90, 85, 70, 55)$ and thresholds
$(0.25, 0.65, 0.95)$, $C_1 = 0.25 = t_a$, so at `i = 1` all four literal clauses fail while
`abcdClass` assigns `.classB`. -/
theorem eq2_literal_gap_counterexample :
    let r : Fin 5 → ℝ := ![100, 90, 85, 70, 55]
    let i : Fin 5 := ⟨1, by omega⟩
    StrictAnti r ∧ (∀ j, 0 < r j) ∧ totalRevenue r = 400 ∧
      cumRevenueShare r 1 = 0.25 ∧ cumRevenueShare r 2 = 0.475 ∧
      ¬ IsLiteralAClause r 0.25 i ∧ ¬ IsLiteralBClause r 0.25 0.65 i ∧
      ¬ IsLiteralCClause r 0.65 0.95 i ∧ ¬ IsLiteralDClause r 0.95 i ∧
      abcdClass r 0.25 0.65 0.95 i = .classB := by
  dsimp only
  set r : Fin 5 → ℝ := ![100, 90, 85, 70, 55]
  have hc1 : cumRevenue r 1 = 100 := by
    rw [cumRevenue_succ (by omega), cumRevenue_zero]; norm_num [r]
  have hc2 : cumRevenue r 2 = 190 := by rw [cumRevenue_succ (by omega), hc1]; norm_num [r]
  have hc3 : cumRevenue r 3 = 275 := by rw [cumRevenue_succ (by omega), hc2]; norm_num [r]
  have hc4 : cumRevenue r 4 = 345 := by rw [cumRevenue_succ (by omega), hc3]; norm_num [r]
  have hc5 : cumRevenue r 5 = 400 := by rw [cumRevenue_succ (by omega), hc4]; norm_num [r]
  have hR : totalRevenue r = 400 := by rw [← cumRevenue_self r, hc5]
  have hs1 : cumRevenueShare r 1 = 0.25 := by rw [cumRevenueShare_def, hc1, hR]; norm_num
  have hs2 : cumRevenueShare r 2 = 0.475 := by rw [cumRevenueShare_def, hc2, hR]; norm_num
  refine ⟨?_, ?_, hR, hs1, hs2, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;>
      first | exact absurd hab (by decide) | norm_num [r]
  · intro j; fin_cases j <;> norm_num [r]
  · rw [isLiteralAClause_iff]; change ¬ (cumRevenueShare r 2 ≤ 0.25 ∨ _); rw [hs1, hs2]; norm_num
  · rw [isLiteralBClause_iff]; change ¬ ((0.25 < cumRevenueShare r 1 ∧ _) ∨ _); rw [hs1, hs2]
    norm_num
  · rw [isLiteralCClause_iff]; change ¬ ((0.65 < cumRevenueShare r 1 ∧ _) ∨ _); rw [hs1, hs2]
    norm_num
  · rw [isLiteralDClause_iff]; change ¬ (0.95 < cumRevenueShare r 1 ∧ _); rw [hs1, hs2]; norm_num
  · rw [abcdClass_eq_classB_iff]
    change 0.25 ≤ cumRevenueShare r 1 ∧ cumRevenueShare r 1 < 0.65; rw [hs1]; norm_num

/-- Multi-threshold straddle overlap counterexample: for $r = (70, 15, 10, 5)$ and thresholds
$(0.25, 0.65, 0.95)$, `i = 0` straddles both $t_a$ and $t_b$, satisfying both `IsLiteralAClause`
and `IsLiteralBClause` while `abcdClass` assigns `.classA`. -/
theorem eq2_literal_overlap_counterexample :
    let r : Fin 4 → ℝ := ![70, 15, 10, 5]
    let i : Fin 4 := ⟨0, by omega⟩
    StrictAnti r ∧ (∀ j, 0 < r j) ∧ totalRevenue r = 100 ∧
      cumRevenueShare r 0 = 0 ∧ cumRevenueShare r 1 = 0.70 ∧
      IsLiteralAClause r 0.25 i ∧ IsLiteralBClause r 0.25 0.65 i ∧
      abcdClass r 0.25 0.65 0.95 i = .classA := by
  dsimp only
  set r : Fin 4 → ℝ := ![70, 15, 10, 5]
  have hc1 : cumRevenue r 1 = 70 := by
    rw [cumRevenue_succ (by omega), cumRevenue_zero]; norm_num [r]
  have hc2 : cumRevenue r 2 = 85 := by rw [cumRevenue_succ (by omega), hc1]; norm_num [r]
  have hc3 : cumRevenue r 3 = 95 := by rw [cumRevenue_succ (by omega), hc2]; norm_num [r]
  have hc4 : cumRevenue r 4 = 100 := by rw [cumRevenue_succ (by omega), hc3]; norm_num [r]
  have hR : totalRevenue r = 100 := by rw [← cumRevenue_self r, hc4]
  have hs0 : cumRevenueShare r 0 = 0 := cumRevenueShare_zero r
  have hs1 : cumRevenueShare r 1 = 0.70 := by rw [cumRevenueShare_def, hc1, hR]; norm_num
  refine ⟨?_, ?_, hR, hs0, hs1, ?_, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;>
      first | exact absurd hab (by decide) | norm_num [r]
  · intro j; fin_cases j <;> norm_num [r]
  · rw [isLiteralAClause_iff]; change cumRevenueShare r 1 ≤ 0.25 ∨ _; rw [hs0, hs1]; norm_num
  · rw [isLiteralBClause_iff]; change _ ∨ (cumRevenueShare r 0 < 0.65 ∧ _); rw [hs0, hs1]; norm_num
  · rw [abcdClass_eq_classA_iff]; change cumRevenueShare r 0 < 0.25; rw [hs0]; norm_num

/-! ### Exact Agreement in the Tie-Free Single-Straddle Regime -/

/-- In the tie-free single-straddle regime ($C_i \ne t_a$, $C_{i+1} - C_i \le t_b - t_a$),
`IsLiteralBClause` agrees with `abcdClass r ta tb tc i = .classB`. -/
theorem isLiteralBClause_iff_abcdClass_eq_classB {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ}
    {i : Fin n} (hri : 0 < r i) (hR : 0 < totalRevenue r) (htieA : cumRevenueShare r i.1 ≠ ta)
    (hstepAB : cumRevenueShare r (i.1 + 1) - cumRevenueShare r i.1 ≤ tb - ta) :
    IsLiteralBClause r ta tb i ↔ abcdClass r ta tb tc i = .classB := by
  have hlt := cumRevenueShare_lt_succ i.isLt hri hR
  rw [isLiteralBClause_iff, abcdClass_eq_classB_iff]
  constructor
  · rintro (⟨hta, _, hle⟩ | ⟨hprev, hgt⟩)
    · exact ⟨le_of_lt hta, lt_of_lt_of_le hlt hle⟩
    · exact ⟨by linarith, hprev⟩
  · rintro ⟨hta, htb⟩
    have hta_lt : ta < cumRevenueShare r i.1 := lt_of_le_of_ne hta htieA.symm
    rcases le_or_gt (cumRevenueShare r (i.1 + 1)) tb with hle | hgt
    · exact Or.inl ⟨hta_lt, hlt, hle⟩
    · exact Or.inr ⟨htb, hgt⟩

/-- In the tie-free single-straddle regime ($t_a \le t_b$, $C_i \ne t_b$,
$C_{i+1} - C_i \le t_c - t_b$), `IsLiteralCClause` agrees with
`abcdClass r ta tb tc i = .classC`. -/
theorem isLiteralCClause_iff_abcdClass_eq_classC {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ}
    {i : Fin n} (hri : 0 < r i) (hR : 0 < totalRevenue r) (hab : ta ≤ tb)
    (htieB : cumRevenueShare r i.1 ≠ tb)
    (hstepBC : cumRevenueShare r (i.1 + 1) - cumRevenueShare r i.1 ≤ tc - tb) :
    IsLiteralCClause r tb tc i ↔ abcdClass r ta tb tc i = .classC := by
  have hlt := cumRevenueShare_lt_succ i.isLt hri hR
  rw [isLiteralCClause_iff, abcdClass_eq_classC_iff r hab tc i]
  constructor
  · rintro (⟨htb, _, hle⟩ | ⟨hprev, hgt⟩)
    · exact ⟨le_of_lt htb, lt_of_lt_of_le hlt hle⟩
    · exact ⟨by linarith, hprev⟩
  · rintro ⟨htb, htc⟩
    have htb_lt : tb < cumRevenueShare r i.1 := lt_of_le_of_ne htb htieB.symm
    rcases le_or_gt (cumRevenueShare r (i.1 + 1)) tc with hle | hgt
    · exact Or.inl ⟨htb_lt, hlt, hle⟩
    · exact Or.inr ⟨htc, hgt⟩

/-- When $C_i \ne t_c$ and $t_a \le t_b \le t_c$, `IsLiteralDClause` agrees with
`abcdClass r ta tb tc i = .classD`. -/
theorem isLiteralDClause_iff_abcdClass_eq_classD {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ}
    {i : Fin n} (hri : 0 < r i) (hR : 0 < totalRevenue r) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (htieC : cumRevenueShare r i.1 ≠ tc) :
    IsLiteralDClause r tc i ↔ abcdClass r ta tb tc i = .classD := by
  have hlt := cumRevenueShare_lt_succ i.isLt hri hR
  rw [isLiteralDClause_iff, abcdClass_eq_classD_iff r hab hbc i]
  constructor
  · rintro ⟨htc, _⟩; exact le_of_lt htc
  · intro htc; exact ⟨lt_of_le_of_ne htc htieC.symm, hlt⟩

/-- In the tie-free single-straddle regime ($0 < r_i$, $0 < R$, $t_a < t_b < t_c$,
$C_i \notin \{t_a, t_b, t_c\}$, and $C_{i+1} - C_i \le \min(t_b - t_a, t_c - t_b)$), the four
literal clauses are exhaustive, pairwise mutually exclusive, and individually equivalent to
`abcdClass r ta tb tc i`. -/
theorem literalClauses_agree_with_abcdClass {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ} {i : Fin n}
    (hri : 0 < r i) (hR : 0 < totalRevenue r) (hab : ta < tb) (hbc : tb < tc)
    (htie : cumRevenueShare r i.1 ∉ ({ta, tb, tc} : Set ℝ))
    (hstep : cumRevenueShare r (i.1 + 1) - cumRevenueShare r i.1 ≤ min (tb - ta) (tc - tb)) :
    (IsLiteralAClause r ta i ↔ abcdClass r ta tb tc i = .classA) ∧
      (IsLiteralBClause r ta tb i ↔ abcdClass r ta tb tc i = .classB) ∧
      (IsLiteralCClause r tb tc i ↔ abcdClass r ta tb tc i = .classC) ∧
      (IsLiteralDClause r tc i ↔ abcdClass r ta tb tc i = .classD) ∧
      (IsLiteralAClause r ta i ∨ IsLiteralBClause r ta tb i ∨
        IsLiteralCClause r tb tc i ∨ IsLiteralDClause r tc i) ∧
      ¬ (IsLiteralAClause r ta i ∧ IsLiteralBClause r ta tb i) ∧
      ¬ (IsLiteralAClause r ta i ∧ IsLiteralCClause r tb tc i) ∧
      ¬ (IsLiteralAClause r ta i ∧ IsLiteralDClause r tc i) ∧
      ¬ (IsLiteralBClause r ta tb i ∧ IsLiteralCClause r tb tc i) ∧
      ¬ (IsLiteralBClause r ta tb i ∧ IsLiteralDClause r tc i) ∧
      ¬ (IsLiteralCClause r tb tc i ∧ IsLiteralDClause r tc i) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htie
  rcases htie with ⟨htieA, htieB, htieC⟩
  rcases le_min_iff.mp hstep with ⟨hstepAB, hstepBC⟩
  have hA := isLiteralAClause_iff_abcdClass_eq_classA (ta := ta) (tb := tb) (tc := tc) hri hR
  have hB := isLiteralBClause_iff_abcdClass_eq_classB (tc := tc) hri hR htieA hstepAB
  have hC :=
    isLiteralCClause_iff_abcdClass_eq_classC (ta := ta) hri hR (le_of_lt hab) htieB hstepBC
  have hD := isLiteralDClause_iff_abcdClass_eq_classD hri hR (le_of_lt hab) (le_of_lt hbc) htieC
  refine ⟨hA, hB, hC, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA, hB, hC, hD]; cases abcdClass r ta tb tc i <;> simp
  · rw [hA, hB]; rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  · rw [hA, hC]; rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  · rw [hA, hD]; rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  · rw [hB, hC]; rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  · rw [hB, hD]; rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  · rw [hC, hD]; rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)

/-! ### Edge-Case Guarantees, Monotonicity, Prefix Property, and Class-A Share Bound -/

/-- In a nonempty antitone portfolio with strictly positive total revenue, $r_0 > 0$. -/
theorem pos_zero_of_antitone_totalRevenue_pos {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n)
    (hanti : Antitone r) (hR : 0 < totalRevenue r) : 0 < r ⟨0, hn⟩ := by
  by_contra hle; push Not at hle
  have hall : ∀ i : Fin n, r i ≤ 0 := fun i ↦
    (hanti (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans hle
  have hsum : totalRevenue r ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
  linarith

/-- Whenever $0 < n$ and $0 < t_a$, the first item (`⟨0, hn⟩`) is classified as `.classA`. -/
theorem abcdClass_zero_eq_classA {n : ℕ} (r : Fin n → ℝ) {ta : ℝ} (tb tc : ℝ) (hn : 0 < n)
    (hta : 0 < ta) : abcdClass r ta tb tc ⟨0, hn⟩ = .classA :=
  Optimization.abcdClassify_eq_tierA_of_val_zero r hta tb tc rfl

/-- Every nonempty portfolio with $0 < t_a$ contains at least one `.classA` item. -/
theorem classA_nonempty {n : ℕ} (r : Fin n → ℝ) {ta : ℝ} (tb tc : ℝ) (hn : 0 < n)
    (hta : 0 < ta) :
    (Finset.univ.filter fun i : Fin n ↦ abcdClass r ta tb tc i = .classA).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, abcdClass_zero_eq_classA r tb tc hn hta⟩⟩

/-- In a nonempty antitone portfolio with $0 < R$ and $0 < t_a$, the first item is positive and
assigned `.classA`. -/
theorem first_item_pos_and_classA_of_antitone {n : ℕ} {r : Fin n → ℝ} {ta : ℝ} (tb tc : ℝ)
    (hn : 0 < n) (hanti : Antitone r) (hR : 0 < totalRevenue r) (hta : 0 < ta) :
    0 < r ⟨0, hn⟩ ∧ abcdClass r ta tb tc ⟨0, hn⟩ = .classA :=
  ⟨pos_zero_of_antitone_totalRevenue_pos hn hanti hR, abcdClass_zero_eq_classA r tb tc hn hta⟩

/-- First inline edge-case illustration: when $C_1 = 0.4$ and $t_a = 0.25$, the first item is
assigned `.classA` under both `IsLiteralAClause` and `abcdClass`. -/
theorem first_item_classA_of_share_zero_point_four {n : ℕ} {r : Fin n → ℝ} (tb tc : ℝ)
    (hn : 0 < n) (hC1 : cumRevenueShare r 1 = 0.4) :
    IsLiteralAClause r 0.25 ⟨0, hn⟩ ∧ abcdClass r 0.25 tb tc ⟨0, hn⟩ = .classA := by
  have hcls : abcdClass r 0.25 tb tc ⟨0, hn⟩ = .classA :=
    abcdClass_zero_eq_classA r tb tc hn (by norm_num)
  have hlit : IsLiteralAClause r 0.25 ⟨0, hn⟩ := by
    rw [isLiteralAClause_iff]
    change cumRevenueShare r 1 ≤ 0.25 ∨ (cumRevenueShare r 0 < 0.25 ∧ 0.25 < cumRevenueShare r 1)
    rw [cumRevenueShare_zero, hC1]; norm_num
  exact ⟨hlit, hcls⟩

/-- Explicit standing-hypothesis non-vacuity witness for
`first_item_classA_of_share_zero_point_four`: $r = (40, 30, 20, 10)$ is strictly decreasing and
positive with $C_1 = 0.4$. -/
theorem first_item_classA_of_share_zero_point_four_witness (tb tc : ℝ) :
    let r : Fin 4 → ℝ := ![40, 30, 20, 10]
    StrictAnti r ∧ Antitone r ∧ (∀ i, 0 < r i) ∧ cumRevenueShare r 1 = 0.4 ∧
      IsLiteralAClause r 0.25 ⟨0, by omega⟩ ∧ abcdClass r 0.25 tb tc ⟨0, by omega⟩ = .classA := by
  dsimp only
  set r : Fin 4 → ℝ := ![40, 30, 20, 10]
  have hs : StrictAnti r := by
    intro a b hab; fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;>
      first | exact absurd hab (by decide) | norm_num [r]
  have hpos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hC1 : cumRevenueShare r 1 = 0.4 := by
    rw [cumRevenueShare_def, cumRevenue_one r (by omega), totalRevenue_def, Fin.sum_univ_four]
    norm_num [r]
  exact ⟨hs, hs.antitone, hpos, hC1,
    first_item_classA_of_share_zero_point_four tb tc (by omega) hC1⟩

/-- Any item straddling $t_a$ ($C_i < t_a < C_{i+1}$) satisfies `IsLiteralAClause` and is
pulled into `.classA`. -/
theorem abcdClass_of_straddle_ta {n : ℕ} {r : Fin n → ℝ} {ta : ℝ} (tb tc : ℝ) {i : Fin n}
    (hprev : cumRevenueShare r i.1 < ta) (hcurr : ta < cumRevenueShare r (i.1 + 1)) :
    IsLiteralAClause r ta i ∧ abcdClass r ta tb tc i = .classA :=
  ⟨Or.inr ⟨hprev, hcurr⟩, (abcdClass_eq_classA_iff r ta tb tc i).mpr hprev⟩

/-- Any item straddling $t_b$ with $t_a \le C_i < t_b < C_{i+1}$ satisfies `IsLiteralBClause` and
is pulled into `.classB`. -/
theorem abcdClass_of_straddle_tb {n : ℕ} {r : Fin n → ℝ} {ta tb : ℝ} (tc : ℝ) {i : Fin n}
    (hta : ta ≤ cumRevenueShare r i.1) (hprev : cumRevenueShare r i.1 < tb)
    (hcurr : tb < cumRevenueShare r (i.1 + 1)) :
    IsLiteralBClause r ta tb i ∧ abcdClass r ta tb tc i = .classB :=
  ⟨Or.inr ⟨hprev, hcurr⟩, (abcdClass_eq_classB_iff r ta tb tc i).mpr ⟨hta, hprev⟩⟩

/-- Any item straddling $t_b$ ($C_i < t_b < C_{i+1}$) receives priority at least `.classB`. -/
theorem abcdClass_le_classB_of_straddle_tb {n : ℕ} {r : Fin n → ℝ} (ta : ℝ) {tb : ℝ} (tc : ℝ)
    {i : Fin n} (hprev : cumRevenueShare r i.1 < tb)
    (hcurr : tb < cumRevenueShare r (i.1 + 1)) :
    abcdClass r ta tb tc i ≤ .classB := by
  rcases lt_or_ge (cumRevenueShare r i.1) ta with hltA | hgeA
  · rw [(abcdClass_eq_classA_iff r ta tb tc i).mpr hltA]; exact ABCDClass.classA_le .classB
  · rw [(abcdClass_of_straddle_tb tc hgeA hprev hcurr).2]

/-- Any item straddling $t_c$ with $t_a \le t_b \le C_i < t_c < C_{i+1}$ satisfies
`IsLiteralCClause` and is pulled into `.classC`. -/
theorem abcdClass_of_straddle_tc {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ} {i : Fin n}
    (hab : ta ≤ tb) (htb : tb ≤ cumRevenueShare r i.1) (hprev : cumRevenueShare r i.1 < tc)
    (hcurr : tc < cumRevenueShare r (i.1 + 1)) :
    IsLiteralCClause r tb tc i ∧ abcdClass r ta tb tc i = .classC :=
  ⟨Or.inr ⟨hprev, hcurr⟩, (abcdClass_eq_classC_iff r hab tc i).mpr ⟨htb, hprev⟩⟩

/-- Second inline edge-case illustration: when $C_8 = 0.23$, $C_9 = 0.26$, and $t_a = 0.25$,
the ninth item (`⟨8, h9⟩`) is assigned `.classA` under both `IsLiteralAClause` and `abcdClass`. -/
theorem ninth_item_classA_of_straddle_example {n : ℕ} {r : Fin n → ℝ} (tb tc : ℝ) (h9 : 8 < n)
    (hC8 : cumRevenueShare r 8 = 0.23) (hC9 : cumRevenueShare r 9 = 0.26) :
    IsLiteralAClause r 0.25 ⟨8, h9⟩ ∧ abcdClass r 0.25 tb tc ⟨8, h9⟩ = .classA := by
  have hprev : cumRevenueShare r (⟨8, h9⟩ : Fin n).1 < 0.25 := by
    change cumRevenueShare r 8 < 0.25; linarith
  have hcurr : 0.25 < cumRevenueShare r ((⟨8, h9⟩ : Fin n).1 + 1) := by
    change 0.25 < cumRevenueShare r 9; linarith
  exact abcdClass_of_straddle_ta tb tc hprev hcurr

/-- Explicit positive-portfolio witness for `ninth_item_classA_of_straddle_example`:
$r = (3, 3, 3, 3, 3, 3, 3, 2, 3, 74)$ has strictly positive items, $C_8 = 0.23$, and
$C_9 = 0.26$. -/
theorem ninth_item_classA_of_straddle_example_witness (tb tc : ℝ) :
    let r : Fin 10 → ℝ := ![3, 3, 3, 3, 3, 3, 3, 2, 3, 74]
    (∀ i, 0 < r i) ∧ cumRevenueShare r 8 = 0.23 ∧ cumRevenueShare r 9 = 0.26 ∧
      IsLiteralAClause r 0.25 ⟨8, by omega⟩ ∧ abcdClass r 0.25 tb tc ⟨8, by omega⟩ = .classA := by
  dsimp only
  set r : Fin 10 → ℝ := ![3, 3, 3, 3, 3, 3, 3, 2, 3, 74]
  have hpos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hc1 : cumRevenue r 1 = 3 := by rw [cumRevenue_succ (by omega), cumRevenue_zero]; norm_num [r]
  have hc2 : cumRevenue r 2 = 6 := by rw [cumRevenue_succ (by omega), hc1]; norm_num [r]
  have hc3 : cumRevenue r 3 = 9 := by rw [cumRevenue_succ (by omega), hc2]; norm_num [r]
  have hc4 : cumRevenue r 4 = 12 := by rw [cumRevenue_succ (by omega), hc3]; norm_num [r]
  have hc5 : cumRevenue r 5 = 15 := by rw [cumRevenue_succ (by omega), hc4]; norm_num [r]
  have hc6 : cumRevenue r 6 = 18 := by rw [cumRevenue_succ (by omega), hc5]; norm_num [r]
  have hc7 : cumRevenue r 7 = 21 := by rw [cumRevenue_succ (by omega), hc6]; norm_num [r]
  have hc8 : cumRevenue r 8 = 23 := by rw [cumRevenue_succ (by omega), hc7]; norm_num [r]
  have hc9 : cumRevenue r 9 = 26 := by rw [cumRevenue_succ (by omega), hc8]; norm_num [r]
  have hc10 : cumRevenue r 10 = 100 := by rw [cumRevenue_succ (by omega), hc9]; norm_num [r]
  have hR : totalRevenue r = 100 := by rw [← cumRevenue_self r, hc10]
  have hs8 : cumRevenueShare r 8 = 0.23 := by rw [cumRevenueShare_def, hc8, hR]; norm_num
  have hs9 : cumRevenueShare r 9 = 0.26 := by rw [cumRevenueShare_def, hc9, hR]; norm_num
  exact ⟨hpos, hs8, hs9, ninth_item_classA_of_straddle_example tb tc (by omega) hs8 hs9⟩

/-- In any antitone portfolio with positive total revenue, $k (C_{k+1} - C_k) \le C_k$
(i.e. $C_{k+1} - C_k \le C_k / k$). -/
theorem cumRevenueShare_succ_sub_le_div_of_antitone {n k : ℕ} {r : Fin n → ℝ} (hk : k < n)
    (hanti : Antitone r) (hR : 0 < totalRevenue r) :
    (k : ℝ) * (cumRevenueShare r (k + 1) - cumRevenueShare r k) ≤ cumRevenueShare r k := by
  have hsum_le : (k : ℝ) * r ⟨k, hk⟩ ≤ cumRevenue r k := by
    rw [cumRevenue_def]
    have hmap : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) =
        Finset.univ.map (Fin.castLEEmb (Nat.le_of_lt hk)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    have hconst : (k : ℝ) * r ⟨k, hk⟩ =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), r ⟨k, hk⟩ := by
      rw [Finset.sum_const, hmap, Finset.card_map, Finset.card_fin, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum fun i hi ↦
      hanti (Fin.mk_le_mk.mpr (Nat.le_of_lt (Finset.mem_filter.mp hi).2))
  rw [cumRevenueShare_succ hk, add_sub_cancel_left, cumRevenueShare_def,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hR]
  exact hsum_le

/-- `Antitone r` prevents $C_8 = 0.23, C_9 = 0.26$, since $C_9 - C_8 \le C_8 / 8 = 0.02875$. -/
theorem not_antitone_of_share_zero_point_two_three_two_six {n : ℕ} {r : Fin n → ℝ} (h9 : 8 < n)
    (hanti : Antitone r) (hR : 0 < totalRevenue r) (hC8 : cumRevenueShare r 8 = 0.23) :
    cumRevenueShare r 9 ≠ 0.26 := by
  have hbound := cumRevenueShare_succ_sub_le_div_of_antitone h9 hanti hR
  rw [hC8] at hbound; norm_num at hbound; linarith

/-- For nonnegative item revenues, `abcdClass` is monotone in the item index. -/
theorem abcdClass_mono {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (ta tb tc : ℝ) :
    Monotone (abcdClass r ta tb tc) :=
  Optimization.abcdClassify_mono hr ta tb tc

/-- Downward-closure of `.classA` for any nonnegative portfolio. -/
theorem abcdClass_eq_classA_of_le {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ} (hr : ∀ k, 0 ≤ r k)
    {i j : Fin n} (hij : i ≤ j) (hj : abcdClass r ta tb tc j = .classA) :
    abcdClass r ta tb tc i = .classA := by
  have hmono := abcdClass_mono hr ta tb tc hij
  rw [hj] at hmono
  exact le_antisymm hmono (ABCDClass.classA_le _)

/-- When $t_a \le C_1$ in a positive portfolio with $0 < t_a$, `.classA` is `{⟨0, hn⟩}`. -/
theorem abcdClass_eq_classA_iff_eq_zero {n : ℕ} {r : Fin n → ℝ} {ta : ℝ} (tb tc : ℝ)
    (hn : 0 < n) (hr : ∀ i, 0 < r i) (hta : 0 < ta) (hC1 : ta ≤ cumRevenueShare r 1)
    (i : Fin n) :
    abcdClass r ta tb tc i = .classA ↔ i = ⟨0, hn⟩ := by
  constructor
  · intro hiA
    have hprev : cumRevenueShare r i.1 < ta := (abcdClass_eq_classA_iff r ta tb tc i).mp hiA
    by_contra hne
    have hpos : 1 ≤ i.1 := by have : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0); omega
    have hge : ta ≤ cumRevenueShare r i.1 :=
      hC1.trans (cumRevenueShare_mono (fun k ↦ le_of_lt (hr k)) hpos)
    linarith
  · rintro rfl; exact abcdClass_zero_eq_classA r tb tc hn hta

/-- For any nonnegative portfolio, `.classA` items form a contiguous prefix of `Fin n`. -/
theorem mem_filter_classA_iff_lt_card {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ}
    (hr : ∀ k, 0 ≤ r k) (i : Fin n) :
    abcdClass r ta tb tc i = .classA ↔
      (i : ℕ) < (Finset.univ.filter fun j : Fin n ↦ abcdClass r ta tb tc j = .classA).card := by
  have hfilt := Optimization.tierA_filter_eq_filter_lt hr ta tb tc
  simpa [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp hfilt i

/-- Total revenue of `.classA` items equals `cumRevenue r kA` where `kA` is the `.classA` count. -/
theorem sum_classA_eq_cumRevenue {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ} (hr : ∀ k, 0 ≤ r k) :
    (∑ i : Fin n with abcdClass r ta tb tc i = .classA, r i) =
      cumRevenue r (Finset.univ.filter fun j : Fin n ↦ abcdClass r ta tb tc j = .classA).card :=
  Optimization.sum_tierA_eq_prefixSum hr ta tb tc

/-- Class-`A` cumulative revenue share guarantee: for nonnegative `r` with $0 < R$ and
$t_a \le 1$, `.classA` items capture at least a $t_a$ fraction of total revenue. -/
theorem classA_revenue_share_ge {n : ℕ} {r : Fin n → ℝ} {ta : ℝ} (tb tc : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hR : 0 < totalRevenue r) (hta : ta ≤ 1) :
    ta ≤ (∑ i : Fin n with abcdClass r ta tb tc i = .classA, r i) / totalRevenue r :=
  Optimization.sum_tierA_div_sum_ge r tb tc hr hR hta

/-- Specialization of `classA_revenue_share_ge` to nonempty strictly positive portfolios. -/
theorem classA_revenue_share_ge_of_pos {n : ℕ} {r : Fin n → ℝ} {ta : ℝ} (tb tc : ℝ)
    (hn : 0 < n) (hr : ∀ i, 0 < r i) (hta : ta ≤ 1) :
    ta ≤ (∑ i : Fin n with abcdClass r ta tb tc i = .classA, r i) / totalRevenue r :=
  classA_revenue_share_ge tb tc (fun i ↦ le_of_lt (hr i)) (totalRevenue_pos_of_pos hn hr) hta

/-! ### Verification of the 10-Item Benchmark Portfolio -/

/-- The 10-item arithmetic benchmark revenue vector $(100, 90, 80, 70, 60, 50, 40, 30, 20, 10)$. -/
def table1Revenue : Fin 10 → ℝ := ![100, 90, 80, 70, 60, 50, 40, 30, 20, 10]
/-- Definitional unfolding of `table1Revenue`. -/
theorem table1Revenue_def :
    table1Revenue = ![100, 90, 80, 70, 60, 50, 40, 30, 20, 10] := by rfl
/-- Linear formula $r_i = 100 - 10 i$ for the 10-item benchmark portfolio. -/
theorem table1Revenue_apply (i : Fin 10) : table1Revenue i = 100 - 10 * (i : ℝ) := by
  fin_cases i <;> norm_num [table1Revenue_def]
/-- `table1Revenue` is strictly decreasing. -/
theorem table1Revenue_strictAnti : StrictAnti table1Revenue := by
  intro i j hij; rw [table1Revenue_apply, table1Revenue_apply]
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith
/-- Every item in `table1Revenue` has strictly positive revenue. -/
theorem table1Revenue_pos (i : Fin 10) : 0 < table1Revenue i := by
  rw [table1Revenue_apply]; have hi : (i : ℝ) < 10 := Nat.cast_lt.mpr i.isLt; linarith

/-- Exact prefix cumulative revenues `cumRevenue table1Revenue k` for $k = 1, \dots, 10$. -/
theorem cumRevenue_table1Revenue :
    cumRevenue table1Revenue 1 = 100 ∧ cumRevenue table1Revenue 2 = 190 ∧
      cumRevenue table1Revenue 3 = 270 ∧ cumRevenue table1Revenue 4 = 340 ∧
      cumRevenue table1Revenue 5 = 400 ∧ cumRevenue table1Revenue 6 = 450 ∧
      cumRevenue table1Revenue 7 = 490 ∧ cumRevenue table1Revenue 8 = 520 ∧
      cumRevenue table1Revenue 9 = 540 ∧ cumRevenue table1Revenue 10 = 550 := by
  set r := table1Revenue
  have hc1 : cumRevenue r 1 = 100 := by
    rw [cumRevenue_succ (by omega), cumRevenue_zero]; norm_num [r, table1Revenue_def]
  have hc2 : cumRevenue r 2 = 190 := by
    rw [cumRevenue_succ (by omega), hc1]; norm_num [r, table1Revenue_def]
  have hc3 : cumRevenue r 3 = 270 := by
    rw [cumRevenue_succ (by omega), hc2]; norm_num [r, table1Revenue_def]
  have hc4 : cumRevenue r 4 = 340 := by
    rw [cumRevenue_succ (by omega), hc3]; norm_num [r, table1Revenue_def]
  have hc5 : cumRevenue r 5 = 400 := by
    rw [cumRevenue_succ (by omega), hc4]; norm_num [r, table1Revenue_def]
  have hc6 : cumRevenue r 6 = 450 := by
    rw [cumRevenue_succ (by omega), hc5]; norm_num [r, table1Revenue_def]
  have hc7 : cumRevenue r 7 = 490 := by
    rw [cumRevenue_succ (by omega), hc6]; norm_num [r, table1Revenue_def]
  have hc8 : cumRevenue r 8 = 520 := by
    rw [cumRevenue_succ (by omega), hc7]; norm_num [r, table1Revenue_def]
  have hc9 : cumRevenue r 9 = 540 := by
    rw [cumRevenue_succ (by omega), hc8]; norm_num [r, table1Revenue_def]
  have hc10 : cumRevenue r 10 = 550 := by
    rw [cumRevenue_succ (by omega), hc9]; norm_num [r, table1Revenue_def]
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩

/-- Total revenue of `table1Revenue` equals $550$. -/
@[simp]
theorem totalRevenue_table1Revenue : totalRevenue table1Revenue = 550 := by
  rw [← cumRevenue_self table1Revenue, cumRevenue_table1Revenue.2.2.2.2.2.2.2.2.2]

/-- In `table1Revenue`, Items 2, 5, and 9 straddle $t_a = 0.25$, $t_b = 0.65$, and $t_c = 0.95$. -/
theorem table1Revenue_straddles :
    (cumRevenueShare table1Revenue 1 < 0.25 ∧ 0.25 < cumRevenueShare table1Revenue 2) ∧
      (cumRevenueShare table1Revenue 4 < 0.65 ∧ 0.65 < cumRevenueShare table1Revenue 5) ∧
      (cumRevenueShare table1Revenue 8 < 0.95 ∧ 0.95 < cumRevenueShare table1Revenue 9) := by
  rcases cumRevenue_table1Revenue with ⟨hc1, hc2, _, hc4, hc5, _, _, hc8, hc9, _⟩
  simp only [cumRevenueShare_def, totalRevenue_table1Revenue, hc1, hc2, hc4, hc5, hc8, hc9]
  norm_num

private lemma eval_classA {n : ℕ} {r : Fin n → ℝ} {ta tb tc v R : ℝ} {i : Fin n}
    (hc : cumRevenue r i.1 = v) (hR : totalRevenue r = R) (hlt : v / R < ta) :
    abcdClass r ta tb tc i = .classA := by
  rw [abcdClass_eq_classA_iff, cumRevenueShare_def, hc, hR]; exact hlt

private lemma eval_classB {n : ℕ} {r : Fin n → ℝ} {ta tb tc v R : ℝ} {i : Fin n}
    (hc : cumRevenue r i.1 = v) (hR : totalRevenue r = R) (hlo : ta ≤ v / R) (hhi : v / R < tb) :
    abcdClass r ta tb tc i = .classB := by
  rw [abcdClass_eq_classB_iff, cumRevenueShare_def, hc, hR]; exact ⟨hlo, hhi⟩

private lemma eval_classC {n : ℕ} {r : Fin n → ℝ} {ta tb tc v R : ℝ} {i : Fin n}
    (hab : ta ≤ tb) (hc : cumRevenue r i.1 = v) (hR : totalRevenue r = R)
    (hlo : tb ≤ v / R) (hhi : v / R < tc) :
    abcdClass r ta tb tc i = .classC := by
  rw [abcdClass_eq_classC_iff r hab tc i, cumRevenueShare_def, hc, hR]; exact ⟨hlo, hhi⟩

private lemma eval_classD {n : ℕ} {r : Fin n → ℝ} {ta tb tc v R : ℝ} {i : Fin n}
    (hab : ta ≤ tb) (hbc : tb ≤ tc) (hc : cumRevenue r i.1 = v) (hR : totalRevenue r = R)
    (hlo : tc ≤ v / R) :
    abcdClass r ta tb tc i = .classD := by
  rw [abcdClass_eq_classD_iff r hab hbc i, cumRevenueShare_def, hc, hR]; exact hlo

/-- Exact `abcdClass` assignments across all 10 items of `table1Revenue` at $(0.25, 0.65, 0.95)$. -/
theorem abcdClass_table1Revenue :
    abcdClass table1Revenue 0.25 0.65 0.95 =
      ![.classA, .classA, .classB, .classB, .classB,
        .classC, .classC, .classC, .classC, .classD] := by
  rcases cumRevenue_table1Revenue with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, _⟩
  have hR := totalRevenue_table1Revenue
  ext i; fin_cases i <;> dsimp only
  · exact abcdClass_zero_eq_classA table1Revenue 0.65 0.95 (by omega) (by norm_num)
  · exact eval_classA hc1 hR (by norm_num)
  · exact eval_classB hc2 hR (by norm_num) (by norm_num)
  · exact eval_classB hc3 hR (by norm_num) (by norm_num)
  · exact eval_classB hc4 hR (by norm_num) (by norm_num)
  · exact eval_classC (by norm_num) hc5 hR (by norm_num) (by norm_num)
  · exact eval_classC (by norm_num) hc6 hR (by norm_num) (by norm_num)
  · exact eval_classC (by norm_num) hc7 hR (by norm_num) (by norm_num)
  · exact eval_classC (by norm_num) hc8 hR (by norm_num) (by norm_num)
  · exact eval_classD (by norm_num) (by norm_num) hc9 hR (by norm_num)

/-- Every item in `table1Revenue` satisfies the tie-free single-straddle hypotheses at
$(0.25, 0.65, 0.95)$, matching the unique literal clause of Equation (2). -/
theorem table1Revenue_literalClauses (i : Fin 10) :
    (IsLiteralAClause table1Revenue 0.25 i ↔
        abcdClass table1Revenue 0.25 0.65 0.95 i = .classA) ∧
      (IsLiteralBClause table1Revenue 0.25 0.65 i ↔
        abcdClass table1Revenue 0.25 0.65 0.95 i = .classB) ∧
      (IsLiteralCClause table1Revenue 0.65 0.95 i ↔
        abcdClass table1Revenue 0.25 0.65 0.95 i = .classC) ∧
      (IsLiteralDClause table1Revenue 0.95 i ↔
        abcdClass table1Revenue 0.25 0.65 0.95 i = .classD) := by
  rcases cumRevenue_table1Revenue with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, _⟩
  have htie : cumRevenueShare table1Revenue i.1 ∉ ({(0.25 : ℝ), 0.65, 0.95} : Set ℝ) := by
    fin_cases i <;> dsimp only <;>
      simp only [cumRevenueShare_def, totalRevenue_table1Revenue, cumRevenue_zero,
        hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> norm_num
  have hstep :
      cumRevenueShare table1Revenue (i.1 + 1) - cumRevenueShare table1Revenue i.1 ≤
        min ((0.65 : ℝ) - 0.25) (0.95 - 0.65) := by
    rw [cumRevenueShare_sub_prev, totalRevenue_table1Revenue, table1Revenue_apply]
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
    have hmin : min ((0.65 : ℝ) - 0.25) (0.95 - 0.65) = 0.30 := by norm_num
    rw [hmin]; linarith
  have hagree := literalClauses_agree_with_abcdClass (table1Revenue_pos i) (by simp)
    (by norm_num : (0.25 : ℝ) < 0.65) (by norm_num : (0.65 : ℝ) < 0.95) htie hstep
  exact ⟨hagree.1, hagree.2.1, hagree.2.2.1, hagree.2.2.2.1⟩

/-- Incremental item weights realizing the two-decimal rounded shares displayed in Table 1. -/
def table1RoundedRevenue : Fin 10 → ℝ := ![18, 17, 14, 13, 11, 9, 7, 6, 3, 2]
/-- Definitional unfolding of `table1RoundedRevenue`. -/
theorem table1RoundedRevenue_def :
    table1RoundedRevenue = ![18, 17, 14, 13, 11, 9, 7, 6, 3, 2] := by rfl

/-- At the two-decimal rounded shares `table1RoundedRevenue`, `abcdClass` yields Table 1's listed
`A, A, B, B, B, C, C, C, D, D` column while literal Eq. (2) leaves Item 9 unclassified. -/
theorem abcdClass_table1RoundedRevenue :
    let i9 : Fin 10 := ⟨8, by omega⟩
    totalRevenue table1RoundedRevenue = 100 ∧
      cumRevenueShare table1RoundedRevenue 8 = 0.95 ∧
      cumRevenueShare table1RoundedRevenue 9 = 0.98 ∧
      abcdClass table1RoundedRevenue 0.25 0.65 0.95 =
        ![.classA, .classA, .classB, .classB, .classB,
          .classC, .classC, .classC, .classD, .classD] ∧
      ¬ IsLiteralCClause table1RoundedRevenue 0.65 0.95 i9 ∧
      ¬ IsLiteralDClause table1RoundedRevenue 0.95 i9 := by
  dsimp only
  set r := table1RoundedRevenue
  have hc1 : cumRevenue r 1 = 18 := by
    rw [cumRevenue_succ (by omega), cumRevenue_zero]; norm_num [r, table1RoundedRevenue_def]
  have hc2 : cumRevenue r 2 = 35 := by
    rw [cumRevenue_succ (by omega), hc1]; norm_num [r, table1RoundedRevenue_def]
  have hc3 : cumRevenue r 3 = 49 := by
    rw [cumRevenue_succ (by omega), hc2]; norm_num [r, table1RoundedRevenue_def]
  have hc4 : cumRevenue r 4 = 62 := by
    rw [cumRevenue_succ (by omega), hc3]; norm_num [r, table1RoundedRevenue_def]
  have hc5 : cumRevenue r 5 = 73 := by
    rw [cumRevenue_succ (by omega), hc4]; norm_num [r, table1RoundedRevenue_def]
  have hc6 : cumRevenue r 6 = 82 := by
    rw [cumRevenue_succ (by omega), hc5]; norm_num [r, table1RoundedRevenue_def]
  have hc7 : cumRevenue r 7 = 89 := by
    rw [cumRevenue_succ (by omega), hc6]; norm_num [r, table1RoundedRevenue_def]
  have hc8 : cumRevenue r 8 = 95 := by
    rw [cumRevenue_succ (by omega), hc7]; norm_num [r, table1RoundedRevenue_def]
  have hc9 : cumRevenue r 9 = 98 := by
    rw [cumRevenue_succ (by omega), hc8]; norm_num [r, table1RoundedRevenue_def]
  have hc10 : cumRevenue r 10 = 100 := by
    rw [cumRevenue_succ (by omega), hc9]; norm_num [r, table1RoundedRevenue_def]
  have hR : totalRevenue r = 100 := by rw [← cumRevenue_self r, hc10]
  have hs8 : cumRevenueShare r 8 = 0.95 := by rw [cumRevenueShare_def, hc8, hR]; norm_num
  have hs9 : cumRevenueShare r 9 = 0.98 := by rw [cumRevenueShare_def, hc9, hR]; norm_num
  refine ⟨hR, hs8, hs9, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> dsimp only
    · exact abcdClass_zero_eq_classA r 0.65 0.95 (by omega) (by norm_num)
    · exact eval_classA hc1 hR (by norm_num)
    · exact eval_classB hc2 hR (by norm_num) (by norm_num)
    · exact eval_classB hc3 hR (by norm_num) (by norm_num)
    · exact eval_classB hc4 hR (by norm_num) (by norm_num)
    · exact eval_classC (by norm_num) hc5 hR (by norm_num) (by norm_num)
    · exact eval_classC (by norm_num) hc6 hR (by norm_num) (by norm_num)
    · exact eval_classC (by norm_num) hc7 hR (by norm_num) (by norm_num)
    · exact eval_classD (by norm_num) (by norm_num) hc8 hR (by norm_num)
    · exact eval_classD (by norm_num) (by norm_num) hc9 hR (by norm_num)
  · rw [isLiteralCClause_iff]; change ¬ ((0.65 < cumRevenueShare r 8 ∧ _) ∨ _)
    rw [hs8, hs9]; norm_num
  · rw [isLiteralDClause_iff]; change ¬ (0.95 < cumRevenueShare r 8 ∧ _)
    rw [hs8, hs9]; norm_num

end Papers.arxiv_2106_02917

end
