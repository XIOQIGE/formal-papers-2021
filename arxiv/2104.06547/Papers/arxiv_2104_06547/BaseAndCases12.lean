module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.Reductions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.NormNum

/-!
# Branching Root, Base Case, Unit-List Elimination, and Cases 1–2

This module develops the quantitative branching-root calculus for `Fin 3` list-coloring
recurrences with base `1.3196`, defines the shared twin-bridge obstruction predicate
`IsTwinBridgeVertex`, and formalizes the base case (`S = ∅` / `S.card ≤ 1`), empty- and
unit-list elimination, Case 1 (a list-3 vertex with at least `6` list-3 neighbors), and Case 2
(a list-3 vertex with exactly `5` list-3 neighbors) under standard Lean axioms.

## Main declarations

- **Branching root and budget inequalities**: `branchingRoot`, `branchingRoot_pos`,
  `one_lt_branchingRoot`, `branchingRoot_sq_lt`, `branchingRoot_le_sqrt`,
  `two_le_branchingRoot_pow_five`, `four_le_branchingRoot_pow_ten`,
  `pow_subScaledMeasure_le_rpow`, `pow_scaledListMeasure_le_rpow`, `branchingVectors`,
  `branching_sum_le_249_div_250`, `branching_budget_one_child`, `branching_budget_two_children`,
  `branching_budget_three_children`.
- **Shared twin-bridge obstruction predicate**: `IsTwinBridgeVertex`, `isTwinBridgeVertex_def`,
  `isTwinBridgeVertex_iff`, `isTwinBridgeVertex_iff_mem`, `isTwinBridgeVertex_of_mem`, and
  structural accessors.
- **Base case, empty/unit elimination, Case 1, and Case 2**:
  `hasSubgraphListColoring_singleton_iff`, `hasSubgraphListColoring_singleton_of_nonempty`,
  `hasSubgraphListColoring_of_card_le_one`, `colorUpdate_erase_unit`,
  `empty_or_unit_list_reduction`, `case1_branch`, `exists_distinct_fin3_of_card_eq_two`,
  `case2_branch`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.06547v1`):
- Section 2, base case (`|V(G)| = 1`) and unit-list reduction (`main.tex:204--209`):
  `hasSubgraphListColoring_singleton_of_nonempty`, `colorUpdate_erase_unit`,
  `empty_or_unit_list_reduction`.
- Section 2, Case 1 (`main.tex:214--246`): `case1_branch` with `(8, 8, 8)` measure drop.
- Section 2, Case 2 (`main.tex:248--265`): `case2_branch` with `(9, 8, 7)` or `(8, 8, 8)` drop.
- Section 2, Case 3 Subcase 1 shared twin-bridge structure (`main.tex:304--305`):
  `IsTwinBridgeVertex`.

## Formalization Notes

None in this module; the omitted twin-bridge obstruction in Case 3 Subcase 1 is captured by
`IsTwinBridgeVertex` for downstream handling.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. Branching Root, Recurrence Sum Bounds, and Tree-Budget Inequalities -/

section BranchingCalculus

/-- Rational approximation `1.1487 = 11487 / 10000` of the branching root `2^{1/5} < sqrt 1.3196`,
used to track tree size via integer drops on `subScaledMeasure`. -/
noncomputable def branchingRoot : ℝ := 11487 / 10000

lemma branchingRoot_def : branchingRoot = 11487 / 10000 := by rfl

/-- `branchingRoot` is strictly positive. -/
theorem branchingRoot_pos : 0 < branchingRoot := by rw [branchingRoot_def]; norm_num

/-- `branchingRoot` is nonnegative. -/
theorem branchingRoot_nonneg : 0 ≤ branchingRoot := branchingRoot_pos.le

/-- `branchingRoot` is strictly greater than `1`. -/
theorem one_lt_branchingRoot : 1 < branchingRoot := by rw [branchingRoot_def]; norm_num

/-- `branchingRoot` is at least `1`. -/
theorem one_le_branchingRoot : 1 ≤ branchingRoot := one_lt_branchingRoot.le

/-- Every nonnegative integer power of `branchingRoot` is at least `1`. -/
theorem one_le_branchingRoot_pow (m : ℕ) : (1 : ℝ) ≤ branchingRoot ^ m :=
  one_le_pow₀ one_le_branchingRoot

/-- `branchingRoot ^ 2 = 1.31951169 < 1.3196`. -/
theorem branchingRoot_sq_lt : branchingRoot ^ 2 < (1.3196 : ℝ) := by
  rw [branchingRoot_def]; norm_num

/-- `branchingRoot ≤ Real.sqrt 1.3196`. -/
theorem branchingRoot_le_sqrt : branchingRoot ≤ Real.sqrt 1.3196 :=
  Real.le_sqrt_of_sq_le branchingRoot_sq_lt.le

/-- `2 ≤ branchingRoot ^ 5` (since `1.1487 ^ 5 > 2.00001`). -/
theorem two_le_branchingRoot_pow_five : (2 : ℝ) ≤ branchingRoot ^ 5 := by
  rw [branchingRoot_def]; norm_num

/-- `4 ≤ branchingRoot ^ 10`. -/
theorem four_le_branchingRoot_pow_ten : (4 : ℝ) ≤ branchingRoot ^ 10 := by
  rw [branchingRoot_def]; norm_num

/-- Exponential bridge converting integer `subScaledMeasure` bounds to
`1.3196 ^ subListExponent`. -/
theorem pow_subScaledMeasure_le_rpow {V : Type*} (S : Finset V) (L : V → Finset (Fin 3)) :
    branchingRoot ^ (subScaledMeasure S L) ≤ (1.3196 : ℝ) ^ (subListExponent S L) := by
  rw [subListExponent_eq_half_subScaledMeasure]
  have hsqrt : ((1.3196 : ℝ) ^ ((subScaledMeasure S L : ℝ) / 2)) =
      (Real.sqrt 1.3196) ^ (subScaledMeasure S L) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
      mul_comm, div_eq_mul_inv]
  rw [hsqrt]
  exact pow_le_pow_left₀ branchingRoot_nonneg branchingRoot_le_sqrt _

/-- Whole-graph exponential bridge converting `scaledListMeasure L` to
`1.3196 ^ listExponent L`. -/
theorem pow_scaledListMeasure_le_rpow {V : Type*} [Fintype V] (L : V → Finset (Fin 3)) :
    branchingRoot ^ (scaledListMeasure L) ≤ (1.3196 : ℝ) ^ (listExponent L) := by
  simpa only [subScaledMeasure_univ, subListExponent_univ] using
    pow_subScaledMeasure_le_rpow (Finset.univ : Finset V) L

/-- Canonical list of three-child measure-drop vectors occurring in Cases 1–3. -/
def branchingVectors : List (ℕ × ℕ × ℕ) :=
  [(8, 8, 8), (9, 8, 7), (9, 9, 7), (9, 10, 6), (10, 10, 6), (8, 10, 7), (9, 10, 7)]

lemma branchingVectors_def : branchingVectors =
    [(8, 8, 8), (9, 8, 7), (9, 9, 7), (9, 10, 6), (10, 10, 6), (8, 10, 7), (9, 10, 7)] := by
  rfl

/-- Reciprocal branching-sum bound for `(8, 8, 8)`. -/
theorem branching_sum_8_8_8 :
    branchingRoot⁻¹ ^ 8 + branchingRoot⁻¹ ^ 8 + branchingRoot⁻¹ ^ 8 ≤ (249 : ℝ) / 250 := by
  rw [branchingRoot_def]; norm_num

/-- Reciprocal branching-sum bound for `(9, 8, 7)`. -/
theorem branching_sum_9_8_7 :
    branchingRoot⁻¹ ^ 9 + branchingRoot⁻¹ ^ 8 + branchingRoot⁻¹ ^ 7 ≤ (249 : ℝ) / 250 := by
  rw [branchingRoot_def]; norm_num

/-- Reciprocal branching-sum bound for `(9, 9, 7)`. -/
theorem branching_sum_9_9_7 :
    branchingRoot⁻¹ ^ 9 + branchingRoot⁻¹ ^ 9 + branchingRoot⁻¹ ^ 7 ≤ (249 : ℝ) / 250 := by
  rw [branchingRoot_def]; norm_num

/-- Reciprocal branching-sum bound for `(9, 10, 6)`. -/
theorem branching_sum_9_10_6 :
    branchingRoot⁻¹ ^ 9 + branchingRoot⁻¹ ^ 10 + branchingRoot⁻¹ ^ 6 ≤ (249 : ℝ) / 250 := by
  rw [branchingRoot_def]; norm_num

/-- Reciprocal branching-sum bound for `(10, 10, 6)`. -/
theorem branching_sum_10_10_6 :
    branchingRoot⁻¹ ^ 10 + branchingRoot⁻¹ ^ 10 + branchingRoot⁻¹ ^ 6 ≤ (249 : ℝ) / 250 := by
  rw [branchingRoot_def]; norm_num

/-- Reciprocal branching-sum bound for `(8, 10, 7)`. -/
theorem branching_sum_8_10_7 :
    branchingRoot⁻¹ ^ 8 + branchingRoot⁻¹ ^ 10 + branchingRoot⁻¹ ^ 7 ≤ (249 : ℝ) / 250 := by
  rw [branchingRoot_def]; norm_num

/-- Reciprocal branching-sum bound for `(9, 10, 7)`. -/
theorem branching_sum_9_10_7 :
    branchingRoot⁻¹ ^ 9 + branchingRoot⁻¹ ^ 10 + branchingRoot⁻¹ ^ 7 ≤ (249 : ℝ) / 250 := by
  rw [branchingRoot_def]; norm_num

/-- Every vector `(k₁, k₂, k₃)` in `branchingVectors` satisfies the `249 / 250` sum bound. -/
theorem branching_sum_le_249_div_250 :
    ∀ t ∈ branchingVectors,
      branchingRoot⁻¹ ^ t.1 + branchingRoot⁻¹ ^ t.2.1 + branchingRoot⁻¹ ^ t.2.2 ≤
        (249 : ℝ) / 250 := by
  intro t ht
  simp only [branchingVectors_def, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branching_sum_8_8_8
  · exact branching_sum_9_8_7
  · exact branching_sum_9_9_7
  · exact branching_sum_9_10_6
  · exact branching_sum_10_10_6
  · exact branching_sum_8_10_7
  · exact branching_sum_9_10_7

/-- Antitonicity of `branchingRoot⁻¹ ^ k` in the exponent `k : ℕ`. -/
theorem branchingRoot_inv_pow_antitone {j k : ℕ} (hjk : j ≤ k) :
    branchingRoot⁻¹ ^ k ≤ branchingRoot⁻¹ ^ j :=
  pow_le_pow_of_le_one (inv_nonneg.mpr branchingRoot_nonneg)
    (inv_le_one_of_one_le₀ one_le_branchingRoot) hjk

/-- Shifting a dropped measure `m' + k ≤ m` factors out `branchingRoot⁻¹ ^ k`. -/
theorem branchingRoot_pow_le_mul_inv_pow {m m' k : ℕ} (h : m' + k ≤ m) :
    branchingRoot ^ m' ≤ branchingRoot ^ m * branchingRoot⁻¹ ^ k := by
  have hpow : branchingRoot ^ m' ≤ branchingRoot ^ (m - k) :=
    pow_le_pow_right₀ one_le_branchingRoot (Nat.le_sub_of_add_le h)
  have hsplit : m - k + k = m := Nat.sub_add_cancel (le_trans (Nat.le_add_left k m') h)
  have hmul : branchingRoot ^ (m - k) = branchingRoot ^ m * branchingRoot⁻¹ ^ k := by
    conv_rhs => rw [← hsplit, pow_add, mul_assoc, ← mul_pow]
    rw [mul_inv_cancel₀ branchingRoot_pos.ne', one_pow, mul_one]
  exact hmul ▸ hpow

/-- The tree-size budget `250 * branchingRoot ^ m - 250` is always nonnegative. -/
theorem zero_le_branchingBudget (m : ℕ) : (0 : ℝ) ≤ 250 * branchingRoot ^ m - 250 := by
  have hm := one_le_branchingRoot_pow m; linarith

/-- Whenever `1 ≤ m`, the tree-size budget `250 * branchingRoot ^ m - 250` is at least `1`. -/
theorem one_le_branchingBudget_of_pos {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) ≤ 250 * branchingRoot ^ m - 250 := by
  have hpow : branchingRoot ≤ branchingRoot ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ one_le_branchingRoot hm
  have hbr : (251 : ℝ) ≤ 250 * branchingRoot := by rw [branchingRoot_def]; norm_num
  linarith

/-- Monotonicity of the tree-size budget `250 * branchingRoot ^ m - 250` in `m`. -/
theorem branchingBudget_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    250 * branchingRoot ^ m₁ - 250 ≤ 250 * branchingRoot ^ m₂ - 250 := by
  have hpow : branchingRoot ^ m₁ ≤ branchingRoot ^ m₂ :=
    pow_le_pow_right₀ one_le_branchingRoot h
  linarith

/-- Three-child recurrence budget inequality: if `mᵢ + kᵢ ≤ m` and the reciprocal sum is at most
`249 / 250`, then `1` plus the three child budgets is at most the parent budget. -/
theorem branching_budget_three_children {m m₁ m₂ m₃ k₁ k₂ k₃ : ℕ}
    (hm₁ : m₁ + k₁ ≤ m) (hm₂ : m₂ + k₂ ≤ m) (hm₃ : m₃ + k₃ ≤ m)
    (hdrop : branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂ + branchingRoot⁻¹ ^ k₃ ≤
      (249 : ℝ) / 250) :
    1 + (250 * branchingRoot ^ m₁ - 250) + (250 * branchingRoot ^ m₂ - 250) +
      (250 * branchingRoot ^ m₃ - 250) ≤ 250 * branchingRoot ^ m - 250 := by
  have h1 := branchingRoot_pow_le_mul_inv_pow hm₁
  have h2 := branchingRoot_pow_le_mul_inv_pow hm₂
  have h3 := branchingRoot_pow_le_mul_inv_pow hm₃
  have hsum : branchingRoot ^ m₁ + branchingRoot ^ m₂ + branchingRoot ^ m₃ ≤
      branchingRoot ^ m * ((249 : ℝ) / 250) :=
    (by linarith : branchingRoot ^ m₁ + branchingRoot ^ m₂ + branchingRoot ^ m₃ ≤
        branchingRoot ^ m *
          (branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂ + branchingRoot⁻¹ ^ k₃)).trans
      (mul_le_mul_of_nonneg_left hdrop (pow_nonneg branchingRoot_nonneg m))
  have hm := one_le_branchingRoot_pow m
  linarith

/-- Two-child recurrence budget inequality whenever
`branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂ ≤ 1`. -/
theorem branching_budget_two_children {m m₁ m₂ k₁ k₂ : ℕ}
    (hm₁ : m₁ + k₁ ≤ m) (hm₂ : m₂ + k₂ ≤ m)
    (hdrop : branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂ ≤ 1) :
    1 + (250 * branchingRoot ^ m₁ - 250) + (250 * branchingRoot ^ m₂ - 250) ≤
      250 * branchingRoot ^ m - 250 := by
  have h1 := branchingRoot_pow_le_mul_inv_pow hm₁
  have h2 := branchingRoot_pow_le_mul_inv_pow hm₂
  have hsum : branchingRoot ^ m₁ + branchingRoot ^ m₂ ≤ branchingRoot ^ m := by
    calc branchingRoot ^ m₁ + branchingRoot ^ m₂
        ≤ branchingRoot ^ m * (branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂) := by linarith
      _ ≤ branchingRoot ^ m * 1 :=
          mul_le_mul_of_nonneg_left hdrop (pow_nonneg branchingRoot_nonneg m)
      _ = branchingRoot ^ m := mul_one _
  linarith

/-- Two-child recurrence budget inequality when both branches drop by at least `5`. -/
theorem branching_budget_two_children_of_five_le {m m₁ m₂ k₁ k₂ : ℕ}
    (hk₁ : 5 ≤ k₁) (hk₂ : 5 ≤ k₂) (hm₁ : m₁ + k₁ ≤ m) (hm₂ : m₂ + k₂ ≤ m) :
    1 + (250 * branchingRoot ^ m₁ - 250) + (250 * branchingRoot ^ m₂ - 250) ≤
      250 * branchingRoot ^ m - 250 := by
  have h5 : branchingRoot⁻¹ ^ 5 ≤ (1 : ℝ) / 2 := by rw [branchingRoot_def]; norm_num
  exact branching_budget_two_children hm₁ hm₂
    (by linarith [(branchingRoot_inv_pow_antitone hk₁).trans h5,
      (branchingRoot_inv_pow_antitone hk₂).trans h5])

/-- Two-child recurrence budget inequality for `(9, 9)` measure drops. -/
theorem branching_budget_two_children_nine {m m₁ m₂ : ℕ}
    (hm₁ : m₁ + 9 ≤ m) (hm₂ : m₂ + 9 ≤ m) :
    1 + (250 * branchingRoot ^ m₁ - 250) + (250 * branchingRoot ^ m₂ - 250) ≤
      250 * branchingRoot ^ m - 250 :=
  branching_budget_two_children_of_five_le (by decide) (by decide) hm₁ hm₂

/-- Single-child recurrence budget inequality whenever the measure drops by at least `1`. -/
theorem branching_budget_one_child {m m₁ k : ℕ} (hk : 1 ≤ k) (hm₁ : m₁ + k ≤ m) :
    1 + (250 * branchingRoot ^ m₁ - 250) ≤ 250 * branchingRoot ^ m - 250 := by
  have h1 := branchingRoot_pow_le_mul_inv_pow (Nat.le_trans (Nat.add_le_add_left hk m₁) hm₁)
  have hinv : 250 * branchingRoot⁻¹ ≤ (249 : ℝ) := by rw [branchingRoot_def]; norm_num
  have hm := one_le_branchingRoot_pow m
  have hstep : 250 * branchingRoot ^ m₁ + 1 ≤ 250 * branchingRoot ^ m := by
    calc 250 * branchingRoot ^ m₁ + 1
        ≤ 250 * (branchingRoot ^ m * branchingRoot⁻¹ ^ 1) + 1 := by linarith
      _ = branchingRoot ^ m * (250 * branchingRoot⁻¹) + 1 := by rw [pow_one]; ring
      _ ≤ branchingRoot ^ m * 249 + 1 := by nlinarith [pow_nonneg branchingRoot_nonneg m]
      _ ≤ 250 * branchingRoot ^ m := by linarith
  linarith

/-- Single-child recurrence budget inequality for a measure drop of at least `6`. -/
theorem branching_budget_one_child_six {m m₁ : ℕ} (hm₁ : m₁ + 6 ≤ m) :
    1 + (250 * branchingRoot ^ m₁ - 250) ≤ 250 * branchingRoot ^ m - 250 :=
  branching_budget_one_child (by decide) hm₁

end BranchingCalculus

/-! ### 2. Shared Twin-Bridge Vertex Obstruction Predicate -/

section TwinBridge

variable {V : Type*}

/-- Predicate identifying a twin-bridge vertex `v` in `(G, S, L)`: `v ∈ S` has list size `3`,
`4` list-size-`3` neighbors, and `2` list-size-`≤ 2` neighbors `u₁ ≠ u₂` forming a false-twin pair
with identical size-`2` lists whose only neighbors in `S` are `v` and a common size-`3` vertex
`p ∉ N(v)` having induced degree `≤ 6` and at most `3` list-size-`≤ 2` neighbors. -/
def IsTwinBridgeVertex (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) : Prop :=
  v ∈ S ∧ (L v).card = 3 ∧ (subListSizeNeighbors G S L 3 v).card = 4 ∧
    (subListLeTwoNeighbors G S L v).card = 2 ∧
    ∃ u₁ u₂ p : V, u₁ ≠ u₂ ∧
      subListLeTwoNeighbors G S L v = (by classical exact {u₁, u₂}) ∧
      L u₁ = L u₂ ∧ (L u₁).card = 2 ∧ p ∈ S ∧ p ≠ v ∧ (L p).card = 3 ∧ ¬ G.Adj v p ∧
      subNeighbors G S u₁ = (by classical exact {v, p}) ∧
      subNeighbors G S u₂ = (by classical exact {v, p}) ∧
      (subNeighbors G S p).card ≤ 6 ∧ (subListLeTwoNeighbors G S L p).card ≤ 3

lemma isTwinBridgeVertex_def (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) : IsTwinBridgeVertex G S L v = (v ∈ S ∧ (L v).card = 3 ∧
      (subListSizeNeighbors G S L 3 v).card = 4 ∧ (subListLeTwoNeighbors G S L v).card = 2 ∧
      ∃ u₁ u₂ p : V, u₁ ≠ u₂ ∧ subListLeTwoNeighbors G S L v = (by classical exact {u₁, u₂}) ∧
        L u₁ = L u₂ ∧ (L u₁).card = 2 ∧ p ∈ S ∧ p ≠ v ∧ (L p).card = 3 ∧ ¬ G.Adj v p ∧
        subNeighbors G S u₁ = (by classical exact {v, p}) ∧
        subNeighbors G S u₂ = (by classical exact {v, p}) ∧
        (subNeighbors G S p).card ≤ 6 ∧ (subListLeTwoNeighbors G S L p).card ≤ 3) := by rfl

/-- Definitional unfolding of `IsTwinBridgeVertex`. -/
@[grind =] theorem isTwinBridgeVertex_iff {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} : IsTwinBridgeVertex G S L v ↔
      v ∈ S ∧ (L v).card = 3 ∧ (subListSizeNeighbors G S L 3 v).card = 4 ∧
        (subListLeTwoNeighbors G S L v).card = 2 ∧ ∃ u₁ u₂ p : V, u₁ ≠ u₂ ∧
        subListLeTwoNeighbors G S L v = (by classical exact {u₁, u₂}) ∧ L u₁ = L u₂ ∧
        (L u₁).card = 2 ∧ p ∈ S ∧ p ≠ v ∧ (L p).card = 3 ∧ ¬ G.Adj v p ∧
        subNeighbors G S u₁ = (by classical exact {v, p}) ∧
        subNeighbors G S u₂ = (by classical exact {v, p}) ∧
        (subNeighbors G S p).card ≤ 6 ∧ (subListLeTwoNeighbors G S L p).card ≤ 3 := by rfl

/-- Membership characterization of `IsTwinBridgeVertex` independent of `DecidableEq V`. -/
theorem isTwinBridgeVertex_iff_mem {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} : IsTwinBridgeVertex G S L v ↔
      v ∈ S ∧ (L v).card = 3 ∧ (subListSizeNeighbors G S L 3 v).card = 4 ∧
        (subListLeTwoNeighbors G S L v).card = 2 ∧ ∃ u₁ u₂ p : V, u₁ ≠ u₂ ∧
        (∀ w, w ∈ subListLeTwoNeighbors G S L v ↔ w = u₁ ∨ w = u₂) ∧ L u₁ = L u₂ ∧
        (L u₁).card = 2 ∧ p ∈ S ∧ p ≠ v ∧ (L p).card = 3 ∧ ¬ G.Adj v p ∧
        (∀ w, w ∈ subNeighbors G S u₁ ↔ w = v ∨ w = p) ∧
        (∀ w, w ∈ subNeighbors G S u₂ ↔ w = v ∨ w = p) ∧
        (subNeighbors G S p).card ≤ 6 ∧ (subListLeTwoNeighbors G S L p).card ≤ 3 := by
  classical
  simp only [isTwinBridgeVertex_iff, Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Constructor for `IsTwinBridgeVertex` using neighborhood-membership characterizations. -/
theorem isTwinBridgeVertex_of_mem {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4)
    (h2 : (subListLeTwoNeighbors G S L v).card = 2) {u₁ u₂ p : V} (hne : u₁ ≠ u₂)
    (hN2v : ∀ w, w ∈ subListLeTwoNeighbors G S L v ↔ w = u₁ ∨ w = u₂)
    (hLtwin : L u₁ = L u₂) (hLu₁ : (L u₁).card = 2) (hpS : p ∈ S) (hpv : p ≠ v)
    (hLp : (L p).card = 3) (hnadj : ¬ G.Adj v p)
    (hNu₁ : ∀ w, w ∈ subNeighbors G S u₁ ↔ w = v ∨ w = p)
    (hNu₂ : ∀ w, w ∈ subNeighbors G S u₂ ↔ w = v ∨ w = p)
    (hdegp : (subNeighbors G S p).card ≤ 6) (hN2p : (subListLeTwoNeighbors G S L p).card ≤ 3) :
    IsTwinBridgeVertex G S L v :=
  isTwinBridgeVertex_iff_mem.mpr ⟨hv, hLv, h4, h2, u₁, u₂, p, hne, hN2v, hLtwin, hLu₁, hpS,
    hpv, hLp, hnadj, hNu₁, hNu₂, hdegp, hN2p⟩

/-- A twin-bridge vertex belongs to the active vertex set `S`. -/
theorem IsTwinBridgeVertex.mem_sub {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (h : IsTwinBridgeVertex G S L v) : v ∈ S := h.1

/-- A twin-bridge vertex has a list of size `3`. -/
theorem IsTwinBridgeVertex.card_list_eq_three {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (h : IsTwinBridgeVertex G S L v) : (L v).card = 3 := h.2.1

/-- A twin-bridge vertex has exactly `4` list-size-`3` neighbors in `S`. -/
theorem IsTwinBridgeVertex.card_subListSizeNeighbors_three {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (h : IsTwinBridgeVertex G S L v) :
    (subListSizeNeighbors G S L 3 v).card = 4 := h.2.2.1

/-- A twin-bridge vertex has exactly `2` list-size-`≤ 2` neighbors in `S`. -/
theorem IsTwinBridgeVertex.card_subListLeTwoNeighbors {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (h : IsTwinBridgeVertex G S L v) :
    (subListLeTwoNeighbors G S L v).card = 2 := h.2.2.2.1

/-- Witness triple `(u₁, u₂, p)` associated with a twin-bridge vertex `v`. -/
theorem IsTwinBridgeVertex.exists_witness {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (h : IsTwinBridgeVertex G S L v) :
    ∃ u₁ u₂ p : V, u₁ ≠ u₂ ∧ subListLeTwoNeighbors G S L v = (by classical exact {u₁, u₂}) ∧
      L u₁ = L u₂ ∧ (L u₁).card = 2 ∧ p ∈ S ∧ p ≠ v ∧ (L p).card = 3 ∧ ¬ G.Adj v p ∧
      subNeighbors G S u₁ = (by classical exact {v, p}) ∧
      subNeighbors G S u₂ = (by classical exact {v, p}) ∧
      (subNeighbors G S p).card ≤ 6 ∧ (subListLeTwoNeighbors G S L p).card ≤ 3 := h.2.2.2.2

/-- Membership-based witness triple `(u₁, u₂, p)` for a twin-bridge vertex `v`, avoiding
`DecidableEq` instance mismatches. -/
theorem IsTwinBridgeVertex.exists_witness_mem {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (h : IsTwinBridgeVertex G S L v) :
    ∃ u₁ u₂ p : V, u₁ ≠ u₂ ∧
      (∀ w, w ∈ subListLeTwoNeighbors G S L v ↔ w = u₁ ∨ w = u₂) ∧
      L u₁ = L u₂ ∧ (L u₁).card = 2 ∧ p ∈ S ∧ p ≠ v ∧ (L p).card = 3 ∧ ¬ G.Adj v p ∧
      (∀ w, w ∈ subNeighbors G S u₁ ↔ w = v ∨ w = p) ∧
      (∀ w, w ∈ subNeighbors G S u₂ ↔ w = v ∨ w = p) ∧
      (subNeighbors G S p).card ≤ 6 ∧ (subListLeTwoNeighbors G S L p).card ≤ 3 :=
  (isTwinBridgeVertex_iff_mem.mp h).2.2.2.2

end TwinBridge

/-! ### 3. Base Case, Empty/Unit-List Elimination, Case 1, and Case 2 -/

section BaseAndCases12

variable {V : Type*}

private lemma eq_univ_fin_three_of_card {s : Finset (Fin 3)} (hs : s.card = 3) :
    s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs)

/-- A singleton induced subproblem `{v}` is list-colorable if and only if `L v` is nonempty. -/
theorem hasSubgraphListColoring_singleton_iff {G : SimpleGraph V} {v : V}
    {L : V → Finset (Fin 3)} : HasSubgraphListColoring G {v} L ↔ (L v).Nonempty := by
  rw [hasSubgraphListColoring_iff_exists_fn]
  constructor
  · rintro ⟨f, hfL, _⟩; exact ⟨f v, hfL v (Finset.mem_singleton_self v)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun _ ↦ c, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hx]; exact hc
    · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
      exact absurd hxy (G.loopless.irrefl _)

/-- A singleton induced subproblem `{v}` is list-colorable whenever `L v` is nonempty. -/
theorem hasSubgraphListColoring_singleton_of_nonempty {G : SimpleGraph V} {v : V}
    {L : V → Finset (Fin 3)} (hv : (L v).Nonempty) : HasSubgraphListColoring G {v} L :=
  hasSubgraphListColoring_singleton_iff.mpr hv

/-- A singleton induced subproblem `{v}` is list-colorable whenever `1 ≤ (L v).card`. -/
theorem hasSubgraphListColoring_singleton_of_one_le_card {G : SimpleGraph V} {v : V}
    {L : V → Finset (Fin 3)} (hv : 1 ≤ (L v).card) : HasSubgraphListColoring G {v} L :=
  hasSubgraphListColoring_singleton_of_nonempty (Finset.card_pos.mp hv)

/-- Base case for `|S| ≤ 1`: if `S.card ≤ 1` and every `v ∈ S` has `1 ≤ (L v).card`, then
`(S, L)` is list-colorable in `G`. -/
theorem hasSubgraphListColoring_of_card_le_one {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} (hS : S.card ≤ 1) (hL : ∀ v ∈ S, 1 ≤ (L v).card) :
    HasSubgraphListColoring G S L := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]; exact hasSubgraphListColoring_empty G L
  · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
    exact hasSubgraphListColoring_singleton_of_one_le_card (hL v (Finset.mem_singleton_self v))

/-- Unit-list elimination on `(S, L)`: deleting a vertex `u ∈ S` with `L u = {c}` and removing `c`
from its neighbors' lists preserves list-colorability and `HasSubgraphRelaxedCondition` without
increasing `subScaledMeasure`. -/
theorem colorUpdate_erase_unit {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)}
    {u : V} {c : Fin 3} (hu : u ∈ S) (hLu : L u = {c}) :
    (HasSubgraphListColoring G S L ↔
      HasSubgraphListColoring G (by classical exact S.erase u) (colorUpdate G u c L)) ∧
    (HasSubgraphRelaxedCondition G S L →
      HasSubgraphRelaxedCondition G (by classical exact S.erase u) (colorUpdate G u c L)) ∧
    subScaledMeasure (by classical exact S.erase u) (colorUpdate G u c L) ≤
      subScaledMeasure S L :=
  ⟨hasSubgraphListColoring_iff_colorUpdate_of_unit_or_pure hu
      (by rw [hLu]; exact Finset.mem_singleton_self c) (Or.inl hLu),
    fun hInv ↦ hInv.colorUpdate_erase u c,
    subScaledMeasure_mono (by classical exact Finset.erase_subset u S)
      fun x _ ↦ colorUpdate_subset G u c L x⟩

/-- Empty- or unit-list elimination: if some `u ∈ S` has `(L u).card ≤ 1`, either `(S, L)` is not
list-colorable or removing `u` via `colorUpdate` yields an equivalent smaller subproblem
preserving `HasSubgraphRelaxedCondition` and not increasing `subScaledMeasure`. -/
theorem empty_or_unit_list_reduction {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {u : V} (hu : u ∈ S) (hLu : (L u).card ≤ 1) :
    ¬ HasSubgraphListColoring G S L ∨
      ∃ c : Fin 3, (by classical exact (S.erase u).card < S.card) ∧
        (HasSubgraphListColoring G S L ↔
          HasSubgraphListColoring G (by classical exact S.erase u) (colorUpdate G u c L)) ∧
        (HasSubgraphRelaxedCondition G S L →
          HasSubgraphRelaxedCondition G (by classical exact S.erase u) (colorUpdate G u c L)) ∧
        subScaledMeasure (by classical exact S.erase u) (colorUpdate G u c L) ≤
          subScaledMeasure S L := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hLu with h0 | h1
  · exact Or.inl (not_hasSubgraphListColoring_of_empty_mem hu (Finset.card_eq_zero.mp h0))
  · rcases Finset.card_eq_one.mp h1 with ⟨c, hEq⟩
    rcases colorUpdate_erase_unit hu hEq with ⟨hcol, hinv, hm⟩
    exact Or.inr ⟨c, by classical exact Finset.card_erase_lt_of_mem hu, hcol, hinv, hm⟩

/-- **Case 1**: If `v ∈ S` has `(L v).card = 3` and at least `6` list-size-`3` neighbors in `S`,
then branching on `c : Fin 3` reduces `(S, L)` to `(S.erase v, colorUpdate G v c L)`, preserves
`HasSubgraphRelaxedCondition`, and drops `subScaledMeasure` by at least `8` in every branch. -/
theorem case1_branch {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)} {v : V}
    (hv : v ∈ S) (hLv : (L v).card = 3)
    (h6 : 6 ≤ (subListSizeNeighbors G S L 3 v).card) :
    (HasSubgraphListColoring G S L ↔
      ∃ c : Fin 3,
        HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v c L)) ∧
    (∀ c : Fin 3, HasSubgraphRelaxedCondition G S L →
      HasSubgraphRelaxedCondition G (by classical exact S.erase v) (colorUpdate G v c L)) ∧
    (∀ c : Fin 3,
      subScaledMeasure (by classical exact S.erase v) (colorUpdate G v c L) + 8 ≤
        subScaledMeasure S L) := by
  classical
  refine ⟨?_, fun c hInv ↦ hInv.colorUpdate_erase v c, fun c ↦ ?_⟩
  · have hiff := hasSubgraphListColoring_iff_exists_colorUpdate (G := G) (L := L) hv
    rw [eq_univ_fin_three_of_card hLv] at hiff
    simpa only [Finset.mem_univ, true_and] using hiff
  · let K₃ : Finset V := insert v (subListSizeNeighbors G S L 3 v)
    have hvNot : v ∉ subListSizeNeighbors G S L 3 v := fun h ↦
      notMem_subNeighbors_self G S v (subListSizeNeighbors_subset_subNeighbors G S L 3 v h)
    have hK₃_sub : K₃ ⊆ subListSizeFinset S L 3 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact mem_subListSizeFinset.mpr ⟨hv, hLv⟩
      · exact subListSizeNeighbors_subset_subListSizeFinset G S L 3 v hxN
    have hdrop := subScaledMeasure_add_le_of_killed (S' := S.erase v) (S := S)
      (L' := colorUpdate G v c L) (L := L) (K₃ := K₃) (K₃₁ := {v}) (K₂ := ∅)
      (Finset.erase_subset v S) (fun x _ ↦ colorUpdate_subset G v c L x)
      hK₃_sub (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
      (Finset.empty_subset _)
      (fun z hz hzS' ↦ by
        rcases Finset.mem_insert.mp hz with hzv | hzN
        · exact absurd (hzv ▸ hzS') (Finset.notMem_erase v S)
        · rcases mem_subListSizeNeighbors.mp hzN with ⟨⟨_, hadj⟩, hz3⟩
          exact (card_colorUpdate_of_adj_of_card_eq_three hadj c hz3).le)
      (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact Finset.notMem_erase v S) (by simp)
    have hcardK₃ : 7 ≤ K₃.card := by rw [Finset.card_insert_of_notMem hvNot]; omega
    simp only [Finset.card_singleton, Finset.card_empty, add_zero] at hdrop
    omega

/-- Any `2`-element subset `s ⊆ Fin 3` determines three pairwise distinct colors `a, b, c : Fin 3`
with `s = {a, b}` and `Fin 3` exhausted by `{a, b, c}`. -/
theorem exists_distinct_fin3_of_card_eq_two {s : Finset (Fin 3)} (hs : s.card = 2) :
    ∃ a b c : Fin 3,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b} ∧ (∀ d : Fin 3, d = a ∨ d = b ∨ d = c) := by
  rcases Finset.card_eq_two.mp hs with ⟨a, b, hab, rfl⟩
  have hlt : ({a, b} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_pair hab]; decide
  obtain ⟨c, _, hcNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hac : a ≠ c := fun h ↦ hcNot (h ▸ Finset.mem_insert_self a {b})
  have hbc : b ≠ c := fun h ↦ hcNot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have h3 : ({c, a, b} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem hcNot, Finset.card_pair hab]
  have huniv : ({c, a, b} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using h3)
  refine ⟨a, b, c, hab, hac, hbc, rfl, fun d ↦ ?_⟩
  have hd : d ∈ ({c, a, b} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ d
  rcases Finset.mem_insert.mp hd with rfl | hd'
  · exact Or.inr (Or.inr rfl)
  · rcases Finset.mem_insert.mp hd' with rfl | hd''
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp hd''))

private lemma mem_or_mem_of_two_le_card_fin3 {s : Finset (Fin 3)} {a b : Fin 3}
    (hs : 2 ≤ s.card) (hab : a ≠ b) : a ∈ s ∨ b ∈ s := by
  by_contra hnot
  push Not at hnot
  have hsub : s ⊆ (Finset.univ.erase a).erase b := fun d hd ↦
    Finset.mem_erase.mpr ⟨fun hdb ↦ hnot.2 (hdb ▸ hd),
      Finset.mem_erase.mpr ⟨fun hda ↦ hnot.1 (hda ▸ hd), Finset.mem_univ d⟩⟩
  have hcard : ((Finset.univ.erase a).erase b : Finset (Fin 3)).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  have := Finset.card_le_card hsub; omega

private lemma case2_drop_base {G : SimpleGraph V} {S S' : Finset V}
    {L L' : V → Finset (Fin 3)} {v : V} {d : Fin 3}
    (hv : v ∈ S) (hLv : (L v).card = 3) (h5 : (subListSizeNeighbors G S L 3 v).card = 5)
    (hS' : S' ⊆ S) (hvNot : v ∉ S') (hL' : ∀ x ∈ S', L' x ⊆ colorUpdate G v d L x)
    {K₂ : Finset V} (hK₂ : K₂ ⊆ subListSizeFinset S L 2) (hK₂Not : ∀ u ∈ K₂, u ∉ S') :
    subScaledMeasure S' L' + 7 + K₂.card ≤ subScaledMeasure S L := by
  classical
  have hvNotN : v ∉ subListSizeNeighbors G S L 3 v := fun h ↦
    notMem_subNeighbors_self G S v (subListSizeNeighbors_subset_subNeighbors G S L 3 v h)
  have hK₃_sub : insert v (subListSizeNeighbors G S L 3 v) ⊆ subListSizeFinset S L 3 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact mem_subListSizeFinset.mpr ⟨hv, hLv⟩
    · exact subListSizeNeighbors_subset_subListSizeFinset G S L 3 v hxN
  have hdrop := subScaledMeasure_add_le_of_killed (S' := S') (S := S) (L' := L') (L := L)
    (K₃ := insert v (subListSizeNeighbors G S L 3 v)) (K₃₁ := {v}) (K₂ := K₂)
    hS' (fun x hx ↦ (hL' x hx).trans (colorUpdate_subset G v d L x))
    hK₃_sub (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)) hK₂
    (fun z hz hzS' ↦ by
      rcases Finset.mem_insert.mp hz with hzv | hzN
      · rw [hzv] at hzS'; exact absurd hzS' hvNot
      · exact (Finset.card_le_card (hL' z hzS')).trans
          (card_colorUpdate_of_adj_of_card_eq_three
            (mem_subListSizeNeighbors.mp hzN).1.2 d (mem_subListSizeNeighbors.mp hzN).2).le)
    (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hvNot) hK₂Not
  simp only [Finset.card_insert_of_notMem hvNotN, h5, Finset.card_singleton] at hdrop
  omega

private lemma case2_drop_witness_branch {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v u₆ w : V} {a b : Fin 3}
    (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card) (hLv : (L v).card = 3)
    (h5 : (subListSizeNeighbors G S L 3 v).card = 5) (hu₆S : u₆ ∈ S) (hab : a ≠ b)
    (hLu₆ : L u₆ = {a, b}) (hw : w ∈ subNeighbors G S u₆) (hwv : w ≠ v) (hbw : b ∈ L w) :
    subScaledMeasure (by classical exact (S.erase v).erase u₆)
      (colorUpdate G u₆ b (colorUpdate G v a L)) + 9 ≤ subScaledMeasure S L := by
  classical
  have hsub₁ : (S.erase v).erase u₆ ⊆ S.erase v := Finset.erase_subset u₆ (S.erase v)
  have hS₁ : (S.erase v).erase u₆ ⊆ S := hsub₁.trans (Finset.erase_subset v S)
  have hu₆Not : u₆ ∉ (S.erase v).erase u₆ := Finset.notMem_erase u₆ _
  have hvNot : v ∉ (S.erase v).erase u₆ := fun h ↦ Finset.notMem_erase v S (hsub₁ h)
  have hL₁_sub : ∀ x ∈ (S.erase v).erase u₆,
      colorUpdate G u₆ b (colorUpdate G v a L) x ⊆ L x := fun x _ ↦
    (colorUpdate_subset G u₆ b _ x).trans (colorUpdate_subset G v a L x)
  have hvNotN : v ∉ subListSizeNeighbors G S L 3 v := fun h ↦
    notMem_subNeighbors_self G S v (subListSizeNeighbors_subset_subNeighbors G S L 3 v h)
  have hK₃_sub : insert v (subListSizeNeighbors G S L 3 v) ⊆ subListSizeFinset S L 3 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact mem_subListSizeFinset.mpr ⟨hv, hLv⟩
    · exact subListSizeNeighbors_subset_subListSizeFinset G S L 3 v hxN
  have hK₃_card : (insert v (subListSizeNeighbors G S L 3 v)).card = 6 := by
    rw [Finset.card_insert_of_notMem hvNotN, h5]
  have hu₆K₂ : ({u₆} : Finset V) ⊆ subListSizeFinset S L 2 :=
    Finset.singleton_subset_iff.mpr
      (mem_subListSizeFinset.mpr ⟨hu₆S, by rw [hLu₆]; exact Finset.card_pair hab⟩)
  have hdrop_N : ∀ z ∈ insert v (subListSizeNeighbors G S L 3 v),
      z ∈ (S.erase v).erase u₆ → (colorUpdate G u₆ b (colorUpdate G v a L) z).card ≤ 2 :=
    fun z hz hzS' ↦ by
      rcases Finset.mem_insert.mp hz with hzv | hzN
      · rw [hzv] at hzS'; exact absurd hzS' hvNot
      · exact (card_colorUpdate_le G u₆ b _ _).trans
          (card_colorUpdate_of_adj_of_card_eq_three
            (mem_subListSizeNeighbors.mp hzN).1.2 a (mem_subListSizeNeighbors.mp hzN).2).le
  rcases mem_subNeighbors.mp hw with ⟨hwS, hu₆w⟩
  have hw_ne_u₆ : w ≠ u₆ := hu₆w.ne'
  have hw_le3 : (L w).card ≤ 3 := by simpa using (L w).card_le_univ
  have hw_ge2 : 2 ≤ (L w).card := hL2 w hwS
  by_cases hw3 : (L w).card = 3
  · by_cases hwN : w ∈ subListSizeNeighbors G S L 3 v
    · have hdrop := subScaledMeasure_add_le_of_le_one (S' := (S.erase v).erase u₆) (S := S)
        (L' := colorUpdate G u₆ b (colorUpdate G v a L)) (L := L)
        (K₃ := insert v (subListSizeNeighbors G S L 3 v)) (K₃₁ := {v, w}) (K₂ := {u₆})
        hS₁ hL₁_sub hK₃_sub
        (fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with hzv | hz'
          · rw [hzv]; exact Finset.mem_insert_self v _
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_of_mem hwN)
        hu₆K₂ hdrop_N
        (fun z hz hzS' ↦ by
          rcases Finset.mem_insert.mp hz with hzv | hz'
          · rw [hzv] at hzS'; exact absurd hzS' hvNot
          · rw [Finset.mem_singleton.mp hz']
            have hvw : G.Adj v w := (mem_subListSizeNeighbors.mp hwN).1.2
            have haLw : a ∈ L w := eq_univ_fin_three_of_card hw3 ▸ Finset.mem_univ a
            have hbLwa : b ∈ (L w).erase a := Finset.mem_erase.mpr ⟨hab.symm, hbw⟩
            rw [colorUpdate_of_adj hu₆w b _, colorUpdate_of_adj hvw a L,
              Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
              Finset.card_erase_of_mem hbLwa, Finset.card_erase_of_mem haLw, hw3])
        (fun z hz hzS' ↦ by
          rw [Finset.mem_singleton.mp hz] at hzS'; exact absurd hzS' hu₆Not)
      simp only [hK₃_card, Finset.card_pair hwv.symm, Finset.card_singleton] at hdrop; omega
    · have hwNotK₃ : w ∉ insert v (subListSizeNeighbors G S L 3 v) := by
        simp only [Finset.mem_insert, hwv, hwN, or_self, not_false_eq_true]
      have hdrop := subScaledMeasure_add_le_of_killed (S' := (S.erase v).erase u₆) (S := S)
        (L' := colorUpdate G u₆ b (colorUpdate G v a L)) (L := L)
        (K₃ := insert w (insert v (subListSizeNeighbors G S L 3 v)))
        (K₃₁ := {v}) (K₂ := {u₆}) hS₁ hL₁_sub
        (Finset.insert_subset_iff.mpr ⟨mem_subListSizeFinset.mpr ⟨hwS, hw3⟩, hK₃_sub⟩)
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))) hu₆K₂
        (fun z hz hzS' ↦ by
          rcases Finset.mem_insert.mp hz with hzw | hz'
          · subst hzw
            have hb' : b ∈ colorUpdate G v a L z :=
              mem_colorUpdate.mpr ⟨hbw, fun _ ↦ hab.symm⟩
            have hcard := card_colorUpdate_of_adj_of_mem hu₆w hb'
            have hle := card_colorUpdate_le G v a L z
            omega
          · exact hdrop_N z hz' hzS')
        (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hvNot)
        (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hu₆Not)
      simp only [Finset.card_insert_of_notMem hwNotK₃, hK₃_card, Finset.card_singleton] at hdrop
      omega
  · have hw2 : (L w).card = 2 := by omega
    have hdrop := subScaledMeasure_add_le_of_le_one (S' := (S.erase v).erase u₆) (S := S)
      (L' := colorUpdate G u₆ b (colorUpdate G v a L)) (L := L)
      (K₃ := insert v (subListSizeNeighbors G S L 3 v)) (K₃₁ := {v}) (K₂ := {u₆, w})
      hS₁ hL₁_sub hK₃_sub (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact mem_subListSizeFinset.mpr ⟨hu₆S, by rw [hLu₆]; exact Finset.card_pair hab⟩
        · rw [Finset.mem_singleton.mp hz']; exact mem_subListSizeFinset.mpr ⟨hwS, hw2⟩)
      hdrop_N (fun z hz hzS' ↦ by
        rw [Finset.mem_singleton.mp hz] at hzS'; exact absurd hzS' hvNot)
      (fun z hz hzS' ↦ by
        rcases Finset.mem_insert.mp hz with hzu₆ | hz'
        · rw [hzu₆] at hzS'; exact absurd hzS' hu₆Not
        · rw [Finset.mem_singleton.mp hz']
          have hsubw : colorUpdate G u₆ b (colorUpdate G v a L) w ⊆ L w \ {b} := fun d hd ↦ by
            have hd' := mem_colorUpdate.mp hd
            exact Finset.mem_sdiff.mpr
              ⟨(mem_colorUpdate.mp hd'.1).1, Finset.notMem_singleton.mpr (hd'.2 hu₆w)⟩
          have hcard := Finset.card_le_card hsubw
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hbw, hw2] at hcard
          exact hcard)
    simp only [hK₃_card, Finset.card_singleton, Finset.card_pair hw_ne_u₆.symm] at hdrop
    omega

private lemma case2_col_equiv {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)}
    {v u₆ : V} {a b c : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (hu₆S : u₆ ∈ S) (hvu₆ : G.Adj v u₆) (hab : a ≠ b) (hLu₆ : L u₆ = {a, b})
    (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c) :
    HasSubgraphListColoring G S L ↔
      HasSubgraphListColoring G (by classical exact (S.erase v).erase u₆)
        (colorUpdate G u₆ b (colorUpdate G v a L)) ∨
      HasSubgraphListColoring G (by classical exact (S.erase v).erase u₆)
        (colorUpdate G u₆ a (colorUpdate G v b L)) ∨
      HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v c L) := by
  classical
  have hu₆Sv : u₆ ∈ S.erase v := Finset.mem_erase.mpr ⟨hvu₆.ne', hu₆S⟩
  have hbranch := hasSubgraphListColoring_iff_exists_colorUpdate (G := G) (L := L) hv
  rw [eq_univ_fin_three_of_card hLv] at hbranch
  have hunit₁ := (colorUpdate_erase_unit (G := G) hu₆Sv
    (colorUpdate_pair_left hvu₆ hab hLu₆)).1
  have hunit₂ := (colorUpdate_erase_unit (G := G) hu₆Sv
    (colorUpdate_pair_right hvu₆ hab hLu₆)).1
  rw [hbranch]
  constructor
  · rintro ⟨d, _, hd⟩
    rcases huniv d with rfl | rfl | rfl
    · exact Or.inl (hunit₁.mp hd)
    · exact Or.inr (Or.inl (hunit₂.mp hd))
    · exact Or.inr (Or.inr hd)
  · rintro (ha | hb | hc)
    · exact ⟨a, Finset.mem_univ a, hunit₁.mpr ha⟩
    · exact ⟨b, Finset.mem_univ b, hunit₂.mpr hb⟩
    · exact ⟨c, Finset.mem_univ c, hc⟩

private lemma case2_branch_with_witness {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v u₆ w : V} {a b c : Fin 3}
    (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card) (hLv : (L v).card = 3)
    (h5 : (subListSizeNeighbors G S L 3 v).card = 5) (hInv : HasSubgraphRelaxedCondition G S L)
    (hu₆ : u₆ ∈ subListLeTwoNeighbors G S L v) (hab : a ≠ b) (hLu₆ : L u₆ = {a, b})
    (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c)
    (hw : w ∈ subNeighbors G S u₆) (hwv : w ≠ v) (hbw : b ∈ L w) :
    ∃ (k₁ k₂ k₃ : ℕ) (S₁ S₂ S₃ : Finset V) (L₁ L₂ L₃ : V → Finset (Fin 3)),
      ((k₁ = 9 ∧ k₂ = 8 ∧ k₃ = 7) ∨ (k₁ = 8 ∧ k₂ = 8 ∧ k₃ = 8)) ∧
      branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂ + branchingRoot⁻¹ ^ k₃ ≤ (249 : ℝ) / 250 ∧
      S₁ ⊆ (by classical exact S.erase v) ∧ S₂ ⊆ (by classical exact S.erase v) ∧
      S₃ ⊆ (by classical exact S.erase v) ∧
      S₁.card < S.card ∧ S₂.card < S.card ∧ S₃.card < S.card ∧
      (HasSubgraphListColoring G S L ↔
        HasSubgraphListColoring G S₁ L₁ ∨ HasSubgraphListColoring G S₂ L₂ ∨
          HasSubgraphListColoring G S₃ L₃) ∧
      HasSubgraphRelaxedCondition G S₁ L₁ ∧ HasSubgraphRelaxedCondition G S₂ L₂ ∧
      HasSubgraphRelaxedCondition G S₃ L₃ ∧
      subScaledMeasure S₁ L₁ + k₁ ≤ subScaledMeasure S L ∧
      subScaledMeasure S₂ L₂ + k₂ ≤ subScaledMeasure S L ∧
      subScaledMeasure S₃ L₃ + k₃ ≤ subScaledMeasure S L := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₆ with ⟨⟨hu₆S, hvu₆⟩, _⟩
  have hu₆_card2 : (L u₆).card = 2 := by rw [hLu₆]; exact Finset.card_pair hab
  let S₁ : Finset V := (S.erase v).erase u₆
  let S₃ : Finset V := S.erase v
  let L₁ : V → Finset (Fin 3) := colorUpdate G u₆ b (colorUpdate G v a L)
  let L₂ : V → Finset (Fin 3) := colorUpdate G u₆ a (colorUpdate G v b L)
  let L₃ : V → Finset (Fin 3) := colorUpdate G v c L
  have hsub₁ : S₁ ⊆ S.erase v := Finset.erase_subset u₆ (S.erase v)
  have hcard₃ : S₃.card < S.card := Finset.card_erase_lt_of_mem hv
  have hcard₁ : S₁.card < S.card := lt_of_le_of_lt (Finset.card_le_card hsub₁) hcard₃
  have hm₃ : subScaledMeasure S₃ L₃ + 7 ≤ subScaledMeasure S L := by
    have h := case2_drop_base (d := c) (L' := L₃) (K₂ := ∅) hv hLv h5
      (Finset.erase_subset v S) (Finset.notMem_erase v S) (fun _ _ ↦ Finset.Subset.rfl)
      (Finset.empty_subset _) (by simp)
    simpa only [Finset.card_empty, add_zero] using h
  have hm₂ : subScaledMeasure S₁ L₂ + 8 ≤ subScaledMeasure S L := by
    have h := case2_drop_base (d := b) (L' := L₂) (K₂ := {u₆}) hv hLv h5
      (hsub₁.trans (Finset.erase_subset v S)) (fun h ↦ Finset.notMem_erase v S (hsub₁ h))
      (fun x _ ↦ colorUpdate_subset G u₆ a _ x)
      (Finset.singleton_subset_iff.mpr (mem_subListSizeFinset.mpr ⟨hu₆S, hu₆_card2⟩))
      (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact Finset.notMem_erase u₆ _)
    simpa only [Finset.card_singleton] using h
  exact ⟨9, 8, 7, S₁, S₁, S₃, L₁, L₂, L₃, Or.inl ⟨rfl, rfl, rfl⟩, branching_sum_9_8_7,
    hsub₁, hsub₁, fun _ h ↦ h, hcard₁, hcard₁, hcard₃,
    case2_col_equiv hv hLv hu₆S hvu₆ hab hLu₆ huniv,
    (hInv.colorUpdate_erase v a).colorUpdate_erase u₆ b,
    (hInv.colorUpdate_erase v b).colorUpdate_erase u₆ a,
    hInv.colorUpdate_erase v c,
    case2_drop_witness_branch hv hL2 hLv h5 hu₆S hab hLu₆ hw hwv hbw, hm₂, hm₃⟩

/-- **Case 2**: If `v ∈ S` has `(L v).card = 3`, every vertex in `S` has list size at least `2`,
`v` has exactly `5` list-size-`3` neighbors in `S`, and `HasSubgraphRelaxedCondition G S L` holds,
then `(S, L)` reduces to three child subproblems `(S₁, L₁), (S₂, L₂), (S₃, L₃)` inside `S.erase v`
with measure drops `(9, 8, 7)` or `(8, 8, 8)`. -/
theorem case2_branch {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)} {v : V}
    (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card) (hLv : (L v).card = 3)
    (h5 : (subListSizeNeighbors G S L 3 v).card = 5) (hInv : HasSubgraphRelaxedCondition G S L) :
    ∃ (k₁ k₂ k₃ : ℕ) (S₁ S₂ S₃ : Finset V) (L₁ L₂ L₃ : V → Finset (Fin 3)),
      ((k₁ = 9 ∧ k₂ = 8 ∧ k₃ = 7) ∨ (k₁ = 8 ∧ k₂ = 8 ∧ k₃ = 8)) ∧
      branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂ + branchingRoot⁻¹ ^ k₃ ≤ (249 : ℝ) / 250 ∧
      S₁ ⊆ (by classical exact S.erase v) ∧ S₂ ⊆ (by classical exact S.erase v) ∧
      S₃ ⊆ (by classical exact S.erase v) ∧
      S₁.card < S.card ∧ S₂.card < S.card ∧ S₃.card < S.card ∧
      (HasSubgraphListColoring G S L ↔
        HasSubgraphListColoring G S₁ L₁ ∨ HasSubgraphListColoring G S₂ L₂ ∨
          HasSubgraphListColoring G S₃ L₃) ∧
      HasSubgraphRelaxedCondition G S₁ L₁ ∧ HasSubgraphRelaxedCondition G S₂ L₂ ∧
      HasSubgraphRelaxedCondition G S₃ L₃ ∧
      subScaledMeasure S₁ L₁ + k₁ ≤ subScaledMeasure S L ∧
      subScaledMeasure S₂ L₂ + k₂ ≤ subScaledMeasure S L ∧
      subScaledMeasure S₃ L₃ + k₃ ≤ subScaledMeasure S L := by
  classical
  obtain ⟨u₆, hu₆⟩ := Finset.card_pos.mp
    (hInv.one_le_subListLeTwoNeighbors_of_eq_five hv hLv h5)
  rcases mem_subListLeTwoNeighbors.mp hu₆ with ⟨⟨hu₆S, hvu₆⟩, hu₆_le2⟩
  have hu₆_card2 : (L u₆).card = 2 := le_antisymm hu₆_le2 (hL2 u₆ hu₆S)
  obtain ⟨a, b, c, hab, hac, hbc, hLu₆, huniv⟩ := exists_distinct_fin3_of_card_eq_two hu₆_card2
  by_cases hother : ∃ w ∈ subNeighbors G S u₆, w ≠ v
  · rcases hother with ⟨w, hw, hwv⟩
    rcases mem_or_mem_of_two_le_card_fin3 (hL2 w (mem_subNeighbors.mp hw).1) hab with haw | hbw
    · exact case2_branch_with_witness hv hL2 hLv h5 hInv hu₆ hab.symm
        (by rw [hLu₆, Finset.pair_comm])
        (fun d ↦ by
          rcases huniv d with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl))
        hw hwv haw
    · exact case2_branch_with_witness hv hL2 hLv h5 hInv hu₆ hab hLu₆ huniv hw hwv hbw
  · push Not at hother
    let S₁ : Finset V := (S.erase v).erase u₆
    let L₁ : V → Finset (Fin 3) := colorUpdate G u₆ b (colorUpdate G v a L)
    let L₂ : V → Finset (Fin 3) := colorUpdate G u₆ a (colorUpdate G v b L)
    let L₃ : V → Finset (Fin 3) := colorUpdate G v c L
    have hsub₁ : S₁ ⊆ S.erase v := Finset.erase_subset u₆ (S.erase v)
    have hcard₁ : S₁.card < S.card :=
      lt_of_le_of_lt (Finset.card_le_card hsub₁) (Finset.card_erase_lt_of_mem hv)
    have hNu₆_empty : subNeighbors G (S.erase v) u₆ = ∅ := by
      ext w
      simp only [mem_subNeighbors, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro ⟨hwne, hwS⟩ hu₆w; exact hwne (hother w (mem_subNeighbors.mpr ⟨hwS, hu₆w⟩))
    have hc_not_Lu₆ : c ∉ L u₆ := by
      rw [hLu₆, Finset.mem_insert, Finset.mem_singleton]
      exact fun h ↦ h.elim (fun hca ↦ hac hca.symm) (fun hcb ↦ hbc hcb.symm)
    have hL₃u₆ : L₃ u₆ = L u₆ := colorUpdate_of_notMem hc_not_Lu₆
    have hR2 := erase_of_subNeighbors_le_one_and_le_two (G := G) (S := S.erase v) (L := L₃)
      (u := u₆) (by rw [hL₃u₆, hu₆_card2]) (by rw [hNu₆_empty]; simp)
      (fun w hw ↦ by rw [hNu₆_empty] at hw; exact absurd hw (Finset.notMem_empty w))
    have hcol_iff : HasSubgraphListColoring G S L ↔
        HasSubgraphListColoring G S₁ L₁ ∨ HasSubgraphListColoring G S₁ L₂ ∨
          HasSubgraphListColoring G S₁ L₃ := by
      have heq := case2_col_equiv hv hLv hu₆S hvu₆ hab hLu₆ huniv
      rw [heq]
      exact or_congr_right (or_congr_right hR2.1)
    have hS₁ : S₁ ⊆ S := hsub₁.trans (Finset.erase_subset v S)
    have hvNot : v ∉ S₁ := fun h ↦ Finset.notMem_erase v S (hsub₁ h)
    have hu₆K₂ : ({u₆} : Finset V) ⊆ subListSizeFinset S L 2 :=
      Finset.singleton_subset_iff.mpr (mem_subListSizeFinset.mpr ⟨hu₆S, hu₆_card2⟩)
    have hu₆Not : ∀ z ∈ ({u₆} : Finset V), z ∉ S₁ := fun z hz ↦ by
      rw [Finset.mem_singleton.mp hz]; exact Finset.notMem_erase u₆ _
    have hm₁ : subScaledMeasure S₁ L₁ + 8 ≤ subScaledMeasure S L := by
      have h := case2_drop_base (d := a) (L' := L₁) hv hLv h5 hS₁ hvNot
        (fun x _ ↦ colorUpdate_subset G u₆ b _ x) hu₆K₂ hu₆Not
      simpa only [Finset.card_singleton] using h
    have hm₂ : subScaledMeasure S₁ L₂ + 8 ≤ subScaledMeasure S L := by
      have h := case2_drop_base (d := b) (L' := L₂) hv hLv h5 hS₁ hvNot
        (fun x _ ↦ colorUpdate_subset G u₆ a _ x) hu₆K₂ hu₆Not
      simpa only [Finset.card_singleton] using h
    have hm₃ : subScaledMeasure S₁ L₃ + 8 ≤ subScaledMeasure S L := by
      have h := case2_drop_base (d := c) (L' := L₃) hv hLv h5 hS₁ hvNot
        (fun _ _ ↦ Finset.Subset.rfl) hu₆K₂ hu₆Not
      simpa only [Finset.card_singleton] using h
    exact ⟨8, 8, 8, S₁, S₁, S₁, L₁, L₂, L₃, Or.inr ⟨rfl, rfl, rfl⟩, branching_sum_8_8_8,
      hsub₁, hsub₁, hsub₁, hcard₁, hcard₁, hcard₁, hcol_iff,
      (hInv.colorUpdate_erase v a).colorUpdate_erase u₆ b,
      (hInv.colorUpdate_erase v b).colorUpdate_erase u₆ a,
      hR2.2 (hInv.colorUpdate_erase v c), hm₁, hm₂, hm₃⟩

end BaseAndCases12

end Papers.arxiv_2104_06547
