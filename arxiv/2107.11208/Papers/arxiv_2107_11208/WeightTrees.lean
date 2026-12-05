module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Burton, "Entropy, Derivation
   Operators and Huffman Trees", arXiv:2107.11208 (v1), https://arxiv.org/abs/2107.11208.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11208.MonomialTrees

/-!
# Weight Trees and the Huffman Greedy Exchange Lemma

This module develops the leaf-weight tree representation and greedy cherry-contraction exchange
lemma used to prove Huffman optimality (Theorem 13) in `Papers/arxiv_2107_11208/Huffman.lean`.

## Main definitions

* `Papers.arxiv_2107_11208.WeightTree`: binary trees with leaves labeled by natural-number
  norms $w \in \mathbb{N}$.
* `Papers.arxiv_2107_11208.WeightTree.leafMultiset`, `WeightTree.sum`, `WeightTree.cost`,
  `WeightTree.maxDepth`: leaf multiset, total norm, depth-weighted cost, and maximum leaf depth.
* `Papers.arxiv_2107_11208.WeightTree.replaceOneLeaf` and `WeightTree.contractMaxCherry`:
  leaf-weight replacement and maximum-depth cherry contraction.

## Main results

* `Papers.arxiv_2107_11208.WeightTree.exists_contract_of_min_pair`: the greedy exchange step
  showing that merging any minimum-sum pair $\{w_1\} + \{w_2\}$ in `T.leafMultiset` produces a
  contracted tree `T'` with `T'.cost + (w₁ + w₂) ≤ T.cost`.
* `Papers.arxiv_2107_11208.IsMonomialTree.exists_weightTree`: every monomial tree $\Delta_X$
  over $X$ has a corresponding `WeightTree` whose leaf multiset is the multiset of monomial
  norms of $X$ and whose cost equals $W(\Delta_X)$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11208

/-- A binary tree whose leaves are labeled by natural-number weights $w \in \mathbb{N}$,
representing the norm skeleton of a tree over a multiset.
Source: `entropy.tex`, lines 370–376 and 454–503. -/
inductive WeightTree : Type
  | leaf (w : ℕ) : WeightTree
  | branch (left right : WeightTree) : WeightTree
  deriving DecidableEq

namespace WeightTree

/-- The multiset of leaf weights of a `WeightTree`. -/
def leafMultiset : WeightTree → Multiset ℕ
  | .leaf w => {w}
  | .branch l r => l.leafMultiset + r.leafMultiset

@[simp]
lemma leafMultiset_leaf (w : ℕ) : (leaf w).leafMultiset = {w} := by rfl

@[simp]
lemma leafMultiset_branch (l r : WeightTree) :
    (branch l r).leafMultiset = l.leafMultiset + r.leafMultiset := by rfl

/-- The total weight (sum of all leaf weights) of a `WeightTree`. -/
def sum : WeightTree → ℕ
  | .leaf w => w
  | .branch l r => l.sum + r.sum

@[simp]
lemma sum_leaf (w : ℕ) : (leaf w).sum = w := by rfl

@[simp]
lemma sum_branch (l r : WeightTree) : (branch l r).sum = l.sum + r.sum := by rfl

lemma sum_eq_multiset_sum (T : WeightTree) : T.sum = T.leafMultiset.sum := by
  induction T with
  | leaf w => simp
  | branch l r ihl ihr => simp [ihl, ihr]

/-- The depth-weighted cost of a `WeightTree`, satisfying
`cost (branch l r) = l.cost + r.cost + l.sum + r.sum`. -/
def cost : WeightTree → ℕ
  | .leaf _ => 0
  | .branch l r => l.cost + r.cost + l.sum + r.sum

@[simp]
lemma cost_leaf (w : ℕ) : (leaf w).cost = 0 := by rfl

@[simp]
lemma cost_branch (l r : WeightTree) :
    (branch l r).cost = l.cost + r.cost + l.sum + r.sum := by rfl

/-- The maximum leaf depth of a `WeightTree`. -/
def maxDepth : WeightTree → ℕ
  | .leaf _ => 0
  | .branch l r => max l.maxDepth r.maxDepth + 1

@[simp]
lemma maxDepth_leaf (w : ℕ) : (leaf w).maxDepth = 0 := by rfl

@[simp]
lemma maxDepth_branch (l r : WeightTree) :
    (branch l r).maxDepth = max l.maxDepth r.maxDepth + 1 := by rfl

lemma maxDepth_pos_of_card_ge_two {T : WeightTree} (h : 2 ≤ Multiset.card T.leafMultiset) :
    1 ≤ T.maxDepth := by
  cases T with
  | leaf w => simp at h
  | branch l r => simp

private lemma multiset_eq_erase_add_singleton {x : ℕ} {M : Multiset ℕ} (h : x ∈ M) :
    M = M.erase x + {x} := by
  rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h]

/-- Replace one occurrence of `leaf old` with `leaf new` in a `WeightTree`. -/
def replaceOneLeaf (old new : ℕ) : WeightTree → WeightTree
  | .leaf w => if w = old then .leaf new else .leaf w
  | .branch l r =>
    if old ∈ l.leafMultiset then .branch (replaceOneLeaf old new l) r
    else .branch l (replaceOneLeaf old new r)

theorem leafMultiset_replaceOneLeaf {old : ℕ} (new : ℕ) {T : WeightTree}
    (h : old ∈ T.leafMultiset) :
    (replaceOneLeaf old new T).leafMultiset = T.leafMultiset.erase old + {new} := by
  induction T with
  | leaf w =>
    rw [leafMultiset_leaf, Multiset.mem_singleton] at h
    subst h
    simp [replaceOneLeaf]
  | branch l r ihl ihr =>
    simp only [replaceOneLeaf]
    by_cases hl : old ∈ l.leafMultiset
    · simp only [hl, ↓reduceIte, leafMultiset_branch, ihl hl,
        Multiset.erase_add_left_pos _ hl]
      ac_rfl
    · have hr : old ∈ r.leafMultiset := by
        rw [leafMultiset_branch, Multiset.mem_add] at h
        exact h.resolve_left hl
      simp only [hl, ↓reduceIte, leafMultiset_branch, ihr hr,
        Multiset.erase_add_right_pos _ hr]
      ac_rfl

theorem maxDepth_replaceOneLeaf (old new : ℕ) (T : WeightTree) :
    (replaceOneLeaf old new T).maxDepth = T.maxDepth := by
  induction T with
  | leaf w =>
    simp only [replaceOneLeaf]
    split_ifs <;> rfl
  | branch l r ihl ihr =>
    simp only [replaceOneLeaf]
    split_ifs <;> simp [ihl, ihr]

theorem sum_replaceOneLeaf {old : ℕ} (new : ℕ) {T : WeightTree}
    (h : old ∈ T.leafMultiset) :
    (replaceOneLeaf old new T).sum + old = T.sum + new := by
  rw [sum_eq_multiset_sum, sum_eq_multiset_sum, leafMultiset_replaceOneLeaf new h,
    Multiset.sum_add, Multiset.sum_singleton]
  have herase : old + (T.leafMultiset.erase old).sum = T.leafMultiset.sum :=
    Multiset.sum_erase h
  omega

theorem cost_replaceOneLeaf_le {old new : ℕ} {T : WeightTree}
    (h : old ∈ T.leafMultiset) (hle : old ≤ new) :
    (replaceOneLeaf old new T).cost ≤ T.cost + T.maxDepth * (new - old) := by
  induction T with
  | leaf w =>
    simp only [replaceOneLeaf]
    split_ifs <;> simp
  | branch l r ihl ihr =>
    simp only [replaceOneLeaf]
    by_cases hl : old ∈ l.leafMultiset
    · simp only [hl, ↓reduceIte, cost_branch, maxDepth_branch]
      have hcost := ihl hl
      have hsum := sum_replaceOneLeaf new hl
      have hdepth : l.maxDepth + 1 ≤ max l.maxDepth r.maxDepth + 1 :=
        Nat.add_le_add_right (le_max_left _ _) 1
      have hmul : (l.maxDepth + 1) * (new - old) ≤
          (max l.maxDepth r.maxDepth + 1) * (new - old) :=
        Nat.mul_le_mul_right (new - old) hdepth
      have hlin : (l.maxDepth + 1) * (new - old) =
          l.maxDepth * (new - old) + (new - old) := by ring
      omega
    · have hr : old ∈ r.leafMultiset := by
        rw [leafMultiset_branch, Multiset.mem_add] at h
        exact h.resolve_left hl
      simp only [hl, ↓reduceIte, cost_branch, maxDepth_branch]
      have hcost := ihr hr
      have hsum := sum_replaceOneLeaf new hr
      have hdepth : r.maxDepth + 1 ≤ max l.maxDepth r.maxDepth + 1 :=
        Nat.add_le_add_right (le_max_right _ _) 1
      have hmul : (r.maxDepth + 1) * (new - old) ≤
          (max l.maxDepth r.maxDepth + 1) * (new - old) :=
        Nat.mul_le_mul_right (new - old) hdepth
      have hlin : (r.maxDepth + 1) * (new - old) =
          r.maxDepth * (new - old) + (new - old) := by ring
      omega

private lemma leafMultiset_eq_of_maxDepth_eq_zero {T : WeightTree} (h : T.maxDepth = 0) :
    T.leafMultiset = {T.sum} ∧ T.cost = 0 := by
  cases T with
  | leaf w => exact ⟨by rfl, by rfl⟩
  | branch l r => simp at h

/-- Locate a cherry `branch (leaf a) (leaf b)` at maximum leaf depth `T.maxDepth` and contract
it into `leaf c`, returning `(a, b, T')`. -/
def contractMaxCherry (c : ℕ) : WeightTree → ℕ × ℕ × WeightTree
  | .leaf w => (w, 0, .leaf c)
  | .branch l r =>
    if l.maxDepth = 0 ∧ r.maxDepth = 0 then
      (l.sum, r.sum, .leaf c)
    else if r.maxDepth ≤ l.maxDepth then
      let res := contractMaxCherry c l
      (res.1, res.2.1, .branch res.2.2 r)
    else
      let res := contractMaxCherry c r
      (res.1, res.2.1, .branch l res.2.2)

theorem contractMaxCherry_spec (c : ℕ) {T : WeightTree} (hD : 1 ≤ T.maxDepth) :
    let res := contractMaxCherry c T
    (∃ M : Multiset ℕ,
      T.leafMultiset = M + ({res.1} + {res.2.1}) ∧
      res.2.2.leafMultiset = M + {c}) ∧
      res.2.2.maxDepth ≤ T.maxDepth ∧
      res.2.2.sum + (res.1 + res.2.1) = T.sum + c ∧
      res.2.2.cost + T.maxDepth * (res.1 + res.2.1) = T.cost + (T.maxDepth - 1) * c := by
  induction T with
  | leaf w => simp at hD
  | branch l r ihl ihr =>
    by_cases h0 : l.maxDepth = 0 ∧ r.maxDepth = 0
    · obtain ⟨hlM, hlC⟩ := leafMultiset_eq_of_maxDepth_eq_zero h0.1
      obtain ⟨hrM, hrC⟩ := leafMultiset_eq_of_maxDepth_eq_zero h0.2
      simp only [contractMaxCherry, h0.1, h0.2, and_self, ↓reduceIte,
        leafMultiset_branch, leafMultiset_leaf, maxDepth_branch, maxDepth_leaf,
        sum_branch, sum_leaf, cost_branch, cost_leaf, hlM, hrM, hlC, hrC]
      refine ⟨⟨0, by simp, by simp⟩, by simp, by omega, by simp⟩
    · by_cases hcond : r.maxDepth ≤ l.maxDepth
      · have hlD : 1 ≤ l.maxDepth := by omega
        obtain ⟨⟨M, hTM, hM⟩, hdep, hsum, hcost⟩ := ihl hlD
        have hmax : max l.maxDepth r.maxDepth = l.maxDepth := max_eq_left hcond
        simp only [contractMaxCherry, h0, ↓reduceIte, hcond,
          leafMultiset_branch, maxDepth_branch, sum_branch, cost_branch, hmax,
          Nat.add_sub_cancel]
        refine ⟨⟨M + r.leafMultiset, ?_, ?_⟩, ?_, by omega, ?_⟩
        · rw [hTM]; ac_rfl
        · rw [hM]; ac_rfl
        · have hmax' : max (contractMaxCherry c l).2.2.maxDepth r.maxDepth ≤ l.maxDepth :=
            max_le hdep hcond
          omega
        · have h1 : (l.maxDepth + 1) *
              ((contractMaxCherry c l).1 + (contractMaxCherry c l).2.1) =
              l.maxDepth * ((contractMaxCherry c l).1 + (contractMaxCherry c l).2.1) +
              ((contractMaxCherry c l).1 + (contractMaxCherry c l).2.1) := by ring
          have h2 : l.maxDepth * c = (l.maxDepth - 1) * c + c := by
            cases h : l.maxDepth with
            | zero => omega
            | succ k => simp [Nat.succ_mul]
          omega
      · have hrD : 1 ≤ r.maxDepth := by omega
        obtain ⟨⟨M, hTM, hM⟩, hdep, hsum, hcost⟩ := ihr hrD
        have hle' : l.maxDepth ≤ r.maxDepth := le_of_not_ge hcond
        have hmax : max l.maxDepth r.maxDepth = r.maxDepth := max_eq_right hle'
        simp only [contractMaxCherry, h0, ↓reduceIte, hcond,
          leafMultiset_branch, maxDepth_branch, sum_branch, cost_branch, hmax,
          Nat.add_sub_cancel]
        refine ⟨⟨l.leafMultiset + M, ?_, ?_⟩, ?_, by omega, ?_⟩
        · rw [hTM]; ac_rfl
        · rw [hM]; ac_rfl
        · have hmax' : max l.maxDepth (contractMaxCherry c r).2.2.maxDepth ≤ r.maxDepth :=
            max_le hle' hdep
          omega
        · have h1 : (r.maxDepth + 1) *
              ((contractMaxCherry c r).1 + (contractMaxCherry c r).2.1) =
              r.maxDepth * ((contractMaxCherry c r).1 + (contractMaxCherry c r).2.1) +
              ((contractMaxCherry c r).1 + (contractMaxCherry c r).2.1) := by ring
          have h2 : r.maxDepth * c = (r.maxDepth - 1) * c + c := by
            cases h : r.maxDepth with
            | zero => omega
            | succ k => simp [Nat.succ_mul]
          omega

/-- Multiset helper: if `M + ({a} + {b}) = N + ({w₁} + {w₂})` and `∀ x y, {x} + {y} ≤
N + ({w₁} + {w₂}) → w₁ + w₂ ≤ x + y`, then we can transform any `T₁` with
`T₁.leafMultiset = M + {c}` into `T'` with `T'.leafMultiset = N + {c}` and
`T'.cost + T₁.maxDepth * (w₁ + w₂) ≤ T₁.cost + T₁.maxDepth * (a + b)`. -/
private lemma exists_replace_pair {a b w₁ w₂ c : ℕ} {M N : Multiset ℕ} {T₁ : WeightTree}
    (hT₁ : T₁.leafMultiset = M + {c})
    (hMN : M + ({a} + {b}) = N + ({w₁} + {w₂}))
    (hmin : ∀ x y : ℕ, {x} + {y} ≤ N + ({w₁} + {w₂}) → w₁ + w₂ ≤ x + y) :
    ∃ T' : WeightTree,
      T'.leafMultiset = N + {c} ∧
      T'.maxDepth = T₁.maxDepth ∧
      T'.cost + T₁.maxDepth * (w₁ + w₂) ≤ T₁.cost + T₁.maxDepth * (a + b) := by
  have hab_le : w₁ + w₂ ≤ a + b := by
    apply hmin a b
    rw [← hMN]
    exact Multiset.le_add_left _ _
  by_cases hw₁ : w₁ ∈ M
  · have hM₁ : M = M.erase w₁ + {w₁} := multiset_eq_erase_add_singleton hw₁
    have hMN₁ : M.erase w₁ + ({a} + {b}) = N + {w₂} := by
      have h : (M.erase w₁ + ({a} + {b})) + {w₁} = (N + {w₂}) + {w₁} := by
        calc
          (M.erase w₁ + ({a} + {b})) + {w₁} = (M.erase w₁ + {w₁}) + ({a} + {b}) := by ac_rfl
          _ = M + ({a} + {b}) := by rw [← hM₁]
          _ = N + ({w₁} + {w₂}) := hMN
          _ = (N + {w₂}) + {w₁} := by ac_rfl
      exact add_right_cancel h
    by_cases hw₂ : w₂ ∈ M.erase w₁
    · have hM₂ : M.erase w₁ = (M.erase w₁).erase w₂ + {w₂} :=
        multiset_eq_erase_add_singleton hw₂
      have hN_eq : N = (M.erase w₁).erase w₂ + ({a} + {b}) := by
        have h : ((M.erase w₁).erase w₂ + ({a} + {b})) + {w₂} = N + {w₂} := by
          calc
            ((M.erase w₁).erase w₂ + ({a} + {b})) + {w₂} =
              ((M.erase w₁).erase w₂ + {w₂}) + ({a} + {b}) := by ac_rfl
            _ = M.erase w₁ + ({a} + {b}) := by rw [← hM₂]
            _ = N + {w₂} := hMN₁
        exact (add_right_cancel h).symm
      have hw₁_le_a : w₁ ≤ a := by
        have hpair : {a} + {w₂} ≤ N + ({w₁} + {w₂}) := by
          have heq : N + ({w₁} + {w₂}) =
              ((M.erase w₁).erase w₂ + {b} + {w₁}) + ({a} + {w₂}) := by
            rw [hN_eq]; ac_rfl
          rw [heq]
          exact Multiset.le_add_left _ _
        have hle := hmin a w₂ hpair
        omega
      have hw₂_le_b : w₂ ≤ b := by
        have hpair : {w₁} + {b} ≤ N + ({w₁} + {w₂}) := by
          have heq : N + ({w₁} + {w₂}) =
              ((M.erase w₁).erase w₂ + {a} + {w₂}) + ({w₁} + {b}) := by
            rw [hN_eq]; ac_rfl
          rw [heq]
          exact Multiset.le_add_left _ _
        have hle := hmin w₁ b hpair
        omega
      have hw₁_T₁ : w₁ ∈ T₁.leafMultiset := by
        rw [hT₁]; exact Multiset.mem_add.mpr (Or.inl hw₁)
      have hT₂_M : (replaceOneLeaf w₁ a T₁).leafMultiset = M.erase w₁ + {a} + {c} := by
        rw [leafMultiset_replaceOneLeaf a hw₁_T₁, hT₁,
          Multiset.erase_add_left_pos _ hw₁]
        ac_rfl
      have hw₂_T₂ : w₂ ∈ (replaceOneLeaf w₁ a T₁).leafMultiset := by
        rw [hT₂_M]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hw₂)))
      refine ⟨replaceOneLeaf w₂ b (replaceOneLeaf w₁ a T₁), ?_, ?_, ?_⟩
      · rw [leafMultiset_replaceOneLeaf b hw₂_T₂, hT₂_M,
          Multiset.erase_add_left_pos _ (Multiset.mem_add.mpr (Or.inl hw₂)),
          Multiset.erase_add_left_pos _ hw₂, hN_eq]
        ac_rfl
      · rw [maxDepth_replaceOneLeaf, maxDepth_replaceOneLeaf]
      · have hc₁ := cost_replaceOneLeaf_le hw₁_T₁ hw₁_le_a
        have hc₂ := cost_replaceOneLeaf_le hw₂_T₂ hw₂_le_b
        rw [maxDepth_replaceOneLeaf] at hc₂
        have hmul : T₁.maxDepth * (a - w₁) + T₁.maxDepth * (b - w₂) +
            T₁.maxDepth * (w₁ + w₂) = T₁.maxDepth * (a + b) := by
          rw [← mul_add, ← mul_add]
          congr 1
          omega
        omega
    · have hw₂_ab : w₂ = a ∨ w₂ = b := by
        have hmem : w₂ ∈ M.erase w₁ + ({a} + {b}) := by
          rw [hMN₁]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self w₂))
        rcases (Multiset.mem_add.mp hmem).resolve_left hw₂ |> Multiset.mem_add.mp with ha | hb
        · exact Or.inl (Multiset.mem_singleton.mp ha)
        · exact Or.inr (Multiset.mem_singleton.mp hb)
      rcases hw₂_ab with rfl | rfl
      · have hN_eq : N = M.erase w₁ + {b} := by
          have h : (M.erase w₁ + {b}) + {w₂} = N + {w₂} := by
            calc
              (M.erase w₁ + {b}) + {w₂} = M.erase w₁ + ({w₂} + {b}) := by ac_rfl
              _ = N + {w₂} := hMN₁
          exact (add_right_cancel h).symm
        have hw₁_le_b : w₁ ≤ b := by omega
        have hw₁_T₁ : w₁ ∈ T₁.leafMultiset := by
          rw [hT₁]; exact Multiset.mem_add.mpr (Or.inl hw₁)
        refine ⟨replaceOneLeaf w₁ b T₁, ?_, maxDepth_replaceOneLeaf _ _ _, ?_⟩
        · rw [leafMultiset_replaceOneLeaf b hw₁_T₁, hT₁,
            Multiset.erase_add_left_pos _ hw₁, hN_eq]
          ac_rfl
        · have hc₁ := cost_replaceOneLeaf_le hw₁_T₁ hw₁_le_b
          have hmul : T₁.maxDepth * (b - w₁) + T₁.maxDepth * (w₁ + w₂) =
              T₁.maxDepth * (w₂ + b) := by
            rw [← mul_add]; congr 1; omega
          omega
      · have hN_eq : N = M.erase w₁ + {a} := by
          have h : (M.erase w₁ + {a}) + {w₂} = N + {w₂} := by
            calc
              (M.erase w₁ + {a}) + {w₂} = M.erase w₁ + ({a} + {w₂}) := by ac_rfl
              _ = N + {w₂} := hMN₁
          exact (add_right_cancel h).symm
        have hw₁_le_a : w₁ ≤ a := by omega
        have hw₁_T₁ : w₁ ∈ T₁.leafMultiset := by
          rw [hT₁]; exact Multiset.mem_add.mpr (Or.inl hw₁)
        refine ⟨replaceOneLeaf w₁ a T₁, ?_, maxDepth_replaceOneLeaf _ _ _, ?_⟩
        · rw [leafMultiset_replaceOneLeaf a hw₁_T₁, hT₁,
            Multiset.erase_add_left_pos _ hw₁, hN_eq]
          ac_rfl
        · have hc₁ := cost_replaceOneLeaf_le hw₁_T₁ hw₁_le_a
          have hmul : T₁.maxDepth * (a - w₁) + T₁.maxDepth * (w₁ + w₂) =
              T₁.maxDepth * (a + w₂) := by
            rw [← mul_add]; congr 1; omega
          omega
  · have hw₁_ab : w₁ = a ∨ w₁ = b := by
      have hmem : w₁ ∈ M + ({a} + {b}) := by
        rw [hMN]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_singleton_self w₁))))
      rcases (Multiset.mem_add.mp hmem).resolve_left hw₁ |> Multiset.mem_add.mp with ha | hb
      · exact Or.inl (Multiset.mem_singleton.mp ha)
      · exact Or.inr (Multiset.mem_singleton.mp hb)
    rcases hw₁_ab with rfl | rfl
    · have hMN₂ : M + {b} = N + {w₂} := by
        have h : (M + {b}) + {w₁} = (N + {w₂}) + {w₁} := by
          calc
            (M + {b}) + {w₁} = M + ({w₁} + {b}) := by ac_rfl
            _ = N + ({w₁} + {w₂}) := hMN
            _ = (N + {w₂}) + {w₁} := by ac_rfl
        exact add_right_cancel h
      by_cases hw₂ : w₂ ∈ M
      · have hM₂ : M = M.erase w₂ + {w₂} := multiset_eq_erase_add_singleton hw₂
        have hN_eq : N = M.erase w₂ + {b} := by
          have h : (M.erase w₂ + {b}) + {w₂} = N + {w₂} := by
            calc
              (M.erase w₂ + {b}) + {w₂} = (M.erase w₂ + {w₂}) + {b} := by ac_rfl
              _ = M + {b} := by rw [← hM₂]
              _ = N + {w₂} := hMN₂
          exact (add_right_cancel h).symm
        have hw₂_le_b : w₂ ≤ b := by omega
        have hw₂_T₁ : w₂ ∈ T₁.leafMultiset := by
          rw [hT₁]; exact Multiset.mem_add.mpr (Or.inl hw₂)
        refine ⟨replaceOneLeaf w₂ b T₁, ?_, maxDepth_replaceOneLeaf _ _ _, ?_⟩
        · rw [leafMultiset_replaceOneLeaf b hw₂_T₁, hT₁,
            Multiset.erase_add_left_pos _ hw₂, hN_eq]
          ac_rfl
        · have hc₁ := cost_replaceOneLeaf_le hw₂_T₁ hw₂_le_b
          have hmul : T₁.maxDepth * (b - w₂) + T₁.maxDepth * (w₁ + w₂) =
              T₁.maxDepth * (w₁ + b) := by
            rw [← mul_add]; congr 1; omega
          omega
      · have hw₂_b : w₂ = b := by
          have hmem : w₂ ∈ M + {b} := by
            rw [hMN₂]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self w₂))
          exact Multiset.mem_singleton.mp ((Multiset.mem_add.mp hmem).resolve_left hw₂)
        subst hw₂_b
        have hN_eq : M = N := add_right_cancel hMN₂
        subst hN_eq
        exact ⟨T₁, hT₁, rfl, le_refl _⟩
    · have hMN₂ : M + {a} = N + {w₂} := by
        have h : (M + {a}) + {w₁} = (N + {w₂}) + {w₁} := by
          calc
            (M + {a}) + {w₁} = M + ({a} + {w₁}) := by ac_rfl
            _ = N + ({w₁} + {w₂}) := hMN
            _ = (N + {w₂}) + {w₁} := by ac_rfl
        exact add_right_cancel h
      by_cases hw₂ : w₂ ∈ M
      · have hM₂ : M = M.erase w₂ + {w₂} := multiset_eq_erase_add_singleton hw₂
        have hN_eq : N = M.erase w₂ + {a} := by
          have h : (M.erase w₂ + {a}) + {w₂} = N + {w₂} := by
            calc
              (M.erase w₂ + {a}) + {w₂} = (M.erase w₂ + {w₂}) + {a} := by ac_rfl
              _ = M + {a} := by rw [← hM₂]
              _ = N + {w₂} := hMN₂
          exact (add_right_cancel h).symm
        have hw₂_le_a : w₂ ≤ a := by omega
        have hw₂_T₁ : w₂ ∈ T₁.leafMultiset := by
          rw [hT₁]; exact Multiset.mem_add.mpr (Or.inl hw₂)
        refine ⟨replaceOneLeaf w₂ a T₁, ?_, maxDepth_replaceOneLeaf _ _ _, ?_⟩
        · rw [leafMultiset_replaceOneLeaf a hw₂_T₁, hT₁,
            Multiset.erase_add_left_pos _ hw₂, hN_eq]
          ac_rfl
        · have hc₁ := cost_replaceOneLeaf_le hw₂_T₁ hw₂_le_a
          have hmul : T₁.maxDepth * (a - w₂) + T₁.maxDepth * (w₁ + w₂) =
              T₁.maxDepth * (a + w₁) := by
            rw [← mul_add]; congr 1; omega
          omega
      · have hw₂_a : w₂ = a := by
          have hmem : w₂ ∈ M + {a} := by
            rw [hMN₂]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self w₂))
          exact Multiset.mem_singleton.mp ((Multiset.mem_add.mp hmem).resolve_left hw₂)
        subst hw₂_a
        have hN_eq : M = N := add_right_cancel hMN₂
        subst hN_eq
        refine ⟨T₁, hT₁, rfl, ?_⟩
        rw [add_comm w₂ w₁]

/-- The Huffman greedy exchange lemma on `WeightTree`: given any `T : WeightTree` whose leaf
multiset decomposes as `N + ({w₁} + {w₂})` where `{w₁} + {w₂}` minimizes `x + y` over all
pairs `{x} + {y} ≤ T.leafMultiset`, there exists `T' : WeightTree` with leaf multiset
`N + {w₁ + w₂}` such that `T'.cost + (w₁ + w₂) ≤ T.cost`.
Source: `entropy.tex`, lines 454–503 (Theorem 13). -/
theorem exists_contract_of_min_pair {w₁ w₂ : ℕ} {N : Multiset ℕ} (T : WeightTree)
    (hT : T.leafMultiset = N + ({w₁} + {w₂}))
    (hmin : ∀ x y : ℕ, {x} + {y} ≤ N + ({w₁} + {w₂}) → w₁ + w₂ ≤ x + y) :
    ∃ T' : WeightTree,
      T'.leafMultiset = N + {w₁ + w₂} ∧
      T'.cost + (w₁ + w₂) ≤ T.cost := by
  have hcard : 2 ≤ Multiset.card T.leafMultiset := by
    rw [hT, Multiset.card_add]
    simp
  have hD : 1 ≤ T.maxDepth := maxDepth_pos_of_card_ge_two hcard
  obtain ⟨⟨M, hTM, hT₁_M⟩, hdep, _, hcost⟩ := contractMaxCherry_spec (w₁ + w₂) hD
  have hMN : M + ({(contractMaxCherry (w₁ + w₂) T).1} +
      {(contractMaxCherry (w₁ + w₂) T).2.1}) = N + ({w₁} + {w₂}) := by
    rw [← hTM, hT]
  obtain ⟨T', hT'_M, _, hT'_cost⟩ := exists_replace_pair hT₁_M hMN hmin
  refine ⟨T', hT'_M, ?_⟩
  have hab_le : w₁ + w₂ ≤ (contractMaxCherry (w₁ + w₂) T).1 +
      (contractMaxCherry (w₁ + w₂) T).2.1 := by
    apply hmin
    rw [← hMN]
    exact Multiset.le_add_left _ _
  have hdepth_mul : (contractMaxCherry (w₁ + w₂) T).2.2.maxDepth *
      (((contractMaxCherry (w₁ + w₂) T).1 + (contractMaxCherry (w₁ + w₂) T).2.1) - (w₁ + w₂)) ≤
      T.maxDepth *
        (((contractMaxCherry (w₁ + w₂) T).1 + (contractMaxCherry (w₁ + w₂) T).2.1) -
          (w₁ + w₂)) :=
    Nat.mul_le_mul_right _ hdep
  have hD_mul : (T.maxDepth - 1) * (w₁ + w₂) + (w₁ + w₂) = T.maxDepth * (w₁ + w₂) := by
    cases h : T.maxDepth with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  have hT₁_sub : (contractMaxCherry (w₁ + w₂) T).2.2.maxDepth *
      ((contractMaxCherry (w₁ + w₂) T).1 + (contractMaxCherry (w₁ + w₂) T).2.1) =
      (contractMaxCherry (w₁ + w₂) T).2.2.maxDepth * (w₁ + w₂) +
        (contractMaxCherry (w₁ + w₂) T).2.2.maxDepth *
          (((contractMaxCherry (w₁ + w₂) T).1 + (contractMaxCherry (w₁ + w₂) T).2.1) -
            (w₁ + w₂)) := by
    rw [← mul_add]; congr 1; omega
  have hT_sub : T.maxDepth *
      ((contractMaxCherry (w₁ + w₂) T).1 + (contractMaxCherry (w₁ + w₂) T).2.1) =
      T.maxDepth * (w₁ + w₂) +
        T.maxDepth *
          (((contractMaxCherry (w₁ + w₂) T).1 + (contractMaxCherry (w₁ + w₂) T).2.1) -
            (w₁ + w₂)) := by
    rw [← mul_add]; congr 1; omega
  omega

end WeightTree

/-- Every monomial tree $\Delta_X$ over $X$ corresponds to a `WeightTree` $T$ whose leaf
multiset is the multiset of monomial norms $\{X(a) \mid a \in X.\mathrm{support}\}$ and whose
cost equals $W(\Delta_X)$.
Source: `entropy.tex`, lines 370–376 and 406–413. -/
theorem IsMonomialTree.exists_weightTree {A : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    (hΔ : IsMonomialTree Δ_X X) :
    ∃ T : WeightTree,
      T.leafMultiset = X.support.val.map (fun a => X a) ∧
      T.sum = multisetNorm X ∧
      T.cost = treeWeight Δ_X := by
  induction hΔ with
  | @single X hm =>
    rcases isMonomial_iff_exists_single.mp hm with ⟨a, n, hn, rfl⟩
    have hsupp : (Finsupp.single a n).support = {a} := by
      classical
      refine Finset.Subset.antisymm Finsupp.support_single_subset ?_
      rw [Finset.singleton_subset_iff, Finsupp.mem_support_iff]
      simp [hn.ne']
    refine ⟨WeightTree.leaf n, ?_, by simp, by simp⟩
    simp [hsupp]
  | @pair Δ₁ Δ₂ X₁ X₂ h₁₂ h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨T₁, hM₁, hS₁, hC₁⟩
    rcases ih₂ with ⟨T₂, hM₂, hS₂, hC₂⟩
    refine ⟨WeightTree.branch T₁ T₂, ?_, ?_, ?_⟩
    · rw [WeightTree.leafMultiset_branch, hM₁, hM₂]
      classical
      have hdisj : Disjoint X₁.support X₂.support :=
        areDisjoint_iff_disjoint_support.mp h₁₂
      have hsupp : (X₁ + X₂).support = X₁.support ∪ X₂.support := by
        ext a
        simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]
        omega
      have hval : (X₁.support ∪ X₂.support).val = X₁.support.val + X₂.support.val := by
        rw [← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
      rw [hsupp, hval, Multiset.map_add]
      congr 1
      · refine Multiset.map_congr rfl (fun a ha => ?_)
        have ha₂ : X₂ a = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj ha)
        simp [ha₂]
      · refine Multiset.map_congr rfl (fun a ha => ?_)
        have ha₁ : X₁ a = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj ha)
        simp [ha₁]
    · rw [WeightTree.sum_branch, hS₁, hS₂, multisetNorm_add]
    · rw [WeightTree.cost_branch, hC₁, hC₂, hS₁, hS₂,
        treeWeight_pair h₁₂ h₁.isTreeOver h₂.isTreeOver]

end Papers.arxiv_2107_11208
