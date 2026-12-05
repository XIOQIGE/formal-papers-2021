module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Lewis, Fabian Salinas, "Optimal
   pebbling of complete binary trees and a meta-Fibonacci sequence", arXiv:2109.07328,
   https://arxiv.org/abs/2109.07328. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import PaperLib.Combinatorics.GraphPebbling.WeightBound
public import Papers.arxiv_2109_07328.UpperBound

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Liquid Weight, the `t_m` Sequence, and the Optimal Pebbling Number of `T^h`

This module formalizes Section 4 ("The lower bound of $\pi^*(T^h)$") and the combined main theorem
of Lewis and Salinas (`arXiv:2109.07328v1`), proving `(SimpleGraph.perfectBinaryTree h)
.optimalPebblingNumber = 2 ^ h - kMax h` for all `h : ℕ` under standard Lean axioms.

- We decompose `perfectBinaryTree h` into its leftmost root-to-leaf spine and remainder, establish
  the exact dyadic liquid-weight identities for spine, remainder, and total `pebblingWeight` at
  `PerfectBinaryTreeVertex.leftmostLeaf h`, and deduce Lemma `lem:necessary`
  (`2 ^ (h + 1) ≤ 3 * pebblingSize f - configCapacity f`) via liquid pebbling for symmetric even
  configurations.
- We define the companion sequence `cSeq` (`c_1 = 2`, `c_k = 3 * 2^k - 2` for `k ≥ 2`), prove
  Lemma `subadditive` (`3 c_1 + ∑_{k=2}^i c_k = c_{i+1} - 2 (i + 1)`), construct the binary
  configurations `psiConfig h m` and sequence `tSeq m`, and prove that `psiConfig h m` maximizes
  `3 n(f) - c(f)` among symmetric even configurations of total weight `m`.
- Using recursive subtree reduction (`isPebblingSolvable_perfectBinaryTree_succ_iff`), we prove the
  general lower bounds `2 ^ (h + 1) ≤ 3 * pebblingSize f - configCapacity f` and
  `2 ^ (h + 1) ≤ tSeq (pebblingSize f)` for arbitrary pebbling configurations `f` on
  `perfectBinaryTree h`, without symmetry or parity assumptions.
- Following the three-case `μ`-expansion analysis of `2 ^ h`, we prove
  `tSeq (2 ^ h - kMax h - 1) < 2 ^ (h + 1)`, establish Theorem `MainLowerResult`
  (`2 ^ h - kMax h ≤ (perfectBinaryTree h).optimalPebblingNumber`), combine with
  `optimalPebblingNumber_perfectBinaryTree_le` to obtain the exact formula
  `(perfectBinaryTree h).optimalPebblingNumber = 2 ^ h - kMax h`, and deduce Fu–Shiue's
  symmetric-even optimality theorem unconditionally.

## Main declarations

* `Papers.arxiv_2109_07328.isOnLeftSpine`, `Papers.arxiv_2109_07328.spinePebblingWeight`,
  `Papers.arxiv_2109_07328.remainderPebblingWeight`,
  `Papers.arxiv_2109_07328.pebblingWeight_leftmostLeaf_ofLevelWeights`:
  spine-and-remainder decomposition and exact dyadic liquid-weight formulas.
* `Papers.arxiv_2109_07328.two_pow_succ_le_three_mul_pebblingSize_sub_configCapacity`,
  `Papers.arxiv_2109_07328.two_pow_succ_le_three_mul_total_sub_capacity_of_isSymmetric_isEven`:
  Lemma `lem:necessary` for general and symmetric-even configurations.
* `Papers.arxiv_2109_07328.cSeq`,
  `Papers.arxiv_2109_07328.three_mul_cSeq_one_add_sum_Icc`:
  sequence `c_k` and Lemma `subadditive`.
* `Papers.arxiv_2109_07328.psiConfig`, `Papers.arxiv_2109_07328.tSeq`,
  `Papers.arxiv_2109_07328.three_mul_pebblingSize_psiConfig_sub_configCapacity`:
  binary configurations `ψ_{h,m}` and sequence `t_m`.
* `Papers.arxiv_2109_07328.tSeq_two_pow_sub_kMax_sub_one_lt`,
  `Papers.arxiv_2109_07328.le_optimalPebblingNumber_perfectBinaryTree`:
  strict bound `t_{2^h - k(h) - 1} < 2^{h+1}` and Theorem `MainLowerResult`.
* `Papers.arxiv_2109_07328.IsOptimalPebbling`,
  `Papers.arxiv_2109_07328.optimalPebblingNumber_perfectBinaryTree`,
  `Papers.arxiv_2109_07328.isOptimalPebbling_symmConfig_kMax`,
  `Papers.arxiv_2109_07328.exists_isSymmetric_isEven_isOptimalPebbling`:
  exact optimal pebbling number `π*(T^h) = 2^h - k(h)` and optimal symmetric even configurations.

## Source correspondence

* §1.2 (`Paper.tex`, lines 191–205):
  `optimalPebblingNumber_perfectBinaryTree`, `isOptimalPebbling_symmConfig_kMax`,
  `optimalPebblingNumber_perfectBinaryTree_five`.
* §4 (``, ``, Eq. ``, `Paper.tex`,
  lines 676–748): `isOnLeftSpine`, `spinePebblingWeight`, `remainderPebblingWeight`,
  `spinePebblingWeight_ofLevelWeights`, `remainderPebblingWeight_ofLevelWeights`,
  `pebblingWeight_leftmostLeaf_ofLevelWeights`,
  `pebblingWeight_leftmostLeaf_of_isSymmetric_isEven`,
  `two_pow_succ_le_three_mul_total_sub_capacity_of_isSymmetric_isEven`,
  `two_pow_succ_le_three_mul_pebblingSize_sub_configCapacity`,
  `IsOptimalPebbling`, `exists_isSymmetric_isEven_isOptimalPebbling`,
  `isOptimalPebbling_of_forall_isSymmetric_isEven_le`.
* §4 (``, Eq. ``, ``, `Paper.tex`,
  lines 751–857): `cSeq`, `three_mul_cSeq_one_add_sum_Icc`, `psiWeights`, `psiConfig`, `tSeq`,
  `pebblingSize_psiConfig`, `three_mul_pebblingSize_psiConfig_sub_configCapacity`,
  `three_mul_pebblingSize_sub_configCapacity_le_tSeq_of_isSymmetric_isEven`,
  `two_pow_succ_le_tSeq_pebblingSize`, `two_pow_sub_kMax_eq`,
  `tSeq_two_pow_sub_kMax_sub_one_lt`, `le_optimalPebblingNumber_perfectBinaryTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07328

open SimpleGraph

/-! ### Spine-and-remainder dyadic liquid weight and Lemma `lem:necessary` -/

private lemma sum_perfectBinaryTreeVertex_zero {α : Type*} [AddCommMonoid α]
    (F : PerfectBinaryTreeVertex 0 → α) :
    ∑ v : PerfectBinaryTreeVertex 0, F v = F .root := by
  rw [Fintype.sum_equiv perfectBinaryTreeVertexZeroEquiv F (fun _ ↦ F .root)
    (fun v ↦ by cases v; rfl)]
  simp

private lemma sum_perfectBinaryTreeVertex_succ {α : Type*} [AddCommMonoid α] {h : ℕ}
    (F : PerfectBinaryTreeVertex (h + 1) → α) :
    ∑ v : PerfectBinaryTreeVertex (h + 1), F v =
      F .root + (∑ u : PerfectBinaryTreeVertex h, F (.left u)) +
        ∑ u : PerfectBinaryTreeVertex h, F (.right u) := by
  rw [Fintype.sum_equiv (perfectBinaryTreeVertexSuccEquiv h) F
    (Sum.elim (fun _ ↦ F .root) (Sum.elim (fun u ↦ F (.left u)) (fun u ↦ F (.right u))))
    (fun v ↦ by cases v <;> rfl)]
  simp [Fintype.sum_sum_type, add_assoc]

private lemma sum_depth_perfectBinaryTreeVertex_real (h : ℕ) (g : ℕ → ℝ) :
    ∑ v : PerfectBinaryTreeVertex h, g v.depth =
      ∑ i ∈ Finset.range (h + 1), (2 : ℝ) ^ i * g i := by
  induction h generalizing g with
  | zero =>
    rw [sum_perfectBinaryTreeVertex_zero]
    simp
  | succ h ih =>
    rw [sum_perfectBinaryTreeVertex_succ]
    simp only [PerfectBinaryTreeVertex.depth_root, PerfectBinaryTreeVertex.depth_left,
      PerfectBinaryTreeVertex.depth_right]
    rw [ih (fun i ↦ g (i + 1))]
    conv_rhs => rw [Finset.sum_range_succ']
    have htwo :
        ∑ i ∈ Finset.range (h + 1), (2 : ℝ) ^ (i + 1) * g (i + 1) =
          (∑ i ∈ Finset.range (h + 1), (2 : ℝ) ^ i * g (i + 1)) +
            ∑ i ∈ Finset.range (h + 1), (2 : ℝ) ^ i * g (i + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [htwo]
    ring

/-- Boolean predicate testing whether a vertex of `perfectBinaryTree h` lies on the leftmost
root-to-leaf spine connecting `.root` to `PerfectBinaryTreeVertex.leftmostLeaf h`. -/
def isOnLeftSpine : {h : ℕ} → PerfectBinaryTreeVertex h → Bool
  | _, .root => true
  | _ + 1, .left u => isOnLeftSpine u
  | _ + 1, .right _ => false

@[simp]
theorem isOnLeftSpine_root (h : ℕ) : isOnLeftSpine (.root : PerfectBinaryTreeVertex h) = true := by
  cases h <;> rfl

@[simp]
theorem isOnLeftSpine_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    isOnLeftSpine (PerfectBinaryTreeVertex.left u) = isOnLeftSpine u := by rfl

@[simp]
theorem isOnLeftSpine_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    isOnLeftSpine (PerfectBinaryTreeVertex.right u) = false := by rfl

/-- `isOnLeftSpine v` holds if and only if `v` belongs to the unique root-to-leaf walk to
`PerfectBinaryTreeVertex.leftmostLeaf h`. -/
theorem isOnLeftSpine_eq_true_iff_mem_walkFromRoot_leftmostLeaf {h : ℕ}
    (v : PerfectBinaryTreeVertex h) :
    isOnLeftSpine v = true ↔
      v ∈ (walkFromRoot (PerfectBinaryTreeVertex.leftmostLeaf h)).support := by
  induction h with
  | zero =>
    cases v
    simp [PerfectBinaryTreeVertex.leftmostLeaf_zero, walkFromRoot_root]
  | succ h ih =>
    cases v with
    | root =>
      simp [PerfectBinaryTreeVertex.leftmostLeaf_succ, support_walkFromRoot_left]
    | left u =>
      simp [PerfectBinaryTreeVertex.leftmostLeaf_succ, support_walkFromRoot_left, ih u]
    | right u =>
      simp [PerfectBinaryTreeVertex.leftmostLeaf_succ, support_walkFromRoot_left]

private lemma mul_two_zpow_neg_eq_div (x : ℝ) (d : ℕ) :
    x * (2 : ℝ) ^ (-(d : ℤ)) = x / (2 : ℝ) ^ d := by
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Dyadic liquid contribution to `PerfectBinaryTreeVertex.leftmostLeaf h` from vertices on the
leftmost spine. -/
noncomputable def spinePebblingWeight (h : ℕ) (f : PerfectBinaryTreeVertex h → ℕ) : ℝ :=
  ∑ v : PerfectBinaryTreeVertex h,
    if isOnLeftSpine v then
      (f v : ℝ) / (2 : ℝ) ^ (perfectBinaryTree h).dist (PerfectBinaryTreeVertex.leftmostLeaf h) v
    else 0

theorem spinePebblingWeight_def (h : ℕ) (f : PerfectBinaryTreeVertex h → ℕ) :
    spinePebblingWeight h f =
      ∑ v : PerfectBinaryTreeVertex h,
        if isOnLeftSpine v then
          (f v : ℝ) /
            (2 : ℝ) ^ (perfectBinaryTree h).dist (PerfectBinaryTreeVertex.leftmostLeaf h) v
        else 0 := by rfl

/-- Dyadic liquid contribution to `PerfectBinaryTreeVertex.leftmostLeaf h` from vertices in the
remainder (complement of the leftmost spine). -/
noncomputable def remainderPebblingWeight (h : ℕ) (f : PerfectBinaryTreeVertex h → ℕ) : ℝ :=
  ∑ v : PerfectBinaryTreeVertex h,
    if isOnLeftSpine v then 0
    else
      (f v : ℝ) / (2 : ℝ) ^ (perfectBinaryTree h).dist (PerfectBinaryTreeVertex.leftmostLeaf h) v

theorem remainderPebblingWeight_def (h : ℕ) (f : PerfectBinaryTreeVertex h → ℕ) :
    remainderPebblingWeight h f =
      ∑ v : PerfectBinaryTreeVertex h,
        if isOnLeftSpine v then 0
        else
          (f v : ℝ) /
            (2 : ℝ) ^ (perfectBinaryTree h).dist (PerfectBinaryTreeVertex.leftmostLeaf h) v := by
  rfl

/-- Partition of `pebblingWeight` at `leftmostLeaf h` into spine and remainder contributions. -/
theorem pebblingWeight_leftmostLeaf_eq_spine_add_remainder (h : ℕ)
    (f : PerfectBinaryTreeVertex h → ℕ) :
    (perfectBinaryTree h).pebblingWeight f (PerfectBinaryTreeVertex.leftmostLeaf h) =
      spinePebblingWeight h f + remainderPebblingWeight h f := by
  rw [(connected_perfectBinaryTree h).pebblingWeight_eq,
    spinePebblingWeight_def, remainderPebblingWeight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [SimpleGraph.dist_comm, mul_two_zpow_neg_eq_div]
  cases isOnLeftSpine v <;> simp

/-- Spine liquid contribution formula `2 n(f) / 2^{h+1}` for any symmetric configuration
`ofLevelWeights h w`. -/
theorem spinePebblingWeight_ofLevelWeights (h : ℕ) (w : ℕ → ℕ) :
    spinePebblingWeight h (ofLevelWeights h w) =
      (2 * pebblingSize (ofLevelWeights h w) : ℝ) / (2 : ℝ) ^ (h + 1) := by
  induction h generalizing w with
  | zero =>
    rw [spinePebblingWeight_def, sum_perfectBinaryTreeVertex_zero]
    simp only [isOnLeftSpine_root, ↓reduceIte, PerfectBinaryTreeVertex.leftmostLeaf_zero,
      SimpleGraph.dist_self, pow_zero, div_one, ofLevelWeights_apply,
      PerfectBinaryTreeVertex.depth_root, pebblingSize_perfectBinaryTree_zero]
    ring
  | succ h ih =>
    rw [spinePebblingWeight_def, sum_perfectBinaryTreeVertex_succ]
    simp only [isOnLeftSpine_root, ↓reduceIte, isOnLeftSpine_left, isOnLeftSpine_right,
      Bool.false_eq_true, Finset.sum_const_zero, add_zero,
      PerfectBinaryTreeVertex.leftmostLeaf_succ, dist_perfectBinaryTree_root_right,
      PerfectBinaryTreeVertex.depth_left, PerfectBinaryTreeVertex.depth_leftmostLeaf,
      dist_perfectBinaryTree_left_left, ofLevelWeights_apply, PerfectBinaryTreeVertex.depth_root]
    have hleft :
        (∑ u : PerfectBinaryTreeVertex h,
          if isOnLeftSpine u = true then
            (w (u.depth + 1) : ℝ) /
              (2 : ℝ) ^ (perfectBinaryTree h).dist (PerfectBinaryTreeVertex.leftmostLeaf h) u
          else 0) =
          spinePebblingWeight h (ofLevelWeights h (fun i ↦ w (i + 1))) := by
      rw [spinePebblingWeight_def]
      exact Finset.sum_congr rfl fun u _ ↦ by simp
    rw [hleft, ih (fun i ↦ w (i + 1)), pebblingSize_perfectBinaryTree_succ,
      configShift_ofLevelWeights, configRight_ofLevelWeights, ofLevelWeights_apply,
      PerfectBinaryTreeVertex.depth_root]
    push_cast
    ring

/-- Remainder liquid contribution formula `(∑_{d=1}^h w_d M_d) / 2^{h+1}` for any symmetric
configuration `ofLevelWeights h w`. -/
theorem remainderPebblingWeight_ofLevelWeights (h : ℕ) (w : ℕ → ℕ) :
    remainderPebblingWeight h (ofLevelWeights h w) =
      ((∑ d ∈ Finset.Icc 1 h, w d * mersenne d : ℕ) : ℝ) / (2 : ℝ) ^ (h + 1) := by
  have hrange_eq_Icc :
      ∑ d ∈ Finset.Icc 1 h, w d * mersenne d = ∑ d ∈ Finset.range (h + 1), w d * mersenne d := by
    refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
    · rw [Finset.mem_range] at hx; rw [Finset.mem_Icc] at hnot
      have hx0 : x = 0 := by omega
      subst hx0; simp [mersenne_zero]
  rw [hrange_eq_Icc]
  clear hrange_eq_Icc
  induction h generalizing w with
  | zero =>
    rw [remainderPebblingWeight_def, sum_perfectBinaryTreeVertex_zero]
    simp [mersenne_zero]
  | succ h ih =>
    rw [remainderPebblingWeight_def, sum_perfectBinaryTreeVertex_succ]
    simp only [isOnLeftSpine_root, ↓reduceIte, zero_add, isOnLeftSpine_left, isOnLeftSpine_right,
      Bool.false_eq_true, PerfectBinaryTreeVertex.leftmostLeaf_succ,
      dist_perfectBinaryTree_left_left, dist_perfectBinaryTree_left_right,
      PerfectBinaryTreeVertex.depth_leftmostLeaf, ofLevelWeights_apply,
      PerfectBinaryTreeVertex.depth_left, PerfectBinaryTreeVertex.depth_right]
    have hleft :
        (∑ u : PerfectBinaryTreeVertex h,
          if isOnLeftSpine u = true then 0
          else
            (w (u.depth + 1) : ℝ) /
              (2 : ℝ) ^ (perfectBinaryTree h).dist (PerfectBinaryTreeVertex.leftmostLeaf h) u) =
          remainderPebblingWeight h (ofLevelWeights h (fun i ↦ w (i + 1))) := by
      rw [remainderPebblingWeight_def]
      exact Finset.sum_congr rfl fun u _ ↦ by simp
    have hright :
        (∑ u : PerfectBinaryTreeVertex h, (w (u.depth + 1) : ℝ) / (2 : ℝ) ^ (h + u.depth + 2)) =
          ((∑ i ∈ Finset.range (h + 1), w (i + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (h + 2) := by
      rw [sum_depth_perfectBinaryTreeVertex_real h
        (fun i ↦ (w (i + 1) : ℝ) / (2 : ℝ) ^ (h + i + 2)), Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : (2 : ℝ) ^ (h + i + 2) = (2 : ℝ) ^ i * (2 : ℝ) ^ (h + 2) := by ring
      rw [hpow]
      field_simp
    rw [hleft, ih (fun i ↦ w (i + 1)), hright]
    conv_rhs => arg 1; arg 1; rw [Finset.sum_range_succ']
    have hmers :
        ∑ i ∈ Finset.range (h + 1), w (i + 1) * mersenne (i + 1) + w 0 * mersenne 0 =
          2 * (∑ i ∈ Finset.range (h + 1), w (i + 1) * mersenne i) +
            ∑ i ∈ Finset.range (h + 1), w (i + 1) := by
      simp only [mersenne_zero, mul_zero, add_zero]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mersenne_succ]
      ring
    rw [hmers]
    push_cast
    ring

/-- Explicit dyadic liquid-weight identity at `leftmostLeaf h` for any symmetric configuration
`ofLevelWeights h w`:
`pebblingWeight (ofLevelWeights h w) (leftmostLeaf h) = (3 n(f) - ∑_{i=0}^h w_i) / 2^{h+1}`. -/
theorem pebblingWeight_leftmostLeaf_ofLevelWeights (h : ℕ) (w : ℕ → ℕ) :
    (perfectBinaryTree h).pebblingWeight (ofLevelWeights h w)
        (PerfectBinaryTreeVertex.leftmostLeaf h) =
      ((3 * pebblingSize (ofLevelWeights h w) - ∑ i ∈ Finset.range (h + 1), w i : ℕ) : ℝ) /
        (2 : ℝ) ^ (h + 1) := by
  rw [pebblingWeight_leftmostLeaf_eq_spine_add_remainder, spinePebblingWeight_ofLevelWeights,
    remainderPebblingWeight_ofLevelWeights]
  have hsum_le : ∑ i ∈ Finset.range (h + 1), w i ≤ pebblingSize (ofLevelWeights h w) := by
    rw [pebblingSize_ofLevelWeights]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa using Nat.mul_le_mul_right (w i) (Nat.one_le_two_pow (n := i))
  have hrem_eq :
      ∑ d ∈ Finset.Icc 1 h, w d * mersenne d + ∑ i ∈ Finset.range (h + 1), w i =
        pebblingSize (ofLevelWeights h w) := by
    have hrange :
        ∑ d ∈ Finset.Icc 1 h, w d * mersenne d =
          ∑ i ∈ Finset.range (h + 1), w i * mersenne i := by
      refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
      · rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
      · rw [Finset.mem_range] at hx; rw [Finset.mem_Icc] at hnot
        have hx0 : x = 0 := by omega
        subst hx0; simp [mersenne_zero]
    rw [hrange, ← Finset.sum_add_distrib, pebblingSize_ofLevelWeights]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsucc := succ_mersenne i
    calc
      w i * mersenne i + w i = w i * (mersenne i + 1) := by ring
      _ = 2 ^ i * w i := by rw [hsucc, mul_comm]
  have hnat :
      2 * pebblingSize (ofLevelWeights h w) + ∑ d ∈ Finset.Icc 1 h, w d * mersenne d =
        3 * pebblingSize (ofLevelWeights h w) - ∑ i ∈ Finset.range (h + 1), w i := by
    omega
  rw [← add_div]
  congr 1
  exact_mod_cast hnat

/-- For any symmetric and even configuration `f` on `perfectBinaryTree h`, the dyadic liquid weight
at `leftmostLeaf h` equals `(3 n(f) - c(f)) / 2^{h+1}`. -/
theorem pebblingWeight_leftmostLeaf_of_isSymmetric_isEven {h : ℕ}
    {f : PerfectBinaryTreeVertex h → ℕ} (hsymm : IsSymmetric f) (heven : IsEven f) :
    (perfectBinaryTree h).pebblingWeight f (PerfectBinaryTreeVertex.leftmostLeaf h) =
      ((3 * pebblingSize f - configCapacity f : ℕ) : ℝ) / (2 : ℝ) ^ (h + 1) := by
  conv_lhs => rw [← hsymm.ofLevelWeights_levelWeight]
  rw [pebblingWeight_leftmostLeaf_ofLevelWeights, hsymm.ofLevelWeights_levelWeight,
    ← configCapacity_eq_sum_levelWeight hsymm heven]

/-- Lemma `lem:necessary` (`3 n(f) - c(f) ≥ 2^{h+1}`) for symmetric and even configurations,
proved directly via the spine-and-remainder dyadic liquid-weight identity. -/
theorem two_pow_succ_le_three_mul_total_sub_capacity_of_isSymmetric_isEven {h : ℕ}
    {f : PerfectBinaryTreeVertex h → ℕ} (hsymm : IsSymmetric f) (heven : IsEven f)
    (hf : (perfectBinaryTree h).IsPebblingSolvable f) :
    2 ^ (h + 1) ≤ 3 * pebblingSize f - configCapacity f := by
  have hleaf :
      (perfectBinaryTree h).PebblingReachable f (PerfectBinaryTreeVertex.leftmostLeaf h) :=
    hf (PerfectBinaryTreeVertex.leftmostLeaf h)
  have hwt :
      (1 : ℝ) ≤
        (perfectBinaryTree h).pebblingWeight f (PerfectBinaryTreeVertex.leftmostLeaf h) :=
    hleaf.one_le_pebblingWeight
  rw [pebblingWeight_leftmostLeaf_of_isSymmetric_isEven hsymm heven] at hwt
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (h + 1) := by positivity
  have hmul : ((2 ^ (h + 1) : ℕ) : ℝ) ≤ ((3 * pebblingSize f - configCapacity f : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (le_div_iff₀ hpow_pos).mp hwt |>.trans_eq' (one_mul _)
  exact_mod_cast hmul

/-! ### Companion sequence `cSeq`, Lemma `subadditive`, `psiConfig`, and `tSeq` -/

/-- The auxiliary lower-bound sequence `c_k`, with `c_0 = 0`, `c_1 = 2`, and `c_k = 3 * 2^k - 2`
for `k ≥ 2`. -/
def cSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | k + 2 => 3 * 2 ^ (k + 2) - 2

@[simp]
theorem cSeq_zero : cSeq 0 = 0 := by rfl

@[simp]
theorem cSeq_one : cSeq 1 = 2 := by rfl

theorem cSeq_add_two (k : ℕ) : cSeq (k + 2) = 3 * 2 ^ (k + 2) - 2 := by rfl

/-- Formula `c_k = 3 * 2^k - 2` for every `k ≥ 2`. -/
theorem cSeq_of_two_le {k : ℕ} (hk : 2 ≤ k) : cSeq k = 3 * 2 ^ k - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Identity `c_{i+2} = 2 μ_{i+1}` for all `i : ℕ`. -/
theorem cSeq_add_two_eq_two_mul_muNum (i : ℕ) : cSeq (i + 2) = 2 * muNum (i + 1) := by
  have hm := succ_mersenne (i + 1)
  have hpow : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
  rw [cSeq_add_two, muNum_def]
  omega

/-- Identity `c_{k+1} = 2 μ_k` for `1 ≤ k`. -/
theorem cSeq_succ_eq_two_mul_muNum {k : ℕ} (hk : 1 ≤ k) : cSeq (k + 1) = 2 * muNum k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact cSeq_add_two_eq_two_mul_muNum i

/-- Lemma `subadditive`: `3 c_1 + ∑_{k=2}^i c_k = c_{i+1} - 2 (i + 1)` for `i ≥ 1`. -/
theorem three_mul_cSeq_one_add_sum_Icc {i : ℕ} (hi : 1 ≤ i) :
    3 * cSeq 1 + ∑ k ∈ Finset.Icc 2 i, cSeq k = cSeq (i + 1) - 2 * (i + 1) := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp [cSeq_add_two]
  | succ i hi ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ih]
    have hpow_ge : i + 2 ≤ 2 ^ (i + 1) := by
      have hlt : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
      omega
    have hc1 : cSeq (i + 1) = 3 * 2 ^ (i + 1) - 2 := cSeq_of_two_le (by omega)
    have hc2 : cSeq (i + 1 + 1) = 3 * 2 ^ (i + 2) - 2 := cSeq_add_two i
    have hpow2 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
    rw [hc1, hc2]
    omega

/-- Level-weight function for the binary-expansion configuration `ψ_{h,m}`. -/
def psiWeights (m : ℕ) : ℕ → ℕ
  | 0 => (if m.testBit 0 then 1 else 0) + 2 * (if m.testBit 1 then 1 else 0)
  | i + 1 => 2 * (if m.testBit (i + 2) then 1 else 0)

@[simp]
theorem psiWeights_zero (m : ℕ) :
    psiWeights m 0 = (if m.testBit 0 then 1 else 0) + 2 * (if m.testBit 1 then 1 else 0) := by
  rfl

@[simp]
theorem psiWeights_succ (m i : ℕ) :
    psiWeights m (i + 1) = 2 * (if m.testBit (i + 2) then 1 else 0) := by
  rfl

/-- Even, symmetric binary-expansion configuration `ψ_{h,m} = {δ_0 + 2 δ_1, 2 δ_2, …, 2 δ_{h+1}}`
on `perfectBinaryTree h`. -/
def psiConfig (h m : ℕ) : PerfectBinaryTreeVertex h → ℕ :=
  ofLevelWeights h (psiWeights m)

theorem psiConfig_def (h m : ℕ) : psiConfig h m = ofLevelWeights h (psiWeights m) := by rfl

@[simp]
theorem isSymmetric_psiConfig (h m : ℕ) : IsSymmetric (psiConfig h m) :=
  isSymmetric_ofLevelWeights h (psiWeights m)

@[simp]
theorem isEven_psiConfig (h m : ℕ) : IsEven (psiConfig h m) := by
  rw [psiConfig_def, isEven_ofLevelWeights_iff]
  intro i hi1 _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  exact ⟨if m.testBit (k + 2) then 1 else 0, by rw [psiWeights_succ]; ring⟩

/-- The sequence `t_m = (δ_0 + 2 δ_1) c_1 + ∑_{i ≥ 2} δ_i c_i` associated with the binary
expansion of `m`. -/
def tSeq (m : ℕ) : ℕ :=
  ((if m.testBit 0 then 1 else 0) + 2 * (if m.testBit 1 then 1 else 0)) * cSeq 1 +
    ∑ i ∈ Finset.Ico 2 (m + 2), (if m.testBit i then 1 else 0) * cSeq i

theorem tSeq_def (m : ℕ) :
    tSeq m =
      ((if m.testBit 0 then 1 else 0) + 2 * (if m.testBit 1 then 1 else 0)) * cSeq 1 +
        ∑ i ∈ Finset.Ico 2 (m + 2), (if m.testBit i then 1 else 0) * cSeq i := by rfl

/-- Truncation invariance of `tSeq`: for any `N` with `m < 2 ^ N`,
`tSeq m = (δ_0 + 2 δ_1) c_1 + ∑_{i=2}^{N-1} δ_i c_i`. -/
theorem tSeq_eq_sum_Ico {m N : ℕ} (hm : m < 2 ^ N) :
    tSeq m =
      ((if m.testBit 0 then 1 else 0) + 2 * (if m.testBit 1 then 1 else 0)) * cSeq 1 +
        ∑ i ∈ Finset.Ico 2 N, (if m.testBit i then 1 else 0) * cSeq i := by
  rw [tSeq_def]
  congr 1
  have hm_lt : m < 2 ^ (m + 2) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))
  rcases le_total N (m + 2) with hle | hge
  · refine (Finset.sum_subset (Finset.Ico_subset_Ico_right hle) fun i hi hni ↦ ?_).symm
    rw [Finset.mem_Ico] at hi hni
    have hbit : m.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hbit]
  · refine Finset.sum_subset (Finset.Ico_subset_Ico_right hge) fun i hi hni ↦ ?_
    rw [Finset.mem_Ico] at hi hni
    have hbit : m.testBit i = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hbit]

private def bitCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bitCount ((n + 1) / 2)

private lemma bitCount_zero : bitCount 0 = 0 := by
  rw [bitCount]

private lemma bitCount_eq (m : ℕ) : bitCount m = m % 2 + bitCount (m / 2) := by
  cases m with
  | zero => simp [bitCount_zero]
  | succ n => rw [bitCount]

private lemma bitCount_one : bitCount 1 = 1 := by
  rw [bitCount_eq 1, bitCount_zero]

private lemma bitCount_le_self (m : ℕ) : bitCount m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [bitCount_zero]
    | succ n =>
      rw [bitCount_eq]
      have hle := ih ((n + 1) / 2) (Nat.div_lt_self (by omega) (by omega))
      omega

private lemma bitCount_succ_le (m : ℕ) : bitCount (m + 1) ≤ bitCount m + 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [bitCount_eq (2 * k + 1), bitCount_eq (2 * k)]
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k) / 2 = k := by omega
      rw [h1, h2]
      omega
    · rw [bitCount_eq (2 * k + 1 + 1), bitCount_eq (2 * k + 1)]
      have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2]
      rcases eq_or_ne k 0 with rfl | hk
      · rw [zero_add, bitCount_one, bitCount_zero]; omega
      · have hih := ih k (by omega)
        omega

private lemma bitCount_add_le (a b : ℕ) : bitCount (a + b) ≤ bitCount a + bitCount b := by
  suffices haux : ∀ s : ℕ, ∀ a b : ℕ, a + b = s → bitCount (a + b) ≤ bitCount a + bitCount b from
    haux (a + b) a b rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hs
    by_cases hs0 : s = 0
    · subst hs0
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
      simp [bitCount_zero]
    · rw [bitCount_eq (a + b), bitCount_eq a, bitCount_eq b]
      by_cases hcarry : a % 2 + b % 2 < 2
      · have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
        have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
        rw [hdiv, hmod]
        omega
      · have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by omega
        have hdiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
        have hmod : (a + b) % 2 = 0 := by omega
        have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
        have hsucc := bitCount_succ_le (a / 2 + b / 2)
        rw [hdiv, hmod, ha1, hb1]
        omega

private def qSeq (m : ℕ) : ℕ :=
  m % 2 + 2 * bitCount (m / 2)

private lemma qSeq_le_self (m : ℕ) : qSeq m ≤ m := by
  dsimp [qSeq]
  have hbc := bitCount_le_self (m / 2)
  omega

private lemma qSeq_add_mod_two (m : ℕ) : qSeq m + m % 2 = 2 * bitCount m := by
  dsimp [qSeq]
  rw [bitCount_eq m]
  omega

private lemma qSeq_two_mul (x : ℕ) : qSeq (2 * x) = 2 * bitCount x := by
  dsimp [qSeq]
  have h1 : (2 * x) % 2 = 0 := by omega
  have h2 : (2 * x) / 2 = x := by omega
  rw [h1, h2, zero_add]

private lemma bitCount_two_pow (n : ℕ) : bitCount (2 ^ n) = 1 := by
  induction n with
  | zero => exact bitCount_one
  | succ n ih =>
    rw [pow_succ', bitCount_eq]
    have h1 : (2 * 2 ^ n) % 2 = 0 := by omega
    have h2 : (2 * 2 ^ n) / 2 = 2 ^ n := by omega
    rw [h1, h2, zero_add, ih]

private lemma qSeq_two_pow_add_two (i : ℕ) : qSeq (2 ^ (i + 2)) = 2 := by
  have hpow : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
  rw [hpow, qSeq_two_mul, bitCount_two_pow]

private lemma qSeq_add_le (a b : ℕ) : qSeq (a + b) ≤ qSeq a + qSeq b := by
  by_cases hcarry : a % 2 + b % 2 < 2
  · have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
    have h1 := qSeq_add_mod_two (a + b)
    have h2 := qSeq_add_mod_two a
    have h3 := qSeq_add_mod_two b
    have hbc := bitCount_add_le a b
    omega
  · have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    dsimp [qSeq]
    have hmod : (a + b) % 2 = 0 := by omega
    have hdiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
    have hsucc := bitCount_succ_le (a / 2 + b / 2)
    have hbc := bitCount_add_le (a / 2) (b / 2)
    rw [hmod, hdiv, ha1, hb1]
    omega

private lemma qSeq_mul_le (c m : ℕ) : qSeq (c * m) ≤ c * qSeq m := by
  induction c with
  | zero => simp [qSeq, bitCount_zero]
  | succ c ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (qSeq_add_le (c * m) m).trans (Nat.add_le_add_right ih _)

private lemma testBit_zero_val (m : ℕ) : (if m.testBit 0 then 1 else 0) = m % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

private lemma testBit_succ_val (m i : ℕ) :
    (if m.testBit (i + 1) then 1 else 0) = if (m / 2).testBit i then 1 else 0 := by
  rw [Nat.testBit_add_one]

private lemma sum_testBit_two_pow {N m : ℕ} (hm : m < 2 ^ N) :
    ∑ i ∈ Finset.range N, (if m.testBit i then 1 else 0) * 2 ^ i = m := by
  induction N generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0; simp
  | succ N ih =>
    rw [Finset.sum_range_succ', pow_zero, mul_one, testBit_zero_val]
    have hdiv_lt : m / 2 < 2 ^ N := by rw [pow_succ'] at hm; omega
    have htail :
        ∑ i ∈ Finset.range N, (if m.testBit (i + 1) then 1 else 0) * 2 ^ (i + 1) =
          2 * ∑ i ∈ Finset.range N, (if (m / 2).testBit i then 1 else 0) * 2 ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [testBit_succ_val]
      ring
    rw [htail, ih hdiv_lt]
    omega

private lemma sum_testBit_eq_bitCount {N m : ℕ} (hm : m < 2 ^ N) :
    ∑ i ∈ Finset.range N, (if m.testBit i then 1 else 0) = bitCount m := by
  induction N generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0; simp [bitCount_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ', testBit_zero_val, bitCount_eq]
    have hdiv_lt : m / 2 < 2 ^ N := by rw [pow_succ'] at hm; omega
    have htail :
        ∑ i ∈ Finset.range N, (if m.testBit (i + 1) then 1 else 0) =
          ∑ i ∈ Finset.range N, (if (m / 2).testBit i then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ testBit_succ_val m i
    rw [htail, ih hdiv_lt, add_comm]

/-- For `m < 2 ^ (h + 2)`, the binary-expansion configuration `psiConfig h m` contains exactly `m`
pebbles. -/
theorem pebblingSize_psiConfig {h m : ℕ} (hm : m < 2 ^ (h + 2)) :
    pebblingSize (psiConfig h m) = m := by
  rw [psiConfig_def, pebblingSize_ofLevelWeights, Finset.sum_range_succ', pow_zero, one_mul,
    psiWeights_zero]
  have hsum :
      (∑ i ∈ Finset.range h, 2 ^ (i + 1) * psiWeights m (i + 1)) +
        ((if m.testBit 0 then 1 else 0) + 2 * (if m.testBit 1 then 1 else 0)) =
        ∑ j ∈ Finset.range (h + 2), (if m.testBit j then 1 else 0) * 2 ^ j := by
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have htail :
        ∑ i ∈ Finset.range h, 2 ^ (i + 1) * psiWeights m (i + 1) =
          ∑ i ∈ Finset.range h, (if m.testBit (i + 2) then 1 else 0) * 2 ^ (i + 2) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [psiWeights_succ]; ring
    rw [htail]
    ring
  rw [hsum, sum_testBit_two_pow hm]

private lemma configCapacity_psiConfig {h m : ℕ} (hm : m < 2 ^ (h + 2)) :
    configCapacity (psiConfig h m) = qSeq m := by
  rw [psiConfig_def, configCapacity_ofLevelWeights (isEven_psiConfig h m),
    Finset.sum_range_succ', psiWeights_zero]
  have hdiv_lt : m / 2 < 2 ^ (h + 1) := by
    have hp : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by ring
    omega
  have hbc :
      (∑ i ∈ Finset.range h, (if m.testBit (i + 2) then 1 else 0)) +
        (if m.testBit 1 then 1 else 0) = bitCount (m / 2) := by
    rw [← sum_testBit_eq_bitCount hdiv_lt, Finset.sum_range_succ', testBit_succ_val m 0]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ testBit_succ_val m (i + 1)
  have htail :
      ∑ i ∈ Finset.range h, psiWeights m (i + 1) =
        2 * ∑ i ∈ Finset.range h, (if m.testBit (i + 2) then 1 else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ psiWeights_succ m i
  rw [htail, testBit_zero_val]
  dsimp [qSeq]
  omega

private lemma tSeq_eq_three_mul_sub_qSeq (m : ℕ) : tSeq m = 3 * m - qSeq m := by
  have hm : m < 2 ^ (m + 2) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))
  have htot :
      ∑ j ∈ Finset.range (m + 2), (if m.testBit j then 1 else 0) * 2 ^ j = m :=
    sum_testBit_two_pow hm
  have hdiv_lt : m / 2 < 2 ^ (m + 1) := by
    have hp : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    omega
  have hbc :
      (∑ i ∈ Finset.range m, (if m.testBit (i + 2) then 1 else 0)) +
        (if m.testBit 1 then 1 else 0) = bitCount (m / 2) := by
    rw [← sum_testBit_eq_bitCount hdiv_lt, Finset.sum_range_succ', testBit_succ_val m 0]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ testBit_succ_val m (i + 1)
  have hIco :
      ∑ i ∈ Finset.Ico 2 (m + 2), (if m.testBit i then 1 else 0) * cSeq i =
        ∑ i ∈ Finset.range m, (if m.testBit (i + 2) then 1 else 0) * cSeq (i + 2) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm 2 i]
  rw [tSeq_def, hIco, cSeq_one]
  have hadd :
      (∑ i ∈ Finset.range m, (if m.testBit (i + 2) then 1 else 0) * cSeq (i + 2)) +
        2 * ∑ i ∈ Finset.range m, (if m.testBit (i + 2) then 1 else 0) =
        3 * ∑ i ∈ Finset.range m, (if m.testBit (i + 2) then 1 else 0) * 2 ^ (i + 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cSeq_add_two]
    have hpos : 1 ≤ 2 ^ (i + 2) := Nat.one_le_two_pow
    by_cases hb : m.testBit (i + 2) <;> simp [hb]; omega
  have htot' :
      (∑ i ∈ Finset.range m, (if m.testBit (i + 2) then 1 else 0) * 2 ^ (i + 2)) +
        2 * (if m.testBit 1 then 1 else 0) + (if m.testBit 0 then 1 else 0) = m := by
    have htot_split :
        ∑ j ∈ Finset.range (m + 2), (if m.testBit j then 1 else 0) * 2 ^ j =
          (∑ i ∈ Finset.range m, (if m.testBit (i + 2) then 1 else 0) * 2 ^ (i + 2)) +
            2 * (if m.testBit 1 then 1 else 0) + (if m.testBit 0 then 1 else 0) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hsh :
          ∑ i ∈ Finset.range m, (if m.testBit (i + 1 + 1) then 1 else 0) * 2 ^ (i + 1 + 1) =
            ∑ i ∈ Finset.range m, (if m.testBit (i + 2) then 1 else 0) * 2 ^ (i + 2) := rfl
      rw [hsh]
      simp only [pow_zero, mul_one]
      ring
    exact htot_split.symm.trans htot
  have h0 := testBit_zero_val m
  dsimp [qSeq]
  omega

/-- Defining relation `3 n(ψ_{h,m}) - c(ψ_{h,m}) = t_m` for every `m < 2 ^ (h + 2)`. -/
theorem three_mul_pebblingSize_psiConfig_sub_configCapacity {h m : ℕ} (hm : m < 2 ^ (h + 2)) :
    3 * pebblingSize (psiConfig h m) - configCapacity (psiConfig h m) = tSeq m := by
  rw [pebblingSize_psiConfig hm, configCapacity_psiConfig hm, tSeq_eq_three_mul_sub_qSeq]

@[simp]
theorem tSeq_zero : tSeq 0 = 0 := by
  rw [tSeq_eq_three_mul_sub_qSeq]; simp [qSeq, bitCount_zero]

@[simp]
theorem tSeq_one : tSeq 1 = 2 := by
  rw [tSeq_eq_three_mul_sub_qSeq]; simp [qSeq, bitCount_zero]

@[simp]
theorem tSeq_two : tSeq 2 = 4 := by
  rw [tSeq_eq_three_mul_sub_qSeq]; simp [qSeq, bitCount_one]

@[simp]
theorem tSeq_three : tSeq 3 = 6 := by
  rw [tSeq_eq_three_mul_sub_qSeq]; simp [qSeq, bitCount_one]

/-- For `r₀ < 4`, `tSeq r₀ = r₀ * cSeq 1` (`= 2 * r₀`). -/
theorem tSeq_of_lt_four {r₀ : ℕ} (hr : r₀ < 4) : tSeq r₀ = r₀ * cSeq 1 := by
  rcases (by omega : r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3) with rfl | rfl | rfl | rfl <;> simp

/-- Every term `tSeq m` is even. -/
theorem even_tSeq (m : ℕ) : Even (tSeq m) := by
  rw [tSeq_eq_three_mul_sub_qSeq]
  have hle := qSeq_le_self m
  dsimp [qSeq] at hle ⊢
  exact ⟨(3 * m - (m % 2 + 2 * bitCount (m / 2))) / 2, by omega⟩

/-- Every step of `tSeq` increases by at least `2`: `tSeq m + 2 ≤ tSeq (m + 1)`. -/
theorem tSeq_add_two_le_succ (m : ℕ) : tSeq m + 2 ≤ tSeq (m + 1) := by
  rw [tSeq_eq_three_mul_sub_qSeq m, tSeq_eq_three_mul_sub_qSeq (m + 1)]
  have h1 := qSeq_le_self m
  have h2 := qSeq_le_self (m + 1)
  have hq : qSeq (m + 1) ≤ qSeq m + 1 :=
    (qSeq_add_le m 1).trans (by simp [qSeq, bitCount_zero])
  omega

/-- Strict monotonicity of `tSeq`. -/
theorem tSeq_strictMono : StrictMono tSeq :=
  strictMono_nat_of_lt_succ fun m ↦ by have := tSeq_add_two_le_succ m; omega

/-- Monotonicity of `tSeq`. -/
theorem tSeq_mono : Monotone tSeq :=
  tSeq_strictMono.monotone

/-- Among all symmetric and even configurations `f` on `perfectBinaryTree h`,
`3 n(f) - c(f) ≤ tSeq (n(f))` (so `psiConfig h m` maximizes `3 n(f) - c(f)` among symmetric even
configurations with `m < 2 ^ (h + 2)` pebbles). -/
theorem three_mul_pebblingSize_sub_configCapacity_le_tSeq_of_isSymmetric_isEven {h : ℕ}
    {f : PerfectBinaryTreeVertex h → ℕ} (hsymm : IsSymmetric f) (heven : IsEven f) :
    3 * pebblingSize f - configCapacity f ≤ tSeq (pebblingSize f) := by
  rw [tSeq_eq_three_mul_sub_qSeq, configCapacity_eq_sum_levelWeight hsymm heven]
  suffices hq : qSeq (pebblingSize f) ≤ ∑ i ∈ Finset.range (h + 1), levelWeight f i by omega
  rw [hsymm.pebblingSize_eq_sum, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  have hq_sum :
      ∀ n : ℕ, (g : ℕ → ℕ) →
        qSeq (∑ i ∈ Finset.range n, g i) ≤ ∑ i ∈ Finset.range n, qSeq (g i) := by
    intro n g
    induction n with
    | zero => simp [qSeq, bitCount_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (qSeq_add_le _ _).trans (Nat.add_le_add_right ih _)
  calc
    qSeq ((∑ i ∈ Finset.range h, 2 ^ (i + 1) * levelWeight f (i + 1)) + levelWeight f 0)
      ≤ qSeq (∑ i ∈ Finset.range h, 2 ^ (i + 1) * levelWeight f (i + 1)) +
          qSeq (levelWeight f 0) := qSeq_add_le _ _
    _ ≤ (∑ i ∈ Finset.range h, qSeq (2 ^ (i + 1) * levelWeight f (i + 1))) +
          levelWeight f 0 :=
        Nat.add_le_add (hq_sum h _) (qSeq_le_self _)
    _ ≤ (∑ i ∈ Finset.range h, levelWeight f (i + 1)) + levelWeight f 0 := by
        refine Nat.add_le_add_right (Finset.sum_le_sum fun i hi ↦ ?_) _
        have hi_le : i + 1 ≤ h := by rw [Finset.mem_range] at hi; omega
        have hev : Even (levelWeight f (i + 1)) := by
          rw [levelWeight_of_le f hi_le]
          exact (isEven_def f).mp heven _ (vertexAtDepth_ne_root (by omega) hi_le)
        obtain ⟨b, hb⟩ := hev
        have hmul : 2 ^ (i + 1) * levelWeight f (i + 1) = b * 2 ^ (i + 2) := by
          rw [hb]; ring
        rw [hmul]
        calc
          qSeq (b * 2 ^ (i + 2)) ≤ b * qSeq (2 ^ (i + 2)) := qSeq_mul_le b (2 ^ (i + 2))
          _ = 2 * b := by rw [qSeq_two_pow_add_two, mul_comm]
          _ = levelWeight f (i + 1) := by rw [hb, two_mul]

/-- Extremality of `psiConfig h m`: for any symmetric, even configuration `f` on
`perfectBinaryTree h` with `pebblingSize f = m` and `m < 2 ^ (h + 2)`,
`3 n(f) - c(f) ≤ 3 n(ψ_{h,m}) - c(ψ_{h,m})`. -/
theorem three_mul_pebblingSize_sub_configCapacity_le_psiConfig {h m : ℕ}
    {f : PerfectBinaryTreeVertex h → ℕ} (hsymm : IsSymmetric f) (heven : IsEven f)
    (htot : pebblingSize f = m) (hm : m < 2 ^ (h + 2)) :
    3 * pebblingSize f - configCapacity f ≤
      3 * pebblingSize (psiConfig h m) - configCapacity (psiConfig h m) := by
  rw [three_mul_pebblingSize_psiConfig_sub_configCapacity hm, ← htot]
  exact three_mul_pebblingSize_sub_configCapacity_le_tSeq_of_isSymmetric_isEven hsymm heven

/-! ### Unrestricted tree-reduction lower bounds on `perfectBinaryTree h` -/

/-- Root accumulation capacity never exceeds total pebble count: `c(f) ≤ n(f)`. -/
theorem configCapacity_le_pebblingSize {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) :
    configCapacity f ≤ pebblingSize f := by
  obtain ⟨f', hreach, hroot⟩ :=
    (isTree_perfectBinaryTree h).exists_pebblingSteps_root_treeMaxPebbles .root f
  rw [configCapacity_def, ← hroot]
  exact (le_pebblingSize f' .root).trans hreach.pebblingSize_le

private lemma tSeq_add_two_mul_le (d m : ℕ) : tSeq m + 2 * d ≤ tSeq (d + m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := tSeq_add_two_le_succ (d + m)
    have hadd : d + 1 + m = (d + m) + 1 := by ring
    rw [hadd]
    omega

private lemma qSeq_add_le_of_le {x y : ℕ} (hxy : x ≤ y) :
    qSeq (x + y) + x ≤ y + qSeq x + 1 := by
  have hk : x + y = 2 * x + (y - x) := by omega
  have h1 : qSeq (2 * x + (y - x)) ≤ qSeq (2 * x) + qSeq (y - x) := qSeq_add_le (2 * x) (y - x)
  have h2 : qSeq (2 * x) ≤ qSeq x + 1 := by
    rw [qSeq_two_mul, ← qSeq_add_mod_two]
    omega
  have h3 : qSeq (y - x) ≤ y - x := qSeq_le_self (y - x)
  rw [hk]
  omega

private lemma inductive_tSeq_step {H x y cL cR f0 d : ℕ}
    (hcL : cL ≤ x) (hcR : cR ≤ y)
    (hA1 : H ≤ 3 * x - cL + cR / 2 + f0 + d)
    (hB1 : H ≤ 3 * y - cR + cL / 2 + f0 + d)
    (hA2 : H ≤ tSeq x + cR / 2 + f0 + d)
    (hB2 : H ≤ tSeq y + cL / 2 + f0 + d) :
    2 * H ≤ tSeq (f0 + x + y) + 2 * d := by
  obtain ⟨K, hK⟩ := even_tSeq (x + y)
  have hK2 : tSeq (x + y) = 2 * K := by omega
  have hqx : qSeq x ≤ x := qSeq_le_self x
  have hqy : qSeq y ≤ y := qSeq_le_self y
  have hqxy : qSeq (x + y) ≤ x + y := qSeq_le_self (x + y)
  have htx : tSeq x = 3 * x - qSeq x := tSeq_eq_three_mul_sub_qSeq x
  have hty : tSeq y = 3 * y - qSeq y := tSeq_eq_three_mul_sub_qSeq y
  have htxy : 2 * K = 3 * (x + y) - qSeq (x + y) := by
    rw [← hK2, tSeq_eq_three_mul_sub_qSeq]
  have h6H : 6 * H ≤ 6 * (K + f0 + d) + 3 := by
    rcases le_total x y with hxy | hyx
    · have hq := qSeq_add_le_of_le hxy
      omega
    · have hq := qSeq_add_le_of_le hyx
      rw [add_comm y x] at hq
      omega
  have hHK : 2 * H ≤ tSeq (x + y) + 2 * f0 + 2 * d := by omega
  have hf0 : tSeq (x + y) + 2 * f0 ≤ tSeq (f0 + (x + y)) := tSeq_add_two_mul_le f0 (x + y)
  rw [add_assoc f0 x y]
  omega

private lemma pebbles_add_root_bounds :
    ∀ {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) (d : ℕ),
      (perfectBinaryTree h).IsPebblingSolvable (fun v ↦ f v + if v = .root then d else 0) →
        2 ^ (h + 1) ≤ 3 * pebblingSize f - configCapacity f + 2 * d ∧
          2 ^ (h + 1) ≤ tSeq (pebblingSize f) + 2 * d
  | 0, f, d, hg => by
    have hroot : 1 ≤ f .root + d := by
      have hp := (pebblingReachable_perfectBinaryTree_root_iff _).mp (hg .root)
      simpa [configCapacity_zero] using hp
    have ht : 2 * f .root ≤ tSeq (f .root) := by
      rw [tSeq_eq_three_mul_sub_qSeq]
      have := qSeq_le_self (f .root)
      omega
    simp only [pebblingSize_perfectBinaryTree_zero, configCapacity_zero]
    exact ⟨by omega, by omega⟩
  | h + 1, f, d, hg => by
    set g : PerfectBinaryTreeVertex (h + 1) → ℕ :=
      fun v ↦ f v + if v = .root then d else 0
    have hsh : configShift g = configShift f := by ext u; simp [g]
    have hri : configRight g = configRight f := by ext u; simp [g]
    have hg_iff := (isPebblingSolvable_perfectBinaryTree_succ_iff g).mp hg
    set dL := (f .root + d + configCapacity (configRight f) / 2) / 2
    set dR := (f .root + d + configCapacity (configShift f) / 2) / 2
    have hredL :
        configReduceLeft g = fun u ↦ configShift f u + if u = .root then dL else 0 := by
      ext u
      by_cases hu : u = .root
      · subst hu; rw [configReduceLeft_root]; simp [g, hri, dL]
      · simp [configReduceLeft_of_ne_root _ hu, g, hu]
    have hredR :
        configReduceRight g = fun u ↦ configRight f u + if u = .root then dR else 0 := by
      ext u
      by_cases hu : u = .root
      · subst hu; rw [configReduceRight_root]; simp [g, hsh, dR]
      · simp [configReduceRight_of_ne_root _ hu, g, hu]
    have hpebL : (perfectBinaryTree h).IsPebblingSolvable
        (fun u ↦ configShift f u + if u = .root then dL else 0) := hredL ▸ hg_iff.2.1
    have hpebR : (perfectBinaryTree h).IsPebblingSolvable
        (fun u ↦ configRight f u + if u = .root then dR else 0) := hredR ▸ hg_iff.2.2
    obtain ⟨hA1, hA2⟩ := pebbles_add_root_bounds (configShift f) dL hpebL
    obtain ⟨hB1, hB2⟩ := pebbles_add_root_bounds (configRight f) dR hpebR
    have hcL : configCapacity (configShift f) ≤ pebblingSize (configShift f) :=
      configCapacity_le_pebblingSize (configShift f)
    have hcR : configCapacity (configRight f) ≤ pebblingSize (configRight f) :=
      configCapacity_le_pebblingSize (configRight f)
    have hdL : 2 * dL ≤ f .root + d + configCapacity (configRight f) / 2 := Nat.mul_div_le _ 2
    have hdR : 2 * dR ≤ f .root + d + configCapacity (configShift f) / 2 := Nat.mul_div_le _ 2
    have hpow : 2 ^ (h + 1 + 1) = 2 * 2 ^ (h + 1) := by ring
    rw [pebblingSize_perfectBinaryTree_succ, configCapacity_succ, hpow]
    refine ⟨by omega, ?_⟩
    exact inductive_tSeq_step hcL hcR (by omega) (by omega) (by omega) (by omega)

/-- General Lemma `lem:necessary`: for *any* pebbling configuration `f` on `perfectBinaryTree h`
(without symmetry or parity hypotheses), `2 ^ (h + 1) ≤ 3 * pebblingSize f - configCapacity f`. -/
theorem two_pow_succ_le_three_mul_pebblingSize_sub_configCapacity {h : ℕ}
    {f : PerfectBinaryTreeVertex h → ℕ} (hf : (perfectBinaryTree h).IsPebblingSolvable f) :
    2 ^ (h + 1) ≤ 3 * pebblingSize f - configCapacity f := by
  have hb := pebbles_add_root_bounds f 0 (by simpa using hf)
  simpa using hb.1

/-- Unrestricted `tSeq` lower bound: for *any* configuration `f` pebbling `perfectBinaryTree h`,
`2 ^ (h + 1) ≤ tSeq (pebblingSize f)`. -/
theorem two_pow_succ_le_tSeq_pebblingSize {h : ℕ}
    {f : PerfectBinaryTreeVertex h → ℕ} (hf : (perfectBinaryTree h).IsPebblingSolvable f) :
    2 ^ (h + 1) ≤ tSeq (pebblingSize f) := by
  have hb := pebbles_add_root_bounds f 0 (by simpa using hf)
  simpa using hb.2

/-! ### Three-case `μ`-expansion proof of `MainLowerResult` and exact formula for `π*(T^h)` -/

/-- Binary-weighted expansion of `2 ^ h - kMax h` via the `μ`-expansion `(r, ε)` of `2 ^ h`:
`2 ^ h - kMax h = r + ∑_{i=0}^{|ε|-1} ε_i 2^{i+2}`. -/
theorem two_pow_sub_kMax_eq (h : ℕ) :
    2 ^ h - kMax h =
      muRem (2 ^ h) +
        ∑ i ∈ Finset.range (muDigits (2 ^ h)).length,
          (muDigits (2 ^ h)).getD i 0 * 2 ^ (i + 2) := by
  have hmu := muRem_add_evalMu_muDigits (2 ^ h)
  have hk := kMax_eq_evalM_muDigits h
  have hdiff := evalMu_sub_evalM_eq_sum (muDigits (2 ^ h))
  have hle : evalM (muDigits (2 ^ h)) ≤ evalMu (muDigits (2 ^ h)) := by
    rw [evalMu_eq_three_mul_evalM_add_two_mul_listSum]
    omega
  omega

/-- Strict bound `kMax h < 2 ^ h` (`1 ≤ 2 ^ h - kMax h`) for every `h : ℕ`. -/
theorem kMax_lt_two_pow (h : ℕ) : kMax h < 2 ^ h := by
  have hs := partialSumS_kMax_le h
  have h3 := partialSumS_eq_three_mul_add_two_mul_listSum (kMax h)
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

private lemma tSeq_add_two_pow {a k : ℕ} (hk : 2 ≤ k) (ha : a < 2 ^ k) :
    tSeq (a + 2 ^ k) = tSeq a + cSeq k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmod : (a + 2 ^ (i + 2)) % 2 = a % 2 := by
    have hp : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
    omega
  have hdiv : (a + 2 ^ (i + 2)) / 2 = a / 2 + 2 ^ (i + 1) := by
    have hp : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
    omega
  have ha_div : a / 2 < 2 ^ (i + 1) := by
    have hp : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
    omega
  have hbc_pow : ∀ {n u : ℕ}, u < 2 ^ n → bitCount (u + 2 ^ n) = bitCount u + 1 := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hu0 : u = 0 := Nat.lt_one_iff.mp hu
      subst hu0
      simp [bitCount_one, bitCount_zero]
    | succ n ih =>
      intro u hu
      rw [bitCount_eq (u + 2 ^ (n + 1)), bitCount_eq u]
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have hm1 : (u + 2 ^ (n + 1)) % 2 = u % 2 := by omega
      have hd1 : (u + 2 ^ (n + 1)) / 2 = u / 2 + 2 ^ n := by omega
      rw [hm1, hd1, ih (by omega)]
      ring
  have hq : qSeq (a + 2 ^ (i + 2)) = qSeq a + 2 := by
    dsimp [qSeq]
    rw [hmod, hdiv, hbc_pow ha_div]
    ring
  rw [tSeq_eq_three_mul_sub_qSeq (a + 2 ^ (i + 2)), tSeq_eq_three_mul_sub_qSeq a, hq,
    cSeq_add_two]
  have hqa := qSeq_le_self a
  have hpos : 1 ≤ 2 ^ (i + 2) := Nat.one_le_two_pow
  omega

private lemma tSeq_of_binary_sum {r₀ ℓ : ℕ} (hr : r₀ < 4) (d : ℕ → ℕ)
    (hd : ∀ i < ℓ, d i ≤ 1) :
    r₀ + ∑ i ∈ Finset.range ℓ, d i * 2 ^ (i + 2) < 2 ^ (ℓ + 2) ∧
      tSeq (r₀ + ∑ i ∈ Finset.range ℓ, d i * 2 ^ (i + 2)) =
        r₀ * cSeq 1 + ∑ i ∈ Finset.range ℓ, d i * cSeq (i + 2) := by
  induction ℓ with
  | zero =>
    simp [hr, tSeq_of_lt_four hr]
  | succ ℓ ih =>
    obtain ⟨hlt, ht⟩ := ih fun i hi ↦ hd i (by omega)
    have hdℓ : d ℓ ≤ 1 := hd ℓ (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc]
    have hpow : 2 ^ (ℓ + 1 + 2) = 2 * 2 ^ (ℓ + 2) := by ring
    rcases (by omega : d ℓ = 0 ∨ d ℓ = 1) with hz | h1
    · rw [hz]
      simp only [zero_mul, add_zero]
      exact ⟨by omega, ht⟩
    · rw [h1, one_mul, one_mul]
      refine ⟨by omega, ?_⟩
      rw [tSeq_add_two_pow (by omega) hlt, ht, add_assoc]

/-- Strict inequality `t_{2^h - k(h) - 1} < 2^{h+1}` proved via the three `μ`-expansion cases for
`2 ^ h`. -/
theorem tSeq_two_pow_sub_kMax_sub_one_lt (h : ℕ) :
    tSeq (2 ^ h - kMax h - 1) < 2 ^ (h + 1) := by
  set r := muRem (2 ^ h)
  set ε := muDigits (2 ^ h)
  set ℓ := ε.length
  have hval := isValidMuExpansion_muDigits (2 ^ h)
  rw [isValidMuExpansion_def] at hval
  obtain ⟨hr_le, hε_val, hr_two⟩ := hval
  have hε_adm := hε_val.admissible
  rw [isAdmissibleMDigits_def] at hε_adm
  have hmu_eq : r + evalMu ε = 2 ^ h := muRem_add_evalMu_muDigits (2 ^ h)
  have hdiff : 2 ^ h - kMax h = r + ∑ i ∈ Finset.range ℓ, ε.getD i 0 * 2 ^ (i + 2) :=
    two_pow_sub_kMax_eq h
  have hk_lt : kMax h < 2 ^ h := kMax_lt_two_pow h
  have hpow_succ : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  rcases eq_or_ne r 0 with hr0 | hr_pos
  · by_cases h2 : 2 ∈ ε
    · -- Case 2: `r = 0` and `ε_j = 2` for some `j`
      obtain ⟨j, hj, hj2⟩ := List.getElem_of_mem h2
      have hbefore : ∀ i (hi : i < ℓ), i < j → ε.getD i 0 = 0 := by
        intro i hi hij
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hε_adm.2 i j hi hj hij hj2
      have hafter : ∀ i (hi : i < ℓ), j < i → ε.getD i 0 ≤ 1 := by
        intro i hi hji
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hd_le : ε[i] ≤ 2 := hε_adm.1 ε[i] (List.getElem_mem hi)
        by_contra hgt1
        have hi2 : ε[i] = 2 := by omega
        have hj0 : ε[j] = 0 := hε_adm.2 j i hj hi hji hi2
        omega
      have hj_getD : ε.getD j 0 = 2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hj2]
      have hgeom : 3 + ∑ i ∈ Finset.range (j + 1), 2 ^ (i + 2) = 2 * 2 ^ (j + 2) - 1 := by
        clear * -
        induction j with
        | zero => norm_num
        | succ j ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih]
          have hpos : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
          have hp : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by ring
          omega
      set d' : ℕ → ℕ := fun i ↦ if i ≤ j then 1 else ε.getD i 0
      have hd'_le : ∀ i < ℓ, d' i ≤ 1 := by
        intro i hi
        dsimp [d']
        split_ifs with hij
        · omega
        · exact hafter i hi (by omega)
      have hsplit_pow :
          2 ^ h - kMax h - 1 = 3 + ∑ i ∈ Finset.range ℓ, d' i * 2 ^ (i + 2) := by
        have hsplit1 :
            ∑ i ∈ Finset.range ℓ, ε.getD i 0 * 2 ^ (i + 2) =
              2 * 2 ^ (j + 2) + ∑ i ∈ Finset.Ico (j + 1) ℓ, ε.getD i 0 * 2 ^ (i + 2) := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ ℓ), Finset.sum_range_succ]
          have hz : ∑ i ∈ Finset.range j, ε.getD i 0 * 2 ^ (i + 2) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [hbefore i (lt_trans (Finset.mem_range.mp hi) hj) (Finset.mem_range.mp hi),
                zero_mul]
          rw [hz, zero_add, hj_getD]
        have hsplit2 :
            ∑ i ∈ Finset.range ℓ, d' i * 2 ^ (i + 2) =
              (∑ i ∈ Finset.range (j + 1), 2 ^ (i + 2)) +
                ∑ i ∈ Finset.Ico (j + 1) ℓ, ε.getD i 0 * 2 ^ (i + 2) := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ ℓ)]
          congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : i ≤ j := by rw [Finset.mem_range] at hi; omega
            simp [d', hij]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : ¬ i ≤ j := by rw [Finset.mem_Ico] at hi; omega
            simp [d', hij]
        have hpos : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
        rw [hdiff, hr0, zero_add, hsplit1, hsplit2, ← add_assoc, hgeom]
        omega
      have ht_eval := (tSeq_of_binary_sum (by omega : 3 < 4) d' hd'_le).2
      rw [hsplit_pow, ht_eval]
      have hsum_c :
          3 * cSeq 1 + ∑ i ∈ Finset.range ℓ, d' i * cSeq (i + 2) =
            2 * evalMu ε - 2 * (j + 2) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ ℓ)]
        have hleft_c :
            ∑ i ∈ Finset.range (j + 1), d' i * cSeq (i + 2) =
              (∑ k ∈ Finset.Icc 2 (j + 1), cSeq k) + cSeq (j + 2) := by
          rw [Finset.sum_range_succ]
          have h1 : d' j * cSeq (j + 2) = cSeq (j + 2) := by simp [d']
          have h2 : ∑ i ∈ Finset.range j, d' i * cSeq (i + 2) =
              ∑ k ∈ Finset.Icc 2 (j + 1), cSeq k := by
            have h3 : ∑ i ∈ Finset.range j, d' i * cSeq (i + 2) =
                ∑ i ∈ Finset.range j, cSeq (i + 2) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hij : i ≤ j := by rw [Finset.mem_range] at hi; omega
                simp [d', hij]
            have hIcc : ∀ m : ℕ,
                ∑ i ∈ Finset.range m, cSeq (i + 2) = ∑ k ∈ Finset.Icc 2 (m + 1), cSeq k := by
              intro m
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ihm]
            rw [h3, hIcc j]
          rw [h1, h2]
        have hright_c :
            ∑ i ∈ Finset.Ico (j + 1) ℓ, d' i * cSeq (i + 2) =
              2 * ∑ i ∈ Finset.Ico (j + 1) ℓ, ε.getD i 0 * muNum (i + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : ¬ i ≤ j := by rw [Finset.mem_Ico] at hi; omega
          simp only [d', hij, ↓reduceIte, cSeq_add_two_eq_two_mul_muNum]
          ring
        have heval_mu :
            evalMu ε =
              2 * muNum (j + 1) + ∑ i ∈ Finset.Ico (j + 1) ℓ, ε.getD i 0 * muNum (i + 1) := by
          rw [evalMu_def, ← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ ℓ),
            Finset.sum_range_succ]
          have hz : ∑ i ∈ Finset.range j, ε.getD i 0 * muNum (i + 1) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [hbefore i (lt_trans (Finset.mem_range.mp hi) hj) (Finset.mem_range.mp hi),
                zero_mul]
          rw [hz, zero_add, hj_getD]
        have hsubadd := three_mul_cSeq_one_add_sum_Icc (by omega : 1 ≤ j + 1)
        change 3 * cSeq 1 + ∑ k ∈ Finset.Icc 2 (j + 1), cSeq k =
          cSeq (j + 2) - 2 * (j + 2) at hsubadd
        have hc_ge : 2 * (j + 2) ≤ cSeq (j + 2) := by
          rw [cSeq_add_two]
          have hlt_pow : j + 2 < 2 ^ (j + 2) := Nat.lt_two_pow_self
          omega
        have hc_mu : cSeq (j + 2) = 2 * muNum (j + 1) := cSeq_add_two_eq_two_mul_muNum j
        rw [hleft_c, hright_c, heval_mu]
        omega
      rw [hsum_c]
      omega
    · -- Case 1: `r = 0` and `2 ∉ ε`
      have hd_le : ∀ i < ℓ, ε.getD i 0 ≤ 1 := by
        intro i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hle2 : ε[i] ≤ 2 := hε_adm.1 ε[i] (List.getElem_mem hi)
        have hne2 : ε[i] ≠ 2 := fun heq ↦ h2 (heq ▸ List.getElem_mem hi)
        omega
      have ht_exact : tSeq (2 ^ h - kMax h) = 2 ^ (h + 1) := by
        have ht_eval := (tSeq_of_binary_sum (by omega : 0 < 4) (fun i ↦ ε.getD i 0) hd_le).2
        rw [hdiff, hr0, ht_eval, zero_mul, zero_add]
        have hsum_mu :
            ∑ i ∈ Finset.range ℓ, ε.getD i 0 * cSeq (i + 2) = 2 * evalMu ε := by
          rw [evalMu_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cSeq_add_two_eq_two_mul_muNum]
          ring
        rw [hsum_mu]
        omega
      rw [← ht_exact]
      exact tSeq_strictMono (by omega)
  · -- Case 3: `1 ≤ r ≤ 4` (hence `2 ∉ ε`)
    have hnot2 : 2 ∉ ε := fun h2 ↦ hr_pos (hr_two h2)
    have hd_le : ∀ i < ℓ, ε.getD i 0 ≤ 1 := by
      intro i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hle2 : ε[i] ≤ 2 := hε_adm.1 ε[i] (List.getElem_mem hi)
      have hne2 : ε[i] ≠ 2 := fun heq ↦ hnot2 (heq ▸ List.getElem_mem hi)
      omega
    have hsub1 :
        2 ^ h - kMax h - 1 = (r - 1) + ∑ i ∈ Finset.range ℓ, ε.getD i 0 * 2 ^ (i + 2) := by
      omega
    have ht_eval := (tSeq_of_binary_sum (by omega : r - 1 < 4) (fun i ↦ ε.getD i 0) hd_le).2
    rw [hsub1, ht_eval, cSeq_one]
    have hsum_mu :
        ∑ i ∈ Finset.range ℓ, ε.getD i 0 * cSeq (i + 2) = 2 * evalMu ε := by
      rw [evalMu_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cSeq_add_two_eq_two_mul_muNum]
      ring
    rw [hsum_mu]
    omega

/-- Every configuration `f` pebbling `perfectBinaryTree h` contains at least `2 ^ h - kMax h`
pebbles. -/
theorem two_pow_sub_kMax_le_pebblingSize {h : ℕ} {f : PerfectBinaryTreeVertex h → ℕ}
    (hf : (perfectBinaryTree h).IsPebblingSolvable f) : 2 ^ h - kMax h ≤ pebblingSize f := by
  by_contra hlt
  have hk_lt : kMax h < 2 ^ h := kMax_lt_two_pow h
  have hle : pebblingSize f ≤ 2 ^ h - kMax h - 1 := by omega
  have ht_ge : 2 ^ (h + 1) ≤ tSeq (pebblingSize f) := two_pow_succ_le_tSeq_pebblingSize hf
  have ht_le : tSeq (pebblingSize f) ≤ tSeq (2 ^ h - kMax h - 1) := tSeq_mono hle
  have ht_lt : tSeq (2 ^ h - kMax h - 1) < 2 ^ (h + 1) := tSeq_two_pow_sub_kMax_sub_one_lt h
  omega

/-- Lower bound `2 ^ h - kMax h ≤ π*(T^h)` for every nonnegative height `h : ℕ`. -/
theorem two_pow_sub_kMax_le_optimalPebblingNumber_perfectBinaryTree (h : ℕ) :
    2 ^ h - kMax h ≤ (perfectBinaryTree h).optimalPebblingNumber :=
  le_optimalPebblingNumber_iff.mpr fun _ hf ↦ two_pow_sub_kMax_le_pebblingSize hf

/-- Theorem `MainLowerResult`: for each positive integer `h`,
`2 ^ h - kMax h ≤ (perfectBinaryTree h).optimalPebblingNumber`. -/
theorem le_optimalPebblingNumber_perfectBinaryTree {h : ℕ} (hh : 1 ≤ h) :
    2 ^ h - kMax h ≤ (perfectBinaryTree h).optimalPebblingNumber := by
  rcases eq_or_lt_of_le hh with rfl | _
  · have hlb : 2 ≤ (perfectBinaryTree 1).optimalPebblingNumber :=
      (optimalPebblingNumber_top_of_nontrivial (V := PerfectBinaryTreeVertex 1)).symm.trans_le
        (optimalPebblingNumber_anti_graph le_top)
    simpa [kMax_one] using hlb
  · exact two_pow_sub_kMax_le_optimalPebblingNumber_perfectBinaryTree h

/-- Combined main theorem: for every height `h : ℕ`, the optimal pebbling number of the complete
binary tree `perfectBinaryTree h` equals `2 ^ h - kMax h`. -/
theorem optimalPebblingNumber_perfectBinaryTree (h : ℕ) :
    (perfectBinaryTree h).optimalPebblingNumber = 2 ^ h - kMax h :=
  le_antisymm (optimalPebblingNumber_perfectBinaryTree_le h)
    (two_pow_sub_kMax_le_optimalPebblingNumber_perfectBinaryTree h)

/-- A pebbling configuration `f` on a finite graph `G` is *optimal* if `f` is pebbling-solvable on
`G` and realizes `G.optimalPebblingNumber`. -/
def IsOptimalPebbling {V : Type*} (G : SimpleGraph V) [Fintype V] (f : V → ℕ) : Prop :=
  G.IsPebblingSolvable f ∧ pebblingSize f = G.optimalPebblingNumber

theorem isOptimalPebbling_def {V : Type*} (G : SimpleGraph V) [Fintype V] (f : V → ℕ) :
    IsOptimalPebbling G f = (G.IsPebblingSolvable f ∧ pebblingSize f = G.optimalPebblingNumber) :=
  by rfl

@[simp]
theorem isOptimalPebbling_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {f : V → ℕ} :
    IsOptimalPebbling G f ↔ G.IsPebblingSolvable f ∧ pebblingSize f = G.optimalPebblingNumber :=
  by rfl

/-- For every height `h : ℕ`, the canonical configuration `symmConfig h (kMax h)` is an optimal
pebbling of `perfectBinaryTree h`. -/
theorem isOptimalPebbling_symmConfig_kMax (h : ℕ) :
    IsOptimalPebbling (perfectBinaryTree h) (symmConfig h (kMax h)) := by
  rw [isOptimalPebbling_iff]
  exact ⟨isPebblingSolvable_symmConfig (partialSumS_kMax_le h),
    (pebblingSize_symmConfig (partialSumS_kMax_le h)).trans
      (optimalPebblingNumber_perfectBinaryTree h).symm⟩

/-- Fu–Shiue's symmetric-even existence theorem on `perfectBinaryTree h`: there exists a symmetric
and even optimal pebbling configuration on `perfectBinaryTree h`. -/
theorem exists_isSymmetric_isEven_isOptimalPebbling (h : ℕ) :
    ∃ g : PerfectBinaryTreeVertex h → ℕ,
      IsSymmetric g ∧ IsEven g ∧ IsOptimalPebbling (perfectBinaryTree h) g :=
  ⟨symmConfig h (kMax h), isSymmetric_symmConfig h (kMax h), isEven_symmConfig h (kMax h),
    isOptimalPebbling_symmConfig_kMax h⟩

/-- Fu–Shiue's symmetric-even optimality criterion: any pebbling configuration on
`perfectBinaryTree h` whose total pebble count is at most that of every symmetric and even pebbling
configuration is globally optimal on `perfectBinaryTree h`. -/
theorem isOptimalPebbling_of_forall_isSymmetric_isEven_le {h : ℕ}
    {f : PerfectBinaryTreeVertex h → ℕ} (hf : (perfectBinaryTree h).IsPebblingSolvable f)
    (hmin : ∀ g : PerfectBinaryTreeVertex h → ℕ,
      IsSymmetric g → IsEven g → (perfectBinaryTree h).IsPebblingSolvable g →
        pebblingSize f ≤ pebblingSize g) :
    IsOptimalPebbling (perfectBinaryTree h) f := by
  rw [isOptimalPebbling_iff]
  refine ⟨hf, le_antisymm ?_ (optimalPebblingNumber_le_of_isPebblingSolvable hf)⟩
  obtain ⟨g, hgs, hge, hgopt⟩ := exists_isSymmetric_isEven_isOptimalPebbling h
  rw [isOptimalPebbling_iff] at hgopt
  exact (hmin g hgs hge hgopt.1).trans_eq hgopt.2

/-! ### Concrete optimal pebbling numbers -/

/-- Concrete evaluation `π*(T^0) = 1`. -/
theorem optimalPebblingNumber_perfectBinaryTree_zero :
    (perfectBinaryTree 0).optimalPebblingNumber = 1 := by
  rw [optimalPebblingNumber_perfectBinaryTree]; simp

@[simp]
theorem optimalPebblingNumber_perfectBinaryTree_one :
    (perfectBinaryTree 1).optimalPebblingNumber = 2 := by
  simp [optimalPebblingNumber_perfectBinaryTree]

/-- Concrete evaluation `π*(T^5) = 24` (`Paper.tex`, §1.2: `k(5) = 8`, `2^5 - 8 = 24`). -/
theorem optimalPebblingNumber_perfectBinaryTree_five :
    (perfectBinaryTree 5).optimalPebblingNumber = 24 := by
  rw [optimalPebblingNumber_perfectBinaryTree, kMax_five]
  norm_num

end Papers.arxiv_2109_07328
