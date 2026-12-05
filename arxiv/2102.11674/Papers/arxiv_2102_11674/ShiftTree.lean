module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kozik, "Improving Gebauer's
   construction of 3-chromatic hypergraphs with few edges", arXiv:2102.11674 (v1),
   https://arxiv.org/abs/2102.11674. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.RectangleHittingSet
public import Papers.arxiv_2102_11674.Defs
public import Papers.arxiv_2102_11674.ShiftVolume
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift-Tree Decomposition, Level Rectangle Volumes, and Product Hitting Sets

Formalizes Section 3.4 (`constructivePropB.arXiv.tex`, lines 537–683) of Jakub Kozik,
*"Improving Gebauer's construction of 3-chromatic hypergraphs with few edges"*
(`arXiv:2102.11674v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Lines 537–590: `LevelLabeling`, `TreeLabeling`, `subtreeShift` (`subtreeShift_zero`,
  `subtreeShift_succ_left`, `subtreeShift_succ_right`, `subtreeShift_leftmost_zero`,
  `subtreeShift_rel_diff`, `subtreeShift_congr_lt`), `treeToShift`, `subtreeColoring`,
  `monoCols_subtree_succ`, `IsSubtreeEpsGood`, `IsEpsGoodUpToLevel`, `updateLevelLabeling`,
  `epsGoodLevelExtensions`.
* Proposition 4 (`prop:level_good_labeling`, lines 593–643): `prop4Nu`, `literalProp4Nu`,
  `isCombinatorialRectangle_epsGoodLevelExtensions`, `rectVolume_epsGoodLevelExtensions_ge`, and
  `literalProp4Nu_gt_one_erratum`.
* Proposition 5 (`prop:finalHS`, lines 652–683): `levelHittingSet`, `treeHittingSet`,
  `treeShiftHittingSet`, `exists_epsGood_treeLabeling_mem_treeHittingSet`,
  `isHittingSet_treeShiftHittingSet`, `sum_levelDim_eq`, `sum_log_inv_prop4Nu_lt`,
  `card_treeHittingSet_le_prod`, `card_treeShiftHittingSet_le_two_rpow`, and
  `corollary3_productBound_gt_four_t_log_t`.

## Formalization notes

See `Papers/arxiv-2102.11674/README.md` (Formalization Notes).
1. Lines 604, 624, 628, 632, and 637 carry over the negative exponent from line 359, making
   `literalProp4Nu (1 / 4) 2 2 = 16 / 9 > 1` (`literalProp4Nu_gt_one_erratum`); `prop4Nu` yields
   Proposition 4 (`rectVolume_epsGoodLevelExtensions_ge`) and matches line 675.
2. Line 682 (propagated into lines 716, 720, 725) omits the Corollary 3 constant `C`: for `C ≥ 3`,
   `h ≥ 2`, and `s ≥ 2 ^ (2 ^ h)`, the Corollary 3 product strictly exceeds `2 ^ (4 * 2 ^ h * h)`
   (`corollary3_productBound_gt_four_t_log_t`), while `2 + 4 * C` holds in
   `card_treeShiftHittingSet_le_two_rpow`.
-/

public section

namespace Papers.arxiv_2102_11674

open scoped Finset

section ShiftTreeModel

/-- Label assignment to the `2 ^ (h - j)` internal nodes at level `j` of a depth-`h` tree. -/
abbrev LevelLabeling (h j s : ℕ) : Type := Fin (2 ^ (h - j)) → ZMod s

/-- Complete labeling of all internal levels `k : Fin h` (tree levels `k.1 + 1`). -/
abbrev TreeLabeling (h s : ℕ) : Type := ∀ k : Fin h, Fin (2 ^ (h - (k.1 + 1))) → ZMod s

private theorem two_mul_lt_pow_sub {h j : ℕ} (hj : j + 1 ≤ h) (idx : Fin (2 ^ (h - (j + 1)))) :
    2 * idx.1 < 2 ^ (h - j) := by
  have hi := idx.2; rw [show h - j = (h - (j + 1)) + 1 by omega, pow_succ']; omega

private theorem two_mul_add_one_lt_pow_sub {h j : ℕ} (hj : j + 1 ≤ h)
    (idx : Fin (2 ^ (h - (j + 1)))) : 2 * idx.1 + 1 < 2 ^ (h - j) := by
  have hi := idx.2; rw [show h - j = (h - (j + 1)) + 1 by omega, pow_succ']; omega

private theorem sub_two_pow_lt_two_pow {j : ℕ} {r : Fin (2 ^ (j + 1))} (hr : ¬ r.1 < 2 ^ j) :
    r.1 - 2 ^ j < 2 ^ j := by
  have hr2 : r.1 < 2 * 2 ^ j := lt_of_lt_of_eq r.2 (pow_succ' 2 j); omega

/-- Relative leaf shift vector of length `2 ^ j` for node `idx` at level `j ≤ h`, normalized so
the leftmost leaf of every subtree has shift `0`. -/
def subtreeShift {h s : ℕ} (τ : TreeLabeling h s) :
    ∀ (j : ℕ), j ≤ h → Fin (2 ^ (h - j)) → Fin (2 ^ j) → ZMod s
  | 0, _, _, _ => 0
  | j + 1, hj, idx, r =>
      let σL := subtreeShift τ j (Nat.le_of_succ_le hj) ⟨2 * idx.1, two_mul_lt_pow_sub hj idx⟩
      let σR := subtreeShift τ j (Nat.le_of_succ_le hj)
        ⟨2 * idx.1 + 1, two_mul_add_one_lt_pow_sub hj idx⟩
      if hr : r.1 < 2 ^ j then σL ⟨r.1, hr⟩
      else σR ⟨r.1 - 2 ^ j, sub_two_pow_lt_two_pow hr⟩ +
        σL ⟨2 ^ j - 1, Nat.sub_lt (Nat.two_pow_pos j) Nat.one_pos⟩ + τ ⟨j, hj⟩ idx

/-- At leaf level `j = 0`, `subtreeShift` vanishes identically. -/
theorem subtreeShift_zero {h s : ℕ} (τ : TreeLabeling h s) (hj : 0 ≤ h)
    (idx : Fin (2 ^ (h - 0))) (r : Fin (2 ^ 0)) : subtreeShift τ 0 hj idx r = 0 := by rfl

/-- On the left half `r < 2 ^ j`, `subtreeShift` at level `j + 1` equals the left child's
shift. -/
theorem subtreeShift_succ_left {h s : ℕ} (τ : TreeLabeling h s) {j : ℕ} (hj : j + 1 ≤ h)
    (idx : Fin (2 ^ (h - (j + 1)))) {r : Fin (2 ^ (j + 1))} (hr : r.1 < 2 ^ j) :
    subtreeShift τ (j + 1) hj idx r = subtreeShift τ j (Nat.le_of_succ_le hj) ⟨2 * idx.1, by
        have := idx.2; rw [show h - j = h - (j + 1) + 1 by omega, pow_succ']; omega⟩
      ⟨r.1, hr⟩ := by change (if _ : r.1 < 2 ^ j then _ else _) = _; split_ifs; rfl

/-- On the right half `r ≥ 2 ^ j`, `subtreeShift` at level `j + 1` shifts the right child by
`σL (2 ^ j - 1) + τ ⟨j, hj⟩ idx`. -/
theorem subtreeShift_succ_right {h s : ℕ} (τ : TreeLabeling h s) {j : ℕ} (hj : j + 1 ≤ h)
    (idx : Fin (2 ^ (h - (j + 1)))) {r : Fin (2 ^ (j + 1))} (hr : 2 ^ j ≤ r.1) :
    subtreeShift τ (j + 1) hj idx r =
      subtreeShift τ j (Nat.le_of_succ_le hj) ⟨2 * idx.1 + 1, by
            have := idx.2; rw [show h - j = h - (j + 1) + 1 by omega, pow_succ']; omega⟩
          ⟨r.1 - 2 ^ j, by have := lt_of_lt_of_eq r.2 (pow_succ' 2 j); omega⟩ +
        subtreeShift τ j (Nat.le_of_succ_le hj) ⟨2 * idx.1, by
            have := idx.2; rw [show h - j = h - (j + 1) + 1 by omega, pow_succ']; omega⟩
          ⟨2 ^ j - 1, Nat.sub_lt (Nat.two_pow_pos j) Nat.one_pos⟩ + τ ⟨j, hj⟩ idx := by
  change (if h' : r.1 < 2 ^ j then _ else _) = _; split_ifs with h' <;> [omega; rfl]

/-- The leftmost leaf of every subtree receives shift `0`. -/
theorem subtreeShift_leftmost_zero {h s : ℕ} (τ : TreeLabeling h s) :
    ∀ (j : ℕ) (hj : j ≤ h) (idx : Fin (2 ^ (h - j))),
      subtreeShift τ j hj idx ⟨0, Nat.two_pow_pos j⟩ = 0
  | 0, hj, idx => subtreeShift_zero τ hj idx ⟨0, Nat.two_pow_pos 0⟩
  | j + 1, hj, idx => by
      rw [subtreeShift_succ_left τ hj idx (Nat.two_pow_pos j)]
      exact subtreeShift_leftmost_zero τ j (Nat.le_of_succ_le hj) _

/-- `τ ⟨j, hj⟩ idx` equals the relative shift between the leftmost leaf of its right subtree and
the rightmost leaf of its left subtree. -/
theorem subtreeShift_rel_diff {h s : ℕ} (τ : TreeLabeling h s) {j : ℕ} (hj : j + 1 ≤ h)
    (idx : Fin (2 ^ (h - (j + 1)))) :
    let hr : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ']; have := Nat.two_pow_pos j; omega
    let hl : 2 ^ j - 1 < 2 ^ (j + 1) := lt_trans (Nat.sub_lt (Nat.two_pow_pos j) Nat.one_pos) hr
    subtreeShift τ (j + 1) hj idx ⟨2 ^ j, hr⟩ -
      subtreeShift τ (j + 1) hj idx ⟨2 ^ j - 1, hl⟩ = τ ⟨j, hj⟩ idx := by
  intro hr hl
  rw [subtreeShift_succ_right τ hj idx le_rfl,
    subtreeShift_succ_left τ hj idx (Nat.sub_lt (Nat.two_pow_pos j) Nat.one_pos)]
  have hz : subtreeShift τ j (Nat.le_of_succ_le hj)
      ⟨2 * idx.1 + 1, two_mul_add_one_lt_pow_sub hj idx⟩ ⟨2 ^ j - 2 ^ j, by simp⟩ = 0 := by
    simpa [Nat.sub_self] using subtreeShift_leftmost_zero τ j (Nat.le_of_succ_le hj)
      ⟨2 * idx.1 + 1, two_mul_add_one_lt_pow_sub hj idx⟩
  rw [hz]; ring

/-- `subtreeShift τ j hj` depends only on the labels at levels strictly below `j`. -/
theorem subtreeShift_congr_lt {h s : ℕ} {τ₁ τ₂ : TreeLabeling h s} :
    ∀ (j : ℕ) (hj : j ≤ h), (∀ k : Fin h, k.1 < j → τ₁ k = τ₂ k) →
      subtreeShift τ₁ j hj = subtreeShift τ₂ j hj
  | 0, hj, _ => by funext idx r; simp [subtreeShift_zero]
  | j + 1, hj, hcongr => by
      have ih := subtreeShift_congr_lt j (Nat.le_of_succ_le hj)
        fun k hk ↦ hcongr k (Nat.lt_succ_of_lt hk)
      have hlev : τ₁ ⟨j, hj⟩ = τ₂ ⟨j, hj⟩ := hcongr ⟨j, hj⟩ (Nat.lt_succ_self j)
      funext idx r; by_cases hr : r.1 < 2 ^ j
      · rw [subtreeShift_succ_left τ₁ hj idx hr, subtreeShift_succ_left τ₂ hj idx hr, ih]
      · rw [subtreeShift_succ_right τ₁ hj idx (Nat.not_lt.mp hr),
          subtreeShift_succ_right τ₂ hj idx (Nat.not_lt.mp hr), ih, hlev]

/-- Full `2 ^ h`-row cyclic shift sequence induced by a complete tree labeling `τ`. -/
def treeToShift {h s : ℕ} (τ : TreeLabeling h s) : Fin (2 ^ h) → ZMod s :=
  subtreeShift τ h le_rfl ⟨0, Nat.two_pow_pos (h - h)⟩
/-- Definitional unfolding of `treeToShift`. -/
theorem treeToShift_def {h s : ℕ} (τ : TreeLabeling h s) :
    treeToShift τ = subtreeShift τ h le_rfl ⟨0, Nat.two_pow_pos (h - h)⟩ := by rfl
/-- Pointwise evaluation of `treeToShift`. -/
@[simp, grind =] theorem treeToShift_apply {h s : ℕ} (τ : TreeLabeling h s) (r : Fin (2 ^ h)) :
    treeToShift τ r = subtreeShift τ h le_rfl ⟨0, Nat.two_pow_pos (h - h)⟩ r := by rfl
/-- The first row (`0`) always receives shift `0` under `treeToShift τ`. -/
theorem treeToShift_zero {h s : ℕ} (τ : TreeLabeling h s) :
    treeToShift τ ⟨0, Nat.two_pow_pos h⟩ = 0 :=
  subtreeShift_leftmost_zero τ h le_rfl ⟨0, Nat.two_pow_pos (h - h)⟩

private theorem subtree_row_lt {h j : ℕ} (hj : j ≤ h) (idx : Fin (2 ^ (h - j)))
    (r : Fin (2 ^ j)) : idx.1 * 2 ^ j + r.1 < 2 ^ h := by
  have hm := Nat.mul_le_mul_right (2 ^ j) (idx.2 : idx.1 + 1 ≤ 2 ^ (h - j))
  rw [← Nat.pow_add, Nat.sub_add_cancel hj] at hm; nlinarith [r.2]

/-- Restriction of a `2 ^ h × s` submatrix coloring `C` to the `2 ^ j` rows of `(j, idx)`. -/
def subtreeColoring {h s : ℕ} (C : SubmatrixVertex (2 ^ h) s → Bool) (j : ℕ) (hj : j ≤ h)
    (idx : Fin (2 ^ (h - j))) : SubmatrixVertex (2 ^ j) s → Bool :=
  fun p ↦ C (⟨idx.1 * 2 ^ j + p.1.1, subtree_row_lt hj idx p.1⟩, p.2)
/-- Definitional unfolding of `subtreeColoring`. -/
theorem subtreeColoring_def {h s : ℕ} (C : SubmatrixVertex (2 ^ h) s → Bool) (j : ℕ) (hj : j ≤ h)
    (idx : Fin (2 ^ (h - j))) :
    subtreeColoring C j hj idx = fun p ↦ C (⟨idx.1 * 2 ^ j + p.1.1, by
      have hm := Nat.mul_le_mul_right (2 ^ j) (idx.2 : idx.1 + 1 ≤ 2 ^ (h - j))
      rw [← Nat.pow_add, Nat.sub_add_cancel hj] at hm; nlinarith [p.1.2]⟩, p.2) := by rfl
/-- Evaluation of `subtreeColoring` on a `2 ^ j × s` submatrix vertex. -/
@[simp, grind =] theorem subtreeColoring_apply {h s : ℕ} (C : SubmatrixVertex (2 ^ h) s → Bool)
    (j : ℕ) (hj : j ≤ h) (idx : Fin (2 ^ (h - j))) (p : SubmatrixVertex (2 ^ j) s) :
    subtreeColoring C j hj idx p = C (⟨idx.1 * 2 ^ j + p.1.1, by
      have hm := Nat.mul_le_mul_right (2 ^ j) (idx.2 : idx.1 + 1 ≤ 2 ^ (h - j))
      rw [← Nat.pow_add, Nat.sub_add_cancel hj] at hm; nlinarith [p.1.2]⟩, p.2) := by rfl
/-- At the root (`j = h`), `subtreeColoring` recovers the full coloring `C`. -/
theorem subtreeColoring_root {h s : ℕ} (C : SubmatrixVertex (2 ^ h) s → Bool) :
    subtreeColoring C h le_rfl ⟨0, Nat.two_pow_pos (h - h)⟩ = C := by ext p; simp
/-- Column sets of color `b` in row `r` of `subtreeColoring C j hj idx` match `C`. -/
@[simp] theorem rowColorCols_subtreeColoring {h s : ℕ} [NeZero s]
    (C : SubmatrixVertex (2 ^ h) s → Bool) (j : ℕ) (hj : j ≤ h) (idx : Fin (2 ^ (h - j)))
    (b : Bool) (r : Fin (2 ^ j)) :
    rowColorCols (subtreeColoring C j hj idx) b r = rowColorCols C b ⟨idx.1 * 2 ^ j + r.1, by
      have hm := Nat.mul_le_mul_right (2 ^ j) (idx.2 : idx.1 + 1 ≤ 2 ^ (h - j))
      rw [← Nat.pow_add, Nat.sub_add_cancel hj] at hm; nlinarith [r.2]⟩ := by ext y; simp

/-- Every subtree restriction of a red-dominated coloring remains red-dominated. -/
theorem isRedDominated_subtreeColoring {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} (hC : IsRedDominated C) (j : ℕ) (hj : j ≤ h)
    (idx : Fin (2 ^ (h - j))) : IsRedDominated (subtreeColoring C j hj idx) := by
  rw [isRedDominated_iff, isConsistentlyDominatedBy_iff] at hC ⊢
  intro r; rw [isRowDominating_iff, rowColorCols_subtreeColoring]
  exact isRowDominating_iff.mp (hC ⟨idx.1 * 2 ^ j + r.1, subtree_row_lt hj idx r⟩)

/-- Monochromatic red columns at level `j + 1` equal the intersection of the left subtree's
monochromatic columns with a cyclic shift of the right subtree's monochromatic columns. -/
theorem monoCols_subtree_succ {h s : ℕ} [NeZero s] (C : SubmatrixVertex (2 ^ h) s → Bool)
    (τ : TreeLabeling h s) {j : ℕ} (hj : j + 1 ≤ h) (idx : Fin (2 ^ (h - (j + 1)))) :
    monoCols (subtreeColoring C (j + 1) hj idx) true (subtreeShift τ (j + 1) hj idx) =
      monoCols (subtreeColoring C j (Nat.le_of_succ_le hj) ⟨2 * idx.1, by
            have := idx.2; rw [show h - j = h - (j + 1) + 1 by omega, pow_succ']; omega⟩) true
          (subtreeShift τ j (Nat.le_of_succ_le hj) ⟨2 * idx.1, by
            have := idx.2; rw [show h - j = h - (j + 1) + 1 by omega, pow_succ']; omega⟩) ∩
        cyclicShift
          (monoCols (subtreeColoring C j (Nat.le_of_succ_le hj) ⟨2 * idx.1 + 1, by
                have := idx.2; rw [show h - j = h - (j + 1) + 1 by omega, pow_succ']; omega⟩) true
            (subtreeShift τ j (Nat.le_of_succ_le hj) ⟨2 * idx.1 + 1, by
                have := idx.2; rw [show h - j = h - (j + 1) + 1 by omega, pow_succ']; omega⟩))
          (subtreeShift τ j (Nat.le_of_succ_le hj) ⟨2 * idx.1, by
                have := idx.2; rw [show h - j = h - (j + 1) + 1 by omega, pow_succ']; omega⟩
              ⟨2 ^ j - 1, Nat.sub_lt (Nat.two_pow_pos j) Nat.one_pos⟩ + τ ⟨j, hj⟩ idx) := by
  have hmul : idx.1 * 2 ^ (j + 1) = 2 * idx.1 * 2 ^ j := by rw [pow_succ']; ring
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
  have hsub1 : ∀ y a b c : ZMod s, y - (a + b + c) = y - (b + c) - a := fun _ _ _ _ ↦ by ring
  ext y
  simp only [Finset.mem_inter, mem_cyclicShift_iff, mem_monoCols_iff, subtreeColoring_apply]
  refine ⟨fun hy ↦ ⟨fun r' ↦ ?_, fun r' ↦ ?_⟩, fun ⟨hL, hR⟩ r ↦ ?_⟩
  · have hs := hy ⟨r'.1, by have := r'.2; omega⟩; rw [subtreeShift_succ_left τ hj idx r'.2] at hs
    simpa [show idx.1 * 2 ^ (j + 1) + r'.1 = 2 * idx.1 * 2 ^ j + r'.1 by omega] using hs
  · have hs := hy ⟨2 ^ j + r'.1, by have := r'.2; omega⟩
    rw [subtreeShift_succ_right τ hj idx (Nat.le_add_right _ _)] at hs
    have hi : idx.1 * 2 ^ (j + 1) + (2 ^ j + r'.1) =
        (2 * idx.1 + 1) * 2 ^ j + (2 ^ j + r'.1 - 2 ^ j) := by
      rw [Nat.add_sub_cancel_left]; nlinarith
    simpa [hi, Nat.add_sub_cancel_left, hsub1] using hs
  · by_cases hr : r.1 < 2 ^ j
    · rw [subtreeShift_succ_left τ hj idx hr]
      simpa [show idx.1 * 2 ^ (j + 1) + r.1 = 2 * idx.1 * 2 ^ j + r.1 by omega] using hL ⟨r.1, hr⟩
    · rw [subtreeShift_succ_right τ hj idx (Nat.not_lt.mp hr)]
      have hi : idx.1 * 2 ^ (j + 1) + r.1 = (2 * idx.1 + 1) * 2 ^ j + (r.1 - 2 ^ j) := by
        rw [add_mul, one_mul]; omega
      simpa [hi, ← hsub1] using hR ⟨r.1 - 2 ^ j, sub_two_pow_lt_two_pow hr⟩

/-- Subtree rooted at `(j, idx)` is *`ε`-good* if its shift sequence is `ε`-good. -/
def IsSubtreeEpsGood {h s : ℕ} [NeZero s] (C : SubmatrixVertex (2 ^ h) s → Bool) (ε : ℝ)
    (τ : TreeLabeling h s) (j : ℕ) (hj : j ≤ h) (idx : Fin (2 ^ (h - j))) : Prop :=
  IsEpsGoodShift (subtreeColoring C j hj idx) ε (subtreeShift τ j hj idx)
/-- Definitional unfolding of `IsSubtreeEpsGood`. -/
theorem isSubtreeEpsGood_def {h s : ℕ} [NeZero s] (C : SubmatrixVertex (2 ^ h) s → Bool)
    (ε : ℝ) (τ : TreeLabeling h s) (j : ℕ) (hj : j ≤ h) (idx : Fin (2 ^ (h - j))) :
    IsSubtreeEpsGood C ε τ j hj idx =
      IsEpsGoodShift (subtreeColoring C j hj idx) ε (subtreeShift τ j hj idx) := by rfl
/-- Logical characterization of `IsSubtreeEpsGood`. -/
@[grind =] theorem isSubtreeEpsGood_iff {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} {ε : ℝ} {τ : TreeLabeling h s} {j : ℕ} {hj : j ≤ h}
    {idx : Fin (2 ^ (h - j))} : IsSubtreeEpsGood C ε τ j hj idx ↔
      IsEpsGoodShift (subtreeColoring C j hj idx) ε (subtreeShift τ j hj idx) := by rfl
/-- `IsSubtreeEpsGood` at level `j` depends only on labels at levels strictly below `j`. -/
theorem isSubtreeEpsGood_congr_lt {h s : ℕ} [NeZero s] {C : SubmatrixVertex (2 ^ h) s → Bool}
    {ε : ℝ} {τ₁ τ₂ : TreeLabeling h s} {j : ℕ} {hj : j ≤ h} {idx : Fin (2 ^ (h - j))}
    (hcongr : ∀ k : Fin h, k.1 < j → τ₁ k = τ₂ k) :
    IsSubtreeEpsGood C ε τ₁ j hj idx ↔ IsSubtreeEpsGood C ε τ₂ j hj idx := by
  rw [isSubtreeEpsGood_iff, isSubtreeEpsGood_iff, subtreeShift_congr_lt j hj hcongr]

/-- `τ` is *`ε`-good up to level `j`* if every subtree at level `l ≤ j` (`l ≤ h`) is `ε`-good. -/
def IsEpsGoodUpToLevel {h s : ℕ} [NeZero s] (C : SubmatrixVertex (2 ^ h) s → Bool) (ε : ℝ)
    (τ : TreeLabeling h s) (j : ℕ) : Prop :=
  ∀ (l : ℕ) (hl : l ≤ h), l ≤ j → ∀ idx : Fin (2 ^ (h - l)), IsSubtreeEpsGood C ε τ l hl idx
/-- Definitional unfolding of `IsEpsGoodUpToLevel`. -/
theorem isEpsGoodUpToLevel_def {h s : ℕ} [NeZero s] (C : SubmatrixVertex (2 ^ h) s → Bool)
    (ε : ℝ) (τ : TreeLabeling h s) (j : ℕ) :
    IsEpsGoodUpToLevel C ε τ j = ∀ (l : ℕ) (hl : l ≤ h), l ≤ j →
      ∀ idx : Fin (2 ^ (h - l)), IsSubtreeEpsGood C ε τ l hl idx := by rfl
/-- Logical characterization of `IsEpsGoodUpToLevel`. -/
@[grind =] theorem isEpsGoodUpToLevel_iff {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} {ε : ℝ} {τ : TreeLabeling h s} {j : ℕ} :
    IsEpsGoodUpToLevel C ε τ j ↔ ∀ (l : ℕ) (hl : l ≤ h), l ≤ j →
      ∀ idx : Fin (2 ^ (h - l)), IsSubtreeEpsGood C ε τ l hl idx := by rfl

/-- Every red-dominated coloring is automatically `ε`-good up to leaf level `0`. -/
theorem isEpsGoodUpToLevel_zero {h s : ℕ} [NeZero s] {C : SubmatrixVertex (2 ^ h) s → Bool}
    (hC : IsRedDominated C) (ε : ℝ) (τ : TreeLabeling h s) : IsEpsGoodUpToLevel C ε τ 0 := by
  rw [isEpsGoodUpToLevel_iff]; rintro l hl hl0 idx; obtain rfl : l = 0 := Nat.le_zero.mp hl0
  rw [isSubtreeEpsGood_iff, isEpsGoodShift_iff]
  have hdom := isRowDominating_iff_real.mp ((isConsistentlyDominatedBy_iff.mp
    (isRedDominated_iff.mp (isRedDominated_subtreeColoring hC 0 hl idx))) ⟨0, Nat.two_pow_pos 0⟩)
  have hmono : monoCols (subtreeColoring C 0 hl idx) true (subtreeShift τ 0 hl idx) =
      rowColorCols (subtreeColoring C 0 hl idx) true ⟨0, Nat.two_pow_pos 0⟩ := by
    ext y; simp only [mem_monoCols_iff, mem_rowColorCols_iff]
    refine ⟨fun h ↦ by simpa [subtreeShift_zero] using h ⟨0, Nat.two_pow_pos 0⟩, fun h r ↦ ?_⟩
    obtain rfl : r = ⟨0, Nat.two_pow_pos 0⟩ := Fin.ext (by have := r.2; omega)
    simpa [subtreeShift_zero] using h
  rwa [hmono, show epsGoodThreshold s ε (2 ^ 0) = (s : ℝ) / 2 by simp [epsGoodThreshold_one]]

/-- A labeling `ε`-good up to level `h` induces an `ε`-good shift `treeToShift τ`. -/
theorem isEpsGoodShift_treeToShift_of_upToLevel {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} {ε : ℝ} {τ : TreeLabeling h s}
    (hτ : IsEpsGoodUpToLevel C ε τ h) : IsEpsGoodShift C ε (treeToShift τ) := by
  have hr := isSubtreeEpsGood_iff.mp
    ((isEpsGoodUpToLevel_iff.mp hτ) h le_rfl le_rfl ⟨0, Nat.two_pow_pos (h - h)⟩)
  rwa [subtreeColoring_root, ← treeToShift_def] at hr

/-- Replace the label assignment at level `k : Fin h` of `τ` with `σ`. -/
def updateLevelLabeling {h s : ℕ} (τ : TreeLabeling h s) (k : Fin h)
    (σ : LevelLabeling h (k.1 + 1) s) : TreeLabeling h s :=
  fun k' ↦ if hEq : k' = k then hEq ▸ σ else τ k'
/-- Definitional unfolding of `updateLevelLabeling`. -/
theorem updateLevelLabeling_def {h s : ℕ} (τ : TreeLabeling h s) (k : Fin h)
    (σ : LevelLabeling h (k.1 + 1) s) :
    updateLevelLabeling τ k σ = fun k' ↦ if hEq : k' = k then hEq ▸ σ else τ k' := by rfl
/-- Evaluating `updateLevelLabeling τ k σ` at `k` returns `σ`. -/
@[simp, grind =] theorem updateLevelLabeling_self {h s : ℕ} (τ : TreeLabeling h s) (k : Fin h)
    (σ : LevelLabeling h (k.1 + 1) s) : updateLevelLabeling τ k σ k = σ := by
  change (if hEq : k = k then hEq ▸ σ else τ k) = σ; simp
/-- Evaluating `updateLevelLabeling τ k σ` at `k' ≠ k` returns `τ k'`. -/
@[simp] theorem updateLevelLabeling_of_ne {h s : ℕ} (τ : TreeLabeling h s) {k k' : Fin h}
    (hk : k' ≠ k) (σ : LevelLabeling h (k.1 + 1) s) : updateLevelLabeling τ k σ k' = τ k' := by
  change (if hEq : k' = k then hEq ▸ σ else τ k') = τ k'; simp [hk]

/-- Set of `ε`-good level-`(k.1 + 1)` extensions `σ` of `τ`. -/
def epsGoodLevelExtensions {h s : ℕ} [NeZero s] (C : SubmatrixVertex (2 ^ h) s → Bool)
    (ε : ℝ) (τ : TreeLabeling h s) (k : Fin h) : Set (LevelLabeling h (k.1 + 1) s) :=
  {σ | IsEpsGoodUpToLevel C ε (updateLevelLabeling τ k σ) (k.1 + 1)}
/-- Definitional unfolding of `epsGoodLevelExtensions`. -/
theorem epsGoodLevelExtensions_def {h s : ℕ} [NeZero s] (C : SubmatrixVertex (2 ^ h) s → Bool)
    (ε : ℝ) (τ : TreeLabeling h s) (k : Fin h) : epsGoodLevelExtensions C ε τ k =
      {σ | IsEpsGoodUpToLevel C ε (updateLevelLabeling τ k σ) (k.1 + 1)} := by rfl
/-- Membership characterization for `epsGoodLevelExtensions`. -/
@[simp, grind =] theorem mem_epsGoodLevelExtensions_iff {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} {ε : ℝ} {τ : TreeLabeling h s} {k : Fin h}
    {σ : LevelLabeling h (k.1 + 1) s} : σ ∈ epsGoodLevelExtensions C ε τ k ↔
      IsEpsGoodUpToLevel C ε (updateLevelLabeling τ k σ) (k.1 + 1) := by rfl

end ShiftTreeModel

section Proposition4

/-- Intended Proposition 4 rectangle volume bound `(ε * ((1 - ε) / 2) ^ 2^(j-1)) ^ 2^(h-j)`. -/
noncomputable def prop4Nu (ε : ℝ) (h j : ℕ) : ℝ :=
  (ε * ((1 - ε) / 2) ^ (2 ^ (j - 1))) ^ (2 ^ (h - j))
/-- Definitional unfolding of `prop4Nu`. -/
theorem prop4Nu_def (ε : ℝ) (h j : ℕ) :
    prop4Nu ε h j = (ε * ((1 - ε) / 2) ^ (2 ^ (j - 1))) ^ (2 ^ (h - j)) := by rfl
/-- For `0 < ε < 1`, `prop4Nu ε h j` is strictly positive for all `h, j : ℕ`. -/
theorem prop4Nu_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h j : ℕ) : 0 < prop4Nu ε h j := by
  rw [prop4Nu_def]; have : 0 < (1 - ε) / 2 := by linarith
  positivity

/-- Literal printed Proposition 4 formula with negative exponent `-2 ^ (j - 1)`. -/
noncomputable def literalProp4Nu (ε : ℝ) (h j : ℕ) : ℝ :=
  (ε * ((1 - ε) / 2) ^ (-((2 ^ (j - 1) : ℕ) : ℤ))) ^ (2 ^ (h - j))
/-- Definitional unfolding of `literalProp4Nu`. -/
theorem literalProp4Nu_def (ε : ℝ) (h j : ℕ) : literalProp4Nu ε h j =
    (ε * ((1 - ε) / 2) ^ (-((2 ^ (j - 1) : ℕ) : ℤ))) ^ (2 ^ (h - j)) := by rfl

private def goodLevelCoord {h s : ℕ} [NeZero s] (C : SubmatrixVertex (2 ^ h) s → Bool)
    (ε : ℝ) (τ : TreeLabeling h s) (k : Fin h) (idx : Fin (2 ^ (h - (k.1 + 1)))) : Set (ZMod s) :=
  let hk : k.1 ≤ h := Nat.le_of_succ_le k.2
  let σL := subtreeShift τ k.1 hk ⟨2 * idx.1, two_mul_lt_pow_sub k.2 idx⟩
  let σR := subtreeShift τ k.1 hk ⟨2 * idx.1 + 1, two_mul_add_one_lt_pow_sub k.2 idx⟩
  let A := monoCols (subtreeColoring C k.1 hk ⟨2 * idx.1, two_mul_lt_pow_sub k.2 idx⟩) true σL
  let B := monoCols
    (subtreeColoring C k.1 hk ⟨2 * idx.1 + 1, two_mul_add_one_lt_pow_sub k.2 idx⟩) true σR
  let off := σL ⟨2 ^ k.1 - 1, Nat.sub_lt (Nat.two_pow_pos k.1) Nat.one_pos⟩
  {x : ZMod s | epsGoodThreshold s ε (2 ^ (k.1 + 1)) ≤ (#(A ∩ cyclicShift B (off + x)) : ℝ)}

private lemma epsGoodLevelExtensions_eq_univ_pi {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} {ε : ℝ} {τ : TreeLabeling h s} {k : Fin h}
    (hτ : IsEpsGoodUpToLevel C ε τ k.1) :
    epsGoodLevelExtensions C ε τ k = Set.univ.pi (goodLevelCoord C ε τ k) := by
  ext σ; rw [mem_epsGoodLevelExtensions_iff, isEpsGoodUpToLevel_iff, Set.mem_pi]
  have hcongr : ∀ {l : ℕ} (hl : l ≤ h), l ≤ k.1 →
      ∀ k' : Fin h, k'.1 < l → updateLevelLabeling τ k σ k' = τ k' := fun _ _ k' hk' ↦
    updateLevelLabeling_of_ne τ (Fin.ne_of_val_ne (by omega)) σ
  have hsub : ∀ idx : Fin (2 ^ (h - (k.1 + 1))),
      IsSubtreeEpsGood C ε (updateLevelLabeling τ k σ) (k.1 + 1) k.2 idx ↔
        σ idx ∈ goodLevelCoord C ε τ k idx := fun idx ↦ by
    rw [isSubtreeEpsGood_iff, isEpsGoodShift_iff, monoCols_subtree_succ]
    have hshift := subtreeShift_congr_lt k.1 (Nat.le_of_succ_le k.2)
      (hcongr (Nat.le_of_succ_le k.2) le_rfl)
    have hval : updateLevelLabeling τ k σ ⟨k.1, k.2⟩ idx = σ idx := by
      change updateLevelLabeling τ k σ k idx = σ idx; rw [updateLevelLabeling_self]
    simp only [goodLevelCoord, hshift, hval, Set.mem_ofPred_eq]
  refine ⟨fun hgood idx _ ↦ (hsub idx).mp (hgood (k.1 + 1) k.2 le_rfl idx),
    fun hcoord l hl hlk idx ↦ ?_⟩
  rcases lt_or_eq_of_le hlk with hlt | rfl
  · have hl_le : l ≤ k.1 := Nat.lt_succ_iff.mp hlt
    exact (isSubtreeEpsGood_congr_lt (hcongr hl hl_le)).mpr
      ((isEpsGoodUpToLevel_iff.mp hτ) l hl hl_le idx)
  · exact (hsub idx).mpr (hcoord idx (Set.mem_univ idx))

/-- When `τ` is `ε`-good up to level `k.1`, `epsGoodLevelExtensions C ε τ k` is a combinatorial
rectangle in `LevelLabeling h (k.1 + 1) s`. -/
theorem isCombinatorialRectangle_epsGoodLevelExtensions {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} {ε : ℝ} {τ : TreeLabeling h s} {k : Fin h}
    (hτ : IsEpsGoodUpToLevel C ε τ k.1) :
    Set.IsCombinatorialRectangle (epsGoodLevelExtensions C ε τ k) := by
  rw [epsGoodLevelExtensions_eq_univ_pi hτ]; exact Set.isCombinatorialRectangle_univ_pi _

/-- **Proposition 4 (`prop:level_good_labeling`)**: if `0 < ε < 1` and `τ` is `ε`-good up to level
`k.1`, then `epsGoodLevelExtensions C ε τ k` has volume at least `prop4Nu ε h (k.1 + 1)`. -/
theorem rectVolume_epsGoodLevelExtensions_ge {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {τ : TreeLabeling h s} {k : Fin h} (hτ : IsEpsGoodUpToLevel C ε τ k.1) :
    prop4Nu ε h (k.1 + 1) ≤ Set.rectVolume (epsGoodLevelExtensions C ε τ k) := by
  classical
  rw [epsGoodLevelExtensions_eq_univ_pi hτ, Set.rectVolume_univ_pi, ZMod.card s]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have h1e_nn : 0 ≤ 1 - ε := by linarith
  have hcoord : ∀ idx : Fin (2 ^ (h - (k.1 + 1))),
      ε * ((1 - ε) / 2) ^ (2 ^ k.1) ≤ ((goodLevelCoord C ε τ k idx).ncard : ℝ) / (s : ℝ) := by
    intro idx; have hk : k.1 ≤ h := Nat.le_of_succ_le k.2
    let idxL : Fin (2 ^ (h - k.1)) := ⟨2 * idx.1, two_mul_lt_pow_sub k.2 idx⟩
    let idxR : Fin (2 ^ (h - k.1)) := ⟨2 * idx.1 + 1, two_mul_add_one_lt_pow_sub k.2 idx⟩
    let σL := subtreeShift τ k.1 hk idxL; let σR := subtreeShift τ k.1 hk idxR
    let A := monoCols (subtreeColoring C k.1 hk idxL) true σL
    let B := monoCols (subtreeColoring C k.1 hk idxR) true σR
    let off := σL ⟨2 ^ k.1 - 1, Nat.sub_lt (Nat.two_pow_pos k.1) Nat.one_pos⟩
    have hA : epsGoodThreshold s ε (2 ^ k.1) ≤ (#A : ℝ) := isEpsGoodShift_iff.mp
      (isSubtreeEpsGood_iff.mp ((isEpsGoodUpToLevel_iff.mp hτ) k.1 hk le_rfl idxL))
    have hB : epsGoodThreshold s ε (2 ^ k.1) ≤ (#B : ℝ) := isEpsGoodShift_iff.mp
      (isSubtreeEpsGood_iff.mp ((isEpsGoodUpToLevel_iff.mp hτ) k.1 hk le_rfl idxR))
    have hthresh_mul : epsGoodThreshold s ε (2 ^ (k.1 + 1)) ≤
        (1 - ε) * ((#B : ℝ) / (s : ℝ)) * (#A : ℝ) := by
      rw [show 2 ^ (k.1 + 1) = 2 * 2 ^ k.1 by rw [pow_succ'],
        epsGoodThreshold_two_mul Nat.one_le_two_pow ε]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB hs_pos.le) h1e_nn)
        hA (by rw [epsGoodThreshold_def]; positivity) (by positivity)
    let G := Finset.univ.filter fun z : ZMod s ↦
      (1 - ε) * ((#B : ℝ) / (s : ℝ)) * (#A : ℝ) ≤ (#(A ∩ cyclicShift B z) : ℝ)
    have hG_vol := nextShiftVolume_card_right hε0 hε1 A B; dsimp only at hG_vol
    have hG_le : #G ≤ (goodLevelCoord C ε τ k idx).ncard := by
      have hcard : #G = #(G.image fun z : ZMod s ↦ z - off) :=
        (Finset.card_image_of_injective G fun a b hab ↦ sub_left_injective hab).symm
      rw [Set.ncard_eq_toFinset_card', hcard]
      refine Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩; rw [Set.mem_toFinset]
      change epsGoodThreshold s ε (2 ^ (k.1 + 1)) ≤ (#(A ∩ cyclicShift B (off + (z - off))) : ℝ)
      rw [add_sub_cancel]; exact hthresh_mul.trans (Finset.mem_filter.mp hz).2
    have hden_pos : 0 < 1 - (1 - ε) * ((#B : ℝ) / (s : ℝ)) := by
      have : (#B : ℝ) / (s : ℝ) ≤ 1 := by
        rw [div_le_one hs_pos]
        exact_mod_cast (by simpa [ZMod.card s] using Finset.card_le_univ B)
      nlinarith
    have heps : ε ≤ ε / (1 - (1 - ε) * ((#B : ℝ) / (s : ℝ))) := by
      rw [le_div_iff₀ hden_pos]; nlinarith [show 0 ≤ (1 - ε) * ((#B : ℝ) / (s : ℝ)) by positivity]
    have hB_lower : ε * (#B : ℝ) ≤ (#G : ℝ) := by
      calc ε * (#B : ℝ) = ε * ((#B : ℝ) / (s : ℝ)) * (s : ℝ) := by field_simp
        _ ≤ (ε / (1 - (1 - ε) * ((#B : ℝ) / (s : ℝ)))) * ((#B : ℝ) / (s : ℝ)) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heps (by positivity)) hs_pos.le
        _ ≤ (#G : ℝ) := hG_vol
    have hpow := pow_le_pow_of_le_one h1e_nn (by linarith) (Nat.sub_le (2 ^ k.1) 1)
    calc ε * ((1 - ε) / 2) ^ (2 ^ k.1) = ε * ((1 - ε) ^ (2 ^ k.1) / (2 : ℝ) ^ (2 ^ k.1)) := by
          rw [div_pow]
      _ ≤ ε * ((1 - ε) ^ (2 ^ k.1 - 1) / (2 : ℝ) ^ (2 ^ k.1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity)) hε0.le
      _ = ε * (epsGoodThreshold s ε (2 ^ k.1) / (s : ℝ)) := by
          rw [epsGoodThreshold_def]; field_simp
      _ ≤ ε * ((#B : ℝ) / (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB hs_pos.le) hε0.le
      _ ≤ ((goodLevelCoord C ε τ k idx).ncard : ℝ) / (s : ℝ) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right
            (hB_lower.trans (Nat.cast_le.mpr hG_le)) hs_pos.le
  rw [prop4Nu_def, show k.1 + 1 - 1 = k.1 by omega]
  calc (ε * ((1 - ε) / 2) ^ (2 ^ k.1)) ^ (2 ^ (h - (k.1 + 1)))
      = ∏ _idx : Fin (2 ^ (h - (k.1 + 1))), (ε * ((1 - ε) / 2) ^ (2 ^ k.1)) := by
        simp [Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ idx : Fin (2 ^ (h - (k.1 + 1))), ((goodLevelCoord C ε τ k idx).ncard : ℝ) / (s : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun idx _ ↦ hcoord idx)

/-- Refutation of `literalProp4Nu`: at `h = 2, j = 2, ε = 1 / 4`,
`literalProp4Nu (1 / 4) 2 2 = 16 / 9`, exceeding `Set.rectVolume (epsGoodLevelExtensions ...)`. -/
theorem literalProp4Nu_gt_one_erratum :
    literalProp4Nu (1 / 4 : ℝ) 2 2 = 16 / 9 ∧ 1 < literalProp4Nu (1 / 4 : ℝ) 2 2 ∧
      ∀ (s : ℕ) [NeZero s] (C : SubmatrixVertex (2 ^ 2) s → Bool) (τ : TreeLabeling 2 s),
        Set.rectVolume (epsGoodLevelExtensions C (1 / 4 : ℝ) τ ⟨1, by decide⟩) <
          literalProp4Nu (1 / 4 : ℝ) 2 2 := by
  have heq : literalProp4Nu (1 / 4 : ℝ) 2 2 = 16 / 9 := by rw [literalProp4Nu_def]; norm_num
  have hgt : 1 < literalProp4Nu (1 / 4 : ℝ) 2 2 := by linarith
  exact ⟨heq, hgt, fun s _ C τ ↦ (Set.rectVolume_le_one _).trans_lt hgt⟩

end Proposition4

section Proposition5AndSizeBounds

/-- Explicit Gabber–Galil rectangle hitting set for tree level `k : Fin h`. -/
noncomputable def levelHittingSet (s h : ℕ) [NeZero s] (ε : ℝ) (k : Fin h) :
    Finset (Fin (2 ^ (h - (k.1 + 1))) → ZMod s) :=
  SimpleGraph.rectangleHittingFinset (ZMod s) (2 ^ (h - (k.1 + 1))) (prop4Nu ε h (k.1 + 1))
/-- Definitional unfolding of `levelHittingSet`. -/
theorem levelHittingSet_def (s h : ℕ) [NeZero s] (ε : ℝ) (k : Fin h) :
    levelHittingSet s h ε k = SimpleGraph.rectangleHittingFinset (ZMod s) (2 ^ (h - (k.1 + 1)))
      (prop4Nu ε h (k.1 + 1)) := by rfl

/-- Cartesian-product hitting set `ℋ = ℋ₁ × … × ℋ_h` in `TreeLabeling h s`. -/
noncomputable def treeHittingSet (s h : ℕ) [NeZero s] (ε : ℝ) : Finset (TreeLabeling h s) :=
  Fintype.piFinset (levelHittingSet s h ε)
/-- Definitional unfolding of `treeHittingSet`. -/
theorem treeHittingSet_def (s h : ℕ) [NeZero s] (ε : ℝ) :
    treeHittingSet s h ε = Fintype.piFinset (levelHittingSet s h ε) := by rfl
/-- Membership characterization for `treeHittingSet`. -/
@[simp, grind =] theorem mem_treeHittingSet_iff {s h : ℕ} [NeZero s] {ε : ℝ}
    {τ : TreeLabeling h s} : τ ∈ treeHittingSet s h ε ↔
      ∀ k : Fin h, τ k ∈ levelHittingSet s h ε k := by simp [treeHittingSet_def]

/-- Projected shift-sequence hitting set `treeToShift '' treeHittingSet s h ε`. -/
noncomputable def treeShiftHittingSet (s h : ℕ) [NeZero s] (ε : ℝ) :
    Finset (Fin (2 ^ h) → ZMod s) := (treeHittingSet s h ε).image treeToShift
/-- Definitional unfolding of `treeShiftHittingSet`. -/
theorem treeShiftHittingSet_def (s h : ℕ) [NeZero s] (ε : ℝ) :
    treeShiftHittingSet s h ε = (treeHittingSet s h ε).image treeToShift := by rfl
/-- Membership characterization for `treeShiftHittingSet`. -/
@[simp, grind =] theorem mem_treeShiftHittingSet_iff {s h : ℕ} [NeZero s] {ε : ℝ}
    {σ : Fin (2 ^ h) → ZMod s} : σ ∈ treeShiftHittingSet s h ε ↔
      ∃ τ ∈ treeHittingSet s h ε, treeToShift τ = σ := by simp [treeShiftHittingSet_def]
/-- Cardinality of `treeShiftHittingSet` is at most that of `treeHittingSet`. -/
theorem card_treeShiftHittingSet_le_card_treeHittingSet (s h : ℕ) [NeZero s] (ε : ℝ) :
    #(treeShiftHittingSet s h ε) ≤ #(treeHittingSet s h ε) := by
  rw [treeShiftHittingSet_def]; exact Finset.card_image_le

private lemma exists_upToLevel_mem_prefix {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} (hC : IsRedDominated C) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) : ∀ (m : ℕ), m ≤ h → ∃ τ : TreeLabeling h s,
      IsEpsGoodUpToLevel C ε τ m ∧ ∀ k : Fin h, k.1 < m → τ k ∈ levelHittingSet s h ε k
  | 0, _ =>
      ⟨fun _ _ ↦ 0, isEpsGoodUpToLevel_zero hC ε _, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
      rcases exists_upToLevel_mem_prefix hC hε0 hε1 m (Nat.le_of_succ_le hm) with ⟨τ, hτg, hτh⟩
      let k : Fin h := ⟨m, hm⟩
      have hcor := cor_hittingSet_explicit (m := s) (d := 2 ^ (h - (k.1 + 1)))
        Nat.one_le_two_pow (prop4Nu_pos hε0 hε1 h (k.1 + 1))
      rw [← levelHittingSet_def] at hcor
      rcases (Set.isHittingSet_iff.mp hcor.2) (epsGoodLevelExtensions C ε τ k)
        ⟨isCombinatorialRectangle_epsGoodLevelExtensions hτg,
          rectVolume_epsGoodLevelExtensions_ge hε0 hε1 hτg⟩ with ⟨σ, hσ_ext, hσ_hit⟩
      refine ⟨updateLevelLabeling τ k σ, mem_epsGoodLevelExtensions_iff.mp hσ_ext,
        fun k' hk' ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with hlt | heq
      · rw [updateLevelLabeling_of_ne τ (Fin.ne_of_val_ne hlt.ne) σ]; exact hτh k' hlt
      · obtain rfl : k' = k := Fin.ext heq; rw [updateLevelLabeling_self]
        exact Finset.mem_coe.mp hσ_hit

/-- **Proposition 5 (tree form)**: for red-dominated `C` and `0 < ε < 1`, there exists
`τ ∈ treeHittingSet s h ε` that is `ε`-good up to level `h`. -/
theorem exists_epsGood_treeLabeling_mem_treeHittingSet {h s : ℕ} [NeZero s]
    {C : SubmatrixVertex (2 ^ h) s → Bool} (hC : IsRedDominated C)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ τ ∈ treeHittingSet s h ε, IsEpsGoodUpToLevel C ε τ h := by
  rcases exists_upToLevel_mem_prefix hC hε0 hε1 h le_rfl with ⟨τ, hτg, hτh⟩
  exact ⟨τ, mem_treeHittingSet_iff.mpr fun k ↦ hτh k k.2, hτg⟩

/-- **Proposition 5 (`prop:finalHS`)**: `treeShiftHittingSet s h ε` hits
`epsGoodShiftFamily (2 ^ h) s ε`. -/
theorem isHittingSet_treeShiftHittingSet {h s : ℕ} [NeZero s] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : Set.IsHittingSet (epsGoodShiftFamily (2 ^ h) s ε)
      (treeShiftHittingSet s h ε : Set (Fin (2 ^ h) → ZMod s)) := by
  rw [Set.isHittingSet_iff]; intro G hG
  rcases mem_epsGoodShiftFamily_iff.mp hG with ⟨C, hC, rfl⟩
  rcases exists_epsGood_treeLabeling_mem_treeHittingSet hC hε0 hε1 with ⟨τ, hτm, hτg⟩
  exact ⟨treeToShift τ, Finset.mem_coe.mpr
      (mem_epsGoodShifts_iff.mpr (isEpsGoodShift_treeToShift_of_upToLevel hτg)),
    Finset.mem_coe.mpr (mem_treeShiftHittingSet_iff.mpr ⟨τ, hτm, rfl⟩)⟩

/-- Total number of internal nodes across all `h` internal levels equals `2 ^ h - 1`. -/
theorem sum_levelDim_eq (h : ℕ) : ∑ k : Fin h, 2 ^ (h - (k.1 + 1)) = 2 ^ h - 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, zero_add, Nat.add_sub_cancel, Fin.val_succ]
      have heq : ∑ i : Fin h, 2 ^ (h + 1 - (i.1 + 1 + 1)) = ∑ i : Fin h, 2 ^ (h - (i.1 + 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
      rw [heq, ih, pow_succ']; have := Nat.one_le_two_pow (n := h); omega

private lemma sum_log_inv_prop4Nu_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {h : ℕ} (hh : 1 ≤ h) :
    ∑ k : Fin h, Real.logb 2 (1 / prop4Nu ε h (k.1 + 1)) =
      ((2 ^ h : ℝ) - 1) * Real.logb 2 (1 / ε) +
        (h : ℝ) * ((2 ^ (h - 1) : ℕ) : ℝ) * Real.logb 2 (2 / (1 - ε)) := by
  have h1e : 0 < 1 - ε := by linarith
  have hterm : ∀ k : Fin h, Real.logb 2 (1 / prop4Nu ε h (k.1 + 1)) =
      ((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) * Real.logb 2 (1 / ε) +
        ((2 ^ (h - 1) : ℕ) : ℝ) * Real.logb 2 (2 / (1 - ε)) := fun k ↦ by
    have heq : 1 / prop4Nu ε h (k.1 + 1) =
        ((1 / ε) * (2 / (1 - ε)) ^ (2 ^ k.1)) ^ (2 ^ (h - (k.1 + 1))) := by
      rw [prop4Nu_def, show k.1 + 1 - 1 = k.1 by omega, ← one_div_pow]
      congr 1; rw [div_pow, div_pow]; field_simp
    have hexp : ((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) * ((2 ^ k.1 : ℕ) : ℝ) =
        ((2 ^ (h - 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← pow_add, show h - (k.1 + 1) + k.1 = h - 1 by omega]
    rw [heq, Real.logb_pow, Real.logb_mul (one_div_pos.mpr hε0).ne' (by positivity),
      Real.logb_pow, mul_add, ← mul_assoc, hexp]
  have hdim : ∑ k : Fin h, ((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) = (2 ^ h : ℝ) - 1 := by
    rw [← Nat.cast_sum, sum_levelDim_eq, Nat.cast_sub Nat.one_le_two_pow]; simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hdim, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Log-volume sum bound (lines 673–678): for `1 ≤ h` and `0 < ε < 1 / 2`,
`∑ k : Fin h, log₂(1 / prop4Nu ε h (k + 1)) < 2 ^ h * log₂(1 / ε) + 2 * 2 ^ h * h`. -/
theorem sum_log_inv_prop4Nu_lt {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ∑ k : Fin h, Real.logb 2 (1 / prop4Nu ε h (k.1 + 1)) <
      (2 ^ h : ℝ) * Real.logb 2 (1 / ε) + 2 * (2 ^ h : ℝ) * (h : ℝ) := by
  have hε1 : ε < 1 := by linarith
  rw [sum_log_inv_prop4Nu_eq hε0 hε1 hh]
  have hlog_eps : 0 < Real.logb 2 (1 / ε) :=
    Real.logb_pos (by norm_num) (by rw [one_lt_div hε0]; linarith)
  have h1e : 0 < 1 - ε := by linarith
  have hlog_sub_lt : Real.logb 2 (2 / (1 - ε)) < 2 := by
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.logb_rpow (by norm_num) (by norm_num)
    calc Real.logb 2 (2 / (1 - ε)) < Real.logb 2 4 := Real.logb_lt_logb (by norm_num)
          (div_pos (by norm_num) h1e) (by rw [div_lt_iff₀ h1e]; linarith)
      _ = 2 := h4
  have hpow_le : ((2 ^ (h - 1) : ℕ) : ℝ) ≤ (2 ^ h : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le h 1)
  have h1 : (h : ℝ) * ((2 ^ (h - 1) : ℕ) : ℝ) ≤ (h : ℝ) * (2 ^ h : ℝ) :=
    mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg h)
  have h2 : (h : ℝ) * ((2 ^ (h - 1) : ℕ) : ℝ) * Real.logb 2 (2 / (1 - ε)) <
      (h : ℝ) * ((2 ^ (h - 1) : ℕ) : ℝ) * 2 :=
    mul_lt_mul_of_pos_left hlog_sub_lt (mul_pos (Nat.cast_pos.mpr hh) (by positivity))
  nlinarith

/-- Product upper bound on `#(treeHittingSet s h ε)` matching lines 667–670. -/
theorem card_treeHittingSet_le_prod {h s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (#(treeHittingSet s h ε) : ℝ) ≤
      (s : ℝ) ^ h * (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ)) *
        (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst *
          ∑ k : Fin h, Real.logb 2 (1 / prop4Nu ε h (k.1 + 1))) := by
  set L : ℝ := ∑ k : Fin h, Real.logb 2 (1 / prop4Nu ε h (k.1 + 1))
  have hlevel : ∀ k : Fin h, (#(levelHittingSet s h ε k) : ℝ) ≤
      (s : ℝ) * (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst *
        (((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) + Real.logb 2 (1 / prop4Nu ε h (k.1 + 1)))) := fun k ↦ by
    rw [levelHittingSet_def]
    exact (cor_hittingSet_explicit (m := s) (d := 2 ^ (h - (k.1 + 1))) Nat.one_le_two_pow
      (prop4Nu_pos hε0 hε1 h (k.1 + 1))).1
  have hdim_le : ((∑ k : Fin h, 2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) ≤ (2 ^ h : ℝ) := by
    rw [sum_levelDim_eq]; exact_mod_cast Nat.sub_le (2 ^ h) 1
  have hC_pos := SimpleGraph.rectangleHittingConst_pos
  calc (#(treeHittingSet s h ε) : ℝ)
      = ∏ k : Fin h, (#(levelHittingSet s h ε k) : ℝ) := by
        rw [treeHittingSet_def, Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ k : Fin h, ((s : ℝ) * (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst *
          (((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) + Real.logb 2 (1 / prop4Nu ε h (k.1 + 1))))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun k _ ↦ hlevel k)
    _ = (s : ℝ) ^ h * (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst *
          ((∑ k : Fin h, 2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) +
            SimpleGraph.rectangleHittingConst * L) := by
        simp_rw [mul_add]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.rpow_sum_of_pos (by norm_num), Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, Nat.cast_sum]
    _ ≤ (s : ℝ) ^ h * (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ) +
          SimpleGraph.rectangleHittingConst * L) := by gcongr; norm_num
    _ = _ := by rw [Real.rpow_add (by norm_num), mul_assoc]

private lemma one_div_two_pow_props {h : ℕ} (hh : 2 ≤ h) :
    let ε : ℝ := 1 / (2 ^ h : ℝ)
    0 < ε ∧ ε < 1 / 2 ∧ Real.logb 2 (1 / ε) = (h : ℝ) := by
  have hge4 : (4 : ℝ) ≤ (2 ^ h : ℝ) :=
    by exact_mod_cast (show 2 ^ 2 ≤ 2 ^ h from Nat.pow_le_pow_right (by decide) hh)
  refine ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith, ?_⟩
  rw [one_div_one_div, show (2 ^ h : ℝ) = (2 : ℝ) ^ (h : ℝ) by rw [Real.rpow_natCast],
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- Explicit exponential upper bound on `#(treeShiftHittingSet s h (1 / 2 ^ h))`: for `2 ≤ h`
and `s ≤ 2 ^ (2 * 2 ^ h)`, size is at most
`2 ^ ((2 + 4 * SimpleGraph.rectangleHittingConst) * 2 ^ h * h)`. -/
theorem card_treeShiftHittingSet_le_two_rpow {h s : ℕ} [NeZero s] (hh : 2 ≤ h)
    (hs : (s : ℝ) ≤ (2 : ℝ) ^ (2 * (2 ^ h : ℝ))) :
    (#(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) : ℝ) ≤
      (2 : ℝ) ^ ((2 + 4 * SimpleGraph.rectangleHittingConst) * (2 ^ h : ℝ) * (h : ℝ)) := by
  let ε : ℝ := 1 / (2 ^ h : ℝ)
  set L : ℝ := ∑ k : Fin h, Real.logb 2 (1 / prop4Nu ε h (k.1 + 1))
  obtain ⟨hε0, hε_half, hlog_eps⟩ := one_div_two_pow_props hh
  have hsum_log : L < 3 * (2 ^ h : ℝ) * (h : ℝ) := by
    have hlt := sum_log_inv_prop4Nu_lt (by omega : 1 ≤ h) hε0 hε_half
    rw [hlog_eps] at hlt; linarith
  have hs_pow : (s : ℝ) ^ h ≤ (2 : ℝ) ^ (2 * (2 ^ h : ℝ) * (h : ℝ)) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg s) hs h).trans_eq
      (by rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * (2 ^ h : ℝ))) h, ← Real.rpow_mul (by norm_num)])
  have hC_pos := SimpleGraph.rectangleHittingConst_pos
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hexp_le : 2 * (2 ^ h : ℝ) * (h : ℝ) + SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ) +
      SimpleGraph.rectangleHittingConst * L ≤
      (2 + 4 * SimpleGraph.rectangleHittingConst) * (2 ^ h : ℝ) * (h : ℝ) := by
    have h1 : (2 ^ h : ℝ) ≤ (2 ^ h : ℝ) * (h : ℝ) := le_mul_of_one_le_right (by positivity) hh_ge1
    nlinarith
  calc (#(treeShiftHittingSet s h ε) : ℝ)
      ≤ (#(treeHittingSet s h ε) : ℝ) :=
        Nat.cast_le.mpr (card_treeShiftHittingSet_le_card_treeHittingSet s h ε)
    _ ≤ (s : ℝ) ^ h * (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ)) *
          (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * L) :=
        card_treeHittingSet_le_prod hε0 (by linarith)
    _ ≤ (2 : ℝ) ^ (2 * (2 ^ h : ℝ) * (h : ℝ)) *
          (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ)) *
          (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * L) := by gcongr
    _ = (2 : ℝ) ^ (2 * (2 ^ h : ℝ) * (h : ℝ) + SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ) +
          SimpleGraph.rectangleHittingConst * L) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    _ ≤ _ := by gcongr; norm_num

/-- Single-level Corollary 3 hitting-set factor from line 668 of the paper. -/
noncomputable def cor3LevelFactor (C : ℝ) (s h : ℕ) (ε : ℝ) (k : Fin h) : ℝ :=
  (s : ℝ) * (2 : ℝ) ^ (C * (((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) +
    Real.logb 2 (1 / prop4Nu ε h (k.1 + 1))))
/-- Definitional unfolding of `cor3LevelFactor`. -/
theorem cor3LevelFactor_def (C : ℝ) (s h : ℕ) (ε : ℝ) (k : Fin h) :
    cor3LevelFactor C s h ε k = (s : ℝ) * (2 : ℝ) ^ (C * (((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) +
      Real.logb 2 (1 / prop4Nu ε h (k.1 + 1)))) := by rfl

/-- Refutation of the omitted constant `C` in `2 ^ (4 * t * log t)` (lines 682, 716, 720, 725):
for `C ≥ 3`, `h ≥ 2`, and `s ≥ 2 ^ (2 ^ h)`, the Corollary 3 product strictly exceeds
`2 ^ (4 * 2 ^ h * h)`. -/
theorem corollary3_productBound_gt_four_t_log_t {C : ℝ} (hC : 3 ≤ C) {h s : ℕ} (hh : 2 ≤ h)
    (hs : 2 ^ (2 ^ h) ≤ s) : (2 : ℝ) ^ (4 * (2 ^ h : ℝ) * (h : ℝ)) <
      ∏ k : Fin h, cor3LevelFactor C s h (1 / (2 ^ h : ℝ)) k := by
  let ε : ℝ := 1 / (2 ^ h : ℝ)
  set S : ℝ :=
    ∑ k : Fin h, (((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) + Real.logb 2 (1 / prop4Nu ε h (k.1 + 1)))
  obtain ⟨hε0, hε_half, hlog_eps⟩ := one_div_two_pow_props hh
  have hε1 : ε < 1 := by linarith
  have hlog_sub_gt : 1 < Real.logb 2 (2 / (1 - ε)) := by
    have hlt : 2 < 2 / (1 - ε) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ < Real.logb 2 (2 / (1 - ε)) := Real.logb_lt_logb (by norm_num) (by norm_num) hlt
  have hdim_sum : ∑ k : Fin h, ((2 ^ (h - (k.1 + 1)) : ℕ) : ℝ) = (2 ^ h : ℝ) - 1 := by
    rw [← Nat.cast_sum, sum_levelDim_eq, Nat.cast_sub Nat.one_le_two_pow]; simp
  have hsum_gt : (5 / 4 : ℝ) * ((2 ^ h : ℝ) * (h : ℝ)) < S := by
    dsimp [S]
    rw [Finset.sum_add_distrib, hdim_sum, sum_log_inv_prop4Nu_eq hε0 hε1 (by omega : 1 ≤ h),
      hlog_eps]
    have hhalf : 2 * ((2 ^ (h - 1) : ℕ) : ℝ) = (2 ^ h : ℝ) := by
      exact_mod_cast (by rw [← pow_succ', show h - 1 + 1 = h by omega] : 2 * 2 ^ (h - 1) = 2 ^ h)
    have hmul := mul_lt_mul_of_pos_left hlog_sub_gt
      (mul_pos (Nat.cast_pos.mpr (by omega : 0 < h))
        (by positivity : (0 : ℝ) < (2 ^ (h - 1) : ℕ)))
    have hge4 : (4 : ℝ) ≤ (2 ^ h : ℝ) := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ h from Nat.pow_le_pow_right (by decide) hh)
    nlinarith
  have hs_rpow : (2 : ℝ) ^ ((2 ^ h : ℝ) * (h : ℝ)) ≤ (s : ℝ) ^ h := by
    have hs_real : (2 : ℝ) ^ ((2 ^ h : ℕ) : ℝ) ≤ (s : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hs
    exact (by rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 ^ h : ℕ) : ℝ)) h,
      ← Real.rpow_mul (by norm_num)]; simp :
        (2 : ℝ) ^ ((2 ^ h : ℝ) * (h : ℝ)) = ((2 : ℝ) ^ ((2 ^ h : ℕ) : ℝ)) ^ h).symm ▸
      pow_le_pow_left₀ (by positivity) hs_real h
  have hprod_eq : ∏ k : Fin h, cor3LevelFactor C s h ε k = (s : ℝ) ^ h * (2 : ℝ) ^ (C * S) := by
    simp_rw [cor3LevelFactor_def]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.mul_sum]
  have hpos : (0 : ℝ) < (2 ^ h : ℝ) * (h : ℝ) := by positivity
  have hS_pos : 0 ≤ S := by linarith
  have hCsum : 3 * ((5 / 4 : ℝ) * ((2 ^ h : ℝ) * (h : ℝ))) < C * S :=
    lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right hC hS_pos)
  have hexp : 4 * (2 ^ h : ℝ) * (h : ℝ) < (2 ^ h : ℝ) * (h : ℝ) + C * S := by
    have heq4 : 4 * (2 ^ h : ℝ) * (h : ℝ) = 4 * ((2 ^ h : ℝ) * (h : ℝ)) := by ring
    linarith
  calc (2 : ℝ) ^ (4 * (2 ^ h : ℝ) * (h : ℝ)) < (2 : ℝ) ^ ((2 ^ h : ℝ) * (h : ℝ) + C * S) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
    _ = (2 : ℝ) ^ ((2 ^ h : ℝ) * (h : ℝ)) * (2 : ℝ) ^ (C * S) := Real.rpow_add (by norm_num) _ _
    _ ≤ (s : ℝ) ^ h * (2 : ℝ) ^ (C * S) := mul_le_mul_of_nonneg_right hs_rpow (by positivity)
    _ = ∏ k : Fin h, cor3LevelFactor C s h ε k := hprod_eq.symm

/-- Specialization of `corollary3_productBound_gt_four_t_log_t` to
`SimpleGraph.rectangleHittingConst`. -/
theorem corollary3_productBound_explicit_gt_four_t_log_t {h s : ℕ} (hh : 2 ≤ h)
    (hs : 2 ^ (2 ^ h) ≤ s) : (2 : ℝ) ^ (4 * (2 ^ h : ℝ) * (h : ℝ)) <
      ∏ k : Fin h, cor3LevelFactor SimpleGraph.rectangleHittingConst s h (1 / (2 ^ h : ℝ)) k := by
  have hC : 3 ≤ SimpleGraph.rectangleHittingConst := by
    rw [SimpleGraph.rectangleHittingConst_def, SimpleGraph.gabberGalilAlpha_def]; norm_num
  exact corollary3_productBound_gt_four_t_log_t hC hh hs

end Proposition5AndSizeBounds

end Papers.arxiv_2102_11674
