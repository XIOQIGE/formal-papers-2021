module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Caraceni, Michael Fuchs,
   Guan-Ru Yu, "Bijections for Ranked Tree-Child Networks", arXiv:2105.10137 (v2),
   https://arxiv.org/abs/2105.10137 (Discrete Mathematics 345(9), 112944, 2022,
   https://doi.org/10.1016/j.disc.2022.112944). Original paper copyright (c) 2021-2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors or licensors is implied.
-/

public import Papers.arxiv_2105_10137.CanonicalNetwork
public import Papers.arxiv_2105_10137.RankedNetwork
public import Papers.arxiv_2105_10137.RisingTransposition

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Cycle-Stratified Bijection Between Ranked Tree-Child Networks, Trees, and Permutations

This module formalizes the explicit bijection between ranked tree-child networks with a fixed
number of reticulation (equivalently, branching) events and pairs `(T, σ)` consisting of a ranked
binary tree `T` and a permutation `σ` with a prescribed number of disjoint cycles, as well as the
unsigned Stirling first-kind enumeration formula
$$\mathrm{RTC}_{\ell, b} = \genfrac{[}{]}{0pt}{}{\ell - 1}{b} \cdot \mathrm{RT}_{\ell},$$
established by Caraceni, Fuchs, and Yu (*Bijections for Ranked Tree-Child Networks*,
`arXiv:2105.10137v2`) under standard Lean axioms, both in bottom-up lineage coordinates
(`RtcnCoords`) and transported canonically onto `PhylogeneticTree.RankedTreeChildNetwork`.

Given a ranked tree-child network `N` on `ℓ ≥ 2` leaves with `k` reticulation events at 1-based
bottom-up positions `1 ≤ a₁ < … < aₖ ≤ ℓ - 2` (those indices where `N.profile` equals `1`), the
bijection replaces `a₁, …, aₖ` successively from bottom to top by branching events:

1. **Single-event local replacement**: At a reticulation event `(L₁, L₂, L₃)` (`L₁ < L₂`,
   `L₃ ∉ {L₁, L₂}`) on `m + 2` lineages with upper parent wires `l₁ < l₂`, replacing the event by
   `.branching L₁ L₂` identifies the branching parent wire `l₁'` with `l₁`, assigns the upper
   evolution of `l₂` to the former hybrid lineage `L₃` (now at upper wire `l₂' ≠ l₁'`), relabels
   the upper network via `RtcnCoords.reticToBranchPerm L₂ L₃`, and records the relative
   offset index `b_idx : Fin m` (`b₁ = b_idx.val + 1 ∈ {1, …, m}`).
2. **Multi-step decomposition**: Iterating the lowest-reticulation replacement `k` times yields a
   ranked binary tree `T : RtcnBinaryTreeCoords ℓ` together with a reticulation offset sequence
   `r : ReticOffsetSeq (ℓ - 1) k`. Applying the inverse local replacement in reverse order
   `i = k, …, 1` recovers `N` uniquely.
3. **Cycle-count bijections and Stirling enumeration**: Composing with the rising-minimum
   transposition bijection `ReticOffsetSeq.equivPermOrbitCount` identifies `r` with a permutation
   `σ ∈ Equiv.Perm (Finset.Icc 1 (ℓ - 1))` having `ℓ - 1 - k = b` disjoint cycles, yielding both
   stratified and global bijections and the exact formula for `RTC_{ℓ, b}` on both `RtcnCoords`
   and `PhylogeneticTree.RankedTreeChildNetwork`.

## Main declarations

- `ReticOffsetSeq.tail`, `ReticOffsetSeq.cons`: structural head-peeling and prepending operations
  on reticulation index-offset sequences.
- `RtcnCoords.reticToBranchPerm`, `RtcnCoords.reticToBranch_upperLabels_oneBased`,
  `RtcnCoords.localReticOffset`, `RtcnCoords.val_localReticOffset_add_one`,
  `RtcnCoords.val_succAbove_branchParentWire_add_one`, `RtcnCoords.localReticToBranchEquiv`:
  single-event reticulation-to-branching wire relabeling, three-case upper-label transformation
  formulas, recorded offset parameter, and exact local equivalence.
- `RtcnCoords.replaceLowestRetic`, `RtcnCoords.insertReticAt`,
  `RtcnCoords.reticCountEquivTreeOffset`, `RtcnCoords.profile_eq_one_iff_reticCountEquivTreeOffset`,
  `RtcnCoords.profile_at_reticCountEquivTreeOffset`: multi-step reticulation-to-tree bijection with
  `ReticOffsetSeq (ℓ - 1) k` and exact bottom-up profile characterization.
- `RtcnCoords.reticCountEquivTreePerm`, `RtcnCoords.reticCountEquivTreePermFin`,
  `RtcnCoords.branchCountEquivTreePerm`, `RtcnCoords.branchCountEquivTreePermFin`,
  `RtcnCoords.equivTreeProdPerm`, `RtcnCoords.equivTreeProdPermFin`: coordinate-level bijections
  onto pairs `(T, σ)` stratified by reticulation count, branching-event count, and globally.
- `RtcnCoords.card_filter_numBranchingEvents_eq`,
  `RtcnCoords.card_filter_numBranchingEvents_eq_explicit`,
  `RtcnCoords.card_filter_numReticulations_eq`, `RtcnCoords.card_eq_card_tree_mul_factorial`:
  unsigned Stirling first-kind counting formulas for `RTC_{ℓ, b}` and `RTC_ℓ`.
- `canonicalReticCountEquivTreePerm`, `canonicalBranchCountEquivTreePerm`,
  `canonicalEquivTreeProdPerm`, `orbitCount_snd_canonicalEquivTreeProdPerm`,
  `canonicalCard_filter_numBranchingEvents_eq`,
  `canonicalCard_filter_numBranchingEvents_eq_explicit`,
  `canonicalCard_filter_numReticulations_eq`, `canonicalCard_eq_card_tree_mul_factorial`:
  Section 3 headline bijections and Stirling enumeration lifted directly to
  `PhylogeneticTree.RankedTreeChildNetwork ℓ` and `CanonicalRankedBinaryTree ℓ`.
- `RtcnCoords.fig9Network`, `RtcnBinaryTreeCoords.fig9Tree`, `RtcnCoords.fig9Network_spec`,
  `canonicalReticCountEquivTreePerm_fig9Network`: concrete `ℓ = 6, k = 3` benchmark (Figures 8–9)
  verifying the profile `(1, 0, 1, 1, 0)`, offset sequence `(1, 3), (3, 2), (4, 1)`, resulting
  ranked binary tree, 2-cycle permutation `(1, 5, 3, 4)(2)`, and canonical agreement.

## Source correspondence

- `bijection-RTCN-rev.tex` (`arXiv:2105.10137v2`):
  - Section 1 (``, lines 95–100):
    `RtcnCoords.card_filter_numBranchingEvents_eq`,
    `RtcnCoords.card_filter_numBranchingEvents_eq_explicit`,
    `RtcnCoords.card_filter_numReticulations_eq`, `canonicalCard_filter_numBranchingEvents_eq`,
    `canonicalCard_filter_numBranchingEvents_eq_explicit`,
    `canonicalCard_filter_numReticulations_eq`.
  - Section 3 (``, ``,
    ``, ``,
    lines 213–262 and 280–292):
    `RtcnCoords.reticToBranchPerm`, `RtcnCoords.reticToBranch_upperLabels_oneBased`,
    `RtcnCoords.localReticOffset`, `RtcnCoords.localReticToBranchEquiv`,
    `RtcnCoords.reticCountEquivTreeOffset`, `RtcnCoords.reticCountEquivTreePerm`,
    `RtcnCoords.branchCountEquivTreePerm`, `RtcnCoords.equivTreeProdPerm`,
    `canonicalReticCountEquivTreePerm`, `canonicalBranchCountEquivTreePerm`,
    `canonicalEquivTreeProdPerm`, `RtcnCoords.fig9Network`, `RtcnBinaryTreeCoords.fig9Tree`,
    `RtcnCoords.fig9Network_spec`, `canonicalReticCountEquivTreePerm_fig9Network`.

## Formalization Notes

None. All definitions and theorems in this module are proved unconditionally in Lean with standard
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

open PhylogeneticTree
open scoped Finset

/-! ### 1. Structural Operations on `ReticOffsetSeq` -/

namespace ReticOffsetSeq

/-- Drop the initial index-offset pair `(a₁, b₁)` from `r : ReticOffsetSeq n (k + 1)`. -/
def tail {n k : ℕ} (r : ReticOffsetSeq n (k + 1)) : ReticOffsetSeq n k where
  a i := r.a i.succ
  b i := r.b i.succ
  strictMono_a _ _ hij := r.strictMono_a (Fin.succ_lt_succ_iff.2 hij)
  bounds i := r.bounds i.succ

@[simp, grind =]
theorem tail_a {n k : ℕ} (r : ReticOffsetSeq n (k + 1)) (i : Fin k) :
    r.tail.a i = r.a i.succ := rfl

@[simp, grind =]
theorem tail_b {n k : ℕ} (r : ReticOffsetSeq n (k + 1)) (i : Fin k) :
    r.tail.b i = r.b i.succ := rfl

/-- Prepend an index-offset pair `(a₀, b₀)` satisfying `1 ≤ a₀`, `1 ≤ b₀`, `a₀ + b₀ ≤ n`, and
`a₀ < r.a i` (for all `i`) to `r : ReticOffsetSeq n k`. -/
def cons {n k : ℕ} (a₀ b₀ : ℕ) (hb₀ : 1 ≤ a₀ ∧ 1 ≤ b₀ ∧ a₀ + b₀ ≤ n)
    (r : ReticOffsetSeq n k) (ha₀ : ∀ i : Fin k, a₀ < r.a i) : ReticOffsetSeq n (k + 1) where
  a := Fin.cons a₀ r.a
  b := Fin.cons b₀ r.b
  strictMono_a i j hij := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hij (lt_irrefl 0)
    · simpa using ha₀ j'
    · exact absurd hij (Fin.not_lt_zero i'.succ)
    · simpa using r.strictMono_a (Fin.succ_lt_succ_iff.1 hij)
  bounds := Fin.cases hb₀ r.bounds

@[simp, grind =]
theorem cons_a_zero {n k : ℕ} (a₀ b₀ : ℕ) (hb₀ : 1 ≤ a₀ ∧ 1 ≤ b₀ ∧ a₀ + b₀ ≤ n)
    (r : ReticOffsetSeq n k) (ha₀ : ∀ i : Fin k, a₀ < r.a i) :
    (r.cons a₀ b₀ hb₀ ha₀).a 0 = a₀ := rfl

@[simp, grind =]
theorem cons_b_zero {n k : ℕ} (a₀ b₀ : ℕ) (hb₀ : 1 ≤ a₀ ∧ 1 ≤ b₀ ∧ a₀ + b₀ ≤ n)
    (r : ReticOffsetSeq n k) (ha₀ : ∀ i : Fin k, a₀ < r.a i) :
    (r.cons a₀ b₀ hb₀ ha₀).b 0 = b₀ := rfl

@[simp, grind =]
theorem cons_a_succ {n k : ℕ} (a₀ b₀ : ℕ) (hb₀ : 1 ≤ a₀ ∧ 1 ≤ b₀ ∧ a₀ + b₀ ≤ n)
    (r : ReticOffsetSeq n k) (ha₀ : ∀ i : Fin k, a₀ < r.a i) (i : Fin k) :
    (r.cons a₀ b₀ hb₀ ha₀).a i.succ = r.a i := rfl

@[simp, grind =]
theorem cons_b_succ {n k : ℕ} (a₀ b₀ : ℕ) (hb₀ : 1 ≤ a₀ ∧ 1 ≤ b₀ ∧ a₀ + b₀ ≤ n)
    (r : ReticOffsetSeq n k) (ha₀ : ∀ i : Fin k, a₀ < r.a i) (i : Fin k) :
    (r.cons a₀ b₀ hb₀ ha₀).b i.succ = r.b i := rfl

@[simp, grind =]
theorem cons_tail {n k : ℕ} (a₀ b₀ : ℕ) (hb₀ : 1 ≤ a₀ ∧ 1 ≤ b₀ ∧ a₀ + b₀ ≤ n)
    (r : ReticOffsetSeq n k) (ha₀ : ∀ i : Fin k, a₀ < r.a i) :
    (r.cons a₀ b₀ hb₀ ha₀).tail = r := by ext i <;> rfl

@[simp, grind =]
theorem cons_self_tail {n k : ℕ} (r : ReticOffsetSeq n (k + 1)) :
    r.tail.cons (r.a 0) (r.b 0) (r.bounds 0)
      (fun i ↦ r.strictMono_a (Fin.succ_pos i)) = r := by
  ext i <;> exact Fin.cases rfl (fun _ ↦ rfl) i

end ReticOffsetSeq

/-! ### 2. Single-Event Reticulation-to-Branching Local Replacement -/

namespace RtcnCoords

private lemma opIIRelativeRank_succAbove {ℓ : ℕ} (c : Fin (ℓ + 1)) (u : Fin ℓ) :
    opIIRelativeRank c (c.succAbove u) (c.succAbove_ne u).symm = u :=
  Fin.succAbove_right_injective (succAbove_opIIRelativeRank c _ _)

private lemma val_opIIRelativeRank_of_lt {ℓ : ℕ} {c x : Fin (ℓ + 1)} (hxl : x < c) :
    (opIIRelativeRank c x hxl.ne').val = x.val := by
  have hu := succAbove_opIIRelativeRank c x hxl.ne'
  by_cases hlt : (opIIRelativeRank c x hxl.ne').castSucc < c
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hu
    simpa [Fin.val_castSucc] using congrArg Fin.val hu
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)] at hu
    have hle : c.val ≤ (opIIRelativeRank c x hxl.ne').val := not_lt.mp hlt
    have hval : (opIIRelativeRank c x hxl.ne').val + 1 = x.val := by
      simpa using congrArg Fin.val hu
    have hlt_val : x.val < c.val := hxl
    omega

private lemma val_opIIRelativeRank_add_one_of_gt {ℓ : ℕ} {c x : Fin (ℓ + 1)} (hcx : c < x) :
    (opIIRelativeRank c x hcx.ne).val + 1 = x.val := by
  have hu := succAbove_opIIRelativeRank c x hcx.ne
  by_cases hlt : (opIIRelativeRank c x hcx.ne).castSucc < c
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hu
    have hlt_u : (opIIRelativeRank c x hcx.ne).val < c.val := hlt
    have hval : (opIIRelativeRank c x hcx.ne).val = x.val := by
      simpa [Fin.val_castSucc] using congrArg Fin.val hu
    have hcx_val : c.val < x.val := hcx
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)] at hu
    simpa using congrArg Fin.val hu

@[simp, grind =]
theorem val_branchParentWire {ℓ : ℕ} (a b : Fin (ℓ + 2)) (hab : a < b) :
    (branchParentWire a b hab).val = a.val := by
  have hu := succAbove_branchParentWire a b hab
  by_cases hlt : (branchParentWire a b hab).castSucc < b
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hu
    simpa [Fin.val_castSucc] using congrArg Fin.val hu
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)] at hu
    have hle : b.val ≤ (branchParentWire a b hab).val := not_lt.mp hlt
    have hval : (branchParentWire a b hab).val + 1 = a.val := by simpa using congrArg Fin.val hu
    have hab_val : a.val < b.val := hab
    omega

/-- Upper-wire relabeling permutation `Equiv.Perm (Fin (m + 1))` induced by replacing a bottom
reticulation event `(L₁, L₂, L₃)` with `.branching L₁ L₂`: embeds old upper indices via
`L₃.succAbove`, swaps `L₂` and `L₃`, and projects into `Fin (m + 2) \ {L₂}` via `L₂.succAbove`. -/
def reticToBranchPerm {m : ℕ} (L₂ L₃ : Fin (m + 2)) : Equiv.Perm (Fin (m + 1)) :=
  removePointPerm (Equiv.swap L₂ L₃) L₃ L₂ (Equiv.swap_apply_right L₂ L₃)

/-- Defining formula for `RtcnCoords.reticToBranchPerm`. -/
theorem reticToBranchPerm_def {m : ℕ} (L₂ L₃ : Fin (m + 2)) :
    reticToBranchPerm L₂ L₃ =
      removePointPerm (Equiv.swap L₂ L₃) L₃ L₂ (Equiv.swap_apply_right L₂ L₃) := rfl

@[simp, grind =]
theorem succAbove_reticToBranchPerm {m : ℕ} (L₂ L₃ : Fin (m + 2)) (u : Fin (m + 1)) :
    L₂.succAbove (reticToBranchPerm L₂ L₃ u) = Equiv.swap L₂ L₃ (L₃.succAbove u) :=
  succAbove_removePointPerm (Equiv.swap L₂ L₃) L₃ L₂ (Equiv.swap_apply_right L₂ L₃) u

@[simp, grind =]
theorem reticToBranchPerm_self {m : ℕ} (L : Fin (m + 2)) : reticToBranchPerm L L = 1 := by
  refine Equiv.Perm.ext fun u ↦ ?_
  apply Fin.succAbove_right_injective (p := L)
  simp

/-- Multiplying `reticToBranchPerm L₃ L₂` with `reticToBranchPerm L₂ L₃` yields the identity. -/
theorem reticToBranchPerm_mul_swap {m : ℕ} (L₂ L₃ : Fin (m + 2)) :
    reticToBranchPerm L₃ L₂ * reticToBranchPerm L₂ L₃ = 1 := by
  refine Equiv.Perm.ext fun u ↦ ?_
  apply Fin.succAbove_right_injective (p := L₃)
  calc
    L₃.succAbove ((reticToBranchPerm L₃ L₂ * reticToBranchPerm L₂ L₃) u) =
        Equiv.swap L₃ L₂ (L₂.succAbove (reticToBranchPerm L₂ L₃ u)) :=
      succAbove_reticToBranchPerm L₃ L₂ (reticToBranchPerm L₂ L₃ u)
    _ = Equiv.swap L₃ L₂ (Equiv.swap L₂ L₃ (L₃.succAbove u)) := by
      rw [succAbove_reticToBranchPerm]
    _ = L₃.succAbove ((1 : Equiv.Perm (Fin (m + 1))) u) := by
      rw [Equiv.swap_comm L₃ L₂, Equiv.swap_apply_self]; rfl

@[simp, grind =]
theorem reticToBranchPerm_inv {m : ℕ} (L₂ L₃ : Fin (m + 2)) :
    (reticToBranchPerm L₂ L₃)⁻¹ = reticToBranchPerm L₃ L₂ :=
  inv_eq_of_mul_eq_one_left (reticToBranchPerm_mul_swap L₂ L₃)

@[simp, grind =]
theorem reticToBranchPerm_symm {m : ℕ} (L₂ L₃ : Fin (m + 2)) :
    (reticToBranchPerm L₂ L₃).symm = reticToBranchPerm L₃ L₂ :=
  reticToBranchPerm_inv L₂ L₃

/-- Under `reticToBranchPerm L₂ L₃`, the smaller reticulation parent `l₁` (the rank of `L₁` in
`Fin (m + 2) \ {L₃}`) maps to the branching parent wire `l₁' = branchParentWire L₁ L₂ hL₁₂`. -/
@[simp, grind =]
theorem reticToBranchPerm_apply_fst {m : ℕ} {L₁ L₂ L₃ : Fin (m + 2)} (hL₁₂ : L₁ < L₂)
    (h₃₁ : L₃ ≠ L₁) :
    reticToBranchPerm L₂ L₃ (opIIRelativeRank L₃ L₁ h₃₁) = branchParentWire L₁ L₂ hL₁₂ := by
  apply Fin.succAbove_right_injective (p := L₂)
  rw [succAbove_reticToBranchPerm, succAbove_opIIRelativeRank, succAbove_branchParentWire,
    Equiv.swap_apply_of_ne_of_ne hL₁₂.ne h₃₁.symm]

/-- Under `reticToBranchPerm L₂ L₃`, the larger reticulation parent `l₂` (the rank of `L₂` in
`Fin (m + 2) \ {L₃}`) maps to `l₂'`, the rank of the former hybrid lineage `L₃` in
`Fin (m + 2) \ {L₂}`. -/
@[simp, grind =]
theorem reticToBranchPerm_apply_snd {m : ℕ} {L₂ L₃ : Fin (m + 2)} (h₃₂ : L₃ ≠ L₂) :
    reticToBranchPerm L₂ L₃ (opIIRelativeRank L₃ L₂ h₃₂) = opIIRelativeRank L₂ L₃ h₃₂.symm := by
  apply Fin.succAbove_right_injective (p := L₂)
  rw [succAbove_reticToBranchPerm, succAbove_opIIRelativeRank, succAbove_opIIRelativeRank,
    Equiv.swap_apply_left]

/-- Every upper wire `u` other than the larger reticulation parent `l₂` preserves its underlying
child lineage in `Fin (m + 2)` across `reticToBranchPerm L₂ L₃`. -/
theorem succAbove_reticToBranchPerm_of_ne {m : ℕ} {L₂ L₃ : Fin (m + 2)} (h₃₂ : L₃ ≠ L₂)
    {u : Fin (m + 1)} (hu : u ≠ opIIRelativeRank L₃ L₂ h₃₂) :
    L₂.succAbove (reticToBranchPerm L₂ L₃ u) = L₃.succAbove u := by
  rw [succAbove_reticToBranchPerm]
  refine Equiv.swap_apply_of_ne_of_ne ?_ (L₃.succAbove_ne u)
  intro hEq
  apply hu
  apply Fin.succAbove_right_injective (p := L₃)
  rw [hEq, succAbove_opIIRelativeRank]

/-- Three-case 1-based coordinate formulas for the new upper labels `l₁' = branchParentWire L₁ L₂`
and `l₂' = opIIRelativeRank L₂ L₃` in terms of `L₁ < L₂`, `L₃ ∉ {L₁, L₂}`, and `l₁`:
- if `L₃ < L₁`, then `l₁' = L₁ = l₁ + 1` and `l₂' = L₃` in 1-based labels;
- if `L₂ < L₃`, then `l₁' = L₁ = l₁` and `l₂' = L₃ - 1` in 1-based labels;
- if `L₁ < L₃ < L₂`, then `l₁' = L₁ = l₁` and `l₂' = L₃` in 1-based labels. -/
theorem reticToBranch_upperLabels_oneBased {m : ℕ} (L₁ L₂ L₃ : Fin (m + 2))
    (hL₁₂ : L₁ < L₂) (h₃₁ : L₃ ≠ L₁) (h₃₂ : L₃ ≠ L₂) :
    let l₁ := opIIRelativeRank L₃ L₁ h₃₁
    let l₁' := branchParentWire L₁ L₂ hL₁₂
    let l₂' := opIIRelativeRank L₂ L₃ h₃₂.symm
    l₁'.val + 1 = L₁.val + 1 ∧
      (L₃ < L₁ → l₁'.val + 1 = (l₁.val + 1) + 1 ∧ l₂'.val + 1 = L₃.val + 1) ∧
      (L₂ < L₃ → l₁'.val + 1 = l₁.val + 1 ∧ l₂'.val + 1 = (L₃.val + 1) - 1) ∧
      (L₁ < L₃ → L₃ < L₂ → l₁'.val + 1 = l₁.val + 1 ∧ l₂'.val + 1 = L₃.val + 1) := by
  dsimp only
  refine ⟨by rw [val_branchParentWire], ?_, ?_, ?_⟩
  · intro h31_lt
    rw [val_branchParentWire, ← val_opIIRelativeRank_add_one_of_gt h31_lt,
      val_opIIRelativeRank_of_lt (h31_lt.trans hL₁₂)]
    exact ⟨rfl, rfl⟩
  · intro h23_lt
    rw [val_branchParentWire, val_opIIRelativeRank_of_lt (hL₁₂.trans h23_lt),
      ← val_opIIRelativeRank_add_one_of_gt h23_lt]
    exact ⟨rfl, rfl⟩
  · intro h13_lt h32_lt
    rw [val_branchParentWire, val_opIIRelativeRank_of_lt h13_lt, val_opIIRelativeRank_of_lt h32_lt]
    exact ⟨rfl, rfl⟩

/-- After replacing `.reticulation L₁ L₂ L₃` by `.branching L₁ L₂`, the branching parent wire `l₁'`
and the former hybrid wire `l₂'` are distinct in `Fin (m + 1)`. -/
theorem branchParentWire_ne_opIIRelativeRank {m : ℕ} {L₁ L₂ L₃ : Fin (m + 2)}
    (hL₁₂ : L₁ < L₂) (h₃₁ : L₃ ≠ L₁) (h₃₂ : L₃ ≠ L₂) :
    branchParentWire L₁ L₂ hL₁₂ ≠ opIIRelativeRank L₂ L₃ h₃₂.symm := by
  intro hEq
  apply h₃₁.symm
  have h := congrArg L₂.succAbove hEq
  rwa [succAbove_branchParentWire, succAbove_opIIRelativeRank] at h

/-- Zero-based offset index `b_idx : Fin m` (encoding `b₁ = b_idx.val + 1 ∈ {1, …, m}`) recorded
when replacing a bottom reticulation event `(L₁, L₂, L₃)` by `.branching L₁ L₂`: the relative rank
of `l₂'` in `Fin (m + 1) \ {l₁'}`. -/
def localReticOffset {m : ℕ} (L₁ L₂ L₃ : Fin (m + 2)) (hL₁₂ : L₁ < L₂) (h₃₁ : L₃ ≠ L₁)
    (h₃₂ : L₃ ≠ L₂) : Fin m :=
  opIIRelativeRank (branchParentWire L₁ L₂ hL₁₂) (opIIRelativeRank L₂ L₃ h₃₂.symm)
    (branchParentWire_ne_opIIRelativeRank hL₁₂ h₃₁ h₃₂)

/-- Defining formula for `RtcnCoords.localReticOffset`. -/
theorem localReticOffset_def {m : ℕ} (L₁ L₂ L₃ : Fin (m + 2)) (hL₁₂ : L₁ < L₂)
    (h₃₁ : L₃ ≠ L₁) (h₃₂ : L₃ ≠ L₂) :
    localReticOffset L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂ =
      opIIRelativeRank (branchParentWire L₁ L₂ hL₁₂) (opIIRelativeRank L₂ L₃ h₃₂.symm)
        (branchParentWire_ne_opIIRelativeRank hL₁₂ h₃₁ h₃₂) := rfl

@[simp, grind =]
theorem succAbove_localReticOffset {m : ℕ} (L₁ L₂ L₃ : Fin (m + 2)) (hL₁₂ : L₁ < L₂)
    (h₃₁ : L₃ ≠ L₁) (h₃₂ : L₃ ≠ L₂) :
    (branchParentWire L₁ L₂ hL₁₂).succAbove (localReticOffset L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) =
      opIIRelativeRank L₂ L₃ h₃₂.symm :=
  succAbove_opIIRelativeRank _ _ _

/-- One-based evaluation of the recorded offset `b₁ = (localReticOffset …).val + 1`: equal to the
1-based label `l₂'.val + 1` when `l₂' < l₁'`, and to `(l₂'.val + 1) - 1` otherwise. -/
theorem val_localReticOffset_add_one {m : ℕ} (L₁ L₂ L₃ : Fin (m + 2)) (hL₁₂ : L₁ < L₂)
    (h₃₁ : L₃ ≠ L₁) (h₃₂ : L₃ ≠ L₂) :
    (localReticOffset L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂).val + 1 =
      if opIIRelativeRank L₂ L₃ h₃₂.symm < branchParentWire L₁ L₂ hL₁₂ then
        (opIIRelativeRank L₂ L₃ h₃₂.symm).val + 1
      else
        (opIIRelativeRank L₂ L₃ h₃₂.symm).val := by
  rw [localReticOffset_def]
  split_ifs with hlt
  · rw [val_opIIRelativeRank_of_lt hlt]
  · exact val_opIIRelativeRank_add_one_of_gt
      (lt_of_le_of_ne (not_lt.mp hlt) (branchParentWire_ne_opIIRelativeRank hL₁₂ h₃₁ h₃₂))

/-- Inverse 1-based offset recovery formula: given the parent label `l₁' = branchParentWire L₁ L₂`
and `b_idx : Fin m` (`bᵢ = b_idx.val + 1`), the selected upper lineage `l₂' = l₁'.succAbove b_idx`
has 1-based label `bᵢ + 1` if `bᵢ ≥ l₁'.val + 1` and `bᵢ` otherwise. -/
theorem val_succAbove_branchParentWire_add_one {m : ℕ} (L₁ L₂ : Fin (m + 2)) (hL₁₂ : L₁ < L₂)
    (b_idx : Fin m) :
    ((branchParentWire L₁ L₂ hL₁₂).succAbove b_idx).val + 1 =
      (b_idx.val + 1) +
        (if (branchParentWire L₁ L₂ hL₁₂).val + 1 ≤ b_idx.val + 1 then 1 else 0) := by
  by_cases hle : (branchParentWire L₁ L₂ hL₁₂).val + 1 ≤ b_idx.val + 1
  · have hcast : branchParentWire L₁ L₂ hL₁₂ ≤ b_idx.castSucc := by
      change (branchParentWire L₁ L₂ hL₁₂).val ≤ b_idx.val; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hcast]
    simp only [hle, ↓reduceIte]; rfl
  · have hlt : b_idx.castSucc < branchParentWire L₁ L₂ hL₁₂ := by
      change b_idx.val < (branchParentWire L₁ L₂ hL₁₂).val; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
    simp only [hle, ↓reduceIte, add_zero]

/-- Exact single-event equivalence between a bottom reticulation event paired with an upper network
on `m + 1` lineages and a bottom branching event paired with a relabeled upper network on `m + 1`
lineages and a recorded offset index `b_idx : Fin m`. -/
def localReticToBranchEquiv (m : ℕ) :
    {ev : RtcnBottomEvent (m + 2) // ev.isReticulation} × RtcnCoords (m + 1) ≃
      {ev : RtcnBottomEvent (m + 2) // ev.isBranching} ×
        RtcnCoords (m + 1) × Fin m where
  toFun
    | (⟨.branching .., h⟩, _) => absurd h (by simp)
    | (⟨.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂, _⟩, upper) =>
      (⟨.branching L₁ L₂ hL₁₂, rfl⟩,
       upper.relabelLeaves (reticToBranchPerm L₂ L₃),
       localReticOffset L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂)
  invFun
    | (⟨.reticulation .., h⟩, _, _) => absurd h (by simp)
    | (⟨.branching L₁ L₂ hL₁₂, _⟩, upper', b_idx) =>
      let l₁' := branchParentWire L₁ L₂ hL₁₂
      let l₂' := l₁'.succAbove b_idx
      let L₃ := L₂.succAbove l₂'
      have h₃₁ : L₃ ≠ L₁ := by
        intro hEq
        apply l₁'.succAbove_ne b_idx
        apply Fin.succAbove_right_injective (p := L₂)
        exact hEq.trans (succAbove_branchParentWire L₁ L₂ hL₁₂).symm
      (⟨.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ (L₂.succAbove_ne l₂'), rfl⟩,
       upper'.relabelLeaves (reticToBranchPerm L₂ L₃)⁻¹)
  left_inv
    | (⟨.branching .., h⟩, _) => absurd h (by simp)
    | (⟨.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂, _⟩, upper) => by
      have hL₃ :
          L₂.succAbove
              ((branchParentWire L₁ L₂ hL₁₂).succAbove
                (localReticOffset L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂)) = L₃ := by
        rw [succAbove_localReticOffset, succAbove_opIIRelativeRank]
      refine Prod.ext (Subtype.ext ?_) ?_
      · dsimp only
        congr 1
      · dsimp only
        rw [hL₃, ← relabelLeaves_mul, inv_mul_cancel, relabelLeaves_one]
  right_inv
    | (⟨.reticulation .., h⟩, _, _) => absurd h (by simp)
    | (⟨.branching L₁ L₂ hL₁₂, _⟩, upper', b_idx) => by
      let l₁' := branchParentWire L₁ L₂ hL₁₂
      let l₂' := l₁'.succAbove b_idx
      let L₃ := L₂.succAbove l₂'
      have hl₂' : opIIRelativeRank L₂ L₃ (L₂.succAbove_ne l₂').symm = l₂' :=
        opIIRelativeRank_succAbove L₂ l₂'
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only
        rw [← relabelLeaves_mul, mul_inv_cancel, relabelLeaves_one]
      · dsimp only
        rw [localReticOffset_def]
        apply Fin.succAbove_right_injective (p := l₁')
        rw [succAbove_opIIRelativeRank, hl₂']

@[simp, grind =]
theorem localReticToBranchEquiv_apply {m : ℕ} (L₁ L₂ L₃ : Fin (m + 2)) (hL₁₂ : L₁ < L₂)
    (h₃₁ : L₃ ≠ L₁) (h₃₂ : L₃ ≠ L₂) (upper : RtcnCoords (m + 1)) :
    localReticToBranchEquiv m (⟨.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂, rfl⟩, upper) =
      (⟨.branching L₁ L₂ hL₁₂, rfl⟩,
       upper.relabelLeaves (reticToBranchPerm L₂ L₃),
       localReticOffset L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) := rfl

@[simp, grind =]
theorem snd_localReticToBranchEquiv_symm_apply {m : ℕ} (L₁ L₂ : Fin (m + 2)) (hL₁₂ : L₁ < L₂)
    (upper' : RtcnCoords (m + 1)) (b_idx : Fin m) :
    ((localReticToBranchEquiv m).symm (⟨.branching L₁ L₂ hL₁₂, rfl⟩, upper', b_idx)).2 =
      upper'.relabelLeaves
        (reticToBranchPerm L₂
          (L₂.succAbove ((branchParentWire L₁ L₂ hL₁₂).succAbove b_idx)))⁻¹ := rfl

/-- Applying `localReticToBranchEquiv` at the bottom step decreases `numReticulations` by `1`. -/
theorem numReticulations_step_localReticToBranchEquiv {m : ℕ}
    (p : {ev : RtcnBottomEvent (m + 2) // ev.isReticulation} × RtcnCoords (m + 1)) :
    (step (localReticToBranchEquiv m p).1.1
        (localReticToBranchEquiv m p).2.1).numReticulations + 1 =
      (step p.1.1 p.2).numReticulations := by
  rcases p with ⟨⟨ev, hev⟩, upper⟩
  cases ev with
  | branching => exact absurd hev (by simp)
  | reticulation => simp [Nat.add_comm]

/-- Applying `localReticToBranchEquiv` at the bottom step increases `numBranchingEvents` by `1`. -/
theorem numBranchingEvents_step_localReticToBranchEquiv {m : ℕ}
    (p : {ev : RtcnBottomEvent (m + 2) // ev.isReticulation} × RtcnCoords (m + 1)) :
    (step (localReticToBranchEquiv m p).1.1
        (localReticToBranchEquiv m p).2.1).numBranchingEvents =
      1 + (step p.1.1 p.2).numBranchingEvents := by
  rcases p with ⟨⟨ev, hev⟩, upper⟩
  cases ev with
  | branching => exact absurd hev (by simp)
  | reticulation => simp

/-- Applying `localReticToBranchEquiv` turns the bottom-most profile entry (`0`) into `0`. -/
theorem profile_step_zero_localReticToBranchEquiv {m : ℕ}
    (p : {ev : RtcnBottomEvent (m + 2) // ev.isReticulation} × RtcnCoords (m + 1)) :
    (step (localReticToBranchEquiv m p).1.1
        (localReticToBranchEquiv m p).2.1).profile (0 : Fin (m + 1)) = 0 := by
  rcases p with ⟨⟨ev, hev⟩, upper⟩
  cases ev with
  | branching => exact absurd hev (by simp)
  | reticulation => rfl

/-- Applying `localReticToBranchEquiv` preserves all upper profile entries (`j.succ`). -/
theorem profile_step_succ_localReticToBranchEquiv {m : ℕ}
    (p : {ev : RtcnBottomEvent (m + 2) // ev.isReticulation} × RtcnCoords (m + 1))
    (j : Fin m) :
    (step (localReticToBranchEquiv m p).1.1
        (localReticToBranchEquiv m p).2.1).profile j.succ =
      (step p.1.1 p.2).profile j.succ := by
  rcases p with ⟨⟨ev, hev⟩, upper⟩
  cases ev with
  | branching => exact absurd hev (by simp)
  | reticulation => simp

/-! ### 3. Multi-Step Decomposition Between `RtcnCoords` and `ReticOffsetSeq` -/

/-- Any ranked tree-child network with `numReticulations = 0` has identically zero event profile. -/
theorem profile_eq_zero_of_numReticulations_eq_zero {ℓ : ℕ} {N : RtcnCoords ℓ}
    (hN : N.numReticulations = 0) (j : Fin (ℓ - 1)) :
    N.profile j = 0 := by
  have hsum : ∑ i : Fin (ℓ - 1), (N.profile i).val = 0 :=
    N.sum_profile_eq_numReticulations.trans hN
  exact Fin.ext (Finset.sum_eq_zero_iff.1 hsum j (Finset.mem_univ j))

/-- Replace the lowest (first from bottom) reticulation event of `N` (`0 < N.numReticulations`) by
a branching event via `localReticToBranchEquiv`, returning `(N', a₁, b₁)` where `a₁` is the
1-based event position from the bottom and `b₁` is the 1-based offset parameter. -/
def replaceLowestRetic : {ℓ : ℕ} → (N : RtcnCoords ℓ) →
    0 < N.numReticulations → RtcnCoords ℓ × ℕ × ℕ
  | _, .single, hN => absurd hN (by simp)
  | m + 2, .step (.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) upper, _ =>
    let out := localReticToBranchEquiv m (⟨.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂, rfl⟩, upper)
    (.step out.1.1 out.2.1, 1, out.2.2.val + 1)
  | _, .step (.branching x y hxy) upper, hN =>
    let sub := replaceLowestRetic upper (by simpa using hN)
    (.step (.branching x y hxy) sub.1, sub.2.1 + 1, sub.2.2)

private lemma replaceLowestRetic_congr {ℓ : ℕ} {N₁ N₂ : RtcnCoords ℓ} (h : N₁ = N₂)
    (h₁ : 0 < N₁.numReticulations) (h₂ : 0 < N₂.numReticulations) :
    replaceLowestRetic N₁ h₁ = replaceLowestRetic N₂ h₂ := by subst h; rfl

private lemma replaceLowestRetic_step_reticulation {m : ℕ} (L₁ L₂ L₃ : Fin (m + 2))
    (hL₁₂ : L₁ < L₂) (h₃₁ : L₃ ≠ L₁) (h₃₂ : L₃ ≠ L₂) (upper : RtcnCoords (m + 1))
    (hN : 0 < (step (.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) upper).numReticulations) :
    replaceLowestRetic (.step (.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) upper) hN =
      (let out := localReticToBranchEquiv m (⟨.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂, rfl⟩, upper)
       (.step out.1.1 out.2.1, 1, out.2.2.val + 1)) := rfl

private lemma replaceLowestRetic_step_branching {m : ℕ} (x y : Fin (m + 2)) (hxy : x < y)
    (upper : RtcnCoords (m + 1))
    (hN : 0 < (step (.branching x y hxy) upper).numReticulations)
    (hupper : 0 < upper.numReticulations) :
    replaceLowestRetic (.step (.branching x y hxy) upper) hN =
      (let sub := replaceLowestRetic upper hupper
       (.step (.branching x y hxy) sub.1, sub.2.1 + 1, sub.2.2)) := rfl

/-- Inverse single-reticulation insertion: given `N'` whose bottom-most `a` events are all
branching events (`∀ j, j.val < a → N'.profile j = 0`) and `1 ≤ a`, `1 ≤ b`, `a + b ≤ ℓ - 1`,
replace branching event `a` from the bottom by a reticulation event with offset `b`. -/
def insertReticAt : {ℓ : ℕ} → (N' : RtcnCoords ℓ) → (a b : ℕ) →
    (1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ ℓ - 1) →
    (∀ j : Fin (ℓ - 1), j.val < a → N'.profile j = 0) → RtcnCoords ℓ
  | _, .single, _, _, hab, _ => absurd hab (by omega)
  | m + 2, .step (.reticulation ..) _, _, _, hab, hno =>
    absurd (hno (0 : Fin (m + 1)) (by simp; omega)) (by simp)
  | m + 2, .step (.branching L₁ L₂ hL₁₂) upper, a, b, hab, hno =>
    if ha1 : a = 1 then
      let inv := (localReticToBranchEquiv m).symm
        (⟨.branching L₁ L₂ hL₁₂, rfl⟩, upper, ⟨b - 1, by omega⟩)
      .step inv.1.1 inv.2
    else
      have hab' : 1 ≤ a - 1 ∧ 1 ≤ b ∧ (a - 1) + b ≤ (m + 1) - 1 := by omega
      have hno' : ∀ j : Fin m, j.val < a - 1 → upper.profile j = 0 := fun j hj ↦ by
        simpa using hno j.succ (by simp; omega)
      .step (.branching L₁ L₂ hL₁₂) (insertReticAt upper (a - 1) b hab' hno')

private lemma insertReticAt_congr {ℓ : ℕ} {N₁ N₂ : RtcnCoords ℓ} (hN : N₁ = N₂)
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hab₁ : 1 ≤ a₁ ∧ 1 ≤ b₁ ∧ a₁ + b₁ ≤ ℓ - 1) (hab₂ : 1 ≤ a₂ ∧ 1 ≤ b₂ ∧ a₂ + b₂ ≤ ℓ - 1)
    (hno₁ : ∀ j : Fin (ℓ - 1), j.val < a₁ → N₁.profile j = 0)
    (hno₂ : ∀ j : Fin (ℓ - 1), j.val < a₂ → N₂.profile j = 0) :
    insertReticAt N₁ a₁ b₁ hab₁ hno₁ = insertReticAt N₂ a₂ b₂ hab₂ hno₂ := by
  subst hN ha hb; rfl

private lemma insertReticAt_step_one {m : ℕ} (L₁ L₂ : Fin (m + 2)) (hL₁₂ : L₁ < L₂)
    (upper : RtcnCoords (m + 1)) (b : ℕ)
    (hab : 1 ≤ 1 ∧ 1 ≤ b ∧ 1 + b ≤ (m + 2) - 1)
    (hno : ∀ j : Fin ((m + 2) - 1), j.val < 1 →
      (step (.branching L₁ L₂ hL₁₂) upper).profile j = 0) :
    insertReticAt (.step (.branching L₁ L₂ hL₁₂) upper) 1 b hab hno =
      (let inv := (localReticToBranchEquiv m).symm
        (⟨.branching L₁ L₂ hL₁₂, rfl⟩, upper, ⟨b - 1, by omega⟩)
       .step inv.1.1 inv.2) := rfl

private lemma insertReticAt_step_of_ne_one {m : ℕ} (L₁ L₂ : Fin (m + 2)) (hL₁₂ : L₁ < L₂)
    (upper : RtcnCoords (m + 1)) {a b : ℕ} (ha : a ≠ 1)
    (hab : 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ (m + 2) - 1)
    (hno : ∀ j : Fin ((m + 2) - 1), j.val < a →
      (step (.branching L₁ L₂ hL₁₂) upper).profile j = 0)
    (hab' : 1 ≤ a - 1 ∧ 1 ≤ b ∧ (a - 1) + b ≤ (m + 1) - 1)
    (hno' : ∀ j : Fin m, j.val < a - 1 → upper.profile j = 0) :
    insertReticAt (.step (.branching L₁ L₂ hL₁₂) upper) a b hab hno =
      .step (.branching L₁ L₂ hL₁₂) (insertReticAt upper (a - 1) b hab' hno') := by
  dsimp only [insertReticAt]; simp only [ha, ↓reduceDIte]

private lemma replaceLowestRetic_spec :
    ∀ {ℓ : ℕ} (N : RtcnCoords ℓ) (hN : 0 < N.numReticulations),
      (1 ≤ (replaceLowestRetic N hN).2.1 ∧
        1 ≤ (replaceLowestRetic N hN).2.2 ∧
        (replaceLowestRetic N hN).2.1 + (replaceLowestRetic N hN).2.2 ≤ ℓ - 1) ∧
        (replaceLowestRetic N hN).1.numReticulations + 1 = N.numReticulations ∧
        (∀ hidx : (replaceLowestRetic N hN).2.1 - 1 < ℓ - 1,
          N.profile ⟨(replaceLowestRetic N hN).2.1 - 1, hidx⟩ = 1 ∧
            (replaceLowestRetic N hN).1.profile ⟨(replaceLowestRetic N hN).2.1 - 1, hidx⟩ = 0) ∧
        (∀ j : Fin (ℓ - 1), j.val < (replaceLowestRetic N hN).2.1 - 1 → N.profile j = 0) ∧
        (∀ j : Fin (ℓ - 1), j.val ≠ (replaceLowestRetic N hN).2.1 - 1 →
          (replaceLowestRetic N hN).1.profile j = N.profile j)
  | _, .single, hN => absurd hN (by simp)
  | m + 2, .step (.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) upper, hN => by
    rw [replaceLowestRetic_step_reticulation]; simp only [localReticToBranchEquiv_apply]
    refine ⟨⟨le_rfl, by omega, by
      have := (localReticOffset L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂).isLt; omega⟩, ?_, ?_, ?_, ?_⟩
    · simp [Nat.add_comm]
    · intro hidx
      have hzero : (⟨1 - 1, hidx⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [hzero]; simp
    · intro _ hj; omega
    · intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · exact absurd rfl hj
      · simp
  | m + 2, .step (.branching x y hxy) upper, hN => by
    have hN' : 0 < upper.numReticulations := by simpa using hN
    rw [replaceLowestRetic_step_branching x y hxy upper hN hN']
    obtain ⟨hb_sub, hnum_sub, hat_sub, hlt_sub, hne_sub⟩ := replaceLowestRetic_spec upper hN'
    dsimp only
    refine ⟨⟨by omega, hb_sub.2.1, by omega⟩, by simpa using hnum_sub, ?_, ?_, ?_⟩
    · intro hidx
      have hidx' : (replaceLowestRetic upper hN').2.1 - 1 < m := by omega
      have hsucc : (⟨((replaceLowestRetic upper hN').2.1 + 1) - 1, hidx⟩ : Fin (m + 1)) =
          (⟨(replaceLowestRetic upper hN').2.1 - 1, hidx'⟩ : Fin m).succ :=
        Fin.ext (by dsimp; omega)
      rw [hsucc, profile_step_succ, profile_step_succ]
      exact hat_sub hidx'
    · intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · rfl
      · simpa using hlt_sub i (by simp at hj; omega)
    · intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · rfl
      · exact hne_sub i (by simp at hj; omega)

private lemma profile_lt_of_replaceLowestRetic {ℓ : ℕ} (N : RtcnCoords ℓ)
    (hN : 0 < N.numReticulations) (j : Fin (ℓ - 1))
    (hj : j.val < (replaceLowestRetic N hN).2.1) :
    (replaceLowestRetic N hN).1.profile j = 0 := by
  obtain ⟨_, _, hat, hlt, hne⟩ := replaceLowestRetic_spec N hN
  by_cases heq : j.val = (replaceLowestRetic N hN).2.1 - 1
  · have hidx : (replaceLowestRetic N hN).2.1 - 1 < ℓ - 1 := heq ▸ j.isLt
    rw [(Fin.ext heq : j = ⟨(replaceLowestRetic N hN).2.1 - 1, hidx⟩)]
    exact (hat hidx).2
  · rw [hne j heq]; exact hlt j (by omega)

private lemma insertReticAt_spec :
    ∀ {ℓ : ℕ} (N' : RtcnCoords ℓ) (a b : ℕ)
      (hab : 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ ℓ - 1)
      (hno : ∀ j : Fin (ℓ - 1), j.val < a → N'.profile j = 0),
      (insertReticAt N' a b hab hno).numReticulations = N'.numReticulations + 1 ∧
        (∀ j : Fin (ℓ - 1), j.val ≠ a - 1 →
          (insertReticAt N' a b hab hno).profile j = N'.profile j)
  | _, .single, _, _, hab, _ => absurd hab (by omega)
  | m + 2, .step (.reticulation ..) _, _, _, hab, hno =>
    absurd (hno (0 : Fin (m + 1)) (by simp; omega)) (by simp)
  | m + 2, .step (.branching L₁ L₂ hL₁₂) upper, a, b, hab, hno => by
    by_cases ha1 : a = 1
    · subst ha1
      rw [insertReticAt_step_one]
      let inv := (localReticToBranchEquiv m).symm
        (⟨.branching L₁ L₂ hL₁₂, rfl⟩, upper, ⟨b - 1, by omega⟩)
      have hret : inv.1.1.isReticulation = true := inv.1.2
      have hinv_u : inv.2 = upper.relabelLeaves
          (reticToBranchPerm L₂
            (L₂.succAbove ((branchParentWire L₁ L₂ hL₁₂).succAbove ⟨b - 1, by omega⟩)))⁻¹ := rfl
      refine ⟨by simp [inv, hret, hinv_u, Nat.add_comm], fun j hj ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · exact absurd rfl hj
      · simp [inv, hinv_u]
    · have hab' : 1 ≤ a - 1 ∧ 1 ≤ b ∧ (a - 1) + b ≤ (m + 1) - 1 := by omega
      have hno' : ∀ j : Fin m, j.val < a - 1 → upper.profile j = 0 := fun j hj ↦ by
        simpa using hno j.succ (by simp; omega)
      rw [insertReticAt_step_of_ne_one L₁ L₂ hL₁₂ upper ha1 hab hno hab' hno']
      obtain ⟨hnum_sub, hne_sub⟩ := insertReticAt_spec upper (a - 1) b hab' hno'
      refine ⟨by simpa using hnum_sub, fun j hj ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · rfl
      · exact hne_sub i (by simp at hj; omega)

private lemma insertReticAt_replaceLowestRetic :
    ∀ {ℓ : ℕ} (N : RtcnCoords ℓ) (hN : 0 < N.numReticulations)
      (hab : 1 ≤ (replaceLowestRetic N hN).2.1 ∧
        1 ≤ (replaceLowestRetic N hN).2.2 ∧
        (replaceLowestRetic N hN).2.1 + (replaceLowestRetic N hN).2.2 ≤ ℓ - 1)
      (hno : ∀ j : Fin (ℓ - 1), j.val < (replaceLowestRetic N hN).2.1 →
        (replaceLowestRetic N hN).1.profile j = 0),
      insertReticAt (replaceLowestRetic N hN).1
        (replaceLowestRetic N hN).2.1 (replaceLowestRetic N hN).2.2 hab hno = N
  | _, .single, hN, _, _ => absurd hN (by simp)
  | m + 2, .step (.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) upper, hN, hab, hno => by
    let b_idx := localReticOffset L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂
    have h1 : (replaceLowestRetic (.step (.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) upper) hN).1 =
        .step (.branching L₁ L₂ hL₁₂) (upper.relabelLeaves (reticToBranchPerm L₂ L₃)) := rfl
    have h21 :
        (replaceLowestRetic (.step (.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) upper) hN).2.1 = 1 := rfl
    have h22 : (replaceLowestRetic (.step (.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂) upper) hN).2.2 =
        b_idx.val + 1 := rfl
    have hab1 : 1 ≤ 1 ∧ 1 ≤ b_idx.val + 1 ∧ 1 + (b_idx.val + 1) ≤ (m + 2) - 1 := by
      have := b_idx.isLt; omega
    have hno1 : ∀ j : Fin ((m + 2) - 1), j.val < 1 →
        (step (.branching L₁ L₂ hL₁₂) (upper.relabelLeaves (reticToBranchPerm L₂ L₃))).profile j =
          0 := fun j hj ↦ by
      have hj0 : j = (0 : Fin (m + 1)) := Fin.ext (by dsimp; omega)
      rw [hj0]; rfl
    rw [insertReticAt_congr h1 h21 h22 hab hab1 hno hno1, insertReticAt_step_one]
    dsimp only
    have hb_eq : (⟨b_idx.val + 1 - 1, by have := b_idx.isLt; omega⟩ : Fin m) = b_idx :=
      Fin.ext (Nat.add_sub_cancel b_idx.val 1)
    rw [hb_eq]
    exact congrArg (fun p ↦ step p.1.1 p.2)
      ((localReticToBranchEquiv m).symm_apply_apply
        (⟨.reticulation L₁ L₂ L₃ hL₁₂ h₃₁ h₃₂, rfl⟩, upper))
  | m + 2, .step (.branching x y hxy) upper, hN, hab, hno => by
    have hN' : 0 < upper.numReticulations := by simpa using hN
    let sub := replaceLowestRetic upper hN'
    have hspec' := replaceLowestRetic_spec upper hN'
    have h1 : (replaceLowestRetic (.step (.branching x y hxy) upper) hN).1 =
        .step (.branching x y hxy) sub.1 := rfl
    have h21 : (replaceLowestRetic (.step (.branching x y hxy) upper) hN).2.1 = sub.2.1 + 1 := rfl
    have h22 : (replaceLowestRetic (.step (.branching x y hxy) upper) hN).2.2 = sub.2.2 := rfl
    have ha_ne : sub.2.1 + 1 ≠ 1 := by have := hspec'.1.1; dsimp only [sub]; omega
    have hab_top : 1 ≤ sub.2.1 + 1 ∧ 1 ≤ sub.2.2 ∧ (sub.2.1 + 1) + sub.2.2 ≤ (m + 2) - 1 := by
      have := hspec'.1; dsimp only [sub]; omega
    have hno_top : ∀ j : Fin ((m + 2) - 1), j.val < sub.2.1 + 1 →
        (step (.branching x y hxy) sub.1).profile j = 0 := hno
    have hab_sub : 1 ≤ sub.2.1 + 1 - 1 ∧ 1 ≤ sub.2.2 ∧
        (sub.2.1 + 1 - 1) + sub.2.2 ≤ (m + 1) - 1 := by
      have := hspec'.1; dsimp only [sub]; omega
    have hno_sub : ∀ j : Fin m, j.val < sub.2.1 + 1 - 1 → sub.1.profile j = 0 := fun j hj ↦
      profile_lt_of_replaceLowestRetic upper hN' j (by dsimp only [sub] at hj; omega)
    rw [insertReticAt_congr h1 h21 h22 hab hab_top hno hno_top,
      insertReticAt_step_of_ne_one x y hxy sub.1 ha_ne hab_top hno_top hab_sub hno_sub]
    congr 1
    rw [insertReticAt_congr rfl (Nat.add_sub_cancel sub.2.1 1) rfl hab_sub hspec'.1
      hno_sub (profile_lt_of_replaceLowestRetic upper hN')]
    exact insertReticAt_replaceLowestRetic upper hN' hspec'.1
      (profile_lt_of_replaceLowestRetic upper hN')

private lemma replaceLowestRetic_insertReticAt :
    ∀ {ℓ : ℕ} (N' : RtcnCoords ℓ) (a b : ℕ)
      (hab : 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ ℓ - 1)
      (hno : ∀ j : Fin (ℓ - 1), j.val < a → N'.profile j = 0)
      (hpos : 0 < (insertReticAt N' a b hab hno).numReticulations),
      replaceLowestRetic (insertReticAt N' a b hab hno) hpos = (N', a, b)
  | _, .single, _, _, hab, _, _ => absurd hab (by omega)
  | m + 2, .step (.reticulation ..) _, _, _, hab, hno, _ =>
    absurd (hno (0 : Fin (m + 1)) (by simp; omega)) (by simp)
  | m + 2, .step (.branching L₁ L₂ hL₁₂) upper, a, b, hab, hno, hpos => by
    by_cases ha1 : a = 1
    · subst ha1
      let y : {ev : RtcnBottomEvent (m + 2) // ev.isBranching} ×
          RtcnCoords (m + 1) × Fin m :=
        (⟨.branching L₁ L₂ hL₁₂, rfl⟩, upper, ⟨b - 1, by omega⟩)
      let inv := (localReticToBranchEquiv m).symm y
      have hright : localReticToBranchEquiv m inv = y :=
        (localReticToBranchEquiv m).apply_symm_apply y
      have hins : insertReticAt (.step (.branching L₁ L₂ hL₁₂) upper) 1 b hab hno =
          .step inv.1.1 inv.2 :=
        insertReticAt_step_one L₁ L₂ hL₁₂ upper b hab hno
      have hpos_inv : 0 < (step inv.1.1 inv.2).numReticulations := hins ▸ hpos
      rw [replaceLowestRetic_congr hins hpos hpos_inv]
      revert hpos_inv
      rcases h_inv : inv with ⟨⟨ev_r, hev_r⟩, upper_r⟩
      rw [h_inv] at hright
      intro hpos_inv
      cases ev_r with
      | branching => exact absurd hev_r (by simp)
      | reticulation A B C hAB hCA hCB =>
        rw [replaceLowestRetic_step_reticulation]
        have hev_eq : (⟨.reticulation A B C hAB hCA hCB, rfl⟩ :
            {ev : RtcnBottomEvent (m + 2) // ev.isReticulation}) =
            ⟨.reticulation A B C hAB hCA hCB, hev_r⟩ := rfl
        dsimp only
        rw [hev_eq, hright]
        dsimp only [y]
        have hb : (b - 1) + 1 = b := by omega
        rw [hb]
    · have hab' : 1 ≤ a - 1 ∧ 1 ≤ b ∧ (a - 1) + b ≤ (m + 1) - 1 := by omega
      have hno' : ∀ j : Fin m, j.val < a - 1 → upper.profile j = 0 := fun j hj ↦ by
        simpa using hno j.succ (by simp; omega)
      have hins := insertReticAt_step_of_ne_one L₁ L₂ hL₁₂ upper ha1 hab hno hab' hno'
      have hpos' : 0 < (insertReticAt upper (a - 1) b hab' hno').numReticulations := by
        rw [hins, numReticulations_step_branching] at hpos; exact hpos
      have hpos_step : 0 <
          (step (.branching L₁ L₂ hL₁₂)
            (insertReticAt upper (a - 1) b hab' hno')).numReticulations := hins ▸ hpos
      rw [replaceLowestRetic_congr hins hpos hpos_step,
        replaceLowestRetic_step_branching L₁ L₂ hL₁₂ _ hpos_step hpos',
        replaceLowestRetic_insertReticAt upper (a - 1) b hab' hno' hpos']
      dsimp only
      have ha_add : (a - 1) + 1 = a := by omega
      rw [ha_add]

/-- Recursive forward decomposition sending a ranked tree-child network `N` with `k` reticulations
to `(T, r)` together with the lower-bound witness relating `N.profile` to `r.a`. -/
def toTreeOffsetWithBound {ℓ : ℕ} :
    (k : ℕ) → (N : RtcnCoords ℓ) → N.numReticulations = k →
      RtcnBinaryTreeCoords ℓ ×
        {r : ReticOffsetSeq (ℓ - 1) k //
          ∀ m : ℕ, (∀ j : Fin (ℓ - 1), j.val < m → N.profile j = 0) →
            ∀ i : Fin k, m < r.a i}
  | 0, N, h0 => (⟨N, h0⟩, ⟨default, fun _ _ i ↦ i.elim0⟩)
  | k + 1, N, hk1 =>
    have hpos : 0 < N.numReticulations := by omega
    have hk' : (replaceLowestRetic N hpos).1.numReticulations = k := by
      have hnum := (replaceLowestRetic_spec N hpos).2.1; omega
    let recOut := toTreeOffsetWithBound k (replaceLowestRetic N hpos).1 hk'
    have hb0 : 1 ≤ (replaceLowestRetic N hpos).2.1 ∧
        1 ≤ (replaceLowestRetic N hpos).2.2 ∧
        (replaceLowestRetic N hpos).2.1 + (replaceLowestRetic N hpos).2.2 ≤ ℓ - 1 := by
      exact (replaceLowestRetic_spec N hpos).1
    have ha0_lt : ∀ i : Fin k, (replaceLowestRetic N hpos).2.1 < recOut.2.1.a i := by
      exact recOut.2.2 (replaceLowestRetic N hpos).2.1 (profile_lt_of_replaceLowestRetic N hpos)
    let r := recOut.2.1.cons
      (replaceLowestRetic N hpos).2.1 (replaceLowestRetic N hpos).2.2 hb0 ha0_lt
    (recOut.1, ⟨r, by
      intro m hno_m
      have hm_lt_a : m < (replaceLowestRetic N hpos).2.1 := by
        by_contra hle
        have hspec := replaceLowestRetic_spec N hpos
        have hb := hspec.1
        have hidx : (replaceLowestRetic N hpos).2.1 - 1 < ℓ - 1 := by omega
        have h0 : N.profile ⟨(replaceLowestRetic N hpos).2.1 - 1, hidx⟩ = 0 :=
          hno_m ⟨(replaceLowestRetic N hpos).2.1 - 1, hidx⟩ (by dsimp; omega)
        have h1 : N.profile ⟨(replaceLowestRetic N hpos).2.1 - 1, hidx⟩ = 1 :=
          (hspec.2.2.1 hidx).1
        exact absurd (h0.symm.trans h1) (by decide)
      exact Fin.cases hm_lt_a fun i ↦ hm_lt_a.trans (ha0_lt i)⟩)

/-- Recursive inverse reconstruction sending `(T, r)` to a ranked tree-child network `N` with `k`
reticulations by inserting `(r.a i, r.b i)` in reverse order `i = k - 1, …, 0`. -/
def ofTreeOffsetWithBound {ℓ : ℕ} :
    (k : ℕ) → RtcnBinaryTreeCoords ℓ → (r : ReticOffsetSeq (ℓ - 1) k) →
      {N : RtcnCoords ℓ //
        N.numReticulations = k ∧
          ∀ m : ℕ, (∀ i : Fin k, m < r.a i) →
            ∀ j : Fin (ℓ - 1), j.val < m → N.profile j = 0}
  | 0, T, _ =>
    ⟨T.1, T.2, fun _ _ j _ ↦ profile_eq_zero_of_numReticulations_eq_zero T.2 j⟩
  | k + 1, T, r =>
    have ha0_lt : ∀ i : Fin k, r.a 0 < r.tail.a i := fun i ↦ r.strictMono_a (Fin.succ_pos i)
    let recIn := ofTreeOffsetWithBound k T r.tail
    have hno_a0 : ∀ j : Fin (ℓ - 1), j.val < r.a 0 → recIn.1.profile j = 0 :=
      recIn.2.2 (r.a 0) ha0_lt
    let N := insertReticAt recIn.1 (r.a 0) (r.b 0) (r.bounds 0) hno_a0
    ⟨N, by
      have hispec := insertReticAt_spec recIn.1 (r.a 0) (r.b 0) (r.bounds 0) hno_a0
      refine ⟨hispec.1.trans (congrArg (· + 1) recIn.2.1), fun m hm_lt j hj ↦ ?_⟩
      have hm0 : m < r.a 0 := hm_lt 0
      rw [hispec.2 j (by omega)]
      exact hno_a0 j (by omega)⟩

private lemma toTreeOffsetWithBound_congr {ℓ k : ℕ} {N₁ N₂ : RtcnCoords ℓ}
    (hN : N₁ = N₂) (hk₁ : N₁.numReticulations = k) (hk₂ : N₂.numReticulations = k) :
    (toTreeOffsetWithBound k N₁ hk₁).1 = (toTreeOffsetWithBound k N₂ hk₂).1 ∧
      (toTreeOffsetWithBound k N₁ hk₁).2.1 = (toTreeOffsetWithBound k N₂ hk₂).2.1 := by
  subst hN; exact ⟨rfl, rfl⟩

private lemma ofTreeOffsetWithBound_toTreeOffsetWithBound {ℓ : ℕ} :
    ∀ (k : ℕ) (N : RtcnCoords ℓ) (hk : N.numReticulations = k),
      (ofTreeOffsetWithBound k (toTreeOffsetWithBound k N hk).1
        (toTreeOffsetWithBound k N hk).2.1).1 = N
  | 0, _, _ => by dsimp [toTreeOffsetWithBound, ofTreeOffsetWithBound]
  | k + 1, N, hk1 => by
    dsimp only [toTreeOffsetWithBound, ofTreeOffsetWithBound]
    have hpos : 0 < N.numReticulations := by omega
    have hspec := replaceLowestRetic_spec N hpos
    have hk' : (replaceLowestRetic N hpos).1.numReticulations = k := by
      have := hspec.2.1; omega
    let recOut := toTreeOffsetWithBound k (replaceLowestRetic N hpos).1 hk'
    have ha0_lt : ∀ i : Fin k, (replaceLowestRetic N hpos).2.1 < recOut.2.1.a i :=
      recOut.2.2 (replaceLowestRetic N hpos).2.1 (profile_lt_of_replaceLowestRetic N hpos)
    let r := recOut.2.1.cons
      (replaceLowestRetic N hpos).2.1 (replaceLowestRetic N hpos).2.2 hspec.1 ha0_lt
    have htail : r.tail = recOut.2.1 := ReticOffsetSeq.cons_tail _ _ _ _ _
    have hih := ofTreeOffsetWithBound_toTreeOffsetWithBound k (replaceLowestRetic N hpos).1 hk'
    have hN1 : (ofTreeOffsetWithBound k recOut.1 r.tail).1 = (replaceLowestRetic N hpos).1 := by
      rw [htail]; exact hih
    rw [insertReticAt_congr hN1 rfl rfl (r.bounds 0) hspec.1 _
      (profile_lt_of_replaceLowestRetic N hpos)]
    exact insertReticAt_replaceLowestRetic N hpos hspec.1 (profile_lt_of_replaceLowestRetic N hpos)

private lemma toTreeOffsetWithBound_ofTreeOffsetWithBound {ℓ : ℕ} :
    ∀ (k : ℕ) (T : RtcnBinaryTreeCoords ℓ) (r : ReticOffsetSeq (ℓ - 1) k)
      (hk : (ofTreeOffsetWithBound k T r).1.numReticulations = k),
      (toTreeOffsetWithBound k (ofTreeOffsetWithBound k T r).1 hk).1 = T ∧
        (toTreeOffsetWithBound k (ofTreeOffsetWithBound k T r).1 hk).2.1 = r
  | 0, _, r, _ => ⟨RtcnBinaryTreeCoords.ext rfl, Subsingleton.elim _ r⟩
  | k + 1, T, r, hk1 => by
    dsimp only [ofTreeOffsetWithBound, toTreeOffsetWithBound]
    have ha0_lt : ∀ i : Fin k, r.a 0 < r.tail.a i := fun i ↦ r.strictMono_a (Fin.succ_pos i)
    let recIn := ofTreeOffsetWithBound k T r.tail
    have hno_a0 : ∀ j : Fin (ℓ - 1), j.val < r.a 0 → recIn.1.profile j = 0 :=
      recIn.2.2 (r.a 0) ha0_lt
    let N := insertReticAt recIn.1 (r.a 0) (r.b 0) (r.bounds 0) hno_a0
    have hpos : 0 < N.numReticulations := by
      rw [(insertReticAt_spec recIn.1 (r.a 0) (r.b 0) (r.bounds 0) hno_a0).1]; omega
    have hrep : replaceLowestRetic N hpos = (recIn.1, r.a 0, r.b 0) :=
      replaceLowestRetic_insertReticAt recIn.1 (r.a 0) (r.b 0) (r.bounds 0) hno_a0 hpos
    have h1 : (replaceLowestRetic N hpos).1 = recIn.1 := congrArg Prod.fst hrep
    have h21 : (replaceLowestRetic N hpos).2.1 = r.a 0 := congrArg (fun p ↦ p.2.1) hrep
    have h22 : (replaceLowestRetic N hpos).2.2 = r.b 0 := congrArg (fun p ↦ p.2.2) hrep
    have hk' : (replaceLowestRetic N hpos).1.numReticulations = k := h1 ▸ recIn.2.1
    obtain ⟨hcongr1, hcongr2⟩ := toTreeOffsetWithBound_congr h1 hk' recIn.2.1
    obtain ⟨hih1, hih2⟩ := toTreeOffsetWithBound_ofTreeOffsetWithBound k T r.tail recIn.2.1
    refine ⟨hcongr1.trans hih1, ?_⟩
    ext idx
    · refine Fin.cases h21 (fun i ↦ ?_) idx
      rw [ReticOffsetSeq.cons_a_succ, hcongr2, hih2, ReticOffsetSeq.tail_a]
    · refine Fin.cases h22 (fun i ↦ ?_) idx
      rw [ReticOffsetSeq.cons_b_succ, hcongr2, hih2, ReticOffsetSeq.tail_b]

private lemma profile_eq_one_iff_toTreeOffsetWithBound {ℓ : ℕ} :
    ∀ (k : ℕ) (N : RtcnCoords ℓ) (hk : N.numReticulations = k) (j : Fin (ℓ - 1)),
      N.profile j = 1 ↔
        ∃ i : Fin k, (toTreeOffsetWithBound k N hk).2.1.a i = j.val + 1
  | 0, N, h0, j => by
    rw [profile_eq_zero_of_numReticulations_eq_zero h0 j]
    exact ⟨fun h ↦ absurd h (by decide), fun ⟨i, _⟩ ↦ i.elim0⟩
  | k + 1, N, hk1, j => by
    dsimp only [toTreeOffsetWithBound]
    have hpos : 0 < N.numReticulations := by omega
    obtain ⟨hb1, hnum1, hat1, _, hne1⟩ := replaceLowestRetic_spec N hpos
    have hk' : (replaceLowestRetic N hpos).1.numReticulations = k := by omega
    have ih := profile_eq_one_iff_toTreeOffsetWithBound k (replaceLowestRetic N hpos).1 hk' j
    by_cases hj : j.val = (replaceLowestRetic N hpos).2.1 - 1
    · have hidx : (replaceLowestRetic N hpos).2.1 - 1 < ℓ - 1 := hj ▸ j.isLt
      rw [(Fin.ext hj : j = ⟨(replaceLowestRetic N hpos).2.1 - 1, hidx⟩), (hat1 hidx).1]
      exact ⟨fun _ ↦ ⟨0, by dsimp; omega⟩, fun _ ↦ rfl⟩
    · rw [← hne1 j hj, ih]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [ReticOffsetSeq.cons_a_zero] at hi; omega
      · rw [ReticOffsetSeq.cons_a_succ] at hi; exact ⟨i', hi⟩

/-- Explicit computable bijection between ranked tree-child networks on `ℓ ≥ 2` leaves with `k`
reticulation events and pairs `(T, r)` of a ranked binary tree `T : RtcnBinaryTreeCoords ℓ` and a
reticulation index-offset sequence `r : ReticOffsetSeq (ℓ - 1) k`. -/
def reticCountEquivTreeOffset {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) :
    {N : RtcnCoords ℓ // N.numReticulations = k} ≃
      RtcnBinaryTreeCoords ℓ × ReticOffsetSeq (ℓ - 1) k :=
  match ℓ, hℓ with
  | 0, hℓ => absurd hℓ (by decide)
  | 1, hℓ => absurd hℓ (by decide)
  | _ + 2, _ =>
    { toFun := fun ⟨N, hk⟩ ↦
        let out := toTreeOffsetWithBound k N hk
        (out.1, out.2.1)
      invFun := fun (T, r) ↦
        let res := ofTreeOffsetWithBound k T r
        ⟨res.1, res.2.1⟩
      left_inv := fun ⟨N, hk⟩ ↦ by
        exact Subtype.ext (ofTreeOffsetWithBound_toTreeOffsetWithBound k N hk)
      right_inv := fun (T, r) ↦ by
        obtain ⟨h1, h2⟩ :=
          toTreeOffsetWithBound_ofTreeOffsetWithBound k T r (ofTreeOffsetWithBound k T r).2.1
        exact Prod.ext h1 h2 }

/-- Under `reticCountEquivTreeOffset`, the bottom-up event profile `N.profile j` equals `1` if and
only if the 1-based position `j.val + 1` appears among the reticulation indices `r.a i`. -/
theorem profile_eq_one_iff_reticCountEquivTreeOffset {ℓ k : ℕ} (hℓ : 2 ≤ ℓ)
    (N : {N : RtcnCoords ℓ // N.numReticulations = k}) (j : Fin (ℓ - 1)) :
    N.1.profile j = 1 ↔
      ∃ i : Fin k, (reticCountEquivTreeOffset hℓ N).2.a i = j.val + 1 := by
  obtain _ | _ | n := ℓ
  · omega
  · omega
  · exact profile_eq_one_iff_toTreeOffsetWithBound k N.1 N.2 j

/-- At every reticulation event position `aᵢ = (reticCountEquivTreeOffset hℓ N).2.a i`, the
0-based bottom-up profile entry `N.1.profile ⟨aᵢ - 1, …⟩` equals `1`. -/
@[simp, grind =]
theorem profile_at_reticCountEquivTreeOffset {ℓ k : ℕ} (hℓ : 2 ≤ ℓ)
    (N : {N : RtcnCoords ℓ // N.numReticulations = k}) (i : Fin k) :
    N.1.profile
      ⟨(reticCountEquivTreeOffset hℓ N).2.a i - 1, by
        have hlt := (reticCountEquivTreeOffset hℓ N).2.a_lt i; omega⟩ = 1 := by
  rw [profile_eq_one_iff_reticCountEquivTreeOffset hℓ N]
  refine ⟨i, ?_⟩
  have h1 := (reticCountEquivTreeOffset hℓ N).2.one_le_a i
  dsimp only; omega

/-! ### 4. Cycle-Stratified and Global Bijections & Stirling Enumeration -/

/-- Explicit bijection between ranked tree-child networks on `ℓ ≥ 2` leaves with `k ≤ ℓ - 2`
reticulation events and pairs `(T, σ)` consisting of a ranked binary tree
`T : RtcnBinaryTreeCoords ℓ` and a permutation `σ` of `{1, …, ℓ - 1}` with `ℓ - 1 - k` disjoint
cycles. -/
noncomputable def reticCountEquivTreePerm {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : k ≤ ℓ - 2) :
    {N : RtcnCoords ℓ // N.numReticulations = k} ≃
      RtcnBinaryTreeCoords ℓ ×
        {σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) // TauCeti.orbitCount σ = ℓ - 1 - k} :=
  (reticCountEquivTreeOffset hℓ).trans
    (Equiv.prodCongr (Equiv.refl _) (ReticOffsetSeq.equivPermOrbitCount (Or.inl (by omega))))

@[simp, grind =]
theorem fst_reticCountEquivTreePerm_apply {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : k ≤ ℓ - 2)
    (N : {N : RtcnCoords ℓ // N.numReticulations = k}) :
    (reticCountEquivTreePerm hℓ hk N).1 = (reticCountEquivTreeOffset hℓ N).1 := rfl

@[simp, grind =]
theorem coe_snd_reticCountEquivTreePerm_apply {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : k ≤ ℓ - 2)
    (N : {N : RtcnCoords ℓ // N.numReticulations = k}) :
    ((reticCountEquivTreePerm hℓ hk N).2 : Equiv.Perm (Finset.Icc 1 (ℓ - 1))) =
      (reticCountEquivTreeOffset hℓ N).2.toPerm := rfl

/-- `Fin (ℓ - 1)` counterpart of `reticCountEquivTreePerm`, pairing `T : RtcnBinaryTreeCoords ℓ`
with a permutation `σ : Equiv.Perm (Fin (ℓ - 1))` having `ℓ - 1 - k` disjoint cycles. -/
noncomputable def reticCountEquivTreePermFin {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : k ≤ ℓ - 2) :
    {N : RtcnCoords ℓ // N.numReticulations = k} ≃
      RtcnBinaryTreeCoords ℓ ×
        {σ : Equiv.Perm (Fin (ℓ - 1)) // TauCeti.orbitCount σ = ℓ - 1 - k} :=
  (reticCountEquivTreeOffset hℓ).trans
    (Equiv.prodCongr (Equiv.refl _) (ReticOffsetSeq.equivPermFinOrbitCount (Or.inl (by omega))))

private lemma fintypeCard_icc_pred (ℓ : ℕ) : Fintype.card (Finset.Icc 1 (ℓ - 1)) = ℓ - 1 := by
  rw [← Fintype.card_congr (finEquivIccOne (ℓ - 1)).toEquiv, Fintype.card_fin]

private lemma natCard_icc_pred (ℓ : ℕ) : Nat.card (Finset.Icc 1 (ℓ - 1)) = ℓ - 1 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_icc_pred]

/-- Explicit bijection between ranked tree-child networks on `ℓ ≥ 2` leaves with `b` branching
events and pairs `(T, σ)` consisting of a ranked binary tree `T : RtcnBinaryTreeCoords ℓ` and a
permutation `σ` of `{1, …, ℓ - 1}` with `b` disjoint cycles, valid unconditionally for every
`b : ℕ`. -/
noncomputable def branchCountEquivTreePerm {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    {N : RtcnCoords ℓ // N.numBranchingEvents = b} ≃
      RtcnBinaryTreeCoords ℓ ×
        {σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) // TauCeti.orbitCount σ = b} :=
  if hb : 1 ≤ b ∧ b ≤ ℓ - 1 then
    have hk : ℓ - 1 - b ≤ ℓ - 2 := by omega
    have hsub : ℓ - 1 - (ℓ - 1 - b) = b := by omega
    let eNet :
        {N : RtcnCoords ℓ // N.numBranchingEvents = b} ≃
          {N : RtcnCoords ℓ // N.numReticulations = ℓ - 1 - b} :=
      { toFun := fun ⟨N, hN⟩ ↦ ⟨N, by
          have := N.numBranchingEvents_add_numReticulations (by omega); omega⟩
        invFun := fun ⟨N, hN⟩ ↦ ⟨N, by
          have := N.numBranchingEvents_add_numReticulations (by omega); omega⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let ePerm :
        {σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) //
            TauCeti.orbitCount σ = ℓ - 1 - (ℓ - 1 - b)} ≃
          {σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) // TauCeti.orbitCount σ = b} :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, hσ.trans hsub⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, hσ.trans hsub.symm⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    (eNet.trans (reticCountEquivTreePerm hℓ hk)).trans (Equiv.prodCongr (Equiv.refl _) ePerm)
  else
    have hEmptyL : IsEmpty {N : RtcnCoords ℓ // N.numBranchingEvents = b} :=
      ⟨fun ⟨N, hN⟩ ↦ hb ⟨hN ▸ N.one_le_numBranchingEvents hℓ, by
        have := N.numBranchingEvents_add_numReticulations (by omega); omega⟩⟩
    have hEmptyR : IsEmpty
        (RtcnBinaryTreeCoords ℓ ×
          {σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) // TauCeti.orbitCount σ = b}) :=
      ⟨fun (_, ⟨σ, hσ⟩) ↦ by
        have : Nonempty (Finset.Icc 1 (ℓ - 1)) := ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩⟩
        exact hb ⟨hσ ▸ σ.orbitCount_pos,
          hσ ▸ (σ.orbitCount_le_card).trans_eq (natCard_icc_pred ℓ)⟩⟩
    @Equiv.equivOfIsEmpty _ _ hEmptyL hEmptyR

/-- `Fin (ℓ - 1)` counterpart of `branchCountEquivTreePerm`. -/
noncomputable def branchCountEquivTreePermFin {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    {N : RtcnCoords ℓ // N.numBranchingEvents = b} ≃
      RtcnBinaryTreeCoords ℓ × {σ : Equiv.Perm (Fin (ℓ - 1)) // TauCeti.orbitCount σ = b} :=
  (branchCountEquivTreePerm hℓ).trans
    (Equiv.prodCongr (Equiv.refl _)
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨(finEquivIccOne (ℓ - 1)).toEquiv.symm.permCongr σ, by simp [hσ]⟩
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨(finEquivIccOne (ℓ - 1)).toEquiv.permCongr τ, by simp [hτ]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext x; simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; simp) })

private lemma branchCountEquivTreePerm_roundtrip_left {ℓ b₁ b₂ : ℕ} (hℓ : 2 ≤ ℓ)
    (N : RtcnCoords ℓ) (T : RtcnBinaryTreeCoords ℓ)
    (σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)))
    (hb₁ : N.numBranchingEvents = b₁) (hσ₁ : TauCeti.orbitCount σ = b₁)
    (hσ₂ : TauCeti.orbitCount σ = b₂)
    (hfwd : branchCountEquivTreePerm hℓ ⟨N, hb₁⟩ = (T, ⟨σ, hσ₁⟩)) :
    ((branchCountEquivTreePerm hℓ).symm (T, ⟨σ, hσ₂⟩)).1 = N := by
  subst hσ₁ hσ₂
  exact congrArg Subtype.val ((branchCountEquivTreePerm hℓ).symm_apply_eq.2 hfwd.symm)

private lemma branchCountEquivTreePerm_roundtrip_right {ℓ b₁ b₂ : ℕ} (hℓ : 2 ≤ ℓ)
    (N : RtcnCoords ℓ) (T : RtcnBinaryTreeCoords ℓ)
    (σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)))
    (hσ : TauCeti.orbitCount σ = b₁) (hN₁ : N.numBranchingEvents = b₁)
    (hN₂ : N.numBranchingEvents = b₂)
    (hinv : (branchCountEquivTreePerm hℓ).symm (T, ⟨σ, hσ⟩) = ⟨N, hN₁⟩) :
    ((branchCountEquivTreePerm hℓ ⟨N, hN₂⟩).1, (branchCountEquivTreePerm hℓ ⟨N, hN₂⟩).2.1) =
      (T, σ) := by
  subst hN₁ hN₂
  have h : branchCountEquivTreePerm hℓ ⟨N, rfl⟩ = (T, ⟨σ, hσ⟩) :=
    (Equiv.eq_symm_apply (branchCountEquivTreePerm hℓ)).1 hinv.symm
  rw [h]

/-- Global unstratified bijection between ranked tree-child networks on `ℓ ≥ 2` leaves and pairs
`(T, σ)` of a ranked binary tree `T : RtcnBinaryTreeCoords ℓ` and a permutation
`σ ∈ Equiv.Perm (Finset.Icc 1 (ℓ - 1))`, sending `N` to `(T, σ)` with
`TauCeti.orbitCount σ = N.numBranchingEvents`. -/
noncomputable def equivTreeProdPerm {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RtcnCoords ℓ ≃ RtcnBinaryTreeCoords ℓ × Equiv.Perm (Finset.Icc 1 (ℓ - 1)) where
  toFun N :=
    let out := branchCountEquivTreePerm hℓ
      (⟨N, rfl⟩ : {N' : RtcnCoords ℓ // N'.numBranchingEvents = N.numBranchingEvents})
    (out.1, out.2.1)
  invFun p :=
    ((branchCountEquivTreePerm hℓ).symm
      (p.1, (⟨p.2, rfl⟩ :
        {σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) //
          TauCeti.orbitCount σ = TauCeti.orbitCount p.2}))).1
  left_inv N := by
    dsimp only
    generalize h_out :
      branchCountEquivTreePerm hℓ
        (⟨N, rfl⟩ : {N' : RtcnCoords ℓ //
          N'.numBranchingEvents = N.numBranchingEvents}) = out
    rcases out with ⟨T, ⟨σ, hσ⟩⟩
    exact branchCountEquivTreePerm_roundtrip_left hℓ N T σ rfl hσ rfl h_out
  right_inv p := by
    rcases p with ⟨T, σ⟩
    dsimp only
    generalize h_in :
      (branchCountEquivTreePerm hℓ).symm
        (T, (⟨σ, rfl⟩ :
          {σ' : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) //
            TauCeti.orbitCount σ' = TauCeti.orbitCount σ})) = x
    rcases x with ⟨N, hN⟩
    exact branchCountEquivTreePerm_roundtrip_right hℓ N T σ rfl hN rfl h_in

@[simp, grind =]
theorem orbitCount_snd_equivTreeProdPerm {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    TauCeti.orbitCount (equivTreeProdPerm hℓ N).2 = N.numBranchingEvents := by
  exact (branchCountEquivTreePerm hℓ ⟨N, rfl⟩).2.2

@[simp, grind =]
theorem numBranchingEvents_equivTreeProdPerm_symm {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (p : RtcnBinaryTreeCoords ℓ × Equiv.Perm (Finset.Icc 1 (ℓ - 1))) :
    ((equivTreeProdPerm hℓ).symm p).numBranchingEvents = TauCeti.orbitCount p.2 := by
  exact ((branchCountEquivTreePerm hℓ).symm (p.1, ⟨p.2, rfl⟩)).2

/-- `Fin (ℓ - 1)` counterpart of `equivTreeProdPerm`. -/
noncomputable def equivTreeProdPermFin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RtcnCoords ℓ ≃ RtcnBinaryTreeCoords ℓ × Equiv.Perm (Fin (ℓ - 1)) :=
  (equivTreeProdPerm hℓ).trans
    (Equiv.prodCongr (Equiv.refl _) (finEquivIccOne (ℓ - 1)).toEquiv.symm.permCongr)

@[simp, grind =]
theorem orbitCount_snd_equivTreeProdPermFin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    TauCeti.orbitCount (equivTreeProdPermFin hℓ N).2 = N.numBranchingEvents := by
  simp [equivTreeProdPermFin]

/-- Exact enumeration of ranked tree-child networks on `ℓ ≥ 2` leaves with `b` branching events:
`RTC_{ℓ, b} = (ℓ - 1).stirlingFirst b * card (RtcnBinaryTreeCoords ℓ)`. -/
theorem card_filter_numBranchingEvents_eq {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    #{N : RtcnCoords ℓ | N.numBranchingEvents = b} =
      (ℓ - 1).stirlingFirst b * Fintype.card (RtcnBinaryTreeCoords ℓ) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (branchCountEquivTreePerm hℓ),
    Fintype.card_prod, Fintype.card_subtype, Equiv.Perm.card_filter_orbitCount_eq,
    fintypeCard_icc_pred, mul_comm]

/-- Closed-form Stirling first-kind formula
`RTC_{ℓ, b} = (ℓ - 1).stirlingFirst b * (ℓ! * (ℓ - 1)! / 2 ^ (ℓ - 1))` for `ℓ ≥ 2`. -/
theorem card_filter_numBranchingEvents_eq_explicit {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    #{N : RtcnCoords ℓ | N.numBranchingEvents = b} =
      (ℓ - 1).stirlingFirst b * (ℓ.factorial * (ℓ - 1).factorial / 2 ^ (ℓ - 1)) := by
  rw [card_filter_numBranchingEvents_eq hℓ, RtcnBinaryTreeCoords.card_eq (by omega)]

/-- Exact enumeration of ranked tree-child networks on `ℓ ≥ 2` leaves with `k ≤ ℓ - 2` reticulation
events: `#{N | N.numReticulations = k} = (ℓ - 1).stirlingFirst (ℓ - 1 - k) * RT_ℓ`. -/
theorem card_filter_numReticulations_eq {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : k ≤ ℓ - 2) :
    #{N : RtcnCoords ℓ | N.numReticulations = k} =
      (ℓ - 1).stirlingFirst (ℓ - 1 - k) * Fintype.card (RtcnBinaryTreeCoords ℓ) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (reticCountEquivTreePerm hℓ hk),
    Fintype.card_prod, Fintype.card_subtype, Equiv.Perm.card_filter_orbitCount_eq,
    fintypeCard_icc_pred, mul_comm]

/-- Bijective factorization `RTC_ℓ = RT_ℓ * (ℓ - 1)!` induced directly by `equivTreeProdPerm`. -/
theorem card_eq_card_tree_mul_factorial {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Fintype.card (RtcnCoords ℓ) =
      Fintype.card (RtcnBinaryTreeCoords ℓ) * (ℓ - 1).factorial := by
  rw [Fintype.card_congr (equivTreeProdPerm hℓ), Fintype.card_prod, Fintype.card_perm,
    fintypeCard_icc_pred]

end RtcnCoords

/-! ### 5. Concrete `ℓ = 6, k = 3` Benchmark -/

/-- The 6-leaf ranked tree-child network with 3 reticulation events and bottom-up event profile
`(1, 0, 1, 1, 0)` whose reticulation steps have 1-based child triples `(1, 5, 4)`, `(1, 2, 4)`,
and `(2, 3, 1)` and branching steps merge `(2, 5)` and `(1, 2)`. -/
def RtcnCoords.fig9Network : RtcnCoords 6 :=
  .step (.reticulation 0 4 3 (by decide) (by decide) (by decide))
    (.step (.branching 1 4 (by decide))
      (.step (.reticulation 0 1 3 (by decide) (by decide) (by decide))
        (.step (.reticulation 1 2 0 (by decide) (by decide) (by decide))
          (.step (.branching 0 1 (by decide)) .single))))

/-- The 6-leaf ranked binary tree obtained from `RtcnCoords.fig9Network` after
replacing its three reticulation events by branching events `(1, 5)`, `(1, 2)`, and `(2, 3)`. -/
def RtcnBinaryTreeCoords.fig9Tree : RtcnBinaryTreeCoords 6 :=
  ⟨.step (.branching 0 4 (by decide))
    (.step (.branching 1 4 (by decide))
      (.step (.branching 0 1 (by decide))
        (.step (.branching 1 2 (by decide))
          (.step (.branching 0 1 (by decide)) .single)))),
   rfl⟩

namespace RtcnCoords

/-- `fig9Network` has `3` reticulation events. -/
theorem numReticulations_fig9Network : fig9Network.numReticulations = 3 := rfl

/-- Complete verification of the `ℓ = 6, k = 3` benchmark:
`fig9Network` has `3` reticulation events, `2` branching events, bottom-up profile
`![1, 0, 1, 1, 0]`, maps under `reticCountEquivTreeOffset` to
`(RtcnBinaryTreeCoords.fig9Tree, ReticOffsetSeq.fig9ReticOffsetSeq)` (`(a₁, b₁) = (1, 3)`,
`(a₂, b₂) = (3, 2)`, `(a₃, b₃) = (4, 1)`), is recovered by `(reticCountEquivTreeOffset _).symm`,
and maps under `reticCountEquivTreePerm` to the 2-cycle permutation `(1, 5, 3, 4)(2)`. -/
theorem fig9Network_spec :
    let σ : Equiv.Perm (Finset.Icc 1 5) :=
      (reticCountEquivTreePerm (Nat.le_add_left 2 4) (Nat.le_succ 3)
        ⟨fig9Network, numReticulations_fig9Network⟩).2
    fig9Network.numReticulations = 3 ∧
      fig9Network.numBranchingEvents = 2 ∧
      fig9Network.profile = ![1, 0, 1, 1, 0] ∧
      reticCountEquivTreeOffset (Nat.le_add_left 2 4) ⟨fig9Network, numReticulations_fig9Network⟩ =
        (RtcnBinaryTreeCoords.fig9Tree, ReticOffsetSeq.fig9ReticOffsetSeq) ∧
      (reticCountEquivTreeOffset (Nat.le_add_left 2 4)).symm
          (RtcnBinaryTreeCoords.fig9Tree, ReticOffsetSeq.fig9ReticOffsetSeq) =
        ⟨fig9Network, numReticulations_fig9Network⟩ ∧
      σ = RisingTranspositionSeq.fig9RisingSeq.toPerm ∧
      σ ⟨1, by decide⟩ = ⟨5, by decide⟩ ∧
      σ ⟨5, by decide⟩ = ⟨3, by decide⟩ ∧
      σ ⟨3, by decide⟩ = ⟨4, by decide⟩ ∧
      σ ⟨4, by decide⟩ = ⟨1, by decide⟩ ∧
      σ ⟨2, by decide⟩ = ⟨2, by decide⟩ ∧
      TauCeti.orbitCount σ = 2 := by
  dsimp only
  have hfwd :
      reticCountEquivTreeOffset (Nat.le_add_left 2 4) ⟨fig9Network, numReticulations_fig9Network⟩ =
        (RtcnBinaryTreeCoords.fig9Tree, ReticOffsetSeq.fig9ReticOffsetSeq) := by
    refine Prod.ext (RtcnBinaryTreeCoords.ext (by decide)) ?_
    ext i
    · revert i; decide
    · revert i; decide
  have hσ :
      ((reticCountEquivTreePerm (Nat.le_add_left 2 4) (Nat.le_succ 3)
          ⟨fig9Network, numReticulations_fig9Network⟩).2 : Equiv.Perm (Finset.Icc 1 5)) =
        RisingTranspositionSeq.fig9RisingSeq.toPerm := by
    rw [coe_snd_reticCountEquivTreePerm_apply, hfwd, ReticOffsetSeq.toPerm_def,
      RisingTranspositionSeq.equivRisingTranspositionSeq_fig9]
  obtain ⟨h1, h5, h3, h4, h2, _, _, _⟩ := RisingTranspositionSeq.fig9RisingSeq_toPerm_spec
  refine ⟨rfl, rfl, ?_, hfwd, ?_, hσ, hσ ▸ h1, hσ ▸ h5, hσ ▸ h3, hσ ▸ h4, hσ ▸ h2, ?_⟩
  · funext i; revert i; decide
  · exact (reticCountEquivTreeOffset (Nat.le_add_left 2 4)).symm_apply_eq.2 hfwd.symm
  · exact (reticCountEquivTreePerm (Nat.le_add_left 2 4) (Nat.le_succ 3)
      ⟨fig9Network, numReticulations_fig9Network⟩).2.2

end RtcnCoords

/-! ### 6. Canonical Headline Bijections and Enumeration on `RankedTreeChildNetwork` -/

/-- Canonical Section 3 bijection between `RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`) with `k ≤ ℓ - 2`
reticulation events and pairs `(T, σ)` consisting of `T : CanonicalRankedBinaryTree ℓ` and a
permutation `σ` of `{1, …, ℓ - 1}` with `ℓ - 1 - k` disjoint cycles. -/
noncomputable def canonicalReticCountEquivTreePerm {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : k ≤ ℓ - 2) :
    {R : RankedTreeChildNetwork ℓ // canonicalNumReticulations R = k} ≃
      CanonicalRankedBinaryTree ℓ ×
        {σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) // TauCeti.orbitCount σ = ℓ - 1 - k} :=
  let eSub :
      {R : RankedTreeChildNetwork ℓ // canonicalNumReticulations R = k} ≃
        {N : RtcnCoords ℓ // N.numReticulations = k} :=
    { toFun := fun R ↦ ⟨rtcnEquivCoords hℓ R.1, R.2⟩
      invFun := fun N ↦ ⟨coordsEquivRtcn hℓ N.1, by simp [N.2]⟩
      left_inv := fun R ↦ Subtype.ext (coordsEquivRtcn_rtcnEquivCoords hℓ R.1)
      right_inv := fun N ↦ Subtype.ext (rtcnEquivCoords_coordsEquivRtcn hℓ N.1) }
  eSub.trans
    ((RtcnCoords.reticCountEquivTreePerm hℓ hk).trans
      (Equiv.prodCongr (coordsBinaryTreeEquivCanonical hℓ) (Equiv.refl _)))

@[simp, grind =]
theorem fst_canonicalReticCountEquivTreePerm_coordsEquivRtcn {ℓ k : ℕ} (hℓ : 2 ≤ ℓ)
    (hk : k ≤ ℓ - 2) (N : {N : RtcnCoords ℓ // N.numReticulations = k}) :
    (canonicalReticCountEquivTreePerm hℓ hk
        ⟨coordsEquivRtcn hℓ N.1, by simp [N.2]⟩).1 =
      coordsBinaryTreeEquivCanonical hℓ
        (RtcnCoords.reticCountEquivTreePerm hℓ hk N).1 := by
  simp [canonicalReticCountEquivTreePerm]

@[simp, grind =]
theorem coe_snd_canonicalReticCountEquivTreePerm_coordsEquivRtcn {ℓ k : ℕ} (hℓ : 2 ≤ ℓ)
    (hk : k ≤ ℓ - 2) (N : {N : RtcnCoords ℓ // N.numReticulations = k}) :
    ((canonicalReticCountEquivTreePerm hℓ hk
        ⟨coordsEquivRtcn hℓ N.1, by simp [N.2]⟩).2 :
      Equiv.Perm (Finset.Icc 1 (ℓ - 1))) =
      ((RtcnCoords.reticCountEquivTreePerm hℓ hk N).2 :
        Equiv.Perm (Finset.Icc 1 (ℓ - 1))) := by
  simp [canonicalReticCountEquivTreePerm]

/-- Canonical Section 3 bijection between `RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`) with `b` branching
events and pairs `(T, σ)` consisting of `T : CanonicalRankedBinaryTree ℓ` and a permutation `σ` of
`{1, …, ℓ - 1}` with `b` disjoint cycles, valid unconditionally for every `b : ℕ`. -/
noncomputable def canonicalBranchCountEquivTreePerm {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    {R : RankedTreeChildNetwork ℓ // canonicalNumBranchingEvents R = b} ≃
      CanonicalRankedBinaryTree ℓ ×
        {σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) // TauCeti.orbitCount σ = b} :=
  let eSub :
      {R : RankedTreeChildNetwork ℓ // canonicalNumBranchingEvents R = b} ≃
        {N : RtcnCoords ℓ // N.numBranchingEvents = b} :=
    { toFun := fun R ↦ ⟨rtcnEquivCoords hℓ R.1, R.2⟩
      invFun := fun N ↦ ⟨coordsEquivRtcn hℓ N.1, by simp [N.2]⟩
      left_inv := fun R ↦ Subtype.ext (coordsEquivRtcn_rtcnEquivCoords hℓ R.1)
      right_inv := fun N ↦ Subtype.ext (rtcnEquivCoords_coordsEquivRtcn hℓ N.1) }
  eSub.trans
    ((RtcnCoords.branchCountEquivTreePerm hℓ).trans
      (Equiv.prodCongr (coordsBinaryTreeEquivCanonical hℓ) (Equiv.refl _)))

/-- Global canonical bijection between `RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`) and pairs `(T, σ)` of
`T : CanonicalRankedBinaryTree ℓ` and `σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1))`. -/
noncomputable def canonicalEquivTreeProdPerm {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RankedTreeChildNetwork ℓ ≃
      CanonicalRankedBinaryTree ℓ × Equiv.Perm (Finset.Icc 1 (ℓ - 1)) :=
  (rtcnEquivCoords hℓ).trans
    ((RtcnCoords.equivTreeProdPerm hℓ).trans
      (Equiv.prodCongr (coordsBinaryTreeEquivCanonical hℓ) (Equiv.refl _)))

@[simp, grind =]
theorem orbitCount_snd_canonicalEquivTreeProdPerm {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (R : RankedTreeChildNetwork ℓ) :
    TauCeti.orbitCount (canonicalEquivTreeProdPerm hℓ R).2 = canonicalNumBranchingEvents R :=
  RtcnCoords.orbitCount_snd_equivTreeProdPerm hℓ (rtcnEquivCoords hℓ R)

/-- Exact enumeration of canonical ranked tree-child networks on `ℓ ≥ 2` leaves with `b` branching
events: `RTC_{ℓ, b} = (ℓ - 1).stirlingFirst b * card (CanonicalRankedBinaryTree ℓ)`. -/
theorem canonicalCard_filter_numBranchingEvents_eq {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    #{R : RankedTreeChildNetwork ℓ | canonicalNumBranchingEvents R = b} =
      (ℓ - 1).stirlingFirst b * Fintype.card (CanonicalRankedBinaryTree ℓ) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (canonicalBranchCountEquivTreePerm hℓ),
    Fintype.card_prod, Fintype.card_subtype (fun σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) ↦
      TauCeti.orbitCount σ = b), Equiv.Perm.card_filter_orbitCount_eq,
    RtcnCoords.fintypeCard_icc_pred, mul_comm]

/-- Closed-form Stirling first-kind formula on `RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`):
`RTC_{ℓ, b} = (ℓ - 1).stirlingFirst b * (ℓ! * (ℓ - 1)! / 2 ^ (ℓ - 1))`. -/
theorem canonicalCard_filter_numBranchingEvents_eq_explicit {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    #{R : RankedTreeChildNetwork ℓ | canonicalNumBranchingEvents R = b} =
      (ℓ - 1).stirlingFirst b * (ℓ.factorial * (ℓ - 1).factorial / 2 ^ (ℓ - 1)) := by
  rw [canonicalCard_filter_numBranchingEvents_eq hℓ,
    Fintype.card_congr (canonicalBinaryTreeEquivCoords hℓ),
    RtcnBinaryTreeCoords.card_eq (by omega)]

/-- Exact enumeration of canonical ranked tree-child networks on `ℓ ≥ 2` leaves with `k ≤ ℓ - 2`
reticulation events: `#{R | canonicalNumReticulations R = k} =
(ℓ - 1).stirlingFirst (ℓ - 1 - k) * card (CanonicalRankedBinaryTree ℓ)`. -/
theorem canonicalCard_filter_numReticulations_eq {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : k ≤ ℓ - 2) :
    #{R : RankedTreeChildNetwork ℓ | canonicalNumReticulations R = k} =
      (ℓ - 1).stirlingFirst (ℓ - 1 - k) * Fintype.card (CanonicalRankedBinaryTree ℓ) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (canonicalReticCountEquivTreePerm hℓ hk),
    Fintype.card_prod, Fintype.card_subtype (fun σ : Equiv.Perm (Finset.Icc 1 (ℓ - 1)) ↦
      TauCeti.orbitCount σ = ℓ - 1 - k), Equiv.Perm.card_filter_orbitCount_eq,
    RtcnCoords.fintypeCard_icc_pred, mul_comm]

/-- Bijective factorization `RTC_ℓ = RT_ℓ * (ℓ - 1)!` on `RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`)
induced directly by `canonicalEquivTreeProdPerm`. -/
theorem canonicalCard_eq_card_tree_mul_factorial {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Fintype.card (RankedTreeChildNetwork ℓ) =
      Fintype.card (CanonicalRankedBinaryTree ℓ) * (ℓ - 1).factorial := by
  rw [Fintype.card_congr (canonicalEquivTreeProdPerm hℓ), Fintype.card_prod, Fintype.card_perm,
    RtcnCoords.fintypeCard_icc_pred]

/-- Canonical Figure 8 & 9 (`ℓ = 6, k = 3`) benchmark verification: transporting
`RtcnCoords.fig9Network` to `RankedTreeChildNetwork 6` via `coordsEquivRtcn` preserves
reticulation count `3`, branching count `2`, and profile `![1, 0, 1, 1, 0]`, and
`canonicalReticCountEquivTreePerm` agrees with `RtcnCoords.fig9Network_spec`, yielding
`coordsBinaryTreeEquivCanonical (by decide) RtcnBinaryTreeCoords.fig9Tree` and the 2-cycle
permutation `(1, 5, 3, 4)(2)`. -/
theorem canonicalReticCountEquivTreePerm_fig9Network :
    let R : RankedTreeChildNetwork 6 := coordsEquivRtcn (by decide) RtcnCoords.fig9Network
    let hR : canonicalNumReticulations R = 3 := by
      simp [R, RtcnCoords.numReticulations_fig9Network]
    let out := canonicalReticCountEquivTreePerm (by decide) (by decide : 3 ≤ 6 - 2) ⟨R, hR⟩
    let coordOut := RtcnCoords.reticCountEquivTreePerm (by decide) (by decide : 3 ≤ 6 - 2)
      ⟨RtcnCoords.fig9Network, RtcnCoords.numReticulations_fig9Network⟩
    canonicalNumReticulations R = 3 ∧
      canonicalNumBranchingEvents R = 2 ∧
      canonicalProfile R = ![1, 0, 1, 1, 0] ∧
      out.1 = coordsBinaryTreeEquivCanonical (by decide) coordOut.1 ∧
      out.2 = coordOut.2 ∧
      out.1 = coordsBinaryTreeEquivCanonical (by decide) RtcnBinaryTreeCoords.fig9Tree ∧
      (out.2 : Equiv.Perm (Finset.Icc 1 5)) = RisingTranspositionSeq.fig9RisingSeq.toPerm ∧
      TauCeti.orbitCount (out.2 : Equiv.Perm (Finset.Icc 1 5)) = 2 := by
  dsimp only
  have hspec := RtcnCoords.fig9Network_spec
  rcases hspec with ⟨_, hbr, hprof, hfwd, _, hσ, _, _, _, _, _, horb⟩
  have hfst :
      (canonicalReticCountEquivTreePerm (by decide) (by decide : 3 ≤ 6 - 2)
        ⟨coordsEquivRtcn (by decide) RtcnCoords.fig9Network, by
          simp [RtcnCoords.numReticulations_fig9Network]⟩).1 =
        coordsBinaryTreeEquivCanonical (by decide)
          (RtcnCoords.reticCountEquivTreePerm (by decide) (by decide : 3 ≤ 6 - 2)
            ⟨RtcnCoords.fig9Network, RtcnCoords.numReticulations_fig9Network⟩).1 :=
    fst_canonicalReticCountEquivTreePerm_coordsEquivRtcn (by decide) (by decide : 3 ≤ 6 - 2)
      ⟨RtcnCoords.fig9Network, RtcnCoords.numReticulations_fig9Network⟩
  have hsnd_coe :
      ((canonicalReticCountEquivTreePerm (by decide) (by decide : 3 ≤ 6 - 2)
        ⟨coordsEquivRtcn (by decide) RtcnCoords.fig9Network, by
          simp [RtcnCoords.numReticulations_fig9Network]⟩).2 :
        Equiv.Perm (Finset.Icc 1 5)) =
        ((RtcnCoords.reticCountEquivTreePerm (by decide) (by decide : 3 ≤ 6 - 2)
          ⟨RtcnCoords.fig9Network, RtcnCoords.numReticulations_fig9Network⟩).2 :
          Equiv.Perm (Finset.Icc 1 5)) :=
    coe_snd_canonicalReticCountEquivTreePerm_coordsEquivRtcn (by decide) (by decide : 3 ≤ 6 - 2)
      ⟨RtcnCoords.fig9Network, RtcnCoords.numReticulations_fig9Network⟩
  have htree :
      (RtcnCoords.reticCountEquivTreePerm (by decide) (by decide : 3 ≤ 6 - 2)
        ⟨RtcnCoords.fig9Network, RtcnCoords.numReticulations_fig9Network⟩).1 =
        RtcnBinaryTreeCoords.fig9Tree := by
    rw [RtcnCoords.fst_reticCountEquivTreePerm_apply]
    exact congrArg Prod.fst hfwd
  refine ⟨by simp [RtcnCoords.numReticulations_fig9Network], by simp [hbr], by simp [hprof],
    hfst, Subtype.ext hsnd_coe, hfst.trans (congrArg _ htree), hsnd_coe.trans hσ,
    (congrArg TauCeti.orbitCount hsnd_coe).trans (hσ ▸ horb)⟩

end Papers.arxiv_2105_10137
