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
public import Papers.arxiv_2105_10137.GrowthTree
public import Papers.arxiv_2105_10137.RankedNetwork

/-!
# Ranked Tree Containment and the Bijection with Phylogenetic Trees

This module formalizes ranked tree containment $T \sqsubset N$ for ranked tree-child networks, the
per-rank decision enumeration $\#\{N : T \sqsubset N\} = (2\ell - 3)!!$, and the explicit
tree-growth bijection onto phylogenetic trees established by Caraceni, Fuchs, and Yu
(*Bijections for Ranked Tree-Child Networks*, `arXiv:2105.10137v2`) under standard Lean axioms,
building on `RankedNetwork.lean`, `GrowthTree.lean`, and `CanonicalNetwork.lean`.

1. **Ranked tree containment (`RtcnBinaryTreeCoords.ContainedIn`)**: A network `N : RtcnCoords ℓ`
   displays `T : RtcnBinaryTreeCoords ℓ` when `T` arises by deleting one incoming edge at each
   reticulation node and suppressing `(1, 1)`-nodes (`RtcnCoords.DisplaysTree`,
   `RtcnCoords.reticSuppressPerm`).
2. **Per-rank decision decomposition**: Networks on `m + 2` leaves displaying `T` correspond via
   `RtcnBinaryTreeCoords.containedInStepEquiv` to pairs `(N₀, ch)` with
   `ch : RankContainmentChoice m`, iterating top-down to
   `RtcnBinaryTreeCoords.containedInEquivChoices` and `(2 * ℓ - 3)‼`.
3. **Tree-growth bijection and canonical lift (`CanonicalContainedIn`)**: Composing with
   `CanonicalGrowthTree.choicesEquiv` and `CanonicalGrowthTree.equivPhylogeneticTree` from
   `GrowthTree.lean` yields `RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree`, which lifts via
   `rtcnEquivCoords` and `canonicalBinaryTreeEquivCoords` to `CanonicalContainedIn`,
   `canonicalCard_containedIn`, and `canonicalContainedInEquivPhylogeneticTree` on
   `PhylogeneticTree.RankedTreeChildNetwork ℓ`.

## Main declarations

- `RtcnCoords.reticSuppressTwist`, `RtcnCoords.reticSuppressPerm`, `RtcnCoords.DisplaysTree`,
  `RtcnBinaryTreeCoords.ContainedIn`, `RtcnBinaryTreeCoords.containedIn_self`,
  `RtcnBinaryTreeCoords.containedIn_iff_eq`.
- `RtcnBinaryTreeCoords.containedInStepEquiv`, `RtcnBinaryTreeCoords.containedInEquivChoices`,
  `RtcnBinaryTreeCoords.card_containedIn`, `RtcnBinaryTreeCoords.card_containedIn_of_two_le`,
  `RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree`,
  `RtcnBinaryTreeCoords.containedInEquivPhylogeneticTreeOfTwoLe`.
- `CanonicalContainedIn`, `canonicalContainedIn_self`, `canonicalContainedIn_iff_eq`,
  `canonicalCard_containedIn`, `canonicalContainedInEquivPhylogeneticTree`.
- `RtcnBinaryTreeCoords.fig3Tree`, `RtcnBinaryTreeCoords.card_containedIn_fig3Tree`,
  `RtcnBinaryTreeCoords.fig10Tree`, `RtcnCoords.fig10Network`,
  `RtcnCoords.fig10Tree_containedIn_fig10Network`,
  `RtcnCoords.fig10_containedInEquivPhylogeneticTree`.

## Source correspondence

- `bijection-RTCN-rev.tex` (`arXiv:2105.10137v2`):
  - Section 1 (``, ``, ``, lines 101–115):
    `RtcnCoords.DisplaysTree`, `RtcnBinaryTreeCoords.ContainedIn`,
    `RtcnBinaryTreeCoords.containedIn_self`, `RtcnBinaryTreeCoords.card_containedIn`,
    `CanonicalContainedIn`, `canonicalCard_containedIn`, `RtcnBinaryTreeCoords.fig3Tree`.
  - Section 4 (``, ``, ``, ``,
    lines 293–331): `RtcnBinaryTreeCoords.containedInStepEquiv`,
    `RtcnBinaryTreeCoords.containedInEquivChoices`,
    `RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree`,
    `canonicalContainedInEquivPhylogeneticTree`, `RtcnBinaryTreeCoords.fig10Tree`,
    `RtcnCoords.fig10Network`, `RtcnCoords.fig10_containedInEquivPhylogeneticTree`.

## Formalization Notes

None affecting mathematical statements or proofs. As a minor figure-caption note in
`arXiv:2105.10137v2`, Figure 10 (``, line 303) writes "$6$ leaves" while Figures
10–12 and line 330 depict $\ell = 5$ leaves; the $\ell = 4$ and $\ell = 5$ instances are verified
in Section 4 below, and the $\ell = 6$ growth-tree instance is verified in `GrowthTree.lean`. All
results are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

open PhylogeneticTree
open scoped Finset Nat

/-! ### 1. Reticulation Suppression and Ranked Tree Containment -/

namespace RtcnCoords

/-- Involution on `Fin (ℓ + 2)` swapping `x` and `c` when `c < x`, sending `c ↦ max x c`,
`x ↦ min x c`, and fixing lineages outside `{x, c}`. -/
def reticSuppressTwist {ℓ : ℕ} (x c : Fin (ℓ + 2)) : Equiv.Perm (Fin (ℓ + 2)) :=
  if c < x then Equiv.swap x c else 1

/-- Definitional formula for `RtcnCoords.reticSuppressTwist`. -/
theorem reticSuppressTwist_def {ℓ : ℕ} (x c : Fin (ℓ + 2)) :
    reticSuppressTwist x c = if c < x then Equiv.swap x c else 1 := rfl

@[simp, grind =] theorem reticSuppressTwist_apply_hybrid {ℓ : ℕ} (x c : Fin (ℓ + 2)) :
    reticSuppressTwist x c c = max x c := by
  rw [reticSuppressTwist_def]; split_ifs with h
  · simp [max_eq_left h.le]
  · simp [max_eq_right (not_lt.mp h)]

@[simp, grind =] theorem reticSuppressTwist_apply_kept {ℓ : ℕ} (x c : Fin (ℓ + 2)) :
    reticSuppressTwist x c x = min x c := by
  rw [reticSuppressTwist_def]; split_ifs with h
  · simp [min_eq_right h.le]
  · simp [min_eq_left (not_lt.mp h)]

/-- Outside `{x, c}`, `reticSuppressTwist x c` acts as the identity. -/
theorem reticSuppressTwist_apply_of_ne {ℓ : ℕ} {x c z : Fin (ℓ + 2)} (hzx : z ≠ x)
    (hzc : z ≠ c) : reticSuppressTwist x c z = z := by
  rw [reticSuppressTwist_def]; split_ifs with h
  · exact Equiv.swap_apply_of_ne_of_ne hzx hzc
  · rfl

/-- Upper-lineage permutation in `Equiv.Perm (Fin (ℓ + 1))` induced when a reticulation with hybrid
`c` retains parent `x` (merging `{x, c}` into `min x c < max x c`) and suppresses the other. -/
def reticSuppressPerm {ℓ : ℕ} (x c : Fin (ℓ + 2)) : Equiv.Perm (Fin (ℓ + 1)) :=
  removePointPerm (reticSuppressTwist x c) c (max x c) (reticSuppressTwist_apply_hybrid x c)

/-- Definitional formula for `RtcnCoords.reticSuppressPerm`. -/
theorem reticSuppressPerm_def {ℓ : ℕ} (x c : Fin (ℓ + 2)) :
    reticSuppressPerm x c = removePointPerm (reticSuppressTwist x c) c (max x c)
      (reticSuppressTwist_apply_hybrid x c) := rfl

@[simp, grind =] theorem succAbove_reticSuppressPerm {ℓ : ℕ} (x c : Fin (ℓ + 2)) (u : Fin (ℓ + 1)) :
    (max x c).succAbove (reticSuppressPerm x c u) = reticSuppressTwist x c (c.succAbove u) := by
  rw [reticSuppressPerm_def, succAbove_removePointPerm]

/-- A bottom-up RTCN coordinate `N` displays `T` (`T ⊏ N`) when `T` arises from `N` by deleting
one incoming reticulation edge at every reticulation node and suppressing `(1, 1)`-nodes. -/
def DisplaysTree : {ℓ : ℕ} → RtcnBinaryTreeCoords ℓ → RtcnCoords ℓ → Prop
  | _, _, .single => True
  | ℓ + 2, T, .step (.branching a b _) upper =>
    let d := (RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T
    d.1.1.1 = a ∧ d.1.1.2 = b ∧ DisplaysTree d.2 upper
  | ℓ + 2, T, .step (.reticulation a b c _ _ _) upper =>
    let d := (RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T
    (d.1.1.1 = min a c ∧ d.1.1.2 = max a c ∧
        DisplaysTree d.2 (upper.relabelLeaves (reticSuppressPerm a c))) ∨
      (d.1.1.1 = min b c ∧ d.1.1.2 = max b c ∧
        DisplaysTree d.2 (upper.relabelLeaves (reticSuppressPerm b c)))

@[simp]
theorem displaysTree_single (T : RtcnBinaryTreeCoords 1) : DisplaysTree T .single := trivial

@[simp, grind =]
theorem displaysTree_step_branching {ℓ : ℕ} (T : RtcnBinaryTreeCoords (ℓ + 2))
    (a b : Fin (ℓ + 2)) (hab : a < b) (upper : RtcnCoords (ℓ + 1)) :
    DisplaysTree T (.step (.branching a b hab) upper) ↔
      ((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).1.1.1 = a ∧
        ((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).1.1.2 = b ∧
        DisplaysTree ((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).2 upper := Iff.rfl

@[simp, grind =]
theorem displaysTree_step_reticulation {ℓ : ℕ} (T : RtcnBinaryTreeCoords (ℓ + 2))
    (a b c : Fin (ℓ + 2)) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b)
    (upper : RtcnCoords (ℓ + 1)) :
    DisplaysTree T (.step (.reticulation a b c hab hca hcb) upper) ↔
      (((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).1.1.1 = min a c ∧
          ((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).1.1.2 = max a c ∧
          DisplaysTree ((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).2
            (upper.relabelLeaves (reticSuppressPerm a c))) ∨
        (((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).1.1.1 = min b c ∧
          ((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).1.1.2 = max b c ∧
          DisplaysTree ((RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T).2
            (upper.relabelLeaves (reticSuppressPerm b c))) := Iff.rfl

/-- Constructive decidability of `RtcnCoords.DisplaysTree`. -/
instance instDecidableDisplaysTree :
    {ℓ : ℕ} → (T : RtcnBinaryTreeCoords ℓ) → (N : RtcnCoords ℓ) →
      Decidable (DisplaysTree T N)
  | _, _, .single => isTrue trivial
  | ℓ + 2, T, .step (.branching a b _) upper =>
    let d := (RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T
    let _ : Decidable (DisplaysTree d.2 upper) := instDecidableDisplaysTree d.2 upper
    inferInstanceAs (Decidable (d.1.1.1 = a ∧ d.1.1.2 = b ∧ DisplaysTree d.2 upper))
  | ℓ + 2, T, .step (.reticulation a b c _ _ _) upper =>
    let d := (RtcnBinaryTreeCoords.stepBottomEquiv ℓ).symm T
    let _ : Decidable (DisplaysTree d.2 (upper.relabelLeaves (reticSuppressPerm a c))) :=
      instDecidableDisplaysTree d.2 (upper.relabelLeaves (reticSuppressPerm a c))
    let _ : Decidable (DisplaysTree d.2 (upper.relabelLeaves (reticSuppressPerm b c))) :=
      instDecidableDisplaysTree d.2 (upper.relabelLeaves (reticSuppressPerm b c))
    inferInstanceAs (Decidable
      ((d.1.1.1 = min a c ∧ d.1.1.2 = max a c ∧
          DisplaysTree d.2 (upper.relabelLeaves (reticSuppressPerm a c))) ∨
        (d.1.1.1 = min b c ∧ d.1.1.2 = max b c ∧
          DisplaysTree d.2 (upper.relabelLeaves (reticSuppressPerm b c)))))

/-- For `a < b`, the cherries `{a, c}` and `{b, c}` cannot share both minimum and maximum. -/
theorem ne_min_or_ne_max_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) (c : Fin n) :
    ¬ (min a c = min b c ∧ max a c = max b c) := by
  rintro ⟨hmin, hmax⟩
  have h1 := congrArg Fin.val hmin; have h2 := congrArg Fin.val hmax
  simp only [Fin.val_min, Fin.val_max] at h1 h2
  have hlt : a.val < b.val := hab; omega

end RtcnCoords

/-- Ranked tree containment $T \sqsubset N$: `T` is displayed by `N`. -/
abbrev RtcnBinaryTreeCoords.ContainedIn {ℓ : ℕ} (T : RtcnBinaryTreeCoords ℓ)
    (N : RtcnCoords ℓ) : Prop :=
  RtcnCoords.DisplaysTree T N

namespace RtcnBinaryTreeCoords

/-- Every ranked binary tree is contained in itself viewed as a reticulation-free network. -/
theorem containedIn_self : {ℓ : ℕ} → (T : RtcnBinaryTreeCoords ℓ) → T.ContainedIn T.val
  | 0, T => IsEmpty.elim inferInstance T
  | 1, ⟨.single, _⟩ => trivial
  | m + 2, T => by
    let d := (stepBottomEquiv m).symm T
    have hval : T.val = .step (.branching d.1.1.1 d.1.1.2 d.1.2) d.2.val := by
      rw [← Equiv.apply_symm_apply (stepBottomEquiv m) T, val_stepBottomEquiv_apply]
    rw [hval]; change RtcnCoords.DisplaysTree T _
    rw [RtcnCoords.displaysTree_step_branching]
    exact ⟨rfl, rfl, containedIn_self d.2⟩

/-- Between two ranked binary trees, containment holds if and only if they are equal. -/
theorem containedIn_iff_eq :
    {ℓ : ℕ} → (T T' : RtcnBinaryTreeCoords ℓ) → (T.ContainedIn T'.val ↔ T = T')
  | 0, T, _ => IsEmpty.elim inferInstance T
  | 1, T, T' => ⟨fun _ ↦ Subsingleton.elim T T', fun h ↦ h ▸ containedIn_self T⟩
  | m + 2, T, T' => by
    let d := (stepBottomEquiv m).symm T
    let d' := (stepBottomEquiv m).symm T'
    have hval' : T'.val = .step (.branching d'.1.1.1 d'.1.1.2 d'.1.2) d'.2.val := by
      rw [← Equiv.apply_symm_apply (stepBottomEquiv m) T', val_stepBottomEquiv_apply]
    have ih : RtcnCoords.DisplaysTree d.2 d'.2.val ↔ d.2 = d'.2 :=
      containedIn_iff_eq d.2 d'.2
    rw [hval']; change RtcnCoords.DisplaysTree T _ ↔ T = T'
    rw [RtcnCoords.displaysTree_step_branching, ih]
    refine ⟨fun ⟨ha, hb, hup⟩ ↦ (stepBottomEquiv m).symm.injective
      (Prod.ext (Subtype.ext (Prod.ext ha hb)) hup), ?_⟩
    rintro rfl; exact ⟨rfl, rfl, rfl⟩

/-! ### 2. Per-Rank Decision Decomposition and Odd Double-Factorial Count -/

private abbrev botD {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2)) := (stepBottomEquiv m).symm T

/-- Distinctness side-conditions for a reticulation formed from `(c₁, c₂)` and `other`. -/
theorem hyb_ne_min_max {n : ℕ} {c₁ c₂ other : Fin n} (hc₁₂ : c₁ < c₂)
    (ho₁ : other ≠ c₁) (ho₂ : other ≠ c₂) (useRight : Bool) :
    let kept := if useRight then c₁ else c₂
    let hyb := if useRight then c₂ else c₁
    kept ≠ other ∧ hyb ≠ min kept other ∧ hyb ≠ max kept other := by
  refine ⟨by cases useRight; exacts [ho₂.symm, ho₁.symm], ?_, ?_⟩
  · rcases min_choice (if useRight then c₁ else c₂) other with h | h <;> rw [h] <;> cases useRight
    exacts [hc₁₂.ne, hc₁₂.ne', ho₁.symm, ho₂.symm]
  · rcases max_choice (if useRight then c₁ else c₂) other with h | h <;> rw [h] <;> cases useRight
    exacts [hc₁₂.ne, hc₁₂.ne', ho₁.symm, ho₂.symm]

/-- Construct a network on `m + 2` leaves displaying `T` from an upper network `N₀` and a
bottom-rank choice `RankContainmentChoice m`. -/
def buildContainedStep {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2))
    (N₀ : RtcnCoords (m + 1)) (ch : RankContainmentChoice m) :
    RtcnCoords (m + 2) :=
  let d := (stepBottomEquiv m).symm T
  match ch with
  | .inl () => .step (.branching d.1.1.1 d.1.1.2 d.1.2) N₀
  | .inr (i, useRight) =>
    let o := opIRemainingOrderIso d.1.1.1 d.1.1.2 d.1.2 i
    let kept := if useRight then d.1.1.1 else d.1.1.2
    let hyb := if useRight then d.1.1.2 else d.1.1.1
    let hne := hyb_ne_min_max d.1.2 o.2.1 o.2.2 useRight
    .step (.reticulation (min kept o.1) (max kept o.1) hyb (min_lt_max.mpr hne.1) hne.2.1 hne.2.2)
      (N₀.relabelLeaves (RtcnCoords.reticSuppressPerm kept hyb)⁻¹)

private lemma min_max_kept_hyb {n : ℕ} {c₁ c₂ : Fin n} (hc₁₂ : c₁ < c₂) (useRight : Bool) :
    min (if useRight then c₁ else c₂) (if useRight then c₂ else c₁) = c₁ ∧
      max (if useRight then c₁ else c₂) (if useRight then c₂ else c₁) = c₂ := by
  cases useRight
  · exact ⟨min_comm c₂ c₁ ▸ min_eq_left hc₁₂.le, max_comm c₂ c₁ ▸ max_eq_right hc₁₂.le⟩
  · exact ⟨min_eq_left hc₁₂.le, max_eq_right hc₁₂.le⟩

/-- `buildContainedStep` produces a network displaying `T` whenever `N₀` displays `d.2`. -/
theorem containedIn_buildContainedStep {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2))
    {N₀ : RtcnCoords (m + 1)}
    (hN₀ : ((stepBottomEquiv m).symm T).2.ContainedIn N₀) (ch : RankContainmentChoice m) :
    T.ContainedIn (buildContainedStep T N₀ ch) := by
  let d := (stepBottomEquiv m).symm T
  rcases ch with u | ⟨i, useRight⟩
  · cases u; exact ⟨rfl, rfl, hN₀⟩
  · change RtcnCoords.DisplaysTree T _
    dsimp only [buildContainedStep]; rw [RtcnCoords.displaysTree_step_reticulation]
    let o := opIRemainingOrderIso d.1.1.1 d.1.1.2 d.1.2 i
    let kept := if useRight then d.1.1.1 else d.1.1.2
    let hyb := if useRight then d.1.1.2 else d.1.1.1
    have hko := (hyb_ne_min_max d.1.2 o.2.1 o.2.2 useRight).1
    have hpair := min_max_kept_hyb d.1.2 useRight
    have hrelab :
        (N₀.relabelLeaves (RtcnCoords.reticSuppressPerm kept hyb)⁻¹).relabelLeaves
          (RtcnCoords.reticSuppressPerm kept hyb) = N₀ := by
      rw [← RtcnCoords.relabelLeaves_mul, mul_inv_cancel, RtcnCoords.relabelLeaves_one]
    rcases lt_or_gt_of_ne hko with hlt | hgt
    · left; rw [min_eq_left hlt.le]; exact ⟨hpair.1.symm, hpair.2.symm, hrelab.symm ▸ hN₀⟩
    · right; rw [max_eq_left hgt.le]; exact ⟨hpair.1.symm, hpair.2.symm, hrelab.symm ▸ hN₀⟩

private lemma pair_eq_min_max_cases {n : ℕ} {c₁ c₂ x c : Fin n}
    (h₁ : c₁ = min x c) (h₂ : c₂ = max x c) :
    (x = c₂ ∧ c = c₁) ∨ (x = c₁ ∧ c = c₂) := by
  rcases le_total x c with hle | hle
  · exact .inr ⟨(min_eq_left hle ▸ h₁).symm, (max_eq_right hle ▸ h₂).symm⟩
  · exact .inl ⟨(max_eq_left hle ▸ h₂).symm, (min_eq_right hle ▸ h₁).symm⟩

/-- When `{a, c} = {c₁, c₂}` for a reticulation `(a, b, c)`, `b` lies outside `{c₁, c₂}`. -/
theorem ne_pair_of_retic_left {n : ℕ} {c₁ c₂ a b c : Fin n} (hab : a < b)
    (hcb : c ≠ b) (h₁ : c₁ = min a c) (h₂ : c₂ = max a c) : b ≠ c₁ ∧ b ≠ c₂ := by
  rcases pair_eq_min_max_cases h₁ h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hcb.symm, hab.ne'⟩
  · exact ⟨hab.ne', hcb.symm⟩

/-- When `{b, c} = {c₁, c₂}` for a reticulation `(a, b, c)`, `a` lies outside `{c₁, c₂}`. -/
theorem ne_pair_of_retic_right {n : ℕ} {c₁ c₂ a b c : Fin n} (hab : a < b)
    (hca : c ≠ a) (h₁ : c₁ = min b c) (h₂ : c₂ = max b c) : a ≠ c₁ ∧ a ≠ c₂ := by
  rcases pair_eq_min_max_cases h₁ h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hca.symm, hab.ne⟩
  · exact ⟨hab.ne, hca.symm⟩

/-- Decode `N` displaying `T` into its upper network and bottom `RankContainmentChoice`. -/
def decodeContainedStep {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2)) :
    {N : RtcnCoords (m + 2) // T.ContainedIn N} →
      {N₀ : RtcnCoords (m + 1) //
        ((stepBottomEquiv m).symm T).2.ContainedIn N₀} × RankContainmentChoice m
  | ⟨.step (.branching _ _ _) upper, hN⟩ => (⟨upper, hN.2.2⟩, .inl ())
  | ⟨.step (.reticulation a b c hab hca hcb) upper, hN⟩ =>
    let d := (stepBottomEquiv m).symm T
    if hL : d.1.1.1 = min a c ∧ d.1.1.2 = max a c then
      have hup : d.2.ContainedIn (upper.relabelLeaves (RtcnCoords.reticSuppressPerm a c)) := by
        rcases hN with ⟨_, _, hu⟩ | ⟨hb₁, hb₂, _⟩
        · exact hu
        · exact False.elim (RtcnCoords.ne_min_or_ne_max_of_lt hab c
            ⟨hL.1.symm.trans hb₁, hL.2.symm.trans hb₂⟩)
      (⟨upper.relabelLeaves (RtcnCoords.reticSuppressPerm a c), hup⟩,
        .inr ((opIRemainingOrderIso d.1.1.1 d.1.1.2 d.1.2).symm
          ⟨b, ne_pair_of_retic_left hab hcb hL.1 hL.2⟩, decide (c = d.1.1.2)))
    else
      have hR : d.1.1.1 = min b c ∧ d.1.1.2 = max b c ∧
          d.2.ContainedIn (upper.relabelLeaves (RtcnCoords.reticSuppressPerm b c)) := by
        rcases hN with ⟨ha₁, ha₂, _⟩ | hR'
        · exact False.elim (hL ⟨ha₁, ha₂⟩)
        · exact hR'
      (⟨upper.relabelLeaves (RtcnCoords.reticSuppressPerm b c), hR.2.2⟩,
        .inr ((opIRemainingOrderIso d.1.1.1 d.1.1.2 d.1.2).symm
          ⟨a, ne_pair_of_retic_right hab hca hR.1 hR.2.1⟩, decide (c = d.1.1.2)))

private lemma decodeContainedStep_retic_left {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2))
    {a b c : Fin (m + 2)} (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b)
    (upper : RtcnCoords (m + 1))
    (hN : T.ContainedIn (.step (.reticulation a b c hab hca hcb) upper))
    (hL : (botD T).1.1.1 = min a c ∧ (botD T).1.1.2 = max a c) :
    (decodeContainedStep T ⟨.step (.reticulation a b c hab hca hcb) upper, hN⟩).1.val =
        upper.relabelLeaves (RtcnCoords.reticSuppressPerm a c) ∧
      (decodeContainedStep T ⟨.step (.reticulation a b c hab hca hcb) upper, hN⟩).2 =
        .inr ((opIRemainingOrderIso (botD T).1.1.1 (botD T).1.1.2 (botD T).1.2).symm
          ⟨b, ne_pair_of_retic_left hab hcb hL.1 hL.2⟩, decide (c = (botD T).1.1.2)) := by
  simp only [decodeContainedStep]; rw [dite_eq_left_of_eq_true (eq_true hL)]; exact ⟨rfl, rfl⟩

private lemma decodeContainedStep_retic_right {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2))
    {a b c : Fin (m + 2)} (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b)
    (upper : RtcnCoords (m + 1))
    (hN : T.ContainedIn (.step (.reticulation a b c hab hca hcb) upper))
    (hnL : ¬ ((botD T).1.1.1 = min a c ∧ (botD T).1.1.2 = max a c))
    (hR : (botD T).1.1.1 = min b c ∧ (botD T).1.1.2 = max b c) :
    (decodeContainedStep T ⟨.step (.reticulation a b c hab hca hcb) upper, hN⟩).1.val =
        upper.relabelLeaves (RtcnCoords.reticSuppressPerm b c) ∧
      (decodeContainedStep T ⟨.step (.reticulation a b c hab hca hcb) upper, hN⟩).2 =
        .inr ((opIRemainingOrderIso (botD T).1.1.1 (botD T).1.1.2 (botD T).1.2).symm
          ⟨a, ne_pair_of_retic_right hab hca hR.1 hR.2⟩, decide (c = (botD T).1.1.2)) := by
  simp only [decodeContainedStep]; rw [dite_eq_right_of_eq_false (eq_false hnL)]; exact ⟨rfl, rfl⟩

private lemma buildContainedStep_reconstruct {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2))
    {a b x y c : Fin (m + 2)} (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b)
    (upper : RtcnCoords (m + 1))
    (hx : (botD T).1.1.1 = min x c ∧ (botD T).1.1.2 = max x c)
    (hy : y ≠ (botD T).1.1.1 ∧ y ≠ (botD T).1.1.2) (hmin : min x y = a) (hmax : max x y = b) :
    buildContainedStep T (upper.relabelLeaves (RtcnCoords.reticSuppressPerm x c))
        (.inr ((opIRemainingOrderIso (botD T).1.1.1 (botD T).1.1.2 (botD T).1.2).symm ⟨y, hy⟩,
          decide (c = (botD T).1.1.2))) = .step (.reticulation a b c hab hca hcb) upper := by
  set c₁ := (botD T).1.1.1; set c₂ := (botD T).1.1.2; have hc₁₂ : c₁ < c₂ := (botD T).1.2
  have hoy : (opIRemainingOrderIso c₁ c₂ hc₁₂
      ((opIRemainingOrderIso c₁ c₂ hc₁₂).symm ⟨y, hy⟩)).1 = y := by rw [OrderIso.apply_symm_apply]
  have hrelab :
      (upper.relabelLeaves (RtcnCoords.reticSuppressPerm x c)).relabelLeaves
        (RtcnCoords.reticSuppressPerm x c)⁻¹ = upper := by
    rw [← RtcnCoords.relabelLeaves_mul, inv_mul_cancel, RtcnCoords.relabelLeaves_one]
  dsimp only [buildContainedStep, botD] at *; change RtcnCoords.step _ _ = _
  rcases pair_eq_min_max_cases hx.1 hx.2 with ⟨hx_eq, hc_eq⟩ | ⟨hx_eq, hc_eq⟩
  · have hdec : decide (c = c₂) = false := decide_eq_false (hc_eq ▸ hc₁₂.ne)
    congr 1
    · rw [hdec]; simp only [c₁, c₂, Bool.false_eq_true, ↓reduceIte, hoy, ← hx_eq, ← hc_eq, hmin,
        hmax]
    · rw [hdec]; simp only [c₁, c₂, Bool.false_eq_true, ↓reduceIte, ← hx_eq, ← hc_eq, hrelab]
  · have hdec : decide (c = c₂) = true := decide_eq_true hc_eq
    congr 1
    · rw [hdec]; simp only [c₁, c₂, ↓reduceIte, hoy, ← hx_eq, ← hc_eq, hmin, hmax]
    · rw [hdec]; simp only [c₁, c₂, ↓reduceIte, ← hx_eq, ← hc_eq, hrelab]

/-- Exact per-rank equivalence between ranked tree-child networks on `m + 2` leaves displaying `T`
and pairs `(N₀, ch)` of an upper displayed network and `ch : RankContainmentChoice m`. -/
def containedInStepEquiv {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2)) :
    {N : RtcnCoords (m + 2) // T.ContainedIn N} ≃
      {N₀ : RtcnCoords (m + 1) //
        ((stepBottomEquiv m).symm T).2.ContainedIn N₀} × RankContainmentChoice m where
  toFun := decodeContainedStep T
  invFun p := ⟨buildContainedStep T p.1.1 p.2, containedIn_buildContainedStep T p.1.2 p.2⟩
  left_inv := by
    rintro ⟨N, hN⟩; let d := (stepBottomEquiv m).symm T; rcases N with _ | ⟨ev, upper⟩
    cases ev with
    | branching a b hab =>
      rcases hN with ⟨ha, hb, _⟩
      apply Subtype.ext; dsimp only [decodeContainedStep, buildContainedStep]; subst ha hb; rfl
    | reticulation a b c hab hca hcb =>
      apply Subtype.ext
      change buildContainedStep T
        (decodeContainedStep T ⟨.step (.reticulation a b c hab hca hcb) upper, hN⟩).1.val
        (decodeContainedStep T ⟨.step (.reticulation a b c hab hca hcb) upper, hN⟩).2 = _
      by_cases hL : d.1.1.1 = min a c ∧ d.1.1.2 = max a c
      · rcases decodeContainedStep_retic_left T hab hca hcb upper hN hL with ⟨hfst, hsnd⟩
        rw [hfst, hsnd]
        exact buildContainedStep_reconstruct T hab hca hcb upper hL
          (ne_pair_of_retic_left hab hcb hL.1 hL.2) (min_eq_left hab.le) (max_eq_right hab.le)
      · have hR : d.1.1.1 = min b c ∧ d.1.1.2 = max b c := by
          rcases hN with ⟨ha₁, ha₂, _⟩ | ⟨hb₁, hb₂, _⟩
          · exact False.elim (hL ⟨ha₁, ha₂⟩)
          · exact ⟨hb₁, hb₂⟩
        rcases decodeContainedStep_retic_right T hab hca hcb upper hN hL hR with ⟨hfst, hsnd⟩
        rw [hfst, hsnd]
        exact buildContainedStep_reconstruct T hab hca hcb upper hR
          (ne_pair_of_retic_right hab hca hR.1 hR.2)
          ((min_comm b a).trans (min_eq_left hab.le)) ((max_comm b a).trans (max_eq_right hab.le))
  right_inv := by
    rintro ⟨⟨N₀, hN₀⟩, u | ⟨i, useRight⟩⟩
    · cases u; rfl
    · let d := (stepBottomEquiv m).symm T
      let o := opIRemainingOrderIso d.1.1.1 d.1.1.2 d.1.2 i
      let kept := if useRight then d.1.1.1 else d.1.1.2
      let hyb := if useRight then d.1.1.2 else d.1.1.1
      let hne := hyb_ne_min_max d.1.2 o.2.1 o.2.2 useRight
      have hpair := min_max_kept_hyb d.1.2 useRight
      have hdec : decide (hyb = d.1.1.2) = useRight := by
        cases useRight; exacts [decide_eq_false d.1.2.ne, decide_eq_true rfl]
      have hrelab :
          (N₀.relabelLeaves (RtcnCoords.reticSuppressPerm kept hyb)⁻¹).relabelLeaves
            (RtcnCoords.reticSuppressPerm kept hyb) = N₀ := by
        rw [← RtcnCoords.relabelLeaves_mul, mul_inv_cancel, RtcnCoords.relabelLeaves_one]
      let up := N₀.relabelLeaves (RtcnCoords.reticSuppressPerm kept hyb)⁻¹
      let hBuilt := containedIn_buildContainedStep T hN₀ (.inr (i, useRight))
      rcases lt_or_gt_of_ne hne.1 with hlt | hgt
      · have hL : d.1.1.1 = min (min kept o.1) hyb ∧ d.1.1.2 = max (min kept o.1) hyb := by
          rw [min_eq_left hlt.le]; exact ⟨hpair.1.symm, hpair.2.symm⟩
        rcases decodeContainedStep_retic_left T (min_lt_max.mpr hne.1) hne.2.1 hne.2.2 up hBuilt hL
          with ⟨hfst, hsnd⟩
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (decodeContainedStep T ⟨.step (.reticulation _ _ _ _ _ _) up, hBuilt⟩).1.val = N₀
          rw [hfst, min_eq_left hlt.le]; exact hrelab
        · change (decodeContainedStep T ⟨.step (.reticulation _ _ _ _ _ _) up, hBuilt⟩).2 = _
          rw [hsnd, hdec]
          have hsub : (⟨max kept o.1,
              ne_pair_of_retic_left (min_lt_max.mpr hne.1) hne.2.2 hL.1 hL.2⟩ :
              {x : Fin (m + 2) // x ≠ d.1.1.1 ∧ x ≠ d.1.1.2}) = o :=
            Subtype.ext (max_eq_right hlt.le)
          rw [hsub, OrderIso.symm_apply_apply]
      · have hR : d.1.1.1 = min (max kept o.1) hyb ∧ d.1.1.2 = max (max kept o.1) hyb := by
          rw [max_eq_left hgt.le]; exact ⟨hpair.1.symm, hpair.2.symm⟩
        have hnL : ¬ (d.1.1.1 = min (min kept o.1) hyb ∧ d.1.1.2 = max (min kept o.1) hyb) :=
          fun hL ↦ RtcnCoords.ne_min_or_ne_max_of_lt (min_lt_max.mpr hne.1) hyb
            ⟨hL.1.symm.trans hR.1, hL.2.symm.trans hR.2⟩
        rcases decodeContainedStep_retic_right T (min_lt_max.mpr hne.1) hne.2.1 hne.2.2 up hBuilt
          hnL hR with ⟨hfst, hsnd⟩
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (decodeContainedStep T ⟨.step (.reticulation _ _ _ _ _ _) up, hBuilt⟩).1.val = N₀
          rw [hfst, max_eq_left hgt.le]; exact hrelab
        · change (decodeContainedStep T ⟨.step (.reticulation _ _ _ _ _ _) up, hBuilt⟩).2 = _
          rw [hsnd, hdec]
          have hsub : (⟨min kept o.1,
              ne_pair_of_retic_right (min_lt_max.mpr hne.1) hne.2.1 hR.1 hR.2⟩ :
              {x : Fin (m + 2) // x ≠ d.1.1.1 ∧ x ≠ d.1.1.2}) = o :=
            Subtype.ext (min_eq_right hgt.le)
          rw [hsub, OrderIso.symm_apply_apply]

/-- Evaluation of `(containedInStepEquiv T).symm` on `(N₀, ch)`. -/
theorem val_containedInStepEquiv_symm_apply {m : ℕ} (T : RtcnBinaryTreeCoords (m + 2))
    (N₀ : {N₀ : RtcnCoords (m + 1) // ((stepBottomEquiv m).symm T).2.ContainedIn N₀})
    (ch : RankContainmentChoice m) :
    ((containedInStepEquiv T).symm (N₀, ch)).val = buildContainedStep T N₀.1 ch := by rfl

/-- Top-down equivalence between ranked tree-child networks on `ℓ ≥ 1` leaves displaying `T` and
choice sequences `∀ k : Fin (ℓ - 1), RankContainmentChoice k.val` ordered from root (`k = 0`) to
bottom (`k = Fin.last (ℓ - 2)`). -/
def containedInEquivChoices :
    {ℓ : ℕ} → (hℓ : 1 ≤ ℓ) → (T : RtcnBinaryTreeCoords ℓ) →
      {N : RtcnCoords ℓ // T.ContainedIn N} ≃
        (∀ k : Fin (ℓ - 1), RankContainmentChoice k.val)
  | 0, hℓ, _ => absurd hℓ (by decide)
  | 1, _, _ =>
    { toFun := fun _ k ↦ k.elim0
      invFun := fun _ ↦ ⟨.single, trivial⟩
      left_inv := fun ⟨.single, _⟩ ↦ rfl
      right_inv := fun _ ↦ funext fun k ↦ k.elim0 }
  | m + 2, _, T =>
    (containedInStepEquiv T).trans <|
      (Equiv.prodCongr
        (containedInEquivChoices (Nat.le_add_left 1 m) ((stepBottomEquiv m).symm T).2)
        (Equiv.refl (RankContainmentChoice m))).trans (snocChoiceEquiv m)

/-- Exact recurrence for `containedInEquivChoices` on `m + 2` leaves. -/
theorem containedInEquivChoices_step (m : ℕ) (hℓ : 1 ≤ m + 2 := by omega)
    (T : RtcnBinaryTreeCoords (m + 2)) :
    containedInEquivChoices hℓ T =
      ((containedInStepEquiv T).trans <|
        (Equiv.prodCongr
          (containedInEquivChoices (Nat.le_add_left 1 m) ((stepBottomEquiv m).symm T).2)
          (Equiv.refl (RankContainmentChoice m))).trans (snocChoiceEquiv m)) := rfl

/-- The number of ranked tree-child networks on `ℓ ≥ 1` leaves containing a fixed ranked binary
tree `T` equals `(2 * ℓ - 3)‼`. -/
theorem card_containedIn {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (T : RtcnBinaryTreeCoords ℓ) :
    #{N : RtcnCoords ℓ | T.ContainedIn N} = (2 * ℓ - 3)‼ := by
  rw [← Fintype.card_subtype, Fintype.card_congr (containedInEquivChoices hℓ T),
    card_pi_rankContainmentChoice, show 2 * (ℓ - 1) - 1 = 2 * ℓ - 3 by omega]

/-- Specialization of `RtcnBinaryTreeCoords.card_containedIn` to `2 ≤ ℓ`, where `2 * ℓ - 3 ≥ 1`
avoids truncated subtraction on `ℕ`. -/
theorem card_containedIn_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (T : RtcnBinaryTreeCoords ℓ) :
    #{N : RtcnCoords ℓ | T.ContainedIn N} = (2 * ℓ - 3)‼ :=
  card_containedIn (by omega) T

/-- Explicit Section 4 tree-growth bijection between ranked tree-child networks on `ℓ ≥ 1` leaves
containing `T` and phylogenetic trees on `ℓ` leaves (`PhylogeneticTree (ℓ - 1)`). -/
def containedInEquivPhylogeneticTree {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (T : RtcnBinaryTreeCoords ℓ) :
    {N : RtcnCoords ℓ // T.ContainedIn N} ≃ PhylogeneticTree (ℓ - 1) :=
  (containedInEquivChoices hℓ T).trans <|
    (CanonicalGrowthTree.choicesEquiv (ℓ - 1)).trans
      (CanonicalGrowthTree.equivPhylogeneticTree (ℓ - 1))

/-- Definitional composition formula for `RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree`. -/
theorem containedInEquivPhylogeneticTree_def {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (T : RtcnBinaryTreeCoords ℓ) :
    containedInEquivPhylogeneticTree hℓ T =
      ((containedInEquivChoices hℓ T).trans <|
        (CanonicalGrowthTree.choicesEquiv (ℓ - 1)).trans
          (CanonicalGrowthTree.equivPhylogeneticTree (ℓ - 1))) := rfl

/-- Specialization of `RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree` to `2 ≤ ℓ`. -/
def containedInEquivPhylogeneticTreeOfTwoLe {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (T : RtcnBinaryTreeCoords ℓ) :
    {N : RtcnCoords ℓ // T.ContainedIn N} ≃ PhylogeneticTree (ℓ - 1) :=
  containedInEquivPhylogeneticTree (by omega) T

end RtcnBinaryTreeCoords

/-! ### 3. Canonical `PhylogeneticTree.RankedTreeChildNetwork` Headline Theorems -/

/-- Canonical ranked tree containment $T \sqsubset R$ between a canonical ranked binary tree
`T : CanonicalRankedBinaryTree ℓ` and a canonical ranked tree-child network
`R : RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`), defined via `canonicalBinaryTreeEquivCoords` and
`rtcnEquivCoords`. -/
noncomputable def CanonicalContainedIn {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : CanonicalRankedBinaryTree ℓ) (R : RankedTreeChildNetwork ℓ) : Prop :=
  (canonicalBinaryTreeEquivCoords hℓ T).ContainedIn (rtcnEquivCoords hℓ R)

/-- Definitional formula for `CanonicalContainedIn`. -/
theorem canonicalContainedIn_def {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : CanonicalRankedBinaryTree ℓ) (R : RankedTreeChildNetwork ℓ) :
    CanonicalContainedIn hℓ T R =
      (canonicalBinaryTreeEquivCoords hℓ T).ContainedIn (rtcnEquivCoords hℓ R) := rfl

/-- Decidability of `CanonicalContainedIn` inherited from `RtcnCoords.DisplaysTree`. -/
noncomputable instance instDecidableCanonicalContainedIn {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : CanonicalRankedBinaryTree ℓ) (R : RankedTreeChildNetwork ℓ) :
    Decidable (CanonicalContainedIn hℓ T R) :=
  inferInstanceAs
    (Decidable ((canonicalBinaryTreeEquivCoords hℓ T).ContainedIn (rtcnEquivCoords hℓ R)))

/-- Every canonical ranked binary tree is contained in itself viewed as a ranked tree-child
network. -/
theorem canonicalContainedIn_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (T : CanonicalRankedBinaryTree ℓ) :
    CanonicalContainedIn hℓ T T.val := by
  rw [canonicalContainedIn_def, ← val_canonicalBinaryTreeEquivCoords_apply hℓ T]
  exact RtcnBinaryTreeCoords.containedIn_self (canonicalBinaryTreeEquivCoords hℓ T)

/-- Between two canonical ranked binary trees, canonical containment holds if and only if they
are equal. -/
theorem canonicalContainedIn_iff_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T T' : CanonicalRankedBinaryTree ℓ) :
    CanonicalContainedIn hℓ T T'.val ↔ T = T' := by
  rw [canonicalContainedIn_def, ← val_canonicalBinaryTreeEquivCoords_apply hℓ T',
    RtcnBinaryTreeCoords.containedIn_iff_eq]
  exact (canonicalBinaryTreeEquivCoords hℓ).injective.eq_iff

/-- Explicit Section 4 bijection between canonical ranked tree-child networks on `ℓ ≥ 2` leaves
containing `T : CanonicalRankedBinaryTree ℓ` and phylogenetic trees on `ℓ` leaves
(`PhylogeneticTree (ℓ - 1)`). -/
noncomputable def canonicalContainedInEquivPhylogeneticTree {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : CanonicalRankedBinaryTree ℓ) :
    {R : RankedTreeChildNetwork ℓ // CanonicalContainedIn hℓ T R} ≃ PhylogeneticTree (ℓ - 1) :=
  ((rtcnEquivCoords hℓ).subtypeEquiv fun _ ↦ Iff.rfl).trans
    (RtcnBinaryTreeCoords.containedInEquivPhylogeneticTreeOfTwoLe hℓ
      (canonicalBinaryTreeEquivCoords hℓ T))

/-- The number of canonical ranked tree-child networks `R : RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`)
containing a fixed canonical ranked binary tree `T` equals `(2 * ℓ - 3)‼`. -/
theorem canonicalCard_containedIn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (T : CanonicalRankedBinaryTree ℓ) :
    #{R : RankedTreeChildNetwork ℓ | CanonicalContainedIn hℓ T R} = (2 * ℓ - 3)‼ := by
  rw [← Fintype.card_subtype, Fintype.card_congr (canonicalContainedInEquivPhylogeneticTree hℓ T),
    card_phylogeneticTree_sub_one_eq_doubleFactorial hℓ]

/-! ### 4. Concrete Network Benchmarks (Figure 3 and Figures 10–12) -/

namespace RtcnBinaryTreeCoords

/-- The `4`-leaf ranked binary tree `T` in the upper-left corner of Figure 3 (`allcase.pdf`). -/
def fig3Tree : RtcnBinaryTreeCoords 4 :=
  ⟨.step (.branching 0 1 (by decide))
    (.step (.branching 1 2 (by decide)) (.step (.branching 0 1 (by decide)) .single)), rfl⟩

/-- Exactly `15 = 5‼` ranked tree-child networks on `4` leaves contain `fig3Tree` (Figure 3). -/
theorem card_containedIn_fig3Tree :
    #{N : RtcnCoords 4 | fig3Tree.ContainedIn N} = 15 := by
  rw [card_containedIn (by decide) fig3Tree]; decide

/-- Non-tautology witness: bottom cherry `{1, 3}` does not contain `fig3Tree`. -/
theorem not_containedIn_fig3Tree_other :
    ¬ fig3Tree.ContainedIn
      (.step (.branching 0 2 (by decide))
        (.step (.branching 1 2 (by decide)) (.step (.branching 0 1 (by decide)) .single))) := by
  decide

/-- The `5`-leaf ranked binary tree `T` from Figure 10 (`reverse.pdf`). -/
def fig10Tree : RtcnBinaryTreeCoords 5 :=
  ⟨.step (.branching 1 2 (by decide))
    (.step (.branching 0 3 (by decide))
      (.step (.branching 0 1 (by decide)) (.step (.branching 0 1 (by decide)) .single))), rfl⟩

end RtcnBinaryTreeCoords

namespace RtcnCoords

/-- The `5`-leaf network `N` corresponding to Figures 10(b), 11 (`grow.pdf`), and 12 (`bijj.pdf`)
under canonical minimum-leaf lineage ordering (`{1, 5} < {2, 3}` at rank 2): at rank 2 (lineages
`{1,5}`, `{2,3}`, `4`), lineage `4` (`2`) attaches to the larger-index child `{2,3}` (`1`),
giving `.reticulation 0 2 1` (`useRight = true` in Figure 11, vs. `.reticulation 1 2 0` in the
planar midpoint drawing of `reverse.pdf`/`bijj.pdf` where `{2,3}` precedes `{1,5}`); at rank 4
(bottom), lineage `5` (`4`) attaches to the smaller-index child `2` (`1`), giving
`.reticulation 2 4 1` (`useRight = false`). -/
def fig10Network : RtcnCoords 5 :=
  .step (.reticulation 2 4 1 (by decide) (by decide) (by decide))
    (.step (.branching 0 3 (by decide))
      (.step (.reticulation 0 2 1 (by decide) (by decide) (by decide))
        (.step (.branching 0 1 (by decide)) .single)))

/-- `fig10Network` displays `fig10Tree` ($T \sqsubset N$). -/
theorem fig10Tree_containedIn_fig10Network :
    RtcnBinaryTreeCoords.fig10Tree.ContainedIn fig10Network := by decide

/-- Under `RtcnBinaryTreeCoords.containedInEquivChoices`, `(fig10Tree, fig10Network)` decodes to
the exact choice sequence `[.inl (), .inr (0, true), .inl (), .inr (2, false)]` of Figure 11
(`grow.pdf`). -/
theorem fig10_containedInEquivChoices :
    CanonicalGrowthTree.choicesEquiv 4
        (RtcnBinaryTreeCoords.containedInEquivChoices (by decide) RtcnBinaryTreeCoords.fig10Tree
          ⟨fig10Network, fig10Tree_containedIn_fig10Network⟩) =
      CanonicalGrowthTree.fig12GrowthTree := by
  decide

/-- Under `RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree`, `(fig10Tree, fig10Network)` maps
to the exact Figure 12 (`bijj.pdf`) phylogenetic tree `((1, (2, 3)), (4, 5))`
(`fig12PhylogeneticTree` in `GrowthTree.lean`). -/
theorem fig10_containedInEquivPhylogeneticTree :
    RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree (by decide)
        RtcnBinaryTreeCoords.fig10Tree ⟨fig10Network, fig10Tree_containedIn_fig10Network⟩ =
      fig12PhylogeneticTree := by
  decide

/-- Explicit canonical shape `((1, (2, 3)), (4, 5))` of the Figure 10–12 bijection image. -/
theorem fig10_containedInEquivPhylogeneticTree_val :
    (RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree (by decide)
        RtcnBinaryTreeCoords.fig10Tree ⟨fig10Network, fig10Tree_containedIn_fig10Network⟩).val =
      .branch (.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3)))
        (.branch (.leaf 4) (.leaf 5)) := by
  decide

end RtcnCoords

/-- Concrete canonical lift witness for Figure 10: `coordsBinaryTreeEquivCanonical` of `fig10Tree`
is canonically contained in `coordsEquivRtcn` of `fig10Network`. -/
theorem fig10_canonicalContainedIn :
    CanonicalContainedIn (by decide : 2 ≤ 5)
      (coordsBinaryTreeEquivCanonical (by decide) RtcnBinaryTreeCoords.fig10Tree)
      (coordsEquivRtcn (by decide) RtcnCoords.fig10Network) := by
  have hT : canonicalBinaryTreeEquivCoords (by decide : 2 ≤ 5)
      (coordsBinaryTreeEquivCanonical (by decide) RtcnBinaryTreeCoords.fig10Tree) =
      RtcnBinaryTreeCoords.fig10Tree := by
    ext1; simp
  rw [canonicalContainedIn_def, hT, rtcnEquivCoords_coordsEquivRtcn]
  exact RtcnCoords.fig10Tree_containedIn_fig10Network

end Papers.arxiv_2105_10137
