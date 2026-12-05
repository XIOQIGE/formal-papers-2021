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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ranked Tree-Child Network Coordinates, Leaf Relabeling, and Recursive Enumeration

This module formalizes the canonical bottom-up planar lineage-coordinate representation
`RtcnCoords` (`Section 1` and `Section 3`, line 226) of ranked tree-child networks (RTCNs), the
corresponding ranked binary tree coordinate subtype `RtcnBinaryTreeCoords`, the leaf-relabeling
symmetric group action, and the top-down recursive extension operations `(O-i)` and `(O-ii)` studied
by Caraceni, Fuchs, and Yu (`arXiv:2105.10137v2`).

In canonical planar lineage coordinates (`Section 3`, line 226), lineages just above event `i`
are ordered left-to-right from `1` to `ℓ - i` consistently with their order below the event
(identifying a branching parent with its smaller child and ignoring the hybrid child of a
reticulation). Thus a ranked tree-child network on `ℓ` leaves (`ℓ ≥ 1`) is represented inductively
from the single-lineage network by successively attaching bottom-most events `RtcnBottomEvent m`:
either a branching event merging two child lineages `a < b` into their parent lineage (identified
among the `m - 1` upper lineages via `b.succAbove` at the smaller child `a`), or a reticulation
event creating a hybrid child `c` from two parent lineages whose non-hybrid children are `a < b`
(with upper lineages ordered via `c.succAbove`). `CanonicalNetwork.lean` proves `RtcnCoords`
canonically equivalent to `PhylogeneticTree.RankedTreeChildNetwork`.

## Main declarations

- `finEquivIccOne`: order isomorphism `Fin m ≃o Finset.Icc 1 m` bridging `0`-based `Fin m` indices
  and `1`-based labels `{1, ..., m}`.
- `RtcnBottomEvent`, `RtcnBottomEvent.equivSum`, `RtcnBottomEvent.isReticulation`,
  `RtcnBottomEvent.isBranching`, `RtcnBottomEvent.card_eq_choose_add`,
  `RtcnBottomEvent.card_eq_choose_mul`, `RtcnBottomEvent.two_mul_card_eq`: bottom-most branching and
  reticulation events on `m` lineages and their exact enumeration.
- `RtcnCoords`, `RtcnCoords.stepBottomEquiv`, `RtcnCoords.numReticulations`,
  `RtcnCoords.numBranchingEvents`, `RtcnCoords.numBranchingEvents_add_numReticulations`,
  `RtcnCoords.one_le_numBranchingEvents`, `RtcnCoords.numReticulations_le`, `RtcnCoords.profile`,
  `RtcnCoords.profile_last_eq_zero`, `RtcnCoords.sum_profile_eq_numReticulations`: canonical
  bottom-up planar lineage-coordinate representation of ranked tree-child networks and bottom-up
  event profiles.
- `RtcnBinaryTreeCoords`, `RtcnBinaryTreeCoords.stepBottomEquiv`,
  `RtcnBinaryTreeCoords.two_pow_mul_card`, `RtcnBinaryTreeCoords.card_eq`: bottom-up coordinate
  representation of ranked binary trees (`numReticulations = 0`) and their exact count
  `ℓ!(ℓ - 1)!/2^{ℓ - 1}`.
- `RtcnCoords.relabelLeaves`, `RtcnCoords.relabelLeaves_one`, `RtcnCoords.relabelLeaves_mul`,
  `RtcnCoords.instMulActionPerm`, `RtcnCoords.relabelLeavesEquiv`: the left group action of
  `Equiv.Perm (Fin ℓ)` by leaf relabeling and its event-count and profile invariants.
- `cycleLastTo`, `opIRemainingOrderIso`, `opIIRemainingOrderIso`, `RtcnExtOp`, `RtcnExtOpIcc`,
  `RtcnExtOp.equivIcc`, `RtcnCoords.extStepEquiv`, `RtcnCoords.extStepIccEquiv`,
  `RtcnCoords.two_pow_mul_card`, `RtcnCoords.card_eq`: recursive extension operations `(O-i)` and
  `(O-ii)`, the recursive bijection from `ℓ` to `ℓ + 1` leaves, and the closed-form count
  `ℓ!(ℓ - 1)!^2 / 2^{ℓ - 1}`.

## Source correspondence

- `bijection-RTCN-rev.tex` (`arXiv:2105.10137v2`):
  - Section 1 (``, ``, lines 58–100): `RtcnBottomEvent`, `RtcnCoords`,
    `RtcnBinaryTreeCoords`, `RtcnBinaryTreeCoords.two_pow_mul_card`,
    `RtcnBinaryTreeCoords.card_eq`, `RtcnCoords.card_three_numReticulations_eq_one`.
  - Section 2 (``, ``, ``, lines 120–158):
    `RtcnExtOp`, `RtcnExtOpIcc`, `opIRemainingOrderIso`, `opIIRemainingOrderIso`,
    `RtcnCoords.extStepEquiv`, `RtcnCoords.extStepIccEquiv`, `RtcnCoords.two_pow_mul_card`,
    `RtcnCoords.card_eq`.
  - Section 3 (``, ``, lines 220–227):
    `RtcnCoords` canonical bottom-up planar lineage coordinates (line 226), `RtcnCoords.profile`,
    `RtcnCoords.profile_last_eq_zero`, `RtcnCoords.sum_profile_eq_numReticulations`.

## Formalization Notes

None. All definitions and theorems in this module are proved unconditionally in Lean with standard
Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

open scoped Finset

/-! ### 1. Order-Consistent 1-Based Label Bridge -/

/-- Order isomorphism between `0`-based indices `Fin m` and `1`-based labels `Finset.Icc 1 m`,
mapping `i` to `i.val + 1`. -/
def finEquivIccOne (m : ℕ) : Fin m ≃o Finset.Icc 1 m where
  toFun i := ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨(x : ℕ) - 1, by have := Finset.mem_Icc.mp x.2; omega⟩
  left_inv _ := Fin.ext rfl
  right_inv x := Subtype.ext (by have := Finset.mem_Icc.mp x.2; dsimp; omega)
  map_rel_iff' := by
    intro i j
    change i.val + 1 ≤ j.val + 1 ↔ i.val ≤ j.val
    omega

/-- Explicit forward evaluation of `finEquivIccOne`. -/
theorem finEquivIccOne_apply {m : ℕ} (i : Fin m) :
    finEquivIccOne m i = ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ :=
  rfl

/-- Explicit inverse evaluation of `finEquivIccOne`. -/
theorem finEquivIccOne_symm_apply {m : ℕ} (x : Finset.Icc 1 m) :
    (finEquivIccOne m).symm x = ⟨(x : ℕ) - 1, by have := Finset.mem_Icc.mp x.2; omega⟩ :=
  rfl

/-- Underlying natural-number value of `finEquivIccOne m i`. -/
@[simp, grind =]
theorem coe_finEquivIccOne_apply {m : ℕ} (i : Fin m) :
    ((finEquivIccOne m i : Finset.Icc 1 m) : ℕ) = i.val + 1 :=
  rfl

/-- Underlying `Fin m` value of `(finEquivIccOne m).symm x`. -/
@[simp, grind =]
theorem val_finEquivIccOne_symm_apply {m : ℕ} (x : Finset.Icc 1 m) :
    ((finEquivIccOne m).symm x).val = (x : ℕ) - 1 :=
  rfl

/-! ### 2. Bottom-Most Lineage Events -/

/-- A bottom-most evolutionary event producing `m` ordered child lineages `Fin m` from `m - 1`
upper lineages: either a binary branching event merging child lineages `a < b`, or a reticulation
event with non-hybrid child lineages `a < b` and hybrid child lineage `c ∉ {a, b}`. -/
inductive RtcnBottomEvent (m : ℕ) : Type where
  | branching (a b : Fin m) (hab : a < b) : RtcnBottomEvent m
  | reticulation (a b c : Fin m) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
      RtcnBottomEvent m
  deriving DecidableEq

namespace RtcnBottomEvent

/-- Decomposition of `RtcnBottomEvent m` into strictly ordered pairs (branching events) and triples
with `a < b` and `c ∉ {a, b}` (reticulation events). -/
def equivSum (m : ℕ) :
    RtcnBottomEvent m ≃
      {p : Fin m × Fin m // p.1 < p.2} ⊕
        {t : Fin m × Fin m × Fin m // t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1} where
  toFun
    | .branching a b hab => Sum.inl ⟨(a, b), hab⟩
    | .reticulation a b c hab hca hcb => Sum.inr ⟨(a, b, c), hab, hca, hcb⟩
  invFun
    | Sum.inl ⟨(a, b), hab⟩ => .branching a b hab
    | Sum.inr ⟨(a, b, c), hab, hca, hcb⟩ => .reticulation a b c hab hca hcb
  left_inv
    | .branching .. => rfl
    | .reticulation .. => rfl
  right_inv
    | Sum.inl ⟨(_, _), _⟩ => rfl
    | Sum.inr ⟨(_, _, _), _, _, _⟩ => rfl

@[simp, grind =]
theorem equivSum_branching {m : ℕ} (a b : Fin m) (hab : a < b) :
    equivSum m (.branching a b hab) = Sum.inl ⟨(a, b), hab⟩ :=
  rfl

@[simp, grind =]
theorem equivSum_reticulation {m : ℕ} (a b c : Fin m) (hab : a < b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    equivSum m (.reticulation a b c hab hca hcb) = Sum.inr ⟨(a, b, c), hab, hca, hcb⟩ :=
  rfl

@[simp, grind =]
theorem equivSum_symm_inl {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2}) :
    (equivSum m).symm (Sum.inl p) = .branching p.1.1 p.1.2 p.2 :=
  rfl

@[simp, grind =]
theorem equivSum_symm_inr {m : ℕ}
    (t : {t : Fin m × Fin m × Fin m // t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1}) :
    (equivSum m).symm (Sum.inr t) =
      .reticulation t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 :=
  rfl

/-- Finite-type structure on `RtcnBottomEvent m` induced by `RtcnBottomEvent.equivSum`. -/
instance instFintype (m : ℕ) : Fintype (RtcnBottomEvent m) :=
  Fintype.ofEquiv _ (equivSum m).symm

/-- No bottom event exists on `0` lineages. -/
instance instIsEmptyZero : IsEmpty (RtcnBottomEvent 0) :=
  ⟨fun
    | .branching a .. => a.elim0
    | .reticulation a .. => a.elim0⟩

/-- No bottom event exists on `1` lineage because every event requires `a < b` in `Fin 1`. -/
instance instIsEmptyOne : IsEmpty (RtcnBottomEvent 1) :=
  ⟨fun
    | .branching a b hab => by omega
    | .reticulation a b _ hab _ _ => by omega⟩

/-- On `2` lineages, the unique bottom event is the branching event merging `0` and `1`. -/
instance instUniqueTwo : Unique (RtcnBottomEvent 2) where
  default := .branching 0 1 (by decide)
  uniq := fun
    | .branching a b hab => by
      have ha : a = 0 := by ext; omega
      have hb : b = 1 := by ext; omega
      subst ha hb
      rfl
    | .reticulation a b c hab hca hcb => by
      have ha : a.val = 0 := by omega
      have hb : b.val = 1 := by omega
      rcases ( by omega : c.val = 0 ∨ c.val = 1 ) with hc | hc
      · exact False.elim (hca (Fin.ext (hc.trans ha.symm)))
      · exact False.elim (hcb (Fin.ext (hc.trans hb.symm)))

/-- Boolean indicator of whether a bottom event is a reticulation event. -/
def isReticulation {m : ℕ} : RtcnBottomEvent m → Bool
  | .branching .. => false
  | .reticulation .. => true

/-- Boolean indicator of whether a bottom event is a branching event. -/
def isBranching {m : ℕ} : RtcnBottomEvent m → Bool
  | .branching .. => true
  | .reticulation .. => false

@[simp, grind =]
theorem isReticulation_branching {m : ℕ} (a b : Fin m) (hab : a < b) :
    (branching a b hab).isReticulation = false :=
  rfl

@[simp, grind =]
theorem isReticulation_reticulation {m : ℕ} (a b c : Fin m) (hab : a < b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    (reticulation a b c hab hca hcb).isReticulation = true :=
  rfl

@[simp, grind =]
theorem isBranching_branching {m : ℕ} (a b : Fin m) (hab : a < b) :
    (branching a b hab).isBranching = true :=
  rfl

@[simp, grind =]
theorem isBranching_reticulation {m : ℕ} (a b c : Fin m) (hab : a < b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    (reticulation a b c hab hca hcb).isBranching = false :=
  rfl

theorem isBranching_eq_not_isReticulation {m : ℕ} (ev : RtcnBottomEvent m) :
    ev.isBranching = !ev.isReticulation := by
  cases ev <;> rfl

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

private lemma card_lt_pairs (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
  let swapLt : {p : Fin m × Fin m // p.1 < p.2} ≃ {p : Fin m × Fin m // p.2 < p.1} :=
    { toFun := fun ⟨(a, b), h⟩ ↦ ⟨(b, a), h⟩
      invFun := fun ⟨(a, b), h⟩ ↦ ⟨(b, a), h⟩
      left_inv := fun ⟨(_, _), _⟩ ↦ rfl
      right_inv := fun ⟨(_, _), _⟩ ↦ rfl }
  let diagEquiv : Fin m ≃ {p : Fin m × Fin m // p.1 = p.2} :=
    { toFun := fun a ↦ ⟨(a, a), rfl⟩
      invFun := fun ⟨(a, _), _⟩ ↦ a
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨(_, _), h⟩ ↦ by cases h; rfl }
  let triEquiv :
      ({p : Fin m × Fin m // p.1 < p.2} ⊕ {p : Fin m × Fin m // p.2 < p.1}) ⊕
        {p : Fin m × Fin m // p.1 = p.2} ≃ Fin m × Fin m :=
    { toFun := fun
        | Sum.inl (Sum.inl p) => p.1
        | Sum.inl (Sum.inr p) => p.1
        | Sum.inr p => p.1
      invFun := fun p ↦
        if hlt : p.1 < p.2 then Sum.inl (Sum.inl ⟨p, hlt⟩)
        else if hgt : p.2 < p.1 then Sum.inl (Sum.inr ⟨p, hgt⟩)
        else Sum.inr ⟨p, le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)⟩
      left_inv := fun
        | Sum.inl (Sum.inl ⟨p, h⟩) => by simp [h]
        | Sum.inl (Sum.inr ⟨p, h⟩) => by simp [lt_asymm h, h]
        | Sum.inr ⟨p, h⟩ => by simp [h]
      right_inv := fun p ↦ by
        by_cases hlt : p.1 < p.2
        · simp [hlt]
        · by_cases hgt : p.2 < p.1 <;> simp [hlt, hgt] }
  have htri := Fintype.card_congr triEquiv
  rw [Fintype.card_sum, Fintype.card_sum, ← Fintype.card_congr swapLt,
    ← Fintype.card_congr diagEquiv, Fintype.card_prod, Fintype.card_fin] at htri
  have hch := two_mul_choose_two m
  have hsq : m * (m - 1) + m = m * m := by
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

private lemma card_ne_pair {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    Fintype.card {c : Fin m // c ≠ a ∧ c ≠ b} = m - 2 := by
  have heq :
      (Finset.univ.filter fun c : Fin m ↦ c ≠ a ∧ c ≠ b) =
        (Finset.univ.erase a).erase b := by
    ext c
    simp [and_comm]
  rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,
    Finset.mem_univ b⟩), Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  omega

private lemma card_retic_triples (m : ℕ) :
    Fintype.card {t : Fin m × Fin m × Fin m // t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1} =
      m.choose 2 * (m - 2) := by
  let sigmaEquiv :
      {t : Fin m × Fin m × Fin m // t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1} ≃
        Σ p : {p : Fin m × Fin m // p.1 < p.2}, {c : Fin m // c ≠ p.1.1 ∧ c ≠ p.1.2} :=
    { toFun := fun ⟨(a, b, c), hab, hca, hcb⟩ ↦ ⟨⟨(a, b), hab⟩, ⟨c, hca, hcb⟩⟩
      invFun := fun ⟨⟨(a, b), hab⟩, ⟨c, hca, hcb⟩⟩ ↦ ⟨(a, b, c), hab, hca, hcb⟩
      left_inv := fun ⟨(_, _, _), _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨(_, _), _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr sigmaEquiv, Fintype.card_sigma]
  have hconst :
      ∀ p : {p : Fin m × Fin m // p.1 < p.2},
        Fintype.card {c : Fin m // c ≠ p.1.1 ∧ c ≠ p.1.2} = m - 2 :=
    fun p ↦ card_ne_pair p.2.ne
  simp [hconst, card_lt_pairs]

/-- The number of bottom events on `m` lineages is `m.choose 2` branching events plus
`m.choose 2 * (m - 2)` reticulation events. -/
theorem card_eq_choose_add (m : ℕ) :
    Fintype.card (RtcnBottomEvent m) = m.choose 2 + m.choose 2 * (m - 2) := by
  rw [Fintype.card_congr (equivSum m), Fintype.card_sum, card_lt_pairs, card_retic_triples]

/-- For `2 ≤ m`, the number of bottom events on `m` lineages factors as `m.choose 2 * (m - 1)`. -/
theorem card_eq_choose_mul {m : ℕ} (hm : 2 ≤ m) :
    Fintype.card (RtcnBottomEvent m) = m.choose 2 * (m - 1) := by
  rw [card_eq_choose_add]
  have hm1 : 1 + (m - 2) = m - 1 := by omega
  calc
    m.choose 2 + m.choose 2 * (m - 2) = m.choose 2 * (1 + (m - 2)) := by ring
    _ = m.choose 2 * (m - 1) := by rw [hm1]

/-- Division-free form `2 * card (RtcnBottomEvent m) = m * (m - 1) ^ 2` for `1 ≤ m`. -/
theorem two_mul_card_eq {m : ℕ} (hm : 1 ≤ m) :
    2 * Fintype.card (RtcnBottomEvent m) = m * (m - 1) ^ 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · rw [card_eq_choose_mul hm2]
    calc
      2 * (m.choose 2 * (m - 1)) = (2 * m.choose 2) * (m - 1) := by ring
      _ = m * (m - 1) * (m - 1) := by rw [two_mul_choose_two]
      _ = m * (m - 1) ^ 2 := by ring

end RtcnBottomEvent

/-! ### 3. Canonical Bottom-Up Lineage Coordinates for RTCNs and Ranked Binary Trees -/

/-- Canonical bottom-up planar lineage-coordinate representation (`Section 3`, line 226) of a
ranked tree-child network on `ℓ` leaves (`Fin ℓ`), built inductively from `single` by attaching
bottom-most events `RtcnBottomEvent`; `CanonicalNetwork.lean` proves `RtcnCoords` canonically
equivalent to `PhylogeneticTree.RankedTreeChildNetwork`. -/
inductive RtcnCoords : ℕ → Type where
  | single : RtcnCoords 1
  | step {ℓ : ℕ} (ev : RtcnBottomEvent (ℓ + 2)) (upper : RtcnCoords (ℓ + 1)) : RtcnCoords (ℓ + 2)
  deriving DecidableEq

namespace RtcnCoords

/-- Canonical decomposition of a bottom-up RTCN coordinate `RtcnCoords (ℓ + 2)` into its
bottom-most event and its upper coordinate `RtcnCoords (ℓ + 1)`. -/
def stepBottomEquiv (ℓ : ℕ) :
    RtcnBottomEvent (ℓ + 2) × RtcnCoords (ℓ + 1) ≃ RtcnCoords (ℓ + 2) where
  toFun p := .step p.1 p.2
  invFun
    | .step ev upper => (ev, upper)
  left_inv
    | (_, _) => rfl
  right_inv
    | .step _ _ => rfl

@[simp, grind =]
theorem stepBottomEquiv_apply (ℓ : ℕ) (p : RtcnBottomEvent (ℓ + 2) × RtcnCoords (ℓ + 1)) :
    stepBottomEquiv ℓ p = .step p.1 p.2 :=
  rfl

@[simp, grind =]
theorem stepBottomEquiv_symm_apply (ℓ : ℕ) (ev : RtcnBottomEvent (ℓ + 2))
    (upper : RtcnCoords (ℓ + 1)) :
    (stepBottomEquiv ℓ).symm (.step ev upper) = (ev, upper) :=
  rfl

/-- No bottom-up RTCN coordinate has `0` leaves. -/
instance instIsEmptyZero : IsEmpty (RtcnCoords 0) :=
  ⟨fun N ↦ by nomatch N⟩

/-- Unique bottom-up RTCN coordinate on `1` leaf. -/
instance instUniqueOne : Unique (RtcnCoords 1) where
  default := .single
  uniq
    | .single => rfl

/-- Unique bottom-up RTCN coordinate on `2` leaves (a single branching cherry). -/
instance instUniqueTwo : Unique (RtcnCoords 2) where
  default := .step (default : RtcnBottomEvent 2) .single
  uniq
    | .step ev upper => by
      rw [@Unique.eq_default (RtcnBottomEvent 2) _ ev, @Unique.eq_default (RtcnCoords 1) _ upper]
      rfl

/-- Finite-type structure on `RtcnCoords ℓ` defined recursively via `stepBottomEquiv`. -/
instance instFintype : (ℓ : ℕ) → Fintype (RtcnCoords ℓ)
  | 0 => Fintype.ofIsEmpty
  | 1 => inferInstance
  | ℓ + 2 =>
    let _ := instFintype (ℓ + 1)
    Fintype.ofEquiv _ (stepBottomEquiv ℓ)

/-- On `3` leaves there exist distinct bottom-up RTCN coordinates. -/
instance instNontrivialThree : Nontrivial (RtcnCoords 3) :=
  ⟨⟨.step (.branching 0 1 (by decide)) (default : RtcnCoords 2),
    .step (.branching 0 2 (by decide)) (default : RtcnCoords 2),
    fun h ↦ by injection h with _ hev _; cases hev⟩⟩

/-- Total number of reticulation events in a bottom-up RTCN coordinate. -/
def numReticulations : {ℓ : ℕ} → RtcnCoords ℓ → ℕ
  | _, .single => 0
  | _, .step ev upper => (if ev.isReticulation then 1 else 0) + upper.numReticulations

/-- Total number of branching events in a bottom-up RTCN coordinate. -/
def numBranchingEvents : {ℓ : ℕ} → RtcnCoords ℓ → ℕ
  | _, .single => 0
  | _, .step ev upper => (if ev.isBranching then 1 else 0) + upper.numBranchingEvents

@[simp, grind =]
theorem numReticulations_single : (single : RtcnCoords 1).numReticulations = 0 :=
  rfl

@[simp, grind =]
theorem numReticulations_step {ℓ : ℕ} (ev : RtcnBottomEvent (ℓ + 2))
    (upper : RtcnCoords (ℓ + 1)) :
    (step ev upper).numReticulations =
      (if ev.isReticulation then 1 else 0) + upper.numReticulations :=
  rfl

theorem numReticulations_step_branching {ℓ : ℕ} (a b : Fin (ℓ + 2)) (hab : a < b)
    (upper : RtcnCoords (ℓ + 1)) :
    (step (.branching a b hab) upper).numReticulations = upper.numReticulations := by
  simp

theorem numReticulations_step_reticulation {ℓ : ℕ} (a b c : Fin (ℓ + 2)) (hab : a < b)
    (hca : c ≠ a) (hcb : c ≠ b) (upper : RtcnCoords (ℓ + 1)) :
    (step (.reticulation a b c hab hca hcb) upper).numReticulations =
      1 + upper.numReticulations := by
  simp

@[simp, grind =]
theorem numBranchingEvents_single : (single : RtcnCoords 1).numBranchingEvents = 0 :=
  rfl

@[simp, grind =]
theorem numBranchingEvents_step {ℓ : ℕ} (ev : RtcnBottomEvent (ℓ + 2))
    (upper : RtcnCoords (ℓ + 1)) :
    (step ev upper).numBranchingEvents =
      (if ev.isBranching then 1 else 0) + upper.numBranchingEvents :=
  rfl

theorem numBranchingEvents_step_branching {ℓ : ℕ} (a b : Fin (ℓ + 2)) (hab : a < b)
    (upper : RtcnCoords (ℓ + 1)) :
    (step (.branching a b hab) upper).numBranchingEvents = 1 + upper.numBranchingEvents := by
  simp

theorem numBranchingEvents_step_reticulation {ℓ : ℕ} (a b c : Fin (ℓ + 2)) (hab : a < b)
    (hca : c ≠ a) (hcb : c ≠ b) (upper : RtcnCoords (ℓ + 1)) :
    (step (.reticulation a b c hab hca hcb) upper).numBranchingEvents =
      upper.numBranchingEvents := by
  simp

/-- Every `N : RtcnCoords ℓ` on `ℓ ≥ 1` leaves has exactly `ℓ - 1` total events partitioned into
branching and reticulation events. -/
theorem numBranchingEvents_add_numReticulations {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (N : RtcnCoords ℓ) :
    N.numBranchingEvents + N.numReticulations = ℓ - 1 := by
  revert N
  refine Nat.le_induction ?_ ?_ ℓ hℓ
  · intro N
    cases N
    rfl
  · intro m hm ih N
    obtain _ | k := m
    · omega
    · cases N with
      | step ev upper =>
        have hih := ih upper
        cases ev <;> simp <;> omega

/-- Every `N : RtcnCoords ℓ` on `ℓ ≥ 2` leaves has at least one branching event (including the
top-most root event). -/
theorem one_le_numBranchingEvents {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    1 ≤ N.numBranchingEvents := by
  revert N
  refine Nat.le_induction ?_ ?_ ℓ hℓ
  · intro N
    cases N with
    | step ev upper =>
      rw [@Unique.eq_default (RtcnBottomEvent 2) _ ev, @Unique.eq_default (RtcnCoords 1) _ upper]
      decide
  · intro m hm ih N
    obtain _ | _ | k := m
    · omega
    · omega
    · cases N with
      | step ev upper =>
        have hih := ih upper
        simp only [numBranchingEvents_step]
        omega

/-- Every `N : RtcnCoords ℓ` on `ℓ ≥ 2` leaves has at most `ℓ - 2` reticulation events. -/
theorem numReticulations_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    N.numReticulations ≤ ℓ - 2 := by
  have hsum := N.numBranchingEvents_add_numReticulations (by omega)
  have hb := N.one_le_numBranchingEvents hℓ
  omega

/-- Bottom-up event profile `(q_0, ..., q_{ℓ - 2}) : Fin (ℓ - 1) → Fin 2` of `N : RtcnCoords ℓ`,
equal to `0` at branching events and `1` at reticulation events. -/
def profile : {ℓ : ℕ} → RtcnCoords ℓ → Fin (ℓ - 1) → Fin 2
  | _, .single, i => i.elim0
  | _, .step ev upper, i =>
    Fin.cases (if ev.isReticulation then 1 else 0) upper.profile i

@[simp, grind =]
theorem profile_step_zero {ℓ : ℕ} (ev : RtcnBottomEvent (ℓ + 2)) (upper : RtcnCoords (ℓ + 1)) :
    (step ev upper).profile (0 : Fin (ℓ + 1)) = if ev.isReticulation then 1 else 0 :=
  rfl

@[simp, grind =]
theorem profile_step_succ {ℓ : ℕ} (ev : RtcnBottomEvent (ℓ + 2))
    (upper : RtcnCoords (ℓ + 1)) (i : Fin ℓ) :
    (step ev upper).profile i.succ = upper.profile i :=
  rfl

/-- The top-most event `Fin.last m` of any `N : RtcnCoords (m + 2)` is a branching event
(`profile = 0`). -/
@[simp, grind =]
theorem profile_finLast {m : ℕ} (N : RtcnCoords (m + 2)) :
    N.profile (Fin.last m) = 0 := by
  induction m with
  | zero =>
    cases N with
    | step ev upper =>
      rw [@Unique.eq_default (RtcnBottomEvent 2) _ ev]
      rfl
  | succ k ih =>
    cases N with
    | step ev upper =>
      rw [← Fin.succ_last, profile_step_succ]
      exact ih upper

/-- For `2 ≤ ℓ`, the last entry `q_{ℓ - 1}` (at index `ℓ - 2`) of `N.profile` equals `0` because
only two lineages remain at the root event. -/
theorem profile_last_eq_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    N.profile ⟨ℓ - 2, by omega⟩ = 0 := by
  obtain _ | _ | m := ℓ
  · omega
  · omega
  · exact profile_finLast N

/-- The sum of the entries of the bottom-up event profile equals `N.numReticulations`. -/
theorem sum_profile_eq_numReticulations {ℓ : ℕ} (N : RtcnCoords ℓ) :
    (∑ i : Fin (ℓ - 1), (N.profile i).val) = N.numReticulations := by
  induction N with
  | single => rfl
  | @step m ev upper ih =>
    have ih' : (∑ i : Fin m, (upper.profile i).val) = upper.numReticulations := ih
    change (∑ i : Fin (m + 1), ((step ev upper).profile i).val) = (step ev upper).numReticulations
    rw [Fin.sum_univ_succ, profile_step_zero]
    simp only [profile_step_succ, ih', numReticulations_step]
    cases ev.isReticulation <;> simp

end RtcnCoords

/-- Canonical bottom-up planar lineage-coordinate representation of a ranked binary tree on `ℓ`
leaves, defined as the subtype of `RtcnCoords ℓ` without reticulation events. -/
def RtcnBinaryTreeCoords (ℓ : ℕ) : Type :=
  {N : RtcnCoords ℓ // N.numReticulations = 0}

namespace RtcnBinaryTreeCoords

/-- Decidable equality on `RtcnBinaryTreeCoords ℓ`. -/
instance instDecidableEq (ℓ : ℕ) : DecidableEq (RtcnBinaryTreeCoords ℓ) :=
  inferInstanceAs (DecidableEq {N : RtcnCoords ℓ // N.numReticulations = 0})

/-- Finite-type structure on `RtcnBinaryTreeCoords ℓ`. -/
instance instFintype (ℓ : ℕ) : Fintype (RtcnBinaryTreeCoords ℓ) :=
  inferInstanceAs (Fintype {N : RtcnCoords ℓ // N.numReticulations = 0})

/-- Extensionality for `RtcnBinaryTreeCoords` via their underlying `RtcnCoords`. -/
@[ext]
theorem ext {ℓ : ℕ} {T₁ T₂ : RtcnBinaryTreeCoords ℓ} (h : T₁.val = T₂.val) : T₁ = T₂ :=
  Subtype.ext h

/-- No ranked binary tree coordinate has `0` leaves. -/
instance instIsEmptyZero : IsEmpty (RtcnBinaryTreeCoords 0) :=
  ⟨fun T ↦ IsEmpty.false T.val⟩

/-- Unique ranked binary tree coordinate on `1` leaf. -/
instance instUniqueOne : Unique (RtcnBinaryTreeCoords 1) where
  default := ⟨.single, rfl⟩
  uniq
    | ⟨.single, _⟩ => rfl

/-- Unique ranked binary tree coordinate on `2` leaves. -/
instance instUniqueTwo : Unique (RtcnBinaryTreeCoords 2) where
  default := ⟨(default : RtcnCoords 2), rfl⟩
  uniq
    | ⟨N, _⟩ => Subtype.ext (Unique.eq_default N)

/-- On `3` leaves there exist distinct ranked binary tree coordinates. -/
instance instNontrivialThree : Nontrivial (RtcnBinaryTreeCoords 3) :=
  ⟨⟨⟨.step (.branching 0 1 (by decide)) (default : RtcnCoords 2), rfl⟩,
    ⟨.step (.branching 0 2 (by decide)) (default : RtcnCoords 2), rfl⟩,
    fun h ↦ by injection congrArg Subtype.val h with _ hev _; cases hev⟩⟩

/-- Canonical decomposition of `RtcnBinaryTreeCoords (ℓ + 2)` into its bottom-most cherry `a < b`
and its upper coordinate in `RtcnBinaryTreeCoords (ℓ + 1)`. -/
def stepBottomEquiv (ℓ : ℕ) :
    {p : Fin (ℓ + 2) × Fin (ℓ + 2) // p.1 < p.2} × RtcnBinaryTreeCoords (ℓ + 1) ≃
      RtcnBinaryTreeCoords (ℓ + 2) where
  toFun p := ⟨.step (.branching p.1.1.1 p.1.1.2 p.1.2) p.2.val, by simp [p.2.2]⟩
  invFun
    | ⟨.step (.branching a b hab) upper, h⟩ =>
      (⟨(a, b), hab⟩, ⟨upper, by simpa using h⟩)
    | ⟨.step (.reticulation ..) _, h⟩ => absurd h (by simp)
  left_inv
    | (⟨(_, _), _⟩, ⟨_, _⟩) => rfl
  right_inv
    | ⟨.step (.branching ..) _, _⟩ => rfl
    | ⟨.step (.reticulation ..) _, h⟩ => absurd h (by simp)

@[simp, grind =]
theorem val_stepBottomEquiv_apply (ℓ : ℕ)
    (p : {p : Fin (ℓ + 2) × Fin (ℓ + 2) // p.1 < p.2} × RtcnBinaryTreeCoords (ℓ + 1)) :
    (stepBottomEquiv ℓ p).val = .step (.branching p.1.1.1 p.1.1.2 p.1.2) p.2.val :=
  rfl

@[simp, grind =]
theorem stepBottomEquiv_symm_apply (ℓ : ℕ) (a b : Fin (ℓ + 2)) (hab : a < b)
    (T : RtcnBinaryTreeCoords (ℓ + 1)) :
    (stepBottomEquiv ℓ).symm ⟨.step (.branching a b hab) T.val, by simp [T.2]⟩ =
      (⟨(a, b), hab⟩, T) :=
  rfl

/-- Division-free exact enumeration `2 ^ (ℓ - 1) * RT_ℓ = ℓ! * (ℓ - 1)!` of ranked binary trees on
`ℓ ≥ 1` leaves. -/
theorem two_pow_mul_card {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    2 ^ (ℓ - 1) * Fintype.card (RtcnBinaryTreeCoords ℓ) = ℓ.factorial * (ℓ - 1).factorial := by
  refine Nat.le_induction ?_ ?_ ℓ hℓ
  · simp
  · intro m hm ih
    obtain _ | k := m
    · omega
    · rw [← Fintype.card_congr (stepBottomEquiv k), Fintype.card_prod,
        RtcnBottomEvent.card_lt_pairs]
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hch : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) :=
        RtcnBottomEvent.two_mul_choose_two (k + 2)
      calc
        2 ^ (k + 1) * ((k + 2).choose 2 * Fintype.card (RtcnBinaryTreeCoords (k + 1))) =
            (2 * (k + 2).choose 2) *
              (2 ^ k * Fintype.card (RtcnBinaryTreeCoords (k + 1))) := by ring
        _ = (k + 2) * (k + 1) * ((k + 1).factorial * k.factorial) := by
            rw [hch, ih]
        _ = ((k + 2) * (k + 1).factorial) * ((k + 1) * k.factorial) := by ring
        _ = (k + 2).factorial * (k + 1).factorial := by
            rw [← Nat.factorial_succ, ← Nat.factorial_succ]

/-- Closed-form count `RT_ℓ = ℓ! * (ℓ - 1)! / 2 ^ (ℓ - 1)` of ranked binary trees on `ℓ ≥ 1`
leaves. -/
theorem card_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (RtcnBinaryTreeCoords ℓ) = ℓ.factorial * (ℓ - 1).factorial / 2 ^ (ℓ - 1) := by
  rw [← two_pow_mul_card hℓ, Nat.mul_div_right _ (by positivity)]

end RtcnBinaryTreeCoords

/-! ### 4. Leaf-Relabeling Group Action -/

namespace RtcnCoords

/-- Restrict a permutation `π : Equiv.Perm (Fin (n + 1))` sending `c ↦ d` to a permutation of the
`n` remaining indices via `finSuccAboveEquiv`. -/
def removePointPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (c d : Fin (n + 1))
    (hcd : π c = d) : Equiv.Perm (Fin n) :=
  let mid : {x : Fin (n + 1) // x ≠ c} ≃ {y : Fin (n + 1) // y ≠ d} :=
    { toFun := fun x ↦ ⟨π x.1, fun h ↦ x.2 (π.injective (h.trans hcd.symm))⟩
      invFun := fun y ↦ ⟨π.symm y.1, fun h ↦ y.2 (by
        calc
          y.1 = π (π.symm y.1) := (π.apply_symm_apply y.1).symm
          _ = π c := congrArg π h
          _ = d := hcd)⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) }
  ((finSuccAboveEquiv c).trans mid).trans (finSuccAboveEquiv d).symm

@[simp, grind =]
theorem succAbove_removePointPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (c d : Fin (n + 1))
    (hcd : π c = d) (u : Fin n) :
    d.succAbove (removePointPerm π c d hcd u) = π (c.succAbove u) := by
  have h := (finSuccAboveEquiv d).apply_symm_apply
    ⟨π (c.succAbove u), fun h' ↦ (c.succAbove_ne u) (π.injective (h'.trans hcd.symm))⟩
  exact congrArg Subtype.val h

/-- Induced permutation on the `ℓ + 1` upper lineages above a reticulation event with hybrid child
`c` when leaves are relabeled by `π`. -/
def reticUpperPerm {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2))) (c : Fin (ℓ + 2)) :
    Equiv.Perm (Fin (ℓ + 1)) :=
  removePointPerm π c (π c) rfl

@[simp, grind =]
theorem succAbove_reticUpperPerm {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2))) (c : Fin (ℓ + 2))
    (u : Fin (ℓ + 1)) :
    (π c).succAbove (reticUpperPerm π c u) = π (c.succAbove u) :=
  succAbove_removePointPerm π c (π c) rfl u

@[simp]
theorem reticUpperPerm_one {ℓ : ℕ} (c : Fin (ℓ + 2)) :
    reticUpperPerm (1 : Equiv.Perm (Fin (ℓ + 2))) c = 1 := by
  refine Equiv.Perm.ext fun u ↦ ?_
  apply Fin.succAbove_right_injective (p := c)
  exact succAbove_reticUpperPerm (1 : Equiv.Perm (Fin (ℓ + 2))) c u

theorem reticUpperPerm_mul {ℓ : ℕ} (π₁ π₂ : Equiv.Perm (Fin (ℓ + 2))) (c : Fin (ℓ + 2)) :
    reticUpperPerm (π₁ * π₂) c = reticUpperPerm π₁ (π₂ c) * reticUpperPerm π₂ c := by
  refine Equiv.Perm.ext fun u ↦ ?_
  apply Fin.succAbove_right_injective (p := (π₁ * π₂) c)
  calc
    ((π₁ * π₂) c).succAbove (reticUpperPerm (π₁ * π₂) c u) =
        (π₁ * π₂) (c.succAbove u) := succAbove_reticUpperPerm (π₁ * π₂) c u
    _ = π₁ (π₂ (c.succAbove u)) := rfl
    _ = π₁ ((π₂ c).succAbove (reticUpperPerm π₂ c u)) :=
        congrArg π₁ (succAbove_reticUpperPerm π₂ c u).symm
    _ = (π₁ (π₂ c)).succAbove (reticUpperPerm π₁ (π₂ c) (reticUpperPerm π₂ c u)) :=
        (succAbove_reticUpperPerm π₁ (π₂ c) (reticUpperPerm π₂ c u)).symm
    _ = ((π₁ * π₂) c).succAbove ((reticUpperPerm π₁ (π₂ c) * reticUpperPerm π₂ c) u) := rfl

/-- Auxiliary permutation post-composing `π` with `Equiv.swap (π a) (π b)` when `π b < π a`, so that
`a` always maps to `min (π a) (π b)` and `b` always maps to `max (π a) (π b)`. -/
def branchTwistPerm {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2))) (a b : Fin (ℓ + 2)) :
    Equiv.Perm (Fin (ℓ + 2)) :=
  (if π a < π b then 1 else Equiv.swap (π a) (π b)) * π

theorem branchTwistPerm_apply_left {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2)))
    {a b : Fin (ℓ + 2)} :
    branchTwistPerm π a b a = min (π a) (π b) := by
  unfold branchTwistPerm
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · simp [min_eq_right (not_lt.mp h)]

theorem branchTwistPerm_apply_right {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2)))
    {a b : Fin (ℓ + 2)} :
    branchTwistPerm π a b b = max (π a) (π b) := by
  unfold branchTwistPerm
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · simp [max_eq_left (not_lt.mp h)]

theorem branchTwistPerm_apply_of_ne {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2)))
    {a b x : Fin (ℓ + 2)} (hxa : x ≠ a) (hxb : x ≠ b) :
    branchTwistPerm π a b x = π x := by
  unfold branchTwistPerm
  split_ifs with h
  · rfl
  · exact Equiv.swap_apply_of_ne_of_ne (π.injective.ne hxa) (π.injective.ne hxb)

/-- Parent lineage index in `Fin (ℓ + 1)` corresponding via `b.succAbove` to the smaller child `a`
of a branching event `a < b` in `Fin (ℓ + 2)`. -/
def branchParentWire {ℓ : ℕ} (a b : Fin (ℓ + 2)) (hab : a < b) : Fin (ℓ + 1) :=
  ⟨a.val, hab.trans_le (Fin.le_last b)⟩

@[simp, grind =]
theorem succAbove_branchParentWire {ℓ : ℕ} (a b : Fin (ℓ + 2)) (hab : a < b) :
    b.succAbove (branchParentWire a b hab) = a := by
  have hlt : (branchParentWire a b hab).castSucc < b := hab
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
  rfl

/-- Induced permutation on the `ℓ + 1` upper lineages above a branching event `a < b` when leaves
are relabeled by `π`. -/
def branchUpperPerm {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2))) (a b : Fin (ℓ + 2)) :
    Equiv.Perm (Fin (ℓ + 1)) :=
  removePointPerm (branchTwistPerm π a b) b (max (π a) (π b)) (branchTwistPerm_apply_right π)

/-- Under `branchUpperPerm`, the parent wire of `a < b` maps to the parent wire of
`min (π a) (π b) < max (π a) (π b)`. -/
@[simp, grind =]
theorem branchUpperPerm_parentWire {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2))) (a b : Fin (ℓ + 2))
    (hab : a < b) :
    branchUpperPerm π a b (branchParentWire a b hab) =
      branchParentWire (min (π a) (π b)) (max (π a) (π b))
        (min_lt_max.mpr (π.injective.ne hab.ne)) := by
  apply Fin.succAbove_right_injective (p := max (π a) (π b))
  rw [branchUpperPerm, succAbove_removePointPerm, succAbove_branchParentWire,
    branchTwistPerm_apply_left, succAbove_branchParentWire]

/-- Under `branchUpperPerm`, every upper wire `u` distinct from the branching parent wire satisfies
`(max (π a) (π b)).succAbove (branchUpperPerm π a b u) = π (b.succAbove u)`. -/
theorem succAbove_branchUpperPerm_of_ne {ℓ : ℕ} (π : Equiv.Perm (Fin (ℓ + 2)))
    (a b : Fin (ℓ + 2)) (hab : a < b) {u : Fin (ℓ + 1)} (hu : u ≠ branchParentWire a b hab) :
    (max (π a) (π b)).succAbove (branchUpperPerm π a b u) = π (b.succAbove u) := by
  rw [branchUpperPerm, succAbove_removePointPerm]
  refine branchTwistPerm_apply_of_ne π ?_ (b.succAbove_ne u)
  intro h
  apply hu
  apply Fin.succAbove_right_injective (p := b)
  rw [h, succAbove_branchParentWire]

@[simp]
theorem branchUpperPerm_one {ℓ : ℕ} {a b : Fin (ℓ + 2)} (hab : a < b) :
    branchUpperPerm (1 : Equiv.Perm (Fin (ℓ + 2))) a b = 1 := by
  refine Equiv.Perm.ext fun u ↦ ?_
  have hmin : min ((1 : Equiv.Perm (Fin (ℓ + 2))) a) ((1 : Equiv.Perm (Fin (ℓ + 2))) b) = a :=
    min_eq_left hab.le
  have hmax : max ((1 : Equiv.Perm (Fin (ℓ + 2))) a) ((1 : Equiv.Perm (Fin (ℓ + 2))) b) = b :=
    max_eq_right hab.le
  apply Fin.succAbove_right_injective (p := b)
  by_cases hu : u = branchParentWire a b hab
  · subst hu
    have h := congrArg (max ((1 : Equiv.Perm (Fin (ℓ + 2))) a)
      ((1 : Equiv.Perm (Fin (ℓ + 2))) b)).succAbove
      (branchUpperPerm_parentWire (1 : Equiv.Perm (Fin (ℓ + 2))) a b hab)
    rw [succAbove_branchParentWire, hmax, hmin] at h
    exact h.trans (succAbove_branchParentWire a b hab).symm
  · have h := succAbove_branchUpperPerm_of_ne (1 : Equiv.Perm (Fin (ℓ + 2))) a b hab hu
    rw [hmax] at h
    exact h

private lemma min_apply_min_max {α β : Type*} [LinearOrder α] [LinearOrder β] (f : α → β)
    (x y : α) : min (f (min x y)) (f (max x y)) = min (f x) (f y) := by
  rcases le_total x y with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, min_comm]

private lemma max_apply_min_max {α β : Type*} [LinearOrder α] [LinearOrder β] (f : α → β)
    (x y : α) : max (f (min x y)) (f (max x y)) = max (f x) (f y) := by
  rcases le_total x y with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, max_comm]

theorem branchUpperPerm_mul {ℓ : ℕ} (π₁ π₂ : Equiv.Perm (Fin (ℓ + 2))) {a b : Fin (ℓ + 2)}
    (hab : a < b) :
    branchUpperPerm (π₁ * π₂) a b =
      branchUpperPerm π₁ (min (π₂ a) (π₂ b)) (max (π₂ a) (π₂ b)) *
        branchUpperPerm π₂ a b := by
  refine Equiv.Perm.ext fun u ↦ ?_
  let a₁ := min (π₂ a) (π₂ b)
  let b₁ := max (π₂ a) (π₂ b)
  have hab₁ : a₁ < b₁ := min_lt_max.mpr (π₂.injective.ne hab.ne)
  have hmin : min (π₁ a₁) (π₁ b₁) = min ((π₁ * π₂) a) ((π₁ * π₂) b) :=
    min_apply_min_max π₁ (π₂ a) (π₂ b)
  have hmax : max (π₁ a₁) (π₁ b₁) = max ((π₁ * π₂) a) ((π₁ * π₂) b) :=
    max_apply_min_max π₁ (π₂ a) (π₂ b)
  apply Fin.succAbove_right_injective (p := max ((π₁ * π₂) a) ((π₁ * π₂) b))
  by_cases hu : u = branchParentWire a b hab
  · subst hu
    have hL := congrArg (max ((π₁ * π₂) a) ((π₁ * π₂) b)).succAbove
      (branchUpperPerm_parentWire (π₁ * π₂) a b hab)
    rw [succAbove_branchParentWire] at hL
    have hR₁ : (branchUpperPerm π₁ a₁ b₁ * branchUpperPerm π₂ a b) (branchParentWire a b hab) =
        branchParentWire (min (π₁ a₁) (π₁ b₁)) (max (π₁ a₁) (π₁ b₁))
          (min_lt_max.mpr (π₁.injective.ne hab₁.ne)) := by
      simp [a₁, b₁]
    have hR := congrArg (max ((π₁ * π₂) a) ((π₁ * π₂) b)).succAbove hR₁
    rw [← hmax, succAbove_branchParentWire, hmin] at hR
    rw [hmax] at hR
    exact hL.trans hR.symm
  · have hu' : branchUpperPerm π₂ a b u ≠ branchParentWire a₁ b₁ hab₁ := by
      rw [← branchUpperPerm_parentWire π₂ a b hab]
      exact (branchUpperPerm π₂ a b).injective.ne hu
    have hL := succAbove_branchUpperPerm_of_ne (π₁ * π₂) a b hab hu
    have hR := succAbove_branchUpperPerm_of_ne π₁ a₁ b₁ hab₁ hu'
    rw [hmax] at hR
    calc
      (max ((π₁ * π₂) a) ((π₁ * π₂) b)).succAbove (branchUpperPerm (π₁ * π₂) a b u) =
          π₁ (π₂ (b.succAbove u)) := hL
      _ = π₁ (b₁.succAbove (branchUpperPerm π₂ a b u)) := by
          rw [succAbove_branchUpperPerm_of_ne π₂ a b hab hu]
      _ = (max ((π₁ * π₂) a) ((π₁ * π₂) b)).succAbove
            ((branchUpperPerm π₁ a₁ b₁ * branchUpperPerm π₂ a b) u) := hR.symm

/-- Relabel the leaves of a bottom-up RTCN coordinate `N : RtcnCoords ℓ` by a permutation
`π : Equiv.Perm (Fin ℓ)` while preserving canonical planar lineage coordinates at every internal
event. -/
def relabelLeaves : {ℓ : ℕ} → RtcnCoords ℓ → Equiv.Perm (Fin ℓ) → RtcnCoords ℓ
  | _, .single, _ => .single
  | _, .step (.branching a b hab) upper, π =>
    .step
      (.branching (min (π a) (π b)) (max (π a) (π b))
        (min_lt_max.mpr (π.injective.ne hab.ne)))
      (upper.relabelLeaves (branchUpperPerm π a b))
  | _, .step (.reticulation a b c hab hca hcb) upper, π =>
    have hca' : π c ≠ min (π a) (π b) := by
      rcases min_choice (π a) (π b) with h | h <;> rw [h]
      · exact π.injective.ne hca
      · exact π.injective.ne hcb
    have hcb' : π c ≠ max (π a) (π b) := by
      rcases max_choice (π a) (π b) with h | h <;> rw [h]
      · exact π.injective.ne hca
      · exact π.injective.ne hcb
    .step
      (.reticulation (min (π a) (π b)) (max (π a) (π b)) (π c)
        (min_lt_max.mpr (π.injective.ne hab.ne)) hca' hcb')
      (upper.relabelLeaves (reticUpperPerm π c))

@[simp, grind =]
theorem relabelLeaves_single (π : Equiv.Perm (Fin 1)) :
    (single : RtcnCoords 1).relabelLeaves π = .single :=
  rfl

@[simp, grind =]
theorem relabelLeaves_step_branching {ℓ : ℕ} (a b : Fin (ℓ + 2)) (hab : a < b)
    (upper : RtcnCoords (ℓ + 1)) (π : Equiv.Perm (Fin (ℓ + 2))) :
    (step (.branching a b hab) upper).relabelLeaves π =
      .step
        (.branching (min (π a) (π b)) (max (π a) (π b))
          (min_lt_max.mpr (π.injective.ne hab.ne)))
        (upper.relabelLeaves (branchUpperPerm π a b)) :=
  rfl

@[simp, grind =]
theorem relabelLeaves_step_reticulation {ℓ : ℕ} (a b c : Fin (ℓ + 2)) (hab : a < b)
    (hca : c ≠ a) (hcb : c ≠ b) (upper : RtcnCoords (ℓ + 1)) (π : Equiv.Perm (Fin (ℓ + 2))) :
    (step (.reticulation a b c hab hca hcb) upper).relabelLeaves π =
      .step
        (.reticulation (min (π a) (π b)) (max (π a) (π b)) (π c)
          (min_lt_max.mpr (π.injective.ne hab.ne))
          (by
            rcases min_choice (π a) (π b) with h | h <;> rw [h]
            · exact π.injective.ne hca
            · exact π.injective.ne hcb)
          (by
            rcases max_choice (π a) (π b) with h | h <;> rw [h]
            · exact π.injective.ne hca
            · exact π.injective.ne hcb))
        (upper.relabelLeaves (reticUpperPerm π c)) :=
  rfl

/-- Relabeling leaves by the identity permutation leaves any bottom-up RTCN coordinate
unchanged. -/
@[simp, grind =]
theorem relabelLeaves_one {ℓ : ℕ} (N : RtcnCoords ℓ) : N.relabelLeaves 1 = N := by
  induction N with
  | single => rfl
  | step ev upper ih =>
    cases ev with
    | branching a b hab =>
      simp [branchUpperPerm_one hab, min_eq_left hab.le, max_eq_right hab.le, ih]
    | reticulation a b c hab hca hcb =>
      simp [min_eq_left hab.le, max_eq_right hab.le, ih]

/-- Relabeling leaves by a composite permutation `π₁ * π₂` equals relabeling first by `π₂` and
then by `π₁`. -/
theorem relabelLeaves_mul {ℓ : ℕ} (N : RtcnCoords ℓ) (π₁ π₂ : Equiv.Perm (Fin ℓ)) :
    N.relabelLeaves (π₁ * π₂) = (N.relabelLeaves π₂).relabelLeaves π₁ := by
  induction N with
  | single => rfl
  | step ev upper ih =>
    cases ev with
    | branching a b hab =>
      simp only [relabelLeaves_step_branching, branchUpperPerm_mul π₁ π₂ hab, ih]
      congr 1
      have hmin := (min_apply_min_max π₁ (π₂ a) (π₂ b)).symm
      have hmax := (max_apply_min_max π₁ (π₂ a) (π₂ b)).symm
      simp only [Equiv.Perm.mul_apply] at hmin hmax ⊢
      congr 1
    | reticulation a b c hab hca hcb =>
      simp only [relabelLeaves_step_reticulation, reticUpperPerm_mul, ih]
      congr 1
      have hmin := (min_apply_min_max π₁ (π₂ a) (π₂ b)).symm
      have hmax := (max_apply_min_max π₁ (π₂ a) (π₂ b)).symm
      simp only [Equiv.Perm.mul_apply] at hmin hmax ⊢
      congr 1

/-- Left group action of `Equiv.Perm (Fin ℓ)` on `RtcnCoords ℓ` by leaf relabeling. -/
instance instMulActionPerm {ℓ : ℕ} : MulAction (Equiv.Perm (Fin ℓ)) (RtcnCoords ℓ) where
  smul π N := N.relabelLeaves π
  one_smul := relabelLeaves_one
  mul_smul π₁ π₂ N := relabelLeaves_mul N π₁ π₂

@[simp, grind =]
theorem smul_def {ℓ : ℕ} (π : Equiv.Perm (Fin ℓ)) (N : RtcnCoords ℓ) :
    π • N = N.relabelLeaves π :=
  rfl

/-- Leaf relabeling by `π : Equiv.Perm (Fin ℓ)` as a self-equivalence of `RtcnCoords ℓ`. -/
def relabelLeavesEquiv {ℓ : ℕ} (π : Equiv.Perm (Fin ℓ)) : RtcnCoords ℓ ≃ RtcnCoords ℓ where
  toFun N := N.relabelLeaves π
  invFun N := N.relabelLeaves π⁻¹
  left_inv N := by dsimp only; rw [← relabelLeaves_mul, inv_mul_cancel, relabelLeaves_one]
  right_inv N := by dsimp only; rw [← relabelLeaves_mul, mul_inv_cancel, relabelLeaves_one]

@[simp, grind =]
theorem relabelLeavesEquiv_apply {ℓ : ℕ} (π : Equiv.Perm (Fin ℓ)) (N : RtcnCoords ℓ) :
    relabelLeavesEquiv π N = N.relabelLeaves π :=
  rfl

@[simp, grind =]
theorem relabelLeavesEquiv_symm_apply {ℓ : ℕ} (π : Equiv.Perm (Fin ℓ)) (N : RtcnCoords ℓ) :
    (relabelLeavesEquiv π).symm N = N.relabelLeaves π⁻¹ :=
  rfl

/-- Leaf relabeling preserves `numReticulations`. -/
@[simp, grind =]
theorem numReticulations_relabelLeaves {ℓ : ℕ} (N : RtcnCoords ℓ) (π : Equiv.Perm (Fin ℓ)) :
    (N.relabelLeaves π).numReticulations = N.numReticulations := by
  induction N with
  | single => rfl
  | step ev upper ih =>
    cases ev <;> simp [ih]

/-- Leaf relabeling preserves `numBranchingEvents`. -/
@[simp, grind =]
theorem numBranchingEvents_relabelLeaves {ℓ : ℕ} (N : RtcnCoords ℓ) (π : Equiv.Perm (Fin ℓ)) :
    (N.relabelLeaves π).numBranchingEvents = N.numBranchingEvents := by
  induction N with
  | single => rfl
  | step ev upper ih =>
    cases ev <;> simp [ih]

/-- Leaf relabeling preserves the bottom-up event profile `profile`. -/
@[simp, grind =]
theorem profile_relabelLeaves {ℓ : ℕ} (N : RtcnCoords ℓ) (π : Equiv.Perm (Fin ℓ)) :
    (N.relabelLeaves π).profile = N.profile := by
  induction N with
  | single =>
    funext i
    exact i.elim0
  | @step m ev upper ih =>
    funext i
    refine Fin.cases ?_ ?_ (i : Fin (m + 1))
    · cases ev <;> rfl
    · intro j
      cases ev <;> simp [ih]

end RtcnCoords

/-! ### 5. Recursive Construction `(O-i)` and `(O-ii)` and Exact Enumeration -/

/-- Cyclic shift permutation of `Fin (m + 1)` sending `Fin.last m` to `p` and shifting each
`i.castSucc` (`i : Fin m`) order-preservingly to `p.succAbove i`. -/
def cycleLastTo {m : ℕ} (p : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun x :=
    if hx : x = Fin.last m then p
    else p.succAbove (x.castPred hx)
  invFun y :=
    if hy : y = p then Fin.last m
    else ((finSuccAboveEquiv p).symm ⟨y, hy⟩).castSucc
  left_inv x := by
    by_cases hx : x = Fin.last m
    · subst hx
      simp
    · simp only [hx, ↓reduceDIte, Fin.succAbove_ne]
      have hsub : (⟨p.succAbove (x.castPred hx), p.succAbove_ne (x.castPred hx)⟩ :
          {y : Fin (m + 1) // y ≠ p}) = finSuccAboveEquiv p (x.castPred hx) := rfl
      rw [hsub, Equiv.symm_apply_apply, Fin.castSucc_castPred]
  right_inv y := by
    by_cases hy : y = p
    · subst hy
      simp
    · simp only [hy, ↓reduceDIte, Fin.castSucc_ne_last, Fin.castPred_castSucc]
      exact congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨y, hy⟩)

@[simp, grind =]
theorem cycleLastTo_last {m : ℕ} (p : Fin (m + 1)) :
    cycleLastTo p (Fin.last m) = p := by
  simp [cycleLastTo]

@[simp, grind =]
theorem cycleLastTo_castSucc {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    cycleLastTo p i.castSucc = p.succAbove i := by
  simp [cycleLastTo]

@[simp, grind =]
theorem cycleLastTo_symm_self {m : ℕ} (p : Fin (m + 1)) :
    (cycleLastTo p).symm p = Fin.last m := by
  simp [cycleLastTo]

@[simp, grind =]
theorem cycleLastTo_symm_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    (cycleLastTo p).symm (p.succAbove i) = i.castSucc := by
  apply (cycleLastTo p).injective
  simp

/-- Order isomorphism witnessing that in Operation `(O-i)`, the remaining `m` leaves `i.castSucc`
of `N₀` are mapped via `i ↦ b.succAbove (p.succAbove i)` strictly increasingly onto
`Fin (m + 2) \ {a, b}`. -/
def opIRemainingOrderIso {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) :
    Fin m ≃o {x : Fin (m + 2) // x ≠ a ∧ x ≠ b} :=
  let p := RtcnCoords.branchParentWire a b hab
  (finSuccAboveOrderIso p).trans
    { toFun := fun u ↦
        ⟨b.succAbove u.1,
          ⟨fun h ↦ u.2 (Fin.succAbove_right_injective
            (h.trans (RtcnCoords.succAbove_branchParentWire a b hab).symm)),
           b.succAbove_ne u.1⟩⟩
      invFun := fun x ↦
        ⟨(finSuccAboveOrderIso b).symm ⟨x.1, x.2.2⟩, fun h ↦ by
          have hb' := congrArg Subtype.val
            ((finSuccAboveOrderIso b).apply_symm_apply ⟨x.1, x.2.2⟩)
          change b.succAbove ((finSuccAboveOrderIso b).symm ⟨x.1, x.2.2⟩) = x.1 at hb'
          rw [h, RtcnCoords.succAbove_branchParentWire] at hb'
          exact x.2.1 hb'.symm⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        have h : finSuccAboveOrderIso b u.1 = ⟨b.succAbove u.1, b.succAbove_ne u.1⟩ :=
          finSuccAboveOrderIso_apply b u.1
        dsimp only
        rw [← h, OrderIso.symm_apply_apply]
      right_inv := fun x ↦ by
        apply Subtype.ext
        exact congrArg (fun z : {y : Fin (m + 2) // y ≠ b} ↦ z.1)
          ((finSuccAboveOrderIso b).apply_symm_apply ⟨x.1, x.2.2⟩)
      map_rel_iff' := by
        intro u₁ u₂
        exact Fin.succAbove_le_succAbove_iff }

@[simp, grind =]
theorem coe_opIRemainingOrderIso_apply {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) (i : Fin m) :
    (opIRemainingOrderIso a b hab i : Fin (m + 2)) =
      b.succAbove ((RtcnCoords.branchParentWire a b hab).succAbove i) := by
  simp [opIRemainingOrderIso, finSuccAboveOrderIso_apply]

/-- Strict monotonicity of the remaining-leaf assignment `i ↦ b.succAbove (p.succAbove i)` in
Operation `(O-i)`. -/
theorem strictMono_opIRemaining {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) :
    StrictMono (fun i : Fin m ↦
      b.succAbove ((RtcnCoords.branchParentWire a b hab).succAbove i)) :=
  (Fin.strictMono_succAbove b).comp
    (Fin.strictMono_succAbove (RtcnCoords.branchParentWire a b hab))

/-- Relative rank of a non-hybrid label `x ≠ c` in `Fin (ℓ + 1) \ {c}`, used in Operation
`(O-ii)`. -/
def opIIRelativeRank {ℓ : ℕ} (c x : Fin (ℓ + 1)) (hcx : c ≠ x) : Fin ℓ :=
  (finSuccAboveOrderIso c).symm ⟨x, hcx.symm⟩

@[simp, grind =]
theorem succAbove_opIIRelativeRank {ℓ : ℕ} (c x : Fin (ℓ + 1)) (hcx : c ≠ x) :
    c.succAbove (opIIRelativeRank c x hcx) = x :=
  congrArg Subtype.val ((finSuccAboveOrderIso c).apply_symm_apply ⟨x, hcx.symm⟩)

/-- For `a < b` in `Fin (ℓ + 1)` with `c ∉ {a, b}`, the relative ranks `a' < b'` in
`Fin (ℓ + 1) \ {c}` preserve strict order. -/
theorem opIIRelativeRank_lt {ℓ : ℕ} {a b c : Fin (ℓ + 1)} (hab : a < b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    opIIRelativeRank c a hca < opIIRelativeRank c b hcb :=
  (finSuccAboveOrderIso c).symm.strictMono hab

/-- Order isomorphism witnessing that in Operation `(O-ii)`, `c.succAbove` maps the remaining
lineages `Fin ℓ \ {a', b'}` strictly increasingly onto `Fin (ℓ + 1) \ {a, b, c}`. -/
def opIIRemainingOrderIso {ℓ : ℕ} (a b c : Fin (ℓ + 1)) (hca : c ≠ a) (hcb : c ≠ b) :
    {u : Fin ℓ // u ≠ opIIRelativeRank c a hca ∧ u ≠ opIIRelativeRank c b hcb} ≃o
      {x : Fin (ℓ + 1) // x ≠ a ∧ x ≠ b ∧ x ≠ c} where
  toFun u :=
    ⟨c.succAbove u.1,
      ⟨fun h ↦ u.2.1 (Fin.succAbove_right_injective
        (h.trans (succAbove_opIIRelativeRank c a hca).symm)),
       fun h ↦ u.2.2 (Fin.succAbove_right_injective
        (h.trans (succAbove_opIIRelativeRank c b hcb).symm)),
       c.succAbove_ne u.1⟩⟩
  invFun x :=
    ⟨opIIRelativeRank c x.1 x.2.2.2.symm,
      ⟨fun h ↦ x.2.1 (by
        have hx := succAbove_opIIRelativeRank c x.1 x.2.2.2.symm
        rw [h, succAbove_opIIRelativeRank] at hx
        exact hx.symm),
       fun h ↦ x.2.2.1 (by
        have hx := succAbove_opIIRelativeRank c x.1 x.2.2.2.symm
        rw [h, succAbove_opIIRelativeRank] at hx
        exact hx.symm)⟩⟩
  left_inv u := by
    apply Subtype.ext
    have h : finSuccAboveOrderIso c u.1 = ⟨c.succAbove u.1, c.succAbove_ne u.1⟩ :=
      finSuccAboveOrderIso_apply c u.1
    dsimp only [opIIRelativeRank]
    rw [← h, OrderIso.symm_apply_apply]
  right_inv x := Subtype.ext (succAbove_opIIRelativeRank c x.1 x.2.2.2.symm)
  map_rel_iff' := by
    intro u₁ u₂
    exact Fin.succAbove_le_succAbove_iff

@[simp, grind =]
theorem coe_opIIRemainingOrderIso_apply {ℓ : ℕ} (a b c : Fin (ℓ + 1)) (hca : c ≠ a)
    (hcb : c ≠ b)
    (u : {u : Fin ℓ // u ≠ opIIRelativeRank c a hca ∧ u ≠ opIIRelativeRank c b hcb}) :
    (opIIRemainingOrderIso a b c hca hcb u : Fin (ℓ + 1)) = c.succAbove u.1 := by
  simp [opIIRemainingOrderIso]

/-- A top-down extension operation transforming `RtcnCoords ℓ` into `RtcnCoords (ℓ + 1)` via
Operation `(O-i)` or Operation `(O-ii)` in `0`-based `Fin (ℓ + 1)` labels. -/
inductive RtcnExtOp (ℓ : ℕ) : Type where
  | opI (a b : Fin (ℓ + 1)) (hab : a < b) : RtcnExtOp ℓ
  | opII (a b c : Fin (ℓ + 1)) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) : RtcnExtOp ℓ
  deriving DecidableEq

/-- `1`-indexed counterpart of `RtcnExtOp ℓ` with labels drawn from `Finset.Icc 1 (ℓ + 1)`. -/
inductive RtcnExtOpIcc (ℓ : ℕ) : Type where
  | opI (a b : Finset.Icc 1 (ℓ + 1)) (hab : a < b) : RtcnExtOpIcc ℓ
  | opII (a b c : Finset.Icc 1 (ℓ + 1)) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
      RtcnExtOpIcc ℓ
  deriving DecidableEq

namespace RtcnExtOp

/-- Equivalence between `RtcnExtOp ℓ` and `RtcnBottomEvent (ℓ + 1)`. -/
def equivBottomEvent (ℓ : ℕ) : RtcnExtOp ℓ ≃ RtcnBottomEvent (ℓ + 1) where
  toFun
    | .opI a b hab => .branching a b hab
    | .opII a b c hab hca hcb => .reticulation a b c hab hca hcb
  invFun
    | .branching a b hab => .opI a b hab
    | .reticulation a b c hab hca hcb => .opII a b c hab hca hcb
  left_inv
    | .opI .. => rfl
    | .opII .. => rfl
  right_inv
    | .branching .. => rfl
    | .reticulation .. => rfl

@[simp, grind =]
theorem equivBottomEvent_opI {ℓ : ℕ} (a b : Fin (ℓ + 1)) (hab : a < b) :
    equivBottomEvent ℓ (.opI a b hab) = .branching a b hab :=
  rfl

@[simp, grind =]
theorem equivBottomEvent_opII {ℓ : ℕ} (a b c : Fin (ℓ + 1)) (hab : a < b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    equivBottomEvent ℓ (.opII a b c hab hca hcb) = .reticulation a b c hab hca hcb :=
  rfl

/-- Finite-type structure on `RtcnExtOp ℓ`. -/
instance instFintype (ℓ : ℕ) : Fintype (RtcnExtOp ℓ) :=
  Fintype.ofEquiv _ (equivBottomEvent ℓ).symm

/-- Equivalence between `0`-based `RtcnExtOp ℓ` and `1`-based `RtcnExtOpIcc ℓ` induced by
`finEquivIccOne (ℓ + 1)`. -/
def equivIcc (ℓ : ℕ) : RtcnExtOp ℓ ≃ RtcnExtOpIcc ℓ where
  toFun
    | .opI a b hab =>
      .opI (finEquivIccOne (ℓ + 1) a) (finEquivIccOne (ℓ + 1) b)
        ((finEquivIccOne (ℓ + 1)).strictMono hab)
    | .opII a b c hab hca hcb =>
      .opII (finEquivIccOne (ℓ + 1) a) (finEquivIccOne (ℓ + 1) b)
        (finEquivIccOne (ℓ + 1) c)
        ((finEquivIccOne (ℓ + 1)).strictMono hab)
        ((finEquivIccOne (ℓ + 1)).injective.ne hca)
        ((finEquivIccOne (ℓ + 1)).injective.ne hcb)
  invFun
    | .opI a b hab =>
      .opI ((finEquivIccOne (ℓ + 1)).symm a) ((finEquivIccOne (ℓ + 1)).symm b)
        ((finEquivIccOne (ℓ + 1)).symm.strictMono hab)
    | .opII a b c hab hca hcb =>
      .opII ((finEquivIccOne (ℓ + 1)).symm a) ((finEquivIccOne (ℓ + 1)).symm b)
        ((finEquivIccOne (ℓ + 1)).symm c)
        ((finEquivIccOne (ℓ + 1)).symm.strictMono hab)
        ((finEquivIccOne (ℓ + 1)).symm.injective.ne hca)
        ((finEquivIccOne (ℓ + 1)).symm.injective.ne hcb)
  left_inv
    | .opI .. => by simp
    | .opII .. => by simp
  right_inv
    | .opI .. => by simp
    | .opII .. => by simp

/-- Number of extension operations `(O-i)` and `(O-ii)` from `ℓ` to `ℓ + 1` leaves:
`(ℓ + 1).choose 2 + (ℓ + 1).choose 2 * (ℓ - 1)`. -/
theorem card_eq_choose_add (ℓ : ℕ) :
    Fintype.card (RtcnExtOp ℓ) = (ℓ + 1).choose 2 + (ℓ + 1).choose 2 * (ℓ - 1) := by
  rw [Fintype.card_congr (equivBottomEvent ℓ), RtcnBottomEvent.card_eq_choose_add]
  rfl

/-- Division-free form `2 * card (RtcnExtOp ℓ) = (ℓ + 1) * ℓ ^ 2`. -/
theorem two_mul_card_eq (ℓ : ℕ) :
    2 * Fintype.card (RtcnExtOp ℓ) = (ℓ + 1) * ℓ ^ 2 := by
  rw [Fintype.card_congr (equivBottomEvent ℓ),
    RtcnBottomEvent.two_mul_card_eq (Nat.le_add_left 1 ℓ), Nat.add_sub_cancel]

end RtcnExtOp

namespace RtcnExtOpIcc

/-- Finite-type structure on `RtcnExtOpIcc ℓ` induced by `RtcnExtOp.equivIcc`. -/
instance instFintype (ℓ : ℕ) : Fintype (RtcnExtOpIcc ℓ) :=
  Fintype.ofEquiv _ (RtcnExtOp.equivIcc ℓ)

end RtcnExtOpIcc

namespace RtcnCoords

/-- Apply an extension operation `(O-i)` or `(O-ii)` to `N₀ : RtcnCoords (m + 1)`, producing
`RtcnCoords (m + 2)`. -/
def applyExtOp {m : ℕ} (N₀ : RtcnCoords (m + 1)) (op : RtcnExtOp (m + 1)) :
    RtcnCoords (m + 2) :=
  match op with
  | .opI a b hab =>
    .step (.branching a b hab) (N₀.relabelLeaves (cycleLastTo (branchParentWire a b hab)))
  | .opII a b c hab hca hcb =>
    .step (.reticulation a b c hab hca hcb) N₀

@[simp, grind =]
theorem applyExtOp_opI {m : ℕ} (N₀ : RtcnCoords (m + 1)) (a b : Fin (m + 2)) (hab : a < b) :
    N₀.applyExtOp (.opI a b hab) =
      .step (.branching a b hab) (N₀.relabelLeaves (cycleLastTo (branchParentWire a b hab))) :=
  rfl

@[simp, grind =]
theorem applyExtOp_opII {m : ℕ} (N₀ : RtcnCoords (m + 1)) (a b c : Fin (m + 2))
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    N₀.applyExtOp (.opII a b c hab hca hcb) = .step (.reticulation a b c hab hca hcb) N₀ :=
  rfl

/-- Bijection between pairs `(N₀, op)` on `m + 1` leaves and `RtcnCoords (m + 2)` via Operations
`(O-i)` and `(O-ii)`. -/
def extStepEquivSucc (m : ℕ) :
    RtcnCoords (m + 1) × RtcnExtOp (m + 1) ≃ RtcnCoords (m + 2) where
  toFun p := p.1.applyExtOp p.2
  invFun
    | .step (.branching a b hab) upper =>
      (upper.relabelLeaves (cycleLastTo (branchParentWire a b hab))⁻¹, .opI a b hab)
    | .step (.reticulation a b c hab hca hcb) upper =>
      (upper, .opII a b c hab hca hcb)
  left_inv
    | (N₀, .opI a b hab) => by
      simp [← relabelLeaves_mul]
    | (N₀, .opII a b c hab hca hcb) => rfl
  right_inv
    | .step (.branching a b hab) upper => by
      simp [← relabelLeaves_mul]
    | .step (.reticulation a b c hab hca hcb) upper => rfl

/-- Bijection producing `RtcnCoords (ℓ + 1)` uniquely from `RtcnCoords ℓ` (`ℓ ≥ 1`) and an
extension operation `(O-i)` or `(O-ii)`. -/
def extStepEquiv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    RtcnCoords ℓ × RtcnExtOp ℓ ≃ RtcnCoords (ℓ + 1) :=
  match ℓ, hℓ with
  | 0, hℓ => absurd hℓ (by decide)
  | m + 1, _ => extStepEquivSucc m

@[simp, grind =]
theorem extStepEquiv_succ_apply (m : ℕ) (p : RtcnCoords (m + 1) × RtcnExtOp (m + 1)) :
    extStepEquiv (Nat.le_add_left 1 m) p = p.1.applyExtOp p.2 :=
  rfl

/-- `1`-indexed counterpart of `extStepEquiv` with operations drawn from `RtcnExtOpIcc ℓ`. -/
def extStepIccEquiv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    RtcnCoords ℓ × RtcnExtOpIcc ℓ ≃ RtcnCoords (ℓ + 1) :=
  (Equiv.prodCongr (Equiv.refl _) (RtcnExtOp.equivIcc ℓ).symm).trans (extStepEquiv hℓ)

/-- Operation `(O-i)` increases `numBranchingEvents` by `1`. -/
@[simp, grind =]
theorem numBranchingEvents_extStepEquiv_opI {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (N₀ : RtcnCoords ℓ) (a b : Fin (ℓ + 1)) (hab : a < b) :
    (extStepEquiv hℓ (N₀, .opI a b hab)).numBranchingEvents = 1 + N₀.numBranchingEvents := by
  obtain _ | m := ℓ
  · omega
  · simp [extStepEquiv, extStepEquivSucc]

/-- Operation `(O-i)` leaves `numReticulations` unchanged. -/
@[simp, grind =]
theorem numReticulations_extStepEquiv_opI {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (N₀ : RtcnCoords ℓ) (a b : Fin (ℓ + 1)) (hab : a < b) :
    (extStepEquiv hℓ (N₀, .opI a b hab)).numReticulations = N₀.numReticulations := by
  obtain _ | m := ℓ
  · omega
  · simp [extStepEquiv, extStepEquivSucc]

/-- Operation `(O-ii)` leaves `numBranchingEvents` unchanged. -/
@[simp, grind =]
theorem numBranchingEvents_extStepEquiv_opII {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (N₀ : RtcnCoords ℓ) (a b c : Fin (ℓ + 1)) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    (extStepEquiv hℓ (N₀, .opII a b c hab hca hcb)).numBranchingEvents =
      N₀.numBranchingEvents := by
  obtain _ | m := ℓ
  · omega
  · simp [extStepEquiv, extStepEquivSucc]

/-- Operation `(O-ii)` increases `numReticulations` by `1`. -/
@[simp, grind =]
theorem numReticulations_extStepEquiv_opII {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (N₀ : RtcnCoords ℓ) (a b c : Fin (ℓ + 1)) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    (extStepEquiv hℓ (N₀, .opII a b c hab hca hcb)).numReticulations =
      1 + N₀.numReticulations := by
  obtain _ | m := ℓ
  · omega
  · simp [extStepEquiv, extStepEquivSucc]

/-- Division-free exact enumeration `2 ^ (ℓ - 1) * RTC_ℓ = ℓ! * (ℓ - 1)! ^ 2` of ranked tree-child
networks on `ℓ ≥ 1` leaves. -/
theorem two_pow_mul_card {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    2 ^ (ℓ - 1) * Fintype.card (RtcnCoords ℓ) = ℓ.factorial * (ℓ - 1).factorial ^ 2 := by
  refine Nat.le_induction ?_ ?_ ℓ hℓ
  · simp
  · intro m hm ih
    rw [← Fintype.card_congr (extStepEquiv hm), Fintype.card_prod]
    obtain _ | k := m
    · omega
    · simp only [Nat.add_sub_cancel] at ih ⊢
      calc
        2 ^ (k + 1) * (Fintype.card (RtcnCoords (k + 1)) * Fintype.card (RtcnExtOp (k + 1))) =
            (2 ^ k * Fintype.card (RtcnCoords (k + 1))) *
              (2 * Fintype.card (RtcnExtOp (k + 1))) := by ring
        _ = ((k + 1).factorial * k.factorial ^ 2) * ((k + 2) * (k + 1) ^ 2) := by
            rw [ih, RtcnExtOp.two_mul_card_eq]
        _ = ((k + 2) * (k + 1).factorial) * ((k + 1) * k.factorial) ^ 2 := by ring
        _ = (k + 2).factorial * (k + 1).factorial ^ 2 := by
            rw [← Nat.factorial_succ, ← Nat.factorial_succ]

/-- Closed-form count `RTC_ℓ = ℓ! * (ℓ - 1)! ^ 2 / 2 ^ (ℓ - 1)` of ranked tree-child networks on
`ℓ ≥ 1` leaves. -/
theorem card_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (RtcnCoords ℓ) = ℓ.factorial * (ℓ - 1).factorial ^ 2 / 2 ^ (ℓ - 1) := by
  rw [← two_pow_mul_card hℓ, Nat.mul_div_right _ (by positivity)]

/-! ### 6. Concrete Small-Leaf Benchmarks -/

/-- There is `1` ranked tree-child network on `2` leaves. -/
theorem card_two : Fintype.card (RtcnCoords 2) = 1 := by
  rw [card_eq (by decide)]
  decide

/-- There are `6` ranked tree-child networks on `3` leaves. -/
theorem card_three : Fintype.card (RtcnCoords 3) = 6 := by
  rw [card_eq (by decide)]
  decide

/-- There are `108` ranked tree-child networks on `4` leaves. -/
theorem card_four : Fintype.card (RtcnCoords 4) = 108 := by
  rw [card_eq (by decide)]
  decide

/-- Of the `6` ranked tree-child networks on `3` leaves, exactly `3` contain `1` reticulation
event. -/
theorem card_three_numReticulations_eq_one :
    #{N : RtcnCoords 3 | N.numReticulations = 1} = 3 := by
  decide

end RtcnCoords

namespace RtcnBinaryTreeCoords

/-- There are `3` ranked binary trees on `3` leaves. -/
theorem card_three : Fintype.card (RtcnBinaryTreeCoords 3) = 3 := by
  rw [card_eq (by decide)]
  decide

/-- There are `18` ranked binary trees on `4` leaves. -/
theorem card_four : Fintype.card (RtcnBinaryTreeCoords 4) = 18 := by
  rw [card_eq (by decide)]
  decide

end RtcnBinaryTreeCoords

end Papers.arxiv_2105_10137
