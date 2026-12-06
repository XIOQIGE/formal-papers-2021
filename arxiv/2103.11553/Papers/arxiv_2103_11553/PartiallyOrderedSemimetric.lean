module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wang, "Two Metrics on Rooted Unordered
   Trees with Labels", arXiv:2103.11553, https://arxiv.org/abs/2103.11553, DOI:
   https://doi.org/10.1186/s13015-022-00220-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11553.BestMatchMetric
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Best-Match Semimetric on Trees with Ordered and Unordered Vertices

This module formalizes Section 6 ("A Semimetric on Trees with Ordered and Unordered Vertices") of
Yue Wang, *Two Metrics on Rooted Unordered Trees with Labels* (`arXiv:2103.11553`).

## Main declarations

- `Papers.arxiv_2103_11553.LockedCompleteTree`: completed `m`-level ordered trees where each
  internal vertex carries a Boolean lock mark (`true` = locked / ordered vertex, `false` = unlocked
  / unordered vertex), modeling the space `\mathcal{P}` of partially ordered labeled trees,
  together with `eraseLocks`, `ofUnordered`, and `ofOrdered`.
- `Papers.arxiv_2103_11553.LockedEquiv`, `Papers.arxiv_2103_11553.lockedEquivSetoid`,
  `Papers.arxiv_2103_11553.PartiallyOrderedCompleteTree`: lock-preserving subtree-switching
  equivalence `T_1^* \sim T_2^*` and its quotient space `\mathcal{P}`.
- `Papers.arxiv_2103_11553.ReducesTo`, `Papers.arxiv_2103_11553.SemiEquiv`: reduction
  `T^* \to T` to an unlocked tree by switching only unlocked vertices, and semi-equivalence
  `T_1^* \approx T_2^*` (`semiEquiv_refl`, `semiEquiv_symm`, `semiEquiv_of_lockedEquiv`,
  `semiEquiv_congr`, `reducesTo_iff_exists_lockedEquiv`, `semiEquiv_not_transitive`,
  `no_metric_for_semiEquiv`).
- `Papers.arxiv_2103_11553.bsmDP`, `Papers.arxiv_2103_11553.dBMStar`: recursive dynamic
  programming algorithm (Algorithm 3) and variational definition
  `\mathrm{D_{BM}^*}(T_1^*, T_2^*) = \min \mathrm{D_{OT}}(T_1, T_2)` over `T_1^* \to T_1`,
  `T_2^* \to T_2`, proved equal (`dBMStar_eq_bsmDP`).
- `Papers.arxiv_2103_11553.bsmDP_comm`, `Papers.arxiv_2103_11553.bsmDP_nonneg`,
  `Papers.arxiv_2103_11553.bsmDP_eq_zero_iff_semiEquiv`,
  `Papers.arxiv_2103_11553.bsmDP_congr_left`, `Papers.arxiv_2103_11553.bsmDP_congr`,
  `Papers.arxiv_2103_11553.PartiallyOrderedCompleteTree.dBMStar`,
  `Papers.arxiv_2103_11553.LockedBinaryTree`, `Papers.arxiv_2103_11553.completeLockedTree`,
  `Papers.arxiv_2103_11553.PartiallyOrderedTree`, `Papers.arxiv_2103_11553.bsmDP_complete_eq_of_ge`,
  `Papers.arxiv_2103_11553.PartiallyOrderedTree.dBMStar`,
  `Papers.arxiv_2103_11553.bsmDPSteps_isBigO`, `Papers.arxiv_2103_11553.bsmSpace_isBigO`:
  verification of semimetric criteria (B1)–(B3), specialization to unlocked and ordered trees,
  completion-depth invariance (Algorithm 3 Step 2), and `\mathcal{O}(n^2)` time / `\mathcal{O}(n)`
  space complexity.

## Source correspondence

- `Two_metrics_on_trees.tex`:
  - Section 6 (lines 542–647): `LockedCompleteTree`, `LockedEquiv`, `lockedEquiv_equivalence`,
    `PartiallyOrderedCompleteTree`, `ReducesTo`, `SemiEquiv`, `semiEquiv_refl`, `semiEquiv_symm`,
    `semiEquiv_of_lockedEquiv`, `semiEquiv_congr`, `semiEquiv_not_transitive`,
    `no_metric_for_semiEquiv`, `bsmDP`, `dBMStar`, `dBMStar_eq_bsmDP`, `bsmDP_comm`,
    `bsmDP_nonneg`, `bsmDP_eq_zero_iff_semiEquiv`, `bsmDP_congr_left`,
    `PartiallyOrderedCompleteTree.dBMStar`, `LockedBinaryTree`, `completeLockedTree`,
    `PartiallyOrderedTree`, `bsmDP_complete_eq_of_ge`, `PartiallyOrderedTree.dBMStar`,
    `bsmDPSteps_isBigO`, `bsmSpace_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11553

universe u

/-! ### 1. Trees with Lock Marks (Space P) -/

section LockedTree

variable {β : Type u}

/-- A completed `m`-level ordered binary tree in which every internal vertex carries a lock mark
(`true` = locked / ordered vertex, `false` = unlocked / unordered vertex). -/
inductive LockedCompleteTree (β : Type u) : ℕ → Type u where
  | leaf (val : β) : LockedCompleteTree β 0
  | node {m : ℕ} (val : β) (locked : Bool) (left right : LockedCompleteTree β m) :
      LockedCompleteTree β (m + 1)
  deriving DecidableEq, Repr

namespace LockedCompleteTree

/-- Erase all lock marks to obtain the underlying ordered `CompleteBinaryTree β m`. -/
@[expose] def eraseLocks : ∀ {m : ℕ}, LockedCompleteTree β m → CompleteBinaryTree β m
  | 0, .leaf x => .leaf x
  | _ + 1, .node x _ l r => .node x (eraseLocks l) (eraseLocks r)

@[simp, grind =]
theorem eraseLocks_leaf (x : β) :
    (leaf x).eraseLocks = CompleteBinaryTree.leaf x := rfl

@[simp, grind =]
theorem eraseLocks_node {m : ℕ} (x : β) (lck : Bool) (l r : LockedCompleteTree β m) :
    (node x lck l r).eraseLocks = CompleteBinaryTree.node x l.eraseLocks r.eraseLocks := rfl

/-- Embed an unordered tree as a locked tree with all vertices unlocked (`locked = false`). -/
@[expose] def ofUnordered : ∀ {m : ℕ}, CompleteBinaryTree β m → LockedCompleteTree β m
  | 0, .leaf x => .leaf x
  | _ + 1, .node x l r => .node x false (ofUnordered l) (ofUnordered r)

@[simp, grind =]
theorem ofUnordered_leaf (x : β) :
    ofUnordered (CompleteBinaryTree.leaf x) = leaf x := rfl

@[simp, grind =]
theorem ofUnordered_node {m : ℕ} (x : β) (l r : CompleteBinaryTree β m) :
    ofUnordered (CompleteBinaryTree.node x l r) =
      node x false (ofUnordered l) (ofUnordered r) := rfl

/-- Embed an ordered tree as a locked tree with all internal vertices locked (`locked = true`). -/
@[expose] def ofOrdered : ∀ {m : ℕ}, CompleteBinaryTree β m → LockedCompleteTree β m
  | 0, .leaf x => .leaf x
  | _ + 1, .node x l r => .node x true (ofOrdered l) (ofOrdered r)

@[simp, grind =]
theorem ofOrdered_leaf (x : β) :
    ofOrdered (CompleteBinaryTree.leaf x) = leaf x := rfl

@[simp, grind =]
theorem ofOrdered_node {m : ℕ} (x : β) (l r : CompleteBinaryTree β m) :
    ofOrdered (CompleteBinaryTree.node x l r) =
      node x true (ofOrdered l) (ofOrdered r) := rfl

instance [Inhabited β] (m : ℕ) : Inhabited (LockedCompleteTree β m) :=
  ⟨ofUnordered (CompleteBinaryTree.constTree default m)⟩

instance [Nonempty β] (m : ℕ) : Nonempty (LockedCompleteTree β m) := by
  obtain ⟨t⟩ := (inferInstance : Nonempty (CompleteBinaryTree β m))
  exact ⟨ofUnordered t⟩

@[simp]
theorem eraseLocks_ofUnordered : ∀ {m : ℕ} (t : CompleteBinaryTree β m),
    (ofUnordered t).eraseLocks = t
  | 0, .leaf _ => rfl
  | _ + 1, .node _ l r => by
    simp [eraseLocks_ofUnordered l, eraseLocks_ofUnordered r]

@[simp]
theorem eraseLocks_ofOrdered : ∀ {m : ℕ} (t : CompleteBinaryTree β m),
    (ofOrdered t).eraseLocks = t
  | 0, .leaf _ => rfl
  | _ + 1, .node _ l r => by
    simp [eraseLocks_ofOrdered l, eraseLocks_ofOrdered r]

end LockedCompleteTree

end LockedTree

/-! ### 2. Lock-Preserving Equivalence (~), Reduction (→), and Semi-Equivalence (≈) -/

section SemiEquivalence

variable {β : Type u}

/-- Lock-preserving equivalence `T_1^* \sim T_2^*`: one tree can be transformed into the other by
switching subtrees only at unlocked (`locked = false`) vertices, preserving both labels and lock
marks. -/
@[expose] def LockedEquiv : ∀ {m : ℕ}, LockedCompleteTree β m → LockedCompleteTree β m → Prop
  | 0, .leaf x, .leaf y => x = y
  | _ + 1, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂ =>
      x = y ∧ lck₁ = lck₂ ∧
        ((LockedEquiv l₁ l₂ ∧ LockedEquiv r₁ r₂) ∨
          (lck₁ = false ∧ LockedEquiv l₁ r₂ ∧ LockedEquiv r₁ l₂))

@[simp, grind =]
theorem lockedEquiv_leaf (x y : β) :
    LockedEquiv (LockedCompleteTree.leaf x) (LockedCompleteTree.leaf y) ↔ x = y := Iff.rfl

@[simp, grind =]
theorem lockedEquiv_node {m : ℕ} (x y : β) (lck₁ lck₂ : Bool)
    (l₁ r₁ l₂ r₂ : LockedCompleteTree β m) :
    LockedEquiv (LockedCompleteTree.node x lck₁ l₁ r₁) (LockedCompleteTree.node y lck₂ l₂ r₂) ↔
      x = y ∧ lck₁ = lck₂ ∧
        ((LockedEquiv l₁ l₂ ∧ LockedEquiv r₁ r₂) ∨
          (lck₁ = false ∧ LockedEquiv l₁ r₂ ∧ LockedEquiv r₁ l₂)) := Iff.rfl

theorem lockedEquiv_refl : ∀ {m : ℕ} (t : LockedCompleteTree β m), LockedEquiv t t
  | 0, .leaf _ => rfl
  | _ + 1, .node _ _ l r => ⟨rfl, rfl, Or.inl ⟨lockedEquiv_refl l, lockedEquiv_refl r⟩⟩

theorem lockedEquiv_symm : ∀ {m : ℕ} {t₁ t₂ : LockedCompleteTree β m},
    LockedEquiv t₁ t₂ → LockedEquiv t₂ t₁
  | 0, .leaf _, .leaf _, h => h.symm
  | _ + 1, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂, h => by
    rcases (lockedEquiv_node x y lck₁ lck₂ l₁ r₁ l₂ r₂).mp h with
      ⟨hx, hlck, ⟨hl, hr⟩ | ⟨hfalse, hlr, hrl⟩⟩
    · exact (lockedEquiv_node y x lck₂ lck₁ l₂ r₂ l₁ r₁).mpr
        ⟨hx.symm, hlck.symm, Or.inl ⟨lockedEquiv_symm hl, lockedEquiv_symm hr⟩⟩
    · exact (lockedEquiv_node y x lck₂ lck₁ l₂ r₂ l₁ r₁).mpr
        ⟨hx.symm, hlck.symm,
          Or.inr ⟨hlck.symm.trans hfalse, lockedEquiv_symm hrl, lockedEquiv_symm hlr⟩⟩

theorem lockedEquiv_trans : ∀ {m : ℕ} {t₁ t₂ t₃ : LockedCompleteTree β m},
    LockedEquiv t₁ t₂ → LockedEquiv t₂ t₃ → LockedEquiv t₁ t₃
  | 0, .leaf _, .leaf _, .leaf _, h₁₂, h₂₃ => h₁₂.trans h₂₃
  | _ + 1, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂, .node z lck₃ l₃ r₃, h₁₂, h₂₃ => by
    rcases (lockedEquiv_node x y lck₁ lck₂ l₁ r₁ l₂ r₂).mp h₁₂ with
      ⟨hx₁₂, hlck₁₂, ⟨hl₁₂, hr₁₂⟩ | ⟨hf₁₂, hlr₁₂, hrl₁₂⟩⟩ <;>
    rcases (lockedEquiv_node y z lck₂ lck₃ l₂ r₂ l₃ r₃).mp h₂₃ with
      ⟨hx₂₃, hlck₂₃, ⟨hl₂₃, hr₂₃⟩ | ⟨hf₂₃, hlr₂₃, hrl₂₃⟩⟩
    · exact (lockedEquiv_node x z lck₁ lck₃ l₁ r₁ l₃ r₃).mpr
        ⟨hx₁₂.trans hx₂₃, hlck₁₂.trans hlck₂₃,
          Or.inl ⟨lockedEquiv_trans hl₁₂ hl₂₃, lockedEquiv_trans hr₁₂ hr₂₃⟩⟩
    · exact (lockedEquiv_node x z lck₁ lck₃ l₁ r₁ l₃ r₃).mpr
        ⟨hx₁₂.trans hx₂₃, hlck₁₂.trans hlck₂₃,
          Or.inr ⟨hlck₁₂.trans hf₂₃, lockedEquiv_trans hl₁₂ hlr₂₃,
            lockedEquiv_trans hr₁₂ hrl₂₃⟩⟩
    · exact (lockedEquiv_node x z lck₁ lck₃ l₁ r₁ l₃ r₃).mpr
        ⟨hx₁₂.trans hx₂₃, hlck₁₂.trans hlck₂₃,
          Or.inr ⟨hf₁₂, lockedEquiv_trans hlr₁₂ hr₂₃, lockedEquiv_trans hrl₁₂ hl₂₃⟩⟩
    · exact (lockedEquiv_node x z lck₁ lck₃ l₁ r₁ l₃ r₃).mpr
        ⟨hx₁₂.trans hx₂₃, hlck₁₂.trans hlck₂₃,
          Or.inl ⟨lockedEquiv_trans hlr₁₂ hrl₂₃, lockedEquiv_trans hrl₁₂ hlr₂₃⟩⟩

theorem lockedEquiv_equivalence (β : Type u) (m : ℕ) :
    Equivalence (LockedEquiv (β := β) (m := m)) where
  refl := lockedEquiv_refl
  symm := lockedEquiv_symm
  trans := lockedEquiv_trans

/-- Setoid of lock-preserving equivalence `T_1^* \sim T_2^*` on locked `m`-level trees. -/
@[expose] def lockedEquivSetoid (β : Type u) (m : ℕ) : Setoid (LockedCompleteTree β m) where
  r := LockedEquiv
  iseqv := lockedEquiv_equivalence β m

/-- The space `\mathcal{P}` of rooted labeled trees where vertices can be ordered or unordered,
realized as the quotient of locked trees by `T_1^* \sim T_2^*`. -/
abbrev PartiallyOrderedCompleteTree (β : Type u) (m : ℕ) : Type u :=
  Quotient (lockedEquivSetoid β m)

/-- Reduction `T^* \to T`: `T^*` can be transformed into the ordered tree `T` by switching
subtrees only at unlocked vertices (ignoring lock marks). -/
@[expose] def ReducesTo : ∀ {m : ℕ}, LockedCompleteTree β m → CompleteBinaryTree β m → Prop
  | 0, .leaf x, .leaf y => x = y
  | _ + 1, .node x lck l₁ r₁, .node y l₂ r₂ =>
      x = y ∧ ((ReducesTo l₁ l₂ ∧ ReducesTo r₁ r₂) ∨
        (lck = false ∧ ReducesTo l₁ r₂ ∧ ReducesTo r₁ l₂))

@[simp, grind =]
theorem reducesTo_leaf (x y : β) :
    ReducesTo (LockedCompleteTree.leaf x) (CompleteBinaryTree.leaf y) ↔ x = y := Iff.rfl

@[simp, grind =]
theorem reducesTo_node {m : ℕ} (x y : β) (lck : Bool)
    (l₁ r₁ : LockedCompleteTree β m) (l₂ r₂ : CompleteBinaryTree β m) :
    ReducesTo (LockedCompleteTree.node x lck l₁ r₁) (CompleteBinaryTree.node y l₂ r₂) ↔
      x = y ∧ ((ReducesTo l₁ l₂ ∧ ReducesTo r₁ r₂) ∨
        (lck = false ∧ ReducesTo l₁ r₂ ∧ ReducesTo r₁ l₂)) := Iff.rfl

theorem reducesTo_eraseLocks :
    ∀ {m : ℕ} (t : LockedCompleteTree β m), ReducesTo t t.eraseLocks
  | 0, .leaf _ => rfl
  | _ + 1, .node _ _ l r => ⟨rfl, Or.inl ⟨reducesTo_eraseLocks l, reducesTo_eraseLocks r⟩⟩

theorem reducesTo_of_lockedEquiv :
    ∀ {m : ℕ} {t₁ t₂ : LockedCompleteTree β m} {u : CompleteBinaryTree β m},
      LockedEquiv t₁ t₂ → ReducesTo t₂ u → ReducesTo t₁ u
  | 0, .leaf _, .leaf _, .leaf _, h₁₂, h₂u => h₁₂.trans h₂u
  | _ + 1, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂, .node z ul ur, h₁₂, h₂u => by
    rcases (lockedEquiv_node x y lck₁ lck₂ l₁ r₁ l₂ r₂).mp h₁₂ with
      ⟨hx₁₂, hlck, ⟨hl₁₂, hr₁₂⟩ | ⟨hf₁₂, hlr₁₂, hrl₁₂⟩⟩ <;>
    rcases (reducesTo_node y z lck₂ l₂ r₂ ul ur).mp h₂u with
      ⟨hx₂u, ⟨hl₂u, hr₂u⟩ | ⟨hf₂u, hlr₂u, hrl₂u⟩⟩
    · exact (reducesTo_node x z lck₁ l₁ r₁ ul ur).mpr
        ⟨hx₁₂.trans hx₂u,
          Or.inl ⟨reducesTo_of_lockedEquiv hl₁₂ hl₂u, reducesTo_of_lockedEquiv hr₁₂ hr₂u⟩⟩
    · exact (reducesTo_node x z lck₁ l₁ r₁ ul ur).mpr
        ⟨hx₁₂.trans hx₂u,
          Or.inr ⟨hlck.trans hf₂u, reducesTo_of_lockedEquiv hl₁₂ hlr₂u,
            reducesTo_of_lockedEquiv hr₁₂ hrl₂u⟩⟩
    · exact (reducesTo_node x z lck₁ l₁ r₁ ul ur).mpr
        ⟨hx₁₂.trans hx₂u,
          Or.inr ⟨hf₁₂, reducesTo_of_lockedEquiv hlr₁₂ hr₂u,
            reducesTo_of_lockedEquiv hrl₁₂ hl₂u⟩⟩
    · exact (reducesTo_node x z lck₁ l₁ r₁ ul ur).mpr
        ⟨hx₁₂.trans hx₂u,
          Or.inl ⟨reducesTo_of_lockedEquiv hlr₁₂ hrl₂u,
            reducesTo_of_lockedEquiv hrl₁₂ hlr₂u⟩⟩

/-- Characterization of `T^* \to T`: `T^*` reduces to `T` iff `T^* \sim T'^*` for some locked tree
`T'^*` whose underlying label tree is `T`. -/
theorem reducesTo_iff_exists_lockedEquiv :
    ∀ {m : ℕ} (t : LockedCompleteTree β m) (u : CompleteBinaryTree β m),
      ReducesTo t u ↔ ∃ t' : LockedCompleteTree β m, LockedEquiv t t' ∧ t'.eraseLocks = u
  | 0, .leaf x, .leaf y => by
    constructor
    · intro h
      exact ⟨.leaf y, h, rfl⟩
    · rintro ⟨t', h₁, h₂⟩
      cases t' with
      | leaf z =>
        cases h₂
        exact h₁
  | _ + 1, .node x lck l₁ r₁, .node y l₂ r₂ => by
    constructor
    · rintro ⟨rfl, ⟨hl, hr⟩ | ⟨hf, hlr, hrl⟩⟩
      · obtain ⟨l', hl', rfl⟩ := (reducesTo_iff_exists_lockedEquiv l₁ l₂).mp hl
        obtain ⟨r', hr', rfl⟩ := (reducesTo_iff_exists_lockedEquiv r₁ r₂).mp hr
        exact ⟨.node x lck l' r', ⟨rfl, rfl, Or.inl ⟨hl', hr'⟩⟩, rfl⟩
      · obtain ⟨l', hl', rfl⟩ := (reducesTo_iff_exists_lockedEquiv l₁ r₂).mp hlr
        obtain ⟨r', hr', rfl⟩ := (reducesTo_iff_exists_lockedEquiv r₁ l₂).mp hrl
        exact ⟨.node x lck r' l', ⟨rfl, rfl, Or.inr ⟨hf, hl', hr'⟩⟩, rfl⟩
    · rintro ⟨t', hleq, herase⟩
      cases t' with
      | node z lck' l' r' =>
        simp only [LockedCompleteTree.eraseLocks_node, CompleteBinaryTree.node.injEq] at herase
        obtain ⟨rfl, rfl, rfl⟩ := herase
        exact reducesTo_of_lockedEquiv hleq (reducesTo_eraseLocks _)

/-- Semi-equivalence `T_1^* \approx T_2^*`: there exists an ordered tree `T` without lock marks
such that `T_1^* \to T` and `T_2^* \to T`. Reflexive and symmetric, but not transitive. -/
@[expose] def SemiEquiv {m : ℕ} (t₁ t₂ : LockedCompleteTree β m) : Prop :=
  ∃ u : CompleteBinaryTree β m, ReducesTo t₁ u ∧ ReducesTo t₂ u

theorem semiEquiv_refl {m : ℕ} (t : LockedCompleteTree β m) : SemiEquiv t t :=
  ⟨t.eraseLocks, reducesTo_eraseLocks t, reducesTo_eraseLocks t⟩

theorem semiEquiv_symm {m : ℕ} {t₁ t₂ : LockedCompleteTree β m} (h : SemiEquiv t₁ t₂) :
    SemiEquiv t₂ t₁ := by
  obtain ⟨u, h₁, h₂⟩ := h
  exact ⟨u, h₂, h₁⟩

theorem semiEquiv_of_lockedEquiv {m : ℕ} {t₁ t₂ : LockedCompleteTree β m} (h : LockedEquiv t₁ t₂) :
    SemiEquiv t₁ t₂ :=
  ⟨t₂.eraseLocks, reducesTo_of_lockedEquiv h (reducesTo_eraseLocks t₂), reducesTo_eraseLocks t₂⟩

theorem semiEquiv_congr {m : ℕ} {t₁ t₂ t₃ t₄ : LockedCompleteTree β m}
    (h₁₃ : LockedEquiv t₁ t₃) (h₂₄ : LockedEquiv t₂ t₄) (h₁₂ : SemiEquiv t₁ t₂) :
    SemiEquiv t₃ t₄ := by
  obtain ⟨u, h₁u, h₂u⟩ := h₁₂
  exact ⟨u, reducesTo_of_lockedEquiv (lockedEquiv_symm h₁₃) h₁u,
    reducesTo_of_lockedEquiv (lockedEquiv_symm h₂₄) h₂u⟩

/-- For any depth `m + 1 ≥ 1` and nontrivial label set `β`, semi-equivalence is not transitive
and is strictly weaker than lock-preserving equivalence. -/
theorem semiEquiv_not_transitive [Nontrivial β] (m : ℕ) :
    ∃ t₁ t₂ t₃ : LockedCompleteTree β (m + 1),
      SemiEquiv t₁ t₂ ∧ SemiEquiv t₁ t₃ ∧ ¬ SemiEquiv t₂ t₃ ∧ ¬ LockedEquiv t₁ t₂ := by
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial β›
  let tx := CompleteBinaryTree.constTree x m
  let ty := CompleteBinaryTree.constTree y m
  let ltx := LockedCompleteTree.ofOrdered tx
  let lty := LockedCompleteTree.ofOrdered ty
  refine ⟨.node x false ltx lty, .node x true ltx lty, .node x true lty ltx,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨.node x tx ty, ?_, ?_⟩
    · exact ⟨rfl, Or.inl ⟨by simpa [ltx] using reducesTo_eraseLocks ltx,
        by simpa [lty] using reducesTo_eraseLocks lty⟩⟩
    · exact ⟨rfl, Or.inl ⟨by simpa [ltx] using reducesTo_eraseLocks ltx,
        by simpa [lty] using reducesTo_eraseLocks lty⟩⟩
  · refine ⟨.node x ty tx, ?_, ?_⟩
    · exact ⟨rfl, Or.inr ⟨rfl, by simpa [ltx] using reducesTo_eraseLocks ltx,
        by simpa [lty] using reducesTo_eraseLocks lty⟩⟩
    · exact ⟨rfl, Or.inl ⟨by simpa [lty] using reducesTo_eraseLocks lty,
        by simpa [ltx] using reducesTo_eraseLocks ltx⟩⟩
  · rintro ⟨u, hu₂, hu₃⟩
    cases u with
    | node z ul ur =>
      have hroot : ∀ {k : ℕ} {t : LockedCompleteTree β k} {v : CompleteBinaryTree β k},
          ReducesTo t v → t.eraseLocks.rootLabel = v.rootLabel := by
        intro k t v h
        cases t <;> cases v
        · exact h
        · exact h.1
      rcases hu₂ with ⟨_, ⟨hl₂, _⟩ | ⟨hfalse, _, _⟩⟩
      · rcases hu₃ with ⟨_, ⟨hl₃, _⟩ | ⟨hfalse, _, _⟩⟩
        · have hx : ul.rootLabel = x := by
            have := hroot hl₂
            simp only [ltx, LockedCompleteTree.eraseLocks_ofOrdered, tx] at this
            cases m <;> simp at this <;> exact this.symm
          have hy : ul.rootLabel = y := by
            have := hroot hl₃
            simp only [lty, LockedCompleteTree.eraseLocks_ofOrdered, ty] at this
            cases m <;> simp at this <;> exact this.symm
          exact hxy (hx.symm.trans hy)
        · cases hfalse
      · cases hfalse
  · intro h
    rcases h with ⟨_, hbool, _⟩
    cases hbool

/-- Impossibility of a metric with respect to semi-equivalence: for any depth `m + 1 ≥ 1` and
nontrivial label set `β`, no function `D` vanishing precisely on semi-equivalent pairs can satisfy
the triangle inequality. -/
theorem no_metric_for_semiEquiv [Nontrivial β] (m : ℕ)
    (D : LockedCompleteTree β (m + 1) → LockedCompleteTree β (m + 1) → ℝ)
    (hB2_nonneg : ∀ t₁ t₂, 0 ≤ D t₁ t₂)
    (hB2_zero : ∀ t₁ t₂, D t₁ t₂ = 0 ↔ SemiEquiv t₁ t₂) :
    ¬ (∀ t₁ t₂ t₃, D t₂ t₃ ≤ D t₁ t₂ + D t₁ t₃) := by
  intro htri
  obtain ⟨t₁, t₂, t₃, h₁₂, h₁₃, h₂₃, _⟩ := semiEquiv_not_transitive (β := β) m
  have hd₁₂ : D t₁ t₂ = 0 := (hB2_zero t₁ t₂).mpr h₁₂
  have hd₁₃ : D t₁ t₃ = 0 := (hB2_zero t₁ t₃).mpr h₁₃
  have hle : D t₂ t₃ ≤ 0 := by linarith [htri t₁ t₂ t₃]
  have hge : 0 ≤ D t₂ t₃ := hB2_nonneg t₂ t₃
  exact h₂₃ ((hB2_zero t₂ t₃).mp (le_antisymm hle hge))

end SemiEquivalence

/-! ### 3. Best-Match Semimetric D_BM* and Algorithm 3 -/

section BestMatchSemimetric

variable {β : Type u}

/-- Dynamic programming algorithm (Algorithm 3) computing the best-match semimetric
`\mathrm{D_{BM}^*}(T_1^*, T_2^*)`: switches subtrees unless both roots carry lock marks. -/
@[expose] def bsmDP [Dist β] (w : ℕ → ℝ) :
    ∀ {m : ℕ}, LockedCompleteTree β m → LockedCompleteTree β m → ℝ
  | 0, .leaf x, .leaf y => w 0 * dist x y
  | _ + 1, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂ =>
      let w' := fun d ↦ w (d + 1)
      let c₁ := bsmDP w' l₁ l₂ + bsmDP w' r₁ r₂
      let c₂ := bsmDP w' l₁ r₂ + bsmDP w' r₁ l₂
      w 0 * dist x y + if lck₁ && lck₂ then c₁ else min c₁ c₂

@[simp, grind =]
theorem bsmDP_leaf [Dist β] (w : ℕ → ℝ) (x y : β) :
    bsmDP w (LockedCompleteTree.leaf x) (LockedCompleteTree.leaf y) =
      w 0 * dist x y := rfl

@[simp, grind =]
theorem bsmDP_node [Dist β] (w : ℕ → ℝ) {m : ℕ} (x y : β) (lck₁ lck₂ : Bool)
    (l₁ r₁ l₂ r₂ : LockedCompleteTree β m) :
    bsmDP w (LockedCompleteTree.node x lck₁ l₁ r₁) (LockedCompleteTree.node y lck₂ l₂ r₂) =
      w 0 * dist x y +
        if lck₁ && lck₂ then
          bsmDP (fun d ↦ w (d + 1)) l₁ l₂ + bsmDP (fun d ↦ w (d + 1)) r₁ r₂
        else
          min (bsmDP (fun d ↦ w (d + 1)) l₁ l₂ + bsmDP (fun d ↦ w (d + 1)) r₁ r₂)
              (bsmDP (fun d ↦ w (d + 1)) l₁ r₂ + bsmDP (fun d ↦ w (d + 1)) r₁ l₂) := rfl

/-- Variational definition of the best-match semimetric `\mathrm{D_{BM}^*}(T_1^*, T_2^*)` as the
infimum of `\mathrm{D_{OT}}(T_1, T_2)` over all `T_1^* \to T_1` and `T_2^* \to T_2`. -/
noncomputable def dBMStar [Dist β] (w : ℕ → ℝ) {m : ℕ}
    (t₁ t₂ : LockedCompleteTree β m) : ℝ :=
  sInf { d : ℝ | ∃ u₁ u₂, ReducesTo t₁ u₁ ∧ ReducesTo t₂ u₂ ∧ orderedDist w u₁ u₂ = d }

/-- Algorithm 3's output `bsmDP w t₁ t₂` is attained by some `t₁ \to u₁` and `t₂ \to u₂`. -/
theorem exists_reducesTo_orderedDist_eq_bsmDP [Dist β] :
    ∀ {m : ℕ} (w : ℕ → ℝ) (t₁ t₂ : LockedCompleteTree β m),
      ∃ u₁ u₂, ReducesTo t₁ u₁ ∧ ReducesTo t₂ u₂ ∧ orderedDist w u₁ u₂ = bsmDP w t₁ t₂
  | 0, w, .leaf x, .leaf y => ⟨.leaf x, .leaf y, rfl, rfl, rfl⟩
  | _ + 1, w, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂ => by
    let w' := fun d ↦ w (d + 1)
    let c₁ := bsmDP w' l₁ l₂ + bsmDP w' r₁ r₂
    let c₂ := bsmDP w' l₁ r₂ + bsmDP w' r₁ l₂
    cases hboth : lck₁ && lck₂
    · by_cases hle : c₁ ≤ c₂
      · obtain ⟨u₁l, u₂l, hl₁, hl₂, hdl⟩ := exists_reducesTo_orderedDist_eq_bsmDP w' l₁ l₂
        obtain ⟨u₁r, u₂r, hr₁, hr₂, hdr⟩ := exists_reducesTo_orderedDist_eq_bsmDP w' r₁ r₂
        refine ⟨.node x u₁l u₁r, .node y u₂l u₂r,
          ⟨rfl, Or.inl ⟨hl₁, hr₁⟩⟩, ⟨rfl, Or.inl ⟨hl₂, hr₂⟩⟩, ?_⟩
        simp only [orderedDist_node, bsmDP_node, hboth, Bool.false_eq_true, ↓reduceIte]
        rw [show (fun d ↦ w (d + 1)) = w' from rfl, hdl, hdr, add_assoc, min_eq_left hle]
      · push Not at hle
        obtain ⟨u₁l, u₂r, hl₁, hr₂, hdlr⟩ := exists_reducesTo_orderedDist_eq_bsmDP w' l₁ r₂
        obtain ⟨u₁r, u₂l, hr₁, hl₂, hdrl⟩ := exists_reducesTo_orderedDist_eq_bsmDP w' r₁ l₂
        rcases Bool.and_eq_false_iff.mp hboth with rfl | rfl
        · refine ⟨.node x u₁r u₁l, .node y u₂l u₂r,
            ⟨rfl, Or.inr ⟨rfl, hl₁, hr₁⟩⟩, ⟨rfl, Or.inl ⟨hl₂, hr₂⟩⟩, ?_⟩
          simp only [orderedDist_node, bsmDP_node, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
          rw [show (fun d ↦ w (d + 1)) = w' from rfl, hdlr, hdrl, add_assoc,
            add_comm (bsmDP w' r₁ l₂) (bsmDP w' l₁ r₂), min_eq_right (le_of_lt hle)]
        · refine ⟨.node x u₁l u₁r, .node y u₂r u₂l,
            ⟨rfl, Or.inl ⟨hl₁, hr₁⟩⟩, ⟨rfl, Or.inr ⟨rfl, hl₂, hr₂⟩⟩, ?_⟩
          simp only [orderedDist_node, bsmDP_node, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
          rw [show (fun d ↦ w (d + 1)) = w' from rfl, hdlr, hdrl, add_assoc,
            min_eq_right (le_of_lt hle)]
    · obtain ⟨u₁l, u₂l, hl₁, hl₂, hdl⟩ := exists_reducesTo_orderedDist_eq_bsmDP w' l₁ l₂
      obtain ⟨u₁r, u₂r, hr₁, hr₂, hdr⟩ := exists_reducesTo_orderedDist_eq_bsmDP w' r₁ r₂
      refine ⟨.node x u₁l u₁r, .node y u₂l u₂r,
        ⟨rfl, Or.inl ⟨hl₁, hr₁⟩⟩, ⟨rfl, Or.inl ⟨hl₂, hr₂⟩⟩, ?_⟩
      simp only [orderedDist_node, bsmDP_node, hboth, ↓reduceIte, hdl, hdr, w']
      ring

/-- Lower bound: `bsmDP w t₁ t₂ ≤ orderedDist w u₁ u₂` whenever `t₁ \to u₁` and `t₂ \to u₂`. -/
theorem bsmDP_le_orderedDist_of_reducesTo [Dist β] :
    ∀ {m : ℕ} (w : ℕ → ℝ) {t₁ t₂ : LockedCompleteTree β m} {u₁ u₂ : CompleteBinaryTree β m},
      ReducesTo t₁ u₁ → ReducesTo t₂ u₂ → bsmDP w t₁ t₂ ≤ orderedDist w u₁ u₂
  | 0, w, .leaf _, .leaf _, .leaf _, .leaf _, h₁, h₂ => by
    simp only [reducesTo_leaf] at h₁ h₂
    subst h₁; subst h₂
    exact le_rfl
  | _ + 1, w, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂, .node x' u₁l u₁r, .node y' u₂l u₂r,
      h₁, h₂ => by
    simp only [reducesTo_node] at h₁ h₂
    rcases h₁ with ⟨rfl, ⟨hl₁, hr₁⟩ | ⟨hf₁, hlr₁, hrl₁⟩⟩ <;>
    rcases h₂ with ⟨rfl, ⟨hl₂, hr₂⟩ | ⟨hf₂, hlr₂, hrl₂⟩⟩
    · have ih₁ := bsmDP_le_orderedDist_of_reducesTo (fun d ↦ w (d + 1)) hl₁ hl₂
      have ih₂ := bsmDP_le_orderedDist_of_reducesTo (fun d ↦ w (d + 1)) hr₁ hr₂
      simp only [bsmDP_node, orderedDist_node]
      split_ifs
      · linarith
      · have hmin : min (bsmDP (fun d ↦ w (d + 1)) l₁ l₂ + bsmDP (fun d ↦ w (d + 1)) r₁ r₂)
            (bsmDP (fun d ↦ w (d + 1)) l₁ r₂ + bsmDP (fun d ↦ w (d + 1)) r₁ l₂) ≤
            bsmDP (fun d ↦ w (d + 1)) l₁ l₂ + bsmDP (fun d ↦ w (d + 1)) r₁ r₂ := min_le_left _ _
        linarith
    · have ih₁ := bsmDP_le_orderedDist_of_reducesTo (fun d ↦ w (d + 1)) hl₁ hrl₂
      have ih₂ := bsmDP_le_orderedDist_of_reducesTo (fun d ↦ w (d + 1)) hr₁ hlr₂
      simp only [bsmDP_node, orderedDist_node, hf₂, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      have hmin : min (bsmDP (fun d ↦ w (d + 1)) l₁ l₂ + bsmDP (fun d ↦ w (d + 1)) r₁ r₂)
          (bsmDP (fun d ↦ w (d + 1)) l₁ r₂ + bsmDP (fun d ↦ w (d + 1)) r₁ l₂) ≤
          bsmDP (fun d ↦ w (d + 1)) l₁ r₂ + bsmDP (fun d ↦ w (d + 1)) r₁ l₂ := min_le_right _ _
      linarith
    · have ih₁ := bsmDP_le_orderedDist_of_reducesTo (fun d ↦ w (d + 1)) hlr₁ hr₂
      have ih₂ := bsmDP_le_orderedDist_of_reducesTo (fun d ↦ w (d + 1)) hrl₁ hl₂
      simp only [bsmDP_node, orderedDist_node, hf₁, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      have hmin : min (bsmDP (fun d ↦ w (d + 1)) l₁ l₂ + bsmDP (fun d ↦ w (d + 1)) r₁ r₂)
          (bsmDP (fun d ↦ w (d + 1)) l₁ r₂ + bsmDP (fun d ↦ w (d + 1)) r₁ l₂) ≤
          bsmDP (fun d ↦ w (d + 1)) l₁ r₂ + bsmDP (fun d ↦ w (d + 1)) r₁ l₂ := min_le_right _ _
      linarith
    · have ih₁ := bsmDP_le_orderedDist_of_reducesTo (fun d ↦ w (d + 1)) hlr₁ hlr₂
      have ih₂ := bsmDP_le_orderedDist_of_reducesTo (fun d ↦ w (d + 1)) hrl₁ hrl₂
      simp only [bsmDP_node, orderedDist_node, hf₁, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      have hmin : min (bsmDP (fun d ↦ w (d + 1)) l₁ l₂ + bsmDP (fun d ↦ w (d + 1)) r₁ r₂)
          (bsmDP (fun d ↦ w (d + 1)) l₁ r₂ + bsmDP (fun d ↦ w (d + 1)) r₁ l₂) ≤
          bsmDP (fun d ↦ w (d + 1)) l₁ l₂ + bsmDP (fun d ↦ w (d + 1)) r₁ r₂ := min_le_left _ _
      linarith

/-- Equivalence between the variational definition `\mathrm{D_{BM}^*}(T_1^*, T_2^*)` and
Algorithm 3 (`bsmDP`). -/
theorem dBMStar_eq_bsmDP [Dist β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : LockedCompleteTree β m) :
    dBMStar w t₁ t₂ = bsmDP w t₁ t₂ := by
  let S : Set ℝ :=
    { d : ℝ | ∃ u₁ u₂, ReducesTo t₁ u₁ ∧ ReducesTo t₂ u₂ ∧ orderedDist w u₁ u₂ = d }
  have hne : S.Nonempty :=
    ⟨orderedDist w t₁.eraseLocks t₂.eraseLocks, t₁.eraseLocks, t₂.eraseLocks,
      reducesTo_eraseLocks t₁, reducesTo_eraseLocks t₂, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨bsmDP w t₁ t₂, ?_⟩
    rintro d ⟨u₁, u₂, h₁, h₂, rfl⟩
    exact bsmDP_le_orderedDist_of_reducesTo w h₁ h₂
  apply le_antisymm
  · obtain ⟨u₁, u₂, h₁, h₂, heq⟩ := exists_reducesTo_orderedDist_eq_bsmDP w t₁ t₂
    exact csInf_le hbdd ⟨u₁, u₂, h₁, h₂, heq⟩
  · refine le_csInf hne ?_
    rintro d ⟨u₁, u₂, h₁, h₂, rfl⟩
    exact bsmDP_le_orderedDist_of_reducesTo w h₁ h₂

end BestMatchSemimetric

/-! ### 4. Semimetric Criteria (B1)–(B3) and Specializations -/

section SemimetricProperties

variable {β : Type u}

/-- Criterion (B1): Symmetry `\mathrm{D_{BM}^*}(T_1^*, T_2^*) = \mathrm{D_{BM}^*}(T_2^*, T_1^*)`. -/
theorem bsmDP_comm [PseudoMetricSpace β] :
    ∀ {m : ℕ} (w : ℕ → ℝ) (t₁ t₂ : LockedCompleteTree β m),
      bsmDP w t₁ t₂ = bsmDP w t₂ t₁
  | 0, w, .leaf x, .leaf y => by simp [dist_comm]
  | _ + 1, w, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂ => by
    simp only [bsmDP_node, dist_comm, Bool.and_comm lck₁ lck₂]
    rw [bsmDP_comm (fun d ↦ w (d + 1)) l₁ l₂, bsmDP_comm (fun d ↦ w (d + 1)) r₁ r₂,
      bsmDP_comm (fun d ↦ w (d + 1)) l₁ r₂, bsmDP_comm (fun d ↦ w (d + 1)) r₁ l₂]
    have h1 : bsmDP (fun d ↦ w (d + 1)) l₂ r₁ + bsmDP (fun d ↦ w (d + 1)) r₂ l₁ =
        bsmDP (fun d ↦ w (d + 1)) r₂ l₁ + bsmDP (fun d ↦ w (d + 1)) l₂ r₁ := add_comm _ _
    rw [h1]

/-- Criterion (B2a): Non-negativity `\mathrm{D_{BM}^*}(T_1^*, T_2^*) \ge 0`. -/
theorem bsmDP_nonneg [PseudoMetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (t₁ t₂ : LockedCompleteTree β m) :
    0 ≤ bsmDP w t₁ t₂ := by
  obtain ⟨u₁, u₂, _, _, heq⟩ := exists_reducesTo_orderedDist_eq_bsmDP w t₁ t₂
  rw [← heq]
  exact orderedDist_nonneg hw u₁ u₂

/-- Criterion (B2b): `\mathrm{D_{BM}^*}(T_1^*, T_2^*) = 0 \iff T_1^* \approx T_2^*`. -/
theorem bsmDP_eq_zero_iff_semiEquiv [MetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (t₁ t₂ : LockedCompleteTree β m) :
    bsmDP w t₁ t₂ = 0 ↔ SemiEquiv t₁ t₂ := by
  constructor
  · intro hzero
    obtain ⟨u₁, u₂, h₁, h₂, heq⟩ := exists_reducesTo_orderedDist_eq_bsmDP w t₁ t₂
    rw [← heq] at hzero
    have hEq : u₁ = u₂ := (orderedDist_eq_zero_iff hw u₁ u₂).mp hzero
    subst hEq
    exact ⟨u₁, h₁, h₂⟩
  · rintro ⟨u, h₁, h₂⟩
    apply le_antisymm
    · have hle := bsmDP_le_orderedDist_of_reducesTo w h₁ h₂
      rw [orderedDist_self] at hle
      exact hle
    · exact bsmDP_nonneg hw t₁ t₂

/-- Two-sided invariance of `\mathrm{D_{BM}^*}` under lock-preserving equivalence `~`. -/
theorem bsmDP_congr [Dist β] {m : ℕ} (w : ℕ → ℝ) {t₁ t₁' t₂ t₂' : LockedCompleteTree β m}
    (h₁ : LockedEquiv t₁ t₁') (h₂ : LockedEquiv t₂ t₂') :
    bsmDP w t₁ t₂ = bsmDP w t₁' t₂' := by
  apply le_antisymm
  · obtain ⟨u₁, u₂, hu₁, hu₂, heq⟩ := exists_reducesTo_orderedDist_eq_bsmDP w t₁' t₂'
    rw [← heq]
    exact bsmDP_le_orderedDist_of_reducesTo w
      (reducesTo_of_lockedEquiv h₁ hu₁) (reducesTo_of_lockedEquiv h₂ hu₂)
  · obtain ⟨u₁, u₂, hu₁, hu₂, heq⟩ := exists_reducesTo_orderedDist_eq_bsmDP w t₁ t₂
    rw [← heq]
    exact bsmDP_le_orderedDist_of_reducesTo w
      (reducesTo_of_lockedEquiv (lockedEquiv_symm h₁) hu₁)
      (reducesTo_of_lockedEquiv (lockedEquiv_symm h₂) hu₂)

/-- Criterion (B3): `T_1^* \sim T_2^*` implies
`\mathrm{D_{BM}^*}(T_1^*, T_3^*) = \mathrm{D_{BM}^*}(T_2^*, T_3^*)`. -/
theorem bsmDP_congr_left [Dist β] {m : ℕ} (w : ℕ → ℝ) {t₁ t₂ : LockedCompleteTree β m}
    (h : LockedEquiv t₁ t₂) (t₃ : LockedCompleteTree β m) :
    bsmDP w t₁ t₃ = bsmDP w t₂ t₃ :=
  bsmDP_congr w h (lockedEquiv_refl t₃)

/-- On fully unlocked trees (`ofUnordered`), `\mathrm{D_{BM}^*}` reduces to `\mathrm{D_{BM}}`. -/
theorem bsmDP_ofUnordered_eq_bmDP [Dist β] :
    ∀ {m : ℕ} (w : ℕ → ℝ) (t₁ t₂ : CompleteBinaryTree β m),
      bsmDP w (LockedCompleteTree.ofUnordered t₁) (LockedCompleteTree.ofUnordered t₂) =
        bmDP w t₁ t₂
  | 0, w, .leaf x, .leaf y => rfl
  | _ + 1, w, .node x l₁ r₁, .node y l₂ r₂ => by
    simp only [LockedCompleteTree.ofUnordered_node, bsmDP_node, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, bmDP_node]
    rw [bsmDP_ofUnordered_eq_bmDP (fun d ↦ w (d + 1)) l₁ l₂,
      bsmDP_ofUnordered_eq_bmDP (fun d ↦ w (d + 1)) r₁ r₂,
      bsmDP_ofUnordered_eq_bmDP (fun d ↦ w (d + 1)) l₁ r₂,
      bsmDP_ofUnordered_eq_bmDP (fun d ↦ w (d + 1)) r₁ l₂]

/-- On fully locked (ordered) trees (`ofOrdered`), `\mathrm{D_{BM}^*}` reduces to
`\mathrm{D_{OT}}`. -/
theorem bsmDP_ofOrdered_eq_orderedDist [Dist β] :
    ∀ {m : ℕ} (w : ℕ → ℝ) (t₁ t₂ : CompleteBinaryTree β m),
      bsmDP w (LockedCompleteTree.ofOrdered t₁) (LockedCompleteTree.ofOrdered t₂) =
        orderedDist w t₁ t₂
  | 0, w, .leaf x, .leaf y => rfl
  | _ + 1, w, .node x l₁ r₁, .node y l₂ r₂ => by
    simp only [LockedCompleteTree.ofOrdered_node, bsmDP_node, Bool.and_self, ↓reduceIte,
      orderedDist_node]
    rw [bsmDP_ofOrdered_eq_orderedDist (fun d ↦ w (d + 1)) l₁ l₂,
      bsmDP_ofOrdered_eq_orderedDist (fun d ↦ w (d + 1)) r₁ r₂]
    ring

namespace PartiallyOrderedCompleteTree

/-- Best-match semimetric `\mathrm{D_{BM}^*}` descended to the quotient space `\mathcal{P}` of
partially ordered labeled trees. -/
@[expose] def dBMStar [Dist β] (w : ℕ → ℝ) {m : ℕ} :
    PartiallyOrderedCompleteTree β m → PartiallyOrderedCompleteTree β m → ℝ :=
  Quotient.lift₂ (bsmDP w) (fun _ _ _ _ h₁ h₂ ↦ bsmDP_congr w h₁ h₂)

@[simp, grind =]
theorem dBMStar_mk [Dist β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : LockedCompleteTree β m) :
    dBMStar w (Quotient.mk (lockedEquivSetoid β m) t₁)
        (Quotient.mk (lockedEquivSetoid β m) t₂) =
      bsmDP w t₁ t₂ := rfl

/-- Semi-equivalence `\approx` descended to the quotient space `\mathcal{P}` of partially ordered
trees. -/
def SemiEquiv {m : ℕ} :
    PartiallyOrderedCompleteTree β m → PartiallyOrderedCompleteTree β m → Prop :=
  Quotient.lift₂ Papers.arxiv_2103_11553.SemiEquiv
    (fun _ _ _ _ h₁ h₂ ↦ propext ⟨semiEquiv_congr h₁ h₂,
      semiEquiv_congr (lockedEquiv_symm h₁) (lockedEquiv_symm h₂)⟩)

@[simp, grind =]
theorem semiEquiv_mk {m : ℕ} (t₁ t₂ : LockedCompleteTree β m) :
    SemiEquiv (Quotient.mk (lockedEquivSetoid β m) t₁)
        (Quotient.mk (lockedEquivSetoid β m) t₂) ↔
      Papers.arxiv_2103_11553.SemiEquiv t₁ t₂ := Iff.rfl

/-- Criterion (B1) on the quotient space `\mathcal{P}`: symmetry. -/
theorem dBMStar_comm [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ}
    (q₁ q₂ : PartiallyOrderedCompleteTree β m) :
    dBMStar w q₁ q₂ = dBMStar w q₂ q₁ :=
  Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ ↦ bsmDP_comm w t₁ t₂

/-- Criterion (B2a) on the quotient space `\mathcal{P}`: non-negativity. -/
theorem dBMStar_nonneg [PseudoMetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (q₁ q₂ : PartiallyOrderedCompleteTree β m) :
    0 ≤ dBMStar w q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ ↦ bsmDP_nonneg hw t₁ t₂

/-- Criterion (B2b) on the quotient space `\mathcal{P}`: zero distance iff semi-equivalent. -/
theorem dBMStar_eq_zero_iff [MetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (q₁ q₂ : PartiallyOrderedCompleteTree β m) :
    dBMStar w q₁ q₂ = 0 ↔ SemiEquiv q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ ↦ bsmDP_eq_zero_iff_semiEquiv hw t₁ t₂

end PartiallyOrderedCompleteTree

end SemimetricProperties

/-! ### 5. Uncompleted Locked Trees, Completion-Depth Invariance, and Space P (Alg. 3 Step 2) -/

section UncompletedLockedTrees

/-- An uncompleted rooted ordered binary tree with labels in `α` where internal vertices may
carry lock marks (`true` = locked / ordered vertex, `false` = unlocked / unordered vertex). -/
inductive LockedBinaryTree (α : Type u) : Type u where
  | nil : LockedBinaryTree α
  | node (val : α) (locked : Bool) (left right : LockedBinaryTree α) : LockedBinaryTree α
  deriving DecidableEq, Repr

/-- Effective lock mark of a vertex: leaves (`.nil, .nil`) have no children to order (`false`),
while non-leaf vertices preserve their lock mark `lck`. -/
@[expose] def effectiveLocked {α : Type u} (lck : Bool) :
    LockedBinaryTree α → LockedBinaryTree α → Bool
  | .nil, .nil => false
  | _, _ => lck

/-- Edge depth of an uncompleted locked binary tree. -/
@[expose] def lockedEdgeDepth {α : Type u} : LockedBinaryTree α → ℕ
  | .nil => 0
  | .node _ _ .nil .nil => 0
  | .node _ _ l r => max (lockedEdgeDepth l) (lockedEdgeDepth r) + 1

@[simp, grind =]
theorem lockedEdgeDepth_nil {α : Type u} : lockedEdgeDepth (.nil : LockedBinaryTree α) = 0 := rfl

@[simp, grind =]
theorem lockedEdgeDepth_singleton {α : Type u} (a : α) (lck : Bool) :
    lockedEdgeDepth (LockedBinaryTree.node a lck .nil .nil) = 0 := rfl

theorem lockedEdgeDepth_left_le {α : Type u} {a : α} {lck : Bool}
    {l r : LockedBinaryTree α} {m : ℕ}
    (h : lockedEdgeDepth (.node a lck l r) ≤ m + 1) : lockedEdgeDepth l ≤ m := by
  cases l with
  | nil => exact Nat.zero_le m
  | node lv llck ll lr =>
    have hd : lockedEdgeDepth (.node a lck (.node lv llck ll lr) r) =
        max (lockedEdgeDepth (.node lv llck ll lr)) (lockedEdgeDepth r) + 1 := rfl
    rw [hd] at h
    exact le_trans (Nat.le_max_left _ _) (Nat.succ_le_succ_iff.mp h)

theorem lockedEdgeDepth_right_le {α : Type u} {a : α} {lck : Bool}
    {l r : LockedBinaryTree α} {m : ℕ}
    (h : lockedEdgeDepth (.node a lck l r) ≤ m + 1) : lockedEdgeDepth r ≤ m := by
  cases r with
  | nil => exact Nat.zero_le m
  | node rv rlck rl rr =>
    cases l with
    | nil =>
      have hd : lockedEdgeDepth (.node a lck .nil (.node rv rlck rl rr)) =
          max 0 (lockedEdgeDepth (.node rv rlck rl rr)) + 1 := rfl
      rw [hd] at h
      exact le_trans (Nat.le_max_right _ _) (Nat.succ_le_succ_iff.mp h)
    | node lv llck ll lr =>
      have hd : lockedEdgeDepth (.node a lck (.node lv llck ll lr) (.node rv rlck rl rr)) =
          max (lockedEdgeDepth (.node lv llck ll lr))
            (lockedEdgeDepth (.node rv rlck rl rr)) + 1 := rfl
      rw [hd] at h
      exact le_trans (Nat.le_max_right _ _) (Nat.succ_le_succ_iff.mp h)

/-- Level-`m` completion `\bar{T}^*(m)` of an uncompleted locked binary tree (Algorithm 3 Step 2),
padding missing vertices with unlocked null (`none`) vertices. -/
@[expose] def completeLockedTree {α : Type u} :
    LockedBinaryTree α → ∀ m : ℕ, LockedCompleteTree (Option α) m
  | .nil, 0 => .leaf none
  | .nil, m + 1 => .node none false (completeLockedTree .nil m) (completeLockedTree .nil m)
  | .node a _ _ _, 0 => .leaf (some a)
  | .node a lck l r, m + 1 =>
      .node (some a) (effectiveLocked lck l r) (completeLockedTree l m) (completeLockedTree r m)

@[simp, grind =]
theorem completeLockedTree_nil {α : Type u} (m : ℕ) :
    completeLockedTree (.nil : LockedBinaryTree α) m =
      LockedCompleteTree.ofUnordered (CompleteBinaryTree.constTree none m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [completeLockedTree, ih]

@[simp, grind =]
theorem completeLockedTree_node_zero {α : Type u} (a : α) (lck : Bool)
    (l r : LockedBinaryTree α) :
    completeLockedTree (.node a lck l r) 0 = .leaf (some a) := rfl

@[simp, grind =]
theorem completeLockedTree_node_succ {α : Type u} (a : α) (lck : Bool)
    (l r : LockedBinaryTree α) (m : ℕ) :
    completeLockedTree (.node a lck l r) (m + 1) =
      .node (some a) (effectiveLocked lck l r)
        (completeLockedTree l m) (completeLockedTree r m) := rfl

theorem completeLockedTree_eq_of_lockedEdgeDepth_zero {α : Type u} :
    ∀ {t : LockedBinaryTree α} (_h : lockedEdgeDepth t = 0) (m : ℕ),
      ∃ x lck, completeLockedTree t 0 = .leaf x ∧
        completeLockedTree t (m + 1) =
          .node x lck
            (LockedCompleteTree.ofUnordered (CompleteBinaryTree.constTree none m))
            (LockedCompleteTree.ofUnordered (CompleteBinaryTree.constTree none m))
  | .nil, _, m => ⟨none, false, rfl, by simp⟩
  | .node a lck .nil .nil, _, m => ⟨some a, false, rfl, by simp [effectiveLocked]⟩
  | .node a lck (.node _ _ _ _) _, h, _ => by simp [lockedEdgeDepth] at h
  | .node a lck .nil (.node _ _ _ _), h, _ => by simp [lockedEdgeDepth] at h

/-- Lock-preserving equivalence `T_1^* \sim T_2^*` on uncompleted `LockedBinaryTree α`. -/
@[expose] def OrderedLockedEquiv {α : Type u} : LockedBinaryTree α → LockedBinaryTree α → Prop
  | .nil, .nil => True
  | .nil, .node _ _ _ _ => False
  | .node _ _ _ _, .nil => False
  | .node a lck₁ l₁ r₁, .node b lck₂ l₂ r₂ =>
      a = b ∧ effectiveLocked lck₁ l₁ r₁ = effectiveLocked lck₂ l₂ r₂ ∧
        ((OrderedLockedEquiv l₁ l₂ ∧ OrderedLockedEquiv r₁ r₂) ∨
          (effectiveLocked lck₁ l₁ r₁ = false ∧
            OrderedLockedEquiv l₁ r₂ ∧ OrderedLockedEquiv r₁ l₂))

/-- Uncompleted locked trees of edge depth `≤ m` are lock-preserving equivalent iff their
level-`m` completions are `LockedEquiv`. -/
theorem orderedLockedEquiv_iff_lockedEquiv_complete {α : Type u} :
    ∀ {m : ℕ} {t₁ t₂ : LockedBinaryTree α},
      lockedEdgeDepth t₁ ≤ m → lockedEdgeDepth t₂ ≤ m →
      (OrderedLockedEquiv t₁ t₂ ↔
        LockedEquiv (completeLockedTree t₁ m) (completeLockedTree t₂ m))
  | 0, .nil, .nil, _, _ => by simp [OrderedLockedEquiv, lockedEquiv_refl]
  | 0, .nil, .node _ _ _ _, _, _ => by simp [OrderedLockedEquiv]
  | 0, .node _ _ _ _, .nil, _, _ => by simp [OrderedLockedEquiv]
  | 0, .node a lck₁ l₁ r₁, .node b lck₂ l₂ r₂, h₁, h₂ => by
    have hd₁ : lockedEdgeDepth (.node a lck₁ l₁ r₁) = 0 := Nat.eq_zero_of_le_zero h₁
    have hd₂ : lockedEdgeDepth (.node b lck₂ l₂ r₂) = 0 := Nat.eq_zero_of_le_zero h₂
    cases l₁ <;> cases r₁ <;> cases l₂ <;> cases r₂ <;>
      simp [lockedEdgeDepth] at hd₁ hd₂ ⊢
    simp [OrderedLockedEquiv, effectiveLocked]
  | m + 1, .nil, .nil, _, _ => by simp [OrderedLockedEquiv, lockedEquiv_refl]
  | m + 1, .nil, .node _ _ _ _, _, _ => by simp [OrderedLockedEquiv]
  | m + 1, .node _ _ _ _, .nil, _, _ => by simp [OrderedLockedEquiv]
  | m + 1, .node a lck₁ l₁ r₁, .node b lck₂ l₂ r₂, h₁, h₂ => by
    have hl₁ := lockedEdgeDepth_left_le h₁
    have hr₁ := lockedEdgeDepth_right_le h₁
    have hl₂ := lockedEdgeDepth_left_le h₂
    have hr₂ := lockedEdgeDepth_right_le h₂
    simp only [OrderedLockedEquiv, completeLockedTree_node_succ, lockedEquiv_node,
      Option.some.injEq]
    rw [orderedLockedEquiv_iff_lockedEquiv_complete hl₁ hl₂,
      orderedLockedEquiv_iff_lockedEquiv_complete hr₁ hr₂,
      orderedLockedEquiv_iff_lockedEquiv_complete hl₁ hr₂,
      orderedLockedEquiv_iff_lockedEquiv_complete hr₁ hl₂]

theorem orderedLockedEquiv_refl {α : Type u} (t : LockedBinaryTree α) :
    OrderedLockedEquiv t t :=
  (orderedLockedEquiv_iff_lockedEquiv_complete le_rfl le_rfl).mpr (lockedEquiv_refl _)

theorem orderedLockedEquiv_symm {α : Type u} {t₁ t₂ : LockedBinaryTree α}
    (h : OrderedLockedEquiv t₁ t₂) : OrderedLockedEquiv t₂ t₁ := by
  have h₁ := orderedLockedEquiv_iff_lockedEquiv_complete
    (Nat.le_max_left (lockedEdgeDepth t₁) (lockedEdgeDepth t₂))
    (Nat.le_max_right (lockedEdgeDepth t₁) (lockedEdgeDepth t₂))
  have h₂ := orderedLockedEquiv_iff_lockedEquiv_complete
    (Nat.le_max_right (lockedEdgeDepth t₁) (lockedEdgeDepth t₂))
    (Nat.le_max_left (lockedEdgeDepth t₁) (lockedEdgeDepth t₂))
  exact h₂.mpr (lockedEquiv_symm (h₁.mp h))

theorem orderedLockedEquiv_trans {α : Type u} {t₁ t₂ t₃ : LockedBinaryTree α}
    (h₁₂ : OrderedLockedEquiv t₁ t₂) (h₂₃ : OrderedLockedEquiv t₂ t₃) :
    OrderedLockedEquiv t₁ t₃ := by
  let m := max (lockedEdgeDepth t₁) (max (lockedEdgeDepth t₂) (lockedEdgeDepth t₃))
  have hm₁ : lockedEdgeDepth t₁ ≤ m := le_max_left _ _
  have hm₂ : lockedEdgeDepth t₂ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm₃ : lockedEdgeDepth t₃ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA := (orderedLockedEquiv_iff_lockedEquiv_complete hm₁ hm₂).mp h₁₂
  have hB := (orderedLockedEquiv_iff_lockedEquiv_complete hm₂ hm₃).mp h₂₃
  exact (orderedLockedEquiv_iff_lockedEquiv_complete hm₁ hm₃).mpr (lockedEquiv_trans hA hB)

theorem orderedLockedEquiv_equivalence (α : Type u) :
    Equivalence (OrderedLockedEquiv (α := α)) where
  refl := orderedLockedEquiv_refl
  symm := orderedLockedEquiv_symm
  trans := orderedLockedEquiv_trans

/-- Setoid of lock-preserving equivalence `T_1^* \sim T_2^*` on uncompleted
`LockedBinaryTree α`. -/
@[expose] def orderedLockedEquivSetoid (α : Type u) : Setoid (LockedBinaryTree α) where
  r := OrderedLockedEquiv
  iseqv := orderedLockedEquiv_equivalence α

/-- The depth-independent space `\mathcal{P}` of rooted partially ordered labeled binary trees
of arbitrary depth. -/
abbrev PartiallyOrderedTree (α : Type u) : Type u :=
  Quotient (orderedLockedEquivSetoid α)

/-- Uncompleted reduction `T^* \to T` to an ordered `BinaryTree α`. -/
def OrderedReducesTo {α : Type u} : LockedBinaryTree α → BinaryTree α → Prop
  | .nil, .nil => True
  | .nil, .node _ _ _ => False
  | .node _ _ _ _, .nil => False
  | .node a lck l₁ r₁, .node b l₂ r₂ =>
      a = b ∧ ((OrderedReducesTo l₁ l₂ ∧ OrderedReducesTo r₁ r₂) ∨
        (effectiveLocked lck l₁ r₁ = false ∧
          OrderedReducesTo l₁ r₂ ∧ OrderedReducesTo r₁ l₂))

theorem orderedReducesTo_edgeDepth_le {α : Type u} :
    ∀ {t : LockedBinaryTree α} {u : BinaryTree α},
      OrderedReducesTo t u → edgeDepth u ≤ lockedEdgeDepth t
  | .nil, .nil, _ => le_rfl
  | .node _ _ .nil .nil, .node _ .nil .nil, _ => le_rfl
  | .node _ _ .nil .nil, .node _ (.node _ _ _) _, h => by simp [OrderedReducesTo] at h
  | .node _ _ .nil .nil, .node _ .nil (.node _ _ _), h => by simp [OrderedReducesTo] at h
  | .node a lck l₁ r₁, .node b l₂ r₂, h => by
    have h₁ : edgeDepth l₂ ≤ lockedEdgeDepth l₁ ∧ edgeDepth r₂ ≤ lockedEdgeDepth r₁ ∨
        edgeDepth l₂ ≤ lockedEdgeDepth r₁ ∧ edgeDepth r₂ ≤ lockedEdgeDepth l₁ := by
      rcases h.2 with ⟨hl, hr⟩ | ⟨_, hl, hr⟩
      · exact Or.inl ⟨orderedReducesTo_edgeDepth_le hl, orderedReducesTo_edgeDepth_le hr⟩
      · exact Or.inr ⟨orderedReducesTo_edgeDepth_le hr, orderedReducesTo_edgeDepth_le hl⟩
    have hmax : max (edgeDepth l₂) (edgeDepth r₂) ≤
        max (lockedEdgeDepth l₁) (lockedEdgeDepth r₁) := by
      rcases h₁ with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
    have hu_le : edgeDepth (.node b l₂ r₂) ≤ max (edgeDepth l₂) (edgeDepth r₂) + 1 := by
      cases l₂ with
      | nil =>
        cases r₂ with
        | nil => exact Nat.zero_le _
        | node _ _ _ =>
          rw [edgeDepth_node_right_ne_nil b .nil (by simp)]
      | node _ _ _ =>
        rw [edgeDepth_node_left_ne_nil b (by simp) r₂]
    have ht_eq : ∀ (hnon : l₁ ≠ .nil ∨ r₁ ≠ .nil),
        lockedEdgeDepth (.node a lck l₁ r₁) =
          max (lockedEdgeDepth l₁) (lockedEdgeDepth r₁) + 1 := by
      intro hnon
      cases l₁ <;> cases r₁ <;> simp [lockedEdgeDepth] at hnon ⊢
    by_cases hnon : l₁ ≠ .nil ∨ r₁ ≠ .nil
    · rw [ht_eq hnon]
      omega
    · have hl1 : l₁ = .nil := by tauto
      have hr1 : r₁ = .nil := by tauto
      subst hl1; subst hr1
      cases l₂ <;> cases r₂ <;> simp [OrderedReducesTo] at h ⊢

theorem orderedReducesTo_iff_reducesTo_complete {α : Type u} :
    ∀ {m : ℕ} {t : LockedBinaryTree α} {u : BinaryTree α},
      lockedEdgeDepth t ≤ m → edgeDepth u ≤ m →
      (OrderedReducesTo t u ↔ ReducesTo (completeLockedTree t m) (completeTree u m))
  | 0, .nil, .nil, _, _ => by simp [OrderedReducesTo, reducesTo_leaf]
  | 0, .nil, .node _ _ _, _, _ => by simp [OrderedReducesTo]
  | 0, .node _ _ _ _, .nil, _, _ => by simp [OrderedReducesTo]
  | 0, .node a lck l₁ r₁, .node b l₂ r₂, h₁, h₂ => by
    have hd₁ : lockedEdgeDepth (.node a lck l₁ r₁) = 0 := Nat.eq_zero_of_le_zero h₁
    have hd₂ : edgeDepth (.node b l₂ r₂) = 0 := Nat.eq_zero_of_le_zero h₂
    cases l₁ <;> cases r₁ <;> simp [lockedEdgeDepth] at hd₁
    cases l₂ with
    | node _ _ _ =>
      rw [edgeDepth_node_left_ne_nil b (by simp) r₂] at hd₂
      omega
    | nil =>
      cases r₂ with
      | node _ _ _ =>
        rw [edgeDepth_node_right_ne_nil b .nil (by simp)] at hd₂
        omega
      | nil => simp [OrderedReducesTo]
  | m + 1, .nil, .nil, _, _ => by
    simp only [OrderedReducesTo, completeLockedTree_nil, completeTree_nil]
    simpa [LockedCompleteTree.ofUnordered] using
      reducesTo_eraseLocks
        (LockedCompleteTree.ofUnordered (CompleteBinaryTree.constTree none (m + 1)))
  | m + 1, .nil, .node _ _ _, _, _ => by simp [OrderedReducesTo]
  | m + 1, .node _ _ _ _, .nil, _, _ => by simp [OrderedReducesTo]
  | m + 1, .node a lck l₁ r₁, .node b l₂ r₂, h₁, h₂ => by
    have hl₁ := lockedEdgeDepth_left_le h₁
    have hr₁ := lockedEdgeDepth_right_le h₁
    have hl₂ := edgeDepth_left_le h₂
    have hr₂ := edgeDepth_right_le h₂
    simp only [OrderedReducesTo, completeLockedTree_node_succ, completeTree_node_succ,
      reducesTo_node, Option.some.injEq]
    rw [orderedReducesTo_iff_reducesTo_complete hl₁ hl₂,
      orderedReducesTo_iff_reducesTo_complete hr₁ hr₂,
      orderedReducesTo_iff_reducesTo_complete hl₁ hr₂,
      orderedReducesTo_iff_reducesTo_complete hr₁ hl₂]

private def extractBinaryTree {α : Type u} :
    ∀ {m : ℕ}, CompleteBinaryTree (Option α) m → BinaryTree α
  | 0, .leaf none => .nil
  | 0, .leaf (some a) => .node a .nil .nil
  | _ + 1, .node none _ _ => .nil
  | _ + 1, .node (some a) l r => .node a (extractBinaryTree l) (extractBinaryTree r)

private theorem orderedReducesTo_extractBinaryTree_of_reducesTo {α : Type u} :
    ∀ {m : ℕ} {t : LockedBinaryTree α} {u : CompleteBinaryTree (Option α) m},
      lockedEdgeDepth t ≤ m → ReducesTo (completeLockedTree t m) u →
      OrderedReducesTo t (extractBinaryTree u)
  | 0, .nil, .leaf none, _, _ => trivial
  | 0, .nil, .leaf (some _), _, h => by simp [reducesTo_leaf] at h
  | 0, .node a lck l₁ r₁, .leaf none, _, h => by simp [reducesTo_leaf] at h
  | 0, .node a lck l₁ r₁, .leaf (some b), ht, h => by
    have hd : lockedEdgeDepth (.node a lck l₁ r₁) = 0 := Nat.eq_zero_of_le_zero ht
    cases l₁ <;> cases r₁ <;> simp [lockedEdgeDepth] at hd
    simp only [completeLockedTree_node_zero, reducesTo_leaf, Option.some.injEq] at h
    simp [extractBinaryTree, OrderedReducesTo, h]
  | m + 1, .nil, .node none _ _, _, _ => trivial
  | m + 1, .nil, .node (some _) _ _, _, h => by
    simp [completeLockedTree_nil, reducesTo_node] at h
  | m + 1, .node _ _ _ _, .node none _ _, _, h => by
    simp [completeLockedTree_node_succ, reducesTo_node] at h
  | m + 1, .node a lck l₁ r₁, .node (some b) l₂ r₂, ht, h => by
    have hl₁ := lockedEdgeDepth_left_le ht
    have hr₁ := lockedEdgeDepth_right_le ht
    simp only [completeLockedTree_node_succ, reducesTo_node, Option.some.injEq] at h
    rcases h with ⟨rfl, ⟨hL, hR⟩ | ⟨hlck, hL, hR⟩⟩
    · exact ⟨rfl, Or.inl
        ⟨orderedReducesTo_extractBinaryTree_of_reducesTo hl₁ hL,
          orderedReducesTo_extractBinaryTree_of_reducesTo hr₁ hR⟩⟩
    · exact ⟨rfl, Or.inr ⟨hlck,
        orderedReducesTo_extractBinaryTree_of_reducesTo hl₁ hL,
        orderedReducesTo_extractBinaryTree_of_reducesTo hr₁ hR⟩⟩

/-- Uncompleted semi-equivalence `T_1^* \approx T_2^*` on `LockedBinaryTree α`. -/
def OrderedSemiEquiv {α : Type u} (t₁ t₂ : LockedBinaryTree α) : Prop :=
  ∃ u : BinaryTree α, OrderedReducesTo t₁ u ∧ OrderedReducesTo t₂ u

/-- Uncompleted locked trees of edge depth `≤ m` are semi-equivalent iff their level-`m`
completions are `SemiEquiv`. -/
theorem orderedSemiEquiv_iff_semiEquiv_complete {α : Type u} {m : ℕ}
    {t₁ t₂ : LockedBinaryTree α}
    (h₁ : lockedEdgeDepth t₁ ≤ m) (h₂ : lockedEdgeDepth t₂ ≤ m) :
    OrderedSemiEquiv t₁ t₂ ↔
      SemiEquiv (completeLockedTree t₁ m) (completeLockedTree t₂ m) := by
  constructor
  · rintro ⟨u, hu₁, hu₂⟩
    have hdu : edgeDepth u ≤ m := le_trans (orderedReducesTo_edgeDepth_le hu₁) h₁
    exact ⟨completeTree u m,
      (orderedReducesTo_iff_reducesTo_complete h₁ hdu).mp hu₁,
      (orderedReducesTo_iff_reducesTo_complete h₂ hdu).mp hu₂⟩
  · rintro ⟨U, hU₁, hU₂⟩
    exact ⟨extractBinaryTree U,
      orderedReducesTo_extractBinaryTree_of_reducesTo h₁ hU₁,
      orderedReducesTo_extractBinaryTree_of_reducesTo h₂ hU₂⟩

/-- Completing two locked trees of edge depth `≤ m` to level `m + 1` instead of level `m` leaves
`\mathrm{D_{BM}^*}` unchanged (Algorithm 3 Step 2). -/
theorem bsmDP_complete_succ {α : Type u} [PseudoMetricSpace (Option α)] :
    ∀ {m : ℕ} (w : ℕ → ℝ) {t₁ t₂ : LockedBinaryTree α},
      lockedEdgeDepth t₁ ≤ m → lockedEdgeDepth t₂ ≤ m →
      bsmDP w (completeLockedTree t₁ (m + 1)) (completeLockedTree t₂ (m + 1)) =
        bsmDP w (completeLockedTree t₁ m) (completeLockedTree t₂ m)
  | 0, w, t₁, t₂, h₁, h₂ => by
    have hd₁ : lockedEdgeDepth t₁ = 0 := Nat.eq_zero_of_le_zero h₁
    have hd₂ : lockedEdgeDepth t₂ = 0 := Nat.eq_zero_of_le_zero h₂
    obtain ⟨x₁, lck₁, h0₁, h1₁⟩ := completeLockedTree_eq_of_lockedEdgeDepth_zero hd₁ 0
    obtain ⟨x₂, lck₂, h0₂, h1₂⟩ := completeLockedTree_eq_of_lockedEdgeDepth_zero hd₂ 0
    rw [h0₁, h0₂, h1₁, h1₂]
    simp [bsmDP, dist_self]
  | m + 1, w, t₁, t₂, h₁, h₂ => by
    cases t₁ with
    | nil =>
      cases t₂ with
      | nil =>
        simp only [completeLockedTree_nil, bsmDP_ofUnordered_eq_bmDP]
        exact bmDP_constTree_self w none (m + 2) |>.trans
          (bmDP_constTree_self w none (m + 1)).symm
      | node b lck₂ l₂ r₂ =>
        have hl₂ := lockedEdgeDepth_left_le h₂
        have hr₂ := lockedEdgeDepth_right_le h₂
        change bsmDP w
            (.node none false (completeLockedTree .nil (m + 1))
              (completeLockedTree .nil (m + 1)))
            (.node (some b) (effectiveLocked lck₂ l₂ r₂)
              (completeLockedTree l₂ (m + 1)) (completeLockedTree r₂ (m + 1))) =
          bsmDP w
            (.node none false (completeLockedTree .nil m) (completeLockedTree .nil m))
            (.node (some b) (effectiveLocked lck₂ l₂ r₂)
              (completeLockedTree l₂ m) (completeLockedTree r₂ m))
        simp only [bsmDP_node, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [bsmDP_complete_succ (fun d ↦ w (d + 1)) (t₁ := .nil) (Nat.zero_le m) hl₂,
          bsmDP_complete_succ (fun d ↦ w (d + 1)) (t₁ := .nil) (Nat.zero_le m) hr₂]
    | node a lck₁ l₁ r₁ =>
      have hl₁ := lockedEdgeDepth_left_le h₁
      have hr₁ := lockedEdgeDepth_right_le h₁
      cases t₂ with
      | nil =>
        change bsmDP w
            (.node (some a) (effectiveLocked lck₁ l₁ r₁)
              (completeLockedTree l₁ (m + 1)) (completeLockedTree r₁ (m + 1)))
            (.node none false (completeLockedTree .nil (m + 1))
              (completeLockedTree .nil (m + 1))) =
          bsmDP w
            (.node (some a) (effectiveLocked lck₁ l₁ r₁)
              (completeLockedTree l₁ m) (completeLockedTree r₁ m))
            (.node none false (completeLockedTree .nil m) (completeLockedTree .nil m))
        simp only [bsmDP_node, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [bsmDP_complete_succ (fun d ↦ w (d + 1)) (t₂ := .nil) hl₁ (Nat.zero_le m),
          bsmDP_complete_succ (fun d ↦ w (d + 1)) (t₂ := .nil) hr₁ (Nat.zero_le m)]
      | node b lck₂ l₂ r₂ =>
        have hl₂ := lockedEdgeDepth_left_le h₂
        have hr₂ := lockedEdgeDepth_right_le h₂
        simp only [completeLockedTree_node_succ, bsmDP_node]
        rw [bsmDP_complete_succ (fun d ↦ w (d + 1)) hl₁ hl₂,
          bsmDP_complete_succ (fun d ↦ w (d + 1)) hr₁ hr₂,
          bsmDP_complete_succ (fun d ↦ w (d + 1)) hl₁ hr₂,
          bsmDP_complete_succ (fun d ↦ w (d + 1)) hr₁ hl₂]

/-- Independence of `\mathrm{D_{BM}^*}(T_1^*, T_2^*)` from the completion depth
`m ≥ max (lockedEdgeDepth T_1^*) (lockedEdgeDepth T_2^*)`. -/
theorem bsmDP_complete_eq_of_ge {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    {t₁ t₂ : LockedBinaryTree α} {m₁ m₂ : ℕ}
    (hm₁ : max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂) ≤ m₁)
    (hm₂ : max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂) ≤ m₂) :
    bsmDP w (completeLockedTree t₁ m₁) (completeLockedTree t₂ m₁) =
      bsmDP w (completeLockedTree t₁ m₂) (completeLockedTree t₂ m₂) := by
  have aux : ∀ {m k : ℕ}, lockedEdgeDepth t₁ ≤ m → lockedEdgeDepth t₂ ≤ m →
      bsmDP w (completeLockedTree t₁ (m + k)) (completeLockedTree t₂ (m + k)) =
        bsmDP w (completeLockedTree t₁ m) (completeLockedTree t₂ m) := by
    intro m k h₁ h₂
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,
        bsmDP_complete_succ w (le_trans h₁ (Nat.le_add_right m k))
          (le_trans h₂ (Nat.le_add_right m k))]
      exact ih
  let m₀ := max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂)
  have h₁ : lockedEdgeDepth t₁ ≤ m₀ := Nat.le_max_left _ _
  have h₂ : lockedEdgeDepth t₂ ≤ m₀ := Nat.le_max_right _ _
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hm₁
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hm₂
  rw [aux h₁ h₂, aux h₁ h₂]

/-- Depth-independent best-match semimetric `\mathrm{D_{BM}^*}(T_1^*, T_2^*)` on uncompleted
locked trees, evaluated at canonical completion depth
`max (lockedEdgeDepth T_1^*) (lockedEdgeDepth T_2^*)`. -/
def dBMStarUnordered {α : Type u} [Dist (Option α)] (w : ℕ → ℝ)
    (t₁ t₂ : LockedBinaryTree α) : ℝ :=
  bsmDP w (completeLockedTree t₁ (max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂)))
    (completeLockedTree t₂ (max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂)))

theorem dBMStarUnordered_eq_bsmDP {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    {t₁ t₂ : LockedBinaryTree α} {m : ℕ}
    (hm : max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂) ≤ m) :
    dBMStarUnordered w t₁ t₂ =
      bsmDP w (completeLockedTree t₁ m) (completeLockedTree t₂ m) :=
  bsmDP_complete_eq_of_ge w le_rfl hm

theorem dBMStarUnordered_comm {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    (t₁ t₂ : LockedBinaryTree α) :
    dBMStarUnordered w t₁ t₂ = dBMStarUnordered w t₂ t₁ := by
  unfold dBMStarUnordered
  rw [max_comm (lockedEdgeDepth t₁) (lockedEdgeDepth t₂)]
  exact bsmDP_comm w _ _

theorem dBMStarUnordered_nonneg {α : Type u} [PseudoMetricSpace (Option α)] {w : ℕ → ℝ}
    (hw : IsPosWeight w) (t₁ t₂ : LockedBinaryTree α) :
    0 ≤ dBMStarUnordered w t₁ t₂ :=
  bsmDP_nonneg hw _ _

theorem dBMStarUnordered_congr {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    {t₁ t₁' t₂ t₂' : LockedBinaryTree α}
    (h₁ : OrderedLockedEquiv t₁ t₁') (h₂ : OrderedLockedEquiv t₂ t₂') :
    dBMStarUnordered w t₁ t₂ = dBMStarUnordered w t₁' t₂' := by
  let m := max (max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂))
    (max (lockedEdgeDepth t₁') (lockedEdgeDepth t₂'))
  have hm₁ : max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂) ≤ m := le_max_left _ _
  have hm₂ : max (lockedEdgeDepth t₁') (lockedEdgeDepth t₂') ≤ m := le_max_right _ _
  rw [dBMStarUnordered_eq_bsmDP w hm₁, dBMStarUnordered_eq_bsmDP w hm₂]
  have he₁ : LockedEquiv (completeLockedTree t₁ m) (completeLockedTree t₁' m) :=
    (orderedLockedEquiv_iff_lockedEquiv_complete
      (le_trans (le_max_left _ _) hm₁) (le_trans (le_max_left _ _) hm₂)).mp h₁
  have he₂ : LockedEquiv (completeLockedTree t₂ m) (completeLockedTree t₂' m) :=
    (orderedLockedEquiv_iff_lockedEquiv_complete
      (le_trans (le_max_right _ _) hm₁) (le_trans (le_max_right _ _) hm₂)).mp h₂
  exact bsmDP_congr w he₁ he₂

theorem dBMStarUnordered_congr_left {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    {t₁ t₂ : LockedBinaryTree α} (h : OrderedLockedEquiv t₁ t₂) (t₃ : LockedBinaryTree α) :
    dBMStarUnordered w t₁ t₃ = dBMStarUnordered w t₂ t₃ :=
  dBMStarUnordered_congr w h (orderedLockedEquiv_refl t₃)

theorem dBMStarUnordered_eq_zero_iff {α : Type u} [MetricSpace (Option α)] {w : ℕ → ℝ}
    (hw : IsPosWeight w) (t₁ t₂ : LockedBinaryTree α) :
    dBMStarUnordered w t₁ t₂ = 0 ↔ OrderedSemiEquiv t₁ t₂ := by
  rw [dBMStarUnordered, bsmDP_eq_zero_iff_semiEquiv hw]
  exact (orderedSemiEquiv_iff_semiEquiv_complete (le_max_left _ _) (le_max_right _ _)).symm

namespace PartiallyOrderedTree

/-- Best-match semimetric `\mathrm{D_{BM}^*}` on the depth-independent space `\mathcal{P}` of
partially ordered labeled trees. -/
@[expose] def dBMStar {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ) :
    PartiallyOrderedTree α → PartiallyOrderedTree α → ℝ :=
  Quotient.lift₂ (dBMStarUnordered w)
    (fun _ _ _ _ h₁ h₂ ↦ dBMStarUnordered_congr w h₁ h₂)

@[simp, grind =]
theorem dBMStar_mk {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    (t₁ t₂ : LockedBinaryTree α) :
    dBMStar w (Quotient.mk (orderedLockedEquivSetoid α) t₁)
        (Quotient.mk (orderedLockedEquivSetoid α) t₂) =
      dBMStarUnordered w t₁ t₂ := rfl

/-- Criterion (B1) on the depth-independent space `\mathcal{P}`: symmetry. -/
theorem dBMStar_comm {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    (q₁ q₂ : PartiallyOrderedTree α) :
    dBMStar w q₁ q₂ = dBMStar w q₂ q₁ :=
  Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ ↦ dBMStarUnordered_comm w t₁ t₂

/-- Criterion (B2a) on the depth-independent space `\mathcal{P}`: non-negativity. -/
theorem dBMStar_nonneg {α : Type u} [PseudoMetricSpace (Option α)] {w : ℕ → ℝ}
    (hw : IsPosWeight w) (q₁ q₂ : PartiallyOrderedTree α) :
    0 ≤ dBMStar w q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ ↦ dBMStarUnordered_nonneg hw t₁ t₂

theorem orderedSemiEquiv_congr {α : Type u} {t₁ t₁' t₂ t₂' : LockedBinaryTree α}
    (h₁ : OrderedLockedEquiv t₁ t₁') (h₂ : OrderedLockedEquiv t₂ t₂')
    (h₁₂ : OrderedSemiEquiv t₁ t₂) : OrderedSemiEquiv t₁' t₂' := by
  let m := max (max (lockedEdgeDepth t₁) (lockedEdgeDepth t₂))
    (max (lockedEdgeDepth t₁') (lockedEdgeDepth t₂'))
  have hm₁ : lockedEdgeDepth t₁ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm₂ : lockedEdgeDepth t₂ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm₁' : lockedEdgeDepth t₁' ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm₂' : lockedEdgeDepth t₂' ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs := (orderedSemiEquiv_iff_semiEquiv_complete hm₁ hm₂).mp h₁₂
  have he₁ := (orderedLockedEquiv_iff_lockedEquiv_complete hm₁ hm₁').mp h₁
  have he₂ := (orderedLockedEquiv_iff_lockedEquiv_complete hm₂ hm₂').mp h₂
  exact (orderedSemiEquiv_iff_semiEquiv_complete hm₁' hm₂').mpr (semiEquiv_congr he₁ he₂ hs)

/-- Semi-equivalence `\approx` descended to the depth-independent space `\mathcal{P}`. -/
def SemiEquiv {α : Type u} : PartiallyOrderedTree α → PartiallyOrderedTree α → Prop :=
  Quotient.lift₂ OrderedSemiEquiv
    (fun _ _ _ _ h₁ h₂ ↦ propext ⟨orderedSemiEquiv_congr h₁ h₂,
      orderedSemiEquiv_congr (orderedLockedEquiv_symm h₁) (orderedLockedEquiv_symm h₂)⟩)

@[simp, grind =]
theorem semiEquiv_mk {α : Type u} (t₁ t₂ : LockedBinaryTree α) :
    SemiEquiv (Quotient.mk (orderedLockedEquivSetoid α) t₁)
        (Quotient.mk (orderedLockedEquivSetoid α) t₂) ↔
      OrderedSemiEquiv t₁ t₂ := Iff.rfl

/-- Criterion (B2b) on the depth-independent space `\mathcal{P}`: zero distance iff
semi-equivalent. -/
theorem dBMStar_eq_zero_iff {α : Type u} [MetricSpace (Option α)] {w : ℕ → ℝ}
    (hw : IsPosWeight w) (q₁ q₂ : PartiallyOrderedTree α) :
    dBMStar w q₁ q₂ = 0 ↔ SemiEquiv q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ ↦ dBMStarUnordered_eq_zero_iff hw t₁ t₂

end PartiallyOrderedTree

end UncompletedLockedTrees

/-! ### 6. Computational Complexity of D_BM* (Section 6) -/

section SemimetricComplexity

/-- Step counter attached to Algorithm 3 (`bsmDP`): matches `binaryBmSteps m` in time. -/
@[expose] def bsmDPSteps {β : Type u} :
    ∀ {m : ℕ}, LockedCompleteTree β m → LockedCompleteTree β m → ℕ
  | 0, .leaf _, .leaf _ => 1
  | _ + 1, .node _ _ l₁ r₁, .node _ _ l₂ r₂ =>
      4 + bsmDPSteps l₁ l₂ + bsmDPSteps r₁ r₂ + bsmDPSteps l₁ r₂ + bsmDPSteps r₁ l₂

theorem bsmDPSteps_eq_binaryBmSteps {β : Type u} :
    ∀ {m : ℕ} (t₁ t₂ : LockedCompleteTree β m), bsmDPSteps t₁ t₂ = binaryBmSteps m
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node _ _ l₁ r₁, .node _ _ l₂ r₂ => by
    simp only [bsmDPSteps, binaryBmSteps_succ,
      bsmDPSteps_eq_binaryBmSteps l₁ l₂, bsmDPSteps_eq_binaryBmSteps r₁ r₂,
      bsmDPSteps_eq_binaryBmSteps l₁ r₂, bsmDPSteps_eq_binaryBmSteps r₁ l₂]
    omega

/-- Asymptotic `\mathcal{O}(n^2)` time complexity for `\mathrm{D_{BM}^*}` directly on any family
of `m`-level locked trees in terms of tree size `n = 2^(m + 1) - 1`. -/
theorem bsmDPSteps_isBigO {β : Type u} (t₁ t₂ : ∀ m : ℕ, LockedCompleteTree β m) :
    (fun m : ℕ ↦ (bsmDPSteps (t₁ m) (t₂ m) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ) ^ 2) := by
  simp_rw [bsmDPSteps_eq_binaryBmSteps]
  exact binaryBmSteps_isBigO

/-- Total space `2n + (m + 1)` for `\mathrm{D_{BM}^*}` (two locked trees plus recursion stack of
depth `m + 1`). -/
@[expose] def bsmSpace (m : ℕ) : ℕ := 2 * completeTreeSize m + (m + 1)

/-- Asymptotic `\mathcal{O}(n)` space complexity for `\mathrm{D_{BM}^*}`. -/
theorem bsmSpace_isBigO :
    (fun m : ℕ ↦ (bsmSpace m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ)) :=
  binaryBmSpace_isBigO

end SemimetricComplexity

attribute [nolint defsWithUnderscore]
  LockedCompleteTree.eraseLocks
  LockedCompleteTree.instInhabited
  LockedCompleteTree.ofOrdered
  LockedCompleteTree.ofUnordered
  LockedEquiv
  OrderedLockedEquiv
  OrderedReducesTo
  OrderedSemiEquiv
  PartiallyOrderedCompleteTree
  PartiallyOrderedCompleteTree.SemiEquiv
  PartiallyOrderedCompleteTree.dBMStar
  PartiallyOrderedTree
  PartiallyOrderedTree.SemiEquiv
  PartiallyOrderedTree.dBMStar
  ReducesTo
  SemiEquiv
  bsmDP
  bsmDPSteps
  bsmSpace
  completeLockedTree
  dBMStar
  dBMStarUnordered
  effectiveLocked
  instDecidableEqLockedBinaryTree
  instDecidableEqLockedBinaryTree.decEq
  instDecidableEqLockedCompleteTree
  instDecidableEqLockedCompleteTree.decEq
  instReprLockedBinaryTree
  instReprLockedBinaryTree.repr
  instReprLockedCompleteTree
  instReprLockedCompleteTree.repr
  lockedEdgeDepth
  lockedEquivSetoid
  orderedLockedEquivSetoid

end Papers.arxiv_2103_11553
