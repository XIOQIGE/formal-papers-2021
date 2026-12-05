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
  `Papers.arxiv_2103_11553.PartiallyOrderedCompleteTree.dBMStar`: verification of semimetric
  criteria (B1)–(B3), plus specialization to unlocked trees (`bsmDP_ofUnordered_eq_bmDP`) and
  fully ordered trees (`bsmDP_ofOrdered_eq_orderedDist`).

## Source correspondence

- `Two_metrics_on_trees.tex`:
  - Section 6 (lines 542–647): `LockedCompleteTree`, `LockedEquiv`, `lockedEquiv_equivalence`,
    `PartiallyOrderedCompleteTree`, `ReducesTo`, `SemiEquiv`, `semiEquiv_refl`, `semiEquiv_symm`,
    `semiEquiv_of_lockedEquiv`, `semiEquiv_congr`, `semiEquiv_not_transitive`,
    `no_metric_for_semiEquiv`, `bsmDP`, `dBMStar`, `dBMStar_eq_bsmDP`, `bsmDP_comm`,
    `bsmDP_nonneg`, `bsmDP_eq_zero_iff_semiEquiv`, `bsmDP_congr_left`,
    `PartiallyOrderedCompleteTree.dBMStar`.

## Formalization Notes

None.
-/

@[expose] public section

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
def eraseLocks : ∀ {m : ℕ}, LockedCompleteTree β m → CompleteBinaryTree β m
  | 0, .leaf x => .leaf x
  | _ + 1, .node x _ l r => .node x (eraseLocks l) (eraseLocks r)

@[simp, grind =]
theorem eraseLocks_leaf (x : β) :
    (leaf x).eraseLocks = CompleteBinaryTree.leaf x := rfl

@[simp, grind =]
theorem eraseLocks_node {m : ℕ} (x : β) (lck : Bool) (l r : LockedCompleteTree β m) :
    (node x lck l r).eraseLocks = CompleteBinaryTree.node x l.eraseLocks r.eraseLocks := rfl

/-- Embed an unordered tree as a locked tree with all vertices unlocked (`locked = false`). -/
def ofUnordered : ∀ {m : ℕ}, CompleteBinaryTree β m → LockedCompleteTree β m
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
def ofOrdered : ∀ {m : ℕ}, CompleteBinaryTree β m → LockedCompleteTree β m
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
def LockedEquiv : ∀ {m : ℕ}, LockedCompleteTree β m → LockedCompleteTree β m → Prop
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
def lockedEquivSetoid (β : Type u) (m : ℕ) : Setoid (LockedCompleteTree β m) where
  r := LockedEquiv
  iseqv := lockedEquiv_equivalence β m

/-- The space `\mathcal{P}` of rooted labeled trees where vertices can be ordered or unordered,
realized as the quotient of locked trees by `T_1^* \sim T_2^*`. -/
abbrev PartiallyOrderedCompleteTree (β : Type u) (m : ℕ) : Type u :=
  Quotient (lockedEquivSetoid β m)

/-- Reduction `T^* \to T`: `T^*` can be transformed into the ordered tree `T` by switching
subtrees only at unlocked vertices (ignoring lock marks). -/
def ReducesTo : ∀ {m : ℕ}, LockedCompleteTree β m → CompleteBinaryTree β m → Prop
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
def SemiEquiv {m : ℕ} (t₁ t₂ : LockedCompleteTree β m) : Prop :=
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
def bsmDP [Dist β] (w : ℕ → ℝ) :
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
def dBMStar [Dist β] (w : ℕ → ℝ) {m : ℕ} :
    PartiallyOrderedCompleteTree β m → PartiallyOrderedCompleteTree β m → ℝ :=
  Quotient.lift₂ (bsmDP w) (fun _ _ _ _ h₁ h₂ ↦ bsmDP_congr w h₁ h₂)

@[simp, grind =]
theorem dBMStar_mk [Dist β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : LockedCompleteTree β m) :
    dBMStar w (Quotient.mk (lockedEquivSetoid β m) t₁)
        (Quotient.mk (lockedEquivSetoid β m) t₂) =
      bsmDP w t₁ t₂ := rfl

end PartiallyOrderedCompleteTree

end SemimetricProperties

end Papers.arxiv_2103_11553
